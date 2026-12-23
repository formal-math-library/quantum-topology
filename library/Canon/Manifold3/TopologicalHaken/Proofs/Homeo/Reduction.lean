/-
The homeomorphism problem for Haken manifolds from certificates of non-homeomorphism.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.HomeoSound
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.PlanTest
import Canon.Manifold3.Hierarchy.Proofs.HomeoComplete
import Canon.Manifold3.Hierarchy.Proofs.WitnessImage
import Canon.Manifold3.TopologicalHaken.Proofs.ClosedInput
import Canon.Manifold3.TopologicalHaken.Proofs.Assembly
import Canon.Manifold3.TopologicalHaken.Statements

/-!
# The homeomorphism problem, reduced to refutations

A homeomorphism of two listed 3-manifolds has a certificate which a computable test accepts, so
homeomorphism of Haken manifolds is decidable as soon as its failure has certificates too.  The
inputs may be replaced by lists of tetrahedra.

## Main results

* `Manifold3.isTopologicalHaken_of_homeomorph`.
* `Manifold3.exists_algorithm_haken_homeomorphic_of_refutation`.
-/

open Set Topology NormalSurfaces.Haken

namespace Manifold3

/-- Haken manifolds in the compressing-disc form stay so under homeomorphisms. -/
theorem isTopologicalHaken_of_homeomorph {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (e : M ≃ₜ N) (h : IsTopologicalHaken M) : IsTopologicalHaken N := by
  obtain ⟨hc, hcon, hM, ho, hirr, S, hS⟩ := h
  have hN : TopManifold.IsTopologicalManifold 3 N := .ofOther (hM.toOther.of_homeomorph e)
  exact ⟨e.compactSpace, e.surjective.connectedSpace e.continuous,
    hN, (NormalSurfaces.nonempty_orientation_congr e).1 ho,
    ((hirr.toOther hM).of_homeomorph e).toManifold3, e '' S,
    Hierarchy.isWitness_image_of_isOpenEmbedding hS e.isOpenEmbedding
      e.isClosedEmbedding.isClosed_range hN⟩

/-- **Homeomorphism of Haken manifolds is decidable if non-homeomorphism has certificates.**  It
suffices to test lists of tetrahedra. -/
theorem exists_algorithm_haken_homeomorphic_of_refutation {κ : Type} [Primcodable κ]
    {refute : (ℕ × List (List ℕ)) × (ℕ × List (List ℕ)) → κ → Bool} (hr : Computable₂ refute)
    (hsound : ∀ c d a, IsTetrahedronList c → IsTetrahedronList d →
      IsTopologicalHaken (tetrahedraSpace c) → IsTopologicalHaken (tetrahedraSpace d) →
      refute (c, d) a = true → IsEmpty (tetrahedraSpace c ≃ₜ tetrahedraSpace d))
    (hcomplete : ∀ c d, IsTetrahedronList c → IsTetrahedronList d →
      IsTopologicalHaken (tetrahedraSpace c) → IsTopologicalHaken (tetrahedraSpace d) →
      IsEmpty (tetrahedraSpace c ≃ₜ tetrahedraSpace d) → ∃ a, refute (c, d) a = true) :
    ∃ f : (ℕ × List (List ℕ)) × (ℕ × List (List ℕ)) →. Bool, Partrec f ∧
      ∀ c₁ c₂ : ℕ × List (List ℕ), IsTopologicalHaken (tetrahedraSpace c₁) →
        IsTopologicalHaken (tetrahedraSpace c₂) →
        ∃ b : Bool, b ∈ f (c₁, c₂) ∧
          (b = true ↔ Nonempty (tetrahedraSpace c₁ ≃ₜ tetrahedraSpace c₂)) := by
  have hquad : ∀ c, IsTopologicalHaken (tetrahedraSpace c) →
      ∃ _ : tetrahedraSpace (quadList c) ≃ₜ tetrahedraSpace c,
        IsTopologicalHaken (tetrahedraSpace (quadList c)) := by
    intro c hc
    obtain ⟨e⟩ := nonempty_homeomorph_quadList hc.2.2.1
    exact ⟨e, isTopologicalHaken_of_homeomorph e.symm hc⟩
  have hq : Computable fun q : ((ℕ × List (List ℕ)) × (ℕ × List (List ℕ))) =>
      (quadList q.1, quadList q.2) :=
    (primrec_quadList.to_comp.comp Computable.fst).pair
      (primrec_quadList.to_comp.comp Computable.snd)
  have hyes : Computable₂ fun (q : (ℕ × List (List ℕ)) × (ℕ × List (List ℕ))) (a : HomeoCert) =>
      homeoTest (quadList q.1) (quadList q.2) a :=
    Computable.comp (f := fun x : ((ℕ × List (List ℕ)) × (ℕ × List (List ℕ))) × HomeoCert =>
        homeoTest x.1.1 x.1.2 x.2)
      (g := fun x : ((ℕ × List (List ℕ)) × (ℕ × List (List ℕ))) × HomeoCert =>
        ((quadList x.1.1, quadList x.1.2), x.2))
      primrec_homeoTest.to_comp ((hq.comp Computable.fst).pair Computable.snd)
  have hno : Computable₂ fun (q : (ℕ × List (List ℕ)) × (ℕ × List (List ℕ))) (a : κ) =>
      refute (quadList q.1, quadList q.2) a :=
    Computable₂.comp (f := refute) hr (hq.comp Computable.fst) Computable.snd
  obtain ⟨f, hf, hspec⟩ := exists_partrec_of_certificates (κ := HomeoCert) (κ' := κ) hyes hno
    (P := fun q => Nonempty (tetrahedraSpace q.1 ≃ₜ tetrahedraSpace q.2))
    (H := fun q => IsTopologicalHaken (tetrahedraSpace q.1) ∧
      IsTopologicalHaken (tetrahedraSpace q.2))
    (fun q a hH ha => by
      obtain ⟨e₁, -⟩ := hquad _ hH.1
      obtain ⟨e₂, -⟩ := hquad _ hH.2
      obtain ⟨e⟩ := nonempty_homeomorph_of_homeoTest isTetrahedronList_quadList
        isTetrahedronList_quadList ha
      exact ⟨e₁.symm.trans (e.trans e₂)⟩)
    (fun q a hH ha => by
      obtain ⟨e₁, h₁⟩ := hquad _ hH.1
      obtain ⟨e₂, h₂⟩ := hquad _ hH.2
      rintro ⟨e⟩
      exact (hsound _ _ a isTetrahedronList_quadList isTetrahedronList_quadList h₁ h₂ ha).false
        (e₁.trans (e.trans e₂.symm)))
    (fun q hH => by
      obtain ⟨-, h₁⟩ := hquad _ hH.1
      obtain ⟨-, h₂⟩ := hquad _ hH.2
      rcases isEmpty_or_nonempty (tetrahedraSpace (quadList q.1) ≃ₜ tetrahedraSpace (quadList q.2))
        with he | ⟨⟨e⟩⟩
      · exact Or.inr (hcomplete _ _ isTetrahedronList_quadList isTetrahedronList_quadList h₁ h₂ he)
      · exact Or.inl (exists_homeoTest_eq_true isTetrahedronList_quadList
          isTetrahedronList_quadList h₁.2.2.1 e))
  exact ⟨f, hf, fun c₁ c₂ h₁ h₂ => hspec (c₁, c₂) ⟨h₁, h₂⟩⟩

end Manifold3
