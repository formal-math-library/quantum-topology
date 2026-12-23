import Canon.Lemmas.MainEquivalence.Kernels.Proofs.InvariantKernels
import Canon.Lemmas.MainEquivalence.Quotients.Proofs.ColourQuotient
import Canon.Lemmas.MainEquivalence.Quotients.TrivialImages
import Canon.MainEquivalence.OrderedZeros

/-!
# Crystals that are trivial on a finite cover

Let a finite group act on a finite cover, such that the geometric points over one point are an
orbit. A crystal that becomes trivial on the cover has finite order under the tensor product.

## Main results

* `MainEquivalence.pow_card_eq_one_of_isFinite`: finite covers with an action.
* `MainEquivalence.SectionOfLine.IsOrderedZeros.exists_pow_eq_one`: ordered zeros of a section.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands DerivedGeometry
open LanglandsTheory LanglandsSpectral SatakeTheory.MainEquivalence
open DerivedGeometry.Prestack (schemeDeRham SheafClasses pullbackClass)

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {T S : Over (Spec (CommRingCat.of k))} {q : T ⟶ S}

/-- **Crystals that are trivial on a finite cover** on which a group acts transitively over the base
have finite order. -/
theorem pow_card_eq_one_of_isFinite [IsFinite q.left] (hS : IsSeparatedFiniteType S) {G : Type*}
    [Group G] [Finite G] {a : G → (T ⟶ T)} (ha : ∀ v w, a v ≫ a w = a (v * w))
    (haq : ∀ w, a w ≫ q = q) (hq : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
      (y : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ S),
        ∃ x, x ≫ q = y ∧ ∀ x', x' ≫ q = y → ∃ w, x ≫ a w = x')
    {l : SheafClasses ((schemeDeRham k).obj S)}
    (hl : pullbackClass ((schemeDeRham k).map q) l = 1) : l ^ Nat.card G = 1 := by
  let P := colourPullback ((schemeDeRham k).map q)
  have hP (σ) : P ⋙ colourPullback ((schemeDeRham k).map (a σ)) = P :=
    colourPullback_of_comp (((schemeDeRham k).map_comp _ _).symm.trans (congrArg _ (haq σ)))
  have hQ (σ τ) :
      colourPullback ((schemeDeRham k).map (a τ)) ⋙ colourPullback ((schemeDeRham k).map (a σ)) =
        colourPullback ((schemeDeRham k).map (a (σ * τ))) :=
    colourPullback_of_comp (((schemeDeRham k).map_comp _ _).symm.trans (congrArg _ (ha σ τ)))
  obtain ⟨E, rfl⟩ := Quotient.exists_rep l
  obtain ⟨x⟩ : Nonempty (P.obj E ≅ 𝟙_ _) := toSkeleton_eq_toSkeleton_iff.1
    ((SatakeTheory.Tori.toSkeleton_colourPullback _ E).trans hl)
  let θ := toSheafColours ((schemeDeRham k).obj S)
  have : θ.IsEquivalence := SatakeTheory.isEquivalence_toSheafColours _
  refine toSkeleton_pow_card_eq_one hQ hP (fun σ X Y => ?_)
    (fun hf => existsUnique_map_of_moveMap hQ hP θ (fun w => congrArg (θ ⋙ ·) (hP w))
      (fun he _ hφ => existsUnique_comp_colourPullback_map_eq haq hS ha hq he hφ) hf)
    ((Functor.Monoidal.εIso P).symm ≪≫ x.symm)
  exact restrictArrow_μ (((schemeDeRham k).map_comp _ _).symm.trans
    (congrArg (schemeDeRham k).map (haq σ))) X Y

/-- Crystals that are trivial on the scheme of ordered zeros of a section have finite order. -/
theorem SectionOfLine.IsOrderedZeros.exists_pow_eq_one {X : Over (Spec (.of k))}
    {A : CommAlgCat.{u} k} [Algebra.FiniteType k A]
    {L : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op A))} {s : SectionOfLine L}
    {ι : Type*} [Fintype ι] {p : T ⟶ (algSpec (.of k)).obj (op A)} {y : ι → (T ⟶ X)}
    {a : Equiv.Perm ι → (T ⟶ T)} (h : s.IsOrderedZeros p y a)
    {l : SheafClasses ((schemeDeRham k).obj ((algSpec (.of k)).obj (op A)))}
    (hl : pullbackClass ((schemeDeRham k).map p) l = 1) : ∃ m ≠ 0, l ^ m = 1 := by
  have := h.isFinite
  have hA : IsSeparatedFiniteType ((algSpec (.of k)).obj (op A)) :=
    ⟨isSeparated_algSpec A, locallyOfFiniteType_algSpec A,
      inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap k A))))⟩
  exact ⟨Nat.card (Equiv.Perm ι), Nat.card_pos.ne',
    pow_card_eq_one_of_isFinite hA h.comp_mul h.comp_proj h.exists_perm hl⟩

end MainEquivalence

end
