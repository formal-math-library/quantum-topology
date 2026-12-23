import Canon.Lemmas.InfinityCat.NerveHoFunctor
import Canon.Lemmas.SatakeTheory.Existence.Proofs.UniqueSections

/-!
# Sections of a family with isomorphic values

Two sections of a family over the nerve of a category whose values have discrete mapping spaces are
naturally equivalent as soon as they are isomorphic in the homotopy category of the family.

## Main results

* `SatakeTheory.areNaturallyEquivalentOver_of_nerveHoFunctor_iso`
-/

universe v u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory

variable {B : Type u} [Category.{v} B] {D : SSet.{max u v}} [Quasicategory D] (q : D ⟶ nerve B)

/-- A section that keeps coCartesian edges gives cocartesian arrows of the homotopy category. -/
theorem isCocartesian_nerveHoFunctor_map {F : nerve B ⟶ D} (hF : F ≫ q = 𝟙 _)
    (hFc : ∀ e, IsCoCartesianEdge q (F.app _ e)) {b b' : B} (m : b ⟶ b') :
    (indexFunctor q).IsCocartesian m ((nerveHoFunctor F).map m) := by
  have := IsCoCartesianEdge.isStronglyCocartesian_homMk (e := (nerve.edgeMk m).map F) (hFc _) m
    (ConcreteCategory.congr_hom (NatTrans.congr_app hF _) _)
  exact this.isCocartesian_of_isStronglyCocartesian

variable (Q : Set (D _⦋0⦌))
  (hfill : ∀ x ∈ Q, ∀ y ∈ Q, ∀ (n : ℕ) (β : (∂Δ[n + 2] : SSet.{max u v}) ⟶ D.mapSpace x y),
    ∃ σ : Δ[n + 2] ⟶ D.mapSpace x y, ∂Δ[n + 2].ι ≫ σ = β)
  {F G : nerve B ⟶ D} (hF : F ≫ q = 𝟙 _) (hG : G ≫ q = 𝟙 _) (hFQ : ∀ x, F.app _ x ∈ Q)
  (hGQ : ∀ x, G.app _ x ∈ Q)

include hfill hF hG hFQ hGQ

/-- **Sections with discrete mapping spaces between their values** are naturally equivalent as soon
as they are isomorphic over the base in the homotopy category. -/
theorem areNaturallyEquivalentOver_of_nerveHoFunctor_iso (α : nerveHoFunctor F ≅ nerveHoFunctor G)
    (hα : ∀ b, (indexFunctor q).IsHomLift (𝟙 b) (α.hom.app b)) :
    AreNaturallyEquivalentOver q F G := by
  have h (x : (nerve B) _⦋0⦌) : ∃ e : Edge (F.app _ x) (G.app _ x),
      Arrow.mk (HomotopyCategory.homMk e.toTruncated) = Arrow.mk (α.hom.app (nerveEquiv x)) := by
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (α.hom.app b)
    exact ⟨e, congrArg Arrow.mk he⟩
  choose e he using h
  have he' (b : B) : HomotopyCategory.homMk (e (nerveEquiv.symm b)).toTruncated = α.hom.app b :=
    Arrow.mk_injective _ _ (he (nerveEquiv.symm b))
  refine LanglandsTheory.areNaturallyEquivalentOver_of_discrete q Q
    (LanglandsTheory.exists_filler_mapSpace_fullSubcomplex Q hfill) F G hFQ hGQ (hF.trans hG.symm) e
    (fun x => ?_) (fun x => ?_) fun {x y} a => ?_
  · obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective x
    have : (indexFunctor q).IsHomLift (𝟙 b)
        (HomotopyCategory.homMk (e (nerveEquiv.symm b)).toTruncated) := by
      rw [he']
      exact hα b
    have hb : q.app (op ⦋0⦌) (F.app (op ⦋0⦌) (nerveEquiv.symm b)) = nerveEquiv.symm b :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hF _) _
    exact (app_edge_of_isHomLift q _ (𝟙 b)).trans
      ((nerve.σ_zero_nerveEquiv_symm b).symm.trans (congrArg ((nerve B).σ 0) hb.symm))
  · obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective x
    exact he' b ▸ NatIso.hom_app_isIso α b
  · obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨b', rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨m, rfl⟩ := nerve.edgeMk_surjective a
    rw [he', he']
    exact (α.hom.naturality m).symm

end SatakeTheory
