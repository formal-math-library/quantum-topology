import Canon.Lemmas.HigherCat.CoherentTargetSquares
import Canon.Lemmas.HigherCat.HoPullbackSquares
import Canon.Lemmas.HigherFusion.Condensation.FibreSquare
import Canon.Lemmas.Supplements.CobordismAction.EndomorphismComposition

/-!
# Lifts along a base change

A square of diagrams of Kan complexes that is a homotopy pullback at every object has equivalent
spaces of lifts along its two sides.  So the 2-endomorphisms of objects can be computed after a
base change.

## Main results

* `Supplements.isWeakEquivalence_liftSpace_of_isHomotopyPullback`
* `Supplements.isWeakEquivalence_twoEndomorphismFamilies_postcomp`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat
open CobordismSingularities.Pullback

noncomputable section

namespace Supplements

variable {K : Type} [SmallCategory K] {E D E' D' : K ⥤ SSet.{u}} {p : E ⟶ D} {p' : E' ⟶ D'}
  {e : E ⟶ E'} {d : D ⟶ D'} (h : p ≫ d = e ≫ p')

/-- The square of the data of transformations over a homotopy pullback of targets is a homotopy
pullback. -/
theorem isHomotopyPullback_liftData (hE : ∀ k, SSet.KanComplex (E.obj k))
    (hD : ∀ k, SSet.KanComplex (D.obj k)) (hE' : ∀ k, SSet.KanComplex (E'.obj k))
    (hD' : ∀ k, SSet.KanComplex (D'.obj k))
    (sq : ∀ k, IsHomotopyPullback (e.app k) (p.app k) (p'.app k) (d.app k)) {S A : K ⥤ SSet.{u}}
    (i : S ⟶ A) : IsHomotopyPullback (coherentNat.postcomp A e) (liftData p i) (liftData p' i)
      (liftData.postcomp e d h i) := by
  have kE (F : K ⥤ SSet.{u}) := coherentNat.kanComplex_of_kanComplex (F := F) hE
  have kD (F : K ⥤ SSet.{u}) := coherentNat.kanComplex_of_kanComplex (F := F) hD
  have kE' (F : K ⥤ SSet.{u}) := coherentNat.kanComplex_of_kanComplex (F := F) hE'
  have kD' (F : K ⥤ SSet.{u}) := coherentNat.kanComplex_of_kanComplex (F := F) hD'
  have sqF (F : K ⥤ SSet.{u}) := coherentNat.isHomotopyPullback_postcomp F hE hE' hD hD' sq
  have sqD (F : K ⥤ SSet.{u}) := (isHomotopyPullback_flip_iff _ _ _ _).1
    ((isHomotopyPullback_id_right_iff (𝟙 _) (coherentNat.postcomp F d) _).2
      ⟨Category.id_comp _, isWeakEquivalence_id _⟩)
  have hN := (sqF S).hoPullback_map (sqD A) (sqD S) (f := coherentNat.postcomp S p)
    (f₁ := coherentNat.postcomp S p') (f₂ := 𝟙 _) (f₀ := 𝟙 _) (g := coherentNat.precomp i D)
    (g₁ := coherentNat.precomp i D') (g₂ := coherentNat.precomp i D)
    (g₀ := coherentNat.precomp i D') (sqF S).w.symm (by simp) (by simp) (by simp)
    (coherentNat.precomp_postcomp i d).symm (by simp) (by simp)
    (coherentNat.precomp_postcomp i d).symm
  have hN' : IsHomotopyPullback (liftData.postcomp e d h i) (hoPullback.snd _ _)
      (hoPullback.snd _ _) (coherentNat.postcomp A d) :=
    (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _) (isWeakEquivalence_id _)
      (isWeakEquivalence_hoPullback_snd_id (coherentNat.precomp i D))
      (isWeakEquivalence_hoPullback_snd_id (coherentNat.precomp i D')) (by simp; rfl) (by simp)
      (by simp) (by simp) hN.w (by unfold liftData.postcomp; simp)).1 hN
  refine (isHomotopyPullback_paste_vert_iff hN' (liftData_postcomp e d h i).symm).2 ?_
  have e₁ {F G : K ⥤ SSet.{u}} (q : F ⟶ G) :
      liftData q i ≫ hoPullback.snd _ _ = coherentNat.postcomp A q := hoPullback.lift_snd _
  rw [e₁, e₁]
  exact sqF A

/-- **Lifts along a base change.** The lifts along the two sides of a homotopy pullback square are
equivalent. -/
theorem isWeakEquivalence_liftSpace_of_isHomotopyPullback (hE : ∀ k, SSet.KanComplex (E.obj k))
    (hD : ∀ k, SSet.KanComplex (D.obj k)) (hE' : ∀ k, SSet.KanComplex (E'.obj k))
    (hD' : ∀ k, SSet.KanComplex (D'.obj k))
    (sq : ∀ k, IsHomotopyPullback (e.app k) (p.app k) (p'.app k) (d.app k)) {S A B : K ⥤ SSet.{u}}
    (i : S ⟶ A) (r : A ⟶ B) {z : (coherentNat B E) _⦋0⦌} {z' : (coherentNat B E') _⦋0⦌}
    (hz : (coherentNat.postcomp B e).app _ z = z') :
    IsWeakEquivalence (liftSpace.postcomp e d h i r hz) := by
  have kE (F : K ⥤ SSet.{u}) := coherentNat.kanComplex_of_kanComplex (F := F) hE
  have kD (F : K ⥤ SSet.{u}) := coherentNat.kanComplex_of_kanComplex (F := F) hD
  have kE' (F : K ⥤ SSet.{u}) := coherentNat.kanComplex_of_kanComplex (F := F) hE'
  have kD' (F : K ⥤ SSet.{u}) := coherentNat.kanComplex_of_kanComplex (F := F) hD'
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_hoPullback (coherentNat.postcomp S p) (coherentNat.precomp i D)
  have := kanComplex_hoPullback (coherentNat.postcomp S p') (coherentNat.precomp i D')
  exact HigherFusion.Condensation.isWeakEquivalence_hoPullback_map_of_isHomotopyPullback
    (isHomotopyPullback_liftData h hE hD hE' hD' sq i) _ _

/-- **2-endomorphisms after a base change.** If `p : E ⟶ D` is the homotopy pullback of `p'` at
every multi-index, then the objects of `E` have the 2-endomorphisms of their images. -/
theorem isWeakEquivalence_twoEndomorphismFamilies_postcomp {E D E' D' : NUpleSimplicialSpace.{u} 3}
    {p : E ⟶ D} {p' : E' ⟶ D'} {e : E ⟶ E'} {d : D ⟶ D'} (h : p ≫ d = e ≫ p')
    (hE : ∀ k, SSet.KanComplex (E.obj k)) (hD : ∀ k, SSet.KanComplex (D.obj k))
    (hE' : ∀ k, SSet.KanComplex (E'.obj k)) (hD' : ∀ k, SSet.KanComplex (D'.obj k))
    (sq : ∀ k, IsHomotopyPullback (e.app k) (p.app k) (p'.app k) (d.app k)) (x : E.core.Elements)
    (k) : IsWeakEquivalence (((twoEndomorphismFamilies.postcomp e d h).app x).app k) :=
  isWeakEquivalence_liftSpace_of_isHomotopyPullback h hE hD hE' hD' sq _ _
    (postcomp_familyCells e (x, k))

end Supplements

end
