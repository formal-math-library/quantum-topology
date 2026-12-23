import Canon.Lemmas.Supplements.CobordismAction.LiftRestriction

/-!
# Comparing spaces of lifts

A space of lifts does not change with the part of the shape where the lifts are prescribed if the
two diagrams have the same transformations out of the parts.  A family of transformations that agree
with a given one where they should is a family of lifts.  It has all lifts, up to homotopy, if it is
a homotopy fibre of the map that takes the data of a transformation.

## Main definition

* `Supplements.liftSpace.ofStrict`: transformations that agree with a given one, as lifts.

## Main results

* `Supplements.isWeakEquivalence_liftSpace_restrict_part`
* `Supplements.liftSpace.isWeakEquivalence_ofStrict`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace Supplements

/-- Restriction along the identity changes no transformation. -/
theorem precomp_id_apply {K : Type} [SmallCategory K] (B E : K ⥤ SSet.{u})
    (z : (coherentNat B E) _⦋0⦌) : (coherentNat.precomp (𝟙 B) E).app _ z = z := by
  rw [coherentNat.precomp_id]
  rfl

variable {K : Type} [SmallCategory K] {E D : K ⥤ SSet.{u}} (p : E ⟶ D)
  {S A B S' A' B' : K ⥤ SSet.{u}} {M M' : SSet.{u}} (hE : ∀ k, SSet.KanComplex (E.obj k))
  (hD : ∀ k, SSet.KanComplex (D.obj k))

include hE hD in
/-- The lifts do not change with the part `S` where they are prescribed if `p` is a weak equivalence
of the transformations out of it. -/
theorem isWeakEquivalence_liftSpace_restrict_part {i : S ⟶ A} {i' : S' ⟶ A} {r : A ⟶ B} (s : S' ⟶ S)
    (hS : IsWeakEquivalence (coherentNat.postcomp S p))
    (hS' : IsWeakEquivalence (coherentNat.postcomp S' p)) (h : i' ≫ 𝟙 A = s ≫ i)
    (h' : r ≫ 𝟙 B = 𝟙 A ≫ r) {z z' : (coherentNat B E) _⦋0⦌}
    (hz : (coherentNat.precomp (𝟙 B) E).app _ z = z') :
    IsWeakEquivalence (liftSpace.restrict p s (𝟙 A) (𝟙 B) h h' hz) := by
  have kE (F : K ⥤ SSet.{u}) := coherentNat.kanComplex_of_kanComplex (F := F) hE
  have kD (F : K ⥤ SSet.{u}) := coherentNat.kanComplex_of_kanComplex (F := F) hD
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_hoPullback (coherentNat.postcomp S p) (coherentNat.precomp i D)
  have := kanComplex_hoPullback (coherentNat.postcomp S' p) (coherentNat.precomp i' D)
  have hid (F : K ⥤ SSet.{u}) : IsWeakEquivalence (coherentNat.precomp (𝟙 A) F) := by
    rw [coherentNat.precomp_id]
    exact isWeakEquivalence_id _
  have hs {T : K ⥤ SSet.{u}} (j : T ⟶ A) (hT : IsWeakEquivalence (coherentNat.postcomp T p)) :
      IsWeakEquivalence (hoPullback.snd (coherentNat.postcomp T p) (coherentNat.precomp j D)) :=
    isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence hT _
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hid E) (isWeakEquivalence_id _)
    ((hs i' hS').of_comp_right ((congrArg IsWeakEquivalence (hoPullback.map_snd _ _ _ _ _)).mpr
      ((hs i hS).comp (hid D)))) _ _

/-- A family of transformations that agree with `z` where they should is a family of lifts. -/
def liftSpace.ofStrict (i : S ⟶ A) (r : A ⟶ B) (z : (coherentNat B E) _⦋0⦌)
    (t : M ⟶ coherentNat A E)
    (h₁ : t ≫ coherentNat.precomp i E = SSet.const ((coherentNat.precomp (i ≫ r) E).app _ z))
    (h₂ : t ≫ coherentNat.postcomp A p =
      SSet.const ((coherentNat.postcomp B p ≫ coherentNat.precomp r D).app _ z)) :
    M ⟶ liftSpace p i r z :=
  hoPullback.lift (a := t) (b := SSet.stdSimplex.isTerminalObj₀.from _) (by
    refine Eq.trans ?_ ((SSet.comp_const _ _).trans (SSet.const_comp (X := M) z
      (coherentNat.precomp r E ≫ liftData p i)).symm).symm
    rw [← Category.assoc]
    refine (hoPullback.comp_lift _ _).trans ((hoPullback.lift_congr _ ?_ ?_).trans
      (hoPullback.comp_lift _ _).symm)
    · rw [h₁, Category.assoc, ← coherentNat.precomp_comp, SSet.const_comp]
    · rw [h₂, Category.assoc, ← coherentNat.precomp_postcomp, SSet.const_comp])

/-- Strict lifts restrict to strict lifts. -/
theorem liftSpace.ofStrict_restrict {i : S ⟶ A} {r : A ⟶ B} {z : (coherentNat B E) _⦋0⦌}
    {i' : S' ⟶ A'} {r' : A' ⟶ B'} {z' : (coherentNat B' E) _⦋0⦌} {s : S' ⟶ S} {a : A' ⟶ A}
    {b : B' ⟶ B} (h : i' ≫ a = s ≫ i) (h' : r' ≫ b = a ≫ r)
    (hz : (coherentNat.precomp b E).app _ z = z') {t : M ⟶ coherentNat A E}
    {t' : M' ⟶ coherentNat A' E} {m : M ⟶ M'} (ht : t ≫ coherentNat.precomp a E = m ≫ t')
    (h₁ h₂ h₁' h₂') :
    liftSpace.ofStrict p i r z t h₁ h₂ ≫ liftSpace.restrict p s a b h h' hz =
      m ≫ liftSpace.ofStrict p i' r' z' t' h₁' h₂' :=
  (hoPullback.lift_map _ _ _ _ _ _).trans ((hoPullback.lift_congr _ ht
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).trans (hoPullback.comp_lift _ _).symm)

include hE hD in
/-- Strict lifts are all lifts if they are a homotopy fibre of a map that is weakly equivalent to
taking the data of transformations. -/
theorem liftSpace.isWeakEquivalence_ofStrict {X Y : SSet.{u}} (i : S ⟶ A) (r : A ⟶ B)
    (z : (coherentNat B E) _⦋0⦌) (t : M ⟶ coherentNat A E) (h₁ h₂) [SSet.KanComplex X]
    [SSet.KanComplex Y] {f : X ⟶ Y} {y : Y _⦋0⦌} {α : coherentNat A E ⟶ X}
    {γ : hoPullback (coherentNat.postcomp S p) (coherentNat.precomp i D) ⟶ Y}
    (hα : IsWeakEquivalence α) (hγ : IsWeakEquivalence γ) (w : liftData p i ≫ γ = α ≫ f)
    (hy : γ.app _ ((coherentNat.precomp r E ≫ liftData p i).app _ z) = y)
    (h : IsHomotopyPullback (t ≫ α) (SSet.stdSimplex.isTerminalObj₀.from M) f (SSet.const y)) :
    IsWeakEquivalence (liftSpace.ofStrict p i r z t h₁ h₂) := by
  have kE (F : K ⥤ SSet.{u}) := coherentNat.kanComplex_of_kanComplex (F := F) hE
  have kD (F : K ⥤ SSet.{u}) := coherentNat.kanComplex_of_kanComplex (F := F) hD
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_hoPullback (coherentNat.postcomp S p) (coherentNat.precomp i D)
  refine (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hα (isWeakEquivalence_id _) hγ w
    (show (SSet.const _ : Δ[0] ⟶ _) ≫ γ = 𝟙 _ ≫ SSet.const y by
      rw [SSet.const_comp, hy, Category.id_comp])).of_comp_right ?_
  refine (congrArg IsWeakEquivalence ?_).mpr h.isWeakEquivalence_lift
  exact (hoPullback.lift_map _ _ _ _ _ _).trans (hoPullback.lift_congr _ rfl
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

end Supplements

end
