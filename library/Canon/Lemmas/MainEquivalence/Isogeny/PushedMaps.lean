import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.MainEquivalence.FixedPart
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Pushed maps

Let `s : e ⟶ b ⋙ e' ⋙ g` consist of universal arrows.  Then maps `e O ⟶ e N` push to maps out of
`e' (b O)`.  If `s` has a retraction up to the mean over a finite group, we compare the maps that
come from objects over `N`.

## Main definitions

* `SatakeTheory.MainEquivalence.pushMap`: the pushed maps, for all shifts.

## Main results

* `SatakeTheory.MainEquivalence.eq_zero_of_pushMap`: invariant maps are determined.
* `SatakeTheory.MainEquivalence.exists_eq_comp_of_pushMap`: maps that come from an object over `N`.
-/

noncomputable section

open CategoryTheory Limits

namespace SatakeTheory.MainEquivalence

section Shift

variable {C : Type*} [Category* C] [HasShift C ℤ] {A B B' : C} {m : ℤ}

/-- Maps to a shift are maps out of one. -/
def homShiftEquiv (A B : C) (m : ℤ) : (A⟦-m⟧ ⟶ B) ≃ (A ⟶ B⟦m⟧) :=
  (shiftEquiv' C (-m) m (neg_add_cancel m)).toAdjunction.homEquiv A B

theorem homShiftEquiv_comp (x : A⟦-m⟧ ⟶ B) (h : B ⟶ B') :
    homShiftEquiv A B' m (x ≫ h) = homShiftEquiv A B m x ≫ h⟦m⟧' :=
  Adjunction.homEquiv_naturality_right _ _ _

theorem homShiftEquiv_zero [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] :
    homShiftEquiv A B m 0 = 0 := by
  simpa using homShiftEquiv_comp (m := m) (0 : A⟦-m⟧ ⟶ B) (0 : B ⟶ B)

end Shift

variable {k S S' C C' : Type*} [Field k] [Category* S] [Category* S'] [Category* C] [Category* C']
  [Preadditive C] [Linear k C] [HasShift C ℤ] [Preadditive C'] [Linear k C'] [HasShift C' ℤ]
  {b : S ⥤ S'} {e : S ⥤ C} {e' : S' ⥤ C'} {g : C' ⥤ C} [g.Additive] [g.Linear k] [g.CommShift ℤ]
  {s : e ⟶ b ⋙ e' ⋙ g} (hs : ∀ E, g.IsUniversalArrowTo (s.app E)) {O : S} {O' : S'}
  (i : b.obj O ≅ O') {N E : S} {W : S'}

variable (k) in
/-- Maps out of the end of a universal arrow. -/
def universalEquiv (Y : C') : (e'.obj O' ⟶ Y) ≃ₗ[k] (e.obj O ⟶ g.obj Y) :=
  .ofBijective
    { toFun := fun x => s.app O ≫ g.map (e'.map i.hom ≫ x)
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
    ((hs O Y).comp (((e'.mapIso i).homFromEquiv (Z := Y)).symm.bijective))

omit [HasShift C ℤ] [HasShift C' ℤ] [g.CommShift ℤ] in
theorem universalEquiv_comp {Y Y' : C'} (x : e'.obj O' ⟶ Y) (h : Y ⟶ Y') :
    universalEquiv k hs i Y' (x ≫ h) = universalEquiv k hs i Y x ≫ g.map h := by
  simp [universalEquiv]

variable (k) in
/-- **The pushed maps.** -/
def pushMap (w : b.obj N ⟶ W) (m : ℤ) :
    (e.obj O ⟶ (e.obj N)⟦m⟧) →ₗ[k] (e'.obj O' ⟶ (e'.obj W)⟦m⟧) :=
  (universalEquiv k hs i _).symm.toLinearMap ∘ₗ Linear.rightComp k _
    ((s.app N ≫ g.map (e'.map w))⟦m⟧' ≫ (g.commShiftIso m).inv.app (e'.obj W))

theorem universalEquiv_pushMap (w : b.obj N ⟶ W) (m : ℤ) (x : e.obj O ⟶ (e.obj N)⟦m⟧) :
    universalEquiv k hs i _ (pushMap k hs i w m x) =
      x ≫ (s.app N ≫ g.map (e'.map w))⟦m⟧' ≫ (g.commShiftIso m).inv.app (e'.obj W) :=
  LinearEquiv.apply_symm_apply _ _

/-- The image of a map that comes from an object over `N`. -/
theorem pushMap_comp (w : b.obj N ⟶ W) (m : ℤ) (x : e.obj O ⟶ (e.obj E)⟦m⟧) (a : E ⟶ N) :
    pushMap k hs i w m (x ≫ (e.map a)⟦m⟧' ) =
      pushMap k hs i (𝟙 _) m x ≫ (e'.map (b.map a ≫ w))⟦m⟧' := by
  refine (universalEquiv k hs i _).injective ?_
  have h : e.map a ≫ s.app N = s.app E ≫ g.map (e'.map (b.map a)) := s.naturality a
  have h' := (g.commShiftIso m).inv.naturality (e'.map (b.map a ≫ w))
  rw [universalEquiv_pushMap, universalEquiv_comp, universalEquiv_pushMap]
  simp only [Functor.comp_map, Category.assoc] at h' ⊢
  rw [← h', ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, reassoc_of% h]
  simp

/-- A map whose image is zero. -/
theorem comp_eq_zero_of_pushMap {w : b.obj N ⟶ W} {m : ℤ} {x : e.obj O ⟶ (e.obj N)⟦m⟧}
    (hx : pushMap k hs i w m x = 0) : x ≫ (s.app N ≫ g.map (e'.map w))⟦m⟧' = 0 := by
  have h := universalEquiv_pushMap (k := k) hs i w m x
  rw [hx, map_zero] at h
  have := (g.commShiftIso m).app (e'.obj W)
  rw [← cancel_mono ((g.commShiftIso m).inv.app (e'.obj W)), zero_comp, Category.assoc]
  exact h.symm

variable [∀ n : ℤ, (shiftFunctor C n).Additive] [IsIdempotentComplete C] [CharZero k] {F : Type*}
  [Group F] [Finite F] {ρ : F →* CatCenter C}
  (hρ : ∀ z (n : ℤ) A, ((ρ z).app A)⟦n⟧' = (ρ z).app (A⟦n⟧))

omit [∀ n : ℤ, (shiftFunctor C n).Additive] in
include hρ in
/-- The mean keeps invariant maps to a shift. -/
theorem comp_shift_centreAverage {A B : C} {m : ℤ} {x : A ⟶ B⟦m⟧} (hx : ∀ z, (ρ z).app A ≫ x = x) :
    x ≫ ((centreAverage k ρ).app B)⟦m⟧' = x := by
  obtain ⟨x, rfl⟩ := (homShiftEquiv A B m).surjective x
  rw [← homShiftEquiv_comp, ← fixedPartπ_ι]
  refine congrArg _ (comp_fixedPartπ_ι k ρ fun z => (homShiftEquiv A B m).injective ?_)
  rw [homShiftEquiv_comp, hρ]
  exact ((ρ z).naturality _).trans (hx z)

variable {t : b ⋙ e' ⋙ g ⟶ e} (hst : ∀ E, s.app E ≫ t.app E = (centreAverage k ρ).app (e.obj E))
  {w : b.obj N ⟶ W} {m : ℤ}
  (hN : ∀ x : (e.obj O)⟦-m⟧ ⟶ e.obj N, x ≫ s.app N ≫ g.map (e'.map w) = 0 → x ≫ s.app N = 0)
  {x : e.obj O ⟶ (e.obj N)⟦m⟧} (hx : ∀ z, (ρ z).app (e.obj O) ≫ x = x)

include hρ hst hN hx

/-- **An invariant map is zero if its image is.** -/
theorem eq_zero_of_pushMap (h : pushMap k hs i w m x = 0) : x = 0 := by
  rw [← comp_shift_centreAverage (k := k) hρ hx, ← hst]
  have h' := comp_eq_zero_of_pushMap hs i h
  obtain ⟨x, rfl⟩ := (homShiftEquiv _ _ m).surjective x
  rw [← homShiftEquiv_comp, ← homShiftEquiv_zero] at h' ⊢
  exact congrArg _ (by rw [← Category.assoc, hN x ((homShiftEquiv _ _ m).injective h'), zero_comp])

/-- **An invariant map comes from an object over `N`** if its image does. -/
theorem exists_eq_comp_of_pushMap {a : E ⟶ N}
    (hE : ∀ x : (e.obj O)⟦-m⟧ ⟶ g.obj (e'.obj (b.obj E)), x ≫ t.app E ≫ s.app E = x)
    {y : e'.obj O' ⟶ (e'.obj (b.obj E))⟦m⟧}
    (h : pushMap k hs i w m x = y ≫ (e'.map (b.map a ≫ w))⟦m⟧' ) :
    ∃ x' : e.obj O ⟶ (e.obj E)⟦m⟧, x = x' ≫ (e.map a)⟦m⟧' := by
  let u := universalEquiv k hs i _ y ≫ (g.commShiftIso m).hom.app _
  have hu : u ≫ (t.app E ≫ s.app E)⟦m⟧' = u := by
    obtain ⟨v, hv⟩ := (homShiftEquiv _ _ m).surjective u
    rw [← hv, ← homShiftEquiv_comp, hE]
    rfl
  have hu' : (u ≫ (t.app E)⟦m⟧' ) ≫ ((centreAverage k ρ).app _)⟦m⟧' = u ≫ (t.app E)⟦m⟧' := by
    rw [← hst, Category.assoc, ← Functor.map_comp, ← Category.assoc (t.app E), Functor.map_comp,
      ← Category.assoc, hu]
  have hz (z) : (ρ z).app _ ≫ u ≫ (t.app E)⟦m⟧' = u ≫ (t.app E)⟦m⟧' := by
    have h := congrArg (CatCenter.app · (e.obj E)) (centreAverage_mul k ρ z)
    rw [CatCenter.mul_app] at h
    rw [← (ρ z).naturality, ← hρ, ← hu', Category.assoc, ← Functor.map_comp, h]
  refine ⟨u ≫ (t.app E)⟦m⟧' , sub_eq_zero.1 (eq_zero_of_pushMap hs i hρ hst hN (fun z => ?_) ?_)⟩
  · rw [Preadditive.comp_sub, hx, ← Category.assoc, hz]
  · rw [map_sub, h, pushMap_comp, sub_eq_zero]
    congr 1
    refine (universalEquiv k hs i _).injective ?_
    have h₁ : s.app E ≫ g.map (e'.map (𝟙 (b.obj E))) = s.app E := by
      rw [e'.map_id, g.map_id]
      exact Category.comp_id _
    rw [universalEquiv_pushMap, h₁, Category.assoc, ← Functor.map_comp_assoc, ← Category.assoc, hu]
    simp [u]

end SatakeTheory.MainEquivalence

end
