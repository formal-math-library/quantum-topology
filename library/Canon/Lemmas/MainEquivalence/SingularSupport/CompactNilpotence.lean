import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Canon.Lemmas.MainEquivalence.SingularSupport.ShiftedPower
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Nilpotent endomorphisms of compact objects

Let exact functors on a triangulated category keep coproducts and detect zero objects.  An
endomorphism of some degree of a compact object is nilpotent if each functor kills a power of
it: the telescope of the endomorphism is zero.

## Main results

* `SatakeTheory.MainEquivalence.exists_shiftedPow_eq_zero`: the statement.
-/

universe w v u v' u' t

open CategoryTheory Limits Pretriangulated Triangulated.CompactThick

noncomputable section

namespace SatakeTheory.MainEquivalence

section Steps

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] {X : C} {m : ℤ} (φ : ShiftedHom X X m)

/-- The maps of the telescope of an endomorphism of degree `m`. -/
def shiftedStep (n : ℕ) : X⟦(n * m : ℤ)⟧ ⟶ X⟦((n + 1 : ℕ) * m : ℤ)⟧ :=
  ShiftedHom.comp (𝟙 (X⟦(n * m : ℤ)⟧)) φ (by push_cast; ring)

/-- The steps of the telescope compose to the shifts of the powers. -/
theorem stepTo_shiftedStep [Preadditive C] (a b : ℕ) :
    stepTo (fun n : ℕ => X⟦(n * m : ℤ)⟧) (shiftedStep φ) a (a + b) =
      ShiftedHom.comp (𝟙 (X⟦(a * m : ℤ)⟧)) (shiftedPow φ b) (by push_cast; ring) := by
  induction b with
  | zero => exact (stepTo_self _ _ _).trans (ShiftedHom.comp_mk₀_id _ _ _).symm
  | succ b ih =>
    refine (stepTo_comp _ _ (Nat.le_add_right a b)).symm.trans ?_
    rw [ih]
    refine Eq.trans ?_ (ShiftedHom.comp_assoc _ _ _
      (show (b : ℤ) * m + a * m = (a + b : ℕ) * m by push_cast; ring)
      (show m + b * m = (b + 1 : ℕ) * m by push_cast; ring)
      (show m + b * m + a * m = (a + b + 1 : ℕ) * m by push_cast; ring))
    simp [shiftedStep, ShiftedHom.comp]

end Steps

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] {W : ℕ → C}
  {s : ∀ n, W n ⟶ W (n + 1)}

/-- The shift of the coproduct of a sequence along its maps. -/
def telescopeShift (s : ∀ n, W n ⟶ W (n + 1)) : End (∐ fun n : ULift.{w} ℕ => W n.down) :=
  Sigma.desc fun n => s n.down ≫ Sigma.ι (fun n : ULift.{w} ℕ => W n.down) ⟨n.down + 1⟩

/-- The powers of the shift of a coproduct. -/
theorem ι_telescopeShift_pow (n j : ℕ) :
    Sigma.ι (fun n : ULift.{w} ℕ => W n.down) ⟨n⟩ ≫ (telescopeShift s ^ j : End _) =
      stepTo W s n (n + j) ≫ Sigma.ι (fun n : ULift.{w} ℕ => W n.down) ⟨n + j⟩ := by
  induction j with
  | zero =>
    rw [pow_zero, End.one_def, Category.comp_id]
    exact ((congrArg (· ≫ Sigma.ι (fun n : ULift.{w} ℕ => W n.down) ⟨n⟩)
      (stepTo_self W s n)).trans (Category.id_comp _)).symm
  | succ j ih =>
    rw [pow_succ', End.mul_def, reassoc_of% ih, telescopeShift, Sigma.ι_desc, ← Category.assoc,
      stepTo_comp W s (Nat.le_add_right n j)]
    rfl

/-- A functor that keeps coproducts and kills the steps of one length inverts the map of the
telescope. -/
theorem isIso_map_telescopeMap {D : Type u'} [Category.{v'} D] [Preadditive D] (F : C ⥤ D)
    [F.Additive] [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) F] {j : ℕ}
    (h : ∀ n, F.map (stepTo W s n (n + j)) = 0) : IsIso (F.map (telescopeMap.{w} W s)) := by
  have h₀ : F.map (telescopeShift.{w} s ^ j : End _) = 0 :=
    (isColimitOfPreserves F (coproductIsCoproduct fun n : ULift.{w} ℕ => W n.down)).hom_ext
      fun ⟨n⟩ => by
        refine (F.map_comp _ _).symm.trans ?_
        refine (congrArg F.map (ι_telescopeShift_pow n.down j)).trans ?_
        rw [F.map_comp, h, zero_comp, comp_zero]
  have h₁ : telescopeMap.{w} W s = 𝟙 _ - telescopeShift.{w} s :=
    Sigma.hom_ext _ _ fun n => by
      rw [telescopeMap, telescopeShift, Sigma.ι_desc, Preadditive.comp_sub, Sigma.ι_desc,
        Category.comp_id]
  have h₂ : IsNilpotent (F.mapEnd _ (telescopeShift.{w} s)) :=
    ⟨j, (map_pow (F.mapEnd _) _ j).symm.trans h₀⟩
  have h₃ := h₂.isUnit_one_sub
  rw [h₁, F.map_sub, F.map_id]
  exact (isUnit_iff_isIso _).1 h₃

/-- Maps from a compact object become zero along a sequence whose telescope is zero. -/
theorem exists_comp_stepTo_eq_zero_of_isIso [IsIso (telescopeMap.{w} W s)] {y : C}
    (hy : factorsFiniteSums.{w} C y) (f : y ⟶ W 0) : ∃ N, f ≫ stepTo W s 0 N = 0 := by
  let Y := fun n : ULift.{w} ℕ => W n.down
  let i₀ : W 0 ⟶ ∐ Y := Sigma.ι Y ⟨0⟩
  obtain ⟨t, ht⟩ := hy Y (f ≫ i₀ ≫ inv (telescopeMap W s))
  obtain ⟨N, hN⟩ := Infinite.exists_notMem_finset t
  refine ⟨N.down, ?_⟩
  have h : i₀ ≫ telescopeTo W s N.down = stepTo W s 0 N.down := Sigma.ι_desc _ _
  have hp : sigmaRestrict Y t ≫ sigmaProj Y N = 0 := by
    rw [sigmaRestrict, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Category.assoc, ι_sigmaProj_of_ne _ (ne_of_mem_of_not_mem hj hN), comp_zero]
  calc f ≫ stepTo W s 0 N.down
      = (f ≫ i₀ ≫ inv (telescopeMap W s)) ≫ telescopeMap W s ≫ telescopeTo W s N.down := by
        rw [← h]
        simp
    _ = 0 := by
        rw [telescopeMap_telescopeTo, ← ht, Category.assoc]
        exact (congrArg (_ ≫ ·) hp).trans comp_zero

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] {ι : Type t} {D : ι → Type u'} [∀ i, Category.{v'} (D i)]
  [∀ i, Preadditive (D i)] [∀ i, HasZeroObject (D i)] [∀ i, HasShift (D i) ℤ]
  [∀ i (n : ℤ), (shiftFunctor (D i) n).Additive] [∀ i, Pretriangulated (D i)] {F : ∀ i, C ⥤ D i}
  [∀ i, (F i).CommShift ℤ] [∀ i, (F i).IsTriangulated]
  [∀ i, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (F i)]

/-- **Endomorphisms of some degree of compact objects** are nilpotent if their values under exact
functors that keep coproducts and detect zero objects are. -/
theorem exists_shiftedPow_eq_zero (hF : ∀ Z, (∀ i, IsZero ((F i).obj Z)) → IsZero Z) {X : C}
    (hX : factorsFiniteSums.{w} C X) {m : ℤ} (φ : ShiftedHom X X m)
    (h : ∀ i, ∃ n, (F i).map (shiftedPow φ n) = 0) : ∃ n, shiftedPow φ n = 0 := by
  let W := fun n : ℕ => X⟦(n * m : ℤ)⟧
  obtain ⟨Z, a, b, hT⟩ := distinguished_cocone_triangle (telescopeMap.{w} W (shiftedStep φ))
  have hZ : IsZero Z := hF Z fun i => by
    refine (Triangle.isZero₃_iff_isIso₁ _ ((F i).map_distinguished _ hT)).2 ?_
    obtain ⟨n, hn⟩ := h i
    refine isIso_map_telescopeMap (F i) (j := n) fun k => ?_
    rw [stepTo_shiftedStep, ShiftedHom.comp, Category.id_comp, Functor.map_comp]
    have h₁ : (F i).map ((shiftedPow φ n)⟦(k * m : ℤ)⟧' ) = 0 := by
      rw [← cancel_mono (((F i).commShiftIso (k * m : ℤ)).hom.app _)]
      refine ((F i).commShiftIso_hom_naturality _ _).trans ?_
      rw [hn, Functor.map_zero, comp_zero, zero_comp]
    rw [h₁, zero_comp]
  have : IsIso (telescopeMap.{w} W (shiftedStep φ)) := (Triangle.isZero₃_iff_isIso₁ _ hT).1 hZ
  obtain ⟨N, hN⟩ := exists_comp_stepTo_eq_zero_of_isIso (s := shiftedStep φ) hX (shiftedPow φ 0)
  refine ⟨0 + N, ?_⟩
  rw [← zero_add N, stepTo_shiftedStep] at hN
  rw [← shiftedPow_comp]
  simpa [ShiftedHom.comp] using hN

end SatakeTheory.MainEquivalence
