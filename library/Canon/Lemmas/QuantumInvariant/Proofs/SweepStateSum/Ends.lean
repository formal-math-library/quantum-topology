/-
The coefficients of crossings and extrema in a ribbon category of modules.
-/
import Canon.Bridge.Proofs.QuantumInvariant.SweepStateSum.Coordinates
import Canon.Lemmas.Links3.Proofs.Category.LeftDuality

/-!
# Crossings and extrema in coordinates

The strands of a sliced diagram are coloured by modules with bases in a ribbon category of modules.
The coefficients of a crossing are those of a crossing of strands that point up, turned, with a
factor if both strands go to the right.  The coefficients of an extremum are powers of such factors.

## Main definitions

* `Canon.SlicedTangle.endForm`: the coordinates at an end.
* `Canon.SlicedTangle.upCoeff`: the coefficients of a crossing of two strands that point up.
* `Canon.SlicedTangle.endCoeff`: the coefficients of any crossing.
* `Canon.SlicedTangle.turnCoeff`: the coefficients of an extremum.

## Main results

* `Canon.SlicedTangle.lineCov_comp_crossing`, `Canon.SlicedTangle.lineCov_comp_cup`,
  `Canon.SlicedTangle.lineCov_comp_cap`
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u v

noncomputable section

namespace Canon.SlicedTangle

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]
  {Q : ObjectProperty (Hopf.FDRep k A)} [Q.IsMonoidal] [RightRigidCategory Q.FullSubcategory]
  [BraidedCategory Q.FullSubcategory]

variable {κ ι : Type*} {F : κ → Q.FullSubcategory}
  {p : κ → ι → Prop} [∀ i, DecidablePred (p i)] (b : ∀ i, Module.Basis {x // p i x} k (F i).obj.V)

/-- The coordinates at an end: those of the basis for an end that points up, and those of the dual
basis for an end that points down. -/
def endForm : ∀ a : TangleEnd κ, ι → (endObject F a).obj.V →ₗ[k] k
  | (i, true), x => basisForm (b i) x
  | (i, false), x => dualForm (b i) x

/-- The coefficients of a crossing of two strands that point up. -/
def upCoeff (i j : κ) (o : Bool) (x y y' x' : ι) : k :=
  formTensor (basisForm (b j) y') (basisForm (b i) x')
    ((crossing (F i) (F j) o).hom.1 (basisVec (b i) x ⊗ₜ[k] basisVec (b j) y))

/-- The coefficients of a crossing in terms of those `U` of strands that point up. -/
def endCoeff (U : κ → κ → Bool → ι → ι → ι → ι → k) (g : κ → ι → kˣ) :
    TangleEnd κ → TangleEnd κ → Bool → ι → ι → ι → ι → k
  | (i, true), (j, true), o, x, y, y', x' => U i j o x y y' x'
  | (i, false), (j, false), o, x, y, y', x' => U i j o x' y' y x
  | (i, false), (j, true), o, x, y, y', x' => U j i (!o) y x' x y'
  | (i, true), (j, false), o, x, y, y', x' => (g j y * (g j y')⁻¹ : kˣ) * U j i (!o) y' x x' y

variable [Fintype ι] [RibbonCategory Q.FullSubcategory] {g : κ → ι → kˣ}
  (hg : ∀ i x, pairFrom (U := (F i).obj.V) (V := ((F i)ᘁ : Q.FullSubcategory).obj.V)
    (RibbonCategory.leftEvaluation (F i)).hom.1 (basisVec (b i) x) =
      (g i x : k) • dualForm (b i) x)

include hg in
theorem formTensor_crossing_ends (a c : TangleEnd κ) (o : Bool) (y' x' : ι)
    (u : (endObject F a).obj.V) (w : (endObject F c).obj.V) :
    formTensor (endForm b c y') (endForm b a x')
        ((crossing (endObject F a) (endObject F c) o).hom.1 (u ⊗ₜ[k] w)) =
      ∑ x, ∑ y, endCoeff (upCoeff b) g a c o x y y' x' * (endForm b a x u * endForm b c y w) := by
  obtain ⟨i, _ | _⟩ := a <;> obtain ⟨j, _ | _⟩ := c
  · refine (formTensor_crossing_dual_left (b i) o (dualForm (b j) y') u w x').trans ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    refine (congrArg _ (formTensor_crossing_dual_left (b j) (!o) (basisForm (b i) x) w
      (basisVec (b i) x') y')).trans ?_
    rw [Finset.mul_sum, Bool.not_not]
    refine Finset.sum_congr rfl fun y _ => ?_
    exact (mul_assoc _ _ _).symm.trans (mul_comm _ _)
  · refine (formTensor_crossing_dual_left (b i) o (basisForm (b j) y') u w x').trans ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    refine (congrArg _ (apply_eq_sum (b j) (formTensor (basisForm (b i) x) (basisForm (b j) y') ∘ₗ
      (crossing (F j) (F i) (!o)).hom.1 ∘ₗ
        (TensorProduct.mk k (F j).obj.V (F i).obj.V).flip (basisVec (b i) x')) w)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _
  · refine (formTensor_crossing_dual_right (b j) o (basisForm (b i) x') w u (hg j) y').trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine (congrArg _ (apply_eq_sum (b i) (formTensor (basisForm (b i) x') (basisForm (b j) y) ∘ₗ
      (crossing (F j) (F i) (!o)).hom.1 ∘ₗ
        TensorProduct.mk k (F j).obj.V (F i).obj.V (basisVec (b j) y')) u)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine (mul_mul_mul_comm _ _ _ _).trans (congrArg _ (mul_comm _ _))
  · refine (apply_eq_sum (b i) (formTensor (basisForm (b j) y') (basisForm (b i) x') ∘ₗ
      (crossing (F i) (F j) o).hom.1 ∘ₗ (TensorProduct.mk k (F i).obj.V (F j).obj.V).flip w)
        u).trans ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    refine (congrArg (· * _) (apply_eq_sum (b j) (formTensor (basisForm (b j) y')
      (basisForm (b i) x') ∘ₗ (crossing (F i) (F j) o).hom.1 ∘ₗ
        TensorProduct.mk k (F i).obj.V (F j).obj.V (basisVec (b i) x)) w)).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => (mul_assoc _ _ _).trans (congrArg _ (mul_comm _ _))

include hg in
/-- **A crossing in coordinates.** -/
theorem lineCov_comp_crossing (a c : TangleEnd κ) (o : Bool) (x' y' : ι) :
    lineCov (endForm b) [c, a] [y', x'] ∘ₗ
        ((Generator.crossing a c o).eval F (noCouponMap F)).hom.1 =
      ∑ q : ι × ι, endCoeff (upCoeff b) g a c o q.1 q.2 y' x' •
        lineCov (endForm b) [a, c] [q.1, q.2] := by
  refine TensorProduct.ext (LinearMap.ext fun u => TensorProduct.ext' fun w (r : k) => ?_)
  have e : ((Generator.crossing a c o).eval F (noCouponMap F)).hom.1 (u ⊗ₜ[k] (w ⊗ₜ[k] r)) =
      TensorProduct.map LinearMap.id (TensorProduct.rid k (endObject F a).obj.V).symm.toLinearMap
        ((crossing (endObject F a) (endObject F c) o).hom.1 (u ⊗ₜ[k] (r • w))) := by
    cases o <;> rfl
  refine (congrArg (lineCov (endForm b) [c, a] [y', x']) e).trans
    ((LinearMap.congr_fun (formTensor_unit (endForm b c y') (endForm b a x')) _).trans
      ((formTensor_crossing_ends b hg a c o y' x' u (r • w)).trans
        (Eq.trans ?_ (LinearMap.sum_apply Finset.univ (fun q : ι × ι =>
          endCoeff (upCoeff b) g a c o q.1 q.2 y' x' • lineCov (endForm b) [a, c] [q.1, q.2])
            (u ⊗ₜ[k] (w ⊗ₜ[k] r))).symm)))
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm r]
  rfl

variable [DecidableEq ι]

/-- The coefficients of an extremum of the height. -/
def turnCoeff (p : κ → ι → Prop) [∀ i, DecidablePred (p i)] (g : κ → ι → kˣ) (i : κ) (t : ℤ)
    (x y : ι) : k :=
  if x = y ∧ p i x then ((g i x ^ (-t) : kˣ) : k) else 0

theorem sum_turnCoeff_mul (i : κ) (t : ℤ) (x : ι) (f : ι → k) :
    ∑ y, turnCoeff p g i t x y * f y = if p i x then ((g i x ^ (-t) : kˣ) : k) * f x else 0 := by
  rw [Finset.sum_eq_single x]
  · by_cases hx : p i x <;> simp [turnCoeff, hx]
  · intro y _ hy
    simp [turnCoeff, Ne.symm hy]
  · simp

omit [RibbonCategory Q.FullSubcategory] [BraidedCategory Q.FullSubcategory] in
/-- The evaluation in coordinates. -/
theorem evaluation_eq_sum (i : κ) (u : ((F i)ᘁ : Q.FullSubcategory).obj.V) (w : (F i).obj.V)
    (r : k) :
    (ε_ (F i) (F i)ᘁ).hom.1 (u ⊗ₜ[k] (r • w)) =
      ∑ x, ∑ y, turnCoeff p g i 0 x y * (dualForm (b i) x u * (basisForm (b i) y w * r)) := by
  refine (apply_eq_sum (b i) (pairFrom (U := ((F i)ᘁ : Q.FullSubcategory).obj.V)
    (V := (F i).obj.V) (ε_ (F i) (F i)ᘁ).hom.1 u) (r • w)).trans
      (Finset.sum_congr rfl fun x _ => ?_)
  rw [sum_turnCoeff_mul]
  split_ifs with hx
  · rw [neg_zero, zpow_zero, Units.val_one, one_mul, map_smul, smul_eq_mul, mul_comm r]
    rfl
  · rw [basisForm_eq_zero (b i) hx, LinearMap.zero_apply, mul_zero]

include hg in
/-- The evaluation of the opposite duality in coordinates. -/
theorem leftEvaluation_eq_sum (i : κ) (w : (F i).obj.V) (u : ((F i)ᘁ : Q.FullSubcategory).obj.V)
    (r : k) :
    (RibbonCategory.leftEvaluation (F i)).hom.1 (w ⊗ₜ[k] (r • u)) =
      ∑ x, ∑ y, turnCoeff p g i (-1) x y *
        (basisForm (b i) x w * (dualForm (b i) y u * r)) := by
  refine (LinearMap.congr_fun (pairWith_leftEvaluation (b i) (r • u) (hg i)) w).trans
    ((LinearMap.sum_apply _ _ _).trans (Finset.sum_congr rfl fun x _ => ?_))
  rw [sum_turnCoeff_mul, LinearMap.smul_apply, smul_eq_mul]
  split_ifs with hx
  · rw [neg_neg, zpow_one, map_smul, smul_eq_mul]
    ring
  · rw [basisForm_eq_zero (b i) hx, LinearMap.zero_apply, mul_zero]

omit [Fintype ι] in
include hg in
/-- **A minimum in coordinates.** -/
theorem lineCov_comp_cup (a : TangleEnd κ) (x y : ι) :
    lineCov (endForm b) [a, a.flip] [x, y] ∘ₗ
        ((Generator.cup a).eval F (noCouponMap F)).hom.1 =
      turnCoeff p g a.1 (if a.2 then 0 else 1) x y • lineCov (endForm b) [] [] := by
  refine LinearMap.ext_ring ?_
  refine (LinearMap.congr_fun (formTensor_unit (endForm b a x) (endForm b a.flip y))
    ((cupMap F a).hom.1 (1 : k))).trans ?_
  obtain ⟨i, _ | _⟩ := a
  · have h := @formTensor_coevaluation' k A _ _ _ Q _ (F i)ᘁ (F i)
      (RibbonCategory.leftExactPairing (F i)) (basisForm (b i) y) (basisVec (b i) x)
    rw [RibbonCategory.leftExactPairing_coevaluation,
      RibbonCategory.leftExactPairing_evaluation, hg, formTensor_smul_left, basisForm_basisVec,
      LinearMap.smul_apply, smul_eq_mul] at h
    refine (eq_inv_mul_iff_mul_eq₀ (g i x).ne_zero |>.2 h).trans ?_
    show _ = turnCoeff p g i 1 x y * 1
    rw [mul_one, turnCoeff, zpow_neg_one, Units.val_inv_eq_inv_val]
    by_cases hxy : x = y
    · subst hxy
      simp
    · simp [hxy, Ne.symm hxy]
  · refine (formTensor_coevaluation (F i) (F i)ᘁ (basisForm (b i) x) (basisVec (b i) y)).trans ?_
    show _ = turnCoeff p g i 0 x y * 1
    rw [basisForm_basisVec, mul_one, turnCoeff, neg_zero, zpow_zero, Units.val_one]

include hg in
/-- **A maximum in coordinates.** -/
theorem lineCov_comp_cap (a : TangleEnd κ) :
    lineCov (endForm b) [] [] ∘ₗ ((Generator.cap a).eval F (noCouponMap F)).hom.1 =
      ∑ q : ι × ι, turnCoeff p g a.1 (if a.2 then -1 else 0) q.1 q.2 •
        lineCov (endForm b) [a, a.flip] [q.1, q.2] := by
  refine TensorProduct.ext (LinearMap.ext fun u => TensorProduct.ext' fun w (r : k) => ?_)
  refine Eq.trans ?_ (LinearMap.sum_apply Finset.univ (fun q : ι × ι =>
    turnCoeff p g a.1 (if a.2 then -1 else 0) q.1 q.2 •
      lineCov (endForm b) [a, a.flip] [q.1, q.2]) (u ⊗ₜ[k] (w ⊗ₜ[k] r))).symm
  have e : ∀ q : ι × ι, (turnCoeff p g a.1 (if a.2 then -1 else 0) q.1 q.2 •
      lineCov (endForm b) [a, a.flip] [q.1, q.2]) (u ⊗ₜ[k] (w ⊗ₜ[k] r)) =
    turnCoeff p g a.1 (if a.2 then -1 else 0) q.1 q.2 *
      (endForm b a q.1 u * (endForm b a.flip q.2 w * r)) := fun q => rfl
  simp_rw [e]
  rw [Fintype.sum_prod_type]
  obtain ⟨i, _ | _⟩ := a
  · exact evaluation_eq_sum b i u w r
  · exact leftEvaluation_eq_sum b hg i u w r

end Canon.SlicedTangle

end
