/-
The cat map of the punctured torus is homotopically aperiodic.
-/
import Canon.Lemmas.FundamentalGroup.PuncturedTorusBasis
import Canon.Lemmas.GroupTheory.FreeGroup.CatMapAutomorphism
import Canon.Lemmas.Surface.HomotopicallyAperiodic.Punctured
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The cat map of the punctured torus is homotopically aperiodic

The cat map `(a, b) ↦ (a² b, a b)` is the composite of the shears `(a, b) ↦ (a b, b)` and
`(a, b) ↦ (a, a b)`.  Each shear is homotopic, through homeomorphisms of the punctured torus, to
one that keeps the base point `(-1, -1)` fixed
(`Surface.puncturedTorus.shearFst`, `Surface.puncturedTorus.shearSnd`), and the composite then
acts on the free fundamental group as `a ↦ a a b`, `b ↦ a b`.  By
`FreeGroup.CatMap.exists_isConj_zpow_commutator` only the powers of the commutator have periodic
conjugacy classes, and these are peripheral: the commutator is the boundary of the square
`[-π, π]²`, which is pushed radially into the punctured disc round the puncture.
-/

open Set Real unitInterval FundamentalGroup
open Homeomorph.IsHomotopicallyAperiodic (IsPeripheral)

namespace FundamentalGroup

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The image of the class of a loop is the class of the image loop. -/
theorem mapOfEq_fromPath_mk (f : C(X, Y)) {x : X} {y : Y} (h : f x = y) (l : Path x x) :
    mapOfEq f h (fromPath (Path.Homotopic.Quotient.mk l)) =
      fromPath (Path.Homotopic.Quotient.mk ((l.map f.continuous).cast h.symm h.symm)) := by
  rw [mapOfEq_apply]
  rfl

/-- The homomorphism of a composite is the composite of the homomorphisms. -/
theorem mapOfEq_comp_apply (g : C(Y, Z)) (f : C(X, Y)) (k : C(X, Z)) (hk : ∀ x, k x = g (f x))
    {x : X} {y : Y} {z : Z} (hf : f x = y) (hg : g y = z) (h : k x = z)
    (γ : FundamentalGroup X x) :
    mapOfEq k h γ = mapOfEq g hg (mapOfEq f hf γ) := by
  induction γ using Quotient.inductionOn with
  | _ l =>
    show mapOfEq k h (fromPath (Path.Homotopic.Quotient.mk l)) =
      mapOfEq g hg (mapOfEq f hf (fromPath (Path.Homotopic.Quotient.mk l)))
    rw [mapOfEq_fromPath_mk, mapOfEq_fromPath_mk, mapOfEq_fromPath_mk]
    exact congrArg (fun p => fromPath (Path.Homotopic.Quotient.mk p))
      (Path.ext (funext fun t => hk (l t)))

/-- A change of base point of the image along any path is conjugate to the image at the given
base point. -/
theorem isConj_mapOfEq (f : C(X, Y)) {x : X} {y : Y} (h : f x = y) (p : Path (f x) y)
    (γ : FundamentalGroup X x) :
    IsConj (fundamentalGroupMulEquivOfPath p (map f x γ)) (mapOfEq f h γ) := by
  subst h
  have e : mapOfEq f (rfl : f x = f x) γ = map f x γ := by
    simp [mapOfEq]
  rw [e, fundamentalGroupMulEquivOfPath_loop, MulAut.conj_apply]
  exact (isConj_iff.2 ⟨_, rfl⟩).symm

/-- The class of a concatenation is the product, the path run first written last. -/
theorem fromPath_trans_eq_mul {x : X} (p q : Path x x) :
    fromPath (Path.Homotopic.Quotient.mk (p.trans q)) =
      fromPath (Path.Homotopic.Quotient.mk q) * fromPath (Path.Homotopic.Quotient.mk p) :=
  rfl

/-- The class of a reversed loop is the inverse. -/
theorem fromPath_symm_eq_inv {x : X} (p : Path x x) :
    fromPath (Path.Homotopic.Quotient.mk p.symm) =
      (fromPath (Path.Homotopic.Quotient.mk p))⁻¹ :=
  rfl

end FundamentalGroup

namespace Surface.puncturedTorus

/-- The map of the circle `b ↦ b · exp (u · |arg b|)`: for `u = 0` the identity, for `u = 1` a
map of degree one which is constant on the lower half circle. -/
noncomputable def twist (u : ℝ) (b : Circle) : Circle :=
  b * Circle.exp (u * arccos (b : ℂ).re)

/-- The twist is continuous in both variables. -/
theorem continuous_twist : Continuous fun p : ℝ × Circle => twist p.1 p.2 := by
  unfold twist
  fun_prop

/-- The twist fixes `1`. -/
@[simp] theorem twist_one (u : ℝ) : twist u 1 = 1 := by simp [twist]

/-- The twist with parameter `0` is the identity. -/
@[simp] theorem twist_zero (b : Circle) : twist 0 b = b := by simp [twist]

/-- The twist in angles. -/
theorem twist_exp (u : ℝ) {x : ℝ} (hx : |x| ≤ π) :
    twist u (Circle.exp x) = Circle.exp (x + u * |x|) := by
  rw [twist, re_exp, ← cos_abs x, arccos_cos (abs_nonneg x) hx, ← Circle.exp_add]

/-- The shear `(a, b) ↦ (a · twist u b, b)` of the punctured torus. -/
noncomputable def shearFst (u : ℝ) : puncturedTorus ≃ₜ puncturedTorus where
  toFun p := ⟨(p.1.1 * twist u p.1.2, p.1.2), fun h => by
    have h2 : p.1.2 = 1 := congrArg Prod.snd h
    have h1 : p.1.1 * twist u p.1.2 = 1 := congrArg Prod.fst h
    rw [h2, twist_one, mul_one] at h1
    exact p.2 (Prod.ext h1 h2)⟩
  invFun p := ⟨(p.1.1 * (twist u p.1.2)⁻¹, p.1.2), fun h => by
    have h2 : p.1.2 = 1 := congrArg Prod.snd h
    have h1 : p.1.1 * (twist u p.1.2)⁻¹ = 1 := congrArg Prod.fst h
    rw [h2, twist_one, inv_one, mul_one] at h1
    exact p.2 (Prod.ext h1 h2)⟩
  left_inv p := Subtype.ext (Prod.ext (by simp) rfl)
  right_inv p := Subtype.ext (Prod.ext (by simp) rfl)
  continuous_toFun := by
    have := continuous_twist
    exact Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := by
    have := continuous_twist
    exact Continuous.subtype_mk (by fun_prop) _

/-- The shear `(a, b) ↦ (a, b · twist (-u) a)` of the punctured torus. -/
noncomputable def shearSnd (u : ℝ) : puncturedTorus ≃ₜ puncturedTorus where
  toFun p := ⟨(p.1.1, p.1.2 * twist (-u) p.1.1), fun h => by
    have h1 : p.1.1 = 1 := congrArg Prod.fst h
    have h2 : p.1.2 * twist (-u) p.1.1 = 1 := congrArg Prod.snd h
    rw [h1, twist_one, mul_one] at h2
    exact p.2 (Prod.ext h1 h2)⟩
  invFun p := ⟨(p.1.1, p.1.2 * (twist (-u) p.1.1)⁻¹), fun h => by
    have h1 : p.1.1 = 1 := congrArg Prod.fst h
    have h2 : p.1.2 * (twist (-u) p.1.1)⁻¹ = 1 := congrArg Prod.snd h
    rw [h1, twist_one, inv_one, mul_one] at h2
    exact p.2 (Prod.ext h1 h2)⟩
  left_inv p := Subtype.ext (Prod.ext rfl (by simp))
  right_inv p := Subtype.ext (Prod.ext rfl (by simp))
  continuous_toFun := by
    have := continuous_twist
    exact Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := by
    have := continuous_twist
    exact Continuous.subtype_mk (by fun_prop) _

/-- The values of the first shear. -/
theorem coe_shearFst (u : ℝ) (p : puncturedTorus) :
    (shearFst u p : Circle × Circle) = (p.1.1 * twist u p.1.2, p.1.2) :=
  rfl

/-- The values of the second shear. -/
theorem coe_shearSnd (u : ℝ) (p : puncturedTorus) :
    (shearSnd u p : Circle × Circle) = (p.1.1, p.1.2 * twist (-u) p.1.1) :=
  rfl

/-- The cat map moved by a homotopy to fix the base point. -/
noncomputable def catMapBased : puncturedTorus ≃ₜ puncturedTorus :=
  shearFst 1 * shearSnd 1

/-- The cat map is homotopic to the based cat map. -/
theorem homotopic_catMapBased :
    (catMap : C(puncturedTorus, puncturedTorus)).Homotopic
      (catMapBased : C(puncturedTorus, puncturedTorus)) := by
  have := continuous_twist
  refine ⟨{ toFun := fun x => shearFst x.1 (shearSnd x.1 x.2)
            continuous_toFun := continuous_induced_rng.2 ?_
            map_zero_left := fun p => Subtype.ext ?_
            map_one_left := fun p => rfl }⟩
  · simp only [Function.comp_def, coe_shearFst, coe_shearSnd]
    fun_prop
  · show _ = Torus.catMap p.1
    show (shearFst ((0 : I) : ℝ) (shearSnd ((0 : I) : ℝ) p) : Circle × Circle) =
      (p.1.1 ^ 2 * p.1.2, p.1.1 * p.1.2)
    simp only [coe_shearFst, coe_shearSnd, Set.Icc.coe_zero, neg_zero, twist_zero]
    exact Prod.ext (by rw [pow_two, mul_comm p.1.2, mul_assoc]) (mul_comm _ _)

/-- The base point is fixed by the first shear. -/
theorem shearFst_basePoint : shearFst 1 basePoint = basePoint := by
  refine Subtype.ext (Prod.ext ?_ rfl)
  show Circle.exp π * twist 1 (Circle.exp π) = Circle.exp π
  rw [twist_exp 1 (abs_of_pos pi_pos).le, abs_of_pos pi_pos, one_mul, ← two_mul,
    Circle.exp_two_pi, mul_one]

/-- The base point is fixed by the second shear. -/
theorem shearSnd_basePoint : shearSnd 1 basePoint = basePoint := by
  refine Subtype.ext (Prod.ext rfl ?_)
  show Circle.exp π * twist (-1) (Circle.exp π) = Circle.exp π
  rw [twist_exp (-1) (abs_of_pos pi_pos).le, abs_of_pos pi_pos, neg_one_mul, add_neg_cancel,
    Circle.exp_zero, mul_one]

/-- A segment of length `2π` parallel to the first axis at an odd height lifts the first
coordinate circle. -/
theorem isLift_loopFst {s s' t : ℝ} (hs : Circle.exp s = Circle.exp π)
    (ht : Circle.exp t = Circle.exp π)
    (hs' : s' = s + 2 * π) : IsLift loopFst (Path.segment (s, t) (s', t)) := fun x => by
  show expPair (Path.segment (π, π) (3 * π, π) x) = expPair (Path.segment (s, t) (s', t) x)
  rw [segment_coord, segment_coord]
  subst hs'
  refine Prod.ext ?_ ?_
  · show Circle.exp _ = Circle.exp _
    rw [show (1 - (x : ℝ)) * π + x * (3 * π) = π + x * (2 * π) by ring,
      show (1 - (x : ℝ)) * s + x * (s + 2 * π) = s + x * (2 * π) by ring, Circle.exp_add,
      Circle.exp_add, hs]
  · show Circle.exp _ = Circle.exp _
    rw [← add_mul, ← add_mul, sub_add_cancel, one_mul, one_mul, ht]

/-- A segment of length `2π` parallel to the second axis at an odd abscissa lifts the second
coordinate circle. -/
theorem isLift_loopSnd {s s' t : ℝ} (hs : Circle.exp s = Circle.exp π)
    (ht : Circle.exp t = Circle.exp π)
    (hs' : s' = s + 2 * π) : IsLift loopSnd (Path.segment (t, s) (t, s')) := fun x => by
  show expPair (Path.segment (π, π) (π, 3 * π) x) = expPair (Path.segment (t, s) (t, s') x)
  rw [segment_coord, segment_coord]
  subst hs'
  refine Prod.ext ?_ ?_
  · show Circle.exp _ = Circle.exp _
    rw [← add_mul, ← add_mul, sub_add_cancel, one_mul, one_mul, ht]
  · show Circle.exp _ = Circle.exp _
    rw [show (1 - (x : ℝ)) * π + x * (3 * π) = π + x * (2 * π) by ring,
      show (1 - (x : ℝ)) * s + x * (s + 2 * π) = s + x * (2 * π) by ring, Circle.exp_add,
      Circle.exp_add, hs]

/-- The lift of `loopSnd` followed by `loopFst` along two sides of a square. -/
noncomputable def corner : Path ((π, π) : ℝ × ℝ) (3 * π, 3 * π) :=
  (Path.segment (π, π) (π, 3 * π)).trans (Path.segment (π, 3 * π) (3 * π, 3 * π))

/-- The corner lifts the concatenation. -/
theorem isLift_corner : IsLift (loopSnd.trans loopFst) corner :=
  (isLift_loopSnd rfl rfl (by ring)).trans
    (isLift_loopFst rfl exp_three_pi (by ring))

/-- The values of the corner. -/
theorem corner_apply (t : I) :
    corner t = if (t : ℝ) ≤ 1 / 2 then (π, π + 4 * π * t)
      else (π + 2 * π * (2 * t - 1), 3 * π) := by
  rw [corner, Path.trans_apply]
  split_ifs <;> rw [segment_coord] <;> refine Prod.ext ?_ ?_ <;> simp <;> ring

/-- The first shear carries the second coordinate circle to a loop homotopic to that circle
followed by the first. -/
theorem homotopic_shearFst_loopSnd :
    ((loopSnd.map (shearFst 1).continuous).cast shearFst_basePoint.symm
      shearFst_basePoint.symm).Homotopic (loopSnd.trans loopFst) := by
  have hpi := pi_pos
  let C : Path ((π, π) : ℝ × ℝ) (3 * π, 3 * π) :=
    { toFun := fun t => (π + (2 * π * t - π) + |2 * π * (t : ℝ) - π|, π + 2 * π * t)
      continuous_toFun := by fun_prop
      source' := by simp [abs_of_pos hpi]
      target' := by
        refine Prod.ext ?_ ?_ <;> simp
        · rw [abs_of_pos (by linarith)]; ring
        · ring }
  have hC : IsLift ((loopSnd.map (shearFst 1).continuous).cast shearFst_basePoint.symm
      shearFst_basePoint.symm) C := fun t => by
    have h0 := t.2.1
    have h1 := t.2.2
    have e : (loopSnd t : Circle × Circle) = expPair (π, π + 2 * π * t) := by
      show expPair (Path.segment (π, π) (π, 3 * π) t) = _
      rw [segment_coord]
      congr 2 <;> ring
    show (shearFst 1 (loopSnd t) : Circle × Circle) = expPair (C t)
    rw [coe_shearFst, e]
    refine Prod.ext ?_ rfl
    show Circle.exp π * twist 1 (Circle.exp (π + 2 * π * t)) = _
    rw [show Circle.exp (π + 2 * π * t) = Circle.exp (2 * π * t - π) from
        Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩,
      twist_exp 1 (abs_le.2 ⟨by nlinarith, by nlinarith⟩), ← Circle.exp_add, one_mul, ← add_assoc]
    rfl
  refine homotopic_of_lifts hC isLift_corner fun t s hs => ?_
  have h0 := t.2.1
  have h1 := t.2.2
  rw [corner_apply]
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · rw [if_pos ht]
    refine ne_one_of_fst ?_
    show Circle.exp ((1 - s) * (π + (2 * π * t - π) + |2 * π * (t : ℝ) - π|) + s * π) ≠ 1
    rw [abs_of_nonpos (by nlinarith), show (1 - s) * (π + (2 * π * (t : ℝ) - π) +
      -(2 * π * (t : ℝ) - π)) + s * π = π by ring]
    exact exp_ne_one_of_mem hpi (by linarith)
  · rw [if_neg ht]
    refine ne_one_of_snd (exp_ne_one 1 ?_ ?_)
    · show _ < (1 - s) * (π + 2 * π * t) + s * (3 * π)
      push_cast
      have h2 : 0 < 2 * π * (t : ℝ) - π := by nlinarith [not_le.1 ht]
      rcases hs.1.eq_or_lt with h | h
      · rw [← h]; linarith
      · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) h2.le, mul_pos h hpi]
    · show (1 - s) * (π + 2 * π * t) + s * (3 * π) < _
      push_cast
      nlinarith [hs.1, hs.2, mul_le_mul_of_nonneg_left h1 hpi.le]

/-- The second shear carries the first coordinate circle to a loop homotopic to the second
circle followed by the first. -/
theorem homotopic_shearSnd_loopFst :
    ((loopFst.map (shearSnd 1).continuous).cast shearSnd_basePoint.symm
      shearSnd_basePoint.symm).Homotopic (loopSnd.trans loopFst) := by
  have hpi := pi_pos
  let C : Path ((π, π) : ℝ × ℝ) (3 * π, 3 * π) :=
    { toFun := fun t => (π + 2 * π * t, 3 * π + (2 * π * t - π) - |2 * π * (t : ℝ) - π|)
      continuous_toFun := by fun_prop
      source' := by simp [abs_of_pos hpi]; ring
      target' := by
        refine Prod.ext ?_ ?_ <;> simp
        · ring
        · rw [abs_of_pos (by linarith)]; ring }
  have hC : IsLift ((loopFst.map (shearSnd 1).continuous).cast shearSnd_basePoint.symm
      shearSnd_basePoint.symm) C := fun t => by
    have h0 := t.2.1
    have h1 := t.2.2
    have e : (loopFst t : Circle × Circle) = expPair (π + 2 * π * t, π) := by
      show expPair (Path.segment (π, π) (3 * π, π) t) = _
      rw [segment_coord]
      congr 2 <;> ring
    show (shearSnd 1 (loopFst t) : Circle × Circle) = expPair (C t)
    rw [coe_shearSnd, e]
    refine Prod.ext rfl ?_
    show Circle.exp π * twist (-1) (Circle.exp (π + 2 * π * t)) =
      Circle.exp (3 * π + (2 * π * t - π) - |2 * π * (t : ℝ) - π|)
    rw [show Circle.exp (π + 2 * π * t) = Circle.exp (2 * π * t - π) from
        Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩,
      twist_exp (-1) (abs_le.2 ⟨by nlinarith, by nlinarith⟩), ← Circle.exp_add]
    exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
  refine homotopic_of_lifts hC isLift_corner fun t s hs => ?_
  have h0 := t.2.1
  rw [corner_apply]
  have key : ∀ x : ℝ, x = 3 * π → Circle.exp x ≠ 1 := fun x hx => by
    rw [hx, exp_three_pi]
    exact exp_ne_one_of_mem hpi (by linarith)
  rcases lt_trichotomy (t : ℝ) (1 / 2) with ht | ht | ht
  · rw [if_pos ht.le]
    refine ne_one_of_fst (exp_ne_one_of_mem ?_ ?_)
    · show 0 < (1 - s) * (π + 2 * π * t) + s * π
      nlinarith [hs.1, hs.2, mul_nonneg hpi.le h0]
    · show (1 - s) * (π + 2 * π * t) + s * π < 2 * π
      nlinarith [hs.1, hs.2, mul_lt_mul_of_pos_left ht hpi, mul_nonneg hpi.le h0,
        mul_nonneg (mul_nonneg hpi.le h0) hs.1]
  · rw [if_pos ht.le]
    refine ne_one_of_snd (key _ ?_)
    show (1 - s) * (3 * π + (2 * π * t - π) - |2 * π * (t : ℝ) - π|) + s * (π + 4 * π * t) = 3 * π
    rw [ht, show 2 * π * (1 / 2 : ℝ) - π = 0 by ring, abs_zero]
    ring
  · rw [if_neg (not_le.2 ht)]
    refine ne_one_of_snd (key _ ?_)
    show (1 - s) * (3 * π + (2 * π * t - π) - |2 * π * (t : ℝ) - π|) + s * (3 * π) = 3 * π
    rw [abs_of_pos (by nlinarith)]
    ring

/-- The class of the first coordinate circle. -/
noncomputable def classFst : FundamentalGroup puncturedTorus basePoint :=
  fromPath (Path.Homotopic.Quotient.mk loopFst)

/-- The class of the second coordinate circle. -/
noncomputable def classSnd : FundamentalGroup puncturedTorus basePoint :=
  fromPath (Path.Homotopic.Quotient.mk loopSnd)

/-- The base point is fixed by the based cat map. -/
theorem catMapBased_basePoint : catMapBased basePoint = basePoint := by
  show shearFst 1 (shearSnd 1 basePoint) = basePoint
  rw [shearSnd_basePoint, shearFst_basePoint]

/-- The action of the based cat map on the two classes: `a ↦ a a b`, `b ↦ a b`. -/
theorem mapOfEq_catMapBased :
    mapOfEq (catMapBased : C(puncturedTorus, puncturedTorus)) catMapBased_basePoint classFst =
        classFst * classFst * classSnd ∧
      mapOfEq (catMapBased : C(puncturedTorus, puncturedTorus)) catMapBased_basePoint classSnd =
        classFst * classSnd := by
  have h : ∀ γ, mapOfEq (catMapBased : C(puncturedTorus, puncturedTorus)) catMapBased_basePoint γ =
      mapOfEq (shearFst 1 : C(puncturedTorus, puncturedTorus)) shearFst_basePoint
        (mapOfEq (shearSnd 1 : C(puncturedTorus, puncturedTorus)) shearSnd_basePoint γ) :=
    fun γ => mapOfEq_comp_apply (shearFst 1 : C(puncturedTorus, puncturedTorus))
      (shearSnd 1 : C(puncturedTorus, puncturedTorus)) _ (fun _ => Homeomorph.mul_apply _ _ _)
      shearSnd_basePoint shearFst_basePoint catMapBased_basePoint γ
  have hπ : |π| ≤ π := (abs_of_pos pi_pos).le
  have hLa : mapOfEq (shearFst 1 : C(puncturedTorus, puncturedTorus)) shearFst_basePoint classFst =
      classFst := by
    rw [classFst, mapOfEq_fromPath_mk]
    refine congrArg (fun p => fromPath (Path.Homotopic.Quotient.mk p)) ?_
    refine Path.ext (funext fun t => Subtype.ext ?_)
    show (shearFst 1 (loopFst t) : Circle × Circle) = loopFst t
    rw [coe_shearFst]
    have e : (loopFst t : Circle × Circle).2 = Circle.exp π := by
      show Circle.exp (Path.segment (π, π) (3 * π, π) t).2 = _
      rw [segment_coord, ← add_mul, sub_add_cancel, one_mul]
    rw [e, twist_exp 1 hπ, abs_of_pos pi_pos, one_mul, ← two_mul, Circle.exp_two_pi, mul_one, ← e]
  have hRb : mapOfEq (shearSnd 1 : C(puncturedTorus, puncturedTorus)) shearSnd_basePoint classSnd =
      classSnd := by
    rw [classSnd, mapOfEq_fromPath_mk]
    refine congrArg (fun p => fromPath (Path.Homotopic.Quotient.mk p)) ?_
    refine Path.ext (funext fun t => Subtype.ext ?_)
    show (shearSnd 1 (loopSnd t) : Circle × Circle) = loopSnd t
    rw [coe_shearSnd]
    have e : (loopSnd t : Circle × Circle).1 = Circle.exp π := by
      show Circle.exp (Path.segment (π, π) (π, 3 * π) t).1 = _
      rw [segment_coord, ← add_mul, sub_add_cancel, one_mul]
    rw [e, twist_exp (-1) hπ, abs_of_pos pi_pos, neg_one_mul, add_neg_cancel, Circle.exp_zero,
      mul_one, ← e]
  have hLb : mapOfEq (shearFst 1 : C(puncturedTorus, puncturedTorus)) shearFst_basePoint classSnd =
      classFst * classSnd := by
    rw [classSnd, mapOfEq_fromPath_mk, classFst, ← fromPath_trans_eq_mul]
    exact congrArg fromPath (Path.Homotopic.Quotient.eq.2 homotopic_shearFst_loopSnd)
  have hRa : mapOfEq (shearSnd 1 : C(puncturedTorus, puncturedTorus)) shearSnd_basePoint classFst =
      classFst * classSnd := by
    rw [classFst, mapOfEq_fromPath_mk, classSnd, ← fromPath_trans_eq_mul]
    exact congrArg fromPath (Path.Homotopic.Quotient.eq.2 homotopic_shearSnd_loopFst)
  refine ⟨?_, ?_⟩
  · rw [h, hRa, map_mul, hLa, hLb, mul_assoc]
  · rw [h, hRb, hLb]

/-! ### The commutator is peripheral -/

/-- The closed square of half side `π` without its centre, in which the segments of the radial
homotopy run. -/
def InBox (v : ℝ × ℝ) : Prop := v ≠ 0 ∧ |v.1| ≤ π ∧ |v.2| ≤ π

/-- A point of the square other than the centre is not sent to the puncture, nor is any of its
positive multiples by factors at most one. -/
theorem InBox.expPair_smul_ne_one {v : ℝ × ℝ} (hv : InBox v) {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) :
    expPair (r • v) ≠ 1 := by
  obtain ⟨hne, h2, h3⟩ := hv
  have hle : ∀ x : ℝ, |x| ≤ π → |r * x| ≤ π := fun x hx => by
    rw [abs_mul, abs_of_pos h0]
    exact (mul_le_of_le_one_left (abs_nonneg x) h1).trans hx
  by_cases h : v.1 = 0
  · have h' : v.2 ≠ 0 := fun e => hne (Prod.ext h e)
    exact ne_one_of_snd (exp_ne_one_of_abs_le (mul_ne_zero h0.ne' h') (hle _ h3))
  · exact ne_one_of_fst (exp_ne_one_of_abs_le (mul_ne_zero h0.ne' h) (hle _ h2))

/-- The lift of the commutator: the boundary of the square, clockwise from `(π, π)`. -/
noncomputable def boundary : Path ((π, π) : ℝ × ℝ) (π, π) :=
  (Path.segment (π, -π) (π, π)).symm.trans
    ((Path.segment (-π, -π) (π, -π)).symm.trans
      ((Path.segment (-π, -π) (-π, π)).trans (Path.segment (-π, π) (π, π))))

/-- The boundary of the square lies in the square and misses the centre. -/
theorem inBox_boundary (t : I) : InBox (boundary t) := by
  have hpi := pi_pos
  have hedge : ∀ x : I, |(1 - (x : ℝ)) * (-π) + x * π| ≤ π := fun x =>
    abs_le.2 ⟨by nlinarith [x.2.1, x.2.2], by nlinarith [x.2.1, x.2.2]⟩
  have hcst : ∀ x : I, ∀ c : ℝ, |c| = π → (1 - (x : ℝ)) * c + x * c ≠ 0 ∧
      |(1 - (x : ℝ)) * c + x * c| ≤ π := fun x c hc => by
    rw [← add_mul, sub_add_cancel, one_mul, ← abs_ne_zero, hc]
    exact ⟨hpi.ne', le_rfl⟩
  have h1 : ∀ x c, |c| = π → InBox (Path.segment (c, -π) (c, π) x) := fun x c hc => by
    rw [segment_coord]
    exact ⟨fun h => (hcst x c hc).1 (congrArg Prod.fst h), (hcst x c hc).2, hedge x⟩
  have h2 : ∀ x c, |c| = π → InBox (Path.segment (-π, c) (π, c) x) := fun x c hc => by
    rw [segment_coord]
    exact ⟨fun h => (hcst x c hc).1 (congrArg Prod.snd h), hedge x, (hcst x c hc).2⟩
  have hm : |-π| = π := by rw [abs_neg, abs_of_pos hpi]
  have hp : |π| = π := abs_of_pos hpi
  rw [boundary, Path.trans_apply]
  split_ifs
  · exact h1 _ π hp
  rw [Path.trans_apply]
  split_ifs
  · exact h2 _ (-π) hm
  rw [Path.trans_apply]
  split_ifs
  · exact h1 _ (-π) hm
  · exact h2 _ π hp

/-- Every power of the commutator of the two classes is peripheral. -/
theorem isPeripheral_commutator_zpow (m : ℤ) :
    IsPeripheral ((classFst * classSnd * classFst⁻¹ * classSnd⁻¹) ^ m) := by
  have hpi := pi_pos
  set r : ℝ := (2 * π)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith [two_le_pi])
  have hdisc : ∀ v : ℝ × ℝ, InBox v →
      (⟨r * v.1, r * v.2⟩ : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 \ {0} := by
    rintro ⟨a, b⟩ ⟨hne, h1, h2⟩
    refine ⟨mem_closedBall_zero_iff.2 ?_, fun h => hne ?_⟩
    · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      show |r * a| + |r * b| ≤ 1
      rw [abs_mul, abs_mul, abs_of_pos hr0, ← mul_add, hr, inv_mul_le_one₀ (by linarith)]
      linarith
    · have h' : (⟨r * a, r * b⟩ : ℂ) = 0 := h
      exact Prod.ext ((mul_eq_zero.1 (congrArg Complex.re h')).resolve_left hr0.ne')
        ((mul_eq_zero.1 (congrArg Complex.im h')).resolve_left hr0.ne')
  let cusp : C(↥(Metric.closedBall (0 : ℂ) 1 \ {0}), puncturedTorus) :=
    ⟨cuspDisc, isClosedEmbedding_cuspDisc.continuous⟩
  have hcorner : InBox ((π, π) : ℝ × ℝ) := boundary.source ▸ inBox_boundary 0
  let w₀ : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) := ⟨_, hdisc _ hcorner⟩
  let δ : Path w₀ w₀ :=
    { toFun := fun t => ⟨_, hdisc _ (inBox_boundary t)⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have h : Continuous fun t : I =>
            Complex.equivRealProdCLM.symm (r * (boundary t).1, r * (boundary t).2) := by fun_prop
        exact h.congr fun t => Complex.ext (by simp) (by simp)
      source' := Subtype.ext (by simp [boundary.source, w₀])
      target' := Subtype.ext (by simp [boundary.target, w₀]) }
  have hlift : IsLift (δ.map cusp.continuous) (boundary.map (continuous_const_smul r)) :=
    fun t => rfl
  have hseg : ∀ t : I, expPair (Path.segment ((π, π) : ℝ × ℝ) (r • (π, π)) t) ≠ 1 := fun t => by
    rw [Path.segment_apply, AffineMap.lineMap_apply_module, smul_smul, ← add_smul]
    exact hcorner.expPair_smul_ne_one (by nlinarith [t.2.1, t.2.2]) (by nlinarith [t.2.1, t.2.2])
  let q : Path basePoint (cusp w₀) :=
    pathOfLift (Path.segment ((π, π) : ℝ × ℝ) (r • (π, π))) hseg rfl rfl
  have hq : IsLift q (Path.segment ((π, π) : ℝ × ℝ) (r • (π, π))) := isLift_pathOfLift _ _ _ _
  let sq : Path basePoint basePoint :=
    loopSnd.symm.trans (loopFst.symm.trans (loopSnd.trans loopFst))
  have hsq : IsLift sq boundary :=
    (isLift_loopSnd exp_neg_pi rfl (by ring)).symm.trans
      ((isLift_loopFst exp_neg_pi exp_neg_pi (by ring)).symm.trans
        ((isLift_loopSnd exp_neg_pi exp_neg_pi (by ring)).trans
          (isLift_loopFst exp_neg_pi rfl (by ring))))
  have hhom : sq.Homotopic (q.trans ((δ.map cusp.continuous).trans q.symm)) := by
    have h1 : sq.Homotopic ((Path.refl _).trans (sq.trans (Path.refl _))) :=
      (Path.Homotopic.refl_trans sq).symm.trans
        ((Path.Homotopic.refl _).hcomp (Path.Homotopic.trans_refl sq).symm)
    refine h1.trans (homotopic_of_lifts ((isLift_refl rfl).trans (hsq.trans (isLift_refl rfl)))
      (hq.trans (hlift.trans hq.symm)) fun t s hs => ?_)
    have key : ∀ z : ℝ × ℝ, InBox z → ∀ μ : ℝ, 0 < μ → μ ≤ 1 →
        expPair ((1 - s) • z + s • (μ • z)) ≠ 1 := fun z hz μ h0 h1 => by
      rw [smul_smul, ← add_smul]
      refine hz.expPair_smul_ne_one ?_ (by nlinarith [hs.1, hs.2])
      rcases hs.1.eq_or_lt with h | h
      · rw [← h]; norm_num
      · nlinarith [hs.2, mul_pos h h0]
    have hend : ∀ x : I, ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧
        Path.segment ((π, π) : ℝ × ℝ) (r • (π, π)) x = μ • (π, π) := fun x =>
      ⟨1 - x + x * r, by nlinarith [x.2.1, x.2.2], by nlinarith [x.2.1, x.2.2], by
        rw [Path.segment_apply, AffineMap.lineMap_apply_module, smul_smul, ← add_smul]⟩
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · obtain ⟨μ, h0, h1, e⟩ := hend ⟨2 * t, _⟩
      rw [e, Path.refl_apply]
      exact key _ hcorner μ h0 h1
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact key _ (inBox_boundary _) r hr0 hr1
    · rw [Path.symm_apply, Path.refl_apply]
      obtain ⟨μ, h0, h1, e⟩ := hend (σ _)
      rw [Function.comp_apply, e]
      exact key _ hcorner μ h0 h1
  have hC : classFst * classSnd * classFst⁻¹ * classSnd⁻¹ =
      fundamentalGroupMulEquivOfPath q.symm
        (map cusp w₀ (fromPath (Path.Homotopic.Quotient.mk δ))) := by
    rw [fundamentalGroupMulEquivOfPath_apply, Path.symm_symm,
      show classFst * classSnd * classFst⁻¹ * classSnd⁻¹ =
        fromPath (Path.Homotopic.Quotient.mk sq) by
          rw [classFst, classSnd, fromPath_trans_eq_mul, fromPath_trans_eq_mul, fromPath_trans_eq_mul,
            fromPath_symm_eq_inv, fromPath_symm_eq_inv],
      Path.Homotopic.Quotient.eq.2 hhom]
    rfl
  rw [hC, ← map_zpow, ← map_zpow, isPeripheral_mulEquivOfPath_iff]
  obtain ⟨c, hc⟩ := exists_representsLoop_self ((fromPath (Path.Homotopic.Quotient.mk δ)) ^ m)
  exact isPeripheral_of_representsLoop_cuspDisc (fun z => ⟨c z, rfl⟩) (hc.map cusp)

/-! ### Aperiodicity -/

/-- The powers of the based cat map fix the base point. -/
theorem catMapBased_pow_basePoint (n : ℕ) : (catMapBased ^ n) basePoint = basePoint := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Homeomorph.mul_apply, ih, catMapBased_basePoint]

/-- The powers of the based cat map act by the powers of its action. -/
theorem mapOfEq_catMapBased_pow (n : ℕ) (h : (catMapBased ^ n) basePoint = basePoint)
    (γ : FundamentalGroup puncturedTorus basePoint) :
    mapOfEq ((catMapBased ^ n : puncturedTorus ≃ₜ puncturedTorus) :
        C(puncturedTorus, puncturedTorus)) h γ =
      (mapOfEq (catMapBased : C(puncturedTorus, puncturedTorus)) catMapBased_basePoint)^[n] γ := by
  induction n generalizing γ with
  | zero =>
    induction γ using Quotient.inductionOn with
    | _ l =>
      refine (mapOfEq_fromPath_mk _ _ l).trans ?_
      exact congrArg (fun p => fromPath (Path.Homotopic.Quotient.mk p))
        (Path.ext (funext fun t => rfl))
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih (catMapBased_pow_basePoint n) γ]
    exact mapOfEq_comp_apply _ _ _
      (fun z => by
        show (catMapBased ^ (n + 1)) z = catMapBased ((catMapBased ^ n) z)
        rw [pow_succ', Homeomorph.mul_apply])
      (catMapBased_pow_basePoint n) catMapBased_basePoint h γ

/-- **The cat map of the punctured torus is homotopically aperiodic.** -/
theorem isHomotopicallyAperiodic_catMap : catMap.IsHomotopicallyAperiodic := by
  rw [Homeomorph.isHomotopicallyAperiodic_congr homotopic_catMapBased,
    Homeomorph.isHomotopicallyAperiodic_iff_basePoint _ basePoint]
  obtain ⟨ψ, ha, hb⟩ := exists_mulEquiv_freeGroup
  let Φ := mapOfEq (catMapBased : C(puncturedTorus, puncturedTorus)) catMapBased_basePoint
  have hΦ : ∀ γ, ψ (Φ γ) = FreeGroup.CatMap.endo (ψ γ) := by
    have e : (ψ.toMonoidHom.comp Φ).comp ψ.symm.toMonoidHom = FreeGroup.CatMap.endo := by
      have ha' : ψ.symm (FreeGroup.of 0) = classFst := ψ.symm_apply_eq.2 ha.symm
      have hb' : ψ.symm (FreeGroup.of 1) = classSnd := ψ.symm_apply_eq.2 hb.symm
      refine FreeGroup.ext_hom _ _ fun i => ?_
      fin_cases i
      · show ψ (Φ (ψ.symm (FreeGroup.of 0))) = FreeGroup.CatMap.endo (FreeGroup.of 0)
        rw [ha', mapOfEq_catMapBased.1, map_mul, map_mul, FreeGroup.CatMap.endo_of_zero]
        rw [classFst, classSnd, ha, hb]
      · show ψ (Φ (ψ.symm (FreeGroup.of 1))) = FreeGroup.CatMap.endo (FreeGroup.of 1)
        rw [hb', mapOfEq_catMapBased.2, map_mul, FreeGroup.CatMap.endo_of_one]
        rw [classFst, classSnd, ha, hb]
    intro γ
    have h := DFunLike.congr_fun e (ψ γ)
    simpa using h
  have hsemi : ∀ (n : ℕ) γ, ψ (Φ^[n] γ) = FreeGroup.CatMap.endo^[n] (ψ γ) := fun n γ =>
    ((show Function.Semiconj ψ Φ FreeGroup.CatMap.endo from hΦ).iterate_right n) γ
  intro n hn γ _ hnper p hconj
  have h0 := isConj_mapOfEq ((catMapBased ^ n : puncturedTorus ≃ₜ puncturedTorus) :
      C(puncturedTorus, puncturedTorus)) (catMapBased_pow_basePoint n) p γ
  rw [mapOfEq_catMapBased_pow n (catMapBased_pow_basePoint n) γ] at h0
  have h2 : IsConj (ψ γ) (ψ (Φ^[n] γ)) := MonoidHom.map_isConj ψ.toMonoidHom (hconj.trans h0)
  rw [hsemi] at h2
  obtain ⟨m, hm⟩ := FreeGroup.CatMap.exists_isConj_zpow_commutator hn h2
  have h3 := ψ.symm.toMonoidHom.map_isConj hm
  simp only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, map_zpow] at h3
  have h4 : ψ.symm FreeGroup.CatMap.commutator =
      classFst * classSnd * classFst⁻¹ * classSnd⁻¹ := by
    rw [MulEquiv.symm_apply_eq]
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, classFst, classSnd, ha, hb,
      FreeGroup.CatMap.commutator]
  rw [h4] at h3
  exact hnper ((isPeripheral_commutator_zpow m).of_isConj h3)

end Surface.puncturedTorus
