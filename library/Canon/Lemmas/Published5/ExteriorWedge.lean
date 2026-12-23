/-
The product of the exterior algebra of the dual as the wedge product of forms.
-/
import Canon.Lemmas.Analysis.AlternatingExterior
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz

/-!
# The exterior algebra of the dual and the wedge product

An element of the exterior algebra of the dual of a finite-dimensional real normed space is a
family of alternating forms, one in each degree; its product is the wedge product of forms.

## Main result

* `Published5.ExteriorWedge.toForms_mul_apply`: the forms of a product.
-/

open ExteriorAlgebra Finset

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published5.ExteriorWedge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {W : Type*} [AddCommGroup W] [Module ℝ W] (e : W ≃ₗ[ℝ] Module.Dual ℝ E)

/-- The forms of a product with a generator, as an alternatization. -/
theorem toForms_ι_mul_succ (a : W) (w : ExteriorAlgebra ℝ W) (q : ℕ) :
    toForms e (ι ℝ a * w) (q + 1) = ContinuousAlternatingMap.alternatizeUncurryFin
      ((LinearMap.toContinuousLinearMap (e a)).smulRight (toForms e w q)) := by
  ext v
  rw [toForms_ι_mul_apply, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  refine sum_congr rfl fun i _ => ?_
  simp [mul_assoc]

omit [FiniteDimensional ℝ E] in
/-- The wedge product with a constant in degree zero. -/
theorem wedgeAt_constOfIsEmpty (r : ℝ) {q : ℕ} (b : E [⋀^Fin q]→L[ℝ] ℝ) (v : Fin (0 + q) → E) :
    Manifold.wedgeAt (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) r) b v =
      r * b (v ∘ Fin.cast (Nat.zero_add q).symm) := by
  have h : (fun u : Fin (0 + q) → E => (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) r)
      (u ∘ Fin.castAdd q) * b (u ∘ Fin.natAdd 0)) =
      fun u => (r • b) (u ∘ ⇑(finCongr (Nat.zero_add q).symm)) := funext fun u => by
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      ContinuousAlternatingMap.constOfIsEmpty_apply]
    congr 2
    funext i
    exact congrArg u (Fin.ext (by simp))
  rw [Manifold.WedgeAlgebra.wedgeAt_apply, h, ← Manifold.WedgeAlgebra.altSum_comp_equiv,
    Manifold.WedgeAlgebra.altSum_map, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    Nat.factorial_zero, Nat.cast_one, one_mul, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 q.factorial_ne_zero), one_mul]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The wedge product with zero on the left. -/
theorem wedgeAt_zero_left {p q : ℕ} (b : E [⋀^Fin q]→L[ℝ] ℝ) :
    Manifold.wedgeAt (0 : E [⋀^Fin p]→L[ℝ] ℝ) b = 0 := by
  have h := Manifold.WedgeAlgebra.wedgeAt_smul_left 0 (0 : E [⋀^Fin p]→L[ℝ] ℝ) b
  rwa [zero_smul, zero_smul] at h

/-- **The product of the exterior algebra is the wedge product of forms**: in degree `n` it is the
sum of the wedge products of the parts whose degrees add up to `n`. -/
theorem toForms_mul_apply (w w' : ExteriorAlgebra ℝ W) : ∀ (n : ℕ) (v : Fin n → E),
    toForms e (w * w') n v = ∑ i : Fin (n + 1), Manifold.wedgeAt (toForms e w i)
      (toForms e w' (n - i)) (v ∘ Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ i.2))) := by
  induction w using CliffordAlgebra.left_induction with
  | algebraMap r =>
    intro n v
    have h0 : toForms e (algebraMap ℝ (ExteriorAlgebra ℝ W) r) 0 =
        ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) r := by
      ext u
      rw [Algebra.algebraMap_eq_smul_one, map_smul, Pi.smul_apply, toForms_one_zero]
      simp
    have hs : ∀ q, toForms e (algebraMap ℝ (ExteriorAlgebra ℝ W) r) (q + 1) = 0 := fun q => by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, Pi.smul_apply, toForms_one_succ, smul_zero]
    rw [Fin.sum_univ_succ, sum_eq_zero fun i _ => ?_, add_zero]
    · refine Eq.trans ?_ (congrArg (fun f => Manifold.wedgeAt f (toForms e w' n)
        (v ∘ Fin.cast (Nat.zero_add n))) h0).symm
      rw [wedgeAt_constOfIsEmpty, ← Algebra.smul_def, map_smul]
      rfl
    · refine (congrArg (fun f => Manifold.wedgeAt f _ _) (hs i)).trans ?_
      rw [wedgeAt_zero_left]
      rfl
  | add a b ha hb =>
    intro n v
    rw [add_mul, map_add]
    simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, ha n v, hb n v, map_add,
      Manifold.WedgeAlgebra.wedgeAt_add_left, sum_add_distrib]
  | ι_mul a m ha =>
    intro n v
    have h0 : toForms e (ι ℝ m * a) 0 = 0 := toForms_ι_mul_zero e m a
    rw [mul_assoc, Fin.sum_univ_succ]
    refine Eq.trans ?_ (congrArg (· + _) (congrArg (fun f => Manifold.wedgeAt f
      (toForms e w' n) (v ∘ Fin.cast (Nat.zero_add n))) h0).symm)
    rw [wedgeAt_zero_left]
    refine Eq.trans ?_ (zero_add _).symm
    cases n with
    | zero =>
      rw [toForms_ι_mul_zero]
      simp
    | succ n =>
      have key : ∀ (N : ℕ) (hN : N = n) (L : E →L[ℝ] E [⋀^Fin N]→L[ℝ] ℝ) (h' : N + 1 = n + 1),
          ContinuousAlternatingMap.alternatizeUncurryFin L (v ∘ Fin.cast h') =
            ∑ j : Fin (n + 1), (-1 : ℝ) ^ (j : ℕ) * L (v j) (j.removeNth v ∘ Fin.cast hN) := by
        rintro _ rfl L h'
        refine (ContinuousAlternatingMap.alternatizeUncurryFin_apply _ _).trans
          (sum_congr rfl fun j _ => ?_)
        rw [zsmul_eq_mul]
        push_cast
        rfl
      have hterm : ∀ (i : Fin (n + 1)) (k : ℕ) (hk : k = n - i) (h : (i : ℕ) + 1 + k = n + 1),
          Manifold.wedgeAt (toForms e (ι ℝ m * a) (i + 1)) (toForms e w' k) (v ∘ Fin.cast h) =
            ∑ j : Fin (n + 1), (-1 : ℝ) ^ (j : ℕ) * e m (v j) * Manifold.wedgeAt (toForms e a i)
              (toForms e w' (n - i)) (j.removeNth v ∘
                Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ i.2))) := by
        rintro i _ rfl h
        have hL := Manifold.WedgeAlgebra.alternatizeUncurryFin_wedgeAt_left
          (L := (LinearMap.toContinuousLinearMap (e m)).smulRight
            (Manifold.wedgeAt (toForms e a i) (toForms e w' (n - i))))
          (D := (LinearMap.toContinuousLinearMap (e m)).smulRight (toForms e a i))
          (b := toForms e w' (n - i)) (fun u => by
            simp [Manifold.WedgeAlgebra.wedgeAt_smul_left])
          (v ∘ Fin.cast (by omega))
        rw [toForms_ι_mul_succ]
        refine hL.symm.trans ((key _ (Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)) _ _).trans
          (sum_congr rfl fun j _ => ?_))
        simp [mul_assoc]
      rw [toForms_ι_mul_apply]
      simp only [ha n, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      exact (hterm i _ (by simp) _).symm

end Published5.ExteriorWedge

end
