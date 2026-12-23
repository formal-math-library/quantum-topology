/-
Covariant tensors in index notation under changes of coordinates.
-/
import Canon.Lemmas.Riemannian.Coordinate.Comp
import Canon.Lemmas.Riemannian.Coordinate.Transform

/-!
# The tensorial transformation law

Let the map `τ` pull the metric `m'` back to the metric `m` near `y`.

* `Riemannian.Coord.jac τ l i`: the entry `∂_i τ^l` of the Jacobian matrix.
* `Riemannian.Coord.CompPullsBack τ S S' y`: near `y` the components `S` are those of the
  pull-back of `S'` by `τ`.
* `Riemannian.Coord.CompPullsBack.cov`, `covIter`: covariant derivatives respect pull-backs.
* `Riemannian.Coord.CompPullsBack.compInner_eq`: inner products do not depend on coordinates.
* `Riemannian.Coord.compPullsBack_rmComp`, `compPullsBack_ricComp`, `compPullsBack_tfRic`.
* `Riemannian.Coord.derivSq_pullback`, `tfSq_pullback`.
-/

open Filter Finset
open scoped ContDiff Topology

namespace Riemannian

namespace Coord

variable {n k : ℕ}

/-- The entry `∂_i τ^l` of the Jacobian matrix of a map of coordinates. -/
noncomputable def jac (τ : Space n → Space n) (l i : Fin n) (z : Space n) : ℝ :=
  fderiv ℝ τ z (vec i) l

/-- Near `y` the components `S` are those of the pull-back by `τ` of the tensor with components
`S'`. -/
def CompPullsBack (τ : Space n → Space n) (S S' : Comp n k) (y : Space n) : Prop :=
  ∀ᶠ z in 𝓝 y, ∀ a, S a z = ∑ b : Fin k → Fin n, (∏ s, jac τ (b s) (a s) z) * S' b (τ z)

/-- A sum over index tuples of length `k + 1` is a sum over the first index and the others. -/
theorem sum_cons (F : (Fin (k + 1) → Fin n) → ℝ) :
    ∑ b, F b = ∑ i, ∑ b : Fin k → Fin n, F (Fin.cons i b) := by
  rw [← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type]
  rfl

/-- A sum over index pairs is a double sum. -/
theorem sum_pair (F : (Fin 2 → Fin n) → ℝ) : ∑ b, F b = ∑ i, ∑ j, F ![i, j] := by
  simp only [sum_cons, Fintype.sum_unique]
  rfl

/-- A sum over index quadruples is a fourfold sum. -/
theorem sum_quad (F : (Fin 4 → Fin n) → ℝ) :
    ∑ b, F b = ∑ i, ∑ j, ∑ p, ∑ q, F ![i, j, p, q] := by
  simp only [sum_cons, Fintype.sum_unique]
  rfl

/-- Exchanging one entry of an index tuple with a further index does not change a sum. -/
theorem sum_update_swap (s : Fin k) (F : (Fin k → Fin n) → Fin n → ℝ) :
    ∑ b, ∑ q, F b q = ∑ b, ∑ l, F (Function.update b s l) (b s) := by
  have hinv : Function.Involutive fun p : (Fin k → Fin n) × Fin n =>
      (Function.update p.1 s p.2, p.1 s) := fun p => by simp
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_bijective _ hinv.bijective _ _ fun p => by simp

/-- The Leibniz rule for a product of finitely many functions. -/
theorem pd_prod {ι : Type*} [DecidableEq ι] (u : Finset ι) {F : ι → Space n → ℝ} {y : Space n}
    (hF : ∀ s ∈ u, DifferentiableAt ℝ (F s) y) (i : Fin n) :
    pd i (fun z => ∏ s ∈ u, F s z) y = ∑ s ∈ u, (∏ r ∈ u.erase s, F r y) * pd i (F s) y := by
  rw [pd, (HasFDerivAt.finsetProd fun s hs => (hF s hs).hasFDerivAt).fderiv]
  simp [pd]

/-- The value of a linear map on the standard basis determines it. -/
theorem apply_eq_sum_jac {τ : Space n → Space n} {z : Space n} (L : Space n →ₗ[ℝ] ℝ) (i : Fin n) :
    L (fderiv ℝ τ z (vec i)) = ∑ l, jac τ l i z * L (vec l) := by
  conv_lhs => rw [← sum_smul_vec (fderiv ℝ τ z (vec i))]
  simp [jac]

/-- The value of a bilinear form on the images of two basis vectors. -/
theorem apply_apply_eq_sum_jac {τ : Space n → Space n} {z : Space n}
    (F : Space n →ₗ[ℝ] Space n →ₗ[ℝ] ℝ) (i j : Fin n) :
    F (fderiv ℝ τ z (vec i)) (fderiv ℝ τ z (vec j)) =
      ∑ p, ∑ q, jac τ p i z * jac τ q j z * F (vec p) (vec q) := by
  rw [show F (fderiv ℝ τ z (vec i)) (fderiv ℝ τ z (vec j)) =
    (F.flip (fderiv ℝ τ z (vec j))) (fderiv ℝ τ z (vec i)) from rfl, apply_eq_sum_jac]
  simp [apply_eq_sum_jac (F _) j, Finset.mul_sum, mul_assoc]

variable {m m' : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U U' : Set (Space n)}
  {τ : Space n → Space n} {y : Space n} {S S' T T' : Comp n k}

/-- The entries of the Jacobian of a twice differentiable map are differentiable, and their
derivatives are the second derivatives of the map. -/
theorem hasFDerivAt_jac (hτ : ContDiffAt ℝ 2 τ y) (l j : Fin n) :
    DifferentiableAt ℝ (jac τ l j) y ∧
      ∀ i, pd i (jac τ l j) y = fderiv ℝ (fderiv ℝ τ) y (vec i) (vec j) l := by
  have hd : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) y) y :=
    ((hτ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) l).hasFDerivAt.comp y
    (hd.clm_apply (hasFDerivAt_const (vec j) y))
  refine ⟨h.differentiableAt, fun i => ?_⟩
  rw [pd]
  exact (congrArg (fun L : Space n →L[ℝ] ℝ => L (vec i)) h.fderiv).trans (by simp)

/-- **The transformation law of the Christoffel symbols**, in index notation. -/
theorem sum_jac_mul_gamma (hm : IsMetricOn m U) (hm' : IsMetricOn m' U') (hy : y ∈ U)
    (hy' : τ y ∈ U') (hτ : ContDiffAt ℝ 2 τ y) (hp : PullsBackNear m m' τ y) (l i j : Fin n) :
    ∑ p, jac τ l p y * gamma m p i j y = fderiv ℝ (fderiv ℝ τ) y (vec i) (vec j) l +
      ∑ p, ∑ q, jac τ p i y * jac τ q j y * gamma m' l p q (τ y) := by
  let F : Space n →ₗ[ℝ] Space n →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun a b => christoffelCLM m' (τ y) a b l)
    (fun a a' b => by simp [-christoffelCLM_apply]) (fun c a b => by simp [-christoffelCLM_apply])
    (fun a b b' => by simp [-christoffelCLM_apply]) (fun c a b => by simp [-christoffelCLM_apply])
  have h2 : christoffel m' (τ y) (fderiv ℝ τ y (vec i)) (fderiv ℝ τ y (vec j)) l =
      ∑ p, ∑ q, jac τ p i y * jac τ q j y * gamma m' l p q (τ y) := by
    simpa [F, gamma] using apply_apply_eq_sum_jac (τ := τ) (z := y) F i j
  rw [← h2, ← PiLp.add_apply, ← fderiv_christoffel hm hm' hy hy' hτ hp]
  conv_rhs => rw [← sum_smul_vec (christoffel m y (vec i) (vec j))]
  simp [jac, gamma, mul_comm]

/-- **The covariant derivative of a pull-back is the pull-back of the covariant derivative.** -/
theorem cov_eq_of_compPullsBack (hm : IsMetricOn m U) (hm' : IsMetricOn m' U') (hy : y ∈ U)
    (hy' : τ y ∈ U') (hτ : ContDiffAt ℝ 2 τ y) (hp : PullsBackNear m m' τ y)
    (hS' : ∀ b, DifferentiableAt ℝ (S' b) (τ y)) (h : CompPullsBack τ S S' y)
    (a : Fin (k + 1) → Fin n) :
    cov m S a y = ∑ b : Fin (k + 1) → Fin n,
      (∏ s, jac τ (b s) (a s) y) * cov m' S' b (τ y) := by
  set i := a 0 with hi
  set a' := Fin.tail a with ha'
  set J : Fin n → Fin n → ℝ := fun l j => jac τ l j y
  set H : Fin n → Fin n → ℝ := fun l j => fderiv ℝ (fderiv ℝ τ) y (vec i) (vec j) l
  set P : (Fin k → Fin n) → ℝ := fun b => ∏ s, J (b s) (a' s)
  set Q : Fin k → (Fin k → Fin n) → ℝ := fun s b => ∏ r ∈ univ.erase s, J (b r) (a' r)
  set V : (Fin k → Fin n) → ℝ := fun b => S' b (τ y)
  set W : Fin k → Fin n → (Fin k → Fin n) → ℝ := fun s p b =>
    ∑ l, gamma m' l p (b s) (τ y) * V (Function.update b s l)
  have hPQ : ∀ s b, P b = J (b s) (a' s) * Q s b := fun s b =>
    (mul_prod_erase univ (fun r => J (b r) (a' r)) (mem_univ s)).symm
  have hτd : DifferentiableAt ℝ τ y := hτ.differentiableAt (by simp)
  have hpull : ∀ b, pd i (fun z => S' b (τ z)) y = ∑ p, J p i * pd p (S' b) (τ y) := fun b => by
    rw [pd, fderiv_fun_comp y (hS' b) hτd, ContinuousLinearMap.comp_apply,
      fderiv_apply_eq_sum]
    rfl
  -- the derivative of the pulled back components
  have h1 : pd i (S a') y = (∑ p, J p i * ∑ b, P b * pd p (S' b) (τ y)) +
      ∑ s, ∑ b, Q s b * H (b s) (a' s) * V b := by
    have hd : ∀ b : Fin k → Fin n, DifferentiableAt ℝ (fun z => ∏ s, jac τ (b s) (a' s) z) y := fun b =>
      (HasFDerivAt.finsetProd fun s _ =>
        (hasFDerivAt_jac hτ (b s) (a' s)).1.hasFDerivAt).differentiableAt
    have hd' : ∀ b, DifferentiableAt ℝ (fun z => S' b (τ z)) y := fun b => (hS' b).comp y hτd
    rw [pd_congr (h.mono fun z hz => hz a') i,
      pd_sum univ (F := fun b z => (∏ s, jac τ (b s) (a' s) z) * S' b (τ z))
        (fun b _ => (hd b).mul (hd' b)) i]
    simp only [mul_sum]
    rw [sum_comm (γ := Fin n), sum_comm (γ := Fin k), ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [pd_mul (hd b) (hd' b), hpull, pd_prod univ fun s _ => (hasFDerivAt_jac hτ _ _).1,
      sum_mul, mul_sum, add_comm]
    refine congrArg₂ (· + ·) (sum_congr rfl fun p _ => ?_) (sum_congr rfl fun s _ => ?_)
    · simp only [P, J]; ring
    · rw [(hasFDerivAt_jac hτ _ _).2]
  -- the terms of the connection
  have h2 : ∀ s, ∑ l, gamma m l i (a' s) y * S (Function.update a' s l) y =
      (∑ b, Q s b * H (b s) (a' s) * V b) + ∑ p, J p i * ∑ b, P b * W s p b := by
    intro s
    have e1 : ∀ l, S (Function.update a' s l) y = ∑ b, J (b s) l * Q s b * V b := by
      intro l
      rw [h.self_of_nhds]
      refine sum_congr rfl fun b _ => ?_
      rw [← mul_prod_erase univ _ (mem_univ s), Function.update_self]
      congr 2
      exact prod_congr rfl fun r hr => by rw [Function.update_of_ne (ne_of_mem_erase hr)]
    have e2 : ∑ l, gamma m l i (a' s) y * S (Function.update a' s l) y =
        ∑ b, Q s b * V b * ∑ l, J (b s) l * gamma m l i (a' s) y := by
      simp only [e1, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun b _ => sum_congr rfl fun l _ => by ring
    rw [e2]
    simp only [J, sum_jac_mul_gamma hm hm' hy hy' hτ hp, mul_add, sum_add_distrib]
    congr 1
    · exact sum_congr rfl fun b _ => by simp only [H]; ring
    · simp only [mul_sum, W]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_update_swap s]
      refine sum_congr rfl fun b _ => sum_congr rfl fun l _ => ?_
      have hQ : Q s (Function.update b s l) = Q s b :=
        prod_congr rfl fun r hr => by rw [Function.update_of_ne (ne_of_mem_erase hr)]
      rw [Function.update_self, hQ, hPQ s b]
      ring
  rw [cov, sum_cons]
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, cov, Fin.tail_cons]
  rw [← hi, ← ha', h1, sum_congr rfl fun s _ => h2 s, sum_add_distrib]
  simp only [ha', Fin.tail, mul_sub, sum_sub_distrib] at *
  rw [show ∀ u v w : ℝ, u + v - (v + w) = u - w from fun u v w => by ring]
  congr 1
  · simp only [mul_sum, P, J, mul_assoc]
    rfl
  · rw [sum_comm]
    simp only [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    simp only [P, J, W, V, mul_sum, mul_assoc]
    rfl

/-- **The covariant derivative respects pull-backs.** -/
theorem CompPullsBack.cov (hm : IsMetricOn m U) (hm' : IsMetricOn m' U') (hy : y ∈ U)
    (hy' : τ y ∈ U') (hτ : ContDiffAt ℝ 2 τ y) (hp : PullsBackNear m m' τ y)
    (hS' : ∀ b, ContDiffOn ℝ ∞ (S' b) U') (h : CompPullsBack τ S S' y) :
    CompPullsBack τ (Coord.cov m S) (Coord.cov m' S') y := by
  filter_upwards [hm.isOpen.mem_nhds hy, hτ.continuousAt (hm'.isOpen.mem_nhds hy'),
    hτ.eventually (by simp), hp.eventually_nhds, h.eventually_nhds] with z hz hz' hτz hpz hSz
  exact fun a => cov_eq_of_compPullsBack hm hm' hz hz' hτz hpz
    (fun b => differentiableAt_of_contDiffOn hm'.isOpen (hS' b) hz') hSz a

/-- **The iterated covariant derivatives respect pull-backs.** -/
theorem CompPullsBack.covIter (hm : IsMetricOn m U) (hm' : IsMetricOn m' U') (hy : y ∈ U)
    (hy' : τ y ∈ U') (hτ : ContDiffAt ℝ 2 τ y) (hp : PullsBackNear m m' τ y)
    (hS' : ∀ b, ContDiffOn ℝ ∞ (S' b) U') (h : CompPullsBack τ S S' y) :
    ∀ j, CompPullsBack τ (Coord.covIter m j S) (Coord.covIter m' j S') y
  | 0 => h
  | j + 1 =>
    (CompPullsBack.covIter hm hm' hy hy' hτ hp hS' h j).cov hm hm' hy hy' hτ hp
      (contDiffOn_covIter hm' hS' j)

/-- The inverse metric is the push-forward of the inverse metric. -/
theorem sum_ginv_mul_jac (hm : IsMetricOn m U) (hy : y ∈ U) (hp : PullsBackNear m m' τ y)
    (p q : Fin n) :
    ∑ i, ∑ j, ginv m i j y * (jac τ p i y * jac τ q j y) = ginv m' p q (τ y) := by
  let F : Space n →ₗ[ℝ] Space n →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun a b => a p * b q)
    (fun a a' b => by simp [add_mul]) (fun c a b => by simp [mul_assoc])
    (fun a b b' => by simp [mul_add]) (fun c a b => by simp [mul_left_comm])
  have h := sum_ginv_mul_pullback hm hy hp F
  simpa [F, jac, Pi.single_apply] using h

/-- **The inner product of tensors does not depend on the coordinates.** -/
theorem CompPullsBack.compInner_eq (hm : IsMetricOn m U) (hy : y ∈ U)
    (hp : PullsBackNear m m' τ y) (h : CompPullsBack τ S S' y) (h' : CompPullsBack τ T T' y) :
    compInner m S T y = compInner m' S' T' (τ y) := by
  have key : ∀ c d : Fin k → Fin n, ∑ a : Fin k → Fin n, ∑ b : Fin k → Fin n,
      ∏ s, (ginv m (a s) (b s) y * (jac τ (c s) (a s) y * jac τ (d s) (b s) y)) =
        ∏ s, ginv m' (c s) (d s) (τ y) := fun c d => by
    simp only [← sum_ginv_mul_jac hm hy hp, Fintype.prod_sum]
  calc compInner m S T y
      = ∑ a : Fin k → Fin n, ∑ b : Fin k → Fin n, ∑ c : Fin k → Fin n, ∑ d : Fin k → Fin n,
          (∏ s, (ginv m (a s) (b s) y * (jac τ (c s) (a s) y * jac τ (d s) (b s) y))) *
            (S' c (τ y) * T' d (τ y)) := by
        rw [compInner]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        rw [h.self_of_nhds, h'.self_of_nhds, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun c _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun d _ => ?_
        rw [prod_mul_distrib, prod_mul_distrib]
        ring
    _ = ∑ c : Fin k → Fin n, ∑ d : Fin k → Fin n, ∑ a : Fin k → Fin n, ∑ b : Fin k → Fin n,
          (∏ s, (ginv m (a s) (b s) y * (jac τ (c s) (a s) y * jac τ (d s) (b s) y))) *
            (S' c (τ y) * T' d (τ y)) := by
        rw [sum_comm_cycle]
        exact sum_congr rfl fun c _ => by rw [sum_comm_cycle]
    _ = compInner m' S' T' (τ y) := by
        simp only [← sum_mul, key]
        rfl

/-- The lowered curvature tensor is the metric applied to the curvature. -/
theorem rmComp_eq (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (z : Space n)
    (a : Fin 4 → Fin n) :
    rmComp g a z = g z (curvature g z (vec (a 0)) (vec (a 1)) (vec (a 2))) (vec (a 3)) := by
  conv_rhs => rw [← sum_smul_vec (curvature g z (vec (a 0)) (vec (a 1)) (vec (a 2)))]
  simp [rmComp, riem, gram]

/-- **The curvature tensor pulls back.** -/
theorem compPullsBack_rmComp (hm : IsMetricOn m U) (hm' : IsMetricOn m' U') (hy : y ∈ U)
    (hy' : τ y ∈ U') (hτ : ContDiffAt ℝ 3 τ y) (hp : PullsBackNear m m' τ y) :
    CompPullsBack τ (rmComp m) (rmComp m') y := by
  filter_upwards [hm.isOpen.mem_nhds hy, hτ.continuousAt (hm'.isOpen.mem_nhds hy'),
    hτ.eventually (by simp), hp.eventually_nhds] with z hz hz' hτz hpz
  intro a
  rw [sum_quad, rmComp_eq, hpz.self_of_nhds _ _, fderiv_curvature hm hm' hz hz' hτz hpz]
  set R := curvatureLM hm' hz'
  set B := bilinLM (m' (τ z))
  let G : Space n → Space n → Space n → Space n → ℝ := fun u v w x => B (R u v w) x
  have e₁ : ∀ i v w x, G (fderiv ℝ τ z (vec i)) v w x = ∑ l, jac τ l i z * G (vec l) v w x :=
    fun i v w x => apply_eq_sum_jac ((B.flip x).comp ((R.flip v).flip w)) i
  have e₂ : ∀ i u w x, G u (fderiv ℝ τ z (vec i)) w x = ∑ l, jac τ l i z * G u (vec l) w x :=
    fun i u w x => apply_eq_sum_jac ((B.flip x).comp ((R u).flip w)) i
  have e₃ : ∀ i u v x, G u v (fderiv ℝ τ z (vec i)) x = ∑ l, jac τ l i z * G u v (vec l) x :=
    fun i u v x => apply_eq_sum_jac ((B.flip x).comp (R u v)) i
  have e₄ : ∀ i u v w, G u v w (fderiv ℝ τ z (vec i)) = ∑ l, jac τ l i z * G u v w (vec l) :=
    fun i u v w => apply_eq_sum_jac (B (R u v w)) i
  show G _ _ _ _ = _
  simp only [e₁, e₂, e₃, e₄, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun p _ =>
    sum_congr rfl fun q _ => ?_
  rw [Fin.prod_univ_four, rmComp_eq]
  simp [G, B, R]
  ring

/-- **The Ricci tensor pulls back.** -/
theorem compPullsBack_ricComp (hm : IsMetricOn m U) (hm' : IsMetricOn m' U') (hy : y ∈ U)
    (hy' : τ y ∈ U') (hτ : ContDiffAt ℝ 3 τ y) (hp : PullsBackNear m m' τ y) :
    CompPullsBack τ (ricComp m) (ricComp m') y := by
  filter_upwards [hm.isOpen.mem_nhds hy, hτ.continuousAt (hm'.isOpen.mem_nhds hy'),
    hτ.eventually (by simp), hp.eventually_nhds] with z hz hz' hτz hpz
  intro a
  let F : Space n →ₗ[ℝ] Space n →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (ricci m' (τ z))
    (fun a a' b => by simp only [ricci_eq_trace hm' hz', ← map_add]; congr 1; ext; simp)
    (fun s a b => by simp only [ricci_eq_trace hm' hz', ← map_smul]; congr 1; ext; simp)
    (fun a b b' => by simp only [ricci_eq_trace hm' hz', ← map_add])
    (fun s a b => by simp only [ricci_eq_trace hm' hz', ← map_smul])
  have h1 : ricComp m a z = F (fderiv ℝ τ z (vec (a 0))) (fderiv ℝ τ z (vec (a 1))) :=
    (ricci_pullback hm hm' hz hz' hτz hpz _ _).symm
  rw [h1, apply_apply_eq_sum_jac, sum_pair]
  simp [ricComp, F, Fin.prod_univ_two, ricci, ric, riem]

/-- **The traceless Ricci tensor pulls back.** -/
theorem compPullsBack_tfRic (hm : IsMetricOn m U) (hm' : IsMetricOn m' U') (hy : y ∈ U)
    (hy' : τ y ∈ U') (hτ : ContDiffAt ℝ 3 τ y) (hp : PullsBackNear m m' τ y) :
    CompPullsBack τ (tfRic m) (tfRic m') y := by
  filter_upwards [hm.isOpen.mem_nhds hy, hτ.continuousAt (hm'.isOpen.mem_nhds hy'),
    hτ.eventually (by simp), hp.eventually_nhds,
    compPullsBack_ricComp hm hm' hy hy' hτ hp] with z hz hz' hτz hpz hric
  intro a
  have hg : gram m z (a 0) (a 1) =
      ∑ b : Fin 2 → Fin n, (∏ s, jac τ (b s) (a s) z) * gram m' (τ z) (b 0) (b 1) := by
    rw [sum_pair]
    simpa [gram, Fin.prod_univ_two] using (hpz.self_of_nhds (vec (a 0)) (vec (a 1))).trans
      (apply_apply_eq_sum_jac (bilinLM (m' (τ z))) (a 0) (a 1))
  calc tfRic m a z = ricComp m a z - scal m z / n * gram m z (a 0) (a 1) := rfl
    _ = _ := by
      rw [hric, hg, scal_pullback hm hm' hz hz' hτz hpz, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun b _ => by simp only [tfRic, ricComp]; ring

/-- **The function `|∇^j Rm|²` does not depend on the coordinates.** -/
theorem derivSq_pullback (hm : IsMetricOn m U) (hm' : IsMetricOn m' U') (hy : y ∈ U)
    (hy' : τ y ∈ U') (hτ : ContDiffAt ℝ 3 τ y) (hp : PullsBackNear m m' τ y) (j : ℕ) :
    derivSq m j y = derivSq m' j (τ y) :=
  have h := (compPullsBack_rmComp hm hm' hy hy' hτ hp).covIter hm hm' hy hy'
    (hτ.of_le (by norm_num)) hp (contDiffOn_rmComp hm') j
  h.compInner_eq hm hy hp h

/-- **The function `|Ric - (R/n) g|²` does not depend on the coordinates.** -/
theorem tfSq_pullback (hm : IsMetricOn m U) (hm' : IsMetricOn m' U') (hy : y ∈ U)
    (hy' : τ y ∈ U') (hτ : ContDiffAt ℝ 3 τ y) (hp : PullsBackNear m m' τ y) :
    tfSq m y = tfSq m' (τ y) :=
  have h := compPullsBack_tfRic hm hm' hy hy' hτ hp
  h.compInner_eq hm hy hp h

end Coord

end Riemannian
