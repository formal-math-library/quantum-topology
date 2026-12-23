import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Manifold.SuperPoint.Localize
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# Points with nilpotent parameters are Taylor sums

An algebra homomorphism from the smooth functions on `ℝ^p` to an algebra with nilpotent
augmentation ideal, lying over a point, is the finite Taylor sum at that point in the increments
of the coordinates.  So it depends continuously on finitely many derivatives at the point.

## Main results

* `NilpotentTaylor.eq_taylorSum`: the homomorphism is the Taylor sum.
* `NilpotentTaylor.tendsto_taylorSum`: convergence of all derivatives at the point gives
  convergence of the Taylor sums.
-/

open Filter Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace NilpotentTaylor

variable {p : ℕ}

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- The unit vector of the `i`-th coordinate. -/
def axis (i : Fin p) : (EuclideanSpace ℝ (Fin p)) := EuclideanSpace.single i 1

/-- The partial derivative in the `i`-th coordinate. -/
def partialDeriv (i : Fin p) (f : (EuclideanSpace ℝ (Fin p)) → ℝ) : (EuclideanSpace ℝ (Fin p)) → ℝ := fun y => fderiv ℝ f y (axis i)

theorem contDiff_partialDeriv (i : Fin p) {f : (EuclideanSpace ℝ (Fin p)) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialDeriv i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- The homogeneous Taylor term of degree `k` in the increments `ν`, without the factorial. -/
def taylorTerm (ν : Fin p → A) : ℕ → ((EuclideanSpace ℝ (Fin p)) → ℝ) → (EuclideanSpace ℝ (Fin p)) → A
  | 0, f, x => algebraMap ℝ A (f x)
  | k + 1, f, x => ∑ i, ν i * taylorTerm ν k (partialDeriv i f) x

/-- The Taylor sum of degree below `N` in the increments `ν`. -/
def taylorSum (ν : Fin p → A) (N : ℕ) (f : (EuclideanSpace ℝ (Fin p)) → ℝ) (x : (EuclideanSpace ℝ (Fin p))) : A :=
  ∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) • taylorTerm ν k f x

variable (ν : Fin p → A)

theorem taylorTerm_add (k : ℕ) {f g : (EuclideanSpace ℝ (Fin p)) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : (EuclideanSpace ℝ (Fin p))) : taylorTerm ν k (f + g) x = taylorTerm ν k f x + taylorTerm ν k g x := by
  induction k generalizing f g with
  | zero => exact map_add _ _ _
  | succ k ih =>
    have e : ∀ i, partialDeriv i (f + g) = partialDeriv i f + partialDeriv i g := fun i =>
      funext fun y => by
        simp [partialDeriv, fderiv_add (hf.differentiable (by simp) y)
          (hg.differentiable (by simp) y)]
    simp only [taylorTerm, e, ih (contDiff_partialDeriv _ hf) (contDiff_partialDeriv _ hg),
      mul_add, Finset.sum_add_distrib]

theorem taylorTerm_zero (k : ℕ) (x : (EuclideanSpace ℝ (Fin p))) : taylorTerm ν k (fun _ => 0) x = 0 := by
  induction k with
  | zero => exact map_zero _
  | succ k ih =>
    have e : ∀ i : Fin p, partialDeriv i (fun _ : (EuclideanSpace ℝ (Fin p)) => (0 : ℝ)) = fun _ => 0 := fun i =>
      funext fun y => by simp [partialDeriv]
    simp only [taylorTerm, e, ih, mul_zero, Finset.sum_const_zero]

theorem taylorTerm_succ_const (k : ℕ) (c : ℝ) (x : (EuclideanSpace ℝ (Fin p))) :
    taylorTerm ν (k + 1) (fun _ => c) x = 0 := by
  have e : ∀ i : Fin p, partialDeriv i (fun _ : (EuclideanSpace ℝ (Fin p)) => c) = fun _ => 0 := fun i =>
    funext fun y => by simp [partialDeriv]
  simp only [taylorTerm, e, taylorTerm_zero, mul_zero, Finset.sum_const_zero]

theorem taylorTerm_succ_coord_mul (hc : ∀ i j, ν i * ν j = ν j * ν i) (k : ℕ) {g : (EuclideanSpace ℝ (Fin p)) → ℝ}
    (hg : ContDiff ℝ ∞ g) (j : Fin p) (z : (EuclideanSpace ℝ (Fin p))) :
    taylorTerm ν (k + 1) (fun y => (y j - z j) * g y) z =
      (k + 1 : ℝ) • (ν j * taylorTerm ν k g z) := by
  have hl : ∀ y : (EuclideanSpace ℝ (Fin p)), HasFDerivAt (fun y : (EuclideanSpace ℝ (Fin p)) => y j - z j)
      (EuclideanSpace.proj (𝕜 := ℝ) j) y := fun y =>
    ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).sub_const (z j)
  have hd : ∀ (g : (EuclideanSpace ℝ (Fin p)) → ℝ), ContDiff ℝ ∞ g → ∀ i, partialDeriv i (fun y => (y j - z j) * g y) =
      (fun y => if i = j then g y else 0) + fun y => (y j - z j) * partialDeriv i g y := by
    intro g hg i
    funext y
    have h := ((hl y).fun_mul (hg.differentiable (by simp) y).hasFDerivAt).fderiv
    rcases eq_or_ne i j with rfl | hij
    · simp [partialDeriv, h, axis, add_comm]
    · simp [partialDeriv, h, axis, hij, hij.symm, add_comm]
  induction k generalizing g with
  | zero =>
    have e : ∀ i, taylorTerm ν 0 (partialDeriv i fun y => (y j - z j) * g y) z =
        if i = j then algebraMap ℝ A (g z) else 0 := by
      intro i
      simp only [taylorTerm, hd g hg i, Pi.add_apply, sub_self, zero_mul, add_zero]
      split <;> simp
    show ∑ i, ν i * taylorTerm ν 0 (partialDeriv i fun y => (y j - z j) * g y) z = _
    simp only [e, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Nat.cast_zero, zero_add, one_smul]
    rfl
  | succ k ih =>
    have hd1 : ∀ i, ContDiff ℝ ∞ fun y : (EuclideanSpace ℝ (Fin p)) => if i = j then g y else 0 := fun i => by
      split
      · exact hg
      · exact contDiff_const
    have hd2 : ∀ i, ContDiff ℝ ∞ fun y : (EuclideanSpace ℝ (Fin p)) => (y j - z j) * partialDeriv i g y := fun i =>
      (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).sub contDiff_const).mul
        (contDiff_partialDeriv i hg)
    have h0 : ∀ i, taylorTerm ν (k + 1) (fun y : (EuclideanSpace ℝ (Fin p)) => if i = j then g y else 0) z =
        if i = j then taylorTerm ν (k + 1) g z else 0 := by
      intro i
      split
      · rfl
      · exact taylorTerm_zero ν _ z
    show ∑ i, ν i * taylorTerm ν (k + 1) (partialDeriv i fun y => (y j - z j) * g y) z = _
    simp only [hd g hg, taylorTerm_add ν (k + 1) (hd1 _) (hd2 _), h0,
      ih (contDiff_partialDeriv _ hg), mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have e : ∑ i, ν i * ((k + 1 : ℝ) • (ν j * taylorTerm ν k (partialDeriv i g) z)) =
        (k + 1 : ℝ) • (ν j * taylorTerm ν (k + 1) g z) := by
      show _ = (k + 1 : ℝ) • (ν j * ∑ i, ν i * taylorTerm ν k (partialDeriv i g) z)
      rw [Finset.mul_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [mul_smul_comm, ← mul_assoc, hc i j, mul_assoc]
    rw [e]
    push_cast
    module

theorem taylorTerm_mem_ker_pow {ε : A →ₐ[ℝ] ℝ} (hν : ∀ i, ε (ν i) = 0) (k : ℕ) (f : (EuclideanSpace ℝ (Fin p)) → ℝ)
    (x : (EuclideanSpace ℝ (Fin p))) : taylorTerm ν k f x ∈ LinearMap.ker ε.toLinearMap ^ k := by
  induction k generalizing f with
  | zero =>
    rw [pow_zero]
    exact Submodule.mem_one.2 ⟨f x, rfl⟩
  | succ k ih =>
    rw [pow_succ']
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.mul_mem_mul (LinearMap.mem_ker.2 (hν i)) (ih _)

variable {ε : A →ₐ[ℝ] ℝ} {N : ℕ} {z : (EuclideanSpace ℝ (Fin p))}

theorem taylorSum_coord_mul (hN : LinearMap.ker ε.toLinearMap ^ N = ⊥) (hν : ∀ i, ε (ν i) = 0)
    (hc : ∀ i j, ν i * ν j = ν j * ν i) {g : (EuclideanSpace ℝ (Fin p)) → ℝ} (hg : ContDiff ℝ ∞ g) (j : Fin p) :
    taylorSum ν N (fun y => (y j - z j) * g y) z = ν j * taylorSum ν N g z := by
  cases N with
  | zero => simp [taylorSum]
  | succ M =>
    have h0 : taylorTerm ν 0 (fun y => (y j - z j) * g y) z = 0 := by simp [taylorTerm]
    have hlast : ν j * taylorTerm ν M g z = 0 := by
      rw [← Submodule.mem_bot ℝ, ← hN, pow_succ']
      exact Submodule.mul_mem_mul (LinearMap.mem_ker.2 (hν j)) (taylorTerm_mem_ker_pow ν hν M g z)
    rw [taylorSum, Finset.sum_range_succ', h0, smul_zero, add_zero, taylorSum,
      Finset.sum_range_succ, mul_add, mul_smul_comm _ (ν j) (taylorTerm ν M g z), hlast,
      smul_zero, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [taylorTerm_succ_coord_mul ν hc k hg, smul_smul, mul_smul_comm, Nat.factorial_succ]
    congr 1
    push_cast
    field_simp

theorem taylorSum_add {f g : (EuclideanSpace ℝ (Fin p)) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    taylorSum ν N (f + g) z = taylorSum ν N f z + taylorSum ν N g z := by
  simp only [taylorSum, taylorTerm_add ν _ hf hg, smul_add, Finset.sum_add_distrib]

theorem taylorSum_sum {ι : Type*} (s : Finset ι) {F : ι → (EuclideanSpace ℝ (Fin p)) → ℝ}
    (hF : ∀ i, ContDiff ℝ ∞ (F i)) :
    taylorSum ν N (fun y => ∑ i ∈ s, F i y) z = ∑ i ∈ s, taylorSum ν N (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [taylorSum, taylorTerm_zero]
  | insert a s ha ih =>
    have e : (fun y => ∑ i ∈ insert a s, F i y) = F a + fun y => ∑ i ∈ s, F i y :=
      funext fun y => by rw [Finset.sum_insert ha]; rfl
    rw [e, taylorSum_add ν (hF a) (ContDiff.sum fun i _ => hF i), ih, Finset.sum_insert ha]

theorem taylorSum_const (hN : LinearMap.ker ε.toLinearMap ^ N = ⊥) (c : ℝ) :
    taylorSum ν N (fun _ => c) z = algebraMap ℝ A c := by
  cases N with
  | zero =>
    rw [pow_zero] at hN
    have : algebraMap ℝ A c ∈ (⊥ : Submodule ℝ A) := hN ▸ Submodule.mem_one.2 ⟨c, rfl⟩
    simpa [taylorSum] using ((Submodule.mem_bot ℝ).1 this).symm
  | succ M =>
    rw [taylorSum, Finset.sum_range_succ']
    simp only [taylorTerm_succ_const, smul_zero, Finset.sum_const_zero, zero_add]
    simp [taylorTerm]

/-- The increment of the `i`-th coordinate under a homomorphism of the smooth functions. -/
def increment (φ : C^∞⟮𝓘(ℝ, (EuclideanSpace ℝ (Fin p))), (EuclideanSpace ℝ (Fin p)); ℝ⟯ →ₐ[ℝ] A) (z : (EuclideanSpace ℝ (Fin p))) (i : Fin p) : A :=
  φ ⟨fun y => y i - z i,
    (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).sub contDiff_const).contMDiff⟩

/-- **A point with nilpotent parameters is a Taylor sum.** -/
theorem eq_taylorSum (hN : LinearMap.ker ε.toLinearMap ^ N = ⊥)
    (φ : C^∞⟮𝓘(ℝ, (EuclideanSpace ℝ (Fin p))), (EuclideanSpace ℝ (Fin p)); ℝ⟯ →ₐ[ℝ] A) (hx : ∀ f, ε (φ f) = f z)
    (f : C^∞⟮𝓘(ℝ, (EuclideanSpace ℝ (Fin p))), (EuclideanSpace ℝ (Fin p)); ℝ⟯) : φ f = taylorSum (increment φ z) N f z := by
  have hν : ∀ i, ε (increment φ z i) = 0 := fun i => (hx _).trans (sub_self _)
  have hc : ∀ i j, increment φ z i * increment φ z j = increment φ z j * increment φ z i :=
    fun i j => ((map_mul φ _ _).symm.trans (congrArg φ (mul_comm _ _))).trans (map_mul φ _ _)
  refine sub_eq_zero.1 (Manifold.SuperPoint.eq_zero_of_forall_eq_sum_mul hN
    (fun f : C^∞⟮𝓘(ℝ, (EuclideanSpace ℝ (Fin p))), (EuclideanSpace ℝ (Fin p)); ℝ⟯ => φ f - taylorSum (increment φ z) N f z) (increment φ z) hν
    (fun f => ?_) f)
  let F : (EuclideanSpace ℝ (Fin p)) → ℝ := fun w => f (w + z)
  have hF : ContDiff ℝ ∞ F := f.contMDiff.contDiff.comp (contDiff_id.add contDiff_const)
  have hg : ∀ i, ContDiff ℝ ∞ fun x : (EuclideanSpace ℝ (Fin p)) => Hadamard.meanFDeriv F (x - z) (axis i) := fun i =>
    ((Hadamard.contDiff_meanFDeriv hF).comp (contDiff_id.sub contDiff_const)).clm_apply
      contDiff_const
  let g : Fin p → C^∞⟮𝓘(ℝ, (EuclideanSpace ℝ (Fin p))), (EuclideanSpace ℝ (Fin p)); ℝ⟯ := fun i => ⟨_, (hg i).contMDiff⟩
  let ℓ : Fin p → C^∞⟮𝓘(ℝ, (EuclideanSpace ℝ (Fin p))), (EuclideanSpace ℝ (Fin p)); ℝ⟯ := fun i => ⟨fun y => y i - z i,
    (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).sub contDiff_const).contMDiff⟩
  have hexp : ∀ x, f x = f z + ∑ i, (x i - z i) * Hadamard.meanFDeriv F (x - z) (axis i) := by
    intro x
    have key := Hadamard.meanFDeriv_apply hF (x - z)
    have hs : x - z = ∑ i, (x i - z i) • axis i := by
      ext k
      simp [axis, Finset.sum_apply, Pi.single_apply]
    conv_lhs at key => arg 2; rw [hs]
    simp only [map_sum, map_smul, smul_eq_mul, F, sub_add_cancel, zero_add] at key
    linarith
  have hf : f = algebraMap ℝ _ (f z) + ∑ i, ℓ i * g i := by
    ext x
    let evx : C^∞⟮𝓘(ℝ, (EuclideanSpace ℝ (Fin p))), (EuclideanSpace ℝ (Fin p)); ℝ⟯ →ₐ[ℝ] ℝ :=
      (Pi.evalAlgHom ℝ (fun _ : (EuclideanSpace ℝ (Fin p)) => ℝ) x).comp ContMDiffMap.coeFnAlgHom
    have hev : ∀ G : C^∞⟮𝓘(ℝ, (EuclideanSpace ℝ (Fin p))), (EuclideanSpace ℝ (Fin p)); ℝ⟯,
      evx G = G x := fun _ => rfl
    rw [← hev f, ← hev (algebraMap ℝ _ _ + _)]
    simp only [map_add, map_sum, map_mul, AlgHom.commutes]
    simp only [hev, Algebra.algebraMap_self, RingHom.id_apply]
    exact hexp x
  refine ⟨g, ?_⟩
  have e1 : φ f = algebraMap ℝ A (f z) + ∑ i, increment φ z i * φ (g i) := by
    conv_lhs => rw [hf]
    rw [map_add, map_sum, AlgHom.commutes]
    simp only [map_mul]
    rfl
  have hm : ∀ i, ContDiff ℝ ∞ fun y : (EuclideanSpace ℝ (Fin p)) =>
      (y i - z i) * Hadamard.meanFDeriv F (y - z) (axis i) := fun i =>
    (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).sub contDiff_const).mul (hg i)
  have e2 : taylorSum (increment φ z) N f z =
      algebraMap ℝ A (f z) + ∑ i, increment φ z i * taylorSum (increment φ z) N (g i) z := by
    have ef : (f : (EuclideanSpace ℝ (Fin p)) → ℝ) = (fun _ => f z) +
        fun x => ∑ i, (x i - z i) * Hadamard.meanFDeriv F (x - z) (axis i) := funext hexp
    rw [ef, taylorSum_add _ contDiff_const (ContDiff.sum fun i _ => hm i),
      taylorSum_const _ hN, taylorSum_sum _ _ hm]
    simp only [taylorSum_coord_mul _ hN hν hc (hg _), Pi.add_apply]
    simp
    rfl
  rw [e1, e2]
  simp only [mul_sub, Finset.sum_sub_distrib]
  abel

/-- Convergence of all derivatives at the point gives convergence of the Taylor terms. -/
theorem tendsto_taylorTerm {ι : Type*} {l : Filter ι} (k : ℕ) (L : A →ₗ[ℝ] ℝ)
    {F : ι → (EuclideanSpace ℝ (Fin p)) → ℝ} {f : (EuclideanSpace ℝ (Fin p)) → ℝ} (hF : ∀ j, ContDiff ℝ ∞ (F j)) (hf : ContDiff ℝ ∞ f) {x : (EuclideanSpace ℝ (Fin p))}
    (h : ∀ (m : ℕ) (v : Fin m → (EuclideanSpace ℝ (Fin p))),
      Tendsto (fun j => iteratedFDeriv ℝ m (F j) x v) l (𝓝 (iteratedFDeriv ℝ m f x v))) :
    Tendsto (fun j => L (taylorTerm ν k (F j) x)) l (𝓝 (L (taylorTerm ν k f x))) := by
  induction k generalizing F f L with
  | zero =>
    have e : ∀ c : ℝ, L (algebraMap ℝ A c) = c * L 1 := fun c => by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul]
    simp only [taylorTerm, e]
    have h0 := h 0 ![]
    simp only [iteratedFDeriv_zero_apply] at h0
    exact h0.mul_const _
  | succ k ih =>
    simp only [taylorTerm, map_sum]
    refine tendsto_finsetSum _ fun i _ => ?_
    refine ih (L.comp (LinearMap.mulLeft ℝ (ν i))) (fun j => contDiff_partialDeriv i (hF j))
      (contDiff_partialDeriv i hf) fun m v => ?_
    have e : ∀ g : (EuclideanSpace ℝ (Fin p)) → ℝ, ContDiff ℝ ∞ g → iteratedFDeriv ℝ m (partialDeriv i g) x v =
        iteratedFDeriv ℝ (m + 1) g x (Fin.snoc v (axis i)) := by
      intro g hg
      rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
      have h2 : ContDiffAt ℝ ∞ (fun y => fderiv ℝ g y) x :=
        (hg.fderiv_right (by simp)).contDiffAt
      show iteratedFDeriv ℝ m (ContinuousLinearMap.apply ℝ ℝ (axis i) ∘ fun y => fderiv ℝ g y) x v =
        _
      rw [(ContinuousLinearMap.apply ℝ ℝ (axis i)).iteratedFDeriv_comp_left h2
        (by exact_mod_cast le_top)]
      rfl
    simp only [e _ (hF _), e _ hf]
    exact h (m + 1) _

/-- Convergence of all derivatives at the point gives convergence of the Taylor sums. -/
theorem tendsto_taylorSum {ι : Type*} {l : Filter ι} (L : A →ₗ[ℝ] ℝ)
    {F : ι → (EuclideanSpace ℝ (Fin p)) → ℝ} {f : (EuclideanSpace ℝ (Fin p)) → ℝ} (hF : ∀ j, ContDiff ℝ ∞ (F j)) (hf : ContDiff ℝ ∞ f) {x : (EuclideanSpace ℝ (Fin p))}
    (h : ∀ (m : ℕ) (v : Fin m → (EuclideanSpace ℝ (Fin p))),
      Tendsto (fun j => iteratedFDeriv ℝ m (F j) x v) l (𝓝 (iteratedFDeriv ℝ m f x v))) :
    Tendsto (fun j => L (taylorSum ν N (F j) x)) l (𝓝 (L (taylorSum ν N f x))) := by
  simp only [taylorSum, map_sum, map_smul, smul_eq_mul]
  exact tendsto_finsetSum _ fun k _ => (tendsto_taylorTerm ν k L hF hf h).const_mul _

end NilpotentTaylor

end
