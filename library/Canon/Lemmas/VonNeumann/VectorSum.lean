import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.LocallyConvex.Barrelled

/-!
# Vector-sum functionals on a von Neumann algebra

For a square-summable family `ξ : ℓ²(ι, H)` of vectors of a Hilbert space `H` we study the normal
positive functional `vecSum ξ : a ↦ ∑ i, ⟪ξ i, a (ξ i)⟫` on bounded operators, together with the
map `ampApply ξ : a ↦ (a (ξ i))_i` into `ℓ²(ι, H)`, which satisfies
`⟪ampApply ξ a, ampApply ξ b⟫ = vecSum ξ (star a * b)` (a concrete GNS map).

Main results, for a von Neumann algebra `N` on which `vecSum ξ` is faithful:

* `VonNeumannAlgebra.topologicalClosure_span_commutant_eq_top`: the vectors `a' (ξ i)`, `a'` in
  the commutant of `N`, span a dense subspace;
* `VonNeumannAlgebra.isClosed_image_ampApply`: the image of `{h ∈ N | 0 ≤ h ≤ 1}` under
  `ampApply ξ` is closed in `ℓ²(ι, H)` (the unit ball is complete for the 2-norm).
-/

open scoped InnerProductSpace ComplexOrder ENNReal
open Filter Topology

namespace VonNeumannAlgebra

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The operator `a` applied coordinatewise to a square-summable family `ξ`. -/
noncomputable def ampApply (ξ : lp (fun _ : ι => H) 2) (a : H →L[ℂ] H) : lp (fun _ : ι => H) 2 :=
  lp.mapCLM 2 (fun _ => a) (norm_nonneg a) (fun _ => le_rfl) ξ

/-- The `i`-th coordinate of `ampApply ξ a` is `a (ξ i)`. -/
@[simp] theorem ampApply_apply (ξ : lp (fun _ : ι => H) 2) (a : H →L[ℂ] H) (i : ι) :
    ampApply ξ a i = a (ξ i) := rfl

/-- `ampApply ξ` is additive in the operator. -/
theorem ampApply_add (ξ : lp (fun _ : ι => H) 2) (a b : H →L[ℂ] H) :
    ampApply ξ (a + b) = ampApply ξ a + ampApply ξ b := by
  ext i; simp

/-- `ampApply ξ` respects subtraction of operators. -/
theorem ampApply_sub (ξ : lp (fun _ : ι => H) 2) (a b : H →L[ℂ] H) :
    ampApply ξ (a - b) = ampApply ξ a - ampApply ξ b := by
  ext i; simp

/-- `ampApply ξ` is homogeneous in the operator. -/
theorem ampApply_smul (ξ : lp (fun _ : ι => H) 2) (c : ℂ) (a : H →L[ℂ] H) :
    ampApply ξ (c • a) = c • ampApply ξ a := by
  ext i; simp

/-- `ampApply ξ` sends the identity operator to `ξ`. -/
@[simp] theorem ampApply_one (ξ : lp (fun _ : ι => H) 2) : ampApply ξ (1 : H →L[ℂ] H) = ξ := by
  ext i; simp

/-- The `ℓ²`-norm of `(a ξ_i)_i` is at most `‖a‖ * ‖ξ‖`. -/
theorem norm_ampApply_le (ξ : lp (fun _ : ι => H) 2) (a : H →L[ℂ] H) :
    ‖ampApply ξ a‖ ≤ ‖a‖ * ‖ξ‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (lp.norm_mapCLM_le 2 _ (norm_nonneg a) (fun _ => le_rfl))
      (norm_nonneg _))

/-- The vector-sum functional `a ↦ ∑ i, ⟪ξ i, a (ξ i)⟫`. -/
noncomputable def vecSum (ξ : lp (fun _ : ι => H) 2) (a : H →L[ℂ] H) : ℂ :=
  ⟪ξ, ampApply ξ a⟫_ℂ

/-- The vector-sum functional as an (absolutely convergent) sum of vector functionals. -/
theorem vecSum_eq_tsum (ξ : lp (fun _ : ι => H) 2) (a : H →L[ℂ] H) :
    vecSum ξ a = ∑' i, ⟪ξ i, a (ξ i)⟫_ℂ := by
  rw [vecSum, lp.inner_eq_tsum]; rfl

/-- The vector-sum functional is additive. -/
theorem vecSum_add (ξ : lp (fun _ : ι => H) 2) (a b : H →L[ℂ] H) :
    vecSum ξ (a + b) = vecSum ξ a + vecSum ξ b := by
  rw [vecSum, ampApply_add, inner_add_right]; rfl

/-- The vector-sum functional respects subtraction. -/
theorem vecSum_sub (ξ : lp (fun _ : ι => H) 2) (a b : H →L[ℂ] H) :
    vecSum ξ (a - b) = vecSum ξ a - vecSum ξ b := by
  rw [vecSum, ampApply_sub, inner_sub_right]; rfl

/-- The vector-sum functional is homogeneous. -/
theorem vecSum_smul (ξ : lp (fun _ : ι => H) 2) (c : ℂ) (a : H →L[ℂ] H) :
    vecSum ξ (c • a) = c * vecSum ξ a := by
  rw [vecSum, ampApply_smul, inner_smul_right]; rfl

/-- The vector-sum functional at the identity is `‖ξ‖²`. -/
theorem vecSum_one (ξ : lp (fun _ : ι => H) 2) : vecSum ξ 1 = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [vecSum, ampApply_one, inner_self_eq_norm_sq_to_K]; norm_cast

variable [CompleteSpace H]

/-- The inner product of `(a ξ_i)_i` and `(b ξ_i)_i` is the vector-sum functional at `a* b`. -/
theorem inner_ampApply (ξ : lp (fun _ : ι => H) 2) (a b : H →L[ℂ] H) :
    ⟪ampApply ξ a, ampApply ξ b⟫_ℂ = vecSum ξ (star a * b) := by
  rw [vecSum, lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1; ext i
  simp [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- The vector-sum functional is hermitian: it sends `a*` to the conjugate of its value at `a`. -/
theorem vecSum_star (ξ : lp (fun _ : ι => H) 2) (a : H →L[ℂ] H) :
    vecSum ξ (star a) = starRingEnd ℂ (vecSum ξ a) := by
  rw [vecSum, vecSum, lp.inner_eq_tsum, lp.inner_eq_tsum, Complex.conj_tsum]
  congr 1; ext i
  simp [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- The vector-sum functional at `a* a` is the squared `ℓ²`-norm of `(a ξ_i)_i`. -/
theorem vecSum_star_mul_self (ξ : lp (fun _ : ι => H) 2) (a : H →L[ℂ] H) :
    vecSum ξ (star a * a) = ((‖ampApply ξ a‖ ^ 2 : ℝ) : ℂ) := by
  rw [← inner_ampApply, inner_self_eq_norm_sq_to_K]; norm_cast

/-- The vector-sum functional is positive. -/
theorem vecSum_nonneg (ξ : lp (fun _ : ι => H) 2) {a : H →L[ℂ] H} (ha : 0 ≤ a) :
    0 ≤ vecSum ξ a := by
  obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  rw [vecSum_star_mul_self]
  exact Complex.zero_le_real.mpr (sq_nonneg _)

/-- The vector-sum functional is monotone. -/
theorem vecSum_mono (ξ : lp (fun _ : ι => H) 2) {a b : H →L[ℂ] H} (hab : a ≤ b) :
    vecSum ξ a ≤ vecSum ξ b := by
  have := vecSum_nonneg ξ (sub_nonneg.mpr hab)
  rwa [vecSum_sub, sub_nonneg] at this

/-- If the vector-sum functional of `ξ` is faithful on the von Neumann algebra `N`, then the
vectors `a' (ξ i)` with `a'` in the commutant of `N` span a dense subspace. -/
theorem topologicalClosure_span_commutant_eq_top (N : VonNeumannAlgebra H)
    (ξ : lp (fun _ : ι => H) 2) (hf : ∀ a ∈ N, ampApply ξ a = 0 → a = 0) :
    (Submodule.span ℂ {x : H | ∃ a' ∈ N.commutant, ∃ i, x = a' (ξ i)}).topologicalClosure = ⊤ := by
  set D₀ := Submodule.span ℂ {x : H | ∃ a' ∈ N.commutant, ∃ i, x = a' (ξ i)} with hD₀
  set D := D₀.topologicalClosure with hD
  have hDc : IsClosed (D : Set H) := D₀.isClosed_topologicalClosure
  have : CompleteSpace D := hDc.completeSpace_coe
  set P := D.starProjection with hP
  have hPproj : IsStarProjection P := isStarProjection_starProjection
  -- `D` is invariant under the commutant
  have hinv : ∀ y ∈ N.commutant, ∀ x ∈ D, y x ∈ D := by
    intro y hy x hx
    have h1 : ∀ x ∈ D₀, y x ∈ D₀ := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a', ha', i, rfl⟩ := hx
        exact Submodule.subset_span ⟨y * a', mul_mem hy ha', i, rfl⟩
      | zero => simp
      | add x z _ _ hx hz => rw [map_add]; exact add_mem hx hz
      | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
    have h2 : Set.MapsTo y (D₀ : Set H) (D₀ : Set H) := fun x hx => h1 x hx
    have h3 := h2.closure y.continuous
    rw [hD, ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact h3 (by rwa [hD, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx)
  have hPN : P ∈ N := by
    rw [VonNeumannAlgebra.IsStarProjection.mem_iff hPproj N]
    intro y hy
    rw [Module.End.mem_invtSubmodule]
    intro x hx
    rw [Submodule.mem_comap]
    rw [hP, Submodule.range_starProjection] at hx ⊢
    exact hinv y hy x hx
  have h1P : (1 - P) ∈ N := sub_mem (one_mem N) hPN
  have hξ : ∀ i, ξ i ∈ D := fun i =>
    D₀.le_topologicalClosure (Submodule.subset_span ⟨1, one_mem _, i, rfl⟩)
  have h0 : ampApply ξ (1 - P) = 0 := by
    ext i
    have h := Submodule.starProjection_eq_self_iff.mpr (hξ i)
    simp [hP, h]
  have h1 : 1 - P = 0 := hf _ h1P h0
  rw [eq_top_iff]
  intro x _
  have : P x = x := by
    have h := congrArg (fun T : H →L[ℂ] H => T x) h1
    simp only [sub_apply, one_apply_eq_self, zero_apply, sub_eq_zero] at h
    exact h.symm
  rw [← this, hP]
  exact Submodule.starProjection_apply_mem _ _

/-- A uniformly bounded sequence of operators that is Cauchy at every point of a dense set is
Cauchy at every point. -/
theorem cauchySeq_apply_of_dense {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (T : ℕ → E →L[ℂ] F) {C : ℝ}
    (hC : ∀ n, ‖T n‖ ≤ C) {s : Set E} (hs : Dense s)
    (h : ∀ y ∈ s, CauchySeq fun n => T n y) (x : E) : CauchySeq fun n => T n x := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨y, hy, hys⟩ := Metric.dense_iff.mp hs x (ε / (3 * (C + 1))) (by positivity)
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hy
  obtain ⟨n₀, hn₀⟩ := Metric.cauchySeq_iff.mp (h y hys) (ε / 3) (by positivity)
  refine ⟨n₀, fun m hm n hn => ?_⟩
  have key : ∀ k, ‖T k x - T k y‖ ≤ ε / 3 := by
    intro k
    rw [← map_sub]
    calc ‖T k (x - y)‖ ≤ ‖T k‖ * ‖x - y‖ := (T k).le_opNorm _
      _ ≤ C * (ε / (3 * (C + 1))) := mul_le_mul (hC k) hy.le (norm_nonneg _) hC0
      _ ≤ ε / 3 := by
        rw [show ε / (3 * (C + 1)) = (ε / 3) / (C + 1) by field_simp, ← mul_div_assoc,
          div_le_iff₀ (by positivity)]
        nlinarith
  have h2 := hn₀ m hm n hn
  rw [dist_eq_norm] at h2 ⊢
  calc ‖T m x - T n x‖ = ‖(T m x - T m y) + (T m y - T n y) - (T n x - T n y)‖ := by
        congr 1; abel
    _ ≤ ‖T m x - T m y‖ + ‖T m y - T n y‖ + ‖T n x - T n y‖ := by
        exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith [key m, key n]
    _ = ε := by ring

omit [CompleteSpace H] in
/-- A pointwise limit of positive operators is positive. -/
theorem nonneg_of_tendsto_apply {T : ℕ → H →L[ℂ] H} {S : H →L[ℂ] H} (hT : ∀ n, 0 ≤ T n)
    (h : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (S x))) : 0 ≤ S := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have hlim : Tendsto (fun n => ⟪T n x, x⟫_ℂ) atTop (𝓝 ⟪S x, x⟫_ℂ) :=
    (h x).inner tendsto_const_nhds
  have hpos : ∀ n, (RCLike.re ⟪T n x, x⟫_ℂ : ℂ) = ⟪T n x, x⟫_ℂ ∧ 0 ≤ RCLike.re ⟪T n x, x⟫_ℂ :=
    fun n => (ContinuousLinearMap.isPositive_iff_complex _).mp
      ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (hT n)) x
  have hre : Tendsto (fun n => RCLike.re ⟪T n x, x⟫_ℂ) atTop (𝓝 (RCLike.re ⟪S x, x⟫_ℂ)) :=
    (RCLike.continuous_re.tendsto _).comp hlim
  constructor
  · have h1 : Tendsto (fun n => ((RCLike.re ⟪T n x, x⟫_ℂ : ℝ) : ℂ)) atTop
        (𝓝 ((RCLike.re ⟪S x, x⟫_ℂ : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hre
    refine tendsto_nhds_unique h1 ?_
    have h2 : (fun n => ((RCLike.re ⟪T n x, x⟫_ℂ : ℝ) : ℂ)) = fun n => ⟪T n x, x⟫_ℂ :=
      funext fun n => (hpos n).1
    rw [h2]; exact hlim
  · exact ge_of_tendsto' hre fun n => (hpos n).2

/-- If the vector-sum functional of `ξ` is faithful on the von Neumann algebra `N`, the image of
the order interval `{h ∈ N | 0 ≤ h ≤ 1}` under `h ↦ (h ξ_i)_i` is closed in `ℓ²`. -/
theorem isClosed_image_ampApply (N : VonNeumannAlgebra H) (ξ : lp (fun _ : ι => H) 2)
    (hf : ∀ a ∈ N, ampApply ξ a = 0 → a = 0) :
    IsClosed (ampApply ξ '' {h : H →L[ℂ] H | h ∈ N ∧ 0 ≤ h ∧ h ≤ 1}) := by
  apply IsSeqClosed.isClosed
  intro u η hu hlim
  choose h hh using hu
  have hN : ∀ n, h n ∈ N := fun n => (hh n).1.1
  have h0 : ∀ n, 0 ≤ h n := fun n => (hh n).1.2.1
  have h1 : ∀ n, h n ≤ 1 := fun n => (hh n).1.2.2
  have hu' : ∀ n, ampApply ξ (h n) = u n := fun n => (hh n).2
  have hnorm : ∀ n, ‖h n‖ ≤ 1 := fun n =>
    (CStarAlgebra.norm_le_one_iff_of_nonneg (h n) (h0 n)).mpr (h1 n)
  have hcoord : ∀ i, Tendsto (fun n => h n (ξ i)) atTop (𝓝 (η i)) := by
    intro i
    have h2 := ((lp.evalCLM ℂ (fun _ : ι => H) 2 i).continuous.tendsto η).comp hlim
    have h3 : (fun n => h n (ξ i)) = (lp.evalCLM ℂ (fun _ : ι => H) 2 i) ∘ u := by
      funext n
      rw [Function.comp_apply, ← hu' n]
      rfl
    rw [h3]
    exact h2
  set D₀ := Submodule.span ℂ {x : H | ∃ a' ∈ N.commutant, ∃ i, x = a' (ξ i)} with hD₀
  have hconv : ∀ x ∈ D₀, ∃ y, Tendsto (fun n => h n x) atTop (𝓝 y) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a', ha', i, rfl⟩ := hx
      refine ⟨a' (η i), ?_⟩
      have e : (fun n => h n (a' (ξ i))) = fun n => a' (h n (ξ i)) := by
        funext n
        have h2 := (mem_commutant_iff.mp ha') (h n) (hN n)
        exact congrArg (fun T : H →L[ℂ] H => T (ξ i)) h2
      rw [e]
      exact (a'.continuous.tendsto _).comp (hcoord i)
    | zero => exact ⟨0, by simp⟩
    | add x z _ _ hx hz =>
      obtain ⟨y, hy⟩ := hx
      obtain ⟨w, hw⟩ := hz
      exact ⟨y + w, by simpa using hy.add hw⟩
    | smul c x _ hx =>
      obtain ⟨y, hy⟩ := hx
      exact ⟨c • y, by simpa using hy.const_smul c⟩
  have hdense : Dense (D₀ : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact topologicalClosure_span_commutant_eq_top N ξ hf
  have hcauchy : ∀ x, CauchySeq fun n => h n x :=
    cauchySeq_apply_of_dense h hnorm hdense fun y hy => (hconv y hy).choose_spec.cauchySeq
  have hex : ∀ x, ∃ y, Tendsto (fun n => h n x) atTop (𝓝 y) := fun x =>
    cauchySeq_tendsto_of_complete (hcauchy x)
  choose f hf' using hex
  have hpi : Tendsto (fun n x => h n x) atTop (𝓝 f) := tendsto_pi_nhds.mpr hf'
  set g := continuousLinearMapOfTendsto h hpi with hg
  have hgt : ∀ x, Tendsto (fun n => h n x) atTop (𝓝 (g x)) := hf'
  refine ⟨g, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← N.commutant_commutant, mem_commutant_iff]
    intro a' ha'
    ext x
    have l1 : Tendsto (fun n => a' (h n x)) atTop (𝓝 (a' (g x))) :=
      (a'.continuous.tendsto _).comp (hgt x)
    have l2 : Tendsto (fun n => h n (a' x)) atTop (𝓝 (g (a' x))) := hgt (a' x)
    have e : (fun n => a' (h n x)) = fun n => h n (a' x) := by
      funext n
      have h2 := (mem_commutant_iff.mp ha') (h n) (hN n)
      exact (congrArg (fun T : H →L[ℂ] H => T x) h2).symm
    rw [e] at l1
    exact tendsto_nhds_unique l1 l2
  · exact nonneg_of_tendsto_apply h0 hgt
  · rw [← sub_nonneg]
    refine nonneg_of_tendsto_apply (T := fun n => 1 - h n) (fun n => sub_nonneg.mpr (h1 n))
      fun x => ?_
    simpa using (tendsto_const_nhds (x := x)).sub (hgt x)
  · ext i
    exact tendsto_nhds_unique (hgt (ξ i)) (hcoord i)

end VonNeumannAlgebra
