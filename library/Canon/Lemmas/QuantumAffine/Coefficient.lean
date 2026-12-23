import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Matrix coefficients of Drinfeld currents between generalised eigenspaces

The modes of a current `x(w)` and the modes of a Cartan series `φ(u)` satisfy exchange relations
linear in both. Here these relations are evaluated on joint generalised eigenspaces: a nonzero
family of maps between two such spaces has a scalar coefficient on which the relations hold with
the eigenvalues put in, and this coefficient is a geometric sequence in the mode of the current.
It follows that the two eigenvalue series differ by a linear fractional factor whose pole is
determined by the ratio of that sequence.
-/

open PowerSeries

namespace QuantumAffine

section Eigenvector

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Pairwise commuting nilpotent endomorphisms have a common kernel vector modulo any proper
subspace: some vector outside the subspace is sent into it by all of them. The subspace need
not be invariant. -/
theorem exists_notMem_forall_apply_mem [FiniteDimensional K V] (S : Set (Module.End K V))
    (hc : ∀ a ∈ S, ∀ b ∈ S, Commute a b) (hn : ∀ a ∈ S, IsNilpotent a)
    {P : Submodule K V} (hP : P ≠ ⊤) :
    ∃ v ∉ P, ∀ a ∈ S, a v ∈ P := by
  classical
  let orb : V → Submodule K V := fun v =>
    Submodule.span K ((fun M : Module.End K V => M v) '' (Submonoid.closure S : Set _))
  have hself : ∀ v, v ∈ orb v := fun v => Submodule.subset_span ⟨1, one_mem _, rfl⟩
  obtain ⟨v, hv, hmin⟩ := (inferInstance : WellFoundedLT (Submodule K V)).wf.has_min
    (orb '' {v | v ∉ P}) (by
      obtain ⟨v, hv⟩ : ∃ v, v ∉ P := by
        by_contra h; push Not at h; exact hP (Submodule.eq_top_iff'.mpr h)
      exact ⟨orb v, v, hv, rfl⟩)
  obtain ⟨v, hvP, rfl⟩ := hv
  refine ⟨v, hvP, fun a ha => ?_⟩
  by_contra haP
  have hcomm : ∀ M ∈ Submonoid.closure S, Commute a M := by
    intro M hM
    induction hM using Submonoid.closure_induction with
    | mem x hx => exact hc a ha x hx
    | one => exact Commute.one_right a
    | mul x y _ _ hx hy => exact hx.mul_right hy
  have hmap : (orb v).map a = orb (a v) := by
    rw [Submodule.map_span, Set.image_image]
    congr 1
    refine Set.image_congr fun M hM => ?_
    exact congrArg (fun f : Module.End K V => f v) (hcomm M hM).eq
  have hle : orb (a v) ≤ orb v := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨M, hM, rfl⟩
    exact Submodule.subset_span ⟨M * a, mul_mem hM (Submonoid.subset_closure ha), rfl⟩
  have heq : orb (a v) = orb v :=
    hle.eq_or_lt.resolve_right (hmin _ ⟨a v, haP, rfl⟩)
  obtain ⟨k, hk⟩ := hn a ha
  have hpow : ∀ j : ℕ, (orb v).map (a ^ j) = orb v := by
    intro j
    induction j with
    | zero => exact Submodule.map_id _
    | succ j ih =>
      rw [pow_succ, Module.End.mul_eq_comp, Submodule.map_comp, hmap, heq, ih]
  have h0 := hpow k
  rw [hk, Submodule.map_zero] at h0
  have : v ∈ (⊥ : Submodule K V) := h0 ▸ hself v
  exact hvP (by rw [(Submodule.mem_bot K).mp this]; exact P.zero_mem)

/-- A nonzero family of maps between two generalised eigenspaces has a nonzero scalar
coefficient on which both sides act by their eigenvalues. -/
theorem exists_scalar_coefficient [FiniteDimensional K V] [FiniteDimensional K W]
    {ι : Type*} {ν : Type*} (φ : ι → Module.End K W) (ψ : ι → Module.End K V)
    (p' p : ι → K) (hφ : ∀ i j, Commute (φ i) (φ j)) (hψ : ∀ i j, Commute (ψ i) (ψ j))
    (hφn : ∀ i, IsNilpotent (φ i - algebraMap K _ (p' i)))
    (hψn : ∀ i, IsNilpotent (ψ i - algebraMap K _ (p i)))
    (f : ν → V →ₗ[K] W) (hf : ∃ n, f n ≠ 0) :
    ∃ (v : V) (l : Module.Dual K W), (∃ n, l (f n v) ≠ 0) ∧
      (∀ i n, l (φ i (f n v)) = p' i * l (f n v)) ∧
      (∀ i n, l (f n (ψ i v)) = p i * l (f n v)) := by
  have hP : (⨅ n, LinearMap.ker (f n)) ≠ ⊤ := by
    obtain ⟨n, hn⟩ := hf
    refine fun h => hn (LinearMap.ker_eq_top.mp (eq_top_iff.mpr ?_))
    exact h ▸ iInf_le _ n
  obtain ⟨v, hv, hvS⟩ := exists_notMem_forall_apply_mem
    (Set.range fun i => ψ i - algebraMap K _ (p i))
    (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact ((hψ i j).sub_left (Algebra.commutes _ _)).sub_right
        ((show Commute _ _ from (Algebra.commutes _ _).symm).sub_left (Algebra.commutes _ _)))
    (by rintro _ ⟨i, rfl⟩; exact hψn i) hP
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, not_forall] at hv
  obtain ⟨n, hn⟩ := hv
  have hv' : ∀ i n, f n (ψ i v) = p i • f n v := fun i n => by
    have := (Submodule.mem_iInf _).mp (hvS _ ⟨i, rfl⟩) n
    simpa [sub_eq_zero, Module.algebraMap_end_apply] using this
  let P : Submodule K (Module.Dual K W) :=
    ⨅ n, LinearMap.ker (Module.Dual.eval K W (f n v))
  have hP' : P ≠ ⊤ := by
    obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero K hn
    intro h
    have : l ∈ P := h ▸ Submodule.mem_top
    exact hl (LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp this n))
  obtain ⟨l, hl, hlS⟩ := exists_notMem_forall_apply_mem
    (Set.range fun i => (φ i - algebraMap K _ (p' i)).dualMap)
    (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      have h : Commute (φ i - algebraMap K _ (p' i)) (φ j - algebraMap K _ (p' j)) :=
        ((hφ i j).sub_left (Algebra.commutes _ _)).sub_right
          ((show Commute _ _ from (Algebra.commutes _ _).symm).sub_left (Algebra.commutes _ _))
      refine LinearMap.ext fun l => LinearMap.ext fun w => ?_
      exact congrArg (fun g : Module.End K W => l (g w)) h.symm.eq)
    (by
      rintro _ ⟨i, rfl⟩
      obtain ⟨k, hk⟩ := hφn i
      refine ⟨k, ?_⟩
      have : ∀ (g : Module.End K W) (j : ℕ),
          (g.dualMap : Module.End K (Module.Dual K W)) ^ j = (g ^ j).dualMap := by
        intro g j
        induction j with
        | zero => rfl
        | succ j ih => rw [pow_succ, ih, pow_succ']; rfl
      rw [this, hk]
      exact map_zero Module.Dual.transpose) hP'
  simp only [P, Submodule.mem_iInf, LinearMap.mem_ker, Module.Dual.eval_apply, not_forall] at hl
  refine ⟨v, l, hl, fun i n => ?_, fun i n => by rw [hv' i n, map_smul, smul_eq_mul]⟩
  have := (Submodule.mem_iInf _).mp (hlS _ ⟨i, rfl⟩) n
  simp only [LinearMap.mem_ker, Module.Dual.eval_apply, LinearMap.dualMap_apply,
    LinearMap.sub_apply, Module.algebraMap_end_apply, map_sub, map_smul, smul_eq_mul,
    sub_eq_zero] at this
  exact this

end Eigenvector

section Exchange

variable {K : Type*} [Field K]

/-- The exchange relation of `φ⁺(u)` with a coefficient of ratio `c` fixes the target series:
it is the source one times `(t - c X) / (1 - t c X)`. No condition is put on `t`. -/
theorem series_eq_of_exchange {g : ℤ → K} {n₀ : ℤ} (hn₀ : g n₀ ≠ 0) {t c : K}
    (hc : g (n₀ + 1) = c * g n₀) {p' p : ℕ → K} (h0 : p' 0 = t * p 0)
    (h : ∀ m, (p' (m + 1) - t * p (m + 1)) * g n₀ = (t * p' m - p m) * g (n₀ + 1)) :
    (1 - C (t * c) * X) * mk p' = (C t - C c * X) * mk p := by
  have hrec : ∀ m, p' (m + 1) - t * p (m + 1) = (t * p' m - p m) * c := fun m => by
    refine mul_right_cancel₀ hn₀ ?_
    rw [h m, hc]; ring
  refine PowerSeries.ext fun m => ?_
  cases m with
  | zero => simp [sub_mul, mul_assoc, h0]
  | succ m =>
    simp only [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_mk]
    linear_combination hrec m

/-- A coefficient satisfying the exchange relation of `φ⁺(u)` with a current of degree `t` is
geometric in the mode, and the target eigenvalue series is the source one times
`(t - c X) / (1 - t c X)`, where `c` is the ratio of the sequence. -/
theorem exists_ratio_of_exchange {g : ℤ → K} (hg : ∃ n, g n ≠ 0) {t : K} (ht : t * t ≠ 1)
    {p' p : ℕ → K} (hp : p 0 ≠ 0) (h0 : ∀ n, p' 0 * g n = t * p 0 * g n)
    (h : ∀ m n, (p' (m + 1) - t * p (m + 1)) * g n = (t * p' m - p m) * g (n + 1)) :
    ∃ c ≠ 0, (∀ n, g n = c ^ n * g 0) ∧
      (1 - C (t * c) * X) * mk p' = (C t - C c * X) * mk p := by
  obtain ⟨n₀, hn₀⟩ := hg
  have hp0 : p' 0 = t * p 0 := mul_right_cancel₀ hn₀ (h0 n₀)
  have hd : t * p' 0 - p 0 ≠ 0 := by
    rw [hp0, show t * (t * p 0) - p 0 = (t * t - 1) * p 0 by ring]
    exact mul_ne_zero (sub_ne_zero.mpr ht) hp
  set c := (p' 1 - t * p 1) / (t * p' 0 - p 0) with hc
  have hstep : ∀ n, g (n + 1) = c * g n := fun n => by
    have h' : (p' 1 - t * p 1) * g n = (t * p' 0 - p 0) * g (n + 1) := h 0 n
    rw [hc, div_mul_eq_mul_div, eq_div_iff hd, h', mul_comm]
  have hc0 : c ≠ 0 := fun h0' => hn₀ (by simpa [h0'] using hstep (n₀ - 1))
  have hgeo : ∀ n, g n = c ^ n * g 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [hstep, ih, zpow_add_one₀ hc0]; ring
    | pred n ih =>
      have := hstep (-↑n - 1)
      rw [sub_add_cancel, ih] at this
      rw [zpow_sub_one₀ hc0]
      field_simp
      linear_combination -this
  exact ⟨c, hc0, hgeo, series_eq_of_exchange hn₀ (hstep n₀) hp0 fun m => h m n₀⟩

/-- The exchange relation of `φ⁻(u)` with a geometric coefficient of ratio `c` fixes the series
in `u⁻¹` by the same linear fractional factor, expanded at infinity. -/
theorem series_eq_of_exchange_neg {g : ℤ → K} {n₀ : ℤ} (hn₀ : g n₀ ≠ 0) {t c : K}
    (hc : g (n₀ + 1) = c * g n₀) {p' p : ℕ → K} (h0 : t * p' 0 = p 0)
    (h : ∀ m, (p' m - t * p m) * g n₀ = (t * p' (m + 1) - p (m + 1)) * g (n₀ + 1)) :
    (C (c * t) - X) * mk p' = (C c - C t * X) * mk p := by
  have hrec : ∀ m, p' m - t * p m = (t * p' (m + 1) - p (m + 1)) * c := fun m => by
    refine mul_right_cancel₀ hn₀ ?_
    rw [h m, hc]; ring
  refine PowerSeries.ext fun m => ?_
  cases m with
  | zero => simp [sub_mul, mul_assoc, h0]
  | succ m =>
    simp only [sub_mul, mul_assoc, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_mk]
    linear_combination (-hrec m)

end Exchange

end QuantumAffine
