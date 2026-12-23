/-
States, their limits, and their transport by limits of inner automorphisms.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.States
import Canon.Lemmas.LatticeDynamics.InfiniteVolume
import Canon.Quantum.Lattice.QuasiLocal
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.InnerProductSpace.Defs

/-!
# States and their limits

A state of a unital C⋆-algebra has the Cauchy–Schwarz inequality, and a state of value one on a
projection only sees the corner of that projection.  A limit of inner automorphisms that
intertwine two sequences of elements carries the limit states of the one bijectively onto those of
the other, and limits of states of energy tending to the least one have the ground state property.

* `CStarAlgebra.IsState.apply_corner`
* `Quantum.Lattice.bijOn_comp_limitStates`
* `Quantum.Lattice.nonneg_apply_of_lowEnergy`
-/

open Filter Topology Set ComplexOrder
open scoped ComplexConjugate

namespace CStarAlgebra.IsState

variable {A : Type*} [CStarAlgebra A]

variable {ω : A →ₗ[ℂ] ℂ} (hω : IsState ω)
include hω

/-- The value at `a⋆ a` is real. -/
theorem im_star_mul_self (a : A) : (ω (star a * a)).im = 0 :=
  (Complex.nonneg_iff.1 (hω.apply_star_mul_self_nonneg a)).2.symm

/-- A state commutes with the adjoint. -/
theorem apply_star (x : A) : ω (star x) = conj (ω x) := by
  have h1 := hω.im_star_mul_self (x + 1)
  have h2 := hω.im_star_mul_self (x + Complex.I • 1)
  have hx := hω.im_star_mul_self x
  simp only [star_add, star_one, star_smul, RCLike.star_def, Complex.conj_I, add_mul, mul_add,
    one_mul, mul_one, smul_mul_assoc, mul_smul_comm, neg_smul, map_add, map_neg, map_smul,
    neg_mul, smul_eq_mul, Complex.add_im, Complex.neg_im, Complex.neg_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, hω.apply_one, Complex.one_im, zero_mul, neg_zero, hx] at h1 h2
  refine Complex.ext ?_ ?_
  · rw [Complex.conj_re]; linarith
  · rw [Complex.conj_im]; linarith

/-- The Cauchy–Schwarz inequality. -/
theorem norm_apply_star_mul_sq_le (a b : A) :
    ‖ω (star a * b)‖ ^ 2 ≤ (ω (star a * a)).re * (ω (star b * b)).re := by
  let c : PreInnerProductSpace.Core ℂ A :=
    { inner := fun x y => ω (star x * y)
      conj_inner_symm := fun x y => by rw [← hω.apply_star, star_mul, star_star]
      re_inner_nonneg := fun x => (Complex.nonneg_iff.1 (hω.apply_star_mul_self_nonneg x)).1
      add_left := fun x y z => by rw [star_add, add_mul, map_add]
      smul_left := fun x y r => by simp [star_smul] }
  have h := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ A _ _ _ c a b
  have hsymm : ‖ω (star b * a)‖ = ‖ω (star a * b)‖ := by
    rw [← RCLike.norm_conj (ω (star a * b)), ← hω.apply_star, star_mul, star_star]
  change ‖ω (star a * b)‖ * ‖ω (star b * a)‖ ≤ _ at h
  rw [hsymm] at h
  rw [sq]
  exact h

/-- A state of value one on a star projection only sees its corner. -/
theorem apply_corner {p : A} (hp : IsStarProjection p) (h1 : ω p = 1) (x : A) :
    ω x = ω (p * x * p) := by
  have hq0 : ω (star (1 - p) * (1 - p)) = 0 := by
    rw [star_sub, star_one, hp.isSelfAdjoint.star_eq, hp.one_sub.isIdempotentElem.eq, map_sub,
      hω.apply_one, h1, sub_self]
  have hzero : ∀ y, ω ((1 - p) * y) = 0 := fun y => by
    have h := hω.norm_apply_star_mul_sq_le (1 - p) y
    rw [hq0, Complex.zero_re, zero_mul, star_sub, star_one, hp.isSelfAdjoint.star_eq] at h
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _)))
  have hzero' : ω (p * x * (1 - p)) = 0 := by
    rw [← star_star (p * x * (1 - p)), hω.apply_star, star_mul, star_sub, star_one,
      hp.isSelfAdjoint.star_eq, hzero, map_zero]
  calc ω x = ω (p * x * p + p * x * (1 - p) + (1 - p) * x) := by
        congr 1
        simp only [mul_sub, sub_mul, mul_one, one_mul]
        abel
    _ = ω (p * x * p) := by rw [map_add, map_add, hzero', hzero, add_zero, add_zero]

end CStarAlgebra.IsState

namespace Quantum.Lattice

open CStarAlgebra (IsState)

variable {A : Type*} [CStarAlgebra A]

/-- A pointwise limit of states is a state. -/
theorem _root_.CStarAlgebra.IsState.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {η : ι → A →ₗ[ℂ] ℂ}
    (hη : ∀ k, IsState (η k)) {ω : A →ₗ[ℂ] ℂ}
    (h : ∀ a, Tendsto (fun k => η k a) l (𝓝 (ω a))) : IsState ω := by
  refine ⟨fun a => ?_, tendsto_nhds_unique (h 1) (by simp [(hη _).apply_one])⟩
  rw [Complex.nonneg_iff]
  refine ⟨ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp (h _))
    fun k => (Complex.nonneg_iff.1 ((hη k).apply_star_mul_self_nonneg a)).1, ?_⟩
  refine (tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp (h _)) ?_).symm
  exact tendsto_const_nhds.congr fun k => ((hη k).im_star_mul_self a).symm

/-- Limit states are states. -/
theorem isState_of_mem_limitStates {V : Type*} [DecidableEq V] {d : V → ℕ}
    {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {hι : IsQuasiLocalAlgebra d ι}
    {Φ : ∀ X : Finset V, VolumeOp d X} {Λ : ℕ → Finset V} {I : ℕ → Set ℝ} {ω : A →ₗ[ℂ] ℂ}
    (h : ω ∈ limitStates hι Φ Λ I) : IsState ω := by
  obtain ⟨n, η, -, hη, hlim⟩ := h
  exact IsState.of_tendsto (fun k => (hη k).1) hlim

/-- Composition with a limit of inner automorphisms intertwining `p` and `q` turns a limit of
states of value one on `p` into one of states of value one on `q`. -/
theorem exists_tendsto_comp {p q u : ℕ → A} (hu : ∀ n, u n ∈ unitary A)
    (hq : ∀ n, q n * u n = u n * p n) (α : A → A)
    (hα : ∀ a, Tendsto (fun n => star (u n) * a * u n) atTop (𝓝 (α a)))
    {ω ω' : A →ₗ[ℂ] ℂ} (hω : ∃ (n : ℕ → ℕ) (η : ℕ → A →ₗ[ℂ] ℂ), Tendsto n atTop atTop ∧
      (∀ k, IsState (η k) ∧ η k (p (n k)) = 1) ∧ ∀ a, Tendsto (fun k => η k a) atTop (𝓝 (ω a)))
    (hω' : ∀ a, ω' a = ω (α a)) :
    ∃ (n : ℕ → ℕ) (η : ℕ → A →ₗ[ℂ] ℂ), Tendsto n atTop atTop ∧
      (∀ k, IsState (η k) ∧ η k (q (n k)) = 1) ∧
        ∀ a, Tendsto (fun k => η k a) atTop (𝓝 (ω' a)) := by
  obtain ⟨n, η, hn, hη, hlim⟩ := hω
  refine ⟨n, fun k => (η k).comp ((LinearMap.mulLeft ℂ (star (u (n k)))).comp
    (LinearMap.mulRight ℂ (u (n k)))), hn, fun k => ⟨⟨fun a => ?_, ?_⟩, ?_⟩, fun a => ?_⟩
  · simpa [mul_assoc, star_mul] using (hη k).1.apply_star_mul_self_nonneg (a * u (n k))
  · simp [Unitary.star_mul_self_of_mem (hu (n k)), (hη k).1.apply_one]
  · simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    rw [← mul_assoc, LatticeDynamics.star_mul_mul_eq_of_intertwines (hu _) (hq _), (hη k).2]
  · have h := LatticeDynamics.tendsto_functional_apply (C := 1)
      (fun k x => by rw [one_mul]; exact (hη k).1.norm_apply_le x) hlim ((hα a).comp hn)
    rw [hω' a]
    simpa [mul_assoc, Function.comp_def] using h

/-- **Transport of limit states.** A star automorphism that is the limit of inner automorphisms
intertwining the spectral projections of two interactions carries the limit states of the one
bijectively onto those of the other. -/
theorem bijOn_comp_limitStates {V : Type*} [DecidableEq V] {d : V → ℕ}
    {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι)
    {Φ Ψ : ∀ X : Finset V, VolumeOp d X} {Λ : ℕ → Finset V} {I J : ℕ → Set ℝ} {p q u : ℕ → A}
    (hp : ∀ n, ι (Λ n) (SpectralFlow.spectralProjection (volumeHamiltonian Φ (Λ n)) (I n)) = p n)
    (hq' : ∀ n, ι (Λ n) (SpectralFlow.spectralProjection (volumeHamiltonian Ψ (Λ n)) (J n)) = q n)
    (hu : ∀ n, u n ∈ unitary A) (hq : ∀ n, q n * u n = u n * p n) (α : A ≃⋆ₐ[ℂ] A)
    (hα : ∀ a, Tendsto (fun n => star (u n) * a * u n) atTop (𝓝 (α a))) :
    BijOn (fun ω : A →ₗ[ℂ] ℂ => ω ∘ₗ α.toAlgEquiv.toLinearMap) (limitStates hι Φ Λ I)
      (limitStates hι Ψ Λ J) := by
  simp only [limitStates, hp, hq']
  have hinv : ∀ n, p n * star (u n) = star (u n) * q n := fun n => by
    calc p n * star (u n) = star (u n) * (u n * p n) * star (u n) := by
          rw [← mul_assoc, Unitary.star_mul_self_of_mem (hu n), one_mul]
      _ = star (u n) * q n := by
          rw [← hq n, mul_assoc, mul_assoc, Unitary.mul_star_self_of_mem (hu n), mul_one]
  have hαsymm : ∀ a, Tendsto (fun n => star (star (u n)) * a * star (u n)) atTop
      (𝓝 (α.symm a)) := fun a => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (tendsto_iff_norm_sub_tendsto_zero.1 (hα (α.symm a)))
    rw [star_star, StarAlgEquiv.apply_symm_apply]
    calc ‖u n * a * star (u n) - α.symm a‖
        = ‖star (star (u n)) * (a - star (u n) * α.symm a * u n) * star (u n)‖ := by
          rw [star_star, mul_sub, sub_mul, ← mul_assoc, ← mul_assoc,
            Unitary.mul_star_self_of_mem (hu n), one_mul, mul_assoc _ (u n),
            Unitary.mul_star_self_of_mem (hu n), mul_one]
      _ ≤ ‖a - star (u n) * α.symm a * u n‖ :=
          LatticeDynamics.norm_star_mul_mul_le (Unitary.star_mem (hu n)) _
      _ = _ := norm_sub_rev _ _
  refine ⟨fun ω hω => exists_tendsto_comp hu hq α hα hω fun a => rfl, fun ω _ ω' _ h => ?_,
    fun ω hω => ⟨ω ∘ₗ α.symm.toAlgEquiv.toLinearMap, ?_, ?_⟩⟩
  · refine LinearMap.ext fun a => ?_
    simpa using LinearMap.congr_fun h (α.symm a)
  · exact exists_tendsto_comp (fun n => Unitary.star_mem (hu n)) hinv α.symm hαsymm hω
      fun a => rfl
  · refine LinearMap.ext fun a => ?_
    simp

/-- Limits of states with energy tending to the least one give the ground state inequality: if
`H k - E k = b⋆ b` has norm at most `ε k → 0` on the projection `p k` carrying the state `η k`, and
`a⋆ [H k, a]` is eventually the constant `c`, then the limit of `η k` is real nonnegative at
`c`. -/
theorem nonneg_apply_of_lowEnergy {η : ℕ → A →ₗ[ℂ] ℂ} {ω : A →ₗ[ℂ] ℂ} {H p : ℕ → A}
    {E ε : ℕ → ℝ} {a c : A} (hη : ∀ k, IsState (η k)) (hp : ∀ k, IsStarProjection (p k))
    (h1 : ∀ k, η k (p k) = 1) (hpos : ∀ k, ∃ b, H k - (E k : ℂ) • (1 : A) = star b * b)
    (hlow : ∀ k, ‖(H k - (E k : ℂ) • (1 : A)) * p k‖ ≤ ε k) (hε : Tendsto ε atTop (𝓝 0))
    (hc : ∀ᶠ k in atTop, star a * (H k * a - a * H k) = c)
    (hlim : Tendsto (fun k => η k c) atTop (𝓝 (ω c))) : 0 ≤ ω c := by
  set K := fun k => H k - (E k : ℂ) • (1 : A) with hK
  have hsplit : ∀ k, star a * (H k * a - a * H k) = star a * K k * a - star a * a * K k := by
    intro k
    simp only [hK, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc]
    abel
  have herr : Tendsto (fun k => η k (star a * a * K k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_)
      (by simpa using hε.const_mul (‖star a * a‖ : ℝ))
    rw [(hη k).apply_corner (hp k) (h1 k), mul_assoc (p k), mul_assoc (star a * a)]
    refine ((hη k).norm_apply_le _).trans ?_
    have hpn : ‖p k‖ ≤ 1 := by
      rcases eq_or_ne ‖p k‖ 0 with h | h
      · rw [h]; exact zero_le_one
      · exact (mul_right_cancel₀ h (by rw [← CStarRing.norm_star_mul_self,
          (hp k).isSelfAdjoint.star_eq, (hp k).isIdempotentElem.eq, one_mul])).le
    calc ‖p k * (star a * a * (K k * p k))‖ ≤ ‖p k‖ * (‖star a * a‖ * ‖K k * p k‖) :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * (‖star a * a‖ * ε k) :=
          mul_le_mul hpn (mul_le_mul_of_nonneg_left (hlow k) (norm_nonneg _)) (by positivity)
            zero_le_one
      _ = _ := one_mul _
  have hlim' : Tendsto (fun k => η k (star a * K k * a)) atTop (𝓝 (ω c)) := by
    refine (by simpa using hlim.add herr : Tendsto _ atTop (𝓝 (ω c))).congr' ?_
    filter_upwards [hc] with k hk
    rw [← hk, hsplit k, map_sub, sub_add_cancel]
  refine isClosed_Ici.mem_of_tendsto hlim' (Eventually.of_forall fun k => ?_)
  obtain ⟨b, hb⟩ := hpos k
  rw [Set.mem_Ici, show star a * K k * a = star (b * a) * (b * a) by
    simp only [hK, hb, star_mul, mul_assoc]]
  exact (hη k).apply_star_mul_self_nonneg _

end Quantum.Lattice
