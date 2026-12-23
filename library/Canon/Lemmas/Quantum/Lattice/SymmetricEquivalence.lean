/-
Symmetric equivalence of the states of a spin chain is an equivalence relation.
-/
import Canon.Lemmas.Quantum.Lattice.SymmetricPath
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Symmetric equivalence is an equivalence relation

Symmetric paths of interactions can be run backwards and one after the other.  So the relation of
states that their time-one flows define is an equivalence relation.

* `Quantum.Lattice.IsSymmetricChainPath.add`: sums of reparametrised paths.
* `Quantum.Lattice.IsQuasiLocalAlgebra.equivalence_areSymmetricallyEquivalent`: the theorem.
-/

open Set Filter
open scoped Topology CStarAlgebra

namespace Quantum.Lattice

variable {n : ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset ℤ, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A} {hι : IsQuasiLocalAlgebra (fun _ => n) ι}
  {G : Type*} {β : G → A ≃⋆ₐ[ℂ] A} {Φ Ψ : ℝ → ∀ X : Finset ℤ, VolumeOp (fun _ => n) X}

/-- Real linear combinations of self-adjoint elements are self-adjoint. -/
theorem isSelfAdjoint_add_smul {B : Type*} [CStarAlgebra B] {a b : B} (ha : IsSelfAdjoint a)
    (hb : IsSelfAdjoint b) (c d : ℝ) : IsSelfAdjoint ((c : ℂ) • a + (d : ℂ) • b) :=
  (IsSelfAdjoint.smul (Complex.conj_ofReal c) ha).add (.smul (Complex.conj_ofReal d) hb)

/-- Stretched exponentials of integers grow with the rate and the exponent. -/
theorem exp_mul_rpow_le {a a' θ θ' : ℝ} (ha : 0 ≤ a) (haa' : a ≤ a') (hθ : 0 < θ) (hθθ' : θ ≤ θ')
    (m : ℤ) : Real.exp (a * |(m : ℝ)| ^ θ) ≤ Real.exp (a' * |(m : ℝ)| ^ θ') := by
  refine Real.exp_le_exp.2 ?_
  rcases eq_or_ne m 0 with rfl | hm
  · simp [Real.zero_rpow hθ.ne', Real.zero_rpow (hθ.trans_le hθθ').ne']
  · have h1 : 1 ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    exact mul_le_mul haa' (Real.rpow_le_rpow_of_exponent_le h1 hθθ') (by positivity)
      (ha.trans haa')

/-- **Sums of paths.** Linear combinations of symmetric paths, each run through in its own time,
with continuous real coefficients. -/
theorem IsSymmetricChainPath.add (hΦ : IsSymmetricChainPath hι β Φ)
    (hΨ : IsSymmetricChainPath hι β Ψ) {c d f g : ℝ → ℝ} (hc : Continuous c) (hd : Continuous d)
    (hf : Continuous f) (hg : Continuous g) (hf' : MapsTo f (Icc 0 1) (Icc 0 1))
    (hg' : MapsTo g (Icc 0 1) (Icc 0 1)) :
    IsSymmetricChainPath hι β fun s X => (c s : ℂ) • Φ (f s) X + (d s : ℂ) • Ψ (g s) X where
  isSelfAdjoint s hs X := isSelfAdjoint_add_smul (B := VolumeOp (fun _ => n) X)
    (hΦ.isSelfAdjoint _ (hf' hs) X) (hΨ.isSelfAdjoint _ (hg' hs) X) _ _
  continuousOn X := by
    have h1 := (hΦ.continuousOn X).comp hf.continuousOn hf'
    have h2 := (hΨ.continuousOn X).comp hg.continuousOn hg'
    exact ((Complex.continuous_ofReal.comp hc).continuousOn.smul h1).add
      ((Complex.continuous_ofReal.comp hd).continuousOn.smul h2)
  invariant k s hs X := by
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, hΦ.invariant k _ (hf' hs) X,
      hΨ.invariant k _ (hg' hs) X]
  decay := by
    obtain ⟨a, ha, θ, hθ, C, hC⟩ := hΦ.decay
    obtain ⟨a', ha', θ', hθ', C', hC'⟩ := hΨ.decay
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.continuousOn (s := Icc 0 1))
    obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn (hd.continuousOn (s := Icc 0 1))
    refine ⟨min a a', lt_min ha ha', min θ θ', ⟨lt_min hθ.1 hθ'.1, min_lt_of_left_lt hθ.2⟩,
      M * C + M' * C', fun s hs x y S hS => ?_⟩
    have h1 := hC _ (hf' hs) x y S hS
    have h2 := hC' _ (hg' hs) x y S hS
    have e1 := exp_mul_rpow_le (lt_min ha ha').le (min_le_left a a') (lt_min hθ.1 hθ'.1)
      (min_le_left θ θ') (x - y)
    have e2 := exp_mul_rpow_le (lt_min ha ha').le (min_le_right a a') (lt_min hθ.1 hθ'.1)
      (min_le_right θ θ') (x - y)
    have hs1 : ∑ X ∈ S, ‖(c s : ℂ) • Φ (f s) X + (d s : ℂ) • Ψ (g s) X‖ ≤
        M * ∑ X ∈ S, ‖Φ (f s) X‖ + M' * ∑ X ∈ S, ‖Ψ (g s) X‖ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun X _ => (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real]
      exact add_le_add (mul_le_mul_of_nonneg_right (hM s hs) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (hM' s hs) (norm_nonneg _))
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM s hs)
    have hM0' : 0 ≤ M' := (norm_nonneg _).trans (hM' s hs)
    have p1 : 0 ≤ ∑ X ∈ S, ‖Φ (f s) X‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have p2 : 0 ≤ ∑ X ∈ S, ‖Ψ (g s) X‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine (mul_le_mul_of_nonneg_left hs1 (Real.exp_pos _).le).trans ?_
    rw [mul_add, mul_left_comm, mul_left_comm _ M']
    exact add_le_add
      (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right e1 p1).trans h1) hM0)
      (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right e2 p2).trans h2) hM0')

/-- The Hamiltonian of a volume is linear in the interaction. -/
theorem volumeHamiltonian_add_smul (Φ Ψ : ∀ X : Finset ℤ, VolumeOp (fun _ => n) X) (c d : ℂ)
    (Λ : Finset ℤ) : volumeHamiltonian (fun X => c • Φ X + d • Ψ X) Λ =
      c • volumeHamiltonian Φ Λ + d • volumeHamiltonian Ψ Λ := by
  simp only [volumeHamiltonian, ← includeHom_apply, map_add, map_smul, Finset.sum_add_distrib,
    Finset.smul_sum]

/-- The zero path. -/
theorem isSymmetricChainPath_zero (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
    (β : G → A ≃⋆ₐ[ℂ] A) : IsSymmetricChainPath hι β fun _ _ => 0 where
  isSelfAdjoint _ _ X := .zero (VolumeOp (fun _ => n) X)
  continuousOn _ := continuousOn_const
  invariant _ _ _ _ := by rw [map_zero, map_zero]
  decay := ⟨1, one_pos, 1 / 2, by norm_num, 0, by simp⟩

section Propagators

variable {B : Type*} [CStarAlgebra B] {H K U V : ℝ → B}

/-- The reversed solution, with values multiplied by a constant on the right, solves the reversed
equation. -/
theorem hasDerivWithinAt_reverse
    (hU : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt U (Complex.I • (H s * U s)) (Icc 0 1) s) (u : B)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt (fun s => U (1 - s) * u)
      (Complex.I • ((((-1 : ℝ) : ℂ) • H (1 - s) + ((0 : ℝ) : ℂ) • H s) * (U (1 - s) * u)))
      (Icc 0 1) s := by
  have hr : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) := fun _ hs =>
    ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩
  refine (((hU _ (hr hs)).scomp s ((hasDerivWithinAt_id s (Icc 0 1)).const_sub 1) hr).mul_const
    u).congr_deriv ?_
  simp [mul_assoc]

/-- Two solutions, the second of which stays at one while the first moves, solve one equation. -/
theorem hasDerivWithinAt_follow
    (hU : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt U (Complex.I • (H s * U s)) (Icc 0 1) s)
    (hV : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt V (Complex.I • (K s * V s)) (Icc 0 1) s)
    {c d f g : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (c s) s) (hg : ∀ s, HasDerivAt g (d s) s)
    (hf' : MapsTo f (Icc 0 1) (Icc 0 1)) (hg' : MapsTo g (Icc 0 1) (Icc 0 1))
    (h : ∀ s, c s = 0 ∨ V (g s) = 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s => V (g s) * U (f s)) (Complex.I •
      (((c s : ℂ) • H (f s) + (d s : ℂ) • K (g s)) * (V (g s) * U (f s)))) (Icc 0 1) s := by
  refine (((hV _ (hg' hs)).scomp s (hg s).hasDerivWithinAt hg').mul
    ((hU _ (hf' hs)).scomp s (hf s).hasDerivWithinAt hf')).congr_deriv ?_
  rcases h s with h | h
  · simp [h, mul_assoc, smul_comm (d s) Complex.I]
  · simp [h, add_mul, add_comm, smul_comm (d s) Complex.I, smul_comm (c s) Complex.I]

end Propagators

/-- Conjugation by a unitary keeps distances. -/
theorem dist_star_mul_mul {u : A} (hu : u ∈ unitary A) (x y : A) :
    dist (star u * x * u) (star u * y * u) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← sub_mul, ← mul_sub, CStarRing.norm_mul_coe_unitary _ ⟨u, hu⟩,
    CStarRing.norm_coe_unitary_mul ⟨star u, Unitary.star_mem hu⟩]

namespace IsQuasiLocalAlgebra

/-- The flow of the zero path is the identity. -/
theorem isTimeOneFlow_zero (hι : IsQuasiLocalAlgebra (fun _ => n) ι) :
    hι.IsTimeOneFlow (fun _ _ => 0) (.refl _ _) := by
  refine ⟨fun _ _ => 1, fun _ => rfl, fun p s _ => ?_, fun a => ?_,
    fun _ _ X => .zero (VolumeOp (fun _ => n) X)⟩
  · have h : volumeHamiltonian (fun X : Finset ℤ => (0 : VolumeOp (fun _ => n) X))
        (Finset.Icc (-(p.1 : ℤ)) p.2) = 0 := by
      simp only [volumeHamiltonian, ← includeHom_apply, map_zero, Finset.sum_const_zero]
    rw [h, zero_mul, smul_zero]
    exact hasDerivWithinAt_const _ _ _
  · simp

/-- The time-one flow of the path run backwards. -/
theorem IsTimeOneFlow.symm {α : A ≃⋆ₐ[ℂ] A} (hα : hι.IsTimeOneFlow Φ α)
    (hΦ : IsSymmetricChainPath hι β Φ) :
    hι.IsTimeOneFlow (fun s X => ((-1 : ℝ) : ℂ) • Φ (1 - s) X + ((0 : ℝ) : ℂ) • Φ s X) α.symm := by
  obtain ⟨U, hU0, hU, hlim, hsa⟩ := hα
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hu (p : ℕ × ℕ) := solution_mem_unitary hΦ (-(p.1 : ℤ)) p.2 (hU0 p) (hU p) h01
  have hr : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) := fun _ hs =>
    ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩
  refine ⟨fun p s => U p (1 - s) * star (U p 1), fun p => ?_, fun p s hs => ?_, fun a => ?_,
    fun s hs X => isSelfAdjoint_add_smul (B := VolumeOp (fun _ => n) X) (hsa _ (hr hs) X)
      (hsa s hs X) _ _⟩
  · simpa using Unitary.mul_star_self_of_mem (hu p)
  · rw [volumeHamiltonian_add_smul]
    exact hasDerivWithinAt_reverse (hU p) _ hs
  · refine tendsto_iff_dist_tendsto_zero.2
      ((tendsto_iff_dist_tendsto_zero.1 (hlim (α.symm a))).congr fun p => ?_)
    have hp := Unitary.map_mem (ι _) (hu p)
    have h := dist_star_mul_mul hp (ι _ (U p 1) * a * star (ι _ (U p 1))) (α.symm a)
    rw [← mul_assoc, ← mul_assoc, Unitary.star_mul_self_of_mem hp, one_mul, mul_assoc,
      Unitary.star_mul_self_of_mem hp, mul_one] at h
    simp only [α.apply_symm_apply, sub_self, hU0, one_mul, map_star, star_star]
    rw [dist_comm, h]

/-- The time-one flow of a path that is followed by another one. -/
theorem IsTimeOneFlow.trans {α γ : A ≃⋆ₐ[ℂ] A} (hα : hι.IsTimeOneFlow Φ α)
    (hΦ : IsSymmetricChainPath hι β Φ) (hγ : hι.IsTimeOneFlow Ψ γ)
    (hΨ : IsSymmetricChainPath hι β Ψ) :
    ∃ χ, IsSymmetricChainPath hι β χ ∧ hι.IsTimeOneFlow χ (γ.trans α) := by
  obtain ⟨U, hU0, hU, hlim, hsa⟩ := hα
  obtain ⟨V, hV0, hV, hlim', hsa'⟩ := hγ
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  let ρ := Real.smoothTransition
  have hρ : Differentiable ℝ ρ := Real.smoothTransition.contDiff.differentiable one_ne_zero
  have hρ' : Continuous (deriv ρ) := Real.smoothTransition.contDiff.continuous_deriv le_rfl
  have hρI (s : ℝ) : ρ s ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hf (b s : ℝ) : HasDerivAt (fun s => ρ (2 * s - b)) (deriv ρ (2 * s - b) * 2) s := by
    have h := ((hasDerivAt_id s).const_mul 2).sub_const b
    rw [mul_one] at h
    exact (hρ (2 * s - b)).hasDerivAt.comp s h
  have hc (b : ℝ) : Continuous fun s => deriv ρ (2 * s - b) * 2 := by fun_prop
  have hc' (b : ℝ) : Continuous fun s => ρ (2 * s - b) :=
    hρ.continuous.comp (by fun_prop)
  refine ⟨_, hΦ.add hΨ (hc 0) (hc 1) (hc' 0) (hc' 1) (fun _ _ => hρI _) fun _ _ => hρI _,
    fun p s => V p (ρ (2 * s - 1)) * U p (ρ (2 * s - 0)), fun p => ?_, fun p s hs => ?_,
    fun a => ?_, fun s hs X => isSelfAdjoint_add_smul (B := VolumeOp (fun _ => n) X)
      (hsa _ (hρI _) X) (hsa' _ (hρI _) X) _ _⟩
  · have h1 : ρ (2 * 0 - 1) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have h2 : ρ (2 * 0 - 0) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    simp only [h1, h2, hU0, hV0, mul_one]
  · rw [volumeHamiltonian_add_smul]
    refine hasDerivWithinAt_follow (hU p) (hV p) (hf 0) (hf 1) (fun _ _ => hρI _)
      (fun _ _ => hρI _) (fun s => ?_) hs
    rcases le_total (2 * s) 1 with h | h
    · exact .inr ((congrArg (V p) (Real.smoothTransition.zero_of_nonpos (by linarith))).trans
        (hV0 p))
    · have hmax : IsLocalMax ρ (2 * s - 0) := .of_forall fun y =>
        (Real.smoothTransition.le_one y).trans_eq
          (Real.smoothTransition.one_of_one_le (by linarith)).symm
      exact .inl (by rw [hmax.deriv_eq_zero, zero_mul])
  · have h1 : ρ (2 * 1 - 1) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have h2 : ρ (2 * 1 - 0) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have hd := (tendsto_iff_dist_tendsto_zero.1 (hlim' a)).add
      (tendsto_iff_dist_tendsto_zero.1 (hlim (γ a)))
    rw [add_zero] at hd
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) hd)
    have hp := Unitary.map_mem (ι _)
      (solution_mem_unitary hΦ (-(p.1 : ℤ)) p.2 (hU0 p) (hU p) h01)
    rw [← dist_star_mul_mul hp (star (ι _ (V p 1)) * a * ι _ (V p 1)) (γ a)]
    refine le_trans (le_of_eq ?_) (dist_triangle _ _ _)
    simp only [h1, h2, map_mul, star_mul, mul_assoc, StarAlgEquiv.trans_apply]

/-- **Symmetric equivalence is an equivalence relation.** -/
theorem equivalence_areSymmetricallyEquivalent (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
    (β : G → A ≃⋆ₐ[ℂ] A) : Equivalence (hι.AreSymmetricallyEquivalent β) where
  refl _ := ⟨_, _, isSymmetricChainPath_zero hι β, hι.isTimeOneFlow_zero, fun _ => rfl⟩
  symm := fun ⟨_, α, hΦ, hα, h⟩ => ⟨_, α.symm, hΦ.add hΦ continuous_const continuous_const
    (continuous_const.sub continuous_id) continuous_id
    (fun _ hs => ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩) (mapsTo_id _), hα.symm hΦ, fun a => by
      rw [h, StarAlgEquiv.apply_symm_apply]⟩
  trans := fun ⟨_, α, hΦ, hα, h⟩ ⟨_, γ, hΨ, hγ, h'⟩ =>
    let ⟨χ, hχ, hχ'⟩ := hα.trans hΦ hγ hΨ
    ⟨χ, _, hχ, hχ', fun a => (h' a).trans (h _)⟩

end IsQuasiLocalAlgebra

end Quantum.Lattice
