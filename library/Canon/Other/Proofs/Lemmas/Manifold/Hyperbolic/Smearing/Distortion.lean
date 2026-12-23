import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.EquivariantMap
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.FrameLift

/-!
# Equivariant maps are uniformly tame

Every orbit meets one compact set or is high in a cusp, where an equivariant map linear in the
cusps is a linear map in suitable frames. So two such maps in opposite directions undo each other
up to a bounded distance, and read in frames their derivatives are bounded uniformly.

## Main results

* `Canon.CuspCover.exists_dist_comp_le`
* `Canon.CuspCover.exists_inFrames_fderiv_le`
-/

noncomputable section

open Matrix Set Topology Filter
open scoped MatrixGroups ContDiff

namespace Canon

open UpperHalfSpace3

variable {Γ Γ' : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {ι : Type*} [Finite ι]

namespace CuspCover

variable (C : CuspCover Γ ι) (C' : CuspCover Γ' ι)

/-- Every orbit meets a compact set or is higher than a given height in a cusp. -/
theorem exists_isCompact_forall_smul_mem (T : ℝ) :
    ∃ K : Set UpperHalfSpace3, IsCompact K ∧ ∀ p : UpperHalfSpace3,
      ∃ γ : Γ, γ • p ∈ K ∨ ∃ i, T < ((C.frame i)⁻¹ • γ • p).height := by
  refine ⟨C.core ∪ ⋃ i, (fun p => C.frame i • p) ''
    ((fun x : (ℝ × ℝ) × Icc (C.height i) (max (C.height i) T) =>
      (⟨x.1.1 * C.first i + x.1.2 * C.second i, x.2, (C.height_pos i).trans_le x.2.2.1⟩ :
        UpperHalfSpace3)) '' ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ univ)),
    C.isCompact_core.union (isCompact_iUnion fun i =>
      (((isCompact_Icc.prod isCompact_Icc).prod isCompact_univ).image
        (continuous_mk (by fun_prop) (by fun_prop) _)).image (continuous_const_smul _)),
    fun p => ?_⟩
  obtain ⟨γ, hγ | ⟨i, hi⟩⟩ := C.exists_smul_mem p
  · exact ⟨γ, Or.inl (Or.inl hγ)⟩
  rcases lt_or_ge T ((C.frame i)⁻¹ • γ • p).height with h | h
  · exact ⟨γ, Or.inr ⟨i, h⟩⟩
  set z := ((C.frame i)⁻¹ • γ • p).base
  refine ⟨C.translation i (-⌊(C.basis i).repr z 0⌋) (-⌊(C.basis i).repr z 1⌋) * γ,
    Or.inl (Or.inr (mem_iUnion.2 ⟨i, _, ⟨((Int.fract ((C.basis i).repr z 0),
      Int.fract ((C.basis i).repr z 1)), ⟨_, hi.le, le_max_of_le_right h⟩),
        ⟨⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
          ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, trivial⟩, rfl⟩, ?_⟩))⟩
  rw [mul_smul]
  change _ = frameTranslation (C.frame i) _ (γ • p)
  rw [frameTranslation, toIsometryEquiv_apply, mul_smul, mul_smul]
  refine congrArg (C.frame i • ·) (UpperHalfSpace3.ext ?_ ?_)
  · have hz := (C.basis i).sum_repr z
    simp only [Fin.sum_univ_two, coe_basis, Complex.real_smul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hz
    simp only [translationMatrix_smul_base, Int.fract, z]
    push_cast
    linear_combination hz
  · simp

/-- Two equivariant maps in opposite directions, linear high in the cusps, undo each other up to a
bounded distance. -/
theorem exists_dist_comp_le (θ : Γ ≃* Γ') {f f' : UpperHalfSpace3 → UpperHalfSpace3}
    (hf : Continuous f) (hf' : Continuous f') (heq : ∀ (γ : Γ) p, f (γ • p) = θ γ • f p)
    (heq' : ∀ (γ : Γ') p, f' (γ • p) = θ.symm γ • f' p) {T T' : ℝ}
    (hT : ∀ i p, T < ((C.frame i)⁻¹ • p).height → f p = C.cuspModel C' i p)
    (hT' : ∀ i p, T' < ((C'.frame i)⁻¹ • p).height → f' p = C'.cuspModel C i p) :
    ∃ R : ℝ, ∀ p, dist p (f' (f p)) ≤ R := by
  obtain ⟨K, hK, hcov⟩ := C.exists_isCompact_forall_smul_mem (max T T')
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn
    (continuous_id.dist (hf'.comp hf)).continuousOn
  refine ⟨max R 0, fun p => ?_⟩
  obtain ⟨γ, hγ | ⟨i, hi⟩⟩ := hcov p
  · have h := hR _ hγ
    simp only [id_eq, Function.comp_apply, heq, heq', MulEquiv.symm_apply_apply] at h
    have hd : dist (γ • p) (γ • f' (f p)) = dist p (f' (f p)) := γ.1.dist_eq _ _
    rw [hd, Real.norm_eq_abs] at h
    exact le_max_of_le_left ((le_abs_self _).trans h)
  · have h1 := hT i _ (lt_of_le_of_lt (le_max_left _ _) hi)
    have h2 : f' (f (γ • p)) = γ • p := by
      rw [hT' i, h1, cuspModel_cuspModel]
      rw [h1, height_cuspModel]
      exact lt_of_le_of_lt (le_max_right _ _) hi
    rw [heq, heq', MulEquiv.symm_apply_apply] at h2
    rw [MulAction.injective γ h2, dist_self]
    exact le_max_right _ _

/-- Read in frames, the derivative of an equivariant map linear high in the cusps is bounded near
the form of `(0, 1)`, uniformly in the frames. -/
theorem exists_inFrames_fderiv_le (hlift : ∀ γ : Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1)
    (hlift' : ∀ γ : Γ', ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) (θ : Γ ≃* Γ')
    {f : UpperHalfSpace3 → UpperHalfSpace3}
    (hd : ContDiffOn ℝ ∞ (fun x : (Fin 4 → ℝ) => lorentzPoint (f (rayPoint x))) timelike)
    (heq : ∀ (γ : Γ) p, f (γ • p) = θ γ • f p) {T : ℝ} (hTpos : ∀ i, C.height i ≤ T)
    (hT : ∀ i p, T < ((C.frame i)⁻¹ • p).height → f p = C.cuspModel C' i p) :
    ∃ ρ > (0 : ℝ), Metric.closedBall (lorentzPoint default) ρ ⊆ timelike ∧ ∃ L : ℝ,
      ∀ g h : SL(2, ℂ), h • (default : UpperHalfSpace3) = f (g • default) →
        ∀ x ∈ Metric.ball (lorentzPoint default) ρ,
          ‖fderiv ℝ (coneLift (inFrames f g h)) x‖ ≤ L := by
  classical
  have := Fintype.ofFinite ι
  set o : UpperHalfSpace3 := default
  set oL : (Fin 4 → ℝ) := lorentzPoint o
  have hoL : rayPoint oL = o := by
    rw [show oL = (1 : ℝ) • lorentzPoint o from (one_smul ℝ _).symm,
      rayPoint_smul_lorentzPoint one_pos]
  obtain ⟨ρ, hρ, hball⟩ : ∃ ρ > (0 : ℝ),
      Metric.closedBall oL ρ ⊆ timelike ∩ rayPoint ⁻¹' Metric.ball o 1 :=
    Metric.nhds_basis_closedBall.mem_iff.1
      ((continuousOn_rayPoint.isOpen_inter_preimage isOpen_timelike Metric.isOpen_ball).mem_nhds
        ⟨lorentzPoint_timelike o, by rw [mem_preimage, hoL]; exact Metric.mem_ball_self one_pos⟩)
  refine ⟨ρ, hρ, fun x hx => (hball hx).1, ?_⟩
  set B := Metric.closedBall oL ρ
  have hB : IsCompact B := isCompact_closedBall _ _
  have hBt : B ⊆ timelike := fun x hx => (hball hx).1
  have hfc : Continuous f := continuous_of_contDiffOn_coneLift (contDiffOn_coneLift hd)
  have horbc : ∀ K : Set UpperHalfSpace3, IsCompact K →
      IsCompact {g : SL(2, ℂ) | g • o ∈ K} := fun K hK => isCompact_orbit_preimage hK
  -- frames over a compact set of points
  obtain ⟨K, hK, hcov⟩ := C.exists_isCompact_forall_smul_mem (T * Real.exp 1)
  obtain ⟨L₀, hL₀⟩ := exists_fderiv_inFrames_le (contDiffOn_coneLift hd)
    ((horbc K hK).prod (horbc _ (hK.image hfc))) hB hBt
  -- rotations of a linear map
  let A : ι → UpperHalfSpace3 → UpperHalfSpace3 := fun i q =>
    ⟨C.linearPart C' i q.base, q.height, q.height_pos⟩
  have hA : ∀ i, ContDiffOn ℝ ∞ (coneLift (A i)) timelike := fun i => by
    refine contDiffOn_coneLift (contDiffOn_lorentzPoint_of_coordinates (f := A i) ?_
      contDiffOn_height)
    have hL : ContDiff ℝ ∞ (⇑(C.linearPart C' i).toLinearMap.toContinuousLinearMap) :=
      (C.linearPart C' i).toLinearMap.toContinuousLinearMap.contDiff
    simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe]
      using hL.comp_contDiffOn contDiffOn_base
  choose L₁ hL₁ using fun i => exists_fderiv_inFrames_le (hA i)
    ((horbc {o} isCompact_singleton).prod (horbc {o} isCompact_singleton)) hB hBt
  refine ⟨max L₀ (∑ i, |L₁ i|), fun g h hgh x hx => ?_⟩
  obtain ⟨γ, hγ⟩ := hcov (g • o)
  obtain ⟨a, ha⟩ := hlift γ
  obtain ⟨a', ha'⟩ := hlift' (θ γ)
  have e : ∀ q, γ • q = a • q := fun q => by rw [← toIsometryEquiv_apply, ha]; rfl
  have e' : ∀ q, θ γ • q = a' • q := fun q => by rw [← toIsometryEquiv_apply, ha']; rfl
  have hfr : inFrames f (a * g) (a' * h) = inFrames f g h := funext fun p => by
    simp only [inFrames, mul_smul, _root_.mul_inv_rev]
    rw [← e, heq, e', inv_smul_smul]
  have hgh' : (a' * h) • o = f ((a * g) • o) := by
    rw [mul_smul, mul_smul, hgh, ← e, ← e', heq]
  rw [e, ← mul_smul] at hγ
  rw [← hfr]
  set g' := a * g
  set h' := a' * h
  rcases hγ with hγ | ⟨i, hi⟩
  · exact (hL₀ (g', h') ⟨hγ, ⟨_, hγ, hgh'.symm⟩⟩ x (Metric.ball_subset_closedBall hx)).trans
      (le_max_left _ _)
  · set y := (C.frame i)⁻¹ • g' • o
    have hy := y.height_pos
    have hTy : T < y.height := lt_of_le_of_lt
      (le_mul_of_one_le_right ((C.height_pos i).le.trans (hTpos i)) (Real.one_le_exp zero_le_one))
          hi
    have hs : (√y.height : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hy).ne'
    set τ := translationMatrix y.base * dilationMatrix (Units.mk0 _ hs)
    set τ' := translationMatrix (C.linearPart C' i y.base) * dilationMatrix (Units.mk0 _ hs)
    have hτA : ∀ q, A i (τ • q) = τ' • A i q := fun q => by
      have hsq : ((√y.height : ℂ)) ^ 2 = (y.height : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt hy.le]
      ext1
      · simp only [A, τ, τ', mul_smul, translationMatrix_smul_base, dilationMatrix_smul_base,
          Units.val_mk0, hsq]
        rw [map_add, ← Complex.real_smul, map_smul, Complex.real_smul]
      · simp only [A, τ, τ', mul_smul, translationMatrix_smul_height, dilationMatrix_smul_height]
    have hτo : τ • o = y := by
      ext1
      · simp [τ, o, mul_smul, dilationMatrix_smul_base, default]
      · simp [τ, o, mul_smul, dilationMatrix_smul_height, default, Complex.normSq_ofReal,
          Real.mul_self_sqrt hy.le]
    have hAo : A i o = o := by ext1 <;> simp [A, o, default]
    set k := τ⁻¹ * ((C.frame i)⁻¹ * g')
    set k' := τ'⁻¹ * ((C'.frame i)⁻¹ * h')
    have hk : k • o = o := by
      rw [mul_smul, mul_smul, inv_smul_eq_iff, hτo]
    have hk' : k' • o = o := by
      rw [mul_smul, mul_smul, inv_smul_eq_iff, hgh', hT i _ hTy, cuspModel, inv_smul_smul]
      have h5 := hτA o
      rw [hτo, hAo] at h5
      exact h5
    have hnear : ∀ p, dist o p < 1 → inFrames f g' h' p = inFrames (A i) k k' p := fun p hp => by
      have h1 : T < ((C.frame i)⁻¹ • g' • p).height := by
        have h2 := height_le_exp_dist ((C.frame i)⁻¹ • g' • p) y
        rw [dist_smul, dist_smul] at h2
        have h3 : Real.exp (dist p o) ≤ Real.exp 1 :=
          Real.exp_le_exp.2 (by rw [dist_comm]; exact hp.le)
        have h4 : T * Real.exp 1 < Real.exp 1 * ((C.frame i)⁻¹ • g' • p).height :=
          hi.trans_le (h2.trans (mul_le_mul_of_nonneg_right h3
            ((C.frame i)⁻¹ • g' • p).height_pos.le))
        rw [mul_comm T] at h4
        exact lt_of_mul_lt_mul_left h4 (Real.exp_pos _).le
      have hM : C.cuspModel C' i (g' • p) = C'.frame i • A i ((C.frame i)⁻¹ • g' • p) := rfl
      have hkp : (C.frame i)⁻¹ • g' • p = τ • k • p := by
        rw [← mul_smul τ, show τ * k = (C.frame i)⁻¹ * g' from mul_inv_cancel_left _ _, ← mul_smul]
      simp only [inFrames]
      rw [hT i _ h1, hM, hkp, hτA]
      simp only [k', _root_.mul_inv_rev, inv_inv, mul_smul]
    have hev : coneLift (inFrames f g' h') =ᶠ[𝓝 x] coneLift (inFrames (A i) k k') := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with v hv
      have hp : dist o (rayPoint v) < 1 := by
        rw [dist_comm]
        exact (hball (Metric.ball_subset_closedBall hv)).2
      simp only [coneLift, hnear _ hp]
    rw [hev.fderiv_eq]
    exact (hL₁ i (k, k') ⟨hk, hk'⟩ x (Metric.ball_subset_closedBall hx)).trans
      (((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |L₁ i|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i))).trans (le_max_right _ _))

end CuspCover

end Canon

end
