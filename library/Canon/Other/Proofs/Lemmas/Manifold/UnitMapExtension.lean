import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Maps of unit modulus with the ones of a local map

A map to the plane, of unit modulus on a compact set where it is given, is one there only on a
compact set. Then some map of unit modulus on all of the compact set is one exactly there, and is
the given map nearby.

Route: off that set the angle of the negative of the map lies strictly between `-π` and `π`, so it
can be cut off.

## Main results

* `Canon.exists_unitMap_of_local`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff Real

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]

/-- A map given on an open set, of unit modulus on a compact set, whose ones there form a compact
set, has near them the germs of a map of unit modulus on the compact set with the same ones. -/
theorem exists_unitMap_of_local {f : M → ℂ} {U X : Set M} (hU : IsOpen U) (hX : IsCompact X)
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f U) (hn : ∀ x ∈ X ∩ U, ‖f x‖ = 1)
    (hS : IsCompact {x | x ∈ X ∩ U ∧ f x = 1}) :
    ∃ ψ : M → ℂ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ ψ ∧ (∀ x ∈ X, ‖ψ x‖ = 1) ∧
      (∀ x ∈ X, ψ x = 1 ↔ x ∈ U ∧ f x = 1) ∧
      ∀ x ∈ X ∩ U, f x = 1 → ψ =ᶠ[𝓝 x] f := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  set S := {x | x ∈ X ∩ U ∧ f x = 1}
  obtain ⟨K, hK, hSK, hKU⟩ := exists_compact_between hS hU fun x hx => hx.1.2
  obtain ⟨K', hK', hSK', hK'K⟩ := exists_compact_between hS isOpen_interior hSK
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, E) (n := (⊤ : ℕ∞))
    isOpen_interior.isClosed_compl hK'.isClosed
    (disjoint_left.2 fun x hx hxS => hx (hK'K hxS))
  -- where the negative of the map has a smooth angle, or the cutoff is one
  set Ω : Set M := U ∩ f ⁻¹' {z | -z ∈ Complex.slitPlane} with hΩdef
  have hΩ : IsOpen Ω := hf.continuousOn.isOpen_inter_preimage hU
    (Complex.isOpen_slitPlane.preimage continuous_neg)
  have hcov : X ∩ K ⊆ Ω ∪ interior K' := fun x hx => by
    by_cases hS' : f x = 1
    · exact .inr (hSK' ⟨⟨hx.1, hKU hx.2⟩, hS'⟩)
    refine .inl ⟨hKU hx.2, Complex.mem_slitPlane_iff_not_le_zero.2 fun hle => hS' ?_⟩
    obtain ⟨hre, him⟩ := Complex.le_def.1 hle
    have h1 := hn x ⟨hx.1, hKU hx.2⟩
    have him' : (f x).im = 0 := by simpa using him
    rw [show f x = ((f x).re : ℂ) from Complex.ext rfl (by simp [him'])] at h1 ⊢
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by simpa using hre)] at h1
    rw [h1, Complex.ofReal_one]
  obtain ⟨L, hL, hXL, hLΩ⟩ :=
    exists_compact_between (hX.inter_right hK.isClosed) (hΩ.union isOpen_interior) hcov
  obtain ⟨ζ, hζ0, hζ1, hζI⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, E) (n := (⊤ : ℕ∞))
    isOpen_interior.isClosed_compl (hX.inter_right hK.isClosed).isClosed
    (disjoint_left.2 fun x hx hxS => hx (hXL hxS))
  let p : M → ℝ := fun x => ζ x * Complex.arg (-f x)
  let e : M → ℂ := fun x => -Complex.exp (p x * Complex.I)
  let ψ : M → ℂ := fun x => χ x • f x + (1 - χ x) • e x
  have hfar : ∀ x ∉ interior L, e x = -1 := fun x hx => by simp [e, p, hζ0 hx]
  have hnear : ∀ x ∈ interior K', ψ x = f x := fun x hx => by
    simp [ψ, show χ x = 1 from hχ1 (interior_subset hx)]
  have heq : ∀ x ∈ X ∩ K, e x = f x := fun x hx => by
    have h1 : ‖-f x‖ = 1 := by rw [norm_neg]; exact hn x ⟨hx.1, hKU hx.2⟩
    have h2 := Complex.norm_mul_exp_arg_mul_I (-f x)
    rw [h1, Complex.ofReal_one, one_mul] at h2
    simp [e, p, show ζ x = 1 from hζ1 hx, h2]
  have hψX : ∀ x ∈ X, ψ x = e x := fun x hx => by
    by_cases h : χ x = 0
    · simp [ψ, h]
    · have hxK : x ∈ K := interior_subset (by_contra fun h' => h (hχ0 h'))
      simp only [ψ, heq x ⟨hx, hxK⟩, ← add_smul, add_sub_cancel, one_smul]
  have hes : ∀ x, x ∈ Ω ∨ x ∉ L → ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ e x := by
    rintro x (hx | hx)
    · have hlog : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => (Complex.log (-f y)).im) x :=
        ((Complex.imCLM.contDiff.contDiffAt.comp _ ((Complex.contDiffAt_log hx.2).restrict_scalars
          ℝ)).comp (f x) contDiff_neg.contDiffAt).contMDiffAt.comp x
          (hf.contMDiffAt (hU.mem_nhds hx.1))
      have hp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ p x :=
        (ζ.contMDiff.contMDiffAt.mul hlog).congr_of_eventuallyEq
          (Eventually.of_forall fun y => by simp [p, Complex.log_im])
      exact (((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp).neg.contMDiff.contMDiffAt).comp
        x hp
    · refine (contMDiffAt_const (c := (-1 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact hfar y fun h => hy (interior_subset h)
  have hψs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ ψ := fun x => by
    by_cases hK'x : x ∈ interior K'
    · exact ((hf.mono fun y hy => hKU (interior_subset (hK'K (interior_subset hy)))).contMDiffAt
        (isOpen_interior.mem_nhds hK'x)).congr_of_eventuallyEq
          (eventually_of_mem (isOpen_interior.mem_nhds hK'x) hnear)
    refine ContMDiffAt.add ?_ ((contMDiffAt_const.sub χ.contMDiff.contMDiffAt).smul (hes x ?_))
    · by_cases hxU : x ∈ U
      · exact χ.contMDiff.contMDiffAt.smul (hf.contMDiffAt (hU.mem_nhds hxU))
      · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hxU (hKU h)] with y hy
        simp [show χ y = 0 from hχ0 fun h => hy (interior_subset h)]
    · by_contra h
      rw [not_or, not_not] at h
      exact (hLΩ h.2).elim h.1 hK'x
  refine ⟨ψ, hψs, fun x hx => ?_, fun x hx => ?_, fun x hx h1 => ?_⟩
  · rw [hψX x hx]
    simp [e, Complex.norm_exp_ofReal_mul_I]
  · rw [hψX x hx]
    constructor
    · intro h
      by_cases hxK : x ∈ K
      · exact ⟨hKU hxK, heq x ⟨hx, hxK⟩ ▸ h⟩
      have hexp : Complex.exp (p x * Complex.I) = -1 := by
        rw [← h]; simp [e]
      have him := congrArg Complex.im hexp
      rw [Complex.exp_ofReal_mul_I_im, Complex.neg_im, Complex.one_im, neg_zero] at him
      have hre := congrArg Complex.re hexp
      rw [Complex.exp_ofReal_mul_I_re, Complex.neg_re, Complex.one_re] at hre
      have hζ := hζI x
      have hne : p x ≠ 0 := fun h0 => by norm_num [h0] at hre
      have hb : |p x| ≤ π := by
        rw [abs_mul, abs_of_nonneg hζ.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hζ.2).trans (Complex.abs_arg_le_pi _)
      rw [Real.sin_eq_zero_iff] at him
      obtain ⟨n, hn'⟩ := him
      have hn0 : n ≠ 0 := fun h0 => hne (by rw [← hn', h0, Int.cast_zero, zero_mul])
      have hn1 : |(n : ℝ)| ≤ 1 := by
        rw [← hn', abs_mul, abs_of_pos Real.pi_pos] at hb
        exact le_of_mul_le_mul_right (by linarith) Real.pi_pos
      have hζ1' : ζ x = 1 := by
        by_contra hlt
        have hlt' : ζ x < 1 := lt_of_le_of_ne hζ.2 hlt
        have hp' : |p x| < π := by
          rw [abs_mul, abs_of_nonneg hζ.1]
          exact (mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) hζ.1).trans_lt
            (mul_lt_of_lt_one_left Real.pi_pos hlt')
        rw [← hn', abs_mul, abs_of_pos Real.pi_pos] at hp'
        have h1n : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
        nlinarith [Real.pi_pos]
      have hxL : x ∈ interior L := by
        by_contra hxL
        simp [hζ0 hxL] at hζ1'
      have hxU : x ∈ U := (hLΩ (interior_subset hxL)).elim (fun h' => h'.1)
        fun h' => hKU (interior_subset (hK'K (interior_subset h')))
      refine ⟨hxU, ?_⟩
      have h2 := Complex.norm_mul_exp_arg_mul_I (-f x)
      rw [norm_neg, hn x ⟨hx, hxU⟩, Complex.ofReal_one, one_mul] at h2
      rw [← h]
      simp [e, p, hζ1', h2]
    · rintro ⟨hxU, h1⟩
      rw [heq x ⟨hx, interior_subset (hSK ⟨⟨hx, hxU⟩, h1⟩)⟩, h1]
  · exact eventually_of_mem (isOpen_interior.mem_nhds (hSK' ⟨hx, h1⟩)) hnear

end Canon

end
