/-
The flow of a Hamiltonian keeps a moving Legendrian cone.
-/
import Canon.Lemmas.Analysis.FlowInvariance
import Canon.Lemmas.MicrolocalSheaf.Geometry.Cutoff
import Canon.Lemmas.MicrolocalSheaf.Legendrian.Velocity

/-!
# The flow keeps the moving cone

A homogeneous function that takes on a moving Legendrian torus the values of `ξ dx` on its velocity
has a Hamiltonian field that is tangent to the moving cone, seen in space and time. So its solutions
stay in the moving cone, forwards and backwards in time.

## Main results

* `MicrolocalSheaf.legendrianCone`: the cone without zero over a member of the family.
* `MicrolocalSheaf.IsLegendrianFamily.mem_legendrianCone`.
-/

open Module Set Filter Topology
open scoped ContDiff

noncomputable section

namespace MicrolocalSheaf

variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {ψ : ℝ × A → E × E} {H : ℝ × E × E → ℝ}

/-- The cone, without zero, over the member of a family at a time. -/
def legendrianCone (ψ : ℝ × A → E × E) (t : ℝ) : Set (E × E) :=
  {v | v.2 ≠ 0 ∧ ∃ a, ψ (t, a) = (v.1, direction v.2)}

variable [FiniteDimensional ℝ E]

variable [FiniteDimensional ℝ A]

/-- **The field of the Hamiltonian is tangent to the moving cone.** Through every point of the
moving cone goes a curve in it with a given multiple of the Hamiltonian field as velocity. -/
theorem IsLegendrianFamily.exists_curve (h : IsLegendrianFamily ψ)
    (hdim : finrank ℝ A + 1 = finrank ℝ E) (hH : IsHomogeneousHamiltonian H) {t : ℝ}
    (hval : ∀ a, H (t, ψ (t, a)) = contactVelocity ψ (t, a)) {v : E × E}
    (hv : v ∈ legendrianCone ψ t) (κ : ℝ) :
    ∃ γ : ℝ → E × E, γ 0 = v ∧ (∀ s, γ s ∈ legendrianCone ψ (t + κ * s)) ∧
      HasDerivAt γ (κ • (gradFib H (t, v), -gradBase H (t, v))) 0 := by
  obtain ⟨hv0, a, ha⟩ := hv
  set r := ‖v.2‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 hv0
  have hvr : v = ((ψ (t, a)).1, r • (ψ (t, a)).2) := by
    rw [ha, hr]
    exact Prod.ext rfl (norm_smul_direction _).symm
  have hs : (t, ψ (t, a)) ∈ nonzeroSet ℝ E := h.snd_ne_zero _
  obtain ⟨b, c, hbc⟩ := h.exists_gradFib_eq hdim hH (s := (t, a)) hval
  let σ : ℝ → ℝ × A := fun s => (t + κ * s, a + (κ * s) • b)
  have hσ0 : σ 0 = (t, a) := by simp [σ]
  have hσ : HasDerivAt σ (κ • ((1 : ℝ), b)) 0 := by
    have e1 : HasDerivAt (fun s : ℝ => κ * s) κ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul κ
    have e2 := HasDerivAt.prodMk (e1.const_add t) ((e1.smul_const b).const_add a)
    simpa using e2
  have hψ : HasDerivAt (fun s => ψ (σ s)) (κ • fderiv ℝ ψ (t, a) (1, b)) 0 := by
    have e1 : HasFDerivAt ψ (fderiv ℝ ψ (t, a)) (σ 0) := by
      rw [hσ0]
      exact (h.smooth.differentiable (by simp) _).hasFDerivAt
    have e2 := e1.comp_hasDerivAt (0 : ℝ) hσ
    rwa [map_smul] at e2
  have he : HasDerivAt (fun s => r * Real.exp (κ * c * s)) (r * (κ * c)) 0 := by
    have e1 : HasDerivAt (fun s : ℝ => κ * c * s) (κ * c) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (κ * c)
    simpa using e1.exp.const_mul r
  refine ⟨fun s => ((ψ (σ s)).1, (r * Real.exp (κ * c * s)) • (ψ (σ s)).2), ?_, fun s => ?_, ?_⟩
  · simp only [hσ0, mul_zero, Real.exp_zero, mul_one]
    exact hvr.symm
  · have hpos : 0 < r * Real.exp (κ * c * s) := mul_pos hr0 (Real.exp_pos _)
    refine ⟨smul_ne_zero hpos.ne' (h.snd_ne_zero _), a + (κ * s) • b, Prod.ext rfl ?_⟩
    rw [direction_smul hpos, direction, h.norm_snd, inv_one, one_smul]
  · have e1 := HasDerivAt.prodMk hψ.hasFDerivAt.fst.hasDerivAt
      (he.smul hψ.hasFDerivAt.snd.hasDerivAt)
    refine e1.congr_deriv ?_
    have e2 : gradFib H (t, v) = (fderiv ℝ ψ (t, a) (1, b)).1 := by
      rw [hvr]
      exact (hH.gradFib_smul hs hr0).trans (by simpa using congrArg Prod.fst hbc)
    have e3 : gradBase H (t, v) = -(r • ((fderiv ℝ ψ (t, a) (1, b)).2 + c • (ψ (t, a)).2)) := by
      rw [hvr]
      refine (hH.gradBase_smul hs hr0).trans ?_
      rw [← smul_neg]
      congr 1
      rw [eq_neg_iff_add_eq_zero, add_comm, ← sub_neg_eq_add, sub_eq_zero]
      simpa using (congrArg Prod.snd hbc).symm
    rw [e2, e3]
    refine Prod.ext ?_ ?_
    · simp
    · simp only [mul_zero, Real.exp_zero, mul_one, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_smul, one_mul, map_smul,
        ContinuousLinearMap.coe_snd', hσ0, smul_add, neg_add_rev, neg_neg, Prod.smul_mk]
      module

/-- **The flow keeps the moving cone.** A solution of Hamilton's equations, run forwards or
backwards, that begins in the moving cone stays in it. -/
theorem IsLegendrianFamily.mem_legendrianCone (h : IsLegendrianFamily ψ)
    (hdim : finrank ℝ A + 1 = finrank ℝ E) (hH : IsHomogeneousHamiltonian H)
    (hval : ∀ t ∈ Icc (-1 : ℝ) 2, ∀ a, H (t, ψ (t, a)) = contactVelocity ψ (t, a))
    {z : ℝ → E × E} {τ ε : ℝ} (hτ : ∀ t ∈ Icc (0 : ℝ) 1, τ + ε * t ∈ Icc (0 : ℝ) 1)
    (hz0 : ∀ t, (z t).2 ≠ 0)
    (hz : ∀ t, HasDerivAt z
      (ε • (gradFib H (τ + ε * t, z t), -gradBase H (τ + ε * t, z t))) t)
    (h0 : z 0 ∈ legendrianCone ψ τ) : z 1 ∈ legendrianCone ψ (τ + ε) := by
  obtain ⟨K, hK, hKc⟩ := h.exists_compact
  -- the moving cone, as a closed set
  let S : Set (ℝ × E × E) := {q | q.1 ∈ Icc (-1 : ℝ) 2 ∧
    ∃ a ∈ K, (ψ (q.1, a)).1 = q.2.1 ∧ ‖q.2.2‖ • (ψ (q.1, a)).2 = q.2.2}
  have hS : IsClosed S := by
    have : CompactSpace K := isCompact_iff_compactSpace.1 hK
    have h1 : IsClosed {w : (ℝ × E × E) × K | (ψ (w.1.1, w.2)).1 = w.1.2.1 ∧
        ‖w.1.2.2‖ • (ψ (w.1.1, w.2)).2 = w.1.2.2} := by
      have h2 : Continuous fun w : (ℝ × E × E) × K => ψ (w.1.1, w.2) :=
        h.smooth.continuous.comp (by fun_prop)
      exact (isClosed_eq h2.fst (by fun_prop)).inter
        (isClosed_eq ((by fun_prop : Continuous fun w : (ℝ × E × E) × K => ‖w.1.2.2‖).smul h2.snd)
          (by fun_prop))
    have h3 := ((isClosed_Icc (a := (-1 : ℝ)) (b := 2)).preimage continuous_fst).inter
      (isClosedMap_fst_of_compactSpace _ h1)
    convert h3 using 1
    ext q
    constructor
    · rintro ⟨hq, a, ha, hqa⟩
      exact ⟨hq, (q, ⟨a, ha⟩), hqa, rfl⟩
    · rintro ⟨hq, ⟨_, a⟩, hqa, rfl⟩
      exact ⟨hq, a, a.2, hqa⟩
  have hmem : ∀ t ∈ Icc (-1 : ℝ) 2, ∀ v ∈ legendrianCone ψ t, (t, v) ∈ S := by
    rintro t ht v ⟨hv, a, ha⟩
    obtain ⟨b, hb, hab⟩ := hKc a
    have h1 := hab (t, b)
    rw [Prod.mk_add_mk, add_zero, add_sub_cancel, ha] at h1
    exact ⟨ht, b, hb, by rw [← h1], by rw [← h1]; exact norm_smul_direction _⟩
  have hmem' : ∀ q ∈ S, q.2.2 ≠ 0 → q.2 ∈ legendrianCone ψ q.1 := by
    rintro q ⟨-, a, -, h1, h2⟩ hq
    refine ⟨hq, a, Prod.ext h1 ?_⟩
    rw [direction]
    nth_rw 2 [← h2]
    rw [smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hq), one_smul]
  -- the field, cut off near the solution
  let x : ℝ → ℝ × E × E := fun t => (τ + ε * t, z t)
  have hx : ∀ t, HasDerivAt x
      (ε, ε • (gradFib H (x t), -gradBase H (x t))) t := fun t =>
    HasDerivAt.prodMk (by simpa using ((hasDerivAt_id t).const_mul ε).const_add τ) (hz t)
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  let O : Set (ℝ × E × E) := Ioo (-1 : ℝ) 2 ×ˢ {v | v.2 ≠ 0}
  have hO : IsOpen O := isOpen_Ioo.prod (isOpen_ne.preimage continuous_snd)
  obtain ⟨χ, hχ, hχc, hχO, hχ1, -⟩ := exists_cutoff_eq_one_nhdsSet
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image hxc) hO (by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨⟨by linarith [(hτ t ht).1], by linarith [(hτ t ht).2]⟩, hz0 t⟩)
  let W : ℝ × E × E → ℝ × E × E := fun q =>
    χ q • (ε, ε • (gradFib H q, -gradBase H q))
  have hW : ContDiff ℝ ∞ W := contDiff_iff_contDiffAt.2 fun q => by
    by_cases hq : q ∈ tsupport χ
    · have hq0 : nonzeroSet ℝ E ∈ 𝓝 q := isOpen_nonzeroSet.mem_nhds (hχO hq).2
      exact hχ.contDiffAt.smul (contDiffAt_const.prodMk
        (((hH.contDiffOn_gradFib.contDiffAt hq0).prodMk
          (hH.contDiffOn_gradBase.contDiffAt hq0).neg).const_smul ε))
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hq] with w hw
      simp only [W, image_eq_zero_of_notMem_tsupport hw, zero_smul]
  obtain ⟨C, hC⟩ := hW.lipschitzWith_of_hasCompactSupport
    (show HasCompactSupport W from hχc.smul_right) (by simp)
  have hχx : ∀ t ∈ Icc (0 : ℝ) 1, χ (x t) = 1 := fun t ht =>
    hχ1.self_of_nhdsSet _ ⟨t, ht, rfl⟩
  have key := FlowInvariance.mem_of_subtangent hC hS (fun q hq => ?_) (x := x) (T := 1)
    hxc.continuousOn (fun t ht => ?_) (hmem _ ?_ _ (by simpa using h0)) 1
      (right_mem_Icc.2 zero_le_one)
  · simpa [x] using hmem' _ key (hz0 1)
  · by_cases hqχ : q ∈ tsupport χ
    · obtain ⟨hq1, hq2⟩ := hχO hqχ
      obtain ⟨γ, hγ0, hγ, hγd⟩ := h.exists_curve hdim hH
        (hval q.1 (Ioo_subset_Icc_self hq1)) (hmem' q hq hq2) (χ q * ε)
      have h1 : HasDerivAt (fun s : ℝ => q.1 + χ q * ε * s) (χ q * ε) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (χ q * ε)).const_add q.1
      refine ⟨fun s => (q.1 + χ q * ε * s, γ s), by simp [hγ0], ?_, ?_⟩
      · have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), q.1 + χ q * ε * s ∈ Ioo (-1 : ℝ) 2 :=
          h1.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (by simpa using hq1))
        filter_upwards [nhdsWithin_le_nhds h2] with s hs
        exact hmem _ (Ioo_subset_Icc_self hs) _ (hγ s)
      · refine (HasDerivAt.prodMk h1 hγd).hasDerivWithinAt.congr_deriv ?_
        simp [W, smul_smul]
    · refine ⟨fun _ => q, rfl, Eventually.of_forall fun _ => hq, ?_⟩
      have h1 : W q = 0 := by simp only [W, image_eq_zero_of_notMem_tsupport hqχ, zero_smul]
      rw [h1]
      exact hasDerivWithinAt_const _ _ _
  · have h1 : W (x t) = (ε, ε • (gradFib H (x t), -gradBase H (x t))) := by
      simp only [W, hχx t (Ico_subset_Icc_self ht), one_smul]
    rw [h1]
    exact (hx t).hasDerivWithinAt
  · have := hτ 0 (left_mem_Icc.2 zero_le_one)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

end MicrolocalSheaf
