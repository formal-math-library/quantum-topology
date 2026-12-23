/-
Gaps of self-adjoint operators which are semi-Fredholm.
-/
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Canon.Lemmas.SpectralFlow.SpectralGap.Basic

/-!
# Self-adjoint operators which are semi-Fredholm in a gap

An operator is self-adjoint if it is symmetric and every weak solution is a solution.  If its
shifts by the numbers in `(-g, g)` have finite kernel and closed range, as follows for an operator
on a manifold with cylindrical ends from the bound below on the ends, its spectrum there is
discrete: near each of these numbers it has no other eigenvalue, as the eigenvectors for other
eigenvalues are orthogonal to the kernel, off which the shift is bounded below.  An estimate by the
operator and a compact map persists for nearby operators, so a compact family has one gap.

## Main results

* `SpectralFlow.GapResolvent.of_semiFredholm`: the gap.
* `SpectralFlow.GapResolvent.exists_forall_of_norm_le`: one gap for a compact family.
* `SpectralFlow.weakRegular_add_comp`: regularity survives bounded symmetric perturbations.
-/

open Filter Topology Set
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {j T : X →L[ℝ] 𝓗} {g : ℝ}

/-- If every weak solution of `T` is a solution, so is every one of `T + P j`, for a bounded
symmetric `P`. -/
theorem weakRegular_add_comp (P : 𝓗 →L[ℝ] 𝓗) (hP : ∀ v w, ⟪P v, w⟫ = ⟪v, P w⟫)
    (hweak : ∀ v k, (∀ b, ⟪v, T b⟫ = ⟪k, j b⟫) → ∃ a, j a = v ∧ T a = k) (v k : 𝓗)
    (hv : ∀ b, ⟪v, (T + P ∘L j) b⟫ = ⟪k, j b⟫) : ∃ a, j a = v ∧ (T + P ∘L j) a = k := by
  obtain ⟨a, ha, hTa⟩ := hweak v (k - P v) fun b => by
    have h := hv b
    rw [_root_.add_apply, ContinuousLinearMap.comp_apply, inner_add_right, ← hP] at h
    rw [inner_sub_left]
    linarith
  exact ⟨a, ha, by rw [_root_.add_apply, ContinuousLinearMap.comp_apply, ha, hTa,
    sub_add_cancel]⟩

/-- A semi-Fredholm symmetric operator has no other eigenvalue near `μ`. -/
theorem exists_pos_forall_injective_sub [CompleteSpace X] [CompleteSpace 𝓗]
    (hj : Function.Injective j) (hsymm : ∀ a b, ⟪T a, j b⟫ = ⟪j a, T b⟫) {μ : ℝ}
    (hker : FiniteDimensional ℝ (T - μ • j).ker)
    (hclosed : IsClosed ((T - μ • j).range : Set 𝓗)) :
    ∃ ε > 0, ∀ ν ≠ μ, |ν - μ| < ε → Function.Injective (T - ν • j) := by
  set D := T - μ • j with hD
  set W : Submodule ℝ 𝓗 := D.ker.map (j : X →ₗ[ℝ] 𝓗) with hW
  set X₀ : Submodule ℝ X := Wᗮ.comap (j : X →ₗ[ℝ] 𝓗) with hX₀
  have : CompleteSpace X₀ :=
    ((Submodule.isClosed_orthogonal W).preimage j.continuous).completeSpace_coe
  set D₀ := D ∘L X₀.subtypeL with hD₀
  have hinj : Function.Injective D₀ :=
    (injective_iff_map_eq_zero D₀).mpr fun a ha => by
      have hW' : j a.1 ∈ W := Submodule.mem_map_of_mem (f := (j : X →ₗ[ℝ] 𝓗)) ha
      have h0 : ⟪j a.1, j a.1⟫ = 0 := (Submodule.mem_orthogonal W _).1 a.2 _ hW'
      exact Subtype.ext (hj (by rw [inner_self_eq_zero.1 h0, ZeroMemClass.coe_zero, map_zero]))
  have hrange : Set.range D₀ = (D.range : Set 𝓗) := by
    refine Set.Subset.antisymm (fun _ ⟨a, ha⟩ => ⟨a.1, ha⟩) fun _ ⟨a, ha⟩ => ?_
    obtain ⟨p, hp, q, hq, hpq⟩ := W.exists_add_mem_mem_orthogonal (j a)
    obtain ⟨n, hn, rfl⟩ := Submodule.mem_map.1 hp
    refine ⟨⟨a - n, ?_⟩, ?_⟩
    · show j (a - n) ∈ Wᗮ
      rw [map_sub, hpq]
      simpa using hq
    · show D (a - n) = _
      rw [map_sub, show D n = 0 from hn, sub_zero]
      exact ha
  obtain ⟨c, hc⟩ := D₀.antilipschitz_of_injective_of_isClosed_range hinj (hrange ▸ hclosed)
  refine ⟨1 / ((c : ℝ) * ‖j‖ + 1), by positivity, fun ν hν hνμ => ?_⟩
  refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
  rw [_root_.sub_apply, _root_.smul_apply, sub_eq_zero] at ha
  have hDa : D a = (ν - μ) • j a := by
    rw [hD, _root_.sub_apply, _root_.smul_apply, ha, sub_smul]
  have hmem : a ∈ X₀ := by
    refine (Submodule.mem_orthogonal W _).2 fun w hw => ?_
    obtain ⟨n, hn, rfl⟩ := Submodule.mem_map.1 hw
    have hn' : T n = μ • j n := sub_eq_zero.1 hn
    have h := hsymm n a
    rw [hn', ha, real_inner_smul_left, real_inner_smul_right] at h
    show ⟪j n, j a⟫ = 0
    exact (mul_eq_zero.1 (by linarith : (ν - μ) * ⟪j n, j a⟫ = 0)).resolve_left (sub_ne_zero.2 hν)
  have hle : ‖a‖ ≤ c * ‖D a‖ :=
    ZeroHomClass.bound_of_antilipschitz D₀ hc ⟨a, hmem⟩
  rw [hDa, norm_smul, Real.norm_eq_abs] at hle
  have h1 : (c : ℝ) * (|ν - μ| * ‖j a‖) ≤ c * ‖j‖ * |ν - μ| * ‖a‖ :=
    calc (c : ℝ) * (|ν - μ| * ‖j a‖) ≤ c * (|ν - μ| * (‖j‖ * ‖a‖)) := by
          gcongr
          exact j.le_opNorm a
      _ = c * ‖j‖ * |ν - μ| * ‖a‖ := by ring
  have hden : 0 < (c : ℝ) * ‖j‖ + 1 := by positivity
  have h2 : (c : ℝ) * ‖j‖ * |ν - μ| < 1 := by
    rw [lt_div_iff₀ hden] at hνμ
    nlinarith [abs_nonneg (ν - μ)]
  exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg a])

/-- **The gap of a semi-Fredholm self-adjoint operator.** -/
theorem GapResolvent.of_semiFredholm [CompleteSpace X] [CompleteSpace 𝓗]
    (hj : Function.Injective j) (hsymm : ∀ a b, ⟪T a, j b⟫ = ⟪j a, T b⟫)
    (hweak : ∀ v k, (∀ b, ⟪v, T b⟫ = ⟪k, j b⟫) → ∃ a, j a = v ∧ T a = k)
    (hfred : ∀ μ, |μ| < g →
      FiniteDimensional ℝ (T - μ • j).ker ∧ IsClosed ((T - μ • j).range : Set 𝓗)) :
    GapResolvent j T g := by
  refine ⟨hj, hsymm, fun μ hμ hinj => ⟨hinj, ?_⟩, fun μ hμ => (hfred μ hμ).1, fun b hb => ?_⟩
  · have : CompleteSpace (T - μ • j).range := (hfred μ hμ).2.completeSpace_coe
    have hbot : ((T - μ • j).range : Submodule ℝ 𝓗)ᗮ = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
      obtain ⟨a, rfl, hTa⟩ := hweak v (μ • v) fun b => by
        have h := Submodule.inner_left_of_mem_orthogonal
          (u := (T - μ • j) b) (LinearMap.mem_range_self _ b) hv
        rw [_root_.sub_apply, _root_.smul_apply, inner_sub_right, real_inner_smul_right] at h
        rw [real_inner_smul_left]
        linarith
      have ha : (T - μ • j) a = 0 := by
        rw [_root_.sub_apply, _root_.smul_apply, hTa, sub_self]
      rw [hinj (ha.trans (map_zero _).symm), map_zero]
    intro y
    exact LinearMap.mem_range.1
      (by rw [Submodule.orthogonal_eq_bot_iff.1 hbot]; exact Submodule.mem_top)
  · by_contra hinf
    obtain ⟨μ, hμ, hacc⟩ :=
      Set.Infinite.exists_accPt_of_subset_isCompact hinf (isCompact_Icc (a := -b) (b := b))
        fun ν hν => hν.1
    have hμg : |μ| < g := (abs_le.2 hμ).trans_lt hb
    obtain ⟨ε, hε, hiso⟩ :=
      exists_pos_forall_injective_sub hj hsymm (hfred μ hμg).1 (hfred μ hμg).2
    obtain ⟨ν, ⟨hν, hνS⟩, hνμ⟩ := accPt_iff_nhds.1 hacc _ (Metric.ball_mem_nhds μ hε)
    rw [Metric.mem_ball, Real.dist_eq] at hν
    exact hνS.2 (hiso ν hνμ hν)

/-- **One gap for a compact family**: each operator is bounded below up to a compact map. -/
theorem GapResolvent.exists_forall_of_norm_le [CompleteSpace X] [CompleteSpace 𝓗]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {P : Type*} [TopologicalSpace P]
    {s : Set P} (hs : IsCompact s) {F : P → X →L[ℝ] 𝓗} (hF : ContinuousOn F s)
    (hj : Function.Injective j) (hsymm : ∀ p ∈ s, ∀ a b, ⟪F p a, j b⟫ = ⟪j a, F p b⟫)
    (hweak : ∀ p ∈ s, ∀ v k, (∀ b, ⟪v, F p b⟫ = ⟪k, j b⟫) → ∃ a, j a = v ∧ F p a = k)
    (hest : ∀ p ∈ s, ∃ (K : X →L[ℝ] Z) (C : ℝ), IsCompactOperator K ∧
      ∀ a, ‖a‖ ≤ C * (‖F p a‖ + ‖K a‖)) :
    ∃ g > 0, ∀ p ∈ s, GapResolvent j (F p) g := by
  refine hs.induction_on (p := fun t => ∃ g > 0, ∀ p ∈ t ∩ s, GapResolvent j (F p) g)
    ⟨1, one_pos, fun p hp => hp.1.elim⟩
    (fun t t' htt' ⟨g, hg, h⟩ => ⟨g, hg, fun p hp => h p ⟨htt' hp.1, hp.2⟩⟩)
    (fun t t' ⟨g, hg, h⟩ ⟨g', hg', h'⟩ => ⟨min g g', lt_min hg hg', fun p hp =>
      hp.1.elim (fun hp1 => (h p ⟨hp1, hp.2⟩).mono (min_le_left _ _))
        fun hp1 => (h' p ⟨hp1, hp.2⟩).mono (min_le_right _ _)⟩)
    (fun p₀ hp₀ => ?_) |>.imp fun g ⟨hg, h⟩ => ⟨hg, fun p hp => h p ⟨hp, hp⟩⟩
  obtain ⟨K, C, hK, hest⟩ := hest p₀ hp₀
  set C' := |C| + 1 with hC'
  have hC0 : 0 < C' := by positivity
  set ε := 1 / (4 * C') with hε
  have hε0 : 0 < ε := by positivity
  refine ⟨{p | ‖F p - F p₀‖ ≤ ε}, ?_, ε / (‖j‖ + 1), by positivity, fun p ⟨hp, hps⟩ => ?_⟩
  · exact (tendsto_iff_norm_sub_tendsto_zero.1 (hF p₀ hp₀)).eventually (ge_mem_nhds hε0)
  refine of_semiFredholm hj (hsymm p hps) (hweak p hps) fun μ hμ =>
    FloerAnalysis.semiFredholm_of_norm_le _ K hK (C := 2 * C') fun a => ?_
  have h1 : ‖F p₀ a‖ ≤ ‖(F p - μ • j) a‖ + 2 * ε * ‖a‖ := by
    have e : F p₀ a = (F p - μ • j) a + (μ • j a - (F p - F p₀) a) := by
      simp only [_root_.sub_apply, _root_.smul_apply]
      abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans ?_))
    have h2 : ‖μ • j a‖ ≤ ε * ‖a‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |μ| * ‖j a‖ ≤ ε / (‖j‖ + 1) * ((‖j‖ + 1) * ‖a‖) := by
            gcongr
            exact (j.le_opNorm a).trans (by gcongr; linarith)
        _ = ε * ‖a‖ := by field_simp
    linarith [(F p - F p₀).le_of_opNorm_le hp a]
  have h3 : ‖a‖ ≤ C' * (‖F p₀ a‖ + ‖K a‖) := (hest a).trans
    (mul_le_mul_of_nonneg_right (by rw [hC']; linarith [le_abs_self C]) (by positivity))
  have h4 : C' * (2 * ε * ‖a‖) = ‖a‖ / 2 := by
    rw [hε]
    field_simp
    ring
  nlinarith [mul_le_mul_of_nonneg_left h1 hC0.le]

end SpectralFlow
