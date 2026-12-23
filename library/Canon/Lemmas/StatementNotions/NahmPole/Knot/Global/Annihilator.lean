/-
Compact bounds on the annihilators of the conjugated linearisation in a window.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Global.Bounds
import Canon.Lemmas.Gauge.NahmPole.Annihilator.Region
import Canon.Lemmas.Analysis.NahmPole.CutoffEstimate

/-!
# Annihilators of the conjugated linearisation

A functional that vanishes on the range of `exp (-f) L exp f` is over a window the pairing with a
field `k` for which `y^{1-ν} k` is a smooth solution of the adjoint system.  Cut off near `y = 0`
it is a test field for the bound on the adjoint; the derivatives of the cut-off at `y = 0` drop
out by dominated convergence, so multiples `ρ y k` bound `χ k` and compact operators the
functional.

## Main definitions

* `KapustinWitten.cutoffFamily χ`: a cut-off and its coordinate derivatives.

## Main results

* `KapustinWitten.HasAdjointBound.exists_cutoff_bound`: the bound by the multiples `ρ y k`.
* `KapustinWitten.EdgeLebesgue.hasCompactBoundOn_of_range`: the bound from a system on a region.
* `KapustinWitten.IsShiftedLinearisationOn.hasCompactBoundOn_of_window`: the compact bound.
-/

open Set MeasureTheory Filter Topology NahmPole
open scoped Manifold ContDiff ENNReal Matrix RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

/-- A cut-off and its coordinate derivatives. -/
def cutoffFamily (χ : Coord → ℝ) : Option (Fin 4) → Coord → ℝ :=
  fun j => j.elim χ fun μ z => fderiv ℝ χ z (Pi.single μ 1)

theorem contDiff_cutoffFamily {χ : Coord → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ∀ j, ContDiff ℝ ∞ (cutoffFamily χ j)
  | none => hχ
  | some _ => (hχ.fderiv_right le_rfl).clm_apply contDiff_const

theorem hasCompactSupport_cutoffFamily {χ : Coord → ℝ} (hχ : HasCompactSupport χ) :
    ∀ j, HasCompactSupport (cutoffFamily χ j)
  | none => hχ
  | some _ => hχ.fderiv_apply ℝ _

theorem tsupport_cutoffFamily_subset (χ : Coord → ℝ) :
    ∀ j, tsupport (cutoffFamily χ j) ⊆ tsupport χ
  | none => subset_rfl
  | some _ => tsupport_fderiv_apply_subset ℝ _

section Estimate

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {O : Set Coord} {a : Fin 4 → Coord → X →L[ℝ] X} {β : Coord → X →L[ℝ] X}
  {γ : Fin 4 → Fin 4 → Coord → ℝ} {ν : ℝ}

/-- A field `k` for which `y^{1-ν} k` is orthogonal to the system is almost everywhere
`y^{ν-1}` times a smooth solution of the adjoint system. -/
theorem exists_adjoint_solution (hO : IsOpen O)
    (ha : ∀ μ, ContDiffOn ℝ ∞ (a μ) (O ∩ {z | 0 < z 3}))
    (hsym : ∀ i j, ∀ x ∈ O ∩ {z | 0 < z 3}, ∀ p q : X,
      ⟪a i x p, a j x q⟫ + ⟪a j x p, a i x q⟫ = 2 * γ i j x * ⟪p, q⟫)
    (hγ : ∀ i j, ContDiffOn ℝ ∞ (γ i j) (O ∩ {z | 0 < z 3}))
    (hpos : ∀ x ∈ O ∩ {z | 0 < z 3}, ∀ p : Fin 4 → X, p ≠ 0 →
      0 < ∑ i, ∑ j, γ i j x * ⟪p i, p j⟫)
    (hβ : ContDiffOn ℝ ∞ β (O ∩ {z | 0 < z 3})) {k : Coord → X}
    (hk : MemLp k 2 (volume.restrict (O ∩ {z | 0 < z 3})))
    (hweak : ∀ ψ : Coord → X, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ O ∩ {z | 0 < z 3} →
      ∫ z, ⟪(∑ i, a i z (fderiv ℝ ψ z (Pi.single i 1))) + β z (ψ z),
        z 3 ^ (1 - ν) • k z⟫ = 0) :
    ∃ v : Coord → X, ContDiffOn ℝ ∞ v (O ∩ {z | 0 < z 3}) ∧
      (∀ᵐ z ∂volume.restrict (O ∩ {z | 0 < z 3}), v z = z 3 ^ (1 - ν) • k z) ∧
      ∀ z ∈ O ∩ {z | 0 < z 3},
        ∑ μ, fderiv ℝ (fun x => DiracSystem.adjointMap X (a μ x) (v x)) z (Pi.single μ 1) =
          DiracSystem.adjointMap X (β z) (v z) := by
  set U := O ∩ {z : Coord | 0 < z 3}
  have hU : IsOpen U := hO.inter (isOpen_lt continuous_const (continuous_apply 3))
  have hwc : ContinuousOn (fun z : Coord => z 3 ^ (1 - ν)) U :=
    (continuous_apply 3).continuousOn.rpow_const fun z hz => Or.inl (ne_of_gt hz.2)
  have hb : ∀ i, Pi.basisFun ℝ (Fin 4) i = Pi.single i (1 : ℝ) := Pi.basisFun_apply ℝ (Fin 4)
  obtain ⟨v, hv, hve⟩ := exists_contDiffOn_ae_eq_of_orthogonal (μ := volume)
    (Pi.basisFun ℝ (Fin 4)) hU ha hsym hγ hpos hβ (k := fun z => z 3 ^ (1 - ν) • k z)
    (fun K hKU hK => by
      obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hwc.mono hKU)
      have hkK : MemLp k 2 (volume.restrict K) := hk.mono_measure (Measure.restrict_mono hKU le_rfl)
      refine hkK.of_le_mul (c := B) (((hwc.mono hKU).aestronglyMeasurable
        hK.measurableSet).smul hkK.aestronglyMeasurable)
        ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ fun x hx => ?_))
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hB x hx) (norm_nonneg _))
    (fun ψ h1 h2 h3 => by simpa only [hb] using hweak ψ h1 h2 h3)
  refine ⟨v, hv, hve, fun z hz => ?_⟩
  set adj := DiracSystem.adjointMap X
  refine DiracSystem.sum_fderiv_apply_eq_of_weak (μ := volume)
    (a := fun i x => adj (a i x)) (fun i : Fin 4 => (Pi.single i 1 : Coord)) hU
    (fun i => (adj.contDiff.comp_contDiffOn (ha i)).of_le (by simp))
    (b := fun x => adj (β x)) (adj.continuous.comp_continuousOn hβ.continuousOn)
    (hv.of_le (by simp)) (fun ψ hψ hψs hψU => ?_) hz
  have hadj : ∀ (A : X →L[ℝ] X) p q, ⟪p, adj A q⟫ = ⟪A p, q⟫ := fun A p q => by
    simpa using DiracSystem.inner_adjointMap_comp A (ContinuousLinearMap.id ℝ X) p q
  have hint : ∀ {M : Coord → X →L[ℝ] X} {p : Coord → X}, ContinuousOn M U → Continuous p →
      (∀ x ∉ tsupport ψ, p x = 0) → Integrable fun x => ⟪p x, adj (M x) (v x)⟫ := by
    intro M p hM hp h0
    refine (continuous_of_tsupport fun x hx => ?_).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hψs fun x hx => by simp [h0 x hx])
    have hxU : x ∈ U := hψU (closure_minimal (fun y hy => by
      by_contra hy'
      exact hy (by simp [h0 y hy'])) (isClosed_tsupport ψ) hx)
    exact hp.continuousAt.inner (((adj.continuous.comp_continuousOn hM).clm_apply
      hv.continuousOn).continuousAt (hU.mem_nhds hxU))
  have hd : ∀ i : Fin 4, ∀ x ∉ tsupport ψ, fderiv ℝ ψ x (Pi.single i 1) = 0 := fun i x hx => by
    simp [fderiv_of_notMem_tsupport ℝ hx]
  have i1 := fun i => hint (ha i).continuousOn
    ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const) (hd i)
  have i2 := hint hβ.continuousOn hψ.continuous fun x hx => image_eq_zero_of_notMem_tsupport hx
  rw [← hweak ψ hψ hψs hψU, ← integral_finsetSum _ fun i _ => i1 i,
    ← integral_add (integrable_finsetSum _ fun i _ => i1 i) i2]
  refine integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' hU.measurableSet).1 hve] with x hx
  by_cases hxU : x ∈ U
  · simp only [hadj, hx hxU, inner_add_left, sum_inner]
  · have hxψ : x ∉ tsupport ψ := fun h' => hxU (hψU h')
    simp [hd _ x hxψ, image_eq_zero_of_notMem_tsupport hxψ]

/-- **The bound by multiples `ρ y`.**  Where the adjoint of a system of Dirac type bounds test
fields in the dual weight, a cut-off multiple of a field `k` for which `y^{1-ν} k` is orthogonal
to the system is bounded by the multiples of `y k` by the cut-off and its derivatives. -/
theorem HasAdjointBound.exists_cutoff_bound (hadj : HasAdjointBound O a β ν) (hO : IsOpen O)
    (ha : ∀ μ, ContDiffOn ℝ ∞ (a μ) (O ∩ {z | 0 < z 3})) {A : ℝ}
    (hA : ∀ μ, ∀ z ∈ O ∩ {z | 0 < z 3}, ‖a μ z‖ ≤ A)
    (hsym : ∀ i j, ∀ x ∈ O ∩ {z | 0 < z 3}, ∀ p q : X,
      ⟪a i x p, a j x q⟫ + ⟪a j x p, a i x q⟫ = 2 * γ i j x * ⟪p, q⟫)
    (hγ : ∀ i j, ContDiffOn ℝ ∞ (γ i j) (O ∩ {z | 0 < z 3}))
    (hpos : ∀ x ∈ O ∩ {z | 0 < z 3}, ∀ p : Fin 4 → X, p ≠ 0 →
      0 < ∑ i, ∑ j, γ i j x * ⟪p i, p j⟫)
    (hβ : ContDiffOn ℝ ∞ β (O ∩ {z | 0 < z 3})) {χ : Coord → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχs : HasCompactSupport χ) (hχO : tsupport χ ⊆ O) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Coord → X, MemLp k 2 (volume.restrict (O ∩ {z | 0 < z 3})) →
      (∀ ψ : Coord → X, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ O ∩ {z | 0 < z 3} →
        ∫ z, ⟪(∑ i, a i z (fderiv ℝ ψ z (Pi.single i 1))) + β z (ψ z),
          z 3 ^ (1 - ν) • k z⟫ = 0) →
      ∫ z in O ∩ {z | 0 < z 3}, ‖χ z • k z‖ ^ 2 ≤
        C * ∑ j, ∫ z in O ∩ {z | 0 < z 3}, ‖(cutoffFamily χ j z * z 3) • k z‖ ^ 2 := by
  obtain ⟨C, hC⟩ := hadj
  obtain ⟨L, hL0, hL, hLz⟩ := exists_bound_deriv_smoothTransition
  set C' := max C 0
  set A' := ‖DiracSystem.adjointMap X‖ * |A|
  refine ⟨C' * (8 * A' ^ 2 + 1), by positivity, fun k hk hweak => ?_⟩
  obtain ⟨v, hv, hve, heq⟩ := exists_adjoint_solution hO ha hsym hγ hpos hβ hk hweak
  set U := O ∩ {z : Coord | 0 < z 3}
  have hU : IsOpen U := hO.inter (isOpen_lt continuous_const (continuous_apply 3))
  have hU0 : ∀ᵐ z ∂volume.restrict U, 0 < z 3 :=
    (ae_restrict_mem hU.measurableSet).mono fun z hz => hz.2
  set t := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3
  set ζ := poleCutoff t
  have hn1 : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  have hζs : ∀ n, ContDiff ℝ ∞ (ζ n) := fun n => contDiff_poleCutoff t n
  have hζ1 : ∀ n z, |ζ n z| ≤ 1 := fun n z => by
    rw [show ζ n z = Real.smoothTransition (((n : ℝ) + 1) * t z - 1) from rfl,
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  -- `y` times the derivatives of the cut-off is bounded and eventually zero
  set q : ℕ → Fin 4 → Coord → ℝ := fun n μ z => fderiv ℝ (ζ n) z (Pi.single μ 1) with hq
  have hqb : ∀ n μ, ∀ z : Coord, 0 < z 3 → |z 3 * q n μ z| ≤ 2 * L := fun n μ z hy => by
    simp only [hq, ζ, fderiv_poleCutoff, t, ContinuousLinearMap.proj_apply]
    by_cases hs : 1 ≤ ((n : ℝ) + 1) * z 3 - 1
    · rw [hLz _ (Or.inr hs), zero_mul, mul_zero, abs_zero]; positivity
    · have h2 : |z 3 * (((n : ℝ) + 1) * (Pi.single μ (1 : ℝ) : Coord) 3)| ≤ 2 := by
        have h0 : |(Pi.single μ (1 : ℝ) : Coord) 3| ≤ 1 := by
          simp only [Pi.single_apply]; split_ifs <;> simp
        rw [abs_mul, abs_mul, abs_of_pos hy, abs_of_pos (hn1 n), ← mul_assoc]
        refine (mul_le_of_le_one_right (mul_nonneg hy.le (hn1 n).le) h0).trans ?_
        linarith [not_le.1 hs]
      rw [mul_left_comm, abs_mul]
      exact (mul_le_mul (hL _) h2 (abs_nonneg _) hL0).trans_eq (by ring)
  have hlate : ∀ z : Coord, 0 < z 3 → ∀ᶠ n : ℕ in atTop, ζ n z = 1 ∧ ∀ μ, q n μ z = 0 := by
    intro z hy
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / z 3)
    filter_upwards [eventually_ge_atTop m] with n hn
    have h1 : 1 ≤ ((n : ℝ) + 1) * z 3 - 1 := by
      rw [div_lt_iff₀ hy] at hm
      nlinarith [(Nat.cast_le.2 hn : (m : ℝ) ≤ n)]
    refine ⟨Real.smoothTransition.one_of_one_le h1, fun μ => ?_⟩
    simp [hq, ζ, t, fderiv_poleCutoff, hLz _ (Or.inr h1)]
  set h : ℕ → Coord → ℝ := fun n z => ζ n z * χ z with hh
  have hhs : ∀ n, ContDiff ℝ ∞ (h n) := fun n => (hζs n).mul hχ
  have hhc : ∀ n, HasCompactSupport (h n) := fun n => hχs.mul_left
  have hhU : ∀ n, tsupport (h n) ⊆ U := fun n => by
    have hc : tsupport (h n) ⊆ {z : Coord | 1 / ((n : ℝ) + 1) ≤ z 3} := by
      refine closure_minimal (fun z hz => ?_) (isClosed_le continuous_const (continuous_apply 3))
      show 1 / ((n : ℝ) + 1) ≤ z 3
      rw [div_le_iff₀ (hn1 n)]
      by_contra hle
      exact left_ne_zero_of_mul hz (Real.smoothTransition.zero_of_nonpos (by
        show ((n : ℝ) + 1) * z 3 - 1 ≤ 0
        nlinarith [not_le.1 hle]))
    exact fun z hz => ⟨hχO (tsupport_mul_subset_right hz),
      (one_div_pos.2 (hn1 n)).trans_le (hc hz)⟩
  have hsq : ∀ {f : Coord → ℝ}, Continuous f → HasCompactSupport f →
      Integrable (fun z => ‖f z • k z‖ ^ 2) (volume.restrict U) := fun hf hfs =>
    (integrable_norm_sq_smul hf hfs hk).norm.integrable_sq
  have hdχ : ∀ μ : Fin 4, Continuous fun z => fderiv ℝ χ z (Pi.single μ 1) := fun μ =>
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  set P : Option (Fin 4) → ℝ :=
    fun j => ∫ z in U, ‖(cutoffFamily χ j z * z 3) • k z‖ ^ 2
  set R : ℕ → ℝ := fun n => ∫ z in U, ∑ μ, ‖(z 3 * q n μ z * χ z) • k z‖ ^ 2
  have iP : ∀ j, Integrable (fun z => ‖(cutoffFamily χ j z * z 3) • k z‖ ^ 2)
      (volume.restrict U) := fun j =>
    hsq ((contDiff_cutoffFamily hχ j).continuous.mul (continuous_apply 3))
      (hasCompactSupport_cutoffFamily hχs j).mul_right
  have iq : ∀ n μ, Integrable (fun z => ‖(z 3 * q n μ z * χ z) • k z‖ ^ 2)
      (volume.restrict U) := fun n μ =>
    hsq (((continuous_apply 3).mul (((hζs n).continuous_fderiv (by simp)).clm_apply
      continuous_const)).mul hχ.continuous) hχs.mul_left
  -- the bound on the adjoint at the cut-off solution
  have step : ∀ n, ∫ z in U, ‖h n z • k z‖ ^ 2 ≤
      C' * (P none + 8 * A' ^ 2 * ((∑ μ, P (some μ)) + R n)) := by
    intro n
    set φ : Coord → X := fun z => h n z • v z with hφ
    have hφs : HasCompactSupport φ := (hhc n).smul_right
    have hφU : tsupport φ ⊆ U := (tsupport_smul_subset_left _ _).trans (hhU n)
    have hφ0 : ∀ z ∉ U, φ z = 0 ∧ firstOrderAdj a β φ z = 0 := by
      intro z hz
      have hz' : z ∉ tsupport φ := fun h' => hz (hφU h')
      refine ⟨image_eq_zero_of_notMem_tsupport hz', ?_⟩
      have e : ∀ μ, fderiv ℝ (fun x => DiracSystem.adjointMap X (a μ x) (φ x)) z = 0 := fun μ =>
        fderiv_of_notMem_tsupport ℝ fun h' => hz' (closure_minimal (fun x hx => by
          by_contra hx'
          exact hx (by simp [image_eq_zero_of_notMem_tsupport hx'])) (isClosed_tsupport φ) h')
      simp [firstOrderAdj, e, image_eq_zero_of_notMem_tsupport hz']
    have key := hC φ (DiracSystem.contDiff_smul_of_contDiffOn hU (hhs n) (hhU n) hv) hφs hφU
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun z hz => by
        simp [(hφ0 z hz).1],
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
        (f := fun z => (z 3 ^ ν * ‖firstOrderAdj a β φ z‖) ^ 2) fun z hz => by
        simp [(hφ0 z hz).2],
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
        (f := fun z => (z 3 ^ ν * ‖φ z‖) ^ 2) fun z hz => by simp [(hφ0 z hz).1]] at key
    have ey : ∀ z : Coord, 0 < z 3 → z 3 ^ ν * z 3 ^ (1 - ν) = z 3 := fun z hy => by
      rw [← Real.rpow_add hy, add_sub_cancel, Real.rpow_one]
    have hnv : ∀ᵐ z ∂volume.restrict U, ‖v z‖ = z 3 ^ (1 - ν) * ‖k z‖ :=
      (hve.and hU0).mono fun z hz => by
        rw [hz.1, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hz.2 _)]
    have hadj' : ∀ᵐ z ∂volume.restrict U, z 3 ^ ν * ‖firstOrderAdj a β φ z‖ ≤
        A' * ∑ μ, |fderiv ℝ (h n) z (Pi.single μ 1)| * (z 3 * ‖k z‖) := by
      filter_upwards [hnv, ae_restrict_mem hU.measurableSet] with z hzv hzU
      have hy : (0 : ℝ) < z 3 := hzU.2
      have hd : ∀ μ, fderiv ℝ (fun x => DiracSystem.adjointMap X (a μ x) (φ x)) z
          (Pi.single μ 1) = h n z • fderiv ℝ (fun x => DiracSystem.adjointMap X (a μ x) (v x)) z
            (Pi.single μ 1) + fderiv ℝ (h n) z (Pi.single μ 1) •
            DiracSystem.adjointMap X (a μ z) (v z) := by
        intro μ
        have hw : DifferentiableAt ℝ (fun x => DiracSystem.adjointMap X (a μ x) (v x)) z :=
          ((((DiracSystem.adjointMap X).contDiff.comp_contDiffOn (ha μ)).clm_apply hv
            ).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hzU)
        simp only [hφ, map_smul]
        rw [fderiv_fun_smul ((hhs n).differentiable (by simp) z) hw]
        rfl
      have e : firstOrderAdj a β φ z =
          -∑ μ, fderiv ℝ (h n) z (Pi.single μ 1) • DiracSystem.adjointMap X (a μ z) (v z) := by
        rw [firstOrderAdj, Finset.sum_congr rfl fun μ _ => hd μ]
        simp only [Finset.sum_add_distrib, ← Finset.smul_sum, heq z hzU, hφ, map_smul]
        abel
      rw [e, norm_neg, Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun μ _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      have hav : ‖DiracSystem.adjointMap X (a μ z) (v z)‖ ≤ A' * (z 3 ^ (1 - ν) * ‖k z‖) := by
        rw [← hzv]
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
          (((DiracSystem.adjointMap X).le_opNorm _).trans (mul_le_mul_of_nonneg_left
            ((hA μ z hzU).trans (le_abs_self A)) (norm_nonneg _))) (norm_nonneg _))
      calc z 3 ^ ν * (|fderiv ℝ (h n) z (Pi.single μ 1)| * _)
          ≤ z 3 ^ ν * (|fderiv ℝ (h n) z (Pi.single μ 1)| *
            (A' * (z 3 ^ (1 - ν) * ‖k z‖))) := by gcongr
        _ = A' * (|fderiv ℝ (h n) z (Pi.single μ 1)| *
            ((z 3 ^ ν * z 3 ^ (1 - ν)) * ‖k z‖)) := by ring
        _ = _ := by rw [ey z hy]
    have h1 : ∫ z in U, ‖h n z • k z‖ ^ 2 = ∫ z in U, (z 3 ^ (ν - 1) * ‖φ z‖) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hnv, hU0] with z hzv hy
      rw [hφ, norm_smul, norm_smul, hzv, mul_left_comm (z 3 ^ (ν - 1)), ← mul_assoc (z 3 ^ (ν - 1)),
        ← Real.rpow_add hy, show ν - 1 + (1 - ν) = (0 : ℝ) by ring, Real.rpow_zero, one_mul]
    have h2 : ∫ z in U, (z 3 ^ ν * ‖φ z‖) ^ 2 ≤ P none := by
      refine integral_mono_of_nonneg (hU0.mono fun z _ => sq_nonneg _) (iP none) ?_
      filter_upwards [hnv, hU0] with z hzv hy
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [hφ, norm_smul, norm_smul, hzv, Real.norm_eq_abs, Real.norm_eq_abs]
      calc z 3 ^ ν * (|ζ n z * χ z| * (z 3 ^ (1 - ν) * ‖k z‖))
          = |ζ n z| * (|χ z| * ((z 3 ^ ν * z 3 ^ (1 - ν)) * ‖k z‖)) := by rw [abs_mul]; ring
        _ ≤ 1 * (|χ z| * (z 3 * ‖k z‖)) := by
            rw [ey z hy]
            exact mul_le_mul_of_nonneg_right (hζ1 n z) (by positivity)
        _ = _ := by
            simp only [cutoffFamily, Option.elim_none, abs_mul, abs_of_pos hy]
            ring
    have h3 : ∫ z in U, (z 3 ^ ν * ‖firstOrderAdj a β φ z‖) ^ 2 ≤
        8 * A' ^ 2 * ((∑ μ, P (some μ)) + R n) := by
      have ei : 8 * A' ^ 2 * ((∑ μ, P (some μ)) + R n) = ∫ z in U, 8 * A' ^ 2 *
          ((∑ μ, ‖(cutoffFamily χ (some μ) z * z 3) • k z‖ ^ 2) +
            ∑ μ, ‖(z 3 * q n μ z * χ z) • k z‖ ^ 2) := by
        rw [integral_const_mul, integral_add (integrable_finsetSum _ fun μ _ => iP (some μ))
          (integrable_finsetSum _ fun μ _ => iq n μ), integral_finsetSum _ fun μ _ => iP (some μ)]
      rw [ei]
      refine integral_mono_of_nonneg (hU0.mono fun z _ => sq_nonneg _)
        (((integrable_finsetSum _ fun μ _ => iP (some μ)).add
          (integrable_finsetSum _ fun μ _ => iq n μ)).const_mul _) ?_
      filter_upwards [hadj', hU0] with z hz hy
      refine (pow_le_pow_left₀ (by positivity) hz 2).trans ?_
      rw [mul_pow, ← Finset.sum_add_distrib, mul_comm (8 : ℝ), mul_assoc]
      refine mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq.trans ?_) (sq_nonneg _)
      rw [Finset.card_univ, Fintype.card_fin, show (8 : ℝ) = (4 : ℕ) * 2 by norm_num, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun μ _ => ?_).trans_eq
        (Finset.mul_sum _ _ _).symm) (by positivity)
      have hd : fderiv ℝ (h n) z (Pi.single μ 1) =
          ζ n z * fderiv ℝ χ z (Pi.single μ 1) + χ z * q n μ z := by
        rw [hh, fderiv_fun_mul ((hζs n).differentiable (by simp) z)
          (hχ.differentiable (by simp) z)]
        rfl
      rw [hd, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [mul_pow, sq_abs, cutoffFamily, Option.elim_some]
      have hz1 : ζ n z ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (hζ1 n z)
      nlinarith [mul_le_mul_of_nonneg_right hz1 (mul_nonneg (sq_nonneg
          (fderiv ℝ χ z (Pi.single μ 1))) (mul_nonneg (sq_nonneg (z 3)) (sq_nonneg ‖k z‖))),
        mul_nonneg (sq_nonneg (ζ n z * fderiv ℝ χ z (Pi.single μ 1) - χ z * q n μ z))
          (mul_nonneg (sq_nonneg (z 3)) (sq_nonneg ‖k z‖))]
    rw [h1]
    refine key.trans ((mul_le_mul_of_nonneg_right (le_max_left C 0)
      (add_nonneg (integral_nonneg fun z => sq_nonneg _) (integral_nonneg fun z => sq_nonneg _))
      ).trans ?_)
    rw [add_comm]
    exact mul_le_mul_of_nonneg_left (add_le_add h2 h3) (le_max_right _ _)
  have hlhs : Tendsto (fun n => ∫ z in U, ‖h n z • k z‖ ^ 2) atTop
      (𝓝 (∫ z in U, ‖χ z • k z‖ ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (hsq (hhs n).continuous (hhc n)).aestronglyMeasurable)
      (hsq hχ.continuous hχs) (fun n => ae_of_all _ fun z => ?_)
      (hU0.mono fun z hy => tendsto_nhds_of_eventually_eq ((hlate z hy).mono fun n hn => ?_))
    · rw [norm_pow, norm_norm, norm_smul, norm_smul, norm_mul]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (norm_nonneg _) (hζ1 n z)) (norm_nonneg _)) 2
    · simp [hh, hn.1]
  have hrhs : Tendsto R atTop (𝓝 0) := by
    rw [← integral_zero Coord ℝ (μ := volume.restrict U)]
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (integrable_finsetSum _ fun μ _ => iq n μ).aestronglyMeasurable)
      (((hsq hχ.continuous hχs).const_mul (4 * (2 * L) ^ 2)))
      (fun n => hU0.mono fun z hy => ?_)
      (hU0.mono fun z hy => tendsto_nhds_of_eventually_eq ((hlate z hy).mono fun n hn => ?_))
    · rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun μ _ => sq_nonneg _)]
      refine (Finset.sum_le_card_nsmul _ _ ((2 * L) ^ 2 * ‖χ z • k z‖ ^ 2) fun μ _ => ?_).trans_eq
        (by simp [nsmul_eq_mul]; ring)
      rw [mul_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_right (by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hqb n μ z hy) 2) (sq_nonneg _)
    · simp [hn.2]
  have hlim := le_of_tendsto_of_tendsto' hlhs
    ((((hrhs.const_add (∑ μ, P (some μ))).const_mul (8 * A' ^ 2)).const_add (P none)).const_mul C')
    step
  refine hlim.trans ?_
  rw [Fintype.sum_option, add_zero, mul_assoc C']
  refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
  have hP : ∀ j, 0 ≤ P j := fun j => integral_nonneg fun z => sq_nonneg _
  show _ ≤ _ * (P none + ∑ μ, P (some μ))
  nlinarith [mul_nonneg (sq_nonneg A') (hP none), hP none,
    Finset.sum_nonneg fun μ (_ : μ ∈ Finset.univ) => hP (some μ)]

end Estimate

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {F : Fields P} {f : W → ℝ} {𝒰 : Atlas P o} {lam : ℝ}
  {T : EdgeSobolev 𝒰 lam →L[ℝ] EdgeLebesgue 𝒰 (lam - 1)}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V}

omit [T2Space W] [CompleteSpace 𝔸] in
/-- **The bound from a system on a region.**  On the region of a chart let a frame `N` carry the
blocks to the values of the equations, and let the functionals in `A` vanish at elements
supported over the core that read `y^{1-ν}` times the system on a test field in this frame.  If
the fields orthogonal to the system have a cut-off bounded by multiples `ρ y`, compact operators
bound these functionals where the cut-off is one. -/
theorem EdgeLebesgue.hasCompactBoundOn_of_range
    (A : Submodule ℝ (StrongDual ℝ (EdgeLebesgue 𝒰 (lam - 1)))) [CompleteSpace A]
    (c : Fin 𝒰.size) {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [FiniteDimensional ℝ B] {N : Coord → B →L[ℝ] Target 𝔸} {N' : Coord → Target 𝔸 →L[ℝ] B}
    (hNc : ContinuousOn N (𝒰.region c)) (hN'c : ContinuousOn N' (𝒰.region c)) {C₁ : ℝ}
    (hC₁ : 0 ≤ C₁) (hNb : ∀ z ∈ 𝒰.region c, ‖N z‖ ≤ C₁ ∧ ‖N' z‖ ≤ C₁)
    (hNG : ∀ z ∈ 𝒰.region c, ∀ x, N z x ∈ equationValues G)
    (hNN' : ∀ z ∈ 𝒰.region c, ∀ v ∈ equationValues G, N z (N' z v) = v)
    {a : Fin 4 → Coord → B →L[ℝ] B} {γ : Fin 4 → Fin 4 → Coord → ℝ}
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) (𝒰.region c))
    (hsym : ∀ i j, ∀ x ∈ 𝒰.region c, ∀ p q : B,
      ⟪a i x p, a j x q⟫ + ⟪a j x p, a i x q⟫ = 2 * γ i j x * ⟪p, q⟫)
    (hγ : ∀ i j, ContDiffOn ℝ ∞ (γ i j) (𝒰.region c))
    (hpos : ∀ x ∈ 𝒰.region c, ∀ p : Fin 4 → B, p ≠ 0 →
      0 < ∑ i, ∑ j, γ i j x * ⟪p i, p j⟫)
    {β : Coord → B →L[ℝ] B} (hβ : ContDiffOn ℝ ∞ β (𝒰.region c))
    (hfield : ∀ ψ : Coord → B, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ 𝒰.region c →
      ∃ u : EdgeLebesgue 𝒰 (lam - 1),
        (∀ ℓ ∈ A, (ℓ : StrongDual ℝ (EdgeLebesgue 𝒰 (lam - 1))) u = 0) ∧
        u.IsSupported (𝒰.core c) ∧
        ∀ᵐ z ∂volume.restrict (𝒰.region c), u.rep c z = z 3 ^ (1 - lam) •
          N z ((∑ i, a i z (fderiv ℝ ψ z (Pi.single i 1))) + β z (ψ z)))
    {S : Set W} (hS : S ⊆ 𝒰.core c) {χ : Coord → ℝ} (hχ : Continuous χ)
    (hχs : HasCompactSupport χ)
    (hSχ : ∀ z ∈ 𝒰.region c, param (𝒰.chart c) z ∈ S → χ z = 1)
    {κ : Type*} [Fintype κ] {ρ : κ → Coord → ℝ} (hρ : ∀ j, ContDiff ℝ ∞ (ρ j))
    (hρs : ∀ j, HasCompactSupport (ρ j))
    (hρU : ∀ j, tsupport (ρ j) ∩ {z | 0 < z 3} ⊆ 𝒰.region c) {C : ℝ} (hC : 0 ≤ C)
    (hest : ∀ k : Coord → B, MemLp k 2 (volume.restrict (𝒰.region c)) →
      (∀ ψ : Coord → B, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ 𝒰.region c →
        ∫ z, ⟪(∑ i, a i z (fderiv ℝ ψ z (Pi.single i 1))) + β z (ψ z),
          z 3 ^ (1 - lam) • k z⟫ = 0) →
      ∫ z in 𝒰.region c, ‖χ z • k z‖ ^ 2 ≤
        C * ∑ j, ∫ z in 𝒰.region c, ‖(ρ j z * z 3) • k z‖ ^ 2) :
    EdgeLebesgue.HasCompactBoundOn A (κ → Lp B 2 (volume : Measure Coord)) S := by
  classical
  set U := 𝒰.region c
  have hUo : IsOpen U := 𝒰.isOpen_region c
  have hUpos : U ⊆ {z | 0 < z 3} := fun z hz => hz.2
  have hb : ∀ i, Pi.basisFun ℝ (Fin 4) i = Pi.single i (1 : ℝ) := Pi.basisFun_apply ℝ (Fin 4)
  obtain ⟨E, hES, hEc⟩ := EdgeLebesgue.exists_extend_clm (𝒰 := 𝒰) (lam - 1)
    (S := 𝒰.core c) (k := c) subset_rfl hUo.measurableSet subset_rfl (fun z hz => hz.1.2)
    (hNc.aestronglyMeasurable hUo.measurableSet)
    ((ae_restrict_iff' hUo.measurableSet).2 (ae_of_all _ fun z hz => (hNb z hz).1))
    ((ae_restrict_iff' hUo.measurableSet).2 (ae_of_all _ fun z hz => hNG z hz))
  have hN'b : ∀ᵐ z ∂volume.restrict U, ∀ p, ‖N' z p‖ ≤ C₁ * ‖p‖ :=
    (ae_restrict_mem hUo.measurableSet).mono fun z hz p =>
      ((N' z).le_opNorm p).trans (mul_le_mul_of_nonneg_right (hNb z hz).2 (norm_nonneg p))
  obtain ⟨R, hR, C', hC', hbd⟩ := NahmPole.exists_compact_bound_of_range (μ := volume)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) (Pi.basisFun ℝ (Fin 4)) hUo
    hUpos ha hsym hγ hpos hβ (w := fun z => z 3 ^ (1 - lam))
    ((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn.rpow_const_of_ne fun z hz => (hUpos hz).ne')
    (fun z hz => (Real.rpow_pos_of_pos (hUpos hz) _).ne') E A
    (fun ψ hψ hψs hψU v hv ℓ => by
      obtain ⟨u, hu0, hu, huc⟩ := hfield ψ hψ hψs hψU
      have heq : u = E v := by
        refine EdgeLebesgue.eq_of_isSupported subset_rfl hu (hES v) ?_
        filter_upwards [huc, hEc v, hv, ae_restrict_mem hUo.measurableSet] with z h1 h2 h3 hz
        rw [h1, h2, indicator_of_mem hz, h3, map_smul]
        simp only [hb]
      exact heq ▸ hu0 ℓ ℓ.2)
    hχ hχs hρ hρs hρU hC
    (fun k hk hweak => hest k hk fun ψ h1 h2 h3 => by simpa only [hb] using hweak ψ h1 h2 h3)
    (Q := {u | u.IsSupported S}) hC₁ fun u hu => by
      have hm : MemLp (fun z => N' z (u.rep c z)) 2 (volume.restrict U) :=
        (Lp.memLp (u.1 c)).of_le_mul (c := C₁)
          (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
            ((hN'c.aestronglyMeasurable hUo.measurableSet).prodMk
              (Lp.aestronglyMeasurable (u.1 c))))
          (hN'b.mono fun z hz => hz _)
      have hm' := NahmPole.integrable_norm_sq_smul (μ := volume) hχ hχs (Lp.memLp (hm.toLp _))
      refine ⟨hm.toLp _, hm'.toLp _, ?_, hm'.coeFn_toLp, ?_⟩
      · refine le_trans ?_ (mul_le_mul_of_nonneg_left
          (norm_le_pi_norm u.1 c : ‖u.1 c‖ ≤ ‖u‖) hC₁)
        rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofReal hC₁, ← ENNReal.toReal_mul]
        exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _))
          (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hN'b.mono fun z hz => hz _) 2)
      · refine EdgeLebesgue.eq_of_isSupported subset_rfl (hES _) (hu.mono hS) ?_
        filter_upwards [hEc (hm'.toLp _), hu c, (isWeightedValue_coe u.2).1 c, hm'.coeFn_toLp,
          hm.coeFn_toLp, ae_restrict_mem hUo.measurableSet] with z h1 h2 h3 h4 h5 hz
        rw [h1, indicator_of_mem hz, h4, h5]
        by_cases hzS : param (𝒰.chart c) z ∈ S
        · rw [hSχ z hz hzS, one_smul]
          exact hNN' z hz _ h3
        · rw [h2 hzS, map_zero, smul_zero, map_zero]
  set Φ := ∑ j, (ContinuousLinearMap.single ℝ (fun _ : κ => Lp B 2 (volume : Measure Coord))
    j).comp (R j)
  refine ⟨Φ, ?_, C' * Fintype.card κ, by positivity, fun ℓ u hu => ?_⟩
  · exact Finset.sum_induction _
      (fun f : A →L[ℝ] κ → Lp B 2 (volume : Measure Coord) => IsCompactOperator f)
      (fun f g hf hg => hf.add hg) isCompactOperator_zero fun j _ => (hR j).clm_comp
        (ContinuousLinearMap.single ℝ (fun _ : κ => Lp B 2 (volume : Measure Coord)) j)
  · refine (hbd ℓ u hu).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC'
    have hΦ : ∀ j, Φ ℓ j = R j ℓ := fun j => by simp [Φ, Finset.sum_pi_single]
    refine (Finset.sum_le_card_nsmul _ _ ‖Φ ℓ‖ fun j _ => ?_).trans_eq (by simp)
    rw [← hΦ j]
    exact norm_le_pi_norm _ j

/-- **The compact bound in a window.** -/
theorem IsShiftedLinearisationOn.hasCompactBoundOn_of_window
    (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    (hproj : ∀ X, proj (inc X) = X)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hf : IsInteriorSmooth f) (hT : IsShiftedLinearisationOn g F f T)
    (A : Submodule ℝ (StrongDual ℝ (EdgeLebesgue 𝒰 (lam - 1)))) [CompleteSpace A]
    (hA : ∀ ℓ ∈ A, ℓ.comp T = 0) (c : Fin 𝒰.size) {O : Set Coord}
    (hwin : IsWindow g o F f inc proj lam (𝒰.chart c) (𝒰.triv c) O)
    (hreg : 𝒰.region c = O ∩ {z | 0 < z 3}) {S : Set W} (hSc : closure S ⊆ 𝒰.core c)
    (hSO : coords (𝒰.chart c) '' closure S ⊆ O) :
    EdgeLebesgue.HasCompactBoundOn A
      (Option (Fin 4) → Lp (Blocks V) 2 (volume : Measure Coord)) S := by
  obtain ⟨⟨-, -, hO⟩, L, hL, hOL, hLd, e, u, v, he, -, -, hadj⟩ := hwin
  set φ := 𝒰.chart c
  set i := 𝒰.triv c
  have hφ : IsOrientedChart o φ := 𝒰.isOrientedChart c
  set U := 𝒰.region c with hU
  have hUo : IsOpen U := 𝒰.isOpen_region c
  have hK : IsCompact (L ∩ {z | 0 ≤ z 3}) :=
    hL.inter_right (isClosed_le continuous_const (continuous_apply 3))
  have hUK : U ⊆ L ∩ {z | 0 ≤ z 3} := fun z hz =>
    ⟨hOL (hreg.subset hz).1, (show (0 : ℝ) < z 3 from hz.2).le⟩
  have hUd : U ⊆ domain φ := hUK.trans hLd
  have hUd' : U ⊆ domain φ ∩ {z | 0 < z 3} := fun z hz => ⟨hUd hz, hz.2⟩
  obtain ⟨hM, -, hN, hI⟩ := he.contDiffOn_frame inc proj
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn (hN.continuousOn.mono hLd)
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn (hI.continuousOn.mono hLd)
  choose C₃ hC₃ using fun μ : Fin 4 => hK.exists_bound_of_continuousOn
    ((he.contDiffOn_frameSymbol (V := V) μ).continuousOn.mono hLd)
  have ha : ∀ μ, ContDiffOn ℝ ∞ (frameSymbol (V := V) e μ) U := fun μ =>
    (he.contDiffOn_frameSymbol μ).mono hUd
  have hγ : ∀ μ ν, ContDiffOn ℝ ∞ (fun z => (gram g φ z)⁻¹ μ ν) U := fun μ ν =>
    (contDiffOn_gram_inv g hφ μ ν).mono hUd
  have hβ : ContDiffOn ℝ ∞ (shiftedZero g F f φ i e u v inc proj) U :=
    ((he.contDiffOn_frameZero (inc := inc) (proj := proj) F hφ (𝒰.source_subset c)).mono hUd').add
      (ContDiffOn.sum fun μ _ => ((hf.contDiffOn_chartGrad hφ.1 μ).mono hUd').smul (ha μ))
  have hsym := fun μ ν z (hz : z ∈ U) => he.inner_frameSymbol_add (V := V) (hUd hz) μ ν
  have hpos := fun z (hz : z ∈ U) p hp => he.sum_gram_inv_pos (V := V) (hUd hz) (p := p) hp
  -- the cut-off
  have hSA : IsCompact (coords φ '' closure S) := by
    refine (((𝒰.isCompact_closure_core c).of_isClosed_subset isClosed_closure
      (hSc.trans subset_closure))).image_of_continuousOn ?_
    exact (contMDiffOn_coords hφ.1).continuousOn.mono
      (hSc.trans (subset_closure.trans (𝒰.closure_core_subset c)))
  obtain ⟨χ, hχ, hχs, hχO, -, W₁, -, hW₁, hχ1⟩ := DiracSystem.exists_cutoff hSA hO hSO
  have hρU : ∀ j, tsupport (cutoffFamily χ j) ∩ {z | 0 < z 3} ⊆ U := fun j z hz =>
    hreg.symm.subset ⟨hχO (tsupport_cutoffFamily_subset χ j hz.1), hz.2⟩
  have hSχ : ∀ z ∈ U, param φ z ∈ S → χ z = 1 := fun z hz hzS =>
    hχ1 z (hW₁ ⟨param φ z, subset_closure hzS, coords_param (hUd hz)⟩)
  obtain ⟨C, hC, hest⟩ := hadj.exists_cutoff_bound hO (fun μ => hreg ▸ ha μ)
    (A := ∑ μ, max (C₃ μ) 0) (fun μ z hz => ((hC₃ μ z (hUK (hreg.symm.subset hz))).trans
      ((le_max_left _ _).trans (Finset.single_le_sum (f := fun μ => max (C₃ μ) 0)
        (fun ν _ => le_max_right _ _) (Finset.mem_univ μ)))))
    (γ := fun μ ν z => (gram g φ z)⁻¹ μ ν) (hreg ▸ hsym) (fun μ ν => hreg ▸ hγ μ ν) (hreg ▸ hpos)
    (hreg ▸ hβ) hχ hχs hχO
  rw [← hreg] at hest
  have hNG : ∀ z ∈ U, ∀ x, frameValue e u v inc z x ∈ equationValues G := fun z hz x => by
    have h := valueMap_mem (J := (e z)ᵀ) (he.gauge_mem hinc (hUd hz)).1 x
    rw [hinc] at h
    exact h
  refine EdgeLebesgue.hasCompactBoundOn_of_range A c (N := frameValue e u v inc)
    (N' := frameValueInv e u v proj) (hN.continuousOn.mono hUd) (hI.continuousOn.mono hUd)
    (C₁ := max (max C₁ C₂) 0) (le_max_right _ _)
    (fun z hz => ⟨(hC₁ z (hUK hz)).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (hC₂ z (hUK hz)).trans ((le_max_right _ _).trans (le_max_left _ _))⟩) hNG
    (fun z hz w hw => he.frameValue_frameValueInv hinc hproj (hUd hz) hw) ha hsym hγ hpos hβ
    (fun ψ hψ hψs hψU => ?_) (subset_closure.trans hSc) hχ.continuous hχs hSχ
    (contDiff_cutoffFamily hχ) (hasCompactSupport_cutoffFamily hχs) hρU hC hest
  -- the conjugated linearisation of the fields of blocks of a test field
  set M := frameField e u v inc
  set η : Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸) := fun z => M z (ψ z) with hη_def
  have hη0 : ∀ z ∉ tsupport ψ, η z = 0 := fun z hz => by
    simp [η, image_eq_zero_of_notMem_tsupport hz]
  have hηψ : tsupport η ⊆ tsupport ψ := closure_minimal (fun z hz => by
    by_contra h'
    exact hz (hη0 z h')) (isClosed_tsupport ψ)
  have hη : ContDiff ℝ ∞ η := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ U
    · exact ((hM.mono hUd).clm_apply hψ.contDiffOn).contDiffAt (hUo.mem_nhds hz)
    · refine (contDiffAt_const (c := (0 : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)))).congr_of_eventuallyEq ?_
      exact eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds fun h => hz (hψU h)) hη0
  have hηG : ∀ z, η z ∈ fieldValues G := fun z => by
    by_cases hz : z ∈ tsupport ψ
    · exact he.frameField_mem hinc (hUd (hψU hz)) _
    · rw [hη0 z hz]; exact zero_mem _
  obtain ⟨w, hw, hwc⟩ := EdgeSobolev.exists_of_smooth c hη (HasCompactSupport.intro hψs hη0)
    (hηψ.trans hψU) hηG lam
  refine ⟨T w, fun ℓ hℓ => DFunLike.congr_fun (hA ℓ hℓ) w, hT.isSupported hw, ?_⟩
  filter_upwards [hT w c, hwc, ae_restrict_mem hUo.measurableSet] with z hz hz' hzU
  rw [hz]
  simp only [Prod.ext_iff] at hz'
  rw [Prod.ext hz'.1.1 hz'.1.2, Prod.ext hz'.2.1 hz'.2.2]
  congr 1
  have hd : HasFDerivAt η ((M z).comp (fderiv ℝ ψ z) + (fderiv ℝ M z).flip (ψ z)) z :=
    (((hM.mono hUd).differentiableOn (by simp)).differentiableAt
      (hUo.mem_nhds hzU)).hasFDerivAt.clm_apply (hψ.differentiable (by simp) z).hasFDerivAt
  set θ := chartGrad φ f z
  set dx : Fin 4 → Blocks V := fun μ => fderiv ℝ ψ z (Pi.single μ 1) + θ μ • ψ z
  have hν : ∀ (l : (Fin 4 → 𝔸) × (Fin 4 → 𝔸) →L[ℝ] 𝔸) μ,
      fderiv ℝ (fun y => l (η y)) z (Pi.single μ 1) + θ μ • l (η z) =
        l (M z (dx μ) + fderiv ℝ M z (Pi.single μ 1) (ψ z)) := fun l μ => by
    rw [show (fun y => l (η y)) = l ∘ η from rfl, (l.hasFDerivAt.comp z hd).fderiv]
    simp [dx, hη_def]
    abel
  have hsys := he.linearizationAt_frameField F (i := i) hinc hproj hlie (hUd hzU) hzU.2 (ψ z) dx
  refine Eq.trans (congrArg _ ?_) (hsys.trans (congrArg _ ?_))
  · refine Prod.ext (Prod.ext rfl (funext₂ fun μ ν => ?_))
      (Prod.ext rfl (funext₂ fun μ ν => ?_))
    · exact hν ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => 𝔸) ν).comp
        (ContinuousLinearMap.fst ℝ _ _)) μ
    · exact hν ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => 𝔸) ν).comp
        (ContinuousLinearMap.snd ℝ _ _)) μ
  · simp only [shiftedZero, dx, θ, map_add, map_smul, Finset.sum_add_distrib, _root_.add_apply,
      _root_.smul_apply, _root_.sum_apply]
    abel

end KapustinWitten

end
