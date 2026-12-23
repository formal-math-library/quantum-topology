/-
A cocycle with an equivariant map of finite energy is principal.
-/
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.EnergyVanishing
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.SegmentPoincare
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Infinitesimal rigidity for cocycles of finite energy

Maps of energy near zero are nearly constant on compact sets, so the cocycle is a limit of
principal cocycles.  Principal cocycles form a closed space, so the cocycle is principal.

## Main results

* `SpineCalculus.InfinitesimalRigidity.exists_eq_sub_of_finite_energy`
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal MatrixGroups

namespace SpineCalculus.InfinitesimalRigidity

open Hyperbolic Hyperbolic.UpperHalfSpace

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {F : Set UpperHalfSpace}
  {L : Γ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} {c : Γ → Fin 3 → ℂ}

/-- A box in the half-space containing the unit box and a compact set of points. -/
theorem exists_convex_box {K : Set (ℂ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ {y | 0 < y.2}) :
    ∃ C : Set (ℂ × ℝ), IsCompact C ∧ Convex ℝ C ∧ C ⊆ {y | 0 < y.2} ∧ moveBall ⊆ C ∧ K ⊆ C := by
  set S := moveBall ∪ K
  have hS : IsCompact S := (isCompact_closedBall _ _).union hK
  have hne : S.Nonempty := ⟨(0, 1), Or.inl (Metric.mem_closedBall_self (by norm_num))⟩
  obtain ⟨m, hm, hmin⟩ := hS.exists_isMinOn hne continuous_snd.continuousOn
  obtain ⟨R, hR⟩ := hS.exists_bound_of_continuousOn (f := fun y : ℂ × ℝ => y) continuousOn_id
  have hm0 : 0 < m.2 := hm.elim (fun h => moveBall_pos h) fun h => hKU h
  have hsub : S ⊆ Metric.closedBall (0 : ℂ) R ×ˢ Icc m.2 R := fun y hy =>
    ⟨mem_closedBall_zero_iff.2 ((norm_fst_le y).trans (hR y hy)), hmin hy,
      (le_abs_self _).trans ((norm_snd_le y).trans (hR y hy))⟩
  exact ⟨_, (isCompact_closedBall _ _).prod isCompact_Icc,
    (convex_closedBall _ _).prod (convex_Icc _ _), fun y hy => lt_of_lt_of_le hm0 hy.2.1,
    subset_union_left.trans hsub, subset_union_right.trans hsub⟩

/-- The integral over a compact set of a moved non-negative function is bounded by the integral
over any larger compact set containing the moved set. -/
theorem exists_setIntegral_comp_coordinateMap_le (g : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    {B C : Set (ℂ × ℝ)} (hB : IsCompact B) (hBU : B ⊆ {y | 0 < y.2}) (hC : IsCompact C)
    (hCU : C ⊆ {y | 0 < y.2}) (hBC : coordinateMap g '' B ⊆ C) :
    ∃ T, 0 ≤ T ∧ ∀ h : ℂ × ℝ → ℝ, ContinuousOn h C → (∀ y, 0 ≤ h y) →
      ∫ y in B, h (coordinateMap g y) ≤ T * ∫ y in C, h y := by
  obtain ⟨T₁, hT₁⟩ := hB.exists_bound_of_continuousOn (f := fun y : ℂ × ℝ => y.2 ^ 3)
    (by fun_prop)
  obtain ⟨T₂, hT₂⟩ := hC.exists_bound_of_continuousOn (f := fun y : ℂ × ℝ => 1 / y.2 ^ 3)
    (continuousOn_const.div (by fun_prop) fun y hy =>
      pow_ne_zero 3 (ne_of_gt (show (0 : ℝ) < y.2 from hCU hy)))
  refine ⟨|T₁| * |T₂|, by positivity, fun h hh h0 => ?_⟩
  set e₁ : ℂ × ℝ → ℝ := B.indicator fun y => h (coordinateMap g y)
  set e₂ : ℂ × ℝ → ℝ := C.indicator h
  have hcomp : ContinuousOn (fun y => h (coordinateMap g y)) B :=
    hh.comp (fun y hy => (contDiffAt_coordinateMap g (hBU hy)).continuousAt.continuousWithinAt)
      fun y hy => hBC ⟨y, hy, rfl⟩
  have hi₂ : IntegrableOn (fun y => 1 / y.2 ^ 3 * h y) C :=
    ((continuousOn_const.div (by fun_prop) fun y hy =>
      pow_ne_zero 3 (ne_of_gt (show (0 : ℝ) < y.2 from hCU hy))).mul hh).integrableOn_compact hC
  have hle : ∫ p : UpperHalfSpace, e₁ (coords p) ≤ ∫ p : UpperHalfSpace, e₂ (coords p) := by
    rw [← (measurePreserving_isometryEquiv g).integral_comp g.toHomeomorph.measurableEmbedding
      fun q => e₂ (coords q)]
    refine integral_mono_of_nonneg (Eventually.of_forall fun p =>
      indicator_nonneg (fun y _ => h0 _) _) ?_ (Eventually.of_forall fun p => ?_)
    · have hCp := isCompact_preimage_coords hC hCU
      have h2 : Integrable fun q : UpperHalfSpace => e₂ (coords q) :=
        ((integrable_indicator_iff hCp.measurableSet).2 ((hh.comp continuous_coords.continuousOn
          fun p hp => hp).integrableOn_compact hCp)).congr (Eventually.of_forall fun p => by
            by_cases hp : coords p ∈ C <;> simp [e₂, hp])
      exact ((measurePreserving_isometryEquiv g).integrable_comp_emb
        g.toHomeomorph.measurableEmbedding).2 h2
    · show e₁ (coords p) ≤ e₂ (coords (g p))
      by_cases hp : coords p ∈ B
      · have hgp : coords (g p) ∈ C := hBC ⟨coords p, hp, coordinateMap_coords g p⟩
        simp [e₁, e₂, hp, hgp, coordinateMap_coords]
      · simp only [e₁, indicator_of_notMem hp]
        exact indicator_nonneg (fun y _ => h0 _) _
  have hind : ∀ (S : Set (ℂ × ℝ)) (k : ℂ × ℝ → ℝ), IsCompact S → S ⊆ {y | 0 < y.2} →
      ∫ p : UpperHalfSpace, S.indicator k (coords p) = ∫ y in S, 1 / y.2 ^ 3 * k y := by
    intro S k hS hSU
    rw [← setIntegral_preimage_coords hS.measurableSet hSU,
      ← integral_indicator (isCompact_preimage_coords hS hSU).measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    by_cases hp : coords p ∈ S <;> simp [hp]
  rw [hind B _ hB hBU, hind C _ hC hCU] at hle
  have hi₁ : IntegrableOn (fun y => 1 / y.2 ^ 3 * h (coordinateMap g y)) B :=
    ((continuousOn_const.div (by fun_prop) fun y hy =>
      pow_ne_zero 3 (ne_of_gt (show (0 : ℝ) < y.2 from hBU hy))).mul hcomp).integrableOn_compact hB
  calc ∫ y in B, h (coordinateMap g y)
      ≤ ∫ y in B, |T₁| * (1 / y.2 ^ 3 * h (coordinateMap g y)) := by
        refine setIntegral_mono_on (hcomp.integrableOn_compact hB) (hi₁.const_mul _)
          hB.measurableSet fun y hy => ?_
        have hy0 : (0 : ℝ) < y.2 := hBU hy
        rw [← mul_assoc]
        refine le_mul_of_one_le_left (h0 _) ?_
        rw [mul_one_div, le_div_iff₀ (pow_pos hy0 3), one_mul]
        exact (le_abs_self _).trans ((hT₁ y hy).trans (le_abs_self _))
    _ ≤ |T₁| * ∫ y in C, |T₂| * h y := by
        rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left (hle.trans (setIntegral_mono_on hi₂
          ((hh.integrableOn_compact hC).const_mul _) hC.measurableSet fun y hy => ?_))
          (abs_nonneg _)
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
          ((hT₂ y hy).trans (le_abs_self _))) (h0 y)
    _ = _ := by rw [integral_const_mul, mul_assoc]

/-- The moves near the identity have positive volume. -/
theorem integral_moveBall_pos : (0 : ℝ) < ∫ _ in moveBall, (1 : ℝ) := by
  have : Measure.IsOpenPosMeasure (volume : Measure (ℂ × ℝ)) :=
    inferInstanceAs (Measure.IsOpenPosMeasure ((volume : Measure ℂ).prod (volume : Measure ℝ)))
  rw [setIntegral_const, smul_eq_mul, mul_one]
  exact ENNReal.toReal_pos ((Metric.measure_closedBall_pos volume _ (by norm_num)).ne')
    measure_closedBall_lt_top.ne

/-- The cocycle is near the principal cocycle of the mean value, up to the oscillation. -/
theorem norm_sub_principal_le {f : ℂ × ℝ → Fin 3 → ℂ} (hf : IsEquivariant L c f) (γ : Γ) :
    (∫ _ in moveBall, (1 : ℝ)) * ‖c γ - (adjointAct (L γ)
          (-(∫ _ in moveBall, (1 : ℝ))⁻¹ • ∫ y in moveBall, f y) -
        -(∫ _ in moveBall, (1 : ℝ))⁻¹ • ∫ y in moveBall, f y)‖ ≤
      ∫ x in moveBall, ‖f (coordinateMap γ.1 x) -
        (∫ _ in moveBall, (1 : ℝ))⁻¹ • ∫ y in moveBall, f y‖ := by
  set V := ∫ _ in moveBall, (1 : ℝ) with hV
  set w := ∫ y in moveBall, f y
  have hB : IsCompact moveBall := isCompact_closedBall _ _
  have hBU : moveBall ⊆ {y | 0 < y.2} := fun y hy => moveBall_pos hy
  have hV0 : 0 < V := integral_moveBall_pos
  have hfi : IntegrableOn f moveBall :=
    (hf.contDiffOn.continuousOn.mono hBU).integrableOn_compact hB
  have hgi : IntegrableOn (fun x => f (coordinateMap γ.1 x)) moveBall :=
    ContinuousOn.integrableOn_compact hB (hf.contDiffOn.continuousOn.comp
      (fun y hy => (contDiffAt_coordinateMap γ.1 (hBU hy)).continuousAt.continuousWithinAt)
      fun y hy => coordinateMap_pos γ.1 (hBU hy))
  have hci : ∀ v : Fin 3 → ℂ, IntegrableOn (fun _ : ℂ × ℝ => v) moveBall := fun v =>
    continuousOn_const.integrableOn_compact hB
  have hconst : ∀ v : Fin 3 → ℂ, ∫ _ in moveBall, v = V • v := fun v => by
    rw [setIntegral_const, hV, setIntegral_const, smul_eq_mul, mul_one]
  have hmove : ∫ x in moveBall, f (coordinateMap γ.1 x) = adjointAct (L γ) w + V • c γ := by
    rw [← adjointActL_apply, ← (adjointActL (L γ)).integral_comp_comm hfi, ← hconst,
      ← integral_add ((adjointActL (L γ)).integrable_comp hfi) (hci _)]
    refine setIntegral_congr_fun hB.measurableSet fun x hx => ?_
    rw [coordinateMap, dif_pos (show 0 < x.2 from hBU hx)]
    exact hf.map_smul γ (UpperHalfSpace.mk x.1 x.2 (hBU hx))
  have hid : V • (c γ - (adjointAct (L γ) (-V⁻¹ • w) - -V⁻¹ • w)) =
      ∫ x in moveBall, (f (coordinateMap γ.1 x) - V⁻¹ • w) := by
    rw [integral_sub hgi (hci _), hconst, hmove, ← adjointActL_apply, map_smul,
      adjointActL_apply]
    simp only [smul_sub, neg_smul, smul_neg, smul_inv_smul₀ hV0.ne']
    abel
  calc V * ‖c γ - (adjointAct (L γ) (-V⁻¹ • w) - -V⁻¹ • w)‖
      = ‖V • (c γ - (adjointAct (L γ) (-V⁻¹ • w) - -V⁻¹ • w))‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hV0]
    _ ≤ _ := by rw [hid]; exact norm_integral_le_integral_norm _

/-- **Infinitesimal rigidity, analytic part**: a cocycle with an equivariant map of finite energy
is principal. -/
theorem exists_eq_sub_of_finite_energy (hL : IsLift L) (h : IsUnfolding Γ F)
    {f : ℂ × ℝ → Fin 3 → ℂ} (hf : IsEquivariant L c f) (hfE : energy F f ≠ ⊤) :
    ∃ v, ∀ γ, c γ = adjointAct (L γ) v - v := by
  obtain ⟨u, hu⟩ := exists_isMinimising hf hfE
  let Φ : (Fin 3 → ℂ) →ₗ[ℝ] (Γ → Fin 3 → ℂ) :=
    LinearMap.pi fun γ => (adjointActL (L γ)).toLinearMap - LinearMap.id
  set V := ∫ _ in moveBall, (1 : ℝ) with hV
  set v : ℕ → Fin 3 → ℂ := fun n => -V⁻¹ • ∫ y in moveBall, u n y
  have hB : IsCompact moveBall := isCompact_closedBall _ _
  have hBU : moveBall ⊆ {y | 0 < y.2} := fun y hy => moveBall_pos hy
  have hlim : Tendsto (fun n => Φ (v n)) atTop (𝓝 c) := by
    refine tendsto_pi_nhds.2 fun γ => ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    obtain ⟨C, hC, hconv, hCU, hBC, hgC⟩ := exists_convex_box
      (hB.image_of_continuousOn fun y hy =>
        (contDiffAt_coordinateMap γ.1 (hBU hy)).continuousAt.continuousWithinAt)
      (by rintro _ ⟨y, hy, rfl⟩; exact coordinateMap_pos γ.1 (hBU hy))
    obtain ⟨T, hT0, hT⟩ := exists_setIntegral_comp_coordinateMap_le γ.1 hB hBU hC hCU hgC
    obtain ⟨P, hP0, hP⟩ := exists_integral_dist_le hC hconv hCU
    obtain ⟨G, hG0, hG⟩ := exists_setIntegral_norm_sq_frameField_le hL h hC hCU
    set W := ∫ _ in C, (1 : ℝ)
    have hV0 : 0 < V := integral_moveBall_pos
    refine squeeze_zero (fun n => norm_nonneg _) (g := fun n : ℕ =>
      V⁻¹ * (T * (V⁻¹ * (P * ((W + G) / Real.sqrt (n + 1)))))) (fun n => ?_) ?_
    · set d := Real.sqrt ((n : ℝ) + 1)
      have hd : 0 < d := Real.sqrt_pos.2 (by positivity)
      have hE : ∫ y in C, ‖frameField (u n) y‖ ≤ (W + G) / d := by
        have hc :=
          ((contDiffOn_frameField (hu.isEquivariant n).contDiffOn).continuousOn.mono hCU).norm
        have h1 : IntegrableOn (fun _ : ℂ × ℝ => (1 : ℝ) / d) C :=
          continuousOn_const.integrableOn_compact hC
        have h2 : IntegrableOn (fun y => d * ‖frameField (u n) y‖ ^ 2) C :=
          ((hc.pow 2).integrableOn_compact hC).const_mul d
        refine (setIntegral_mono_on (hc.integrableOn_compact hC) (h1.add h2) hC.measurableSet
          fun y _ => ?_).trans ?_
        · show ‖_‖ ≤ 1 / d + d * ‖_‖ ^ 2
          rw [← mul_le_mul_iff_right₀ hd, mul_add, mul_div_cancel₀ _ hd.ne']
          nlinarith [sq_nonneg (d * ‖frameField (u n) y‖ - 1 / 2), norm_nonneg (frameField (u n) y)]
        · rw [integral_add' h1 h2, integral_div, integral_const_mul, add_div]
          refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left ((hG c (u n) (hu.isEquivariant n)
            (hu.energy_ne_top n)).trans (mul_le_mul_of_nonneg_left
              (hu.energy_le_one_div hL h n) hG0)) hd.le).trans_eq ?_)
          rw [← Real.sq_sqrt (show (0 : ℝ) ≤ n + 1 by positivity)]
          field_simp
          ring
      have hcu := (hu.isEquivariant n).contDiffOn.continuousOn.mono hCU
      have hprod : IntegrableOn (fun w : (ℂ × ℝ) × (ℂ × ℝ) => ‖u n w.2 - u n w.1‖) (C ×ˢ C) :=
        ((hcu.comp continuous_snd.continuousOn fun w hw => hw.2).sub
          (hcu.comp continuous_fst.continuousOn fun w hw => hw.1)).norm.integrableOn_compact
            (hC.prod hC)
      have hprod' : Integrable (Function.uncurry fun a b => ‖u n b - u n a‖)
          ((volume.restrict C).prod (volume.restrict C)) := by
        rw [Measure.prod_restrict]; exact hprod
      have hosc : ∫ z in C, ‖u n z - V⁻¹ • ∫ y in moveBall, u n y‖ ≤
          V⁻¹ * (P * ((W + G) / d)) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left ((hP (u n) (hu.isEquivariant n).contDiffOn
          ).trans (mul_le_mul_of_nonneg_left hE hP0)) (inv_nonneg.2 hV0.le))
        rw [Measure.volume_eq_prod (ℂ × ℝ) (ℂ × ℝ), setIntegral_prod _ hprod,
          integral_integral_swap hprod', ← integral_const_mul]
        refine setIntegral_mono_on ((hcu.sub continuousOn_const).norm.integrableOn_compact hC)
          (hprod'.integral_prod_right.const_mul _) hC.measurableSet fun z hz => ?_
        have hz' : IntegrableOn (fun y => ‖u n z - u n y‖) C :=
          (continuousOn_const.sub hcu).norm.integrableOn_compact hC
        rw [le_inv_mul_iff₀ hV0]
        refine le_trans ?_ (setIntegral_mono_set hz' (Eventually.of_forall fun y => norm_nonneg _)
          hBC.eventuallyLE)
        refine le_trans (le_of_eq ?_) (norm_integral_le_integral_norm fun y => u n z - u n y)
        have hfi : IntegrableOn (u n) moveBall := (hcu.mono hBC).integrableOn_compact hB
        rw [integral_sub (continuousOn_const.integrableOn_compact hB) hfi, setIntegral_const,
          show volume.real moveBall = V by rw [hV, setIntegral_const, smul_eq_mul, mul_one],
          show V • u n z - ∫ y in moveBall, u n y =
            V • (u n z - V⁻¹ • ∫ y in moveBall, u n y) by rw [smul_sub, smul_inv_smul₀ hV0.ne'],
          norm_smul, Real.norm_eq_abs, abs_of_pos hV0]
      have hmain := (norm_sub_principal_le (hu.isEquivariant n) γ).trans
        ((hT (fun z => ‖u n z - V⁻¹ • ∫ y in moveBall, u n y‖) (hcu.sub continuousOn_const).norm
          fun z => norm_nonneg _).trans (mul_le_mul_of_nonneg_left hosc hT0))
      rw [← le_inv_mul_iff₀ hV0] at hmain
      rw [norm_sub_rev]
      exact hmain
    · have h1 : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 := ((((tendsto_const_nhds (x := W + G)).div_atTop h1).const_mul P).const_mul
        V⁻¹).const_mul T |>.const_mul V⁻¹
      simpa using h2
  have hclosed : IsClosed (LinearMap.range Φ : Set (Γ → Fin 3 → ℂ)) :=
    (LinearMap.range Φ).closed_of_finiteDimensional
  obtain ⟨w, hw⟩ := hclosed.mem_of_tendsto hlim
    (Eventually.of_forall fun n => ⟨v n, rfl⟩)
  exact ⟨w, fun γ => (congrFun hw γ).symm⟩

end SpineCalculus.InfinitesimalRigidity

end
