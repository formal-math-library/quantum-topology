/-
The bounds of a window near a knot from the estimates of the model system.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.System
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Global.Window.Boundary
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Profile

/-!
# The bounds near a knot from the model estimates

Where `exp h` is comparable to a power of the distance to the axis, multiplication by `exp (±h)`
carries test fields of the conjugated system to those of the system itself, and the estimates of
the model system give both bounds of a window.

## Main results

* `KapustinWitten.hasBounds_of_model`: the two bounds.
-/

open Set MeasureTheory Filter Topology NahmPole
open scoped Manifold ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- A continuous compactly supported field above `y = 0` has integrable squares in the weights of
the distance to the axis and the height. -/
theorem integrable_knotWeight_sq {S : Set Coord} (hS : IsCompact S) (hpos : ∀ z ∈ S, 0 < z 3)
    {k : Coord → ℝ} (hk : Continuous k) (h0 : ∀ z ∉ S, k z = 0) (p q : ℝ) :
    Integrable fun z => (axisDist z ^ p * z 3 ^ q * k z) ^ 2 := by
  have hz : ∀ z ∉ S, (axisDist z ^ p * z 3 ^ q * k z) ^ 2 = 0 := fun z hz => by simp [h0 z hz]
  refine (continuous_of_isClosed_of_zero_off hS.isClosed hz fun z hz' =>
    ?_).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hS hz)
  exact (((((by unfold axisDist; fun_prop : Continuous axisDist)).continuousAt.rpow_const
    (Or.inl (axisDist_pos (hpos z hz')).ne')).mul
      (((continuous_apply (A := fun _ : Fin 4 => ℝ) 3).continuousAt).rpow_const
        (Or.inl (hpos z hz').ne'))).mul hk.continuousAt).pow 2

/-- A test field times the exponential of a function smooth on a neighbourhood of its support. -/
theorem contDiff_exp_smul {R : Set Coord} (hR : IsOpen R) {h : Coord → ℝ} (hh : ContDiffOn ℝ ∞ h R)
    {φ : Coord → X} (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ R) :
    ContDiff ℝ ∞ fun z => Real.exp (h z) • φ z := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ tsupport φ
  · exact (hh.contDiffAt (hR.mem_nhds (hs hz))).exp.smul hφ.contDiffAt
  · refine (contDiffAt_const (c := (0 : X))).congr_of_eventuallyEq
      (eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hz) fun w hw => ?_)
    simp [image_eq_zero_of_notMem_tsupport hw]

/-- Pointwise comparison of integrals of nonnegative functions. -/
theorem integral_le_mul_of_le {F G : Coord → ℝ} {M : ℝ} (hG : Integrable G) (hF : ∀ z, 0 ≤ F z)
    (h : ∀ z, F z ≤ M * G z) : ∫ z, F z ≤ M * ∫ z, G z := by
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ hF) (hG.const_mul M) (ae_of_all _ h)

variable [FiniteDimensional ℝ X]

/-- **The bounds near a knot.**  Where `exp h` is comparable to `R ^ (μ - ν)` and the system is
close to the model, the two estimates of the model give both bounds of the conjugated system. -/
theorem hasBounds_of_model (S : KnotEstimate.System X) {μ ν η C : ℝ}
    (hfwd : ∀ u f : Coord → X, ContDiff ℝ ∞ u → HasCompactSupport u →
      tsupport u ⊆ {z | 0 < z 3} → Continuous f →
      (∀ z, ‖f z - S.op u z‖ ≤ η * (‖fderiv ℝ u z‖ + ‖u z‖ / z 3)) →
      (∫ z, (axisDist z ^ (ν - μ) * z 3 ^ (-ν) * ‖u z‖) ^ 2) +
          (∫ z, (axisDist z ^ (ν - μ) * z 3 ^ (1 - ν) * ‖fderiv ℝ u z‖) ^ 2) ≤
        C * ∫ z, (axisDist z ^ (ν - μ) * z 3 ^ (1 - ν) * ‖f z‖) ^ 2)
    (hdual : ∀ v g : Coord → X, ContDiff ℝ ∞ v → HasCompactSupport v →
      tsupport v ⊆ {z | 0 < z 3} → Continuous g →
      (∀ z, ‖g z - S.opAdj v z‖ ≤ η * (‖fderiv ℝ v z‖ + ‖v z‖ / z 3)) →
      (∫ z, (axisDist z ^ (μ - ν) * z 3 ^ (ν - 1) * ‖v z‖) ^ 2) +
          (∫ z, (axisDist z ^ (μ - ν) * z 3 ^ ν * ‖fderiv ℝ v z‖) ^ 2) ≤
        C * ∫ z, (axisDist z ^ (μ - ν) * z 3 ^ ν * ‖g z‖) ^ 2)
    {O : Set Coord} (hO : IsOpen O) {a : Fin 4 → Coord → X →L[ℝ] X} {β₀ : Coord → X →L[ℝ] X}
    {h : Coord → ℝ} {Ch Bθ : ℝ}
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) (O ∩ {z | 0 < z 3}))
    (hβ : ContinuousOn β₀ (O ∩ {z | 0 < z 3})) (hh : ContDiffOn ℝ ∞ h (O ∩ {z | 0 < z 3}))
    (hlog : ∀ z ∈ O ∩ {z | 0 < z 3}, |h z - (μ - ν) * Real.log (axisDist z)| ≤ Ch)
    (hθ : ∀ z ∈ O ∩ {z | 0 < z 3}, ∀ i, z 3 * |fderiv ℝ h z (Pi.single i 1)| ≤ Bθ)
    (hnear : ∀ z ∈ O ∩ {z | 0 < z 3}, a 3 z = ContinuousLinearMap.id ℝ X ∧
      (∑ j : Fin 3, ‖a j.castSucc z - S.symbol j‖) ≤ η ∧
      ‖β₀ z - S.zero (Fin.tail z)‖ +
        ∑ j : Fin 3, ‖fderiv ℝ (a j.castSucc) z (Pi.single j.castSucc 1)‖ ≤ η * (z 3)⁻¹) :
    HasForwardBound O a (fun z => β₀ z + ∑ i, fderiv ℝ h z (Pi.single i 1) • a i z) ν ∧
      HasAdjointBound O a (fun z => β₀ z + ∑ i, fderiv ℝ h z (Pi.single i 1) • a i z) ν := by
  set R := O ∩ {z : Coord | 0 < z 3}
  have hR : IsOpen R := hO.inter (isOpen_lt continuous_const (continuous_apply 3))
  set β := fun z => β₀ z + ∑ i, fderiv ℝ h z (Pi.single i 1) • a i z
  have hβc : ContinuousOn β R := hβ.add (continuousOn_finsetSum _ fun i _ =>
    ((hh.continuousOn_fderiv_of_isOpen hR (by simp)).clm_apply continuousOn_const).smul
      (ha i).continuousOn)
  have hd : ∀ z ∈ R, HasFDerivAt h (fderiv ℝ h z) z := fun z hz =>
    (((hh.contDiffAt (hR.mem_nhds hz))).differentiableAt (by simp)).hasFDerivAt
  have h1 : ∀ i : Fin 4, ‖(Pi.single i 1 : Coord)‖ = 1 := fun i => by
    rw [Pi.norm_single, norm_one]
  have hle1 : ∀ (u : Coord → X) z (i : Fin 4),
      ‖fderiv ℝ u z (Pi.single i 1)‖ ≤ ‖fderiv ℝ u z‖ := fun u z i =>
    ((fderiv ℝ u z).le_opNorm _).trans_eq (by rw [h1, mul_one])
  have hexp : ∀ z ∈ R, Real.exp (-h z) ≤ Real.exp Ch * axisDist z ^ (ν - μ) ∧
      Real.exp (h z) ≤ Real.exp Ch * axisDist z ^ (μ - ν) ∧
      axisDist z ^ (ν - μ) * Real.exp (h z) ≤ Real.exp Ch ∧
      axisDist z ^ (μ - ν) * Real.exp (-h z) ≤ Real.exp Ch := fun z hz => by
    have hb := abs_le.1 (hlog z hz)
    rw [Real.rpow_def_of_pos (axisDist_pos hz.2), Real.rpow_def_of_pos (axisDist_pos hz.2)]
    simp only [← Real.exp_add, Real.exp_le_exp]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [hb.1, hb.2]
  have hC : C ≤ max C 0 := le_max_left _ _
  constructor
  · set E := Real.exp Ch
    refine ⟨max C 0 * (E ^ 2 * (9 + 8 * Bθ ^ 2)) * E ^ 2, fun φ hφ hφc hφR => ?_⟩
    set u := fun z => Real.exp (h z) • φ z with hu
    have huc : ContDiff ℝ ∞ u := contDiff_exp_smul hR hh hφ hφR
    have hus : tsupport u ⊆ tsupport φ := tsupport_smul_subset_right _ φ
    have hu0 : ∀ z ∉ tsupport φ, u z = 0 ∧ fderiv ℝ u z = 0 := fun z hz =>
      ⟨image_eq_zero_of_notMem_tsupport fun h' => hz (hus h'),
        fderiv_of_notMem_tsupport ℝ fun h' => hz (hus h')⟩
    obtain ⟨hFc, hF0⟩ := firstOrder_continuous hR (fun i => (ha i).continuousOn) hβc hφ hφR
    set f := fun z => Real.exp (h z) • firstOrder a β φ z with hf
    have hfc : Continuous f :=
      continuous_of_isClosed_of_zero_off (isClosed_tsupport φ)
        (fun z hz => by simp [hf, hF0 z hz]) fun z hz =>
        ((hh.continuousOn.continuousAt (hR.mem_nhds (hφR hz))).rexp).smul hFc.continuousAt
    have hdu : ∀ z ∈ R, ∀ i, fderiv ℝ u z (Pi.single i 1) = Real.exp (h z) •
        (fderiv ℝ φ z (Pi.single i 1) + fderiv ℝ h z (Pi.single i 1) • φ z) := fun z hz i => by
      have h' : HasFDerivAt u _ z :=
        (hd z hz).exp.smul (hφ.differentiable (by simp) z).hasFDerivAt
      rw [h'.fderiv]
      simp [smul_add, smul_smul]
    have key := hfwd u f huc (hφc.of_isClosed_subset (isClosed_tsupport u) hus)
      (hus.trans fun z hz => (hφR hz).2) hfc fun z => ?_
    swap
    · by_cases hz : z ∈ tsupport φ
      · obtain ⟨ha3, haj, hb⟩ := hnear z (hφR hz)
        have e : f z - S.op u z = (∑ j : Fin 3, (a j.castSucc z - S.symbol j)
            (fderiv ℝ u z (Pi.single j.castSucc 1))) + (β₀ z - S.zero (Fin.tail z)) (u z) := by
          simp only [hf, firstOrder, β, KnotEstimate.System.op, hdu z (hφR hz),
            show u z = Real.exp (h z) • φ z from rfl,
            Fin.sum_univ_castSucc (n := 3), show (Fin.last 3 : Fin 4) = 3 from rfl, ha3,
            ContinuousLinearMap.id_apply, _root_.add_apply, sub_apply, _root_.sum_apply,
            smul_apply, map_smul, map_add, smul_add, smul_sub, Finset.smul_sum,
            Finset.sum_sub_distrib,
            Finset.sum_add_distrib]
          module
        rw [e, mul_add, div_eq_inv_mul, ← mul_assoc]
        refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans ?_) ?_)
        · refine le_trans (Finset.sum_le_sum fun j _ => ?_)
            ((Finset.sum_mul _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right haj (norm_nonneg _)))
          exact ((a j.castSucc z - S.symbol j).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (hle1 u z _) (norm_nonneg _))
        · refine ((β₀ z - S.zero _).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          exact (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => norm_nonneg _)).trans hb
      · simp [hf, hF0 z hz, KnotEstimate.System.op, (hu0 z hz).1, (hu0 z hz).2]
    have hpos : ∀ z ∈ tsupport φ, 0 < z 3 := fun z hz => (hφR hz).2
    have iU := integrable_knotWeight_sq hφc.isCompact hpos (huc.continuous.norm)
      (fun z hz => by simp [(hu0 z hz).1]) (ν - μ) (-ν)
    have iD := integrable_knotWeight_sq hφc.isCompact hpos
      ((huc.continuous_fderiv (by simp)).norm) (fun z hz => by simp [(hu0 z hz).2]) (ν - μ) (1 - ν)
    have iF := integrable_weight_sq hφc.isCompact hpos hFc hF0 (1 - ν)
    have b1 : ∫ z, (z 3 ^ (-ν) * ‖φ z‖) ^ 2 ≤
        E ^ 2 * ∫ z, (axisDist z ^ (ν - μ) * z 3 ^ (-ν) * ‖u z‖) ^ 2 := by
      refine integral_le_mul_of_le iU (fun z => sq_nonneg _) fun z => ?_
      by_cases hz : z ∈ tsupport φ
      · have hy : 0 ≤ z 3 ^ (-ν) := Real.rpow_nonneg (hpos z hz).le _
        rw [← mul_pow]
        refine pow_le_pow_left₀ (mul_nonneg hy (norm_nonneg _)) ?_ 2
        rw [show ‖φ z‖ = Real.exp (-h z) * ‖u z‖ by
          rw [hu, norm_smul, Real.norm_eq_abs, Real.abs_exp, ← mul_assoc, ← Real.exp_add,
            neg_add_cancel, Real.exp_zero, one_mul]]
        calc z 3 ^ (-ν) * (Real.exp (-h z) * ‖u z‖)
            ≤ z 3 ^ (-ν) * (E * axisDist z ^ (ν - μ) * ‖u z‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hexp z (hφR hz)).1
                (norm_nonneg _)) hy
          _ = _ := by ring
      · simp [image_eq_zero_of_notMem_tsupport hz, (hu0 z hz).1]
    have b2 : ∀ i, ∫ z, (z 3 ^ (1 - ν) * ‖fderiv ℝ φ z (Pi.single i 1)‖) ^ 2 ≤
        2 * E ^ 2 * ((∫ z, (axisDist z ^ (ν - μ) * z 3 ^ (1 - ν) * ‖fderiv ℝ u z‖) ^ 2) +
          Bθ ^ 2 * ∫ z, (axisDist z ^ (ν - μ) * z 3 ^ (-ν) * ‖u z‖) ^ 2) := fun i => by
      rw [← integral_const_mul (Bθ ^ 2), ← integral_add iD (iU.const_mul _)]
      refine integral_le_mul_of_le (iD.add (iU.const_mul _)) (fun z => sq_nonneg _) fun z => ?_
      by_cases hz : z ∈ tsupport φ
      · have hy3 : 0 < z 3 := hpos z hz
        set r := axisDist z ^ (ν - μ)
        have hr : 0 ≤ r := Real.rpow_nonneg (axisDist_pos hy3).le _
        have hu' : ‖u z‖ = Real.exp (h z) * ‖φ z‖ := by
          rw [hu, norm_smul, Real.norm_eq_abs, Real.abs_exp]
        have hp : fderiv ℝ φ z (Pi.single i 1) = Real.exp (-h z) • fderiv ℝ u z (Pi.single i 1) -
            (fderiv ℝ h z (Pi.single i 1) * Real.exp (-h z)) • u z := by
          rw [hdu z (hφR hz), smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul,
            hu, smul_smul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one,
            add_sub_cancel_right]
        have hyν : z 3 ^ (1 - ν) = z 3 * z 3 ^ (-ν) := by
          rw [show 1 - ν = 1 + -ν by ring, Real.rpow_add hy3, Real.rpow_one]
        have hle : z 3 ^ (1 - ν) * ‖fderiv ℝ φ z (Pi.single i 1)‖ ≤
            E * (r * z 3 ^ (1 - ν) * ‖fderiv ℝ u z‖) + E * (|Bθ| * (r * z 3 ^ (-ν) * ‖u z‖)) := by
          obtain ⟨he, -⟩ := hexp z (hφR hz)
          rw [hp]
          refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
          rw [mul_add]
          refine add_le_add ?_ ?_ <;> rw [norm_smul, Real.norm_eq_abs]
          · rw [Real.abs_exp]
            calc _ ≤ z 3 ^ (1 - ν) * (E * r * ‖fderiv ℝ u z‖) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul he (hle1 u z i) (norm_nonneg _)
                    (by positivity)) (by positivity)
              _ = _ := by ring
          · rw [abs_mul, Real.abs_exp, hyν]
            calc _ = (z 3 * |fderiv ℝ h z (Pi.single i 1)|) *
                  (z 3 ^ (-ν) * (Real.exp (-h z) * ‖u z‖)) := by ring
              _ ≤ |Bθ| * (z 3 ^ (-ν) * (E * r * ‖u z‖)) :=
                  mul_le_mul ((hθ z (hφR hz) i).trans (le_abs_self _))
                    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (norm_nonneg _))
                      (by positivity)) (by positivity) (abs_nonneg _)
              _ = _ := by ring
        refine (pow_le_pow_left₀ (by positivity) hle 2).trans (add_sq_le.trans_eq ?_)
        rw [mul_pow, mul_pow E, mul_pow |Bθ|, sq_abs]
        ring
      · simp [fderiv_of_notMem_tsupport ℝ hz, (hu0 z hz).1, (hu0 z hz).2]
    have b3 : ∫ z, (axisDist z ^ (ν - μ) * z 3 ^ (1 - ν) * ‖f z‖) ^ 2 ≤
        E ^ 2 * ∫ z, (z 3 ^ (1 - ν) * ‖firstOrder a β φ z‖) ^ 2 := by
      refine integral_le_mul_of_le iF (fun z => sq_nonneg _) fun z => ?_
      by_cases hz : z ∈ tsupport φ
      · have hy3 : 0 < z 3 := hpos z hz
        have hr := axisDist_pos hy3
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        rw [hf, norm_smul, Real.norm_eq_abs, Real.abs_exp]
        calc _ = (axisDist z ^ (ν - μ) * Real.exp (h z)) *
              (z 3 ^ (1 - ν) * ‖firstOrder a β φ z‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hexp z (hφR hz)).2.2.1 (by positivity)
      · simp [hf, hF0 z hz]
    set IU := ∫ z, (axisDist z ^ (ν - μ) * z 3 ^ (-ν) * ‖u z‖) ^ 2
    set ID := ∫ z, (axisDist z ^ (ν - μ) * z 3 ^ (1 - ν) * ‖fderiv ℝ u z‖) ^ 2
    have hIU : 0 ≤ IU := integral_nonneg fun z => sq_nonneg _
    have hID : 0 ≤ ID := integral_nonneg fun z => sq_nonneg _
    have hFi : 0 ≤ ∫ z, (z 3 ^ (1 - ν) * ‖φ z‖) ^ 2 := integral_nonneg fun z => sq_nonneg _
    calc _ ≤ E ^ 2 * (9 + 8 * Bθ ^ 2) * (IU + ID) := by
          refine (add_le_add b1 (Finset.sum_le_sum fun i _ => b2 i)).trans ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          nlinarith [mul_nonneg (sq_nonneg E) hID, mul_nonneg (sq_nonneg E) hIU,
            mul_nonneg (mul_nonneg (sq_nonneg E) (sq_nonneg Bθ)) hID]
      _ ≤ E ^ 2 * (9 + 8 * Bθ ^ 2) * (max C 0 *
            (E ^ 2 * ∫ z, (z 3 ^ (1 - ν) * ‖firstOrder a β φ z‖) ^ 2)) :=
          mul_le_mul_of_nonneg_left (key.trans ((mul_le_mul_of_nonneg_right hC
            (integral_nonneg fun z => sq_nonneg _)).trans (mul_le_mul_of_nonneg_left b3
              (le_max_right _ _)))) (by positivity)
      _ ≤ _ := by
          rw [← mul_assoc, ← mul_assoc, mul_comm (E ^ 2 * _) (max C 0)]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hFi) (by positivity)
  · set E := Real.exp Ch
    have := FiniteDimensional.complete ℝ X
    have hadj : ∀ (M : X →L[ℝ] X) (p q : X),
        ⟪p, DiracSystem.adjointMap X M q⟫ = ⟪M p, q⟫ := fun M p q => by
      simp [DiracSystem.adjointMap, ContinuousLinearMap.adjoint_inner_right]
    have hid : DiracSystem.adjointMap X (ContinuousLinearMap.id ℝ X) =
        ContinuousLinearMap.id ℝ X :=
      ContinuousLinearMap.ext fun q => ext_inner_left ℝ fun p => by simp [hadj]
    have hsk : ∀ j, DiracSystem.adjointMap X (S.symbol j) = -S.symbol j := fun j =>
      ContinuousLinearMap.ext fun q => ext_inner_left ℝ fun p => by simp [hadj, S.skew]
    refine ⟨max C 0 * E ^ 2 * E ^ 2, fun φ hφ hφc hφR => ?_⟩
    set v := fun z => Real.exp (-h z) • φ z with hv
    have hvc : ContDiff ℝ ∞ v := contDiff_exp_smul hR hh.neg hφ hφR
    have hvs : tsupport v ⊆ tsupport φ := tsupport_smul_subset_right _ φ
    have hv0 : ∀ z ∉ tsupport φ, v z = 0 ∧ fderiv ℝ v z = 0 := fun z hz =>
      ⟨image_eq_zero_of_notMem_tsupport fun h' => hz (hvs h'),
        fderiv_of_notMem_tsupport ℝ fun h' => hz (hvs h')⟩
    obtain ⟨hFc, hF0⟩ := firstOrderAdj_continuous hR ha hβc hφ hφR
    set g := fun z => Real.exp (-h z) • firstOrderAdj a β φ z with hg
    have hgc : Continuous g :=
      continuous_of_isClosed_of_zero_off (isClosed_tsupport φ)
        (fun z hz => by simp [hg, hF0 z hz]) fun z hz =>
        ((hh.continuousOn.continuousAt (hR.mem_nhds (hφR hz))).neg.rexp).smul hFc.continuousAt
    have key := hdual v g hvc (hφc.of_isClosed_subset (isClosed_tsupport v) hvs)
      (hvs.trans fun z hz => (hφR hz).2) hgc fun z => ?_
    swap
    · by_cases hz : z ∈ tsupport φ
      · obtain ⟨-, haj, hb⟩ := hnear z (hφR hz)
        have hn := hR.mem_nhds (hφR hz)
        have hdv : ∀ i, fderiv ℝ v z (Pi.single i 1) = Real.exp (-h z) •
            (fderiv ℝ φ z (Pi.single i 1) - fderiv ℝ h z (Pi.single i 1) • φ z) := fun i => by
          have h' : HasFDerivAt v _ z :=
            ((hd z (hφR hz)).neg.exp).smul (hφ.differentiable (by simp) z).hasFDerivAt
          rw [h'.fderiv]
          simp [smul_smul, sub_eq_add_neg]
        have hda : ∀ i, fderiv ℝ (fun x => DiracSystem.adjointMap X (a i x) (φ x)) z
            (Pi.single i 1) = DiracSystem.adjointMap X (a i z) (fderiv ℝ φ z (Pi.single i 1)) +
              DiracSystem.adjointMap X (fderiv ℝ (a i) z (Pi.single i 1)) (φ z) := fun i => by
          have h' : HasFDerivAt (fun x => DiracSystem.adjointMap X (a i x) (φ x)) _ z :=
            ((DiracSystem.adjointMap X).hasFDerivAt.comp z
              (((ha i).contDiffAt hn).differentiableAt (by simp)).hasFDerivAt).clm_apply
              (hφ.differentiable (by simp) z).hasFDerivAt
          rw [h'.fderiv]
          simp
        have ha3 : a 3 z = ContinuousLinearMap.id ℝ X := (hnear z (hφR hz)).1
        have hd3 : fderiv ℝ (a 3) z = 0 := by
          have he : a 3 =ᶠ[𝓝 z] fun _ => ContinuousLinearMap.id ℝ X :=
            eventually_of_mem hn fun x hx => (hnear x hx).1
          rw [he.fderiv_eq, fderiv_const_apply]
        have hz0 : DiracSystem.adjointMap X (S.zero (Fin.tail z)) = S.zero (Fin.tail z) :=
          ContinuousLinearMap.ext fun q => ext_inner_left ℝ fun p => by
            simp [hadj, S.symm _ (KnotEstimate.tail_mem_upperThree (hφR hz).2)]
        have e : g z - S.opAdj v z =
            DiracSystem.adjointMap X (β₀ z - S.zero (Fin.tail z)) (v z) -
              (∑ j : Fin 3, DiracSystem.adjointMap X
                (fderiv ℝ (a j.castSucc) z (Pi.single j.castSucc 1)) (v z)) -
              ∑ j : Fin 3, DiracSystem.adjointMap X (a j.castSucc z - S.symbol j)
                (fderiv ℝ v z (Pi.single j.castSucc 1)) := by
          simp only [hg, firstOrderAdj, β, KnotEstimate.System.opAdj, hdv, hda,
            show v z = Real.exp (-h z) • φ z from rfl,
            Fin.sum_univ_castSucc (n := 3), show (Fin.last 3 : Fin 4) = 3 from rfl, ha3, hd3, hid,
            hsk, hz0,
            map_add, map_sub, map_smul, map_sum, map_zero, ContinuousLinearMap.id_apply,
            _root_.zero_apply, _root_.add_apply, sub_apply, neg_apply, _root_.sum_apply,
            smul_apply, smul_add, smul_sub, smul_neg, smul_zero, Finset.smul_sum,
            Finset.sum_sub_distrib,
            Finset.sum_add_distrib, Finset.sum_neg_distrib]
          module
        rw [e, mul_add, div_eq_inv_mul, ← mul_assoc]
        refine (norm_sub_le _ _).trans ?_
        rw [add_comm (η * ‖fderiv ℝ v z‖)]
        refine add_le_add ((norm_sub_le _ _).trans ?_) ((norm_sum_le _ _).trans ?_)
        · refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
          rw [add_mul, Finset.sum_mul]
          exact add_le_add (norm_adjointMap_apply_le _ _) ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ => norm_adjointMap_apply_le _ _))
        · refine le_trans (Finset.sum_le_sum fun j _ => ?_)
            ((Finset.sum_mul _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right haj (norm_nonneg _)))
          exact (norm_adjointMap_apply_le _ _).trans
            (mul_le_mul_of_nonneg_left (hle1 v z _) (norm_nonneg _))
      · simp [hg, hF0 z hz, KnotEstimate.System.opAdj, (hv0 z hz).1, (hv0 z hz).2]
    have hpos : ∀ z ∈ tsupport φ, 0 < z 3 := fun z hz => (hφR hz).2
    have iV := integrable_knotWeight_sq hφc.isCompact hpos (hvc.continuous.norm)
      (fun z hz => by simp [(hv0 z hz).1]) (μ - ν) (ν - 1)
    have iF := integrable_weight_sq hφc.isCompact hpos hFc hF0 ν
    have b1 : ∫ z, (z 3 ^ (ν - 1) * ‖φ z‖) ^ 2 ≤
        E ^ 2 * ∫ z, (axisDist z ^ (μ - ν) * z 3 ^ (ν - 1) * ‖v z‖) ^ 2 := by
      refine integral_le_mul_of_le iV (fun z => sq_nonneg _) fun z => ?_
      by_cases hz : z ∈ tsupport φ
      · have hy : 0 ≤ z 3 ^ (ν - 1) := Real.rpow_nonneg (hpos z hz).le _
        rw [← mul_pow]
        refine pow_le_pow_left₀ (mul_nonneg hy (norm_nonneg _)) ?_ 2
        rw [show ‖φ z‖ = Real.exp (h z) * ‖v z‖ by
          rw [hv, norm_smul, Real.norm_eq_abs, Real.abs_exp, ← mul_assoc, ← Real.exp_add,
            add_neg_cancel, Real.exp_zero, one_mul]]
        calc z 3 ^ (ν - 1) * (Real.exp (h z) * ‖v z‖)
            ≤ z 3 ^ (ν - 1) * (E * axisDist z ^ (μ - ν) * ‖v z‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hexp z (hφR hz)).2.1
                (norm_nonneg _)) hy
          _ = _ := by ring
      · simp [image_eq_zero_of_notMem_tsupport hz, (hv0 z hz).1]
    have b3 : ∫ z, (axisDist z ^ (μ - ν) * z 3 ^ ν * ‖g z‖) ^ 2 ≤
        E ^ 2 * ∫ z, (z 3 ^ ν * ‖firstOrderAdj a β φ z‖) ^ 2 := by
      refine integral_le_mul_of_le iF (fun z => sq_nonneg _) fun z => ?_
      by_cases hz : z ∈ tsupport φ
      · have hy3 : 0 < z 3 := hpos z hz
        have hr := axisDist_pos hy3
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        rw [hg, norm_smul, Real.norm_eq_abs, Real.abs_exp]
        calc _ = (axisDist z ^ (μ - ν) * Real.exp (-h z)) *
              (z 3 ^ ν * ‖firstOrderAdj a β φ z‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hexp z (hφR hz)).2.2.2 (by positivity)
      · simp [hg, hF0 z hz]
    calc _ ≤ E ^ 2 * (max C 0 * (E ^ 2 * ∫ z, (z 3 ^ ν * ‖firstOrderAdj a β φ z‖) ^ 2)) :=
          b1.trans (mul_le_mul_of_nonneg_left (((le_add_of_nonneg_right
            (integral_nonneg fun z => sq_nonneg _)).trans key).trans ((mul_le_mul_of_nonneg_right hC
              (integral_nonneg fun z => sq_nonneg _)).trans (mul_le_mul_of_nonneg_left b3
                (le_max_right _ _)))) (sq_nonneg E))
      _ ≤ _ := by
          rw [← mul_assoc, ← mul_assoc, mul_comm (E ^ 2) (max C 0)]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
            (integral_nonneg fun z => sq_nonneg _)) (by positivity)

end KapustinWitten

end
