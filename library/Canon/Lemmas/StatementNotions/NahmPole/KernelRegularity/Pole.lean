/-
Solutions of block systems near the pole.
-/
import Canon.Lemmas.Gauge.NahmPole.LocalModel.Pole
import Canon.Lemmas.Gauge.NahmPole.Refine.Bounds
import Canon.Lemmas.StatementNotions.NahmPole.KernelRegularity.ChartChange
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.Interpolation
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.PoleRegularity

/-!
# Block systems near a pole

In a chart with the data of the boundary condition the system of an adapted coframe has a simple
pole with a conormal remainder, so a solution of finite weighted norm is conormal.  A weighted norm
stays finite after a change of charts.

## Main results

* `KapustinWitten.isConormal_of_systemOp_eq_zero`: the conormality.
* `KapustinWitten.integrableOn_weight_change`: the change of charts.
-/

open Set MeasureTheory Filter Topology NahmPole
open scoped Manifold ContDiff Bundle Matrix RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

/-- A conormal function is a remainder at a pole on a relatively compact open set. -/
theorem IsConormal.isPoleBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set Coord} {ε : ℝ} {f : Coord → E} (hf : IsConormal (ε - 1) W f) {K : Set Coord}
    (hK : IsCompact K) (hKW : K ⊆ W) :
    IsPoleBound (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3)
      (fun j : Fin 3 => Pi.single j.castSucc 1) ε (interior K) f :=
  ⟨fun z hz hz' => (hf 0).1 z ⟨hKW (interior_subset hz), hz'⟩, fun l => by
    obtain ⟨C, hC⟩ := (hf l.length).2 (l.map Fin.castSucc) (List.length_map _).le K hK hKW
    exact ⟨C, fun z hz hz' => by
      rw [tangentialDeriv_eq_conormalDeriv]
      exact hC z ⟨interior_subset hz, hz'⟩⟩⟩

/-- A power of a number in an interval of positive numbers. -/
theorem rpow_le_max_of_mem_Icc {a b r p : ℝ} (ha : 0 < a) (hr : r ∈ Icc a b) :
    r ^ p ≤ max (a ^ p) (b ^ p) := by
  rcases le_total 0 p with hp | hp
  · exact le_max_of_le_right (Real.rpow_le_rpow (ha.le.trans hr.1) hr.2 hp)
  · exact le_max_of_le_left (Real.rpow_le_rpow_of_nonpos ha hr.1 hp)

/-- **The remainder at a pole is conormal.**  If `y b` is conormal of some order and
`b - y⁻¹ A = O(1 + y ^ (ε - 1))` then `y b - A` is conormal of every order below `ε` and `1`. -/
theorem isConormal_height_smul_sub {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {V : Set Coord} (hV : IsOpen V) {b : Coord → H →L[ℝ] H} {A : H →L[ℝ] H} {τ ε C : ℝ}
    (hε : 0 < ε) (hτ : IsConormal τ V fun z => z 3 • b z)
    (hC : ∀ z ∈ V ∩ upperPart, ‖b z - (z 3)⁻¹ • A‖ ≤ C * (1 + z 3 ^ (ε - 1))) :
    IsConormal (min ε 1 / 2) V fun z => z 3 • b z - A := by
  set η := min ε 1
  have hη0 : 0 < η := lt_min hε one_pos
  have hK : IsConormal (min τ 0) V fun z => z 3 • b z - A := ((hτ.mono (min_le_left _ _)).add hV
    ((isConormal_of_contDiffOn hV (contDiffOn_const (c := -A))).mono (min_le_right _ _))).congr
      hV fun z _ => (sub_eq_add_neg _ _).symm
  have hK0 : IsConormalUpTo 0 η V fun z => z 3 • b z - A := by
    refine ⟨(hK 0).1, fun l hl S hS hSV => ?_⟩
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    obtain ⟨Y, hY⟩ := hS.exists_bound_of_continuousOn (continuous_apply (3 : Fin 4)).continuousOn
    have hcont : ContinuousOn (fun y : ℝ => |C| * (y ^ (1 - η) + y ^ (ε - η))) (Icc 0 |Y|) :=
      continuousOn_const.mul ((continuousOn_id.rpow_const fun y _ =>
        Or.inr (sub_nonneg.2 (min_le_right ε 1))).add (continuousOn_id.rpow_const fun y _ =>
        Or.inr (sub_nonneg.2 (min_le_left ε 1))))
    obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine ⟨D, fun z hz => ?_⟩
    have hy : 0 < z 3 := hz.2
    have hD' := (le_abs_self _).trans (hD (z 3)
      ⟨hy.le, ((le_abs_self _).trans (hY z hz.1)).trans (le_abs_self _)⟩)
    calc ‖z 3 • b z - A‖ = z 3 * ‖b z - (z 3)⁻¹ • A‖ := by
          rw [← abs_of_pos hy, ← Real.norm_eq_abs, ← norm_smul, Real.norm_eq_abs,
            abs_of_pos hy, smul_sub, smul_smul, mul_inv_cancel₀ hy.ne', one_smul]
      _ ≤ z 3 * (|C| * (1 + z 3 ^ (ε - 1))) := mul_le_mul_of_nonneg_left
          ((hC z ⟨hSV hz.1, hz.2⟩).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
            (add_nonneg zero_le_one (Real.rpow_nonneg hy.le _)))) hy.le
      _ = |C| * (z 3 ^ (1 - η) + z 3 ^ (ε - η)) * z 3 ^ η := by
          rw [add_comm (z 3 ^ (1 - η)), mul_assoc, add_mul, ← Real.rpow_add hy,
            ← Real.rpow_add hy, sub_add_cancel, sub_add_cancel, Real.rpow_one,
            Real.rpow_sub_one hy.ne']
          field_simp
          ring
      _ ≤ D * z 3 ^ η := mul_le_mul_of_nonneg_right hD' (Real.rpow_nonneg hy.le _)
  exact (hK.of_bound hV hK0 (δ := η / 2) (by positivity)).mono (by linarith)

/-- **A solution of finite weighted norm of a system with a pole is conormal.** -/
theorem isConormal_of_systemOp_eq_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {V : Set Coord} (hV : IsOpen V) {A : H →L[ℝ] H}
    {a : Fin 3 → Coord → H →L[ℝ] H} {Γ : Fin 3 → Fin 3 → Coord → ℝ} {c₀ η lam : ℝ}
    (hdata : PoleData (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3)
      (Pi.single 3 1) (fun j : Fin 3 => Pi.single j.castSucc 1) A a Γ 1)
    (has : ∀ j, ContDiff ℝ ∞ (a j)) (hc₀ : 0 < c₀)
    (hform : ∀ z ∈ V, ∀ p : Fin 3 → H,
      c₀ * ∑ j, ‖p j‖ ^ 2 ≤ ∑ j, ∑ k, Γ j k z * ⟪p j, p k⟫)
    (hlam : lam ∈ Ioo (-(1 / 2) : ℝ) (3 / 2)) (hη : η ∈ Ioc (0 : ℝ) 1)
    {a' : Fin 4 → Coord → H →L[ℝ] H} {b : Coord → H →L[ℝ] H}
    (hsym : ∀ z ∈ V ∩ upperPart,
      a' 3 z = ContinuousLinearMap.id ℝ H ∧ ∀ j : Fin 3, a' j.castSucc z = a j z)
    (hK : IsConormal η V fun z => z 3 • b z - A) {U : Coord → H}
    (hU : ∀ z ∈ V ∩ upperPart, ContDiffAt ℝ ∞ U z)
    (hsol : ∀ z ∈ V ∩ upperPart, systemOp a' b U z = 0)
    (hint : ∀ K, IsCompact K → K ⊆ V →
      IntegrableOn (fun z => z 3 ^ (-(2 * lam)) * ‖U z‖ ^ 2) (K ∩ upperPart)) :
    IsConormal (lam - 3 / 2) V U := IsConormal.of_forall_exists fun z₀ hz₀ => by
  obtain ⟨K₀, hK₀, hzK, hKV⟩ :=
    exists_compact_between isCompact_singleton hV (singleton_subset_iff.2 hz₀)
  set O := interior K₀
  have hOV : O ⊆ V := interior_subset.trans hKV
  set R : Coord → H →L[ℝ] H := fun z => z 3 ^ (-1 : ℝ) • (z 3 • b z - A)
  have hR : IsConormal (η - 1) V R := ((isConormal_rpow hV (-1)).smul hV hK).mono (by linarith)
  have hpole : RegularPole (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3)
      (Pi.single 3 1) (fun j : Fin 3 => Pi.single j.castSucc 1) A a Γ 1 c₀ η O R :=
    { data := hdata
      pos_gap := zero_le_one
      isOpen := isOpen_interior
      pos_form := hc₀
      form := fun z hz p => hform z (hOV hz) p
      pos_exponent := hη.1
      symbol := fun j => ((isConormal_of_contDiffOn hV (has j).contDiffOn).mono
        (show η - 1 ≤ 0 by linarith [hη.2])).isPoleBound hK₀ hKV
      remainder := hR.isPoleBound hK₀ hKV }
  have hu : IsPoleSolution volume (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3)
      (Pi.single 3 1) (fun j : Fin 3 => Pi.single j.castSucc 1) A a (lam - 1 / 2) O R U := by
    refine ⟨fun z hz hz' => hU z ⟨hOV hz, hz'⟩, fun z hz hz' => ?_, fun S hS hSO => ?_⟩
    · have hy : 0 < z 3 := hz'
      obtain ⟨hs3, hsj⟩ := hsym z ⟨hOV hz, hy⟩
      have he := hsol z ⟨hOV hz, hy⟩
      have hbd : b z = (z 3)⁻¹ • A + R z := by
        simp only [R, Real.rpow_neg_one, smul_sub, smul_smul, inv_mul_cancel₀ hy.ne', one_smul]
        abel
      simp only [systemOp, Fin.sum_univ_castSucc (n := 3), show (Fin.last 3 : Fin 4) = 3 from rfl,
        hs3, hsj, hbd, ContinuousLinearMap.id_apply, _root_.add_apply, _root_.smul_apply] at he
      simp only [poleSystem, ContinuousLinearMap.proj_apply]
      rw [← he]
      abel
    · refine (hint S hS (hSO.trans hOV)).congr_fun (fun w _ => ?_)
        (hS.measurableSet.inter isOpen_upperPart.measurableSet)
      simp only [ContinuousLinearMap.proj_apply]
      congr 2
      ring
  exact ⟨O, isOpen_interior, hzK rfl, isConormal_of_regularPole hpole hu
    (abs_lt.2 ⟨by linarith [hlam.1], by linarith [hlam.2]⟩) (by linarith)
    (fun j => isConormal_of_contDiffOn isOpen_interior (has j).contDiffOn)
    ((((isConormal_height hV).smul hV hR).mono
      (show (0 : ℝ) ≤ 1 + (η - 1) by linarith [hη.1])).mono_set hOV)⟩

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {𝒰 : Atlas P o} {c d : Fin 𝒰.size} {lam : ℝ}

omit [FiniteDimensional ℝ 𝔸] [FiniteDimensional ℝ V] in
/-- **The weighted norm after a change of charts.** -/
theorem integrableOn_weight_change {U : Coord → Blocks V}
    {Λ : Coord → Blocks V →L[ℝ] Blocks V}
    (hΛ : ContDiffOn ℝ ∞ Λ (𝒰.coreWindow d c ∩ closedUpperPart))
    (hU : ContDiffOn ℝ ∞ U (𝒰.overlap c d))
    (hint : ∀ K, IsCompact K → K ⊆ domain (𝒰.chart c) ∩ param (𝒰.chart c) ⁻¹' 𝒰.core c →
      IntegrableOn (fun z => z 3 ^ (-(2 * lam)) * ‖U z‖ ^ 2) (K ∩ upperPart))
    {K : Set Coord} (hK : IsCompact K) (hKV : K ⊆ 𝒰.coreWindow d c) :
    IntegrableOn (fun w => w 3 ^ (-(2 * lam)) * ‖Λ w (U (𝒰.change d c w))‖ ^ 2)
      (K ∩ upperPart) := by
  set T := 𝒰.change d c
  have hT := 𝒰.isBoundaryMap_change d c
  have hKc := hK.inter_right isClosed_closedUpperPart
  have hKV' : K ∩ closedUpperPart ⊆ 𝒰.coreWindow d c ∩ closedUpperPart :=
    inter_subset_inter_left _ hKV
  set s := K ∩ upperPart
  have hs : MeasurableSet s := hK.measurableSet.inter isOpen_upperPart.measurableSet
  have hso : s ⊆ 𝒰.overlap d c := by
    rw [← 𝒰.coreWindow_inter_upperPart]
    exact inter_subset_inter_left _ hKV
  have hsT : MapsTo T s (𝒰.overlap c d) := fun w hw => 𝒰.change_mem_overlap (hso hw)
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hΛ.continuousOn.mono hKV')
  obtain ⟨a, b, κ, ha, -, hκ, hr⟩ := 𝒰.exists_bound_ratio d c
  have hKc' : T '' (K ∩ closedUpperPart) ⊆
      domain (𝒰.chart c) ∩ param (𝒰.chart c) ⁻¹' 𝒰.core c := by
    rintro _ ⟨w, hw, rfl⟩
    have h := hT.mapsTo (hKV' hw)
    rw [𝒰.coreWindow_inter_closedUpperPart] at h
    exact ⟨h.1, h.2.1⟩
  have himg : T '' s ⊆ T '' (K ∩ closedUpperPart) ∩ upperPart := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨⟨w, ⟨hw.1, upperPart_subset hw.2⟩, rfl⟩, (hsT hw).1.2⟩
  have hd : ∀ w ∈ s, HasFDerivWithinAt T (fderiv ℝ T w) s w := fun w hw =>
    (((𝒰.contDiffOn_change d c).contDiffAt ((𝒰.isOpen_overlap d c).mem_nhds
      (hso hw))).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn T s := fun w hw w' hw' he => by
    rw [← 𝒰.change_change (hso hw), ← 𝒰.change_change (hso hw')]
    exact congrArg (𝒰.change c d) he
  have h1 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hd hinj _).1
    ((hint _ (hKc.image_of_continuousOn (hT.contDiffOn.continuousOn.mono hKV')) hKc').mono_set
      himg)
  refine Integrable.mono' (h1.const_mul (M ^ 2 * max (a ^ (2 * lam)) (b ^ (2 * lam)) / κ)) ?_
    ((ae_restrict_iff' hs).2 (ae_of_all _ fun w hw => ?_))
  · refine ((((continuous_apply (3 : Fin 4)).continuousOn.rpow_const fun w hw =>
      Or.inl hw.2.ne').mul ((ContinuousOn.clm_apply (hΛ.continuousOn.mono fun w hw =>
      hKV' ⟨hw.1, upperPart_subset hw.2⟩) (hU.continuousOn.comp
        ((𝒰.contDiffOn_change d c).continuousOn.mono hso) hsT)).norm.pow 2))).aestronglyMeasurable
          hs
  have hw3 : 0 < w 3 := hw.2
  have hT3 : 0 < T w 3 := (hsT hw).1.2
  obtain ⟨hrat, -, hdet⟩ := hr w (hso hw)
  have hdet' : κ ≤ |(fderiv ℝ T w).det| := by
    rw [det_fderiv_eq]; exact hdet.trans (le_abs_self _)
  have hpow : w 3 ^ (-(2 * lam)) = (T w 3 / w 3) ^ (2 * lam) * T w 3 ^ (-(2 * lam)) := by
    rw [Real.div_rpow hT3.le hw3.le, Real.rpow_neg hw3.le, Real.rpow_neg hT3.le]
    field_simp [(Real.rpow_pos_of_pos hT3 (2 * lam)).ne']
  have hΛw : ‖Λ w (U (T w))‖ ^ 2 ≤ M ^ 2 * ‖U (T w)‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hM w ⟨hw.1, upperPart_subset hw.2⟩) (norm_nonneg _))) 2
  have hm : (T w 3 / w 3) ^ (2 * lam) ≤ max (a ^ (2 * lam)) (b ^ (2 * lam)) :=
    rpow_le_max_of_mem_Icc ha hrat
  have hm0 : 0 ≤ max (a ^ (2 * lam)) (b ^ (2 * lam)) :=
    le_max_of_le_left (Real.rpow_nonneg ha.le _)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), smul_eq_mul, hpow]
  calc (T w 3 / w 3) ^ (2 * lam) * T w 3 ^ (-(2 * lam)) * ‖Λ w (U (T w))‖ ^ 2
      ≤ max (a ^ (2 * lam)) (b ^ (2 * lam)) * T w 3 ^ (-(2 * lam)) *
          (M ^ 2 * ‖U (T w)‖ ^ 2) := by gcongr
    _ = M ^ 2 * max (a ^ (2 * lam)) (b ^ (2 * lam)) / κ *
          (κ * (T w 3 ^ (-(2 * lam)) * ‖U (T w)‖ ^ 2)) := by field_simp
    _ ≤ _ := by gcongr

end KapustinWitten

end
