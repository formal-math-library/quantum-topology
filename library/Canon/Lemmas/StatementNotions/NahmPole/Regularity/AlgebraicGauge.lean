/-
The algebraic gauge on a window at a Nahm pole.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.CovariantSmallness
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.GaugeChange
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.GaugeMap
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.HeightTimes
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.Transform
import Canon.Lemmas.Gauge.NahmPole.ChartChange

/-!
# The algebraic gauge on a window

Near a boundary point of a window with the bounds `D_l Φ = O(y^(-|l|-1))` on the covariant
derivatives a smooth function of the deviation of `y Φ` from the triple is a gauge, tending to one
at `y = 0`, in which `∑ [tₐ, Φₐ] = 0`; in it the fields keep the boundary condition with a smaller
exponent and all their derivatives have the bounds of the scaling.

## Main definitions

* `KapustinWitten.StatementNotions.deviation`: the deviation of `y Φ` from the triple.

## Main results

* `KapustinWitten.StatementNotions.exists_fixedWindow_of_gaugeMap`: the gauge.
-/

open Set Filter Topology Metric
open scoped ContDiff Matrix

noncomputable section

namespace KapustinWitten.StatementNotions

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {t : Fin 3 → 𝔸}
  {ε : ℝ} {Ω : Set Coord} {e : Coord → Matrix (Fin 4) (Fin 4) ℝ} {A Φ : Coord → Fin 4 → 𝔸}

/-- The normal row of the inverse of a product coframe. -/
theorem coframe_inv_normal {z : Coord} (hdet : (e z).det ≠ 0)
    (hp : e z 3 3 = 1 ∧ ∀ a : Fin 3, e z a.castSucc 3 = 0 ∧ e z 3 a.castSucc = 0) (a : Fin 4) :
    (e z)⁻¹ 3 a = if a = 3 then 1 else 0 := by
  have h := congrFun₂ (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)) 3 a
  rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_castSucc] at h
  simp only [(hp.2 _).2, zero_mul, Finset.sum_const_zero, zero_add] at h
  rw [show (Fin.last 3 : Fin 4) = 3 from rfl, hp.1, one_mul] at h
  rw [h]
  simp [eq_comm]

/-- The pole in a product coframe. -/
theorem frameComp_poleForm {z : Coord} (hdet : (e z).det ≠ 0) (t : Fin 3 → 𝔸) (b : Fin 4) :
    frameComp e (poleForm t e) z b = (z 3)⁻¹ • (Fin.snoc t 0 : Fin 4 → 𝔸) b := by
  have h : ∀ a : Fin 3, ∑ μ, (e z)⁻¹ μ b * e z a.castSucc μ =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) a.castSucc b := fun a => by
    rw [← Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), Matrix.mul_apply]
    exact Finset.sum_congr rfl fun μ _ => mul_comm _ _
  simp only [frameComp, poleForm, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have h' : ∀ a : Fin 3, ∑ μ, ((e z)⁻¹ μ b * ((z 3)⁻¹ * e z a.castSucc μ)) • t a =
      ((z 3)⁻¹ * (1 : Matrix (Fin 4) (Fin 4) ℝ) a.castSucc b) • t a := fun a => by
    rw [← h a, Finset.mul_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun μ _ => by ring_nf
  simp only [h']
  induction b using Fin.lastCases with
  | last =>
    rw [Finset.sum_eq_zero fun a _ => by
      rw [Matrix.one_apply_ne (Fin.castSucc_lt_last a).ne, mul_zero, zero_smul], Fin.snoc_last,
      smul_zero]
  | cast b => simp [Matrix.one_apply]

/-- The covariant derivatives of `q = y Φ` in the frame. -/
theorem exists_bound_covIter_scaled {O : Set Coord} (hw : IsPoleWindow G t ε Ω e A Φ)
    (hO : IsSlab O) {K : Set Coord} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hOK : O ⊆ K)
    (hA : ∀ l b, ∀ K', IsCompact K' → K' ⊆ Ω → ∃ C, ∀ z ∈ K' ∩ upperPart,
      ‖covIter (fun z => (e z)⁻¹) (frameComp e A) l (fun w => frameComp e Φ w b) z‖ ≤
        C * z 3 ^ (-(l.length : ℝ) - 1))
    (hE : ∀ μ a, ContDiffOn ℝ ∞ (fun z => (e z)⁻¹ μ a) O)
    (hAf : ∀ a, ContDiffOn ℝ ∞ (fun z => frameComp e A z a) O) (l : List (Fin 4)) (b : Fin 4) :
    ∃ C, ∀ z ∈ O, ‖covIter (fun z => (e z)⁻¹) (frameComp e A) l
      (fun w => w 3 • frameComp e Φ w b) z‖ ≤ C * z 3 ^ (-(l.length : ℝ)) := by
  obtain ⟨C, hC⟩ := exists_bound_covIter_height hO.isOpen hE hAf hO.pos
    (ν := fun a => if a = 3 then 1 else 0)
    (fun z hz a => coframe_inv_normal (hw.det_pos z (hKΩ (hOK hz))).ne'
      (hw.product z (hKΩ (hOK hz))) a) l 1 (fun w => frameComp e Φ w b)
    (ContDiffOn.sum fun μ _ => (hE μ b).smul
      ((hw.higgs μ).mono fun z hz => ⟨hKΩ (hOK hz), hO.pos z hz⟩))
    fun l' => (hA l' b K hK hKΩ).imp fun C hC z hz => hC z ⟨hOK hz, hO.pos z hz⟩
  exact ⟨C, fun z hz => (hC z hz).trans_eq (by norm_num)⟩

/-- The deviation of `q = y Φ` from the triple. -/
theorem exists_norm_scaled_sub_le (hw : IsPoleWindow G t ε Ω e A Φ) {K : Set Coord}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) : ∃ C, ∀ z ∈ K ∩ upperPart, ∀ b,
      ‖z 3 • frameComp e Φ z b - (Fin.snoc t 0 : Fin 4 → 𝔸) b‖ ≤ C * z 3 ^ ε := by
  obtain ⟨C, hC⟩ := hw.bound K hK hKΩ
  have hei : ∀ μ b, ∃ M, ∀ z ∈ K, ‖(e z)⁻¹ μ b‖ ≤ M := fun μ b =>
    hK.exists_bound_of_continuousOn ((contDiffOn_inv_apply hw.coframe
      (fun z hz => (hw.det_pos z hz).ne') μ b).continuousOn.mono hKΩ)
  choose M hM using hei
  refine ⟨(∑ μ, ∑ b, |M μ b|) * |C|, fun z hz b => ?_⟩
  have hy : 0 < z 3 := hz.2
  have hdet := (hw.det_pos z (hKΩ hz.1)).ne'
  have heq : z 3 • frameComp e Φ z b - (Fin.snoc t 0 : Fin 4 → 𝔸) b =
      z 3 • ∑ μ, (e z)⁻¹ μ b • (Φ z μ - poleForm t e z μ) := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [show (Fin.snoc t 0 : Fin 4 → 𝔸) b = z 3 • frameComp e (poleForm t e) z b by
      rw [frameComp_poleForm hdet, smul_smul, mul_inv_cancel₀ hy.ne', one_smul]]
    rfl
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hy,
    show z 3 ^ ε = z 3 * z 3 ^ (ε - 1) by
      rw [← Real.rpow_one_add' hy.le (by linarith [hw.exponent])]; ring_nf,
    mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) hy.le
  rw [mul_assoc, Finset.sum_mul]
  refine Finset.sum_le_sum fun μ _ => (norm_smul_le _ _).trans ?_
  exact mul_le_mul (((hM μ b z hz.1).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun b => |M μ b|) (fun c _ => abs_nonneg _) (Finset.mem_univ b)))
    (((hC z hz μ).2).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hy.le _)))
    (norm_nonneg _) (Finset.sum_nonneg fun c _ => abs_nonneg _)

/-- The deviation of the components of `y Φ` along the boundary from the triple. -/
def deviation (t : Fin 3 → 𝔸) (e : Coord → Matrix (Fin 4) (Fin 4) ℝ) (Φ : Coord → Fin 4 → 𝔸)
    (z : Coord) (a : Fin 3) : 𝔸 :=
  z 3 • frameComp e Φ z a.castSucc - t a

/-- **The algebraic gauge.**  The derivatives of the deviation have a better bound than those of the
scaling. -/
theorem exists_fixedWindow_of_gaugeMap
    (htL : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hcurve : ∀ (γ : ℝ → 𝔸) (X : 𝔸), HasDerivAt γ X 0 → γ 0 = 1 → (∀ᶠ s in 𝓝 0, γ s ∈ G) →
      X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    {δ C₀ : ℝ} {km hm : (Fin 3 → 𝔸) → 𝔸} {U K₀ : Set (Fin 3 → 𝔸)}
    {R : (Fin 3 → 𝔸) → 𝔸 →L[ℝ] 𝔸} (hgm : IsGaugeMap G t δ C₀ km hm U K₀ R)
    (hw : IsPoleWindow G t ε Ω e A Φ)
    (hA : ∀ l b, ∀ K, IsCompact K → K ⊆ Ω → ∃ C, ∀ z ∈ K ∩ upperPart,
      ‖covIter (fun z => (e z)⁻¹) (frameComp e A) l (fun w => frameComp e Φ w b) z‖ ≤
        C * z 3 ^ (-(l.length : ℝ) - 1))
    {z₀ : Coord} (hz₀ : z₀ ∈ Ω) (hz0 : z₀ 3 = 0) :
    ∃ Ω', IsOpen Ω' ∧ z₀ ∈ Ω' ∧ Ω' ⊆ Ω ∧
      (∃ C, ∀ z ∈ Ω' ∩ upperPart, ∀ μ,
        ‖fderiv ℝ (deviation t e Φ) z (Pi.single μ 1)‖ ≤ C * z 3 ^ (min ε (1 / 2) / 2 - 1)) ∧
      IsFixedWindow G t (min ε (1 / 2) / 2) Ω' e
        (fun z μ => km (deviation t e Φ z) * A z μ * hm (deviation t e Φ z) +
          km (deviation t e Φ z) * fderiv ℝ (fun w => hm (deviation t e Φ w)) z (Pi.single μ 1))
        (fun z μ => km (deviation t e Φ z) * Φ z μ * hm (deviation t e Φ z)) := by
  obtain ⟨r₀, hr₀, hr₀Ω⟩ := nhds_basis_closedBall.mem_iff.1 (hw.isOpen.mem_nhds hz₀)
  have hK : IsCompact (closedBall z₀ r₀) := isCompact_closedBall _ _
  obtain ⟨C₁, hC₁⟩ := exists_norm_scaled_sub_le hw hK hr₀Ω
  obtain ⟨η, hη, hηδ⟩ : ∃ η > 0, ∀ y : ℝ, 0 < y → y < η → |C₁| * y ^ ε < δ := by
    have h : ContinuousAt (fun y : ℝ => |C₁| * y ^ ε) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const 0 ε (Or.inr hw.exponent.le))
    obtain ⟨η, hη, hηδ⟩ := Metric.eventually_nhds_iff.1
      (h.eventually_lt_const (show |C₁| * (0 : ℝ) ^ ε < δ by
        rw [Real.zero_rpow hw.exponent.ne', mul_zero]; exact hgm.pos))
    exact ⟨η, hη, fun y hy hy' => hηδ (by rwa [Real.dist_eq, sub_zero, abs_of_pos hy])⟩
  set r := min (r₀ / 3) (min η (1 / 3))
  have hr : 0 < r := lt_min (by positivity) (lt_min hη (by norm_num))
  have hrr₀ : 2 * r ≤ r₀ := by linarith [min_le_left (r₀ / 3) (min η (1 / 3))]
  set O : Set Coord := ball z₀ (2 * r) ∩ upperPart with hOdef
  set O' : Set Coord := ball z₀ r ∩ upperPart with hO'def
  have hOK : O ⊆ closedBall z₀ r₀ :=
    inter_subset_left.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall hrr₀))
  have hheight : ∀ {s : ℝ} {z : Coord}, z ∈ ball z₀ s → z 3 < s := fun {s z} hz => by
    have := (dist_le_pi_dist z z₀ 3).trans_lt hz
    rw [Real.dist_eq, hz0, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have hOs : IsSlab O := ⟨isOpen_ball.inter isOpen_upperPart, fun z hz => hz.2, fun z hz => by
    linarith [hheight hz.1, (min_le_right (r₀ / 3) (min η (1 / 3))).trans (min_le_right η (1 / 3))]⟩
  have hO'O : O' ⊆ O := inter_subset_inter_left _ (ball_subset_ball (by linarith))
  have hO's : IsSlab O' := ⟨isOpen_ball.inter isOpen_upperPart, fun z hz => hz.2,
    fun z hz => hOs.le_one z (hO'O hz)⟩
  have hseg : ∀ μ : Fin 4, ∀ z ∈ O', ∀ s ∈ Icc 0 (z 3), z + s • Pi.single μ 1 ∈ O := by
    intro μ z hz s hs
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm]
      have h1 : ‖z - z₀‖ < r := by rw [← dist_eq_norm]; exact hz.1
      calc ‖z + s • Pi.single μ 1 - z₀‖ ≤ ‖z - z₀‖ + ‖s • (Pi.single μ 1 : Coord)‖ := by
            rw [add_sub_right_comm]; exact norm_add_le _ _
        _ < 2 * r := by
            rw [norm_smul, Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_of_nonneg hs.1]
            linarith [hs.2, hheight hz.1]
    · show 0 < (z + s • (Pi.single μ 1 : Coord)) 3
      have hy : 0 < z 3 := hz.2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> nlinarith [hs.1]
  have hOΩ : O ⊆ Ω ∩ upperPart := fun z hz => ⟨hr₀Ω (hOK hz), hz.2⟩
  have hdet : ∀ z ∈ O, (e z).det ≠ 0 := fun z hz => (hw.det_pos z (hOΩ hz).1).ne'
  have heiΩ := contDiffOn_inv_apply hw.coframe (fun z hz => (hw.det_pos z hz).ne')
  have he : ∀ m a μ, IsHeightBounded m 0 O fun z => e z a μ := fun m a μ =>
    .of_contDiffOn hOs hw.isOpen hK hr₀Ω hOK (hw.coframe a μ)
  have hei : ∀ m a μ, IsHeightBounded m 0 O fun z => (e z)⁻¹ a μ := fun m a μ =>
    .of_contDiffOn hOs hw.isOpen hK hr₀Ω hOK (heiΩ a μ)
  obtain ⟨C₂, hC₂⟩ := hw.bound _ hK hr₀Ω
  set ε₀ := min ε (1 / 2)
  have hε₀ : 0 < ε₀ := lt_min hw.exponent (by norm_num)
  have hAb : ∀ μ, IsHeightBounded 0 (ε₀ - 1) O fun z => A z μ := fun μ =>
    (IsHeightBounded.of_norm_le ((hw.connection μ).mono hOΩ)
      fun z hz => (hC₂ z ⟨hOK hz, hz.2⟩ μ).1).mono hOs (by linarith [min_le_left ε (1 / 2)])
  set E₀ : Coord → Matrix (Fin 4) (Fin 4) ℝ := fun w => (e w)⁻¹
  set Af := frameComp e A
  have hE : ∀ μ a, ContDiffOn ℝ ∞ (fun z => E₀ z μ a) O := fun μ a => (hei 0 μ a).1
  have hAfs : ∀ a, ContDiffOn ℝ ∞ (fun z => Af z a) O := fun a =>
    ContDiffOn.sum fun μ _ => (hE μ a).smul ((hw.connection μ).mono hOΩ)
  set q : Fin 4 → Coord → 𝔸 := fun b z => z 3 • frameComp e Φ z b with hqdef
  have hqs : ∀ b, ContDiffOn ℝ ∞ (q b) O := fun b =>
    ((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn).smul
      (ContDiffOn.sum fun μ _ => (hE μ b).smul ((hw.higgs μ).mono hOΩ))
  have hqb := exists_bound_covIter_scaled hw hOs hK hr₀Ω hOK hA hE hAfs
  have hsmall : ∀ a b, ∃ C, ∀ z ∈ O', ‖covDeriv E₀ Af a (q b) z‖ ≤ C * z 3 ^ (ε₀ / 2 - 1) :=
    fun a b => exists_norm_covDeriv_le hOs hO'O hseg he hdet hei hε₀
      ((min_le_right _ _).trans (by norm_num)) hAb (hqs b) (fun l => hqb l b)
      ⟨max C₁ 0, fun z hz => (hC₁ z ⟨hOK hz, hz.2⟩ b).trans (mul_le_mul (le_max_left _ _)
        (Real.rpow_le_rpow_of_exponent_ge hz.2 (hOs.le_one z hz) (min_le_left _ _))
        (Real.rpow_nonneg (le_of_lt hz.2) _) (le_max_right _ _))⟩ a
  -- the gauge
  set L := Submodule.span ℝ (Gauge.lieAlgebra G)
  set ψ : Coord → Fin 3 → 𝔸 := deviation t e Φ
  have hψt : ∀ z a, t a + ψ z a = q a.castSucc z := fun z a => add_sub_cancel _ _
  have hψn : ∀ z ∈ O', ‖ψ z‖ ≤ |C₁| * z 3 ^ ε := fun z hz =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (le_of_lt hz.2) _))).2
      fun a => by
        have h := (hC₁ z ⟨hOK (hO'O hz), hz.2⟩ a.castSucc).trans
          (mul_le_mul_of_nonneg_right (le_abs_self C₁) (Real.rpow_nonneg (le_of_lt hz.2) _))
        simpa [ψ, deviation, hqdef] using h
  have hψball : MapsTo ψ O' (ball 0 δ) := fun z hz => mem_ball_zero_iff.2 ((hψn z hz).trans_lt
    (hηδ _ hz.2 ((hheight hz.1).trans_le ((min_le_right _ _).trans (min_le_left _ _)))))
  have hqL : ∀ z ∈ O, ∀ b, q b z ∈ L := fun z hz b =>
    L.smul_mem _ (L.sum_mem fun μ _ => L.smul_mem _ (hw.mem z (hOΩ hz) μ).2)
  have hψL : ∀ z ∈ O', ∀ a, ψ z a ∈ L := fun z hz a =>
    sub_mem (hqL z (hO'O hz) _) (htL a)
  set k : Coord → 𝔸 := fun z => km (ψ z)
  set h : Coord → 𝔸 := fun z => hm (ψ z)
  have hψs : ContDiffOn ℝ ∞ ψ O' :=
    contDiffOn_pi.2 fun a => ((hqs a.castSucc).mono hO'O).sub contDiffOn_const
  have hks : ContDiffOn ℝ ∞ k O' := hgm.smooth.1.comp hψs hψball
  have hhs : ContDiffOn ℝ ∞ h O' := hgm.smooth.2.comp hψs hψball
  have hspec := fun z hz => hgm.spec (ψ z) (hψball hz) (hψL z hz)
  have hinv : ∀ z ∈ O', h z * k z = 1 ∧ k z * h z = 1 := fun z hz => (hspec z hz).1.2.2
  have hθ : ∀ z ∈ O', ∀ v : Coord, k z * fderiv ℝ h z v ∈ L := fun z hz v => by
    have hl : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    refine hcurve (fun s => k z * h (z + s • v)) _ (((((hhs.contDiffAt
      (hO's.isOpen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
        (0 : ℝ) hl (by simp))).const_mul (k z)) (by simp [(hinv z hz).2]) ?_
    filter_upwards [hl.continuousAt.preimage_mem_nhds
      (show O' ∈ 𝓝 (z + (0 : ℝ) • v) by simpa using hO's.isOpen.mem_nhds hz)] with s hs
    exact G.mul_mem (hspec z hz).1.1 (hspec _ hs).1.2.1
  set A' : Coord → Fin 4 → 𝔸 := fun z μ =>
    k z * A z μ * h z + k z * fderiv ℝ h z (Pi.single μ 1) with hA'def
  set Φ' : Coord → Fin 4 → 𝔸 := fun z μ => k z * Φ z μ * h z with hΦ'def
  set Af' := frameComp e A' with hAf'def
  have hAf' : ∀ z ∈ O', ∀ a, Af' z a = k z * Af z a * h z + k z * frameDeriv E₀ a h z := by
    intro z _ a
    have hv : (frameVec E₀ a z) = ∑ μ, (e z)⁻¹ μ a • (Pi.single μ 1 : Coord) := by
      funext ν
      simp [frameVec, E₀, Pi.single_apply]
    simp only [hAf'def, hA'def, Af, frameComp, frameDeriv, hv, map_sum, map_smul, Finset.mul_sum,
      Finset.sum_mul, smul_add, Finset.sum_add_distrib, mul_smul_comm, smul_mul_assoc]
  have hA's : ∀ μ, ContDiffOn ℝ ∞ (fun z => A' z μ) O' := fun μ =>
    ((hks.mul ((hw.connection μ).mono (hO'O.trans hOΩ))).mul hhs).add
      (hks.mul ((hhs.fderiv_of_isOpen hO's.isOpen le_rfl).clm_apply contDiffOn_const))
  have hΦ's : ∀ μ, ContDiffOn ℝ ∞ (fun z => Φ' z μ) O' := fun μ =>
    (hks.mul ((hw.higgs μ).mono (hO'O.trans hOΩ))).mul hhs
  have hE' : ∀ μ a, ContDiffOn ℝ ∞ (fun z => E₀ z μ a) O' := fun μ a => (hE μ a).mono hO'O
  have hAf's : ∀ a, ContDiffOn ℝ ∞ (fun z => Af' z a) O' := fun a =>
    ContDiffOn.sum fun μ _ => (hE' μ a).smul (hA's μ)
  set q' : Fin 4 → Coord → 𝔸 := fun b z => k z * q b z * h z with hq'def
  have hq's : ∀ b, ContDiffOn ℝ ∞ (q' b) O' := fun b =>
    (hks.mul ((hqs b).mono hO'O)).mul hhs
  have hcov := fun l b => covIter_regauge hO's.isOpen hks hhs hinv hE'
    (fun a => (hAfs a).mono hO'O) hAf' ((hqs b).mono hO'O) l
  have hconst : ∀ z ∈ O', ∑ a : Fin 3, bracketCLM (t a) (q' a.castSucc z) = 0 := fun z hz => by
    have h := (hspec z hz).2.2.2.1
    simp only [hψt] at h
    simpa [hq'def] using h
  have hq'K : ∀ z ∈ O', (fun b : Fin 3 => q' b.castSucc z) ∈ K₀ := fun z hz => by
    have h := (hspec z hz).2.2.2.2
    simpa only [hψt] using h
  have hA'L : ∀ z ∈ O', ∀ μ, A' z μ ∈ L := fun z hz μ =>
    add_mem ((hspec z hz).2.1 _ (hw.mem z (hOΩ (hO'O hz)) μ).1) (hθ z hz _)
  have hAeq : ∀ z ∈ O', ∀ a, Af' z a = R (fun b : Fin 3 => q' b.castSucc z)
      (∑ b : Fin 3, bracketCLM (t b) (covDeriv E₀ Af' a (q' b.castSucc) z)) := by
    intro z hz a
    have hd : ∑ b : Fin 3, bracketCLM (t b) (frameDeriv E₀ a (q' b.castSucc) z) = 0 := by
      have h1 : HasFDerivAt (fun w => ∑ b : Fin 3, bracketCLM (t b) (q' b.castSucc w))
          (∑ b : Fin 3, (bracketCLM (t b)).comp (fderiv ℝ (q' b.castSucc) z)) z :=
        HasFDerivAt.fun_sum fun b _ => (bracketCLM (t b)).hasFDerivAt.comp z
          (((hq's b.castSucc).contDiffAt (hO's.isOpen.mem_nhds hz)).differentiableAt
            (by simp)).hasFDerivAt
      have h2 := h1.congr_of_eventuallyEq (eventually_of_mem (hO's.isOpen.mem_nhds hz)
        fun w hw => (hconst w hw).symm : (fun _ => (0 : 𝔸)) =ᶠ[𝓝 z] _)
      simpa [frameDeriv] using
        DFunLike.congr_fun (h2.unique (hasFDerivAt_const 0 z)) (frameVec E₀ a z)
    have hT : ∑ b : Fin 3, bracketCLM (t b) (covDeriv E₀ Af' a (q' b.castSucc) z) =
        sliceOperator t (fun b : Fin 3 => q' b.castSucc z) (Af' z a) := by
      simp only [covDeriv, map_add, Finset.sum_add_distrib]
      rw [hd, zero_add, sliceOperator_apply]
      simp only [bracketCLM_apply]
    have hm : Af' z a ∈ L := L.sum_mem fun μ _ => L.smul_mem _ (hA'L z hz μ)
    rw [hT, hgm.leftInverse _ (hq'K z hz) _ hm]
  obtain ⟨CR, hCR⟩ := hgm.isCompact.exists_bound_of_continuousOn
    (hgm.smoothInverse.continuousOn.mono hgm.subset)
  have hC₀ : ∀ z ∈ O', ‖k z - 1‖ ≤ |C₀| * δ ∧ ‖h z - 1‖ ≤ |C₀| * δ := fun z hz => by
    have h1 : C₀ * ‖ψ z‖ ≤ |C₀| * δ := mul_le_mul (le_abs_self _)
      (mem_ball_zero_iff.1 (hψball hz)).le (norm_nonneg _) (abs_nonneg _)
    exact ⟨(hspec z hz).2.2.1.1.trans h1, (hspec z hz).2.2.1.2.trans h1⟩
  set N := ‖(1 : 𝔸)‖ + |C₀| * δ
  have hN0 : 0 ≤ N := add_nonneg (norm_nonneg _) (mul_nonneg (abs_nonneg _) hgm.pos.le)
  have hN : ∀ z ∈ O', ‖k z‖ ≤ N ∧ ‖h z‖ ≤ N := fun z hz => by
    refine ⟨?_, ?_⟩
    · calc ‖k z‖ = ‖1 + (k z - 1)‖ := by rw [add_sub_cancel]
        _ ≤ N := (norm_add_le _ _).trans (add_le_add le_rfl (hC₀ z hz).1)
    · calc ‖h z‖ = ‖1 + (h z - 1)‖ := by rw [add_sub_cancel]
        _ ≤ N := (norm_add_le _ _).trans (add_le_add le_rfl (hC₀ z hz).2)
  have hsand : ∀ z ∈ O', ∀ X, ‖k z * X * h z‖ ≤ N * N * ‖X‖ := fun z hz X =>
    (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hN z hz).1 (norm_nonneg _))) (hN z hz).2 (norm_nonneg _)
        (mul_nonneg hN0 (norm_nonneg _))).trans_eq (by ring))
  -- all derivatives
  have hboot := isHeightBounded_of_covIter hO's (e := e)
    (fun m a μ => IsHeightBounded.of_contDiffOn hO's hw.isOpen hK hr₀Ω (hO'O.trans hOK)
      (hw.coframe a μ)) (fun z hz => hdet z (hO'O hz)) hE' hAf's hq's
    (fun l b => (hqb l b).elim fun C hC => ⟨N * N * C, fun z hz => by
      rw [hcov l b hz, mul_assoc (N * N)]
      exact (hsand z hz _).trans (mul_le_mul_of_nonneg_left (hC z (hO'O hz)) (by positivity))⟩)
    hgm.isOpen hgm.isCompact hgm.subset hgm.smoothInverse hq'K hAeq
  set ε' := ε₀ / 2
  have hε' : ε' ≤ ε := (half_le_self hε₀.le).trans (min_le_left _ _)
  choose Cs hCs using hsmall
  have hA'bound : ∀ z ∈ O', ∀ a, ‖Af' z a‖ ≤
      CR * (∑ b : Fin 3, ‖bracketCLM (t b)‖ * (N * N * |Cs a b.castSucc|)) * z 3 ^ (ε' - 1) := by
    intro z hz a
    rw [hAeq z hz a, mul_assoc, Finset.sum_mul]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hCR _ (hq'K z hz))
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)) (norm_nonneg _)
      ((norm_nonneg _).trans (hCR _ (hq'K z hz))))
    rw [mul_assoc]
    refine ((bracketCLM (t b)).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [show covDeriv E₀ Af' a (q' b.castSucc) z =
      covIter E₀ Af' [a] (q' b.castSucc) z from rfl, hcov [a] b.castSucc hz, mul_assoc]
    exact (hsand z hz _).trans (mul_le_mul_of_nonneg_left ((hCs a b.castSucc z hz).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (le_of_lt hz.2) _)))
        (by positivity))
  set CA := ∑ a, |CR * (∑ b : Fin 3, ‖bracketCLM (t b)‖ * (N * N * |Cs a b.castSucc|))| with hCA
  have hbd : ∀ a μ, ∃ M, ∀ z ∈ closedBall z₀ r₀, ‖e z a μ‖ ≤ M := fun a μ =>
    hK.exists_bound_of_continuousOn ((hw.coframe a μ).continuousOn.mono hr₀Ω)
  choose M hM using hbd
  set M' := ∑ a, ∑ μ, |M a μ| with hM'
  have hM'le : ∀ z ∈ O', ∀ a μ, |e z a μ| ≤ M' := fun z hz a μ =>
    ((hM a μ z (hOK (hO'O hz))).trans (le_abs_self _)).trans ((Finset.single_le_sum
      (f := fun μ => |M a μ|) (fun c _ => abs_nonneg _) (Finset.mem_univ μ)).trans
        (Finset.single_le_sum (f := fun a => ∑ μ, |M a μ|)
          (fun c _ => Finset.sum_nonneg fun d _ => abs_nonneg _) (Finset.mem_univ a)))
  have hA'n : ∀ z ∈ O', ∀ μ, ‖A' z μ‖ ≤ 4 * (M' * CA) * z 3 ^ (ε' - 1) := fun z hz μ => by
    rw [← sum_coframe_frameComp (hdet z (hO'O hz)) A' μ]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
      (M' * CA * z 3 ^ (ε' - 1)) fun a _ => ?_).trans_eq (by simp; ring))
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul (hM'le z hz a μ) ((hA'bound z hz a).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (Finset.single_le_sum (f := fun a =>
        |CR * (∑ b : Fin 3, ‖bracketCLM (t b)‖ * (N * N * |Cs a b.castSucc|))|)
          (fun c _ => abs_nonneg _) (Finset.mem_univ a)))
        (Real.rpow_nonneg (le_of_lt hz.2) _))) (norm_nonneg _) (Finset.sum_nonneg fun c _ =>
          Finset.sum_nonneg fun d _ => abs_nonneg _)
  set T := ∑ a : Fin 3, ‖t a‖ with hT
  have hΦ'n : ∀ z ∈ O', ∀ μ, ‖Φ' z μ - poleForm t e z μ‖ ≤
      (N * N * |C₂| + (N + 1) * (|C₀| * |C₁|) * (M' * T)) * z 3 ^ (ε' - 1) := fun z hz μ => by
    have hy : 0 < z 3 := hz.2
    have hyε : z 3 ^ (ε - 1) ≤ z 3 ^ (ε' - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hy (hO's.le_one z hz) (by linarith)
    set p := poleForm t e z μ
    have hp : ‖p‖ ≤ M' * T * (z 3)⁻¹ := by
      refine (norm_smul_le _ _).trans ?_
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hy), mul_comm, hT, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
        (norm_smul_le _ _).trans ?_)) (inv_pos.2 hy).le
      exact mul_le_mul_of_nonneg_right (hM'le z hz _ μ) (norm_nonneg _)
    have hb1 : ‖k z * (Φ z μ - p) * h z‖ ≤ N * N * |C₂| * z 3 ^ (ε' - 1) := by
      rw [mul_assoc (N * N)]
      exact (hsand z hz _).trans (mul_le_mul_of_nonneg_left (((hC₂ z ⟨hOK (hO'O hz), hy⟩ μ).2.trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hy.le _))).trans
          (mul_le_mul_of_nonneg_left hyε (abs_nonneg _))) (by positivity))
    have hψ1 : ∀ u, u ≤ C₀ * ‖ψ z‖ → u ≤ |C₀| * |C₁| * z 3 ^ ε := fun u hu => hu.trans
      ((mul_le_mul (le_abs_self C₀) (hψn z hz) (norm_nonneg _) (abs_nonneg _)).trans_eq (by ring))
    have hk1 := hψ1 _ (hspec z hz).2.2.1.1
    have hh1 := hψ1 _ (hspec z hz).2.2.1.2
    have hMT : 0 ≤ M' * T * (z 3)⁻¹ := (norm_nonneg p).trans hp
    have hu0 : 0 ≤ |C₀| * |C₁| * z 3 ^ ε := by positivity
    have hb2 : ‖k z * p * h z - p‖ ≤ (N + 1) * (|C₀| * |C₁|) * (M' * T) * z 3 ^ (ε' - 1) := by
      rw [show k z * p * h z - p = k z * p * (h z - 1) + (k z - 1) * p by
        simp only [mul_sub, sub_mul, mul_one, one_mul]; abel]
      refine ((norm_add_le _ _).trans (add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul (hN z hz).1 hp (norm_nonneg _) hN0)) hh1
            (norm_nonneg _) (mul_nonneg hN0 hMT)))
        ((norm_mul_le _ _).trans (mul_le_mul hk1 hp (norm_nonneg _) hu0)))).trans ?_
      calc N * (M' * T * (z 3)⁻¹) * (|C₀| * |C₁| * z 3 ^ ε) +
            |C₀| * |C₁| * z 3 ^ ε * (M' * T * (z 3)⁻¹)
          = (N + 1) * (|C₀| * |C₁|) * (M' * T) * z 3 ^ (ε - 1) := by
            rw [Real.rpow_sub_one hy.ne']; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hyε (by
            have : 0 ≤ M' := Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ => abs_nonneg _
            positivity)
    rw [show Φ' z μ - p = k z * (Φ z μ - p) * h z + (k z * p * h z - p) by
      simp only [hΦ'def, mul_sub, sub_mul]; abel, add_mul]
    exact (norm_add_le _ _).trans (add_le_add hb1 hb2)
  have hscaled : ∀ {f : Coord → 𝔸}, (∀ m, IsHeightBounded m (-1) O' f) →
      IsScaled (-1) (ball z₀ r) f := fun {f} hf => by
    refine ⟨(hf 0).1, fun l K _ hKr => ?_⟩
    obtain ⟨C, hC⟩ := (hf (0 + l.length)).2 (0 + l.length) le_rfl
    refine ⟨C, fun z hz => ?_⟩
    have hzO : z ∈ O' := ⟨hKr hz.1, hz.2⟩
    simpa using ((norm_partialDeriv_le hO's.isOpen (hf 0).1 l 0).2 z hzO).trans (hC z hzO)
  have heO' : ∀ m a μ, IsHeightBounded m 0 O' fun z => e z a μ := fun m a μ =>
    .of_contDiffOn hO's hw.isOpen hK hr₀Ω (hO'O.trans hOK) (hw.coframe a μ)
  have hframeΦ : ∀ z ∈ O', ∀ b, frameComp e Φ' z b = (z 3)⁻¹ • q' b z := fun z hz b => by
    simp only [hq'def, hqdef, mul_smul_comm, smul_mul_assoc, smul_smul,
      inv_mul_cancel₀ (ne_of_gt (show 0 < z 3 from hz.2)), one_smul, frameComp, hΦ'def,
      Finset.mul_sum, Finset.sum_mul]
  -- the derivatives of the deviation
  have hder : ∀ a μ, ∃ C, ∀ z ∈ O',
      ‖fderiv ℝ (q a) z (Pi.single μ 1)‖ ≤ C * z 3 ^ (ε' - 1) := fun a μ => by
    have hq0 : IsHeightBounded 0 0 O (q a) :=
      (hqb [] a).elim fun C hC => .of_norm_le (hqs a) fun z hz => by simpa [covIter] using hC z hz
    obtain ⟨C₃, hC₃⟩ := (((hAb μ).bilinear hOs bracketCLM hq0).mono hOs
      (show ε₀ / 2 - 1 ≤ ε₀ - 1 + 0 by linarith)).exists_norm_le
    refine ⟨∑ b, M' * Cs b a + C₃, fun z hz => ?_⟩
    rw [fderiv_eq_sum_covDeriv (hdet z (hO'O hz)) Af (q a) μ]
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [show ∑ b, e z b μ • bracketCLM (Af z b) (q a z) = bracketCLM (A z μ) (q a z) by
      rw [← sum_coframe_frameComp (hdet z (hO'O hz)) A μ]
      simp [map_sum, Af], add_mul, Finset.sum_mul]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun b _ => ?_)) (hC₃ z (hO'O hz)))
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul (hM'le z hz b μ) (hCs b a z hz) (norm_nonneg _)
      ((abs_nonneg _).trans (hM'le z hz b μ))
  choose Cd hCd using hder
  refine ⟨ball z₀ r, isOpen_ball, mem_ball_self hr,
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hr₀Ω,
    ⟨∑ a : Fin 3, ∑ μ, |Cd a.castSucc μ|, fun z hz μ => ?_⟩,
    ⟨⟨by positivity, isOpen_ball, ?_, ?_, ?_, ?_, hA's, hΦ's, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩⟩
  · have hd : HasFDerivAt ψ (ContinuousLinearMap.pi fun a : Fin 3 => fderiv ℝ (q a.castSucc) z) z :=
      hasFDerivAt_pi.2 fun a => ((((hqs a.castSucc).contDiffAt
        (hOs.isOpen.mem_nhds (hO'O hz))).differentiableAt (by simp)).hasFDerivAt).sub_const (t a)
    rw [hd.fderiv]
    have hy : 0 ≤ z 3 ^ (ε' - 1) := Real.rpow_nonneg (le_of_lt hz.2) _
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun μ _ => abs_nonneg _) hy)).2 fun a => (hCd a.castSucc μ z hz).trans
        (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) hy)
    exact (Finset.single_le_sum (f := fun μ => |Cd a.castSucc μ|) (fun c _ => abs_nonneg _)
      (Finset.mem_univ μ)).trans (Finset.single_le_sum
        (f := fun a : Fin 3 => ∑ μ, |Cd a.castSucc μ|)
        (fun c _ => Finset.sum_nonneg fun d _ => abs_nonneg _) (Finset.mem_univ a))
  all_goals have hsub : ball z₀ r ⊆ Ω :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hr₀Ω
  · exact fun a μ => (hw.coframe a μ).mono hsub
  · exact fun z hz => hw.det_pos z (hsub hz)
  · exact fun z hz => hw.product z (hsub hz)
  · exact fun z hz z' hz' => hw.tangential z (hsub hz) z' (hsub hz')
  · exact fun z hz μ => ⟨hA'L z hz μ, (hspec z hz).2.1 _ (hw.mem z (hOΩ (hO'O hz)) μ).2⟩
  · intro z hz
    have hc : divCoeff (fun w => (e w)ᵀ * e w) (ball z₀ r) z =
        divCoeff (fun w => (e w)ᵀ * e w) Ω z := by
      funext ν
      simp only [divCoeff, fderivWithin_of_isOpen isOpen_ball hz.1,
        fderivWithin_of_isOpen hw.isOpen (hsub hz.1)]
    rw [hc]
    exact jetEquations_gauge hO's.isOpen hhs hks (fun w hw => (hinv w hw).1)
      (fun w hw => (hinv w hw).2) (fun μ => (hw.connection μ).mono (hO'O.trans hOΩ))
      (fun μ => (hw.higgs μ).mono (hO'O.trans hOΩ)) (fun w _ μ => rfl) (fun w _ μ => rfl) hz
      (hw.equations z (hOΩ (hO'O hz)))
  · intro K _ hKr
    refine ⟨max (4 * (M' * CA)) (N * N * |C₂| + (N + 1) * (|C₀| * |C₁|) * (M' * T)),
      fun z hz μ => ?_⟩
    have hzO : z ∈ O' := ⟨hKr hz.1, hz.2⟩
    exact ⟨(hA'n z hzO μ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (le_of_lt hz.2) _)),
      (hΦ'n z hzO μ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (le_of_lt hz.2) _))⟩
  · intro z hz
    simp only [hframeΦ z hz, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← Finset.smul_sum]
    have h0 := hconst z hz
    simp only [bracketCLM_apply] at h0
    rw [h0, smul_zero]
  · intro μ
    refine hscaled fun m => (IsHeightBounded.sum hO's Finset.univ fun a _ => ?_).congr
      fun z hz => sum_coframe_frameComp (hdet z (hO'O hz)) A' μ
    have h1 := (heO' m a μ).bilinear hO's (ContinuousLinearMap.lsmul ℝ ℝ) ((hboot m).1 a)
    rwa [zero_add] at h1
  · intro μ
    refine hscaled fun m => (IsHeightBounded.sum hO's Finset.univ fun b _ => ?_).congr
      fun z hz => (Finset.sum_congr rfl fun b _ => by rw [hframeΦ z hz b]).trans
        (sum_coframe_frameComp (hdet z (hO'O hz)) Φ' μ)
    have h1 := (isHeightBounded_inv_height hO's m).bilinear hO's (ContinuousLinearMap.lsmul ℝ ℝ)
      (((hboot m).2 [] b).mono hO's (s' := 0) (by simp))
    rw [add_zero] at h1
    have h2 := (heO' m b μ).bilinear hO's (ContinuousLinearMap.lsmul ℝ ℝ) h1
    rwa [zero_add] at h2

end KapustinWitten.StatementNotions

end
