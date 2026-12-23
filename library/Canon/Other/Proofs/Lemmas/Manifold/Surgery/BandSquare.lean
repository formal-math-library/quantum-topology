import Canon.Other.Proofs.Lemmas.Topology.BandWinding
import Canon.Other.Proofs.Manifold.Surgery.KirbyMove
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The square of a band

The middle square of a chart, vertically pushed a little, misses itself and misses every curve
that enters it along a side of the band.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon

/-- The square `[-2, 2]² × {0}` in which the band lies. -/
def bandSquare : Set (EuclideanSpace ℝ (Fin 3)) := bandCube ∩ {q | q 2 = 0}

/-- The nearest point of the band square. -/
def clampSquare (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[max (-2) (min 2 (q 0)), max (-2) (min 2 (q 1)), 0]

lemma continuous_clampSquare : Continuous clampSquare := by
  unfold clampSquare
  fun_prop

lemma clampSquare_mem (q : EuclideanSpace ℝ (Fin 3)) : clampSquare q ∈ bandSquare := by
  refine ⟨fun i => ?_, by simp [clampSquare]⟩
  fin_cases i <;> simp [clampSquare, abs_le]

lemma clampSquare_of_mem {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ bandSquare) :
    clampSquare q = q := by
  have h0 := abs_le.1 (hq.1 0)
  have h1 := abs_le.1 (hq.1 1)
  ext i
  fin_cases i <;> simp [clampSquare, h0.1, h0.2, h1.1, h1.2, show q 2 = 0 from hq.2]

lemma isCompact_bandSquare : IsCompact bandSquare := by
  refine Metric.isCompact_of_isClosed_isBounded (IsClosed.inter ?_ ?_) ?_
  · simp only [bandCube, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  · exact isClosed_eq (by fun_prop) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 4)).subset
      fun q hq => ?_
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_le_left
      (by norm_num), Fin.sum_univ_three]
    have h := fun i => sq_le_sq' (abs_le.1 (hq.1 i)).1 (abs_le.1 (hq.1 i)).2
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [h 0, h 1, h 2]

/-- A function of positive period without double points within a period has no real values. -/
lemma IsSimpleLoop.false_of_real {f : ℝ → ℝ} (hf : IsSimpleLoop f) : False := by
  have hne : f 0 ≠ f (1 / 2) := fun h => by
    obtain ⟨k, hk⟩ := hf.eq_imp _ _ h
    rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      linarith
    · simp [hk0] at hk
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      linarith
  set m := (f 0 + f (1 / 2)) / 2 with hm
  have h1 : f 1 = f 0 := by simpa using hf.periodic 0
  obtain ⟨x, hx, ex⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1 / 2)
    hf.continuous.continuousOn (show m ∈ uIcc (f 0) (f (1 / 2)) by
      rw [mem_uIcc]; rcases le_total (f 0) (f (1 / 2)) with h | h
      · left; constructor <;> linarith [hm]
      · right; constructor <;> linarith [hm])
  obtain ⟨y, hy, ey⟩ := intermediate_value_uIcc (a := (1 / 2 : ℝ)) (b := 1)
    hf.continuous.continuousOn (show m ∈ uIcc (f (1 / 2)) (f 1) by
      rw [mem_uIcc, h1]; rcases le_total (f 0) (f (1 / 2)) with h | h
      · right; constructor <;> linarith [hm]
      · left; constructor <;> linarith [hm])
  rw [uIcc_of_le (by norm_num)] at hx hy
  obtain ⟨k, hk⟩ := hf.eq_imp x y (ex.trans ey.symm)
  have hk0 : (-1 : ℝ) < k := by linarith [hx.2, hy.1]
  have hk2 : (k : ℝ) ≤ 1 := by linarith [hx.1, hy.2]
  have hk0' : -1 < k := by exact_mod_cast hk0
  have hk2' : k ≤ 1 := by exact_mod_cast hk2
  have hx2 : x ≠ 1 / 2 := fun e => hne (by
    rw [e] at ex; simp only [m] at ex; linarith)
  have hx0 : x ≠ 0 := fun e => hne (by
    rw [e] at ex; simp only [m] at ex; linarith)
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact hx2 (le_antisymm hx.2 (by simpa [hk] using hy.1))
  · push_cast at hk
    exact hx0 (le_antisymm (by linarith [hy.2]) hx.1)

/-- A chart around a band: a smooth map of space, injective and with injective derivative. -/
structure IsBandChart (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ContDiff ℝ ∞ φ
  injective : φ.Injective
  deriv_injective : ∀ q, Function.Injective (fderiv ℝ φ q)

namespace IsBandChart

variable {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hφ : IsBandChart φ)

include hφ

lemma exists_strictFDeriv (q : EuclideanSpace ℝ (Fin 3)) :
    ∃ A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasStrictFDerivAt φ (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) q ∧
      (∀ v, A v = fderiv ℝ φ q v) ∧
      HasStrictFDerivAt (Function.invFun φ)
        (A.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (φ q) := by
  let A := (LinearEquiv.ofInjectiveEndo (fderiv ℝ φ q).toLinearMap
    (hφ.deriv_injective q)).toContinuousLinearEquiv
  have hA : ∀ v, A v = fderiv ℝ φ q v := fun v => rfl
  have h : HasStrictFDerivAt φ
      (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) q :=
    (hφ.smooth.contDiffAt.hasStrictFDerivAt (by simp)).congr_fderiv
      (ContinuousLinearMap.ext fun v => (hA v).symm)
  exact ⟨A, h, hA, h.to_local_left_inverse
    (Eventually.of_forall (Function.leftInverse_invFun hφ.injective))⟩

lemma continuous_invFun (q : EuclideanSpace ℝ (Fin 3)) :
    ContinuousAt (Function.invFun φ) (φ q) :=
  let ⟨_, _, _, h⟩ := hφ.exists_strictFDeriv q
  h.continuousAt

/-- The vertical unit field on the image of the chart. -/
def vertical (_ : IsBandChart φ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ‖fderiv ℝ φ q (EuclideanSpace.single 2 1)‖⁻¹ • fderiv ℝ φ q (EuclideanSpace.single 2 1)

lemma vertical_ne (q : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ φ q (EuclideanSpace.single 2 1) ≠ 0 := fun h => by
  have := hφ.deriv_injective q (h.trans (map_zero _).symm)
  simp at this

lemma continuous_vertical : Continuous hφ.vertical := by
  have h : Continuous fun q => fderiv ℝ φ q (EuclideanSpace.single 2 1) :=
    (hφ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  exact (h.norm.inv₀ fun q => norm_ne_zero_iff.2 (hφ.vertical_ne q)).smul h

lemma isClosed_image : IsClosed (φ '' bandSquare) :=
  (isCompact_bandSquare.image hφ.smooth.continuous).isClosed

/-- Near a point of the chart a step along a nearly vertical vector changes the height more than
the other coordinates. -/
lemma eventually_step (q₀ : EuclideanSpace ℝ (Fin 3)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3) in
      𝓝 (φ q₀, 0, hφ.vertical q₀),
      ∀ i, |Function.invFun φ (p.1 + p.2.1 • p.2.2) i - Function.invFun φ p.1 i -
        p.2.1 * (if i = 2 then ‖fderiv ℝ φ q₀ (EuclideanSpace.single 2 1)‖⁻¹ else 0)| ≤
        ε * |p.2.1| := by
  obtain ⟨A, -, hA, h⟩ := hφ.exists_strictFDeriv q₀
  set w₀ := hφ.vertical q₀ with hw₀
  have hsymm : A.symm w₀ = ‖fderiv ℝ φ q₀ (EuclideanSpace.single 2 1)‖⁻¹ •
      EuclideanSpace.single 2 1 := by
    apply A.injective
    rw [A.apply_symm_apply, map_smul, hA, hw₀]
    rfl
  set c := ‖(A.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))‖ with hc
  have hc0 : 0 ≤ c := norm_nonneg _
  set η := ε / (2 * (c + ‖w₀‖ + 2)) with hη
  have hη0 : 0 < η := by positivity
  have hlo := (h.isLittleO.def hη0)
  have hpair : Tendsto (fun p : EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3) =>
      (p.1 + p.2.1 • p.2.2, p.1)) (𝓝 (φ q₀, 0, w₀)) (𝓝 (φ q₀, φ q₀)) := by
    have := (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ ×
      EuclideanSpace ℝ (Fin 3) => (p.1 + p.2.1 • p.2.2, p.1)).tendsto (φ q₀, 0, w₀)
    simpa using this
  have hw : ∀ᶠ p : EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3) in
      𝓝 (φ q₀, 0, w₀), ‖p.2.2 - w₀‖ < min 1 η := by
    have hcw : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3) =>
        ‖p.2.2 - w₀‖ := by fun_prop
    exact hcw.continuousAt.eventually_lt continuousAt_const (by simp [hη0])
  filter_upwards [hpair.eventually hlo, hw] with ⟨x, r, w⟩ h1 h2
  intro i
  simp only [add_sub_cancel_left] at h1
  have h3 : ‖(A.symm (w - w₀))‖ ≤ c * ‖w - w₀‖ :=
    (A.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).le_opNorm _
  have h4 : ‖w‖ ≤ ‖w₀‖ + 1 := by
    have := norm_le_insert' w w₀
    linarith [(lt_min_iff.1 h2).1]
  have key : Function.invFun φ (x + r • w) - Function.invFun φ x - r • A.symm w₀ =
      (Function.invFun φ (x + r • w) - Function.invFun φ x - A.symm (r • w)) +
        r • A.symm (w - w₀) := by
    simp only [map_smul, map_sub, smul_sub]
    abel
  have h5 : ‖Function.invFun φ (x + r • w) - Function.invFun φ x - r • A.symm w₀‖ ≤ ε * |r| := by
    rw [key]
    refine (norm_add_le _ _).trans ?_
    have e1 : ‖Function.invFun φ (x + r • w) - Function.invFun φ x - A.symm (r • w)‖ ≤
        η * (|r| * ‖w‖) := by
      simpa [norm_smul] using h1
    have e2 : ‖r • A.symm (w - w₀)‖ ≤ |r| * (c * η) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (h3.trans
        (mul_le_mul_of_nonneg_left (lt_min_iff.1 h2).2.le hc0)) (abs_nonneg r)
    have e3 : η * (|r| * ‖w‖) ≤ η * (|r| * (‖w₀‖ + 1)) := by gcongr
    have e4 : η * (c + ‖w₀‖ + 1) ≤ ε := by
      rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg w₀]
    nlinarith [mul_le_mul_of_nonneg_left e4 (abs_nonneg r)]
  refine le_trans ?_ h5
  refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le _ i)
  rw [Real.norm_eq_abs, hsymm]
  congr 1
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  split <;> simp

/-- The square, pushed a little along its vertical field, misses itself. -/
lemma eventually_square_notMem :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ q ∈ bandSquare, φ q + r • hφ.vertical q ∉ φ '' bandSquare := by
  have hev : ∀ q₀ ∈ bandSquare, ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin 3) in 𝓝 ((0 : ℝ), q₀),
      p.1 ≠ 0 → p.2 ∈ bandSquare → φ p.2 + p.1 • hφ.vertical p.2 ∉ φ '' bandSquare := by
    intro q₀ _
    set l := ‖fderiv ℝ φ q₀ (EuclideanSpace.single 2 1)‖⁻¹ with hl
    have hl0 : 0 < l := inv_pos.2 (norm_pos_iff.2 (hφ.vertical_ne q₀))
    have hc : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
        (φ p.2, p.1, hφ.vertical p.2) :=
      (hφ.smooth.continuous.comp continuous_snd).prodMk
        (continuous_fst.prodMk (hφ.continuous_vertical.comp continuous_snd))
    filter_upwards [(hc.tendsto ((0 : ℝ), q₀)).eventually
      (hφ.eventually_step q₀ (half_pos hl0))] with p hp hr hq hmem
    obtain ⟨k, hk, e⟩ := hmem
    have h2 := hp 2
    simp only [← e, Function.leftInverse_invFun hφ.injective _, if_true] at h2
    rw [show k 2 = 0 from hk.2, show p.2 2 = 0 from hq.2, ← hl, sub_zero, zero_sub, abs_neg,
      abs_mul, abs_of_pos hl0] at h2
    nlinarith [abs_pos.2 hr]
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((isCompact_bandSquare.eventually_forall_of_forall_eventually
      (x₀ := (0 : ℝ)) (P := fun r q => r ≠ 0 → q ∈ bandSquare →
        φ q + r • hφ.vertical q ∉ φ '' bandSquare)) hev)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr q hq
  exact hball (by simpa [abs_of_pos hr.1] using hr.2) q hq hr.1.ne' hq

/-- A point near a passage of a curve through the side of the band at which the middle coordinate
has absolute value at most two lies on that side. -/
lemma eventually_side {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : IsSimpleLoop γ)
    (hd : ContDiff ℝ 1 γ) (hne : ∀ t, deriv γ t ≠ 0) {a : ℝ}
    (hpre : φ ⁻¹' range γ ∩ bandCube = bandSide a) {t₀ : ℝ} (h₀ : γ t₀ ∈ φ '' bandSquare) :
    ∃ m : ℝ, m ≠ 0 ∧ HasDerivAt (fun t => Function.invFun φ (γ t) 1) m t₀ ∧
      HasDerivAt (fun t => Function.invFun φ (γ t) 2) 0 t₀ ∧
      Function.invFun φ (γ t₀) 2 = 0 ∧
      ∀ᶠ t in 𝓝 t₀, |Function.invFun φ (γ t) 1| ≤ 2 → γ t ∈ φ '' bandSquare := by
  obtain ⟨q₀, hq₀, e₀⟩ := h₀
  have hinv : ∀ q, Function.invFun φ (φ q) = q := Function.leftInverse_invFun hφ.injective
  have hs₀ : q₀ ∈ bandSide a := hpre ▸ ⟨⟨t₀, e₀.symm⟩, hq₀.1⟩
  obtain ⟨A, -, -, hA⟩ := hφ.exists_strictFDeriv q₀
  rw [e₀] at hA
  have hc : HasDerivAt (fun t => Function.invFun φ (γ t)) (A.symm (deriv γ t₀)) t₀ :=
    hA.hasFDerivAt.comp_hasDerivAt t₀ (hd.differentiable one_ne_zero t₀).hasDerivAt
  set v := A.symm (deriv γ t₀) with hv
  have hvne : v ≠ 0 := fun h => hne t₀ (A.symm.injective (h.trans (map_zero _).symm))
  have hci : ∀ i, HasDerivAt (fun t => Function.invFun φ (γ t) i) (v i) t₀ := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t₀ hc
  obtain ⟨g, hg, hgi⟩ := hγ.exists_inverse (t₀ - 1 / 2)
  have hI : Ioo (t₀ - 1 / 2) (t₀ - 1 / 2 + 1) ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  set σ : ℝ → ℝ := fun y => g (φ !₂[a, y, 0]) with hσd
  have hseg : ∀ {y : ℝ}, |y| ≤ 2 →
      !₂[a, y, 0] ∈ bandSquare ∧ φ !₂[a, y, 0] ∈ range γ := fun {y} hy => by
    have hm : !₂[a, y, 0] ∈ bandSide a := by simp [bandSide, hy]
    have := hpre.symm ▸ hm
    exact ⟨⟨this.2, by simp⟩, this.1⟩
  have hy₀ : !₂[a, q₀ 1, 0] = q₀ := by
    ext i
    fin_cases i <;> simp [hs₀.1, hs₀.2.2]
  have hu : φ q₀ ≠ γ (t₀ - 1 / 2) := fun h => by
    obtain ⟨k, hk⟩ := hγ.eq_imp _ _ (e₀.symm.trans h)
    rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      linarith
    · simp [hk0] at hk
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      linarith
  have hnear : ∀ᶠ y in 𝓝[Icc (-2) 2] (q₀ 1),
      σ y ∈ Ioo (t₀ - 1 / 2) (t₀ - 1 / 2 + 1) ∧ γ (σ y) = φ !₂[a, y, 0] := by
    have hne' : ∀ᶠ y in 𝓝[Icc (-2) 2] (q₀ 1), φ !₂[a, y, 0] ≠ γ (t₀ - 1 / 2) := by
      refine mem_nhdsWithin_of_mem_nhds (?_ : ∀ᶠ y in 𝓝 (q₀ 1), _)
      have hcont : Continuous fun y : ℝ => φ !₂[a, y, 0] :=
        hφ.smooth.continuous.comp (by fun_prop)
      exact hcont.continuousAt.eventually_ne (by rwa [hy₀])
    filter_upwards [hne', self_mem_nhdsWithin] with y h1 h2
    obtain ⟨t, ht, e⟩ := hγ.exists_mem_Ioo (hseg (abs_le.2 h2)).2 h1
    simp only [hσd, ← e, hgi t ht]
    exact ⟨ht, trivial⟩
  have hσ : Tendsto σ (𝓝[Icc (-2) 2] (q₀ 1)) (𝓝 t₀) := by
    have hgt : g (φ q₀) = t₀ := by rw [e₀]; exact hgi t₀ (mem_of_mem_nhds hI)
    have h1 : Tendsto (fun y : ℝ => φ !₂[a, y, 0]) (𝓝[Icc (-2) 2] (q₀ 1))
        (𝓝[range γ \ {γ (t₀ - 1 / 2)}] (φ q₀)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hcont : Continuous fun y : ℝ => φ !₂[a, y, 0] :=
          hφ.smooth.continuous.comp (by fun_prop)
        simpa [hy₀] using hcont.continuousWithinAt.tendsto (s := Icc (-2) 2) (x := q₀ 1)
      · filter_upwards [hnear] with y ⟨hy, e⟩
        refine ⟨⟨σ y, e⟩, fun h => ?_⟩
        have := hγ.injOn_Ico _ (Ioo_subset_Ico_self hy)
          (left_mem_Ico.2 (lt_add_one _)) (e.trans (mem_singleton_iff.1 h))
        linarith [hy.1]
    simpa [hgt, hσd, Function.comp_def] using (hg (φ q₀) ⟨⟨t₀, e₀.symm⟩, hu⟩).tendsto.comp h1
  -- On the side the curve has no velocity in the outer two coordinates.
  have hzero : ∀ i, i ≠ 1 → v i = 0 := fun i hi => by
    by_contra hvi
    have hinj := (hci i).eventually_ne hvi (c := Function.invFun φ (γ t₀) i)
    rw [eventually_nhdsWithin_iff] at hinj
    have hlim : ∀ᶠ y in 𝓝[Icc (-2) 2] (q₀ 1), y = q₀ 1 := by
      filter_upwards [hσ.eventually hinj, hnear] with y h1 ⟨hy, e⟩
      by_contra hne'
      refine h1 (fun h => hne' ?_) ?_
      · have := congrArg (fun x => Function.invFun φ x 1) e
        simp only [mem_singleton_iff.1 h, ← e₀, hinv] at this
        simpa using this.symm
      · rw [e, ← e₀, hinv, hinv, ← hy₀]
        fin_cases i <;> simp at hi ⊢
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhdsWithin_iff.1 hlim
    have hs := abs_le.1 hs₀.2.1
    have hd0 : 0 < min (δ / 2) 1 := lt_min (half_pos hδ) one_pos
    have hd1 := min_le_left (δ / 2) 1
    have hd2 := min_le_right (δ / 2) 1
    rcases le_or_gt (q₀ 1) 0 with hle | hgt
    · have hy : q₀ 1 + min (δ / 2) 1 ∈ Metric.ball (q₀ 1) δ ∩ Icc (-2) 2 :=
        ⟨by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hd0]; linarith,
          by constructor <;> linarith⟩
      have := hb hy
      simp only [mem_ofPred_eq] at this
      linarith
    · have hy : q₀ 1 - min (δ / 2) 1 ∈ Metric.ball (q₀ 1) δ ∩ Icc (-2) 2 :=
        ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hd0]
            linarith,
          by constructor <;> linarith⟩
      have := hb hy
      simp only [mem_ofPred_eq] at this
      linarith
  have hm : v 1 ≠ 0 := fun h => hvne (by
    ext i
    fin_cases i
    · exact hzero 0 (by decide)
    · exact h
    · exact hzero 2 (by decide))
  refine ⟨v 1, hm, hci 1, hzero 2 (by decide) ▸ hci 2, by rw [← e₀, hinv]; exact hq₀.2, ?_⟩
  -- The middle coordinate is injective near `t₀`.
  have hstrict : ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, t₀),
      Function.invFun φ (γ p.1) 1 = Function.invFun φ (γ p.2) 1 → p.1 = p.2 := by
    have hcd : HasStrictDerivAt (fun t => Function.invFun φ (γ t) 1) (v 1) t₀ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasStrictFDerivAt.comp_hasStrictDerivAt t₀
        (hA.comp_hasStrictDerivAt t₀
          (hd.contDiffAt.hasStrictDerivAt one_ne_zero))
    have h := hcd.isLittleO.def (half_pos (abs_pos.2 hm))
    filter_upwards [h] with p hp heq
    simp [heq] at hp
    by_contra hne'
    have : 0 < |p.1 - p.2| := abs_pos.2 (sub_ne_zero.2 hne')
    nlinarith [abs_pos.2 hm]
  have hctd : Tendsto (fun t => Function.invFun φ (γ t) 1) (𝓝 t₀) (𝓝 (q₀ 1)) := by
    have := (hci 1).continuousAt.tendsto
    simpa [← e₀, hinv] using this
  have h2 : ∀ᶠ t in 𝓝 t₀, |Function.invFun φ (γ t) 1| ≤ 2 →
      (Function.invFun φ (γ t) 1) ∈ Icc (-2 : ℝ) 2 := .of_forall fun t ht => abs_le.1 ht
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hstrict
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhdsWithin_iff.1
    (hnear.and (hσ.eventually (inter_mem hU hI)))
  filter_upwards [hctd.eventually (Metric.ball_mem_nhds _ hδ), hV, h2, hI] with t h1 htV h3 htI hy
  obtain ⟨⟨-, e⟩, hσU, -⟩ := hb ⟨h1, h3 hy⟩
  have heq : σ (Function.invFun φ (γ t) 1) = t := hUV (mk_mem_prod hσU htV) (by
    simp only [e, hinv]
    simp)
  rw [heq] at e
  exact ⟨_, (hseg hy).1, e.symm⟩

variable {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : IsSimpleLoop γ) (hd : ContDiff ℝ 1 γ)
  (hne : ∀ t, deriv γ t ≠ 0) {a : ℝ} (hpre : φ ⁻¹' range γ ∩ bandCube = bandSide a)

include hγ hd hne hpre

/-- Near a passage through the side a short vertical step from outside the square stays outside. -/
lemma eventually_step_notMem {q₀ : EuclideanSpace ℝ (Fin 3)} (hq₀ : q₀ ∈ bandSquare) {t₀ : ℝ}
    (e₀ : φ q₀ = γ t₀) :
    ∀ᶠ p : ℝ × ℝ × EuclideanSpace ℝ (Fin 3) in 𝓝 (t₀, 0, hφ.vertical q₀),
      p.2.1 ≠ 0 → γ p.1 + p.2.1 • p.2.2 ∈ φ '' bandSquare → γ p.1 ∈ φ '' bandSquare := by
  have hinv : ∀ q, Function.invFun φ (φ q) = q := Function.leftInverse_invFun hφ.injective
  obtain ⟨m, hm, hy, hz, hz₀, hside⟩ :=
    hφ.eventually_side hγ hd hne hpre (t₀ := t₀) ⟨q₀, hq₀, e₀⟩
  set y₀ := Function.invFun φ (γ t₀) 1 with hy₀
  have hy₀2 : |y₀| ≤ 2 := by rw [hy₀, ← e₀, hinv]; exact hq₀.1 1
  set l := ‖fderiv ℝ φ q₀ (EuclideanSpace.single 2 1)‖⁻¹ with hl
  have hl0 : 0 < l := inv_pos.2 (norm_pos_iff.2 (hφ.vertical_ne q₀))
  have hm0 := abs_pos.2 hm
  have hzb := hz.isLittleO.def (show 0 < |m| / 4 by positivity)
  have hyb := hy.isLittleO.def (show 0 < |m| / 2 by positivity)
  have hyc : ∀ᶠ t in 𝓝 t₀, |Function.invFun φ (γ t) 1 - y₀| < 1 ∧
      (|y₀| < 2 → |Function.invFun φ (γ t) 1| ≤ 2) := by
    have h1 : ∀ᶠ t in 𝓝 t₀, |Function.invFun φ (γ t) 1 - y₀| < 1 :=
      ((hy.continuousAt.sub continuousAt_const).abs).eventually_lt continuousAt_const
        (by simp)
    by_cases h : |y₀| < 2
    · filter_upwards [h1, hy.continuousAt.abs.eventually_lt continuousAt_const h] with t a b
      exact ⟨a, fun _ => b.le⟩
    · exact h1.mono fun t a => ⟨a, fun h' => absurd h' h⟩
  have hf : Continuous fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 3) => (γ p.1, p.2.1, p.2.2) :=
    (hd.continuous.comp continuous_fst).prodMk continuous_snd
  have hstep := (hf.tendsto (t₀, 0, hφ.vertical q₀)).eventually
    (e₀ ▸ hφ.eventually_step q₀ (show 0 < l / 4 by positivity))
  filter_upwards [hstep, continuous_fst.continuousAt.eventually
    (((hzb.and hyb).and hyc).and hside)] with ⟨t, r, w⟩ hs ⟨⟨⟨hz', hy'⟩, hyc', hin⟩, hsd⟩
  intro hr hmem
  refine hsd (le_of_not_gt fun hgt => ?_)
  obtain ⟨k, hk, ek⟩ := hmem
  simp only [← ek, hinv] at hs
  have h1 := hs 1
  have h2 := hs 2
  simp only [show (1 : Fin 3) ≠ 2 from by decide, if_false, mul_zero, sub_zero] at h1
  simp only [if_true, ← hl, show k 2 = 0 from hk.2, zero_sub] at h2
  simp only [hz₀, sub_zero, smul_zero, Real.norm_eq_abs] at hz'
  simp only [← hy₀, smul_eq_mul, Real.norm_eq_abs] at hy'
  have hk1 := abs_le.1 (hk.1 1)
  have h2' : l * |r| ≤ |Function.invFun φ (γ t) 2| + l / 4 * |r| := by
    have : l * |r| = |r * l| := by rw [abs_mul, abs_of_pos hl0, mul_comm]
    rw [this]
    have h3 := abs_add_le (Function.invFun φ (γ t) 2 + r * l) (-Function.invFun φ (γ t) 2)
    rw [add_neg_cancel_comm, abs_neg] at h3
    rw [show -Function.invFun φ (γ t) 2 - r * l = -(Function.invFun φ (γ t) 2 + r * l) by ring,
      abs_neg] at h2
    linarith
  have hy0e : |y₀| = 2 := le_antisymm hy₀2 (le_of_not_gt fun h => hgt.not_ge (hin h))
  have hout : |Function.invFun φ (γ t) 1 - y₀| ≤ l / 4 * |r| := by
    have hk' := abs_le.1 h1
    have hc := abs_lt.1 hyc'
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).1 hy0e with e | e <;>
      rcases lt_abs.1 hgt with g | g <;> rw [abs_le] <;> constructor <;> linarith
  have hlin : |m| / 2 * |t - t₀| ≤ |Function.invFun φ (γ t) 1 - y₀| := by
    have h3 := abs_add_le ((t - t₀) * m - (Function.invFun φ (γ t) 1 - y₀))
      (Function.invFun φ (γ t) 1 - y₀)
    rw [sub_add_cancel, abs_mul, abs_sub_comm ((t - t₀) * m)] at h3
    linarith
  nlinarith [abs_pos.2 hr, abs_nonneg (Function.invFun φ (γ t) 2)]

/-- A short step along a field that is vertical on the side does not lead into the square. -/
lemma eventually_curve_notMem {u : ℝ → EuclideanSpace ℝ (Fin 3)} (hu : Continuous u)
    (hup : Function.Periodic u 1)
    (huv : ∀ t, ∀ q ∈ bandSquare, φ q = γ t → u t = hφ.vertical q) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t,
      γ t + r • u t ∈ φ '' bandSquare → γ t ∈ φ '' bandSquare := by
  have hev : ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ᶠ p : ℝ × ℝ in 𝓝 ((0 : ℝ), t₀),
      p.1 ≠ 0 → γ p.2 + p.1 • u p.2 ∈ φ '' bandSquare → γ p.2 ∈ φ '' bandSquare := by
    intro t₀ _
    by_cases h : γ t₀ ∈ φ '' bandSquare
    · obtain ⟨q₀, hq₀, e₀⟩ := h
      have hc : Continuous fun p : ℝ × ℝ => (p.2, p.1, u p.2) :=
        continuous_snd.prodMk (continuous_fst.prodMk (hu.comp continuous_snd))
      have := hφ.eventually_step_notMem hγ hd hne hpre hq₀ e₀
      rw [← huv t₀ q₀ hq₀ e₀] at this
      exact (hc.tendsto ((0 : ℝ), t₀)).eventually this
    · have hc : Continuous fun p : ℝ × ℝ => γ p.2 + p.1 • u p.2 :=
        (hd.continuous.comp continuous_snd).add
          (continuous_fst.smul (hu.comp continuous_snd))
      filter_upwards [hc.continuousAt.eventually_mem
        (hφ.isClosed_image.isOpen_compl.mem_nhds (show γ t₀ + (0 : ℝ) • u t₀ ∈ (φ '' bandSquare)ᶜ
          by simpa using h))] with p hp _ hp'
      exact absurd hp' hp
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun r t => r ≠ 0 → γ t + r • u t ∈ φ '' bandSquare → γ t ∈ φ '' bandSquare) hev)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr t hmem
  obtain ⟨t', ht', e⟩ := hγ.periodic.exists_mem_Ico₀ one_pos t
  obtain ⟨n, hn⟩ := hγ.eq_imp _ _ e
  have he : u t' = u t := by
    rw [hn]
    simpa using hup.int_mul n t
  rw [e] at hmem ⊢
  rw [← he] at hmem
  exact hball (by simpa [abs_of_pos hr.1] using hr.2) t' (Ico_subset_Icc_self ht') hr.1.ne' hmem

/-- The square, pushed a little along its vertical field, misses the curve. -/
lemma eventually_square_notMem_range :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ q ∈ bandSquare, φ q + r • hφ.vertical q ∉ range γ := by
  have hcl : IsClosed (range γ) := by
    have : range γ = γ '' Icc 0 1 := (hγ.periodic.image_Icc one_pos 0).symm.trans (by norm_num)
    rw [this]
    exact (isCompact_Icc.image hγ.continuous).isClosed
  have hc : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      φ p.2 + p.1 • hφ.vertical p.2 :=
    (hφ.smooth.continuous.comp continuous_snd).add
      (continuous_fst.smul (hφ.continuous_vertical.comp continuous_snd))
  have hev : ∀ q₀ ∈ bandSquare, ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin 3) in 𝓝 ((0 : ℝ), q₀),
      p.1 ≠ 0 → p.2 ∈ bandSquare → φ p.2 + p.1 • hφ.vertical p.2 ∈ range γ →
        φ p.2 + p.1 • hφ.vertical p.2 ∈ φ '' bandSquare := by
    intro q₀ hq₀
    by_cases h : φ q₀ ∈ range γ
    · obtain ⟨t₀, e₀⟩ := h
      obtain ⟨g, hg, hgi⟩ := hγ.exists_inverse (t₀ - 1 / 2)
      have hI : t₀ ∈ Ioo (t₀ - 1 / 2) (t₀ - 1 / 2 + 1) := ⟨by linarith, by linarith⟩
      have hu : φ q₀ ≠ γ (t₀ - 1 / 2) := fun h => by
        have := hγ.injOn_Ico _ (Ioo_subset_Ico_self hI) (left_mem_Ico.2 (lt_add_one _))
          (e₀.trans h)
        linarith
      have hA := hφ.eventually_step_notMem hγ hd hne hpre hq₀ e₀.symm
      obtain ⟨T, hT, RW, hRW, hsub⟩ := mem_nhds_prod_iff.1 hA
      have hneg : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
          (-p.1, hφ.vertical p.2) :=
        continuous_fst.neg.prodMk (hφ.continuous_vertical.comp continuous_snd)
      have hgT : g ⁻¹' T ∈ 𝓝[range γ \ {γ (t₀ - 1 / 2)}] (φ q₀) := by
        refine (hg _ ⟨⟨t₀, e₀⟩, hu⟩).tendsto ?_
        rw [← e₀, hgi t₀ hI]
        exact hT
      obtain ⟨N, hN, hNsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hgT
      have hRW' : RW ∈ 𝓝 (-(0 : ℝ), hφ.vertical q₀) := by simpa using hRW
      have hN' : N ∩ {x | x ≠ γ (t₀ - 1 / 2)} ∈ 𝓝 (φ q₀ + (0 : ℝ) • hφ.vertical q₀) := by
        simpa using inter_mem hN (isOpen_ne.mem_nhds hu)
      filter_upwards [hc.continuousAt.eventually_mem hN',
        hneg.continuousAt.eventually_mem hRW'] with ⟨r, q⟩ hx hp hr hq hmem
      obtain ⟨t, ht, e⟩ := hγ.exists_mem_Ioo hmem hx.2
      simp only at e
      have htT : t ∈ T := by
        have := hNsub ⟨hx.1, hmem, hx.2⟩
        simp only [mem_preimage, ← e, hgi t ht] at this
        exact this
      have := hsub (mk_mem_prod htT hp) (neg_ne_zero.2 hr)
        ⟨q, hq, by simp [e]⟩
      simpa [e] using this
    · filter_upwards [hc.continuousAt.eventually_mem (hcl.isOpen_compl.mem_nhds
        (show φ q₀ + (0 : ℝ) • hφ.vertical q₀ ∈ (range γ)ᶜ by simpa using h))] with p hp _ _ hp'
      exact absurd hp' hp
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (isCompact_bandSquare.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun r q => r ≠ 0 → q ∈ bandSquare → φ q + r • hφ.vertical q ∈ range γ →
        φ q + r • hφ.vertical q ∈ φ '' bandSquare) hev)
  filter_upwards [Ioo_mem_nhdsGT hδ, hφ.eventually_square_notMem] with r hr hsq q hq hmem
  exact hsq q hq (hball (by simpa [abs_of_pos hr.1] using hr.2) q hq hr.1.ne' hq hmem)

end IsBandChart

end Canon
