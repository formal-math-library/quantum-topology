import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.LinearFrame
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.ArcFrame
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.CrossingPosition
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# A thin tube along the arc between the strands of a crossing

The component in crossing position leaves the cylinder upwards along the first strand and comes
back downwards along the second. A thin tube along this arc, framed horizontally in the cylinder,
is embedded, meets the link on its axis only and stays off the disc of the crossing circle but at
its ends.

## Main definitions

* `Canon.CassonHeegaard.arcPoint`
* `Canon.CassonHeegaard.secondTime`

## Main results

* `Canon.CassonHeegaard.IsCrossingPosition.exists_margin`
* `Canon.CassonHeegaard.IsCrossingPosition.exists_arcTube`
-/

noncomputable section

open Set Filter Function Topology Canon.GaussIntegral Canon.CrossingModel
open scoped ContDiff

namespace Canon.CassonHeegaard

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A point of the normal plane of an arc in a frame. -/
def arcPoint (C X Y : ℝ → E) (p : ℝ × ℂ) : E := C p.1 - p.2.re • X p.1 - p.2.im • Y p.1

/-- The velocity of a point carried along the frame of an arc. -/
def arcVelocity (C X Y : ℝ → E) (p : ℝ × ℂ) : E :=
  deriv C p.1 - p.2.re • deriv X p.1 - p.2.im • deriv Y p.1

theorem contDiff_arcPoint {C X Y : ℝ → E} (hC : ContDiff ℝ ∞ C) (hX : ContDiff ℝ ∞ X)
    (hY : ContDiff ℝ ∞ Y) : ContDiff ℝ ∞ (arcPoint C X Y) :=
  ((hC.comp contDiff_fst).sub
    ((Complex.reCLM.contDiff.comp contDiff_snd).smul (hX.comp contDiff_fst))).sub
      ((Complex.imCLM.contDiff.comp contDiff_snd).smul (hY.comp contDiff_fst))

theorem hasDerivAt_arcPoint_comp {C X Y : ℝ → E} (hC : ContDiff ℝ ∞ C) (hX : ContDiff ℝ ∞ X)
    (hY : ContDiff ℝ ∞ Y) {τ : ℝ → ℝ} {w : ℝ → ℂ} {τ' : ℝ} {w' : ℂ} {r : ℝ}
    (hτ : HasDerivAt τ τ' r) (hw : HasDerivAt w w' r) :
    HasDerivAt (fun s => arcPoint C X Y (τ s, w s))
      (τ' • arcVelocity C X Y (τ r, w r) - w'.re • X (τ r) - w'.im • Y (τ r)) r := by
  have d : ∀ {Z : ℝ → E}, ContDiff ℝ ∞ Z →
      HasDerivAt (fun s => Z (τ s)) (τ' • deriv Z (τ r)) r := fun hZ =>
    ((hZ.differentiable (by simp)) _).hasDerivAt.scomp r hτ
  have hre : HasDerivAt (fun s => (w s).re) w'.re r :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hw
  have him : HasDerivAt (fun s => (w s).im) w'.im r :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt r hw
  refine (((d hC).sub (hre.fun_smul (d hX))).sub (him.fun_smul (d hY))).congr_deriv ?_
  simp only [arcVelocity]
  module

/-- Coefficients in a positive frame are unique. -/
theorem eq_zero_of_triple_ne_zero {u v w : E} (h : triple u v w ≠ 0) {a b c : ℝ}
    (e : a • u + b • v + c • w = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have e0 := congrArg (fun x : E => x 0) e
  have e1 := congrArg (fun x : E => x 1) e
  have e2 := congrArg (fun x : E => x 2) e
  simp at e0 e1 e2
  rw [triple_def] at h
  refine ⟨?_, ?_, ?_⟩ <;> refine (mul_eq_zero.1 ?_).resolve_right h
  · linear_combination (v 1 * w 2 - v 2 * w 1) * e0 - (v 0 * w 2 - v 2 * w 0) * e1 +
      (v 0 * w 1 - v 1 * w 0) * e2
  · linear_combination (w 1 * u 2 - w 2 * u 1) * e0 - (w 0 * u 2 - w 2 * u 0) * e1 +
      (w 0 * u 1 - w 1 * u 0) * e2
  · linear_combination (u 1 * v 2 - u 2 * v 1) * e0 - (u 0 * v 2 - u 2 * v 0) * e1 +
      (u 0 * v 1 - u 1 * v 0) * e2

/-- A framed arc has a neighbourhood of its axis on which the tube is injective. -/
private theorem exists_nhd_injOn {C X Y : ℝ → E} (hC : ContDiff ℝ ∞ C) (hX : ContDiff ℝ ∞ X)
    (hY : ContDiff ℝ ∞ Y) {a b : ℝ} (hpos : ∀ t ∈ Icc a b, triple (deriv C t) (X t) (Y t) ≠ 0)
    (hinj : InjOn C (Icc a b)) :
    ∃ V ∈ 𝓝ˢ (Icc a b ×ˢ ({0} : Set ℂ)), InjOn (arcPoint C X Y) V := by
  refine InjOn.exists_mem_nhdsSet (fun p hp q hq e => ?_) (isCompact_Icc.prod isCompact_singleton)
    (fun p _ => (contDiff_arcPoint hC hX hY).continuous.continuousAt) fun p hp => ?_
  · simp only [mem_prod, mem_singleton_iff] at hp hq
    simp [arcPoint, hp.2, hq.2] at e
    exact Prod.ext (hinj hp.1 hq.1 e) (hp.2.trans hq.2.symm)
  · obtain ⟨ht, hp2⟩ := hp
    replace hp2 : p.2 = 0 := hp2
    set T := fderiv ℝ (arcPoint C X Y) p
    have hT : ∀ v : ℝ × ℂ,
        T v = v.1 • deriv C p.1 - v.2.re • X p.1 - v.2.im • Y p.1 := fun v => by
      have h1 : HasDerivAt (fun r : ℝ => p.1 + r * v.1) v.1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1
      have h2 : HasDerivAt (fun r : ℝ => p.2 + r • v.2) v.2 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.2).const_add p.2
      have e1 := ((contDiff_arcPoint hC hX hY).differentiable (by simp) p).hasFDerivAt
        |>.comp_hasDerivAt_of_eq (0 : ℝ) (h1.prodMk h2) (by simp)
      refine e1.unique ((hasDerivAt_arcPoint_comp hC hX hY h1 h2).congr_deriv ?_)
      simp [arcVelocity, hp2]
    have hbij : Bijective T := by
      have hi : Injective T.toLinearMap := by
        refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun v hv => ?_)
        have hv' : T v = 0 := hv
        rw [hT] at hv'
        obtain ⟨h1, h2, h3⟩ := eq_zero_of_triple_ne_zero (hpos _ ht)
          (a := v.1) (b := -v.2.re) (c := -v.2.im)
          ((by module : _ = v.1 • deriv C p.1 - v.2.re • X p.1 - v.2.im • Y p.1).trans hv')
        exact Prod.ext h1 (Complex.ext (neg_eq_zero.1 h2) (neg_eq_zero.1 h3))
      exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by simp [Complex.finrank_real_complex])).1 hi⟩
    have hst : HasStrictFDerivAt (arcPoint C X Y)
        ((LinearEquiv.ofBijective T.toLinearMap hbij).toContinuousLinearEquiv :
          ℝ × ℂ →L[ℝ] E) p :=
      ((contDiff_arcPoint hC hX hY).contDiffAt.hasStrictFDerivAt (by simp)).congr_fderiv
        (by ext x <;> simp [T])
    set P := hst.toOpenPartialHomeomorph (arcPoint C X Y)
    exact ⟨P.source, P.open_source.mem_nhds hst.mem_toOpenPartialHomeomorph_source, P.injOn⟩

variable {m : ℤ} {L : Link} {i : Fin L.numComponents} {t₀ u₀ c : ℝ}

/-- The parameter of the second strand in the period after the first. -/
def secondTime (t₀ u₀ : ℝ) : ℝ := t₀ + Int.fract (u₀ - t₀)

namespace IsCrossingPosition

variable (h : IsCrossingPosition m L i t₀ u₀ c)
include h

theorem second' {z : ℝ} (hz : |z| ≤ 2) :
    L.curve i (secondTime t₀ u₀ - c * z / 16) = point m (straight z / 2) z := by
  rw [← h.second z hz, show secondTime t₀ u₀ - c * z / 16 =
    u₀ - c * z / 16 + ((-⌊u₀ - t₀⌋ : ℤ) : ℝ) by rw [secondTime, Int.fract]; push_cast; ring]
  simpa using (L.periodic i).int_mul (-⌊u₀ - t₀⌋) (u₀ - c * z / 16)

/-- The windows of the two strands do not overlap. -/
theorem secondTime_bounds :
    t₀ + c / 4 < secondTime t₀ u₀ ∧ secondTime t₀ u₀ < t₀ + 1 - c / 4 := by
  have hc := h.pos
  set d := Int.fract (u₀ - t₀) with hd
  have hfar : ∀ z z', |z| ≤ 2 → |z'| ≤ 2 → ∀ j : ℤ,
      L.curve i (t₀ + c * z / 16 + j) ≠ L.curve i (secondTime t₀ u₀ - c * z' / 16) := by
    intro z z' hz hz' j e
    rw [h.second' hz', show L.curve i (t₀ + c * z / 16 + j) = L.curve i (t₀ + c * z / 16) by
      simpa using (L.periodic i).int_mul j (t₀ + c * z / 16), h.first z hz] at e
    have := congrArg (fun p : E => p 0) e
    simp [point, straight] at this
    norm_num at this
  unfold secondTime at *
  rw [← hd] at *
  constructor <;> by_contra hh
  · refine hfar (8 * d / c) (8 * d / c) ?_ ?_ 0 (congrArg _ (by push_cast; field_simp; ring)) <;>
    · rw [abs_div, abs_of_pos hc, abs_of_nonneg (by linarith [Int.fract_nonneg (u₀ - t₀)]),
        div_le_iff₀ hc]
      linarith
  · refine hfar (8 * (d - 1) / c) (8 * (d - 1) / c) ?_ ?_ 1
      (congrArg _ (by push_cast; field_simp; ring)) <;>
    · rw [abs_div, abs_of_pos hc, abs_of_nonpos (by linarith [Int.fract_lt_one (u₀ - t₀)]),
        div_le_iff₀ hc]
      linarith

theorem first_apply {t : ℝ} (ht : |t - t₀| ≤ c / 8) :
    L.curve i t = point m (-(straight (16 * (t - t₀) / c) / 2)) (16 * (t - t₀) / c) := by
  have hc := h.pos
  rw [← h.first _ (by rw [abs_div, abs_mul, abs_of_pos hc, div_le_iff₀ hc]; norm_num; linarith)]
  congr 1
  field_simp
  ring

theorem second_apply {t : ℝ} (ht : |t - secondTime t₀ u₀| ≤ c / 8) :
    L.curve i t = point m (straight (16 * (secondTime t₀ u₀ - t) / c) / 2)
      (16 * (secondTime t₀ u₀ - t) / c) := by
  have hc := h.pos
  rw [← h.second' (by
    rw [abs_div, abs_mul, abs_sub_comm, abs_of_pos hc, div_le_iff₀ hc]; norm_num; linarith)]
  congr 1
  field_simp
  ring

theorem deriv_first {t : ℝ} (ht : |t - t₀| < c / 8) :
    deriv (L.curve i) t = (16 / c) • !₂[0, (m : ℝ) / 4, 1] := by
  refine HasDerivAt.deriv ?_
  have : HasDerivAt (fun s => (!₂[-(1 / 2), 0, 0] : E) +
      (16 * (s - t₀) / c) • !₂[0, (m : ℝ) / 4, 1]) ((16 / c) • !₂[0, (m : ℝ) / 4, 1]) t := by
    simpa [mul_div_right_comm] using
      (((((hasDerivAt_id t).sub_const t₀).const_mul (16 : ℝ)).div_const c).smul_const
        (!₂[0, (m : ℝ) / 4, 1] : E)).const_add (!₂[-(1 / 2), 0, 0] : E)
  refine this.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt (f := fun s : ℝ => |s - t₀|) (g := fun _ => c / 8) (by fun_prop)
    continuous_const).mem_nhds ht] with s (hs : |s - t₀| < c / 8)
  rw [h.first_apply hs.le]
  ext j; fin_cases j <;> simp [point, straight]; ring

theorem deriv_second {t : ℝ} (ht : |t - secondTime t₀ u₀| < c / 8) :
    deriv (L.curve i) t = (-(16 / c)) • !₂[0, -(m : ℝ) / 4, 1] := by
  refine HasDerivAt.deriv ?_
  have : HasDerivAt (fun s => (!₂[1 / 2, 0, 0] : E) +
      (16 * (secondTime t₀ u₀ - s) / c) • !₂[0, -(m : ℝ) / 4, 1])
      ((-(16 / c)) • !₂[0, -(m : ℝ) / 4, 1]) t := by
    simpa [mul_div_right_comm, neg_div] using
      (((((hasDerivAt_id t).const_sub (secondTime t₀ u₀)).const_mul (16 : ℝ)).div_const
        c).smul_const (!₂[0, -(m : ℝ) / 4, 1] : E)).const_add (!₂[1 / 2, 0, 0] : E)
  refine this.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt (f := fun s : ℝ => |s - secondTime t₀ u₀|) (g := fun _ => c / 8)
    (by fun_prop) continuous_const).mem_nhds ht] with s (hs : |s - secondTime t₀ u₀| < c / 8)
  rw [h.second_apply hs.le]
  ext j; fin_cases j <;> simp [point, straight]; ring

theorem injOn_arc :
    InjOn (L.curve i) (Icc (t₀ - c / 16) (secondTime t₀ u₀ + c / 16)) := by
  intro s hs t ht e
  obtain ⟨-, j, rfl⟩ := L.eq_imp i i s t e
  obtain ⟨h1, h2⟩ := h.secondTime_bounds
  have hc := h.pos
  obtain rfl : j = 0 := by
    have a : (j : ℝ) < 1 := by linarith [hs.1, ht.2]
    have b : (-1 : ℝ) < j := by linarith [hs.2, ht.1]
    have a' : j < 1 := by exact_mod_cast a
    have b' : -1 < j := by exact_mod_cast b
    omega
  simp

/-- Near the disc of the crossing circle, a little widened, the link has only the two centres. -/
theorem exists_margin : ∃ η > 0, ∀ x ∈ L.image, x 2 = 0 →
    x 0 ^ 2 + x 1 ^ 2 ≤ (1 + η) ^ 2 →
      x = point m (-(1 / 2)) 0 ∨ x = point m (1 / 2) 0 := by
  have hs : straight 0 = 1 := Complex.ext rfl (zero_div 2)
  have hmem : ∀ x ∈ L.image, x 2 = 0 → x 0 ^ 2 + x 1 ^ 2 ≤ 1 →
      x = point m (-(1 / 2)) 0 ∨ x = point m (1 / 2) 0 := by
    intro x hx hz hr
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨rfl, j, hj | hj⟩ := h.meets k t hr (by rw [hz]; norm_num)
    · left
      rw [hj, hz]
      simpa [hs] using ((L.periodic k).int_mul j (t₀ + c * 0 / 16)).trans (h.first 0 (by norm_num))
    · right
      rw [hj, hz]
      simpa [hs] using ((L.periodic k).int_mul j (u₀ - c * 0 / 16)).trans (h.second 0 (by norm_num))
  set K := L.image ∩ {x : E | x 2 = 0 ∧ 1 ≤ x 0 ^ 2 + x 1 ^ 2}
  have hK : IsCompact K := L.isCompact_image.inter_right
    ((isClosed_eq (f := fun x : E => x 2) (g := fun _ => 0) (by fun_prop) continuous_const).inter
      (isClosed_le (f := fun _ : E => (1 : ℝ)) (g := fun x => x 0 ^ 2 + x 1 ^ 2) continuous_const
        (by fun_prop)))
  have hgt : ∀ x ∈ K, 1 < x 0 ^ 2 + x 1 ^ 2 := fun x ⟨hx, hz, hr⟩ =>
    hr.lt_of_ne fun e => by
      rcases hmem x hx hz e.symm.le with rfl | rfl <;>
        simp [point] at e <;> norm_num at e
  obtain ⟨η, hη, hηK⟩ : ∃ η > 0, ∀ x ∈ K, (1 + η) ^ 2 < x 0 ^ 2 + x 1 ^ 2 := by
    rcases K.eq_empty_or_nonempty with e | hne
    · exact ⟨1, one_pos, by simp [e]⟩
    obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne
      (f := fun x : E => x 0 ^ 2 + x 1 ^ 2) (by fun_prop)
    refine ⟨min 1 ((x₀ 0 ^ 2 + x₀ 1 ^ 2 - 1) / 4), lt_min one_pos (by linarith [hgt x₀ hx₀]),
      fun x hx => ?_⟩
    have hle : x₀ 0 ^ 2 + x₀ 1 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 := hmin hx
    set η := min 1 ((x₀ 0 ^ 2 + x₀ 1 ^ 2 - 1) / 4) with hη
    have a : η ≤ 1 := min_le_left _ _
    have b : η ≤ (x₀ 0 ^ 2 + x₀ 1 ^ 2 - 1) / 4 := min_le_right _ _
    have d : 0 < η := lt_min one_pos (by linarith [hgt x₀ hx₀])
    nlinarith
  refine ⟨η, hη, fun x hx hz hr => hmem x hx hz (not_lt.1 fun hlt => ?_)⟩
  linarith [hηK x ⟨hx, hz, hlt.le⟩]

/-- The thin framed tube along the arc. -/
theorem exists_arcTube {η : ℝ} (hη : ∀ x ∈ L.image, x 2 = 0 →
    x 0 ^ 2 + x 1 ^ 2 ≤ (1 + η) ^ 2 →
      x = point m (-(1 / 2)) 0 ∨ x = point m (1 / 2) 0) :
    ∃ (X Y : ℝ → E) (ρ : ℝ), 0 < ρ ∧ ContDiff ℝ ∞ X ∧ ContDiff ℝ ∞ Y ∧
      (∀ t ≤ t₀ + c / 16, X t = !₂[1, 0, 0] ∧ Y t = point m Complex.I 0) ∧
      (∀ t, secondTime t₀ u₀ - c / 16 ≤ t → X t = !₂[-1, 0, 0] ∧ Y t = point m Complex.I 0) ∧
      InjOn (arcPoint (L.curve i) X Y) (Icc t₀ (secondTime t₀ u₀) ×ˢ Metric.ball (0 : ℂ) ρ) ∧
      ∀ τ ∈ Icc t₀ (secondTime t₀ u₀), ∀ w ∈ Metric.ball (0 : ℂ) ρ,
        triple (arcVelocity (L.curve i) X Y (τ, w)) (X τ) (Y τ) ≠ 0 ∧
        (arcPoint (L.curve i) X Y (τ, w) ∈ L.image → w = 0) ∧
        (t₀ < τ → τ < secondTime t₀ u₀ → arcPoint (L.curve i) X Y (τ, w) 2 = 0 →
          (1 + η) ^ 2 < arcPoint (L.curve i) X Y (τ, w) 0 ^ 2 +
            arcPoint (L.curve i) X Y (τ, w) 1 ^ 2) := by
  set u := secondTime t₀ u₀ with hu
  set C := L.curve i with hCdef
  have hC : ContDiff ℝ ∞ C := L.smooth i
  obtain ⟨hb0, hb1⟩ := h.secondTime_bounds
  rw [← hu] at hb0 hb1
  have hc := h.pos
  set a := t₀ - c / 16 with ha
  set b := u + c / 16 with hb
  have hm2 : (m : ℝ) * m = 1 := by rcases h.sign with rfl | rfl <;> norm_num
  obtain ⟨X, Y, hX, hY, hXY₀, hXY₁, hpos⟩ := exists_arcFrame hC (L.deriv_ne_zero i)
    (a := a) (a' := t₀ + c / 16) (b' := u - c / 16) (b := b) (by linarith) (by linarith)
    (by linarith) (X₀ := !₂[1, 0, 0]) (Y₀ := point m Complex.I 0) (X₁ := !₂[-1, 0, 0])
    (Y₁ := point m Complex.I 0) (s := -m)
    (fun t ht => by
      rw [h.deriv_first (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
      simp [triple_def, point]
      ring_nf
      rw [show (m : ℝ) ^ 2 = 1 by rw [sq, hm2]]
      positivity)
    (fun t ht => by
      rw [h.deriv_second (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
      simp [triple_def, point]
      ring_nf
      rw [show (m : ℝ) ^ 2 = 1 by rw [sq, hm2]]
      positivity)
  obtain ⟨V, hV, hVi⟩ := exists_nhd_injOn hC hX hY
    (fun t ht e => by simpa [e] using hpos t ht) h.injOn_arc
  -- the other points of the link
  set K : Set E := (⋃ k ∈ {k | k ≠ i}, range (L.curve k)) ∪ C '' Icc b (a + 1)
  have hK : IsClosed K := by
    refine IsClosed.union ?_ ((isCompact_Icc.image hC.continuous).isClosed)
    refine (toFinite _).isClosed_biUnion fun k _ => ?_
    rw [← (L.periodic k).image_Icc one_pos 0]
    exact (isCompact_Icc.image (L.smooth k).continuous).isClosed
  have hJK : ∀ τ ∈ Icc t₀ u, C τ ∉ K := by
    rintro τ hτ (hk | ⟨s, hs, e⟩)
    · obtain ⟨k, hk, s, e⟩ := mem_iUnion₂.1 hk
      exact hk (L.eq_imp k i s τ e).1
    · obtain ⟨-, j, hj⟩ := L.eq_imp i i s τ e
      have a' : (j : ℝ) < 0 := by linarith [hs.1, hτ.2]
      have b' : (-1 : ℝ) < j := by linarith [hs.2, hτ.1]
      have a'' : j < 0 := by exact_mod_cast a'
      have b'' : -1 < j := by exact_mod_cast b'
      omega
  set Φ := arcPoint C X Y
  have hΦ : Continuous Φ := (contDiff_arcPoint hC hX hY).continuous
  have hΦ0 : ∀ t, Φ (t, 0) = C t := fun t => by simp [Φ, arcPoint]
  -- the middle stays off the disc
  set D : Set E := {x | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ (1 + η) ^ 2}
  have hD : IsClosed D := (isClosed_eq (f := fun x : E => x 2) (g := fun _ => 0) (by fun_prop)
    continuous_const).inter (isClosed_le (f := fun x : E => x 0 ^ 2 + x 1 ^ 2)
      (g := fun _ => (1 + η) ^ 2) (by fun_prop) continuous_const)
  have hmid : ∀ τ ∈ Icc (t₀ + c / 16) (u - c / 16), C τ ∉ D := by
    rintro τ hτ ⟨hz, hr⟩
    have hs : straight 0 = 1 := Complex.ext rfl (zero_div 2)
    rcases hη _ (mem_iUnion.2 ⟨i, τ, rfl⟩) hz hr with e | e
    · have e' : C τ = C t₀ := by
        show L.curve i τ = L.curve i t₀; rw [e, h.first_apply (by simp; positivity)]; simp [hs]
      have := h.injOn_arc ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        ⟨by linarith, by linarith⟩ e'
      linarith [hτ.1]
    · have e' : C τ = C u := by
        show L.curve i τ = L.curve i u; rw [e, hu, h.second_apply (by simp; positivity)]; simp [hs]
      have := h.injOn_arc ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        ⟨by linarith, by linarith⟩ e'
      linarith [hτ.2]
  -- the radius
  set G : Set (ℝ × ℂ) := {p | triple (arcVelocity C X Y p) (X p.1) (Y p.1) ≠ 0}
  have hG : IsOpen G := by
    have hd : ∀ {Z : ℝ → E}, ContDiff ℝ ∞ Z → Continuous fun p : ℝ × ℂ => deriv Z p.1 :=
      fun hZ => (hZ.continuous_deriv (by simp)).comp continuous_fst
    have hv : Continuous (arcVelocity C X Y) :=
      ((hd hC).sub ((Complex.continuous_re.comp continuous_snd).smul (hd hX))).sub
        ((Complex.continuous_im.comp continuous_snd).smul (hd hY))
    refine isOpen_ne_fun ?_ continuous_const
    simp only [triple_def]
    fun_prop
  obtain ⟨O, hO, hKO, hOV⟩ := mem_nhdsSet_iff_exists.1 hV
  obtain ⟨_, v₁, -, hv₁, hu₁, h0₁, h₁⟩ := generalized_tube_lemma (s := Icc t₀ u)
    (t := ({0} : Set ℂ)) isCompact_Icc isCompact_singleton
    ((hO.inter (hK.isOpen_compl.preimage hΦ)).inter hG) (by
      rintro ⟨τ, w⟩ ⟨hτ, rfl : w = 0⟩
      refine ⟨⟨hKO ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, rfl⟩,
        by simpa [hΦ0] using hJK τ hτ⟩, ?_⟩
      intro e
      have := hpos τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      simp [arcVelocity] at e
      simp [e] at this)
  obtain ⟨_, v₂, -, hv₂, hu₂, h0₂, h₂⟩ := generalized_tube_lemma
    (s := Icc (t₀ + c / 16) (u - c / 16)) (t := ({0} : Set ℂ)) isCompact_Icc
    isCompact_singleton (hD.isOpen_compl.preimage hΦ) (by
      rintro ⟨τ, w⟩ ⟨hτ, rfl : w = 0⟩
      simpa [hΦ0] using hmid τ hτ)
  obtain ⟨v₃, hv₃, h0₃, u₃, hu₃, h₃⟩ : ∃ v₃ : Set ℂ, IsOpen v₃ ∧ (0 : ℂ) ∈ v₃ ∧
      ∃ u₃ : Set ℝ, Icc a b ⊆ u₃ ∧ u₃ ×ˢ v₃ ⊆ O := by
    obtain ⟨u', v', -, hv', hu', h0', h'⟩ :=
      generalized_tube_lemma isCompact_Icc isCompact_singleton hO hKO
    exact ⟨v', hv', h0' rfl, u', hu', h'⟩
  obtain ⟨ρ, hρ, hρv⟩ := Metric.isOpen_iff.1 ((hv₁.inter hv₂).inter hv₃) 0
    ⟨⟨h0₁ rfl, h0₂ rfl⟩, h0₃⟩
  refine ⟨X, Y, ρ, hρ, hX, hY, hXY₀, hXY₁, hVi.mono fun p hp => ?_,
    fun τ hτ w hw => ?_⟩
  · exact hOV (@h₁ p ⟨hu₁ hp.1, (hρv hp.2).1.1⟩).1.1
  obtain ⟨⟨hwO, hwK⟩, hwG⟩ := @h₁ (τ, w) ⟨hu₁ hτ, (hρv hw).1.1⟩
  refine ⟨hwG, fun himg => ?_, fun hlo hhi hz => not_le.1 fun hr => ?_⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 himg
    obtain ⟨s, hs⟩ := hk
    obtain rfl : k = i := by
      by_contra hki
      exact hwK (.inl (mem_iUnion₂.2 ⟨k, hki, s, hs⟩))
    obtain ⟨s', hs', hss⟩ := (L.periodic k).exists_mem_Ico one_pos s a
    rcases le_or_gt s' b with hsb | hsb
    · have := hVi (hOV hwO) (hOV (@h₃ (s', 0) ⟨hu₃ ⟨hs'.1, hsb⟩, h0₃⟩))
        (hs.symm.trans (hss.trans (hΦ0 s').symm))
      exact congrArg Prod.snd this
    · exact (hwK (.inr ⟨s', ⟨hsb.le, hs'.2.le⟩, hss.symm.trans hs⟩)).elim
  · by_cases h0 : τ < t₀ + c / 16
    · obtain ⟨eX, eY⟩ := hXY₀ τ h0.le
      rw [arcPoint, eX, eY, hCdef,
        h.first_apply (abs_le.2 ⟨by linarith, by linarith⟩)] at hz
      simp [point] at hz
      rcases hz with hz | hz
      · linarith
      · linarith
    by_cases h1 : u - c / 16 < τ
    · obtain ⟨eX, eY⟩ := hXY₁ τ h1.le
      rw [arcPoint, eX, eY, hCdef,
        h.second_apply (abs_le.2 ⟨by linarith, by linarith⟩)] at hz
      simp [point] at hz
      rcases hz with hz | hz
      · linarith
      · linarith
    exact @h₂ (τ, w) ⟨hu₂ ⟨not_lt.1 h0, not_lt.1 h1⟩, (hρv hw).1.2⟩ ⟨hz, hr⟩

end IsCrossingPosition

end Canon.CassonHeegaard

end
