/-
Curves near embedded polygons in regular position give links with generic projections.
-/
import Canon.Lemmas.LowDimensionalTopology.Moves.EventCount
import Canon.Lemmas.LowDimensionalTopology.Moves.LoopRate
import Canon.Lemmas.LowDimensionalTopology.Moves.PolygonDoubles
import Canon.Lemmas.LowDimensionalTopology.Moves.RoundedFamily
import Canon.Lemmas.Reidemeister.RegularStability
import Canon.Lemmas.Reidemeister.RobustEmbedding

/-!
# Links and generic projections from curves near polygons

Curves near polygons meet only near the points where the polygons meet, and are embedded round
every vertex at which the polygon does not fold back.  So they are links if the polygons are
embedded, and have generic projections if these are in regular position.  Small roundings of near
polygons are such curves.

## Main results

* `LowDimensionalTopology.exists_isNearPolygon_roundedCurve`: small roundings of near polygons are near.
* `LowDimensionalTopology.exists_link_of_isNearPolygon`: near embedded polygons there are only links.
* `LowDimensionalTopology.exists_isGeneric_of_regular`: near regular shadows there are only generic curves.
* `LowDimensionalTopology.exists_forall_planeIsotopic`: roundings of near configurations are plane isotopic.
-/

open Set Reidemeister Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace LowDimensionalTopology

variable {κ : Type*} {m k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Rounding is additive in the configuration. -/
theorem roundedCurve_add (ε : ℝ) (v w : κ × ZMod m → E) (i : κ) (x : ℝ) :
    roundedCurve ε (v + w) i x = roundedCurve ε v i x + roundedCurve ε w i x := by
  simp only [roundedCurve, cornerArc, Pi.add_apply]
  module

/-- Rounding commutes with scalar multiples. -/
theorem roundedCurve_smul (ε r : ℝ) (v : κ × ZMod m → E) (i : κ) (x : ℝ) :
    roundedCurve ε (r • v) i x = r • roundedCurve ε v i x := by
  simp only [roundedCurve, cornerArc, Pi.smul_apply]
  module

/-- Rounding commutes with linear maps. -/
theorem roundedCurve_map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : E →L[ℝ] F)
    (ε : ℝ) (v : κ × ZMod m → E) (i : κ) (x : ℝ) :
    φ (roundedCurve ε v i x) = roundedCurve ε (fun a => φ (v a)) i x := by
  simp only [roundedCurve, cornerArc, map_add, map_sub, map_smul]

/-- A polygon moves by at most as much as its vertices. -/
theorem norm_polyCurve_sub_polyCurve_le {v w : κ × ZMod m → E} {d : ℝ} (h : ∀ a, ‖w a - v a‖ ≤ d)
    (i : κ) (x : ℝ) : ‖polyCurve w i x - polyCurve v i x‖ ≤ d := by
  rw [polyCurve_eq_edgePoint, polyCurve_eq_edgePoint]
  simp only [edgePoint]
  set a : κ × ZMod m := (i, (⌊x⌋ : ℤ))
  have hs := Int.fract_nonneg x
  have hs' := (Int.fract_lt_one x).le
  rw [show ∀ p q p' q' : E, (1 - Int.fract x) • p + Int.fract x • q -
      ((1 - Int.fract x) • p' + Int.fract x • q') =
      (1 - Int.fract x) • (p - p') + Int.fract x • (q - q') from fun _ _ _ _ => by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs,
    abs_of_nonneg (by linarith : 0 ≤ 1 - Int.fract x)]
  nlinarith [mul_le_mul_of_nonneg_left (h a) (by linarith : 0 ≤ 1 - Int.fract x),
    mul_le_mul_of_nonneg_left (h (cyclicNext κ m a)) hs]

/-- **Small roundings of near configurations are near the polygons.** -/
theorem exists_isNearPolygon_roundedCurve [Finite κ] [NeZero m] (v : κ × ZMod m → E) {η : ℝ}
    (hη : 0 < η) : ∃ δ > 0, ∀ ε ∈ Ioo (0 : ℝ) δ, ∀ w : κ × ZMod m → E,
      (∀ a, ‖w a - v a‖ < δ) → IsNearPolygon η v (roundedCurve ε w) := by
  obtain ⟨M, hM, hMle⟩ := exists_pos_forall_ge_of_finite fun a : κ × ZMod m =>
    ‖v (cyclicNext κ m a) - v a‖
  refine ⟨min (min (1 / 4) (η / 4)) (η / (8 * (M + 1))), by positivity, fun ε ⟨hε, hεδ⟩ w hw => ?_⟩
  obtain ⟨⟨hε4, hεη⟩, hεM⟩ := (lt_min_iff.1 hεδ).imp_left lt_min_iff.1
  set δ := min (min (1 / 4) (η / 4)) (η / (8 * (M + 1)))
  have hδ4 : δ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδη : δ ≤ η / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hd : ∀ a b, ‖(w a - w b) - (v a - v b)‖ ≤ η := fun a b => by
    rw [show (w a - w b) - (v a - v b) = (w a - v a) - (w b - v b) by abel]
    linarith [norm_sub_le (w a - v a) (w b - v b), hw a, hw b]
  have straight : ∀ i (x : ℝ), η ≤ x - ⌊x⌋ → η ≤ ⌊x⌋ + 1 - x →
      ‖deriv (roundedCurve ε w i) x -
        (v (i, ((⌊x⌋ + 1 : ℤ) : ZMod m)) - v (i, (⌊x⌋ : ℤ)))‖ ≤ η := by
    intro i x h1 h2
    rw [(hasDerivAt_roundedCurve_of_le hε hε4.le w i ?_).deriv]
    · exact hd _ _
    rw [abs_sub_round_eq_min, ← Int.self_sub_floor]
    exact le_min (by linarith) (by linarith)
  refine ⟨fun i => (contDiff_roundedCurve hε hε4.le w i).of_le (by simp),
    periodic_roundedCurve ε w, fun i x => ?_, fun i K x hx => ?_, fun i K x hx => ?_⟩
  · have hwM : ∀ l : ℤ, ‖w (i, ((l + 1 : ℤ) : ZMod m)) - w (i, (l : ZMod m))‖ ≤ M + 1 := fun l => by
      have h1 := norm_le_norm_sub_add (w (i, ((l + 1 : ℤ) : ZMod m)) - w (i, (l : ZMod m)))
        (v (i, ((l + 1 : ℤ) : ZMod m)) - v (i, (l : ZMod m)))
      have h2 : ‖v (i, ((l + 1 : ℤ) : ZMod m)) - v (i, (l : ZMod m))‖ ≤ M := by
        simpa [cyclicNext] using hMle (i, (l : ZMod m))
      have h3 : ‖(w (i, ((l + 1 : ℤ) : ZMod m)) - w (i, (l : ZMod m))) -
          (v (i, ((l + 1 : ℤ) : ZMod m)) - v (i, (l : ZMod m)))‖ ≤ 2 * δ := by
        rw [show ∀ p q p' q' : E, p - q - (p' - q') = (p - p') - (q - q') from
          fun _ _ _ _ => by abel]
        linarith [norm_sub_le (w (i, ((l + 1 : ℤ) : ZMod m)) - v (i, ((l + 1 : ℤ) : ZMod m)))
          (w (i, (l : ZMod m)) - v (i, (l : ZMod m))), hw (i, ((l + 1 : ℤ) : ZMod m)),
          hw (i, (l : ZMod m))]
      linarith
    have h1 := norm_roundedCurve_sub_polyCurve_le (x := x) hε hwM
    have h2 := norm_polyCurve_sub_polyCurve_le (fun a => (hw a).le) i x
    have h3 : 8 * (M + 1) * ε ≤ η := by
      rw [mul_comm]
      exact ((lt_div_iff₀ (by positivity)).1 hεM).le
    linarith [norm_sub_le_norm_sub_add_norm_sub (roundedCurve ε w i x) (polyCurve w i x)
      (polyCurve v i x)]
  · have hK : ⌊x⌋ = K := Int.floor_eq_iff.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    subst hK
    exact straight i x (by linarith [hx.1]) (by linarith [hx.2])
  · by_cases hnear : |x - K| < 3 / 4
    · have hnh : ∀ᶠ y : ℝ in 𝓝 x, |y - K| < 3 / 4 :=
        (isOpen_lt ((continuous_id.sub continuous_const).abs) continuous_const).mem_nhds hnear
      have hd' := ((hasDerivAt_cornerArc ε (w (i, (K : ZMod m)))
        (w (i, (K : ZMod m)) - w (i, ((K - 1 : ℤ) : ZMod m)))
        (w (i, ((K + 1 : ℤ) : ZMod m)) - w (i, (K : ZMod m))) (x - K)).comp_sub_const x (K : ℝ)
        ).congr_of_eventuallyEq (hnh.mono fun y hy => roundedCurve_eq_cornerArc hε hε4.le hy)
      have hs := cornerRamp_slope_mem ε (x - K)
      refine ⟨_, ⟨_, _, by linarith [hs.2], hs.1, sub_add_cancel 1 _, rfl⟩, ?_⟩
      rw [hd'.deriv, show ∀ (p : ℝ) (e f e' f' : E), (1 - p) • e + p • f - ((1 - p) • e' + p • f') =
        (1 - p) • (e - e') + p • (f - f') from fun _ _ _ _ _ => by module]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs.1,
        abs_of_nonneg (by linarith [hs.2] : 0 ≤ 1 - (1 + HandleCalculus.softSign ε (x - K)) / 2)]
      nlinarith [hd (i, (K : ZMod m)) (i, ((K - 1 : ℤ) : ZMod m)),
        hd (i, ((K + 1 : ℤ) : ZMod m)) (i, (K : ZMod m)), hs.1, hs.2]
    · rcases le_abs.1 (not_lt.1 hnear) with h | h
      · have hK : ⌊x⌋ = K := Int.floor_eq_iff.2 ⟨by linarith, by linarith [hx.2]⟩
        subst hK
        exact ⟨_, right_mem_segment ℝ _ _, straight i x (by linarith [hx.2]) (by linarith [hx.2])⟩
      · have hK : ⌊x⌋ = K - 1 :=
          Int.floor_eq_iff.2 ⟨by push_cast; linarith [hx.1], by push_cast; linarith⟩
        have := straight i x (by rw [hK]; push_cast; linarith [hx.1])
          (by rw [hK]; push_cast; linarith [hx.1])
        rw [hK, sub_add_cancel] at this
        exact ⟨_, left_mem_segment ℝ _ _, this⟩

/-- At a vertex of an embedded polygon zero is on no segment between the two edge vectors. -/
theorem zero_notMem_segment_of_isEmbedded {v : κ × ZMod m → E}
    (he : IsEmbedded (cyclicNext κ m) v) (i : κ) (K : ℤ) :
    (0 : E) ∉ segment ℝ (v (i, (K : ZMod m)) - v (i, ((K - 1 : ℤ) : ZMod m)))
      (v (i, ((K + 1 : ℤ) : ZMod m)) - v (i, (K : ZMod m))) := by
  set a : κ × ZMod m := (i, ((K - 1 : ℤ) : ZMod m))
  set b : κ × ZMod m := (i, (K : ZMod m))
  have hna : cyclicNext κ m a = b := by simp [a, b, cyclicNext]
  have hnb : cyclicNext κ m b = (i, ((K + 1 : ℤ) : ZMod m)) := by simp [b, cyclicNext]
  rw [← hnb, ← hna]
  rintro ⟨p, w, hp, hw, hpw, h0⟩
  rcases hw.eq_or_lt with rfl | hw
  · rw [zero_smul, add_zero, show p = 1 by linarith, one_smul, sub_eq_zero] at h0
    exact he.ne_next a h0.symm
  rcases hp.eq_or_lt with rfl | hp
  · rw [zero_smul, zero_add, show w = 1 by linarith, one_smul, sub_eq_zero, hna] at h0
    exact he.ne_next b h0.symm
  have e : edgePoint (cyclicNext κ m) v a (1 - p / 2) = edgePoint (cyclicNext κ m) v b (w / 2) := by
    rw [edgePoint_eq_add, edgePoint_eq_add]
    rw [hna] at h0 ⊢
    linear_combination (norm := module) (-(1 / 2 : ℝ)) • h0
  linarith [(he a b _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩ e).2]

/-- **Near embedded polygons there are only links.** -/
theorem exists_link_of_isNearPolygon [NeZero m] {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    (he : IsEmbedded (cyclicNext (Fin k) m) v) :
    ∃ η > 0, ∀ c, IsNearPolygon η v c → (∀ i, ContDiff ℝ ∞ (c i)) →
      ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k,
        ∀ i t, L i t = c i (t * (m / (2 * Real.pi))) := by
  obtain ⟨η₁, hη₁, hwin⟩ := exists_injOn_vertices v (fun _ => False)
    fun i K _ => zero_notMem_segment_of_isEmbedded he i K
  obtain ⟨η₂, hη₂, hnear⟩ := exists_double_near v (ρ := 1 / 16) (by norm_num)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun c hc hsm => ?_⟩
  have hw := fun i K => hwin c (hc.mono (min_le_left _ _)) i K not_false
  refine ⟨Knot.Link.ofContDiff (fun i t => c i (t * (m / (2 * Real.pi))))
    (fun i => (hsm i).comp (contDiff_id.mul contDiff_const))
    (fun i t => by
      simp only
      rw [add_mul, show 2 * Real.pi * ((m : ℝ) / (2 * Real.pi)) = m by field_simp]
      exact hc.periodic i _)
    (fun i t => ?_) (fun i j σ τ hst => (sameParam_rate_iff (m := m) i j σ τ).1 ?_),
    fun i t => Knot.Link.ofContDiff_apply ..⟩
  · rw [deriv_comp_rate _ t ((hsm i).differentiable (by simp) _)]
    have hr := abs_le.1 (abs_sub_round (t * ((m : ℝ) / (2 * Real.pi))))
    exact smul_ne_zero rate_pos.ne' ((hw i (round (t * ((m : ℝ) / (2 * Real.pi))))).2 _
      ⟨by linarith, by linarith⟩)
  set x := σ * ((m : ℝ) / (2 * Real.pi))
  set y := τ * ((m : ℝ) / (2 * Real.pi))
  obtain ⟨x', y', hx, hy, e⟩ := hnear c (hc.mono (min_le_right _ _)) i j x y hst
  rw [polyCurve_eq_edgePoint, polyCurve_eq_edgePoint] at e
  obtain ⟨e₁, e₂⟩ := he _ _ _ ⟨Int.fract_nonneg x', Int.fract_lt_one x'⟩ _
    ⟨Int.fract_nonneg y', Int.fract_lt_one y'⟩ e
  obtain ⟨rfl, n, hn⟩ := sameParam_of_edge e₁ e₂
  have hr := abs_le.1 (abs_sub_round x')
  obtain ⟨hx₁, hx₂⟩ := abs_lt.1 hx
  obtain ⟨hy₁, hy₂⟩ := abs_lt.1 hy
  refine ⟨rfl, n, ?_⟩
  linarith [(hw i (round x')).1 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (hst.trans ((hc.periodic i).int_mul n y).symm)]

/-- **Near a regular shadow there are only curves in general position.** -/
theorem exists_isGeneric_of_regular [NeZero m] {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    (hv : Regular (cyclicNext (Fin k) m) v) :
    ∃ η > 0, ∀ c : Fin k → ℝ → EuclideanSpace ℝ (Fin 2),
      IsNearPolygon η (fun a => shadowL (v a)) c →
        IsGeneric (2 * Real.pi) fun i t => c i (t * (m / (2 * Real.pi))) := by
  have hP := regular_iff_projRegular.1 hv
  have hF : ∀ a, ¬ False → NoFold shadowL (cyclicNext (Fin k) m) v a := fun a _ => hP.noFold a
  obtain ⟨η₁, hη₁, h₁⟩ := exists_double_cases shadowL v (fun _ _ => False) (fun _ => False)
    (fun a b _ => hP.1 a b) hF one_pos
  obtain ⟨η₂, hη₂, h₂⟩ := exists_triple_cases shadowL v (fun _ => False) hF one_pos
  obtain ⟨η₃, hη₃, h₃⟩ := exists_deriv_cases shadowL v (fun _ => False) hF
  refine ⟨min η₁ (min η₂ η₃), lt_min hη₁ (lt_min hη₂ hη₃), fun c hc => ?_⟩
  have hc₁ := hc.mono (min_le_left _ _)
  have hc₂ := hc.mono ((min_le_right _ _).trans (min_le_left _ _))
  have hc₃ := hc.mono ((min_le_right _ _).trans (min_le_right _ _))
  refine isGeneric_comp_rate ⟨Nat.cast_pos.2 (NeZero.pos m), hc.contDiff, hc.periodic,
    fun i x => (h₃ c hc₃ i x).resolve_right not_false, fun i j x y h => ?_,
    fun i j l x y z e₁ e₂ => ?_⟩
  · rcases h₁ c hc₁ i j x y h.1 h.2 with h | ⟨_, _, -, -, -, -, h⟩ | ⟨_, _, -, h, -⟩
    exacts [h, h.elim, h.elim]
  · by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨n₁, n₂, n₃⟩ := hcon
    rcases h₂ c hc₂ i j l x y z e₁ e₂ n₁ n₂ n₃ with
      ⟨x', y', z', -, -, -, d₁, d₂, n₁, n₂, n₃⟩ |
        ⟨_, _, ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩⟩
    · rw [polyCurve_map, polyCurve_map] at d₁ d₂
      have hI : ∀ x : ℝ, Int.fract x ∈ Ico (0 : ℝ) 1 := fun x =>
        ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
      have same : ∀ {p q : Fin k × ZMod m} {s t : ℝ}, s ∈ Ico (0 : ℝ) 1 → t ∈ Ico (0 : ℝ) 1 →
          shadowL (edgePoint (cyclicNext (Fin k) m) v p s) =
            shadowL (edgePoint (cyclicNext (Fin k) m) v q t) → p = q → s = t := by
        rintro p q s t hs ht h rfl
        exact ((hP.1 p p s hs t ht h).resolve_right (not_crosses_self v p)).2
      rcases hv.triple _ _ _ _ (hI x') _ (hI y') _ (hI z') (shadowEq_iff_shadowL.2 d₁)
        (shadowEq_iff_shadowL.2 (d₁.trans d₂)) with h | h | h
      · exact n₁ (sameParam_of_edge h (same (hI _) (hI _) d₁ h))
      · exact n₃ (sameParam_of_edge h (same (hI _) (hI _) (d₁.trans d₂) h))
      · exact n₂ (sameParam_of_edge h (same (hI _) (hI _) d₂ h))
    all_goals exact h

/-- A linear map takes near curves to curves near the image polygons. -/
theorem IsNearPolygon.map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {η : ℝ}
    {v : κ × ZMod m → E} {c : κ → ℝ → E} (h : IsNearPolygon η v c) (φ : E →L[ℝ] F) :
    IsNearPolygon (max η (‖φ‖ * η)) (fun a => φ (v a)) fun i x => φ (c i x) := by
  have hη : η ≤ max η (‖φ‖ * η) := le_max_left _ _
  have bd : ∀ z : E, ‖z‖ ≤ η → ‖φ z‖ ≤ max η (‖φ‖ * η) := fun z hz =>
    ((φ.le_opNorm z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))).trans (le_max_right _ _)
  have hd : ∀ i x, deriv (fun x => φ (c i x)) x = φ (deriv (c i) x) := fun i x =>
    (φ.hasFDerivAt.comp_hasDerivAt x
      ((h.contDiff i).differentiable one_ne_zero x).hasDerivAt).deriv
  refine ⟨fun i => φ.contDiff.comp (h.contDiff i), fun i x => congrArg φ (h.periodic i x),
    fun i x => ?_, fun i K x hx => ?_, fun i K x hx => ?_⟩
  · have e : polyCurve (fun a => φ (v a)) i x = φ (polyCurve v i x) := by
      simp [polyCurve_eq_edgePoint, edgePoint]
    rw [e, ← map_sub]
    exact bd _ (h.norm_sub_le i x)
  · rw [hd, ← map_sub, ← map_sub]
    exact bd _ (h.deriv_edge i K x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  · obtain ⟨w, ⟨p, q, hp, hq, hpq, rfl⟩, hw⟩ :=
      h.deriv_vertex i K x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine ⟨_, ⟨p, q, hp, hq, hpq, rfl⟩, ?_⟩
    rw [hd, ← map_sub, ← map_sub, ← map_smul, ← map_smul, ← map_add, ← map_sub]
    exact bd _ hw

/-- Small roundings near an embedded configuration in regular position are links with diagrams. -/
theorem exists_forall_link_roundedCurve [NeZero m]
    {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)} (he : IsEmbedded (cyclicNext (Fin k) m) v)
    (hv : Regular (cyclicNext (Fin k) m) v) :
    ∃ δ > 0, δ ≤ 1 / 4 ∧ ∀ ε ∈ Ioo (0 : ℝ) δ, ∀ w : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3),
      (∀ a, ‖w a - v a‖ < δ) →
      ∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
        (D : Diagram.PlaneDiagram k),
        (∀ i t, L i t = roundedCurve ε w i (t * (m / (2 * Real.pi)))) ∧ D.IsProjectionOf L := by
  obtain ⟨η₁, hη₁, hlink⟩ := exists_link_of_isNearPolygon he
  obtain ⟨η₂, hη₂, hgen⟩ := exists_isGeneric_of_regular hv
  set C := ‖(shadowL : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖
  set η := min η₁ (η₂ / (C + 1))
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hnear⟩ := exists_isNearPolygon_roundedCurve v hη
  refine ⟨min δ (1 / 4), by positivity, min_le_right _ _, fun ε hε w hw => ?_⟩
  obtain ⟨hεδ, hε4⟩ := lt_min_iff.1 hε.2
  have hN := hnear ε ⟨hε.1, hεδ⟩ w fun a => (hw a).trans_le (min_le_left _ _)
  obtain ⟨L, hL⟩ := hlink _ (hN.mono (min_le_left _ _)) fun i =>
    contDiff_roundedCurve hε.1 hε4.le w i
  have hle : max η (C * η) ≤ η₂ := by
    have h1 : η * (C + 1) ≤ η₂ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h2 : 0 ≤ C := norm_nonneg _
    exact max_le (by nlinarith) (by linarith)
  obtain ⟨D, hD⟩ := Moves.exists_diagram_of_isGeneric L (by
    simpa only [hL, ← shadowL_eq_vertProj] using hgen _ ((hN.map shadowL).mono hle))
  exact ⟨L, D, hL, hD⟩

/-- **Roundings of near configurations are plane isotopic.** -/
theorem exists_forall_planeIsotopic [NeZero m]
    {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)} (he : IsEmbedded (cyclicNext (Fin k) m) v)
    (hv : Regular (cyclicNext (Fin k) m) v) :
    ∃ δ > 0, ∀ w : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3), (∀ a, ‖w a - v a‖ < δ) →
      ∀ D D' : Diagram.PlaneDiagram k, IsRoundingOf D v → IsRoundingOf D' w →
        D.PlaneIsotopic D' := by
  obtain ⟨δ, hδ, hδ4, hex⟩ := exists_forall_link_roundedCurve he hv
  refine ⟨δ, hδ, fun w hw D D' ⟨ε₁, hε₁, hD⟩ ⟨ε₂, hε₂, hD'⟩ => ?_⟩
  obtain ⟨ε, hε, hlt⟩ := exists_between (lt_min hδ (lt_min hε₁ hε₂))
  obtain ⟨hl, hl₁, hl₂⟩ := (lt_min_iff.1 hlt).imp_right lt_min_iff.1
  obtain ⟨L, E, hL, hE, hiso⟩ := hD ε ⟨hε, hl₁⟩
  obtain ⟨L', E', hL', hE', hiso'⟩ := hD' ε ⟨hε, hl₂⟩
  set r : ℝ → ℝ := fun t => Real.smoothTransition t
  have hmid : ∀ t a, ‖((1 - r t) • v + r t • w) a - v a‖ < δ := fun t a => by
    rw [show ((1 - r t) • v + r t • w) a - v a = r t • (w a - v a) by
      simp only [Pi.add_apply, Pi.smul_apply]; module, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one t)).trans_lt (hw a)
  choose F G hF hG using fun t => hex ε ⟨hε, hl⟩ ((1 - r t) • v + r t • w) (hmid t)
  have hsmooth : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2 := fun i => by
    have h0 : ∀ z : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3),
        ContDiff ℝ ∞ fun p : ℝ × ℝ => roundedCurve ε z i (p.2 * (m / (2 * Real.pi))) := fun z =>
      (contDiff_roundedCurve hε (hl.le.trans hδ4) z i).comp (contDiff_snd.mul contDiff_const)
    have hr : ContDiff ℝ ∞ fun p : ℝ × ℝ => r p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    simp only [hF, roundedCurve_add, roundedCurve_smul]
    exact ((contDiff_const.sub hr).smul (h0 v)).add (hr.smul (h0 w))
  have key := Diagram.numberedIsotopic_of_family F hsmooth zero_le_one G fun t _ => hG t
  have e₀ : F 0 = L := Knot.Link.ext fun j t => by
    rw [hF, hL]; simp [r, Real.smoothTransition.zero]
  have e₁ : F 1 = L' := Knot.Link.ext fun j t => by
    rw [hF, hL']; simp [r, Real.smoothTransition.one]
  have p₀ : (G 0).IsProjectionOf L := e₀ ▸ hG 0
  have p₁ : (G 1).IsProjectionOf L' := e₁ ▸ hG 1
  rw [p₀.diagram_eq hE, p₁.diagram_eq hE'] at key
  exact hiso.trans ((Diagram.PlaneDiagram.NumberedIsotopic.planeIsotopic key).trans hiso'.symm)

end LowDimensionalTopology
