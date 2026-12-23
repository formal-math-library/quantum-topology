/-
The surface of a holomorphic disc near the edges of the pages and behind them, in the coordinate on
a wide strip.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeTuples
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeWinding
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndEdge
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageLifts
import Canon.Lemmas.SeibergWitten.VortexSurface.WallChart

/-!
# Sheets near the edges

Near an edge of the pages the surface of a holomorphic disc has one sheet for each curve. It runs on
behind the edge, along the lines and the ray of a handle, up to a barrier. We give it in the
coordinate on a wide strip. On the ray it is the same for all discs.

## Main definitions

* `SeibergWitten.HeegaardPlug.DiscSetting.EdgeSheet`: the sheets.

## Main results

* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_edgeSheet`
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.Orientation FloerAnalysis.TR
open HeegaardFloer MeasureTheory Metric SeibergWitten.DiscSurface SeibergWitten.VortexSurface Set
open SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ComplexConjugate ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The coordinates on the wide strip and on the disc, from an edge on. -/
theorem edgeCoord_place {c μ : ℝ} (h : 0 < c + 2 * μ) (σ : ℝ) (z : ℂ) :
    edgeCoord σ ((c * z + μ) / (c + 2 * μ : ℝ)) =
      (μ + c * (edgeCoord σ z).re + (c * z.im : ℝ) * I) / (c + 2 * μ : ℝ) := by
  have h1 : ((c + 2 * μ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h.ne'
  obtain ⟨w, hw⟩ : ∃ w, w = (c * z + μ) / (c + 2 * μ : ℝ) := ⟨_, rfl⟩
  rw [← hw, eq_div_iff h1]
  rw [eq_div_iff h1] at hw
  have h2 := congrArg re hw
  have h3 := congrArg im hw
  simp only [re_mul_ofReal, im_mul_ofReal, add_re, add_im, re_ofReal_mul, im_ofReal_mul, ofReal_re,
    ofReal_im, add_zero] at h2 h3
  apply Complex.ext
  · simp only [edgeCoord, re_mul_ofReal, add_re, re_ofReal_mul, ofReal_re, I_re, mul_zero, add_zero]
    linear_combination -σ * h2
  · simpa [edgeCoord] using h3

/-- A sheet on the ray of a handle, as a function of the time in units of the scale: the distance
`radius` from the zero, a frame of the normal planes, and the coefficients of the wall. -/
structure RaySheet (w d : ℝ) where
  /-- The distance from the zero. -/
  radius : ℝ → ℝ
  strictMono_radius : StrictMono radius
  /-- The frame of the normal planes. -/
  frame : Handle w d → ℝ → ℂ →L[ℝ] ℂ
  /-- The mass of the wall. -/
  mass : Handle w d → ℝ → ℝ
  /-- The shear of the wall. -/
  shear : Handle w d → ℝ → ℝ

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ t : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {X : Fin g ⊕ Fin g → ℂ → ℂ}

/-- **The sheet of a disc near the edge `j`** of the pages and behind it, in the coordinate on a
wide strip. It begins at the distance `ℓ / 4` before the edge and runs along the lines and the ray
of the handle, past a barrier of the height `h` between `back` and `front`. At `back` its distance
from the zero is `r₀`. -/
structure DiscSetting.EdgeSheet (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t)
    (R : RaySheet w d) (K₀ h r₀ : ℝ) (j : Fin g ⊕ Fin g) where
  /-- The points of the sheet. -/
  map : ℂ → ℝ × M
  /-- The frame of the normal planes. -/
  frame : ℂ → ℂ →L[ℝ] ℍ[ℝ]
  /-- The frame of the values of the linearised equation. -/
  value : ℂ → ℂ →L[ℝ] ℍ[ℝ]
  /-- The coefficient of the derivative in the time. -/
  turn : ℂ → ℂ
  /-- The coefficient of order zero. -/
  term : ℂ → ℂ →L[ℝ] ℂ
  /-- The thin layers of the wall. -/
  layer : Set ℝ
  /-- The mass of the wall. -/
  mass : ℂ → ℝ
  /-- The shear of the wall. -/
  shear : ℂ → ℝ
  /-- The beginning of the barrier. -/
  front : ℝ
  /-- The end of the barrier. -/
  back : ℝ
  isCurveChart : IsCurveChart D.field.isFrame D.u D.v D.σ D.form D.spinor D.radius D.foot K₀
    {z | (edgeCoord (zeroSign j) z).re ∈ Ioo (back - 8 * D.μ) (ℓ / 4)} map
    (fun z => (derivMap D.field.frame D.σ (map z)).comp (frame z)) value (fun _ => .mul ℝ ℂ (-I))
    (fun z => .mul ℝ ℂ (turn z)) term
  -- the points
  injOn : InjOn map {z | (edgeCoord (zeroSign j) z).re ∈ Ioo (back - 8 * D.μ) (ℓ / 4)}
  mem_domain (z : ℂ) (hz : (edgeCoord (zeroSign j) z).re ∈ Ioo (back - 8 * D.μ) (ℓ / 4)) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ map z ∧ map z ∈ interior D.domain ∧
      D.σ (map z).1 (map z).2 = 0 ∧ (map z).1 = (1 - 2 * ε) * z.im ∧
      (map z).2 ∈ (D.field.handle j).target ∪
        D.field.line j '' lineDomain δ D.μ (-δ) (D.field.delay j)
  map_eq_page (z : ℂ) (hz : (edgeCoord (zeroSign j) z).re ∈ Ico 0 (ℓ / 4)) :
    map z = F.pageMap (ε + (1 - 2 * ε : ℝ) * z, P j (X j (edgeCoord (zeroSign j)
      (((1 - 2 * ε : ℝ) * z + D.μ) / (1 - 2 * ε + 2 * D.μ : ℝ)))))
  mem_support (z : ℂ) (hz : (edgeCoord (zeroSign j) z).re ∈ Ioo (back - 8 * D.μ) 0) :
    (map z).2 ∈ D.support
  injective_value (z : ℂ) (hz : (edgeCoord (zeroSign j) z).re ∈ Ioo (back - 8 * D.μ) (ℓ / 4)) :
    Function.Injective (value z)
  -- the coefficients
  turn_eq (z : ℂ) (hz : (edgeCoord (zeroSign j) z).re ∈ Ico 0 (ℓ / 4)) : turn z = 1
  norm_turn_sub_le (z : ℂ) (hz : (edgeCoord (zeroSign j) z).re ∈ Ioo (back - 8 * D.μ) (ℓ / 4)) :
    ‖turn z - 1‖ ≤ 1 / 8 ∧ ‖fderiv ℝ turn z I‖ ≤ K₀
  contDiffOn : ContDiffOn ℝ ∞ term
    {z | (edgeCoord (zeroSign j) z).re ∈ Ioo (back - 8 * D.μ) (ℓ / 4)}
  norm_term_sub_le (z : ℂ) (hz : (edgeCoord (zeroSign j) z).re ∈ Ioo (back - 8 * D.μ) (ℓ / 4))
    (y : ℂ) : ‖term z y + I * (zeroSign j * mass z * conj y + 2 * shear z * y.im)‖ ≤ K₀ * ‖y‖
  isWalled (J : Set ℝ) (κ' : ℝ) (hJ : IsOpen J) (hκ' : 0 ≤ κ')
    (h : ∀ x ∈ J, K₀ * Real.exp (-κ / 4 * |x|) ≤ κ') : ∃ S, IsWalled K₀ κ' 1 (4 * D.μ) 1 1
      {z | z.im ∈ J ∧ (edgeCoord (zeroSign j) z).re < ℓ / 4} layer mass shear S
  isBarrier : IsBarrier h (4 * D.μ) univ {x | x < 0 ∧ (edgeCoord (zeroSign j) x).re ∈ layer}
    (fun z => mass (edgeCoord (zeroSign j) z)) front back
  -- on the lines
  line_eq (z : ℂ) (hz : (edgeCoord (zeroSign j) z).re ∈
      Ioo (-D.field.delay j / (1 - 2 * ε)) (ℓ / 4)) :
    let c₁ : ℝ := 1 - 2 * ε
    let ζ := edgeCoord (zeroSign j) z
    let p := edgeTime c₁ ζ
    let V (x : ℝ × ℂ × ℝ) : ℂ × ℝ := if x.2.2 ≤ 0 then (0, 1)
      else (√(turnSq (D.field.turn j x.2) (D.guide j x)))⁻¹ • D.guide j x
    map z = (p.1, D.field.line j (D.curve j p, p.2)) ∧
      mass z = edgeMass c₁ d D.μ (D.field.delay j) (D.field.turn j) (D.curve j) V ζ ∧
      shear z = -zeroSign j * edgeShear c₁ (D.field.turn j) (D.curve j) ζ ∧
      ∀ y : ℂ, tangentVector D.field.frame (map z) (frame z y) =
        ((0, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (D.field.line j) (D.curve j p, p.2)
          (guideFrame (zeroSign j) (D.field.turn j) (D.curve j) V p y, (0 : ℝ))) :
            ℝ × EuclideanSpace ℝ (Fin 3))
  -- on the ray
  front_lt : front < -D.field.delay j / (1 - 2 * ε)
  radius_front : R.radius ((D.field.delay j + (1 - 2 * ε) * front) / D.μ) = b₁
  radius_back : R.radius ((D.field.delay j + (1 - 2 * ε) * back) / D.μ) = r₀
  exists_axis (s r : ℝ) (hr : r ∈ Icc r₀ (H.radius 0)) : ∃ x ∈ Icc back 0,
    map (edgeCoord (zeroSign j) (x + s / (1 - 2 * ε : ℝ) * I)) =
      (s, D.field.handle j (spacePoint (r, 0)))
  ray_eq (z : ℂ) (hz : (edgeCoord (zeroSign j) z).re ∈
      Ioc (back - 8 * D.μ) (-D.field.delay j / (1 - 2 * ε))) :
    let c₁ : ℝ := 1 - 2 * ε
    let τ := (D.field.delay j + c₁ * (edgeCoord (zeroSign j) z).re) / D.μ
    map z = (c₁ * z.im, D.field.handle j (spacePoint (R.radius τ, 0))) ∧
      mass z = c₁ / D.μ * R.mass D.handle τ ∧
      shear z = -zeroSign j * (c₁ / D.μ * R.shear D.handle τ) ∧ turn z = 1 ∧ ∀ y : ℂ,
        term z y = -(I * (zeroSign j * mass z * conj y + 2 * shear z * y.im)) ∧
        (∀ h : ℍ[ℝ], mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) map z (1 : ℂ) =
          tangentVector D.field.frame (map z) h → h * value z y =
            -(imQ (D.v (map z).1 (map z).2) * derivMap D.field.frame D.σ (map z) (frame z y))) ∧
        tangentVector D.field.frame (map z) (frame z y) =
          let y' := R.frame D.handle τ ((D.μ⁻¹ : ℝ) * y)
          ((0, mfderiv (𝓡 3) (𝓡 3) (D.field.handle j) (spacePoint (R.radius τ, 0))
            (spacePoint (y'.re * I, y'.im))) : ℝ × EuclideanSpace ℝ (Fin 3))

variable [RiemannSurface S] [Nonempty S]

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The coordinates of the points near an edge. -/
theorem IsDiscPlan.edgeCoord_mem (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X)
    (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t) (hμ : D.μ ≤ ℓ / 16) (j : Fin g ⊕ Fin g)
    (z : ℂ) : let e := edgeCoord (zeroSign j)
    let c₁ : ℝ := 1 - 2 * ε
    ((e z).re ∈ Ico 0 (ℓ / 4) → (e ((c₁ * z + D.μ) / (c₁ + 2 * D.μ : ℝ))).re ∈ Ioo 0 (ℓ / 2) ∧
      (e ((c₁ * z + D.μ) / (c₁ + 2 * D.μ : ℝ))).re ≤ (e z).re + 2 * D.μ) ∧
    ((e z).re ∈ Ioo (-D.field.delay j / c₁) (ℓ / 4) →
      (D.curve j (edgeTime c₁ (e z)), (edgeTime c₁ (e z)).2) ∈
        lineDomain δ D.μ (-δ) (D.field.delay j)) := by
  intro e c₁
  have hε := hP.mem_Ioc
  have hℓ := hP.edge_mem_Ioc
  have hμ0 := D.pos
  have hc₁ : c₁ = 1 - 2 * ε := rfl
  have hc0 : 1 / 2 ≤ c₁ := by linarith [hε.2]
  have hc1 : c₁ ≤ 1 := by linarith [hε.1]
  have hc2 : 0 < c₁ + 2 * D.μ := by linarith
  have he : e ((c₁ * z + D.μ) / (c₁ + 2 * D.μ : ℝ)) =
      (D.μ + c₁ * (e z).re + (c₁ * z.im : ℝ) * I) / (c₁ + 2 * D.μ : ℝ) := edgeCoord_place hc2 _ z
  have hζ (hz : (e z).re ∈ Ico 0 (ℓ / 4)) :
      (e ((c₁ * z + D.μ) / (c₁ + 2 * D.μ : ℝ))).re ∈ Ioo 0 (ℓ / 2) ∧
        (e ((c₁ * z + D.μ) / (c₁ + 2 * D.μ : ℝ))).re ≤ (e z).re + 2 * D.μ := by
    rw [he, div_ofReal_re, add_re, add_re, re_ofReal_mul, re_ofReal_mul, I_re, mul_zero, add_zero,
      ofReal_re, ofReal_re]
    refine ⟨⟨div_pos (add_pos_of_pos_of_nonneg hμ0 (mul_nonneg (by linarith) hz.1)) hc2,
      (div_lt_iff₀ hc2).2 ?_⟩, (div_le_iff₀ hc2).2 ?_⟩
    · change D.μ + c₁ * (e z).re < _
      nlinarith [hz.2, hℓ.1]
    · change D.μ + c₁ * (e z).re ≤ _
      nlinarith [mul_nonneg hμ0.le hz.1]
  refine ⟨hζ, fun hz => ?_⟩
  have h1 : -c₁ * (e z).re < D.field.delay j := by
    have h1 := (div_lt_iff₀ (by linarith)).1 hz.1
    linarith
  rcases lt_or_ge (e z).re 0 with h2 | h2
  · have h3 : -c₁ * (e z).re ∈ Ioo 0 (D.field.delay j) := ⟨by nlinarith, h1⟩
    obtain ⟨h4, -⟩ := (D.isDiscSection.isGuided.isGuide j).norm_curve_le (c₁ * (e z).im) _
      ⟨h3.1.le, h3.2⟩
    have h5 := (le_add_of_nonneg_right (abs_nonneg _)).trans h4
    have h6 : 0 < K * D.μ := mul_pos (by linarith [hP.one_le_bound]) hμ0
    refine D.isDiscSection.isGuided.mem_lineDomain j _ h3 (h5.trans
      (mul_le_mul_of_nonneg_right ?_ (nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h5) h6)))
    linarith [D.isDiscSection.isGuided.mul_lt]
  · have h3 : -c₁ * (e z).re ∈ Ioc (-ℓ) 0 := by
      constructor <;> nlinarith [hz.2, hℓ.1]
    have h4 := D.isDiscSection.curve_eq j (c₁ * (e z).im) (-c₁ * (e z).re) h3
    have h5 := (hζ ⟨h2, hz.2⟩).1
    replace h5 := (hP.norm_le j _ ⟨h5.1, by linarith [h5.2, hℓ.1]⟩).1
    have h6 : (D.μ - (-c₁ * (e z).re : ℝ) + (c₁ * (e z).im : ℝ) * I) / (c₁ + 2 * D.μ : ℝ) =
        e ((c₁ * z + D.μ) / (c₁ + 2 * D.μ : ℝ)) := by
      rw [he, show (e z).im = z.im from rfl]
      push_cast
      ring
    rw [h6] at h4
    refine ⟨⟨(neg_le_neg hP.edge_le).trans_lt h3.1, h1⟩, ?_⟩
    change |(D.curve j (c₁ * (e z).im, -c₁ * (e z).re)).im| <
      δ * Real.exp (-2 * max (-c₁ * (e z).re) 0 / D.μ)
    rw [h4, max_eq_right h3.2, mul_zero, zero_div, Real.exp_zero, mul_one]
    linarith [hℓ.1, hP.edge_le]

/-- The sheet near an edge, with its frame in coordinates of the pages. -/
private theorem exists_sheet (hw : 0 < w) (hd : 2 < d) (hH : H.HasLongRay l a₀ a₁ b₁) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Icc (a₀ + 9) a₁) (j : Fin g ⊕ Fin g) :
    ∃ R : RaySheet w d, ∀ {K κ ℓ : ℝ} {q : ℂ → SymmetricProductSpace S g}
      {X : Fin g ⊕ Fin g → ℂ → ℂ}, IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X →
      ∃ K₀, 1 ≤ K₀ ∧ ∀ K₁ ≥ K₀, ∀ h, 0 ≤ h → ∃ t₀ > 0, t₀ ≤ ℓ / 16 ∧ ∀ {t : ℝ}
        (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t), t ≤ t₀ →
        ∃ E : D.EdgeSheet R (4 * K₁ ^ 6) h r₀ j,
          let e := edgeCoord (zeroSign j)
          ∀ {y₀ : S} {O : Set ℂ} {f k : ℂ → ℂ}, IsOpen O → (∀ ζ ∈ O, let φ := chartAt ℂ y₀
            (e ζ).re ∈ Ioo 0 ℓ ∧ P j (X j (e ζ)) ∈ φ.source ∧ φ (P j (X j (e ζ))) = f ζ ∧
            DifferentiableAt ℂ f ζ ∧ DifferentiableAt ℝ k ζ ∧ k ζ ≠ 0 ∧ ∀ y : ℂ,
              fderiv ℝ (fun z => φ (P j z)) (X j (e ζ)) (collarFrame (ν j) (X j (e ζ)) (1 * y)) =
                k ζ * y) → ∀ z : ℂ, (e z).re ∈ Ioo 0 (ℓ / 4) →
          let c₁ : ℝ := 1 - 2 * ε
          let ζ := (c₁ * z + D.μ) / (c₁ + 2 * D.μ : ℝ)
          ζ ∈ O → MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
            (F.pageChart ε (chartAt ℂ y₀)) (z, f ζ) → ∀ y : ℂ,
          E.term z y =
            -((c₁ / (c₁ + 2 * D.μ) : ℝ) * ((I * fderiv ℝ k ζ 1 - fderiv ℝ k ζ I) / k ζ) * y) ∧
          mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F.pageChart ε (chartAt ℂ y₀)) (z, f ζ)
            ((0 : ℂ), k ζ * y) = tangentVector D.field.frame (E.map z) (E.frame z y) := by
  obtain ⟨Γ, -, hΓ⟩ := exists_endEdge (o := o) (ι := ι) (a := a) (b := b) (c := c) (T := T) (L := L)
    hw hd H hH.one_le hr₀.1 (hr₀.2.trans_lt hH.lt)
    (by linarith [hH.add_le_tubeLength, hH.nine_le]) hH.speed_eq
    (fun t ht => hH.rate_eq t ⟨ht.1, by linarith [ht.2, hH.nine_le]⟩)
  refine ⟨⟨(Γ j).point, (hΓ j).strictMono, (Γ j).frame, (Γ j).mass, (Γ j).shear⟩,
    fun {K κ ℓ q X} hP => ?_⟩
  have hσ1 := zeroSign_eq j
  have hσ : zeroSign j ^ 2 = 1 := by rcases hσ1 with h | h <;> simp [h]
  obtain ⟨K', α₀, hK', μ₀, hμ₀, key⟩ := (hΓ j).exists_chart (q := q) hP.one_le_bound hP.exponent_pos
    hP.edge_mem_Ioc.1 hP.edge_mem_Ioc.2 hP.edge_le
    (fun z hz => ⟨(hP.collar _ z hz).1, (hP.collar _ z hz).2.1⟩) (hP.isSqueeze _) (hP.contDiffOn _)
    (fun z hz => ⟨(hP.norm_le _ z hz).1, (hP.norm_le _ z hz).2.2⟩)
    (fun z hz => (hP.mem_points_iff _ z hz _).2 ⟨_, rfl, rfl⟩) one_ne_zero norm_one norm_one
    (hσ1.symm.imp (fun h => ⟨h, by simp⟩) fun h => ⟨h, by simp⟩)
  refine ⟨K', hK', fun K₁ hK₁ b₂ hb₂ => ?_⟩
  have hK1 := hK'.trans hK₁
  have hK6 : 1 ≤ K₁ ^ 6 := one_le_pow₀ hK1
  have hKK : K' ≤ 4 * K₁ ^ 6 := by
    have h1 : K₁ ≤ K₁ ^ 6 := le_self_pow₀ hK1 (by norm_num)
    linarith
  have hε := hP.mem_Ioc
  have hℓ := hP.edge_mem_Ioc
  have hδ : 0 < δ := hℓ.1.trans_le hP.edge_le
  refine ⟨min (min μ₀ ε) (min (ℓ / 16) (1 / (b₂ + |α₀| + 1))), lt_min (lt_min hμ₀ hε.1)
    (lt_min (by linarith [hℓ.1]) (by positivity)), (min_le_right _ _).trans (min_le_left _ _),
    fun {t} D ht => ?_⟩
  have hS := D.isDiscSection.isCurveSetting
  have hμ := D.pos
  have hμt := D.le.trans ht
  have hμε : D.μ ≤ ε := hμt.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hμℓ : D.μ ≤ ℓ / 16 := hμt.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hraised : H.IsRaised D.handle r₀ b₁ :=
    { D.isRaised with
      rate_eq := fun t ht => D.isRaised.rate_eq t fun h => ht ⟨hr₀.2.trans h.1, h.2⟩
      form_eq := fun p hp => D.isRaised.form_eq p fun h => hp ⟨hr₀.2.trans h.1, h.2⟩ }
  obtain ⟨F₁, E, B₁, m, c', A₁, A₁', Q, y₀, y₁, hF, hW, hbar, hpage, hframe, hline, haxis, hplace,
    hsurf, hln, hy₀D, -, hy₀, hy₁, hax⟩ := key hμ
      (hμt.trans ((min_le_left _ _).trans (min_le_left _ _))) hμε hε.2 hraised D.radius_le
      D.isDiscSection.isGuided (D.isDiscSection.curve_eq _) hS.dotProduct_self
      D.isDiscSection.eventually_field_eq
  set c₁ : ℝ := 1 - 2 * ε with hc₁
  set e := edgeCoord (zeroSign j) with he
  have hc0 : 0 < c₁ := by linarith [hε.2]
  have hc1 : c₁ ≤ 1 := by linarith [hε.1]
  have ht' : t ≤ 1 / (b₂ + |α₀| + 1) := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht1 : t ≤ 1 := ht'.trans ((div_le_one (by positivity)).2 (by linarith [abs_nonneg α₀]))
  have hec : Continuous e := continuous_iff_continuousAt.2 fun z =>
    (hasFDerivAt_edgeCoord _ z).continuousAt
  -- the barrier
  have hα : b₂ + α₀ ≤ ∫ t in r₀..b₁, D.handle.rate t := by
    have h1 := one_div_le_one_div_of_le (hμ.trans_le D.le) ht'
    rw [one_div_one_div, one_div] at h1
    have h2 := D.handle.isRayProfile.contDiff_rate.continuous
    have h3 : 0 ≤ ∫ t in r₀..a₁, D.handle.rate t := intervalIntegral.integral_nonneg hr₀.2
      fun t ht => zero_le_one.trans ((hH.rate_eq_of_le t (by
        linarith [ht.2, hH.lt, hH.nine_le])).ge.trans (D.isRaised.rate_le t))
    rw [← intervalIntegral.integral_add_adjacent_intervals (h2.intervalIntegrable r₀ a₁)
      (h2.intervalIntegrable a₁ b₁)]
    linarith [D.inv_le_integral, le_abs_self α₀]
  have hbar1 := hbar b₂ hb₂ hα (V' := univ) (B' := {x | x < 0 ∧ (e x).re ∈ B₁})
    (m' := fun z => m (e z)) (fun x hx _ => hx.2) fun _ _ _ _ => rfl
  have hy := hbar1.le.trans hbar1.nonpos
  -- the sheet
  set U : Set ℂ := {z | (e z).re ∈ Ioo (y₁ - 8 * D.μ) (ℓ / 4)} with hU
  have hUo : IsOpen U := isOpen_Ioo.preimage (continuous_re.comp hec)
  have hUs (z : ℂ) (hz : z ∈ U) : (e z).re ∈ Ioo (y₁ - 8 * D.μ) (ℓ / 2) :=
    ⟨hz.1, by linarith [hz.2, hℓ.1]⟩
  -- the points
  have hdel := D.field.delay_pos hμ (by linarith) j
  have hmem := hP.edgeCoord_mem D hμℓ j
  have hpl (z : ℂ) (hz : z ∈ U) : (F₁ z).2 ∈ (D.field.handle j).target ∪
      D.field.line j '' lineDomain δ D.μ (-δ) (D.field.delay j) ∧
        ‖F.winding (F₁ z).2‖ = 1 ∧ ((e z).re < 0 → (F₁ z).2 ∈ D.support) := by
    have h6 : H.radius 0 < H.radius (d + 1) := H.strictMono_radius (by linarith)
    rcases lt_or_ge (e z).re 0 with h5 | h5
    · rcases hplace z ⟨hz.1, h5⟩ with ⟨r, hr, hrz⟩ | ⟨p, hp, hpz⟩
      · have hr' : r ∈ Ioo 0 D.size := ⟨by linarith [hr.1, hP.one_le], by
          linarith [hr.2, D.radius_le]⟩
        have h7 := (D.field.handle j).map_source (D.field.axis_mem_source j (r := r)
          (by rw [abs_of_pos hr'.1]; exact hr'.2))
        rw [← hrz]
        exact ⟨.inl h7, D.field.norm_winding_axis hδ hr', fun _ => D.field.handle_subset _ h7⟩
      · have h7 : p ∈ lineDomain δ D.μ (-δ) (D.field.delay j) :=
          ⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp.2⟩
        rw [← hpz]
        exact ⟨.inr ⟨p, h7, rfl⟩, D.field.norm_winding_line hμ h7,
          fun _ => D.field.line_mem _ p h7 hp.1.1⟩
    · have h7 : -D.field.delay j / c₁ < (e z).re :=
        (div_neg_of_neg_of_pos (neg_lt_zero.2 hdel) hc0).trans_le h5
      have h8 := (hmem z).2 ⟨h7, hz.2⟩
      rw [(hln z ⟨h7, by linarith [hz.2, hℓ.1]⟩).1]
      exact ⟨.inr ⟨_, h8, rfl⟩, D.field.norm_winding_line hμ h8, fun h => absurd h h5.not_gt⟩
  have h0 (z : ℂ) (hz : z ∈ U) : F₁ z ∈ interior D.domain ∧ D.σ (F₁ z).1 (F₁ z).2 = 0 := by
    obtain ⟨-, h1, h2⟩ := hsurf z (hUs z hz)
    obtain ⟨-, h3, -⟩ := hpl z hz
    have h4 := D.region_subset (D.mem_region _ h1 h2 (h3.symm ▸ ht1))
    exact ⟨h4, (D.isDiscSection.eq_zero_iff _ h4 (norm_ne_zero_iff.1 (h3.trans_ne one_ne_zero))).2
      h1⟩
  have hK0 : 0 < 4 * K₁ ^ 6 := by linarith
  have hκ (x : ℝ) : 4 * K₁ ^ 6 * Real.exp (-κ / 4 * |x|) ≤ 4 * K₁ ^ 6 := by
    have := hP.exponent_pos
    exact mul_le_of_le_one_right hK0.le (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg x]))
  have hw1 := hW univ (4 * K₁ ^ 6) _ isOpen_univ hKK hK0.le fun x _ => hκ x
  have hVU : U ⊆ {z | z.im ∈ univ ∧ (e z).re < ℓ / 4} := fun z hz => ⟨mem_univ _, hz.2⟩
  obtain ⟨k', m', n', S', hch, hS', hSw, hmn⟩ := (hF.mono hF.isOpen subset_rfl
    hK₁).exists_isCurveChart_of_wall hS hK1 hUo (fun z hz => hUs z hz) h0 hVU hw1
  -- between the edges
  have hIcc (z : ℂ) (hz : (e z).re ∈ Ico 0 (ℓ / 4)) : z.re ∈ Icc 0 1 := by
    have h1 : (e z).re = 1 / 2 + zeroSign j * (1 / 2 - z.re) := rfl
    rw [h1] at hz
    rcases hσ1 with h2 | h2 <;> rw [h2] at hz <;> constructor <;> linarith [hz.1, hz.2, hℓ.2]
  refine ⟨⟨F₁, E, k', n', fun z => -S' z, B₁, m, c', y₀, y₁, hch,
    (hF.mono hUo (fun z hz => hUs z hz) le_rfl).injOn,
    fun z hz => ⟨?_, (h0 z hz).1, (h0 z hz).2, (hsurf z (hUs z hz)).1, (hpl z hz).1⟩,
    fun z hz => hpage z ⟨hz.1, by linarith [hz.2, hℓ.1]⟩, fun z hz => (hpl z ⟨hz.1, by
      linarith [hz.2, hℓ.1]⟩).2.2 hz.2, fun z hz => ?_,
    fun z hz => ((hmn z ⟨mem_univ _, hz.2⟩).2.2.2.1 (hIcc z hz)).2,
    fun z hz => ⟨(hmn z (hVU hz)).2.1, (hmn z (hVU hz)).2.2.1⟩,
    (hS'.mono hVU).neg, fun z hz y => ?_, fun J κ' hJ hκ' h => ?_, hbar1, fun z hz => ?_, hy₀D, hy₀,
    hy₁, fun s r hr => ?_, fun z hz => ?_⟩,
    fun {y₀ O f k} hO hfk z hz hζ hd y => ?_⟩
  · exact hF.contMDiffOn.contMDiffAt (hF.isOpen.mem_nhds (hUs z hz))
  · -- the values
    have h1 := (hF.mono hUo (fun z hz => hUs z hz) le_rfl).isCurvePoint hS.contMDiff_field
      hS.field_ne_zero hS.contMDiff hS.dotProduct_self hS.isNormalSection h0 hz
    obtain ⟨h2, -, -, -, h3⟩ := hmn z (hVU hz)
    obtain ⟨h, hh⟩ := surjective_tangentVector (he := D.field.isFrame) (p := F₁ z)
      (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ z (1 : ℂ))
    refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
    have h4 := (h3 b).2 hz h hh.symm
    rw [hb, mul_zero, zero_eq_neg] at h4
    have h5 := (mul_eq_zero.1 h4).resolve_left fun h5 => by
      have h6 := imQ_mul_self_of_dotProduct_self (hS.dotProduct_self (F₁ z).1 (F₁ z).2)
      rw [h5, mul_zero] at h6
      exact neg_ne_zero.2 one_ne_zero h6.symm
    refine (mul_eq_zero.1 (h1.injective_chartNormal (a₁ := m' z * b) (a₂ := 0)
      (by simpa [chartNormal, surfaceMap] using h5))).resolve_left fun h6 => ?_
    rw [h6, zero_sub, norm_neg, norm_one] at h2
    norm_num at h2
  · -- the wall
    have h1 : (e z).re = 1 / 2 + zeroSign j * (1 / 2 - z.re) := rfl
    change ‖(-S' z) y + _‖ ≤ _
    rcases lt_or_ge (e z).re 0 with h2 | h2
    · rw [← norm_neg]
      rcases hσ1 with h3 | h3 <;> rw [h3] at h1 ⊢
      · refine (congrArg norm ?_).trans_le (hSw.right z (hVU hz) (by linarith) y)
        rw [one_mul, mul_one, sub_conj, neg_apply]
        push_cast
        ring
      · refine (congrArg norm ?_).trans_le (hSw.left z (hVU hz) (by linarith) y)
        rw [one_mul, mul_one, sub_conj, neg_apply]
        push_cast
        ring
    · obtain ⟨h3, h4, h5⟩ := hSw.page z (hVU hz) (hIcc z ⟨h2, hz.2⟩)
      rw [h3, h4, neg_apply]
      simpa using (S' z).le_of_opNorm_le h5 y
  · obtain ⟨-, -, S'', -, -, -, h1, -⟩ := (hW J _ κ' hJ hKK hκ' h).exists_factors
    exact ⟨S'', h1⟩
  · -- on the lines
    obtain ⟨h1, h2, h3, h4⟩ := hln z ⟨hz.1, by linarith [hz.2, hℓ.1]⟩
    exact ⟨h1, h2, h3, fun y => by simpa only [one_mul] using h4 y⟩
  · obtain ⟨x, hx, -, h2⟩ := haxis s r hr
    exact ⟨x, hx, h2⟩
  · -- on the ray
    have h1 : -D.field.delay j / c₁ < 0 := div_neg_of_neg_of_pos (neg_lt_zero.2 hdel) hc0
    have hzU : z ∈ U := ⟨hz.1, by linarith [hz.2, hℓ.1]⟩
    obtain ⟨k1, k2, k3, k4⟩ := hax z hz
    obtain ⟨-, -, -, -, k5⟩ := hmn z (hVU hzU)
    have k6 : m' z = 1 := by
      have h2 := (k5 1).1.1
      rw [(k4 1).1] at h2
      exact (mul_right_cancel₀ I_ne_zero (by simpa using h2)).symm
    have k7 : n' z = 1 := by
      have h2 := (k5 1).1.2.1
      rw [(k4 1).2.1, k6, one_mul, mul_one] at h2
      exact (neg_injective h2).symm
    refine ⟨k1, k2, k3, k7, fun y => ⟨?_, fun h hh => ?_, ?_⟩⟩
    · have h2 := (k5 y).1.2.2
      rw [k6, one_mul, (k4 y).2.2.1, inv_one, one_mul, one_mul, sub_conj] at h2
      rw [neg_apply, ← h2]
      push_cast
      ring
    · rw [(k5 y).2 hzU h hh, k6, one_mul]
    · have h2 := (k4 y).2.2.2
      rwa [one_mul] at h2
  · -- in the page
    obtain ⟨h1, h2⟩ := hframe hO hfk z ⟨hz.1, by linarith [hz.2, hℓ.1]⟩ hζ hd
    refine ⟨?_, h2 y⟩
    obtain ⟨-, -, -, h3, h4⟩ := hmn z ⟨mem_univ _, hz.2⟩
    have h5 := (h4 y).1.2.2
    rw [(h3 (hIcc z ⟨hz.1.le, hz.2⟩)).1, one_mul, h1] at h5
    rw [neg_apply, ← h5]
    simp [mul_assoc]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The sheets of a disc near the edges** of the pages. Their frames are those of the collars, and
give the potential of the linearised equation of the disc. -/
theorem IsDiscPlan.exists_edgeSheet (hw : 0 < w) (hd : 2 < d) (hH : H.HasLongRay l a₀ a₁ b₁)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Icc (a₀ + 9) a₁) {s : Fin g → Fin g ⊕ Fin g} {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hs : ∀ j, zeroSign j = σ ↔ ∃ i, s i = j) (i : Fin g) :
    ∃ R : RaySheet w d, ∀ {K κ ℓ : ℝ} {x y : SymmetricProductSpace S g}
      {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
      {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
      {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R' : ℝ}
      {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {ξ : StripSections g p}
      {f : Fin g ⊕ Fin g → ℂ → ℂ},
      IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R' →
      IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u → IsSectionOf Φ ρ ξ u →
      IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f →
      ∃ K₀, 1 ≤ K₀ ∧ ∀ K₁ ≥ K₀, ∀ h, 0 ≤ h → ∃ t₀ > 0, ∀ {t : ℝ}
        (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t),
        t ≤ t₀ → ∃ E : D.EdgeSheet R (4 * K₁ ^ 6) h r₀ (s i),
          ∀ z : ℂ, (edgeCoord σ z).re ∈ Ico 0 (ℓ / 4) →
          let c₁ : ℝ := 1 - 2 * ε
          let ζ := (c₁ * z + D.μ) / (c₁ + 2 * D.μ : ℝ)
          let B (ζ : ℂ) := tupleFrame (fun i => P (s i)) (fun i z => (√(ν (s i) (z, 0)).im)⁻¹)
            (fun i => f (s i) (edgeCoord σ ζ))
          (edgeCoord σ ζ).re ∈ Ioo 0 (ℓ / 2) ∧ (edgeCoord σ ζ).re ≤ (edgeCoord σ z).re + 2 * D.μ ∧
          (∀ {x₁ r : ℝ} {A : Set ℂ} {π : ℝ × M → ℂ} {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]},
            D.IsOverPages x₁ r A → D.IsMotionMap Φ ξ A π N N' → ζ ∈ A → π (E.map z) = ζ ∧
              ∀ X v : Fin g → ℂ, GLUB.fibreDeriv Φ ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) X = B ζ v →
                N (E.map z) X = derivMap D.field.frame D.σ (E.map z) (E.frame z (v i))) ∧
          ∀ {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}, ContDiffOn ℝ ∞ G strip →
            (∀ q ∈ strip, Function.Bijective (G q)) →
            (∀ q ∈ strip, ∀ v, GLUB.fibreDeriv Φ (q, CR.rep ξ q) (G q (I • v)) =
              I • GLUB.fibreDeriv Φ (q, CR.rep ξ q) (G q v)) →
            (∀ᶠ ζ : ℂ in 𝓝 ζ, ∀ v, GLUB.fibreDeriv Φ ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im))
              (G (ζ.re, ζ.im) v) = B ζ v) →
            ∀ v : EuclideanSpace ℂ (Fin g), E.term z (v i) =
              widePotential (Transverse.chartRep Φ (complexStructurePath _) (CR.rep ξ)) G
                (-D.μ / c₁) ((c₁ + 2 * D.μ) / c₁) z v i := by
  obtain ⟨R, key⟩ := exists_sheet (F := F) (P := P) (ν := ν) (ε := ε) (δ := δ) hw hd hH hr₀
    (s i)
  refine ⟨R, fun {K κ ℓ x y Φ Ψ V W ρ R' u ξ f} h hhol hξ hP => ?_⟩
  obtain rfl : zeroSign (s i) = σ := (hs _).2 ⟨i, rfl⟩
  obtain ⟨K₀, hK₀, key⟩ := key hP
  refine ⟨K₀, hK₀, fun K₁ hK₁ b₂ hb₂ => ?_⟩
  obtain ⟨t₀, ht₀, ht₀ℓ, key⟩ := key K₁ hK₁ b₂ hb₂
  refine ⟨t₀, ht₀, fun {t} D ht => ?_⟩
  obtain ⟨E, hE⟩ := key D ht
  refine ⟨E, fun z hz => ?_⟩
  intro c₁ ζ B
  obtain ⟨hζ, hζμ⟩ := (hP.edgeCoord_mem D (D.le.trans (ht.trans ht₀ℓ)) (s i) z).1 hz
  replace hζ : (edgeCoord (zeroSign (s i)) ζ).re ∈ Ioo 0 (ℓ / 2) := hζ
  have hε := hP.mem_Ioc
  have hℓ := hP.edge_mem_Ioc
  have hμ := D.pos
  have hc₁ : 0 < c₁ := by linarith [hε.2, show c₁ = 1 - 2 * ε from rfl]
  have hc₂ : 0 < c₁ + 2 * D.μ := by linarith
  have hIoo {z : ℂ} (hz : (edgeCoord (zeroSign (s i)) z).re ∈ Ioo 0 (ℓ / 2)) : z.re ∈ Ioo 0 1 := by
    have h1 : (edgeCoord (zeroSign (s i)) z).re = 1 / 2 + zeroSign (s i) * (1 / 2 - z.re) := rfl
    rw [h1] at hz
    rcases zeroSign_eq (s i) with h2 | h2 <;> rw [h2] at hz <;> constructor <;>
      linarith [hz.1, hz.2, hℓ.2]
  have hζ' : (edgeCoord (zeroSign (s i)) ζ).re ∈ Ioo 0 ℓ := ⟨hζ.1, by linarith [hζ.2, hℓ.1]⟩
  have hζre : ζ.re = (c₁ * z.re + D.μ) / (c₁ + 2 * D.μ) ∧ ζ.im = c₁ * z.im / (c₁ + 2 * D.μ) := by
    constructor <;> simp only [ζ, div_ofReal_re, div_ofReal_im] <;> simp
  refine ⟨hζ, hζμ, fun {x₁ r A π N N'} hA hm hζA => ?_, fun {G} hG hGu hGI hGB v => ?_⟩
  · have hz0 : 0 < (edgeCoord (zeroSign (s i)) z).re := by
      have h1 : c₁ * z.re ∈ Ioo 0 c₁ := by
        have h1 := hA.mem_Ioo ζ hζA
        rw [hζre.1, show 1 - 2 * ε + 2 * D.μ = c₁ + 2 * D.μ from rfl,
          mul_div_cancel₀ _ hc₂.ne'] at h1
        constructor <;> linarith [h1.1, h1.2, show c₁ = 1 - 2 * ε from rfl]
      have h2 : (edgeCoord (zeroSign (s i)) z).re = 1 / 2 + zeroSign (s i) * (1 / 2 - z.re) := rfl
      rw [h2]
      rcases zeroSign_eq (s i) with h3 | h3 <;> rw [h3] <;> nlinarith [h1.1, h1.2]
    exact hm.edge_eq h hξ hP hA hσ hs hζ' hζA (E.map_eq_page z hz)
      fun hO hk hζO hd y => (hE hO hk z ⟨hz0, hz.2⟩ hζO hd y).2
  · obtain ⟨O, f', k, c', r, hO, hζO, hkO, hk, hc, hv⟩ :=
      hP.exists_pointVelocity_eq h hξ hσ hs hζ' i
    have hφ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω)
      (P (s i) (f (s i) (edgeCoord (zeroSign (s i)) ζ)))
    let Z (z : ℂ) : ℂ := (c₁ * z + D.μ) / (c₁ + 2 * D.μ : ℝ)
    have k6 (z : ℂ) (hz : (edgeCoord (zeroSign (s i)) z).re ∈ Ioo 0 (ℓ / 4)) (hZ : Z z ∈ O) :
        E.term z (v i) = -((c₁ / (c₁ + 2 * D.μ) : ℝ) *
          ((I * fderiv ℝ k (Z z) 1 - fderiv ℝ k (Z z) I) / k (Z z)) * v i) := by
      obtain ⟨k0, k1, k2, -⟩ := hk _ hZ
      have hz1 := hIoo ⟨hz.1, by linarith [hz.2, hℓ.1]⟩
      refine (hE hO hk z hz hZ ?_ (v i)).1
      have k5 := (mdifferentiableAt_page F hε (fun x hx hx' => (hP.isProductAt x hx hx').1) (μ := 0)
        (ζ := z) ?_ hφ (y := f' (Z z)) (k2 ▸ OpenPartialHomeomorph.map_source _ k1) ?_).1
      · refine (congrArg (MDifferentiableAt _ _ · _) (funext fun y => ?_)).mp k5
        exact congrArg F.pageMap (Prod.ext (by simp [narrowPoint]) rfl)
      · constructor <;> nlinarith [hz1.1, hz1.2]
      · rw [← k2, OpenPartialHomeomorph.left_inv _ k1]
        intro h1
        refine (hP.collar (s i) _ ((hP.norm_le _ _ k0).1.trans_lt ?_)).2.2 ⟨0, by simp, h1.symm⟩
        linarith [hP.edge_le, hℓ.1]
    obtain ⟨-, -, -, -, k3, k4, -⟩ := hk ζ hζO
    replace k6 : E.term z (v i) = -((c₁ / (c₁ + 2 * D.μ) : ℝ) *
        ((I * fderiv ℝ k ζ 1 - fderiv ℝ k ζ I) / k ζ) * v i) := by
      -- from points in the page
      have hback : E.back - 8 * D.μ < 0 := by linarith [E.isBarrier.le, E.isBarrier.nonpos]
      have h1 : Continuous fun t : ℝ => z - zeroSign (s i) * t := by fun_prop
      have h2 : Continuous Z := by fun_prop
      have h3 : ContinuousAt (fun z => E.term z (v i)) z :=
        ((E.contDiffOn.contDiffAt ((isOpen_Ioo.preimage (continuous_re.comp
          (contDiff_edgeCoord _).continuous)).mem_nhds ⟨hback.trans_le hz.1, hz.2⟩)).continuousAt
            |>.clm_apply continuousAt_const)
      have h4 : ContinuousAt (fderiv ℝ k) ζ :=
        ((hkO.fderiv_of_isOpen hO (m := ∞) (by simp)).contDiffAt (hO.mem_nhds hζO)).continuousAt
      have h5 : ContinuousAt (fun ζ => -((c₁ / (c₁ + 2 * D.μ) : ℝ) *
          ((I * fderiv ℝ k ζ 1 - fderiv ℝ k ζ I) / k ζ) * v i)) ζ :=
        ((continuousAt_const.mul (((continuousAt_const.mul (h4.clm_apply continuousAt_const)).sub
          (h4.clm_apply continuousAt_const)).div k3.continuousAt k4)).mul continuousAt_const).neg
      have h6 := h1.tendsto' 0 z (by simp)
      refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[>] (0 : ℝ))
        (f := fun t : ℝ => E.term (z - zeroSign (s i) * t) (v i)) ?_ ?_ ?_ (g := fun t =>
          -((c₁ / (c₁ + 2 * D.μ) : ℝ) * ((I * fderiv ℝ k (Z (z - zeroSign (s i) * t)) 1 -
            fderiv ℝ k (Z (z - zeroSign (s i) * t)) I) / k (Z (z - zeroSign (s i) * t))) * v i))
      · exact (h3.tendsto.comp h6).mono_left nhdsWithin_le_nhds
      · exact (h5.tendsto.comp ((h2.tendsto z).comp h6)).mono_left nhdsWithin_le_nhds
      · have h7 : (edgeCoord (zeroSign (s i)) z).re < ℓ / 4 := hz.2
        filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (sub_pos.2 h7), nhdsWithin_le_nhds
          (((h2.tendsto z).comp h6).eventually (hO.mem_nhds hζO))] with t ht ht' h8
        refine k6 _ ?_ h8
        have h9 : (edgeCoord (zeroSign (s i)) (z - zeroSign (s i) * t)).re =
            (edgeCoord (zeroSign (s i)) z).re + t := by
          simp only [edgeCoord, sub_re, re_ofReal_mul, ofReal_re]
          linear_combination t * hσ
        rw [h9]
        exact ⟨add_pos_of_nonneg_of_pos hz.1 ht, by linarith [ht'.2]⟩
    obtain ⟨hq, -⟩ := hv ζ hζO
    have k7 := gaugePotential_eq h hhol hξ hG hGu hGI hφ hc (hIoo hζ) hq k3 (i := i) (by
      filter_upwards [hGB, hO.mem_nhds hζO] with ζ' h1 h2 v
      exact (hv ζ' h2).2.2 _ _ (h1 v)) v
    have k8 : ((z.re - -D.μ / c₁) / ((c₁ + 2 * D.μ) / c₁), z.im / ((c₁ + 2 * D.μ) / c₁)) =
        (ζ.re, ζ.im) := by
      rw [hζre.1, hζre.2]
      refine Prod.ext ?_ ?_ <;> field_simp
      ring
    have k9 : widePotential (Transverse.chartRep Φ (complexStructurePath _) (CR.rep ξ)) G
        (-D.μ / c₁) ((c₁ + 2 * D.μ) / c₁) z v i = -(I / ((c₁ + 2 * D.μ) / c₁ : ℝ)) * gaugePotential
          (Transverse.chartRep Φ (complexStructurePath _) (CR.rep ξ)) G (ζ.re, ζ.im) v i := by
      rw [← k8]
      rfl
    rw [k6, k9, eq_div_of_mul_eq k4 ((mul_comm _ _).trans k7)]
    have h1 : (c₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 hc₁.ne'
    have h2 : (c₁ + 2 * D.μ : ℂ) ≠ 0 := by exact_mod_cast hc₂.ne'
    generalize fderiv ℝ k ζ 1 = A
    generalize fderiv ℝ k ζ I = A'
    generalize k ζ = y at k4
    push_cast
    generalize (c₁ : ℂ) = c at h1 h2
    field_simp
    linear_combination A' * v i * I_sq

end SeibergWitten.HeegaardPlug
