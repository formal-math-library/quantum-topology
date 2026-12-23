/-
Link diagrams on a surface: the third Reidemeister move for two lines and a steep strand.
-/
import Canon.Lemmas.SurfaceDiagram.ArcsFlat
import Canon.Lemmas.SurfaceDiagram.ArcsSteep
import Canon.Lemmas.SurfaceDiagram.GraphPictureCongr
import Canon.Lemmas.SurfaceDiagram.GraphPictureSwap
import Canon.Lemmas.Analysis.SteepInverse

/-!
# The third Reidemeister move for two lines and a steep strand

In smooth plane coordinates `(u, v)` let a link diagram be, in a window about the origin, the
union of the two lines `v = -u`, `v = u` and of the graph `v = k u` of a function of derivative
larger than `1`, the steep strand being over both lines or under both lines.  Moving the strand
from one side of the crossing of the two lines to the other does not change the class of the
diagram in `Skein.LoopSkein T R A B`.

The proof resolves the crossing of the two lines by the Kauffman relation in a small disc which
both strands avoid.  The two smoothings which keep the lines graphs over the `u`-axis are
isotopic (`Skein.SurfaceDiagram.IsGraphPicture.isotopic_of_steep_of_arcs`).  The two smoothings
which cut them are, in the coordinates `(v, u)`, pictures of two arcs and of a strand of slope
less than `1` which passes below the neck of the arcs in one diagram and above it in the other:
they have the same class by two moves of the second kind
(`Skein.LoopSkein.mk_eq_of_flat_of_arcs`).

## Main results

* `Skein.SurfaceDiagram.IsGraphPicture.of_isSurgery_lines`,
  `Skein.SurfaceDiagram.IsGraphPicture.of_isSurgery_lines_transSwap`: the two smoothings of the
  crossing of two lines of a graph picture are graph pictures of two arcs and the third strand,
  the second in the swapped coordinates.
* `Skein.LoopSkein.exists_isSurgery_of_isGraphPicture_lines`: the Kauffman relation at the
  crossing of the two lines of a graph picture.
* `Skein.LoopSkein.mk_eq_of_lines_of_steep`: the third Reidemeister move for two lines and a
  steep strand.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace SurfaceDiagram

/-- A property holds for some index among three if it holds for the first, the second or the
third. -/
theorem exists_fin_three_iff {P : Fin 3 → Prop} : (∃ i, P i) ↔ P 0 ∨ P 1 ∨ P 2 := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    exacts [Or.inl hi, Or.inr (Or.inl hi), Or.inr (Or.inr hi)]
  · rintro (h | h | h)
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

/-- A point outside the disc of radius `3 / μ` about the origin, in scaled coordinates. -/
theorem notMem_ball_zero_iff_scaled {μ : ℝ} (hμ : 0 < μ) (z : EuclideanSpace ℝ (Fin 2)) :
    z ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / μ) ↔
      9 ≤ (μ * z 0) ^ 2 + (μ * z 1) ^ 2 := by
  rw [mem_ball_zero_plane_iff (by positivity), not_lt, div_pow,
    div_le_iff₀ (by positivity : (0 : ℝ) < μ ^ 2)]
  constructor <;> intro h <;> nlinarith

/-- Outside the disc of radius `3 / μ` the arcs `|v| = roundedAbsAt μ u` are the two lines
`|v| = |u|`. -/
theorem abs_eq_roundedAbsAt_iff {μ : ℝ} (hμ : 0 < μ) {u v : ℝ}
    (h : 9 ≤ (μ * u) ^ 2 + (μ * v) ^ 2) : |v| = roundedAbsAt μ u ↔ |v| = |u| := by
  by_cases h2 : 2 ≤ μ * u * (μ * u)
  · rw [roundedAbsAt_eq_abs hμ h2]
  · have hv : 7 < (μ * v) ^ 2 := by nlinarith
    have hρ := roundedAbs_sq_le (μ * u)
    constructor
    · intro h3
      exfalso
      have h4 : (μ * v) ^ 2 = roundedAbs (μ * u) ^ 2 := by
        rw [← sq_abs (μ * v), abs_mul, abs_of_pos hμ, h3, roundedAbsAt, mul_div_cancel₀ _ hμ.ne']
      nlinarith
    · intro h3
      exfalso
      have h4 : (μ * v) ^ 2 = (μ * u) ^ 2 := by
        rw [← sq_abs (μ * v), abs_mul, abs_of_pos hμ, h3, ← abs_of_pos hμ, ← abs_mul, sq_abs,
          abs_of_pos hμ]
      nlinarith

/-- The rounded absolute value at the scale `1 / μ` exceeds the absolute value by at most
`1 / μ`. -/
theorem roundedAbsAt_le_add {μ : ℝ} (hμ : 0 < μ) (t : ℝ) : roundedAbsAt μ t ≤ |t| + 1 / μ := by
  have h1 := roundedAbsAt_sq_le hμ t
  have h2 : 0 ≤ |t| + 1 / μ := by positivity
  have h3 : (0 : ℝ) < 1 / μ := by positivity
  have h4 : (1 / μ) ^ 2 = 1 / μ ^ 2 := by rw [div_pow, one_pow]
  by_contra h
  have h5 := not_le.1 h
  have h6 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  nlinarith [abs_nonneg t]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- A coordinate of a chart is continuous at a point of the chart. -/
theorem tendsto_chart_apply {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ e.target) (i : Fin 2) :
    Filter.Tendsto (fun q => e q i) (𝓝 (e.symm p)) (𝓝 (p i)) := by
  have h1 : ContinuousAt e (e.symm p) := e.continuousAt (e.map_target hp)
  have h2 : ContinuousAt (fun q => e q i) (e.symm p) :=
    (continuous_plane_apply i).continuousAt.comp h1
  have h3 : e (e.symm p) i = p i := by rw [e.right_inv hp]
  rw [ContinuousAt, h3] at h2
  exact h2

/-- **The smoothing of the crossing of two lines which keeps the graphs.**  Let a link diagram
be, in a window of smooth plane coordinates `(u, v)` centred at the origin, the union of the
lines `v = -u`, `v = u` and of the graph of a function `k` which stays outside the disc of
radius `3 / μ` about the origin.  The diagram with the two lines replaced in the disc by the
arcs `|v| = roundedAbsAt μ u` is the graph picture of `-roundedAbsAt μ`, `roundedAbsAt μ` and
`k`; the lower arc is the second line on the left of the origin and the first line on the
right, and the sign of the graph of `k` with an arc is its sign with the line which the arc is
at the common point. -/
theorem IsGraphPicture.of_isSurgery_lines [IsManifold (𝓡∂ 2) ∞ F] {μ r₁ r₂ : ℝ} (hμ : 0 < μ)
    (hμ₂ : r₁ + 1 / μ < r₂)
    (hW : {z | |z 0 - (0 : EuclideanSpace ℝ (Fin 2)) 0| ≤ r₁ ∧
      |z 1 - (0 : EuclideanSpace ℝ (Fin 2)) 1| ≤ r₂} ⊆ e.target)
    {k : ℝ → ℝ} {δ δ' : Fin 3 → Fin 3 → ℝ → ℝ}
    (hδ₀ : ∀ x, δ' 0 2 x = if x < 0 then δ 1 2 x else δ 0 2 x)
    (hδ₁ : ∀ x, δ' 1 2 x = if x < 0 then δ 0 2 x else δ 1 2 x) {D D₁ : SurfaceDiagram B}
    (hD : IsGraphPicture e 0 r₁ r₂ ![fun u => -u, fun u => u, k] δ D)
    (hk : ∀ u, 9 < (μ * u) ^ 2 + (μ * k u) ^ 2)
    (hs : IsSurgery D D₁ (restrPreimage e (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / μ))
      Metric.isOpen_ball) {z | |z 1| = roundedAbsAt μ (z 0)}) :
    IsGraphPicture e 0 r₁ r₂ ![fun u => -roundedAbsAt μ u, roundedAbsAt μ, k] δ' D₁ := by
  have hρ := roundedAbsAt_pos hμ
  have hkc : ContDiff ℝ ∞ k := hD.contDiff 2
  have hkW : ∀ x, |x| ≤ r₁ → |k x| < r₂ := fun x hx => by
    have h := hD.abs_sub_lt 2 x (by simpa using hx)
    simpa using h
  -- the marks at the common points of the graph of `k` with an arc
  have key : ∀ (j : Fin 3) (hj : j < 2) (g : ℝ → ℝ) (x : ℝ), |x| < r₁ →
      (![fun u => -u, fun u => u, k] : Fin 3 → ℝ → ℝ) j x = k x →
      (∀ᶠ u in 𝓝 x, g u = (![fun u => -u, fun u => u, k] : Fin 3 → ℝ → ℝ) j u) →
      D₁.mark (e.symm !₂[x, g x]) =
        ((fun q => 0 < δ j 2 x * ((e q 1 - g (e q 0)) * (e q 1 - k (e q 0))) : F → Prop) :
          Filter.Germ (𝓝 (e.symm !₂[x, g x])) Prop) := by
    intro j hj g x hx hjx hev
    have hgx : g x = (![fun u => -u, fun u => u, k] : Fin 3 → ℝ → ℝ) j x := hev.self_of_nhds
    have hpt : (!₂[x, g x] : EuclideanSpace ℝ (Fin 2)) ∈ e.target := by
      refine hW ⟨by simpa using hx.le, ?_⟩
      have := hkW x hx.le
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.zero_apply, sub_zero]
      rw [hgx, hjx]
      exact this.le
    have hnb : e.symm !₂[x, g x] ∉ (restrPreimage e
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / μ)) Metric.isOpen_ball).source := by
      intro h
      have h1 := ((mem_restrPreimage_source e _).1 h).2
      rw [e.right_inv hpt] at h1
      refine (notMem_ball_zero_iff_scaled hμ _).2 ?_ h1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hgx, hjx]
      exact (hk x).le
    rw [(hs.2 _ hnb).2]
    have hm := hD.mark_eq j 2 hj x (by simpa using hx) hjx
    have hpp : e.symm !₂[x, (![fun u => -u, fun u => u, k] : Fin 3 → ℝ → ℝ) j x] =
        e.symm !₂[x, g x] := by rw [hgx]
    rw [mark_congr D hpp] at hm
    rw [hm, germ_eq_iff]
    have ht := tendsto_chart_apply hpt 0
    simp only [Matrix.cons_val_zero] at ht
    filter_upwards [ht.eventually hev] with q hq
    rw [hq]
    simp
  refine ⟨fun i => ?_, fun i x hx => ?_, fun q hq h1 h2 => ?_, fun i j hij x hx hfx => ?_⟩
  · fin_cases i
    · exact (contDiff_roundedAbsAt μ).neg
    · exact contDiff_roundedAbsAt μ
    · exact hkc
  · have hx' : |x| ≤ r₁ := by simpa using hx
    have h1 := roundedAbsAt_le_add hμ x
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, PiLp.zero_apply, sub_zero, abs_neg]
      rw [abs_of_pos (hρ x)]
      linarith
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.zero_apply, sub_zero]
      rw [abs_of_pos (hρ x)]
      linarith
    · simpa using hkW x hx'
  · rw [exists_fin_three_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    by_cases hb : e q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / μ)
    · have hq' := (mem_restrPreimage_source e Metric.isOpen_ball).2 ⟨hq, hb⟩
      rw [(hs.1 q hq').1]
      show |e q 1| = roundedAbsAt μ (e q 0) ↔ _
      have hne : e q 1 ≠ k (e q 0) := by
        intro h
        have h3 := hk (e q 0)
        rw [← h] at h3
        exact (notMem_ball_zero_iff_scaled hμ _).2 h3.le hb
      rw [abs_eq (hρ _).le]
      constructor
      · rintro (h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
      · rintro (h | h | h)
        · exact Or.inr h
        · exact Or.inl h
        · exact absurd h hne
    · have hq' : q ∉ (restrPreimage e (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / μ))
          Metric.isOpen_ball).source := fun h => hb ((mem_restrPreimage_source e _).1 h).2
      rw [(hs.2 q hq').1, hD.mem_iff q hq h1 h2, exists_fin_three_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      have h3 := abs_eq_roundedAbsAt_iff hμ ((notMem_ball_zero_iff_scaled hμ _).1 hb)
      rw [abs_eq (hρ _).le, abs_eq_abs] at h3
      constructor
      · rintro (h | h | h)
        · rcases h3.2 (Or.inr h) with h' | h'
          · exact Or.inr (Or.inl h')
          · exact Or.inl h'
        · rcases h3.2 (Or.inl h) with h' | h'
          · exact Or.inr (Or.inl h')
          · exact Or.inl h'
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · rcases h3.1 (Or.inr h) with h' | h'
          · exact Or.inr (Or.inl h')
          · exact Or.inl h'
        · rcases h3.1 (Or.inl h) with h' | h'
          · exact Or.inr (Or.inl h')
          · exact Or.inl h'
        · exact Or.inr (Or.inr h)
  · have hx' : |x| < r₁ := by simpa using hx
    -- the arcs near an abscissa outside the disc
    have hevn : ∀ y : ℝ, y < 0 → 2 < μ * y * (μ * y) →
        ∀ᶠ u in 𝓝 y, roundedAbsAt μ u = -u := by
      intro y hy0 hy
      have hc : Continuous fun u : ℝ => μ * u * (μ * u) := by fun_prop
      have ho : IsOpen {u : ℝ | u < 0 ∧ 2 < μ * u * (μ * u)} :=
        (isOpen_lt continuous_id continuous_const).inter (isOpen_lt continuous_const hc)
      filter_upwards [ho.mem_nhds ⟨hy0, hy⟩] with u hu
      rw [roundedAbsAt_eq_abs hμ hu.2.le, abs_of_neg hu.1]
    have hevp : ∀ y : ℝ, 0 < y → 2 < μ * y * (μ * y) →
        ∀ᶠ u in 𝓝 y, roundedAbsAt μ u = u := by
      intro y hy0 hy
      have hc : Continuous fun u : ℝ => μ * u * (μ * u) := by fun_prop
      have ho : IsOpen {u : ℝ | 0 < u ∧ 2 < μ * u * (μ * u)} :=
        (isOpen_lt continuous_const continuous_id).inter (isOpen_lt continuous_const hc)
      filter_upwards [ho.mem_nhds ⟨hy0, hy⟩] with u hu
      rw [roundedAbsAt_eq_abs hμ hu.2.le, abs_of_pos hu.1]
    -- a common point of the graph of `k` with an arc lies on a line, away from the origin
    have hcom : |k x| = roundedAbsAt μ x → |k x| = |x| ∧ 2 < μ * x * (μ * x) := by
      intro h
      have h1 := (abs_eq_roundedAbsAt_iff hμ (hk x).le).1 h
      refine ⟨h1, ?_⟩
      have h2 : (μ * k x) ^ 2 = (μ * x) ^ 2 := by
        rw [mul_pow, mul_pow, ← sq_abs (k x), h1, sq_abs]
      nlinarith [hk x]
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · exfalso
      have h : -roundedAbsAt μ x = roundedAbsAt μ x := hfx
      linarith [hρ x]
    · have h : -roundedAbsAt μ x = k x := hfx
      have hk0 : k x < 0 := by linarith [hρ x]
      obtain ⟨h1, h2⟩ := hcom (by rw [← h, abs_neg, abs_of_pos (hρ x)])
      rw [abs_of_neg hk0] at h1
      rcases lt_trichotomy x 0 with hx0 | hx0 | hx0
      · rw [abs_of_neg hx0] at h1
        have h3 := key 1 (by decide) (fun u => -roundedAbsAt μ u) x hx'
          (by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; linarith)
          (by
            filter_upwards [hevn x hx0 h2] with u hu
            simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
            rw [hu]
            ring)
        have e1 : δ' 0 2 x = δ 1 2 x := by rw [hδ₀ x, if_pos hx0]
        rw [← e1] at h3
        exact h3
      · rw [hx0] at h2
        norm_num at h2
      · rw [abs_of_pos hx0] at h1
        have h3 := key 0 (by decide) (fun u => -roundedAbsAt μ u) x hx'
          (by simp only [Matrix.cons_val_zero]; linarith)
          (by
            filter_upwards [hevp x hx0 h2] with u hu
            simp only [Matrix.cons_val_zero]
            rw [hu])
        have e1 : δ' 0 2 x = δ 0 2 x := by rw [hδ₀ x, if_neg (not_lt.2 hx0.le)]
        rw [← e1] at h3
        exact h3
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · have h : roundedAbsAt μ x = k x := hfx
      have hk0 : 0 < k x := by linarith [hρ x]
      obtain ⟨h1, h2⟩ := hcom (by rw [← h, abs_of_pos (hρ x)])
      rw [abs_of_pos hk0] at h1
      rcases lt_trichotomy x 0 with hx0 | hx0 | hx0
      · rw [abs_of_neg hx0] at h1
        have h3 := key 0 (by decide) (roundedAbsAt μ) x hx'
          (by simp only [Matrix.cons_val_zero]; linarith)
          (by
            filter_upwards [hevn x hx0 h2] with u hu
            simp only [Matrix.cons_val_zero]
            rw [hu])
        have e1 : δ' 1 2 x = δ 0 2 x := by rw [hδ₁ x, if_pos hx0]
        rw [← e1] at h3
        exact h3
      · rw [hx0] at h2
        norm_num at h2
      · rw [abs_of_pos hx0] at h1
        have h3 := key 1 (by decide) (roundedAbsAt μ) x hx'
          (by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; linarith)
          (by
            filter_upwards [hevp x hx0 h2] with u hu
            simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
            rw [hu])
        have e1 : δ' 1 2 x = δ 1 2 x := by rw [hδ₁ x, if_neg (not_lt.2 hx0.le)]
        rw [← e1] at h3
        exact h3
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)

/-- The graph of a continuous function which does not pass through the origin stays at a
positive distance from it. -/
theorem exists_pos_forall_sq_le {h : ℝ → ℝ} (hh : Continuous h) (h0 : h 0 ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ u, m ^ 2 ≤ u ^ 2 + h u ^ 2 := by
  have hcl : IsClosed {p : ℝ × ℝ | p.2 = h p.1} :=
    isClosed_eq continuous_snd (hh.comp continuous_fst)
  have hne : ({p : ℝ × ℝ | p.2 = h p.1}).Nonempty := ⟨(0, h 0), rfl⟩
  have hnot : ((0 : ℝ), (0 : ℝ)) ∉ {p : ℝ × ℝ | p.2 = h p.1} := fun hp => h0 hp.symm
  have hpos := (hcl.notMem_iff_infDist_pos hne).1 hnot
  refine ⟨_, hpos, fun u => ?_⟩
  have h1 : Metric.infDist ((0 : ℝ), (0 : ℝ)) {p : ℝ × ℝ | p.2 = h p.1} ≤
      dist ((0 : ℝ), (0 : ℝ)) (u, h u) :=
    Metric.infDist_le_dist_of_mem (show (u, h u) ∈ {p : ℝ × ℝ | p.2 = h p.1} from rfl)
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, zero_sub, zero_sub, abs_neg, abs_neg] at h1
  rcases le_max_iff.1 h1 with h2 | h2
  · have h3 := pow_le_pow_left₀ hpos.le h2 2
    rw [sq_abs] at h3
    linarith [sq_nonneg (h u)]
  · have h3 := pow_le_pow_left₀ hpos.le h2 2
    rw [sq_abs] at h3
    linarith [sq_nonneg u]

/-- **The smoothing of the crossing of two lines which cuts the graphs, over the second
coordinate.**  Let a link diagram be, in a window of smooth plane coordinates `(u, v)` centred
at the origin, the union of the lines `v = -u`, `v = u` and of the graph of an increasing
bijection `k` with smooth inverse `κ` which stays outside the disc of radius `3 / μ` about the
origin, the graph having one sign `d` with both lines.  The diagram with the two lines replaced
in the disc by the arcs `|u| = roundedAbsAt μ v` is, in the coordinates `(v, u)`, the graph
picture of `-roundedAbsAt μ`, `roundedAbsAt μ` and `κ`; the sign of the graph of `κ` with the
lower arc is `d` on the left of the origin and `-d` on the right, and the other way round with
the upper arc. -/
theorem IsGraphPicture.of_isSurgery_lines_transSwap [IsManifold (𝓡∂ 2) ∞ F]
    {μ r₁ r₂ ρ₁ : ℝ} (hμ : 0 < μ)
    (hρ₁ : ρ₁ + 1 / μ < r₁) (hρ₂ : ρ₁ ≤ r₂)
    (hW : {z | |z 0 - (0 : EuclideanSpace ℝ (Fin 2)) 0| ≤ r₁ ∧
      |z 1 - (0 : EuclideanSpace ℝ (Fin 2)) 1| ≤ r₂} ⊆ e.target)
    {k κ : ℝ → ℝ} (hk : StrictMono k) (hκ : ContDiff ℝ ∞ κ) (hκk : ∀ u, κ (k u) = u)
    (hkκ : ∀ v, k (κ v) = v) (hκW : ∀ v, |v| ≤ ρ₁ → |κ v| < r₁) {d₀ d : ℝ}
    {D Dc : SurfaceDiagram B}
    (hD : IsGraphPicture e 0 r₁ r₂ ![fun u => -u, fun u => u, k]
      (fun i j _ => ![![0, d₀, d], ![0, 0, d], 0] i j) D)
    (hkμ : ∀ u, 9 < (μ * u) ^ 2 + (μ * k u) ^ 2)
    (hs : IsSurgery D Dc (restrPreimage e (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / μ))
      Metric.isOpen_ball) {z | |z 0| = roundedAbsAt μ (z 1)}) :
    IsGraphPicture (e.transHomeomorph (swapSub 0 0)) 0 ρ₁ r₁
      ![fun x => -roundedAbsAt μ x, roundedAbsAt μ, κ]
      (fun i _ x => if i = 0 then (if x < 0 then d else -d) else (if x < 0 then -d else d))
      Dc := by
  have hρ₁₀ : ρ₁ < r₁ := by
    have : (0 : ℝ) < 1 / μ := by positivity
    linarith
  -- the picture of the diagram in the exchanged chart
  have hDs : IsGraphPicture (e.transHomeomorph (swapSub 0 0)) 0 ρ₁ r₁
      ![fun x => -x, fun x => x, κ] (fun i j _ => ![![0, -d₀, -d], ![0, 0, d], 0] i j) D := by
    refine hD.transSwap (σ := ![-1, 1, 1]) ?_ ?_ ?_ ?_ rfl rfl hρ₂ le_rfl ?_ ?_
    · intro i
      fin_cases i
      · exact contDiff_neg
      · exact contDiff_id
      · exact hκ
    · intro i
      fin_cases i
      · exact Or.inr ⟨by simp, fun a b hab => neg_lt_neg hab⟩
      · exact Or.inl ⟨by simp, strictMono_id⟩
      · exact Or.inl ⟨by simp, hk⟩
    · intro i x
      fin_cases i
      · simp
      · simp
      · simpa using hκk x
    · intro i y
      fin_cases i
      · simp
      · simp
      · simpa using hkκ y
    · intro i y hy
      have hy' : |y| ≤ ρ₁ := by simpa using hy
      fin_cases i
      · simpa using hy'.trans_lt hρ₁₀
      · simpa using hy'.trans_lt hρ₁₀
      · simpa using hκW y hy'
    · intro i j hij y _ _
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp
  -- the surgery in the exchanged chart
  have hss : IsSurgery D Dc (restrPreimage (e.transHomeomorph (swapSub 0 0))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / μ)) Metric.isOpen_ball)
      {z | |z 1| = roundedAbsAt μ (z 0)} := by
    refine hs.congr ?_ fun q _ => ?_
    · ext q
      rw [mem_restrPreimage_source, mem_restrPreimage_source]
      refine and_congr Iff.rfl ?_
      rw [mem_ball_zero_plane_iff (by positivity), mem_ball_zero_plane_iff (by positivity),
        transSwap_apply_zero, transSwap_apply_one, add_comm]
    · show |e.transHomeomorph (swapSub 0 0) q 1| =
        roundedAbsAt μ (e.transHomeomorph (swapSub 0 0) q 0) ↔ |e q 0| = roundedAbsAt μ (e q 1)
      rw [transSwap_apply_zero, transSwap_apply_one]
  have hκμ : ∀ x, 9 < (μ * x) ^ 2 + (μ * κ x) ^ 2 := fun x => by
    have h := hkμ (κ x)
    rw [hkκ x] at h
    linarith
  exact IsGraphPicture.of_isSurgery_lines hμ hρ₁
    (window_subset_target_transSwap hW rfl rfl hρ₂ le_rfl) (fun x => by simp)
    (fun x => by simp) hDs hκμ hss

/-- A function with derivative larger than `1` gains on the identity. -/
theorem strictMono_sub_id_of_one_lt_deriv {k : ℝ → ℝ} (hkd : ∀ u, 1 < deriv k u) :
    StrictMono fun u => k u - u := by
  have hdiff : Differentiable ℝ k := fun u =>
    differentiableAt_of_deriv_ne_zero (by linarith [hkd u])
  refine strictMono_of_deriv_pos fun u => ?_
  have h1 : deriv (fun u => k u - u) u = deriv k u - 1 :=
    ((hdiff u).hasDerivAt.sub (hasDerivAt_id u)).deriv
  rw [h1]
  linarith [hkd u]

/-- **Two lines and a steep strand on either side of their crossing: agreement outside a
window of smaller height.**  Two graph pictures of the lines `v = -u`, `v = u` and of steep
strands `v = k u`, `v = k' u` which agree for `r ≤ |u|`, pass on the two sides of the origin and
stay at heights below `ρ` over `|u| < r`, whose diagrams agree outside the open window, agree
outside the open window of height `ρ`. -/
theorem IsGraphPicture.agreeOff_of_lines_of_steep [IsManifold (𝓡∂ 2) ∞ F]
    (he : IsSmoothChart (𝓡 2) e)
    {r r₁ r₂ ρ : ℝ} (hr : 0 < r) (hr₁ : r < r₁) (hρ : r < ρ)
    (hW : {z | |z 0 - (0 : EuclideanSpace ℝ (Fin 2)) 0| ≤ r₁ ∧
      |z 1 - (0 : EuclideanSpace ℝ (Fin 2)) 1| ≤ r₂} ⊆ e.target)
    {k k' : ℝ → ℝ} (hkd : ∀ u, 1 < deriv k u) (hkd' : ∀ u, 1 < deriv k' u)
    (hside : ∀ u, r ≤ |u| → k u = k' u) (hk0 : 0 < k 0) (hk0' : k' 0 < 0)
    (hkr : k (-r) < -r) (hkr' : r < k' r) (hkρ : ∀ u, |u| < r → |k u| < ρ)
    (hkρ' : ∀ u, |u| < r → |k' u| < ρ) {δ δ' : Fin 3 → Fin 3 → ℝ → ℝ}
    {D D' : SurfaceDiagram B}
    (hD : IsGraphPicture e 0 r₁ r₂ ![fun u => -u, fun u => u, k] δ D)
    (hD' : IsGraphPicture e 0 r₁ r₂ ![fun u => -u, fun u => u, k'] δ' D')
    (hoff : AgreeOff e 0 r₁ r₂ D D') : AgreeOff e 0 r₁ ρ D D' := by
  have hQ := strictMono_sub_id_of_one_lt_deriv hkd
  have hQ' := strictMono_sub_id_of_one_lt_deriv hkd'
  have hkp : ∀ u, 0 ≤ u → u < k u := fun u hu => by
    have h : k 0 - 0 ≤ k u - u := hQ.monotone hu
    linarith
  have hkn : ∀ u, u ≤ -r → k u < u := fun u hu => by
    have h : k u - u ≤ k (-r) - -r := hQ.monotone hu
    linarith
  have hkn' : ∀ u, u ≤ 0 → k' u < u := fun u hu => by
    have h : k' u - u ≤ k' 0 - 0 := hQ'.monotone hu
    linarith
  have hkp' : ∀ u, r ≤ u → u < k' u := fun u hu => by
    have h : k' r - r ≤ k' u - u := hQ'.monotone hu
    linarith
  have hr₁₀ : 0 < r₁ := hr.trans hr₁
  have hρ0 : 0 < ρ := hr.trans hρ
  refine hD.agreeOff_of_forall_eq he hW hD' hoff ?_ ?_ ?_ ?_
  · intro i x _ hn
    fin_cases i
    · rfl
    · rfl
    · show k x = k' x
      by_contra hne
      have hxr : |x| < r := by
        by_contra h
        exact hne (hside x (not_lt.1 h))
      exact hn ⟨by simpa using hxr.trans hr₁, by simpa using hkρ x hxr⟩
  · intro i x _ hn
    fin_cases i
    · rfl
    · rfl
    · show k x = k' x
      by_contra hne
      have hxr : |x| < r := by
        by_contra h
        exact hne (hside x (not_lt.1 h))
      exact hn ⟨by simpa using hxr.trans hr₁, by simpa using hkρ' x hxr⟩
  · intro i j hij x hx hfx
    have hx' : |x| < r₁ := by simpa using hx
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · have h : -x = x := hfx
      have h0 : x = 0 := by linarith
      subst h0
      exact ⟨by simpa using hr₁₀, by simpa using hρ0⟩
    · have h : -x = k x := hfx
      have h1 : -r < x := by
        by_contra hc
        have := hkn x (not_lt.1 hc)
        linarith
      have h2 : x < 0 := by
        by_contra hc
        have := hkp x (not_lt.1 hc)
        linarith
      refine ⟨by simpa using hx', ?_⟩
      have h3 : |x| < ρ := abs_lt.2 ⟨by linarith, by linarith⟩
      simpa using h3
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · have h : x = k x := hfx
      have h1 : -r < x := by
        by_contra hc
        have := hkn x (not_lt.1 hc)
        linarith
      have h2 : x < 0 := by
        by_contra hc
        have := hkp x (not_lt.1 hc)
        linarith
      refine ⟨by simpa using hx', ?_⟩
      have h3 : |x| < ρ := abs_lt.2 ⟨by linarith, by linarith⟩
      simpa using h3
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
  · intro i j hij x hx hfx
    have hx' : |x| < r₁ := by simpa using hx
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · have h : -x = x := hfx
      have h0 : x = 0 := by linarith
      subst h0
      exact ⟨by simpa using hr₁₀, by simpa using hρ0⟩
    · have h : -x = k' x := hfx
      have h1 : 0 < x := by
        by_contra hc
        have := hkn' x (not_lt.1 hc)
        linarith
      have h2 : x < r := by
        by_contra hc
        have := hkp' x (not_lt.1 hc)
        linarith
      refine ⟨by simpa using hx', ?_⟩
      have h3 : |x| < ρ := abs_lt.2 ⟨by linarith, by linarith⟩
      simpa using h3
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · have h : x = k' x := hfx
      have h1 : 0 < x := by
        by_contra hc
        have := hkn' x (not_lt.1 hc)
        linarith
      have h2 : x < r := by
        by_contra hc
        have := hkp' x (not_lt.1 hc)
        linarith
      refine ⟨by simpa using hx', ?_⟩
      have h3 : |x| < ρ := abs_lt.2 ⟨by linarith, by linarith⟩
      simpa using h3
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)

end SurfaceDiagram

open SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} [T2Space F]

section Kauffman

variable (T : Set F → Prop) (R : Type*) [CommRing R] (A : Rˣ)

/-- **The Kauffman relation at the crossing of the two lines of a graph picture.**  Let a link
diagram be, in a window of smooth plane coordinates centred at the origin, the union of the
lines `v = -u`, `v = u` and of the graph of a function which stays outside the disc of radius
`3 / μ` about the origin, the disc lying in the window.  Then its class is a combination of the
classes of the diagrams with the two lines replaced in the disc by the arcs
`|u| = roundedAbsAt μ v` and by the arcs `|v| = roundedAbsAt μ u`, with the coefficients `A` and
`A⁻¹` in the order given by the sign of the two lines at the origin. -/
theorem LoopSkein.exists_isSurgery_of_isGraphPicture_lines [IsManifold (𝓡∂ 2) ∞ F]
    (he : IsSmoothChart (𝓡 2) e)
    {μ r₁ r₂ : ℝ} (hμ : 0 < μ) (hμ₁ : 3 / μ ≤ r₁) (hr : r₁ ≤ r₂)
    (hW : {z | |z 0 - (0 : EuclideanSpace ℝ (Fin 2)) 0| ≤ r₁ ∧
      |z 1 - (0 : EuclideanSpace ℝ (Fin 2)) 1| ≤ r₂} ⊆ e.target)
    {k : ℝ → ℝ} {δ : Fin 3 → Fin 3 → ℝ → ℝ} (hδ : δ 0 1 0 = 1 ∨ δ 0 1 0 = -1)
    {D : SurfaceDiagram B} (hD : IsGraphPicture e 0 r₁ r₂ ![fun u => -u, fun u => u, k] δ D)
    (hk : ∀ u, 9 < (μ * u) ^ 2 + (μ * k u) ^ 2) :
    ∃ Dc Dp : SurfaceDiagram B,
      IsSurgery D Dc (restrPreimage e (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / μ))
        Metric.isOpen_ball) {z | |z 0| = roundedAbsAt μ (z 1)} ∧
      IsSurgery D Dp (restrPreimage e (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / μ))
        Metric.isOpen_ball) {z | |z 1| = roundedAbsAt μ (z 0)} ∧
      LoopSkein.mk T R A D =
        (if δ 0 1 0 = 1 then (A : R) else ((A⁻¹ : Rˣ) : R)) • LoopSkein.mk T R A Dc +
          (if δ 0 1 0 = 1 then ((A⁻¹ : Rˣ) : R) else (A : R)) • LoopSkein.mk T R A Dp := by
  have h3 : (0 : ℝ) ≤ 3 / μ := by positivity
  have hr₁ : 0 < r₁ := lt_of_lt_of_le (by positivity) hμ₁
  -- the closed disc lies in the window
  have hbW : ∀ z : EuclideanSpace ℝ (Fin 2), z 0 ^ 2 + z 1 ^ 2 ≤ (3 / μ) ^ 2 →
      |z 0| ≤ r₁ ∧ |z 1| ≤ r₂ := by
    intro z hz
    have h0 : |z 0| ≤ 3 / μ := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (z 1)]) h3 |> abs_le.2
    have h1 : |z 1| ≤ 3 / μ := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (z 0)]) h3 |> abs_le.2
    exact ⟨h0.trans hμ₁, h1.trans (hμ₁.trans hr)⟩
  have hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / μ) ⊆ e.target := by
    intro z hz
    rw [mem_closedBall_zero_plane_iff h3] at hz
    obtain ⟨h0, h1⟩ := hbW z hz
    exact hW ⟨by simpa using h0, by simpa using h1⟩
  have hX : ∀ q ∈ e.source, e q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / μ) →
      (q ∈ D.carrier ↔ |e q 1| = |e q 0|) := by
    intro q hq hqb
    have hqb' := (mem_ball_zero_plane_iff h3).1 hqb
    obtain ⟨h0, h1⟩ := hbW (e q) hqb'.le
    rw [hD.mem_iff q hq (by simpa using h0) (by simpa using h1), exists_fin_three_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    have hne : e q 1 ≠ k (e q 0) := by
      intro h
      have h4 := hk (e q 0)
      rw [← h] at h4
      exact (notMem_ball_zero_iff_scaled hμ _).2 h4.le hqb
    rw [abs_eq_abs]
    constructor
    · rintro (h | h | h)
      · exact Or.inr h
      · exact Or.inl h
      · exact absurd h hne
    · rintro (h | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
  have hm : D.mark (e.symm 0) =
      ((fun q => 0 < δ 0 1 0 * (e q 1 ^ 2 - e q 0 ^ 2) : F → Prop) :
        Filter.Germ (𝓝 (e.symm 0)) Prop) := by
    have h := hD.mark_eq 0 1 (by decide) 0 (by simpa using hr₁) (by simp)
    have hp : (!₂[(0 : ℝ), (![fun u => -u, fun u => u, k] : Fin 3 → ℝ → ℝ) 0 0] :
        EuclideanSpace ℝ (Fin 2)) = 0 := by
      ext i
      fin_cases i <;> simp
    rw [mark_congr D (congrArg e.symm hp)] at h
    rw [h]
    refine congrArg _ (funext fun q => ?_)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have e1 : (e q 1 - -e q 0) * (e q 1 - e q 0) = e q 1 ^ 2 - e q 0 ^ 2 := by ring
    rw [e1]
  exact LoopSkein.exists_isSurgery_lines T R A he hμ hδ hball hX hm

end Kauffman

variable [IsManifold (𝓡∂ 2) ∞ F] {T : Set F → Prop} (R : Type*) [CommRing R] (A : Rˣ)

/-- **Two lines and a steep strand on either side of their crossing: the smoothings which cut
the lines have the same class.**  In the situation of
`Skein.LoopSkein.mk_eq_of_lines_of_steep`, for a disc of radius `3 / μ` about the origin which
the two strands avoid, the two diagrams with the lines replaced in the disc by the arcs
`|u| = roundedAbsAt μ v` have the same class: in the coordinates `(v, u)` they are pictures of
two arcs and of a flat strand, below the origin for the first and above it for the second. -/
theorem LoopSkein.mk_eq_of_isSurgery_lines_of_steep (hB : B ⊆ (𝓡∂ 2).boundary F)
    (hT : ∀ C, Surface.BoundsSmoothDisk C → T C) (he : IsSmoothChart (𝓡 2) e)
    {μ r r₁ r₂ R₁ : ℝ} (hμ : 0 < μ) (hr : 0 < r) (hr₁ : r < r₁) (hμ₀ : 3 / μ < r)
    (hR₁ : R₁ + 1 / μ < r₁)
    (hW : {z | |z 0 - (0 : EuclideanSpace ℝ (Fin 2)) 0| ≤ r₁ ∧
      |z 1 - (0 : EuclideanSpace ℝ (Fin 2)) 1| ≤ r₂} ⊆ e.target)
    {k k' : ℝ → ℝ} (hkd : ∀ u, 1 < deriv k u) (hkd' : ∀ u, 1 < deriv k' u)
    (hside : ∀ u, r ≤ |u| → k u = k' u) (hk0 : 0 < k 0) (hk0' : k' 0 < 0)
    (hkr : k (-r) < -r) (hkr' : r < k' r) (hkb : -R₁ < k (-r)) (hkb' : k r < R₁)
    (hkμ : ∀ u, 9 < (μ * u) ^ 2 + (μ * k u) ^ 2) (hkμ' : ∀ u, 9 < (μ * u) ^ 2 + (μ * k' u) ^ 2)
    {d₀ d : ℝ} (hd : d = 1 ∨ d = -1) {D D' Dc Dc' : SurfaceDiagram B}
    (hD : IsGraphPicture e 0 r₁ r₂ ![fun u => -u, fun u => u, k]
      (fun i j _ => ![![0, d₀, d], ![0, 0, d], 0] i j) D)
    (hD' : IsGraphPicture e 0 r₁ r₂ ![fun u => -u, fun u => u, k']
      (fun i j _ => ![![0, d₀, d], ![0, 0, d], 0] i j) D')
    (hoff : AgreeOff e 0 r₁ r₂ D D')
    (hsc : IsSurgery D Dc (restrPreimage e (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / μ))
      Metric.isOpen_ball) {z | |z 0| = roundedAbsAt μ (z 1)})
    (hsc' : IsSurgery D' Dc' (restrPreimage e
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / μ)) Metric.isOpen_ball)
      {z | |z 0| = roundedAbsAt μ (z 1)}) :
    LoopSkein.mk T R A Dc = LoopSkein.mk T R A Dc' := by
  have hks : ContDiff ℝ ∞ k := hD.contDiff 2
  have hks' : ContDiff ℝ ∞ k' := hD'.contDiff 2
  have hmono : StrictMono k := strictMono_of_deriv_pos fun u => by linarith [hkd u]
  have hmono' : StrictMono k' := strictMono_of_deriv_pos fun u => by linarith [hkd' u]
  have hQ := strictMono_sub_id_of_one_lt_deriv hkd
  have hQ' := strictMono_sub_id_of_one_lt_deriv hkd'
  have hkp : ∀ u, 0 ≤ u → u < k u := fun u hu => by
    have h : k 0 - 0 ≤ k u - u := hQ.monotone hu
    linarith
  have hkn : ∀ u, u ≤ -r → k u < u := fun u hu => by
    have h : k u - u ≤ k (-r) - -r := hQ.monotone hu
    linarith
  have hkn' : ∀ u, u ≤ 0 → k' u < u := fun u hu => by
    have h : k' u - u ≤ k' 0 - 0 := hQ'.monotone hu
    linarith
  have hkp' : ∀ u, r ≤ u → u < k' u := fun u hu => by
    have h : k' r - r ≤ k' u - u := hQ'.monotone hu
    linarith
  have hsr : k r = k' r := hside r (by rw [abs_of_pos hr])
  have hsr' : k (-r) = k' (-r) := hside (-r) (by rw [abs_neg, abs_of_pos hr])
  -- the range of heights of the strands over `|u| < r`
  set R₀ : ℝ := max (-k (-r)) (k r) with hR₀
  have hR₀r : r < R₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR₀₁ : R₀ < R₁ := max_lt (by linarith) hkb'
  have hR₀a : -R₀ ≤ k (-r) := by linarith [le_max_left (-k (-r)) (k r)]
  have hR₀b : k r ≤ R₀ := le_max_right _ _
  have hR₁r₁ : R₁ < r₁ := by
    have : (0 : ℝ) < 1 / μ := by positivity
    linarith
  have hkR : ∀ u, |u| < r → |k u| < R₀ := fun u hu => by
    have h1 := hmono (abs_lt.1 hu).1
    have h2 := hmono (abs_lt.1 hu).2
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hkR' : ∀ u, |u| < r → |k' u| < R₀ := fun u hu => by
    have h1 := hmono' (abs_lt.1 hu).1
    have h2 := hmono' (abs_lt.1 hu).2
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hr₁₀ : 0 < r₁ := hr.trans hr₁
  have hr₁₂ : r₁ < r₂ := by
    have h := hD.abs_sub_lt 0 r₁ (by simp [abs_of_pos hr₁₀])
    simpa [abs_of_pos hr₁₀] using h
  -- the inverse strands
  obtain ⟨κ, hκs, hκk, hkκ, hκd⟩ := MonotoneInterpolation.exists_inverse_of_one_lt_deriv hks hkd
  obtain ⟨κ', hκs', hκk', hkκ', hκd'⟩ :=
    MonotoneInterpolation.exists_inverse_of_one_lt_deriv hks' hkd'
  have hκm : StrictMono κ := strictMono_of_deriv_pos fun x => (hκd x).1
  have hκm' : StrictMono κ' := strictMono_of_deriv_pos fun x => (hκd' x).1
  have hκW : ∀ v, |v| ≤ R₁ → |κ v| < r₁ := by
    intro v hv
    by_contra hcon
    rcases le_abs.1 (not_lt.1 hcon) with h | h
    · have h1 := hkp (κ v) (by linarith)
      rw [hkκ v] at h1
      linarith [(le_abs_self v).trans hv]
    · have h1 := hkn (κ v) (by linarith)
      rw [hkκ v] at h1
      linarith [neg_abs_le v]
  have hκW' : ∀ v, |v| ≤ R₁ → |κ' v| < r₁ := by
    intro v hv
    by_contra hcon
    rcases le_abs.1 (not_lt.1 hcon) with h | h
    · have h1 := hkp' (κ' v) (by linarith)
      rw [hkκ' v] at h1
      linarith [(le_abs_self v).trans hv]
    · have h1 := hkn' (κ' v) (by linarith)
      rw [hkκ' v] at h1
      linarith [neg_abs_le v]
  -- the two pictures over the second coordinate
  have hC := IsGraphPicture.of_isSurgery_lines_transSwap hμ hR₁ (hR₁r₁.le.trans hr₁₂.le) hW
    hmono hκs hκk hkκ hκW hD hkμ hsc
  have hC' := IsGraphPicture.of_isSurgery_lines_transSwap hμ hR₁ (hR₁r₁.le.trans hr₁₂.le) hW
    hmono' hκs' hκk' hkκ' hκW' hD' hkμ' hsc'
  -- they agree outside the smaller window
  have hoffC : AgreeOff (e.transHomeomorph (swapSub 0 0)) 0 R₁ r₁ Dc Dc' := by
    have h1 : AgreeOff (e.transHomeomorph (swapSub 0 0)) 0 R₁ r₁ D D' :=
      (hD.agreeOff_of_lines_of_steep he hr hr₁ (hR₀r.trans hR₀₁) hW hkd hkd' hside hk0 hk0' hkr
        hkr' (fun u hu => (hkR u hu).trans hR₀₁) (fun u hu => (hkR' u hu).trans hR₀₁) hD'
        hoff).transSwap rfl rfl
    intro q hq
    have hqn : q ∉ (restrPreimage e (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / μ))
        Metric.isOpen_ball).source := by
      intro h
      obtain ⟨h1', h2⟩ := (mem_restrPreimage_source e _).1 h
      rw [mem_ball_zero_plane_iff (by positivity)] at h2
      have h3 : (0 : ℝ) ≤ 3 / μ := by positivity
      have h4 : |e q 0| < r :=
        (abs_lt.2 (abs_lt_of_sq_lt_sq' (by nlinarith [sq_nonneg (e q 1)]) h3)).trans hμ₀
      have h5 : |e q 1| < r :=
        (abs_lt.2 (abs_lt_of_sq_lt_sq' (by nlinarith [sq_nonneg (e q 0)]) h3)).trans hμ₀
      refine hq h1' ⟨?_, ?_⟩
      · rw [transSwap_apply_zero]
        simpa using h5.trans (hR₀r.trans hR₀₁)
      · rw [transSwap_apply_one]
        simpa using h4.trans hr₁
    have h2 := hsc.2 q hqn
    have h3 := hsc'.2 q hqn
    have h4 := h1 q hq
    exact ⟨h2.1.trans (h4.1.trans h3.1.symm), h2.2.trans (h4.2.trans h3.2.symm)⟩
  -- the hypotheses of the move on the inverse strands
  have hsideκ : ∀ x, R₀ ≤ |x| → κ x = κ' x := by
    intro x hx
    have hxr : r ≤ |κ x| := by
      by_contra h
      have h1 := hkR (κ x) (not_le.1 h)
      rw [hkκ x] at h1
      linarith
    have h1 := hside (κ x) hxr
    rw [hkκ x] at h1
    have h2 := hκk' (κ x)
    rw [← h1] at h2
    exact h2.symm
  have hκ0 : κ 0 < 0 := by
    have h := hκm hk0
    rwa [hκk 0] at h
  have hκ0' : 0 < κ' 0 := by
    have h := hκm' hk0'
    rwa [hκk' 0] at h
  have hκr : -R₀ < κ (-R₀) := by
    have h := hκm (hkn (-R₀) (by linarith))
    rwa [hκk] at h
  have hκr' : κ' R₀ < R₀ := by
    have h := hκm' (hkp' R₀ hR₀r.le)
    rwa [hκk'] at h
  have hκμ : ∀ x, 9 < (μ * x) ^ 2 + (μ * κ x) ^ 2 := fun x => by
    have h := hkμ (κ x)
    rw [hkκ x] at h
    linarith
  have hκμ' : ∀ x, 9 < (μ * x) ^ 2 + (μ * κ' x) ^ 2 := fun x => by
    have h := hkμ' (κ' x)
    rw [hkκ' x] at h
    linarith
  exact LoopSkein.mk_eq_of_flat_of_arcs R A hB hT
    he.transSwap hμ hR₀₁
    (window_subset_target_transSwap hW rfl rfl (hR₁r₁.le.trans hr₁₂.le) le_rfl) hκd hκd'
    hsideκ hκ0 hκ0' hκr hκr' hκμ hκμ' hd (fun x => by simp) (fun x => by simp) hC hC' hoffC

/-- **The third Reidemeister move for two lines and a steep strand.**  Let `e` be smooth plane
coordinates `(u, v)` whose image contains the closed window `|u| ≤ r₁`, `|v| ≤ r₂`.  In the
window let `D` be the union of the lines `v = -u`, `v = u` and the graph `v = k u`, and `D'` the
union of the two lines and the graph `v = k' u`, where `k` and `k'` are smooth with derivative
larger than `1`, agree for `r ≤ |u|`, and pass on the two sides of the origin: `0 < k 0`,
`k' 0 < 0`; all crossings lie over `|u| < r`, and over `|u| ≤ r` the steep strands stay at
heights below `r₁` in absolute value.  Let the marks at the origin be the same in `D` and `D'`,
and let the steep strand be over both lines or under both lines, in `D` and in `D'`: one sign
`d` for its two crossings.  If `D` and `D'` agree outside the open window, they have the same
class. -/
theorem LoopSkein.mk_eq_of_lines_of_steep (hB : B ⊆ (𝓡∂ 2).boundary F)
    (hT : ∀ C, Surface.BoundsSmoothDisk C → T C) (he : IsSmoothChart (𝓡 2) e)
    {r r₁ r₂ : ℝ} (hr : 0 < r) (hr₁ : r < r₁)
    (hW : {z | |z 0 - (0 : EuclideanSpace ℝ (Fin 2)) 0| ≤ r₁ ∧
      |z 1 - (0 : EuclideanSpace ℝ (Fin 2)) 1| ≤ r₂} ⊆ e.target)
    {k k' : ℝ → ℝ} (hkd : ∀ u, 1 < deriv k u) (hkd' : ∀ u, 1 < deriv k' u)
    (hside : ∀ u, r ≤ |u| → k u = k' u) (hk0 : 0 < k 0) (hk0' : k' 0 < 0)
    (hkr : k (-r) < -r) (hkr' : r < k' r) (hkb : -r₁ < k (-r)) (hkb' : k r < r₁)
    {d₀ d : ℝ} (hd₀ : d₀ = 1 ∨ d₀ = -1) (hd : d = 1 ∨ d = -1) {D D' : SurfaceDiagram B}
    (hD : IsGraphPicture e 0 r₁ r₂ ![fun u => -u, fun u => u, k]
      (fun i j _ => ![![0, d₀, d], ![0, 0, d], 0] i j) D)
    (hD' : IsGraphPicture e 0 r₁ r₂ ![fun u => -u, fun u => u, k']
      (fun i j _ => ![![0, d₀, d], ![0, 0, d], 0] i j) D')
    (hoff : AgreeOff e 0 r₁ r₂ D D') :
    LoopSkein.mk T R A D = LoopSkein.mk T R A D' := by
  have hks : ContDiff ℝ ∞ k := hD.contDiff 2
  have hks' : ContDiff ℝ ∞ k' := hD'.contDiff 2
  have hkr₂ : r < k r := by
    have h : k 0 - 0 ≤ k r - r := (strictMono_sub_id_of_one_lt_deriv hkd).monotone hr.le
    linarith
  -- a height between the strands over `|u| ≤ r` and the height of the window
  set R₁ : ℝ := (max (-k (-r)) (k r) + r₁) / 2 with hR₁
  have hR₀r₁ : max (-k (-r)) (k r) < r₁ := max_lt (by linarith) hkb'
  have hR₁a : -R₁ < k (-r) := by
    rw [hR₁]
    linarith [le_max_left (-k (-r)) (k r)]
  have hR₁b : k r < R₁ := by
    rw [hR₁]
    linarith [le_max_right (-k (-r)) (k r)]
  have hR₁r₁ : R₁ < r₁ := by
    rw [hR₁]
    linarith
  -- the window
  have hr₁₀ : 0 < r₁ := hr.trans hr₁
  have hr₁₂ : r₁ < r₂ := by
    have h := hD.abs_sub_lt 0 r₁ (by simp [abs_of_pos hr₁₀])
    simpa [abs_of_pos hr₁₀] using h
  -- the scale of the smoothing
  obtain ⟨m, hm, hmk⟩ := exists_pos_forall_sq_le hks.continuous hk0.ne'
  obtain ⟨m', hm', hmk'⟩ := exists_pos_forall_sq_le hks'.continuous hk0'.ne
  set η : ℝ := min (min (m / 4) (m' / 4)) (min ((r₂ - r₁) / 2) (min ((r₁ - R₁) / 2) (r / 4)))
    with hη
  have hη0 : 0 < η := by
    rw [hη]
    exact lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  have hη1 : η ≤ m / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ m' / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : η ≤ (r₂ - r₁) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη4 : η ≤ (r₁ - R₁) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη5 : η ≤ r / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set μ : ℝ := 1 / η with hμdef
  have hμ : 0 < μ := by positivity
  have hμη : 1 / μ = η := by rw [hμdef, one_div_one_div]
  have h3μ : 3 / μ = 3 * η := by
    rw [hμdef]
    field_simp
  have hscale : ∀ (m₀ : ℝ), η ≤ m₀ / 4 → ∀ a b : ℝ, m₀ ^ 2 ≤ a ^ 2 + b ^ 2 →
      9 < (μ * a) ^ 2 + (μ * b) ^ 2 := by
    intro m₀ hm₀ a b hab
    have h4 : 4 ≤ μ * m₀ := by
      rw [hμdef, one_div, ← div_eq_inv_mul, le_div_iff₀ hη0]
      linarith
    have h2 : (μ * a) ^ 2 + (μ * b) ^ 2 = μ ^ 2 * (a ^ 2 + b ^ 2) := by ring
    have h5 : μ ^ 2 * m₀ ^ 2 ≤ μ ^ 2 * (a ^ 2 + b ^ 2) :=
      mul_le_mul_of_nonneg_left hab (by positivity)
    rw [h2]
    nlinarith
  have hkμ : ∀ u, 9 < (μ * u) ^ 2 + (μ * k u) ^ 2 := fun u => hscale m hη1 _ _ (hmk u)
  have hkμ' : ∀ u, 9 < (μ * u) ^ 2 + (μ * k' u) ^ 2 := fun u => hscale m' hη2 _ _ (hmk' u)
  have hμ₀ : 3 / μ < r := by rw [h3μ]; linarith
  have hμ₁ : 3 / μ ≤ r₁ := (hμ₀.trans hr₁).le
  have hμ₂ : r₁ + 1 / μ < r₂ := by rw [hμη]; linarith
  have hμ₃ : R₁ + 1 / μ < r₁ := by rw [hμη]; linarith
  -- the Kauffman relation at the origin, for both diagrams
  obtain ⟨Dc, Dp, hsc, hsp, hrel⟩ := LoopSkein.exists_isSurgery_of_isGraphPicture_lines T R A he
    hμ hμ₁ hr₁₂.le hW (δ := fun i j _ => ![![0, d₀, d], ![0, 0, d], 0] i j)
    (by simpa using hd₀) hD hkμ
  obtain ⟨Dc', Dp', hsc', hsp', hrel'⟩ := LoopSkein.exists_isSurgery_of_isGraphPicture_lines T R
    A he hμ hμ₁ hr₁₂.le hW (δ := fun i j _ => ![![0, d₀, d], ![0, 0, d], 0] i j)
    (by simpa using hd₀) hD' hkμ'
  -- the smoothing which keeps the graphs: an isotopy
  have hpass : LoopSkein.mk T R A Dp = LoopSkein.mk T R A Dp' := by
    have hP := IsGraphPicture.of_isSurgery_lines hμ hμ₂ hW
      (δ' := fun i j _ => ![![0, d₀, d], ![0, 0, d], 0] i j) (fun x => by simp)
      (fun x => by simp) hD hkμ hsp
    have hP' := IsGraphPicture.of_isSurgery_lines hμ hμ₂ hW
      (δ' := fun i j _ => ![![0, d₀, d], ![0, 0, d], 0] i j) (fun x => by simp)
      (fun x => by simp) hD' hkμ' hsp'
    have hoffP : AgreeOff e 0 r₁ r₂ Dp Dp' := by
      intro q hq
      have hqn : q ∉ (restrPreimage e (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / μ))
          Metric.isOpen_ball).source := by
        intro h
        obtain ⟨h1, h2⟩ := (mem_restrPreimage_source e _).1 h
        rw [mem_ball_zero_plane_iff (by positivity)] at h2
        have h3 : (0 : ℝ) ≤ 3 / μ := by positivity
        have h4 : |e q 0| < r :=
          (abs_lt.2 (abs_lt_of_sq_lt_sq' (by nlinarith [sq_nonneg (e q 1)]) h3)).trans hμ₀
        have h5 : |e q 1| < r :=
          (abs_lt.2 (abs_lt_of_sq_lt_sq' (by nlinarith [sq_nonneg (e q 0)]) h3)).trans hμ₀
        exact hq h1 ⟨by simpa using h4.trans hr₁, by simpa using (h5.trans hr₁).trans hr₁₂⟩
      have h1 := hsp.2 q hqn
      have h2 := hsp'.2 q hqn
      have h3 := hoff q hq
      exact ⟨h1.1.trans (h3.1.trans h2.1.symm), h1.2.trans (h3.2.trans h2.2.symm)⟩
    exact LoopSkein.mk_eq_of_isotopic T R A (IsGraphPicture.isotopic_of_steep_of_arcs hB he hμ
      hr₁ hW hkd hkd' hside hk0 hk0' hkr hkr' hkμ hkμ' hP hP' hoffP)
  -- the smoothing which cuts the graphs
  have hcut : LoopSkein.mk T R A Dc = LoopSkein.mk T R A Dc' :=
    LoopSkein.mk_eq_of_isSurgery_lines_of_steep R A hB hT he hμ hr hr₁ hμ₀ hμ₃ hW hkd hkd' hside
      hk0 hk0' hkr hkr' hR₁a hR₁b hkμ hkμ' hd hD hD' hoff hsc hsc'
  rw [hrel, hrel', hpass, hcut]

end Skein
