/-
The core loop of the annulus made of two ideal triangles.
-/
import Canon.Lemmas.Surface.IdealRealization.Boundary
import Canon.Lemmas.Surface.IdealRealization.CurveChart
import Canon.Lemmas.Surface.IdealTriangulation
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The core loop of the annulus of two triangles

Two ideal triangles glued along two pairs of sides form an annulus with one missing point on
each boundary circle: the side `1` of the face `0` is glued to the side `2` of the face `1`
(the edge `0`), the side `2` of the face `0` to the side `0` of the face `1` (the edge `1`), and
the sides `0` of the face `0` and `1` of the face `1` are the two boundary edges `2` and `3`.

The core of the annulus is the closed curve that crosses the two inner edges at their middles:
in the face `0` it is the segment from the middle of the side `2` to the middle of the side `1`,
in the face `1` the segment from the middle of the side `2` to the middle of the side `0`.  In
each chart of the glued space, of the interior of a face or around an inner edge, it is a
straight line run at constant speed, so it is a smooth immersed closed curve in the interior of
the annulus.

## Main definitions and statements

* `Teichmuller.annulusSide`, `Teichmuller.annulusTriangulation`: the annulus of two triangles.
* `Teichmuller.annulusLoop`: the core loop, of period `1`;
  `Teichmuller.annulusLoop_of_le`, `Teichmuller.annulusLoop_of_ge`: its two halves.
* `Teichmuller.exists_chart_annulusLoop`: the loop is a straight line in a chart around each of
  its points.
* `Teichmuller.contMDiff_annulusLoop`, `Teichmuller.mfderiv_annulusLoop_ne_zero`,
  `Teichmuller.isInteriorPoint_annulusLoop`: the loop is smooth, immersed and interior.
* `Teichmuller.annulusLoop_mem_edgeSet`: the loop crosses the two inner edges.
-/

open Topology Set Filter
open scoped Manifold ContDiff

namespace Teichmuller

open Surface Surface.IdealRealization

/-- The side labelling of the annulus made of two ideal triangles: the inner edges `0` and `1`
are the sides `1`, `2` of the face `0` and the sides `2`, `0` of the face `1`, and the boundary
edges `2` and `3` are the side `0` of the face `0` and the side `1` of the face `1`. -/
def annulusSide : Fin 2 → Fin 3 → Fin 4 := ![![2, 0, 1], ![1, 3, 0]]

/-- In the annulus of two triangles every edge is one side or two. -/
instance instFactSideLeTwoAnnulusSide : Fact (SideLeTwo annulusSide) :=
  ⟨by unfold SideLeTwo; decide⟩

/-- The annulus of two triangles, with its triangulation into two faces. -/
def annulusTriangulation :
    IdealTriangulation (IdealRealization annulusSide) (Fin 2) (Fin 4) :=
  IdealTriangulation.ofSide annulusSide (by decide) Fact.out

/-- The core loop of the annulus of two triangles, of period `1`: during the first half of each
period it runs in the face `0` from the middle of the side `2` to the middle of the side `1`,
and during the second half in the face `1` from the middle of the side `2` to the middle of the
side `0`. -/
noncomputable def annulusLoop (t : ℝ) : IdealRealization annulusSide :=
  if Int.fract t ≤ 1 / 2 then mkOfPlane annulusSide 0 ![1 / 2 - Int.fract t, Int.fract t, 1 / 2]
  else mkOfPlane annulusSide 1 ![1 / 2, Int.fract t - 1 / 2, 1 - Int.fract t]

/-- The points of the first half of the loop lie in the ideal triangle. -/
theorem annulusLoop_mem_zero {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2) :
    (![1 / 2 - s, s, 1 / 2] : Fin 3 → ℝ) ∈ idealTriangle := by
  rw [mem_idealTriangle_iff]
  refine ⟨fun i => ?_, ?_, fun i => ?_⟩
  · fin_cases i <;> simp <;> linarith
  · simp
    ring
  · fin_cases i <;> simp <;> intro h <;> linarith

/-- The points of the second half of the loop lie in the ideal triangle. -/
theorem annulusLoop_mem_one {s : ℝ} (h0 : 1 / 2 ≤ s) (h1 : s ≤ 1) :
    (![1 / 2, s - 1 / 2, 1 - s] : Fin 3 → ℝ) ∈ idealTriangle := by
  rw [mem_idealTriangle_iff]
  refine ⟨fun i => ?_, ?_, fun i => ?_⟩
  · fin_cases i <;> simp <;> linarith
  · simp
  · fin_cases i <;> simp <;> intro h <;> linarith

/-- The middle of the side `1` of the face `0` is the middle of the side `2` of the face `1`:
the point where the loop crosses the edge `0`. -/
theorem annulusLoop_glue_half :
    mkOfPlane annulusSide 0 ![0, 1 / 2, 1 / 2] = mkOfPlane annulusSide 1 ![1 / 2, 0, 1 / 2] := by
  have h0 : (![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) ∈ idealTriangle := by
    have := annulusLoop_mem_zero (s := 1 / 2) (by norm_num) le_rfl
    simpa using this
  have h1 : (![1 / 2, 0, 1 / 2] : Fin 3 → ℝ) ∈ idealTriangle := by
    have := annulusLoop_mem_one (s := 1 / 2) le_rfl (by norm_num)
    norm_num at this
    exact this
  rw [mkOfPlane_of_mem 0 h0, mkOfPlane_of_mem 1 h1]
  exact mk_eq_mk_of_glued
    ⟨1, 2, (by decide : ((0 : Fin 2), (1 : Fin 3)) ≠ (1, 2)), rfl, rfl, rfl, rfl, rfl⟩

/-- The middle of the side `0` of the face `1` is the middle of the side `2` of the face `0`:
the point where the loop crosses the edge `1`. -/
theorem annulusLoop_glue_one :
    mkOfPlane annulusSide 1 ![1 / 2, 1 / 2, 0] = mkOfPlane annulusSide 0 ![1 / 2, 0, 1 / 2] := by
  have h0 : (![1 / 2, 0, 1 / 2] : Fin 3 → ℝ) ∈ idealTriangle := by
    have := annulusLoop_mem_zero (s := 0) le_rfl (by norm_num)
    simpa using this
  have h1 : (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) ∈ idealTriangle := by
    have := annulusLoop_mem_one (s := 1) (by norm_num) le_rfl
    norm_num at this
    exact this
  rw [mkOfPlane_of_mem 0 h0, mkOfPlane_of_mem 1 h1]
  exact mk_eq_mk_of_glued
    ⟨0, 2, (by decide : ((1 : Fin 2), (0 : Fin 3)) ≠ (0, 2)), rfl, rfl, rfl, rfl, rfl⟩

/-- The first half of the loop: between the times `n` and `n + 1 / 2` the loop runs in the face
`0`. -/
theorem annulusLoop_of_le {t : ℝ} (n : ℤ) (h0 : (n : ℝ) ≤ t) (h1 : t ≤ n + 1 / 2) :
    annulusLoop t = mkOfPlane annulusSide 0 ![1 / 2 - (t - n), t - n, 1 / 2] := by
  have hfl : ⌊t⌋ = n := Int.floor_eq_iff.2 ⟨h0, by linarith⟩
  have hfr : Int.fract t = t - n := by rw [← hfl, Int.self_sub_floor]
  unfold annulusLoop
  rw [if_pos (by rw [hfr]; linarith), hfr]

/-- The second half of the loop: between the times `n + 1 / 2` and `n + 1` the loop runs in the
face `1`. -/
theorem annulusLoop_of_ge {t : ℝ} (n : ℤ) (h0 : (n : ℝ) + 1 / 2 ≤ t) (h1 : t ≤ n + 1) :
    annulusLoop t = mkOfPlane annulusSide 1 ![1 / 2, t - n - 1 / 2, 1 - (t - n)] := by
  rcases h1.lt_or_eq with h1 | h1
  · rcases h0.lt_or_eq with h0 | h0
    · have hfl : ⌊t⌋ = n := Int.floor_eq_iff.2 ⟨by linarith, h1⟩
      have hfr : Int.fract t = t - n := by rw [← hfl, Int.self_sub_floor]
      unfold annulusLoop
      rw [if_neg (by rw [hfr]; linarith), hfr]
    · rw [annulusLoop_of_le n (by linarith) (by linarith)]
      have e : t - n = 1 / 2 := by linarith
      rw [e]
      norm_num
      exact annulusLoop_glue_half
  · rw [annulusLoop_of_le (n + 1) (by push_cast; linarith) (by push_cast; linarith)]
    have e : t - n = 1 := by linarith
    have e' : t - ((n + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
    rw [e, e']
    norm_num
    exact annulusLoop_glue_one.symm

/-- The loop has period `1`. -/
theorem periodic_annulusLoop : Function.Periodic annulusLoop 1 := by
  intro t
  unfold annulusLoop
  rw [Int.fract_add_one]

/-! ### The loop in the charts -/

/-- In the annulus of two triangles every edge is one side or two. -/
theorem sideLeTwo_annulusSide : SideLeTwo annulusSide :=
  Fact.out

/-- Between the times `n` and `n + 1 / 2` the loop is in the interior of the face `0`, and in
the chart of that interior it is the line `t ↦ (1 / 2, -(t - n))`. -/
theorem annulusLoop_faceChart_zero (n : ℤ) {t : ℝ} (ht : t ∈ Ioo (n : ℝ) (n + 1 / 2)) :
    annulusLoop t ∈ (faceChart sideLeTwo_annulusSide 0).source ∧
      (faceChart sideLeTwo_annulusSide 0 (annulusLoop t)).1 =
        !₂[1 / 2, 0] + (t - n) • !₂[0, -1] := by
  have hmem := annulusLoop_mem_zero (s := t - n) (by linarith [ht.1]) (by linarith [ht.2])
  have hpos : ∀ i, 0 < ((⟨_, hmem⟩ : idealTriangle) : Fin 3 → ℝ) i := by
    intro i
    fin_cases i <;> simp <;> linarith [ht.1, ht.2]
  rw [annulusLoop_of_le n ht.1.le ht.2.le, mkOfPlane_of_mem 0 hmem]
  refine ⟨⟨_, rfl, hpos⟩, ?_⟩
  rw [faceChart_coe _ 0 hpos]
  ext i
  fin_cases i <;> simp

/-- Between the times `n + 1 / 2` and `n + 1` the loop is in the interior of the face `1`, and
in the chart of that interior it is the line `t ↦ (1 - (t - n), 1 / 2 - (t - n))`. -/
theorem annulusLoop_faceChart_one (n : ℤ) {t : ℝ} (ht : t ∈ Ioo ((n : ℝ) + 1 / 2) (n + 1)) :
    annulusLoop t ∈ (faceChart sideLeTwo_annulusSide 1).source ∧
      (faceChart sideLeTwo_annulusSide 1 (annulusLoop t)).1 =
        !₂[1, 1 / 2] + (t - n) • !₂[-1, -1] := by
  have hmem := annulusLoop_mem_one (s := t - n) (by linarith [ht.1]) (by linarith [ht.2])
  have hpos : ∀ i, 0 < ((⟨_, hmem⟩ : idealTriangle) : Fin 3 → ℝ) i := by
    intro i
    fin_cases i <;> simp <;> linarith [ht.1, ht.2]
  rw [annulusLoop_of_ge n ht.1.le ht.2.le, mkOfPlane_of_mem 1 hmem]
  refine ⟨⟨_, rfl, hpos⟩, ?_⟩
  rw [faceChart_coe _ 1 hpos]
  ext i
  fin_cases i <;> simp <;> ring

/-- Around the time `n + 1 / 2` the loop is near the edge `0`, and in the chart around the side
`1` of the face `0` it is the line `t ↦ (3 / 2 - (t - n), -1 / 2)`. -/
theorem annulusLoop_edgeChart_half (n : ℤ) {t : ℝ}
    (ht : t ∈ Ioo ((n : ℝ) + 1 / 4) (n + 3 / 4)) :
    annulusLoop t ∈ (edgeChart sideLeTwo_annulusSide 0 1).source ∧
      (edgeChart sideLeTwo_annulusSide 0 1 (annulusLoop t)).1 =
        !₂[3 / 2, -1 / 2] + (t - n) • !₂[-1, 0] := by
  rcases le_or_gt t (n + 1 / 2) with h | h
  · have hmem := annulusLoop_mem_zero (s := t - n) (by linarith [ht.1]) (by linarith)
    have hnear : NearSide ((⟨_, hmem⟩ : idealTriangle) : Fin 3 → ℝ) 1 := by
      constructor <;> simp <;> linarith [ht.1]
    have hsrc : mk annulusSide 0 ⟨_, hmem⟩ ∈ (edgeChart sideLeTwo_annulusSide 0 1).source :=
      ⟨0, _, 1, rfl, hnear, rfl⟩
    rw [annulusLoop_of_le n (by linarith [ht.1]) h, mkOfPlane_of_mem 0 hmem]
    refine ⟨hsrc, ?_⟩
    rw [edgeChart_coe _ 0 1 hsrc, edgeChartMap_mk, edgeChartFun_self hnear,
      edgeShift_of_ne (side := annulusSide) (f := 0) (k := 1) (g := 1) (j := 2) (by decide) rfl]
    ext i
    fin_cases i <;> simp <;> ring
  · have hmem := annulusLoop_mem_one (s := t - n) (by linarith) (by linarith [ht.2])
    have hnear : NearSide ((⟨_, hmem⟩ : idealTriangle) : Fin 3 → ℝ) 2 := by
      constructor <;> simp <;> linarith [ht.2]
    have hsrc : mk annulusSide 1 ⟨_, hmem⟩ ∈ (edgeChart sideLeTwo_annulusSide 0 1).source :=
      ⟨1, _, 2, rfl, hnear, rfl⟩
    rw [annulusLoop_of_ge n h.le (by linarith [ht.2]), mkOfPlane_of_mem 1 hmem]
    refine ⟨hsrc, ?_⟩
    rw [edgeChart_coe _ 0 1 hsrc, edgeChartMap_mk,
      edgeChartFun_of_ne (side := annulusSide) (f := 0) (k := 1) (g := 1) (j := 2) hnear rfl
        (by decide)]
    ext i
    fin_cases i <;> simp <;> ring

/-- Around the time `n` the loop is near the edge `1`, and in the chart around the side `2` of
the face `0` it is the line `t ↦ (1 + (t - n), -1 / 2 + (t - n))`. -/
theorem annulusLoop_edgeChart_int (n : ℤ) {t : ℝ}
    (ht : t ∈ Ioo ((n : ℝ) - 1 / 4) (n + 1 / 4)) :
    annulusLoop t ∈ (edgeChart sideLeTwo_annulusSide 0 2).source ∧
      (edgeChart sideLeTwo_annulusSide 0 2 (annulusLoop t)).1 =
        !₂[1, -1 / 2] + (t - n) • !₂[1, 1] := by
  rcases le_or_gt (n : ℝ) t with h | h
  · have hmem := annulusLoop_mem_zero (s := t - n) (by linarith) (by linarith [ht.2])
    have hnear : NearSide ((⟨_, hmem⟩ : idealTriangle) : Fin 3 → ℝ) 2 := by
      constructor <;> simp <;> linarith [ht.2]
    have hsrc : mk annulusSide 0 ⟨_, hmem⟩ ∈ (edgeChart sideLeTwo_annulusSide 0 2).source :=
      ⟨0, _, 2, rfl, hnear, rfl⟩
    rw [annulusLoop_of_le n h (by linarith [ht.2]), mkOfPlane_of_mem 0 hmem]
    refine ⟨hsrc, ?_⟩
    rw [edgeChart_coe _ 0 2 hsrc, edgeChartMap_mk, edgeChartFun_self hnear,
      edgeShift_of_ne (side := annulusSide) (f := 0) (k := 2) (g := 1) (j := 0) (by decide) rfl]
    ext i
    fin_cases i <;> simp <;> ring
  · have hmem := annulusLoop_mem_one (s := t - (n - 1 : ℤ)) (by push_cast; linarith [ht.1])
      (by push_cast; linarith)
    have hnear : NearSide ((⟨_, hmem⟩ : idealTriangle) : Fin 3 → ℝ) 0 := by
      constructor <;> simp <;> linarith [ht.1]
    have hsrc : mk annulusSide 1 ⟨_, hmem⟩ ∈ (edgeChart sideLeTwo_annulusSide 0 2).source :=
      ⟨1, _, 0, rfl, hnear, rfl⟩
    rw [annulusLoop_of_ge (n - 1) (by push_cast; linarith [ht.1]) (by push_cast; linarith),
      mkOfPlane_of_mem 1 hmem]
    refine ⟨hsrc, ?_⟩
    rw [edgeChart_coe _ 0 2 hsrc, edgeChartMap_mk,
      edgeChartFun_of_ne (side := annulusSide) (f := 0) (k := 2) (g := 1) (j := 0) hnear rfl
        (by decide)]
    ext i
    fin_cases i <;> simp <;> ring

/-- **The loop is a straight line in the charts.**  Around every time `t₀` the loop stays in the
source of a chart of the atlas, of the interior of a face or around an inner edge, in which it
is a straight line run at a constant non-zero velocity `v`; the chart sends the point of the
loop at the time `t₀` to a point of positive height. -/
theorem exists_chart_annulusLoop (t₀ : ℝ) :
    ∃ c ∈ atlasSet sideLeTwo_annulusSide, ∃ p v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧
      0 < (p + (t₀ - ⌊t₀⌋) • v) 0 ∧
      ∀ᶠ t in 𝓝 t₀, annulusLoop t ∈ c.source ∧
        (c (annulusLoop t)).1 = p + (t - ⌊t₀⌋) • v := by
  have h0 := Int.floor_le t₀
  have h1 := Int.lt_floor_add_one t₀
  have hne : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro a b hab h
    have e0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h
    have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h
    simp at e0 e1
    tauto
  rcases h0.lt_or_eq with h0 | h0
  · rcases lt_trichotomy t₀ (⌊t₀⌋ + 1 / 2) with h | h | h
    · refine ⟨faceChart _ 0, Or.inl ⟨0, rfl⟩, !₂[1 / 2, 0], !₂[0, -1],
        hne _ _ (Or.inr (by norm_num)), by simp, ?_⟩
      filter_upwards [Ioo_mem_nhds h0 h] with t ht using annulusLoop_faceChart_zero _ ht
    · refine ⟨edgeChart _ 0 1, Or.inr ⟨0, 1, rfl⟩, !₂[3 / 2, -1 / 2], !₂[-1, 0],
        hne _ _ (Or.inl (by norm_num)), ?_, ?_⟩
      · simp
        linarith [Int.self_sub_floor t₀]
      · filter_upwards [Ioo_mem_nhds (a := (⌊t₀⌋ : ℝ) + 1 / 4) (b := (⌊t₀⌋ : ℝ) + 3 / 4)
          (by linarith) (by linarith)] with t ht using annulusLoop_edgeChart_half _ ht
    · refine ⟨faceChart _ 1, Or.inl ⟨1, rfl⟩, !₂[1, 1 / 2], !₂[-1, -1],
        hne _ _ (Or.inl (by norm_num)), ?_, ?_⟩
      · simp
        linarith [Int.self_sub_floor t₀]
      · filter_upwards [Ioo_mem_nhds h h1] with t ht using annulusLoop_faceChart_one _ ht
  · refine ⟨edgeChart _ 0 2, Or.inr ⟨0, 2, rfl⟩, !₂[1, -1 / 2], !₂[1, 1],
      hne _ _ (Or.inl (by norm_num)), ?_, ?_⟩
    · simp
      linarith [Int.fract_nonneg t₀]
    · filter_upwards [Ioo_mem_nhds (a := (⌊t₀⌋ : ℝ) - 1 / 4) (b := (⌊t₀⌋ : ℝ) + 1 / 4)
        (by linarith) (by linarith)] with t ht using annulusLoop_edgeChart_int _ ht

/-! ### The loop is smooth, immersed and interior -/

/-- The loop is continuous. -/
theorem continuous_annulusLoop : Continuous annulusLoop := by
  rw [continuous_iff_continuousAt]
  intro t₀
  obtain ⟨c, -, p, v, -, -, hev⟩ := exists_chart_annulusLoop t₀
  have hline : Continuous fun t : ℝ => p + (t - ⌊t₀⌋) • v := by fun_prop
  exact continuousAt_of_chart_eq hline.continuousAt (hev.mono fun t h => h.1)
    (hev.mono fun t h => h.2)

/-- The loop is a smooth curve of the annulus. -/
theorem contMDiff_annulusLoop : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ annulusLoop := by
  intro t₀
  obtain ⟨c, hc, p, v, -, -, hev⟩ := exists_chart_annulusLoop t₀
  have hline : ContDiff ℝ ∞ fun t : ℝ => p + (t - ⌊t₀⌋) • v := by fun_prop
  exact contMDiffAt_of_chart_eq hc continuous_annulusLoop.continuousAt hev.self_of_nhds.1
    hline.contDiffAt (hev.mono fun t h => h.2)

/-- The loop is immersed: its velocity vanishes nowhere. -/
theorem mfderiv_annulusLoop_ne_zero (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) annulusLoop t ≠ 0 := by
  obtain ⟨c, hc, p, v, hv, -, hev⟩ := exists_chart_annulusLoop t
  have hline : ContDiff ℝ ∞ fun s : ℝ => p + (s - ⌊t⌋) • v := by fun_prop
  have h1 : HasDerivAt (fun s : ℝ => s - (⌊t⌋ : ℝ)) 1 t := (hasDerivAt_id' t).sub_const _
  have hd : HasDerivAt (fun s : ℝ => p + (s - ⌊t⌋) • v) ((1 : ℝ) • v) t :=
    (h1.smul_const v).const_add p
  refine mfderiv_ne_zero_of_chart_eq hc continuous_annulusLoop.continuousAt hev.self_of_nhds.1
    hline.contDiffAt (hev.mono fun t h => h.2) ?_
  rw [hd.deriv, one_smul]
  exact hv

/-- The points of the loop are interior points of the annulus. -/
theorem isInteriorPoint_annulusLoop (t : ℝ) : (𝓡∂ 2).IsInteriorPoint (annulusLoop t) := by
  obtain ⟨c, hc, p, v, -, hpos, hev⟩ := exists_chart_annulusLoop t
  rw [isInteriorPoint_iff_of_mem_atlasSet hc hev.self_of_nhds.1, hev.self_of_nhds.2]
  exact hpos

/-- The loop crosses the two inner edges: it is on the edge `0` at the time `1 / 2` and on the
edge `1` at the time `0`. -/
theorem annulusLoop_mem_edgeSet :
    annulusLoop (1 / 2) ∈ annulusTriangulation.edgeSet 0 ∧
      annulusLoop 0 ∈ annulusTriangulation.edgeSet 1 := by
  have h0 : (![1 / 2, 0, 1 / 2] : Fin 3 → ℝ) ∈ idealTriangle := by
    have := annulusLoop_mem_zero (s := 0) le_rfl (by norm_num)
    simpa using this
  have h1 : (![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) ∈ idealTriangle := by
    have := annulusLoop_mem_zero (s := 1 / 2) (by norm_num) le_rfl
    simpa using this
  constructor
  · have e : annulusLoop (1 / 2) = mkOfPlane annulusSide 0 ![0, 1 / 2, 1 / 2] := by
      rw [annulusLoop_of_le 0 (by norm_num) (by norm_num)]
      norm_num
    rw [e, mkOfPlane_of_mem 0 h1]
    exact ⟨0, 1, ⟨_, h1⟩, rfl, rfl, rfl⟩
  · have e : annulusLoop 0 = mkOfPlane annulusSide 0 ![1 / 2, 0, 1 / 2] := by
      rw [annulusLoop_of_le 0 (by norm_num) (by norm_num)]
      norm_num
    rw [e, mkOfPlane_of_mem 0 h0]
    exact ⟨0, 2, ⟨_, h0⟩, rfl, rfl, rfl⟩

end Teichmuller
