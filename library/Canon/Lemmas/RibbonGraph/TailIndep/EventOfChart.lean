/-
An event of a family of ribbons in a chart of space that keeps the heights and is affine at
every height.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.EventFamily
import Canon.Lemmas.RibbonGraph.TailIndep.Ruled
import Canon.Lemmas.Analysis.SmoothClamp

/-!
# Events in height-preserving affine charts

The chart `RibbonGraphB.affineChart K w n x₀` of space at the time `s` carries the point
`(x, y, z)` to the point at the height `z` over the point
`K (s, z) + (x - x₀) • w (s, z) + y • n (s, z)` of the plane: the line `x = x₀`, `y = 0` goes to
the core `K (s, ·)`, the lines `y = 0` at a fixed height go to the rows with the directions `w`,
and the lines `x = x₀` to the normals with the directions `n`. Where the determinant of `w` and
`n` does not vanish the chart is inverted by Cramer's rule (`RibbonGraphB.chartCoord`), and so
is its derivative (`RibbonGraphB.chartFrame`).

`RibbonGraphB.Diagram.ChartEvent` is an event of a family of framed curves in such charts, with
the clauses on the crossing ribbon stated for its coordinates `RibbonGraphB.chartCoord`, and
`RibbonGraphB.Diagram.ChartEvent.exists_cableEvent` turns it into an event in normal form
(`RibbonGraphB.Diagram.CableEvent`): the chart is injective and immersive on the tube because
its rows and normals are independent there, and the window and its framing in the charts are
the coordinates and the pulled back framing vectors of the ribbon, continued smoothly to all
parameters.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-! ### The plane -/

/-- The determinant of two vectors of the plane. -/
def det₂ (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.2 - u.2 * v.1

/-- Cramer's rule: the coordinates of a vector of the plane in a basis. -/
theorem det₂_div_smul_add {w n : ℝ × ℝ} (hd : det₂ w n ≠ 0) (u : ℝ × ℝ) :
    (det₂ u n / det₂ w n) • w + (det₂ w u / det₂ w n) • n = u := by
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]
    unfold det₂
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]
    unfold det₂
    ring

theorem det₂_smul_add_left (ξ y : ℝ) (w n : ℝ × ℝ) : det₂ (ξ • w + y • n) n = ξ * det₂ w n := by
  simp only [det₂, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add, Prod.smul_snd]
  ring

theorem det₂_smul_add_right (ξ y : ℝ) (w n : ℝ × ℝ) : det₂ w (ξ • w + y • n) = y * det₂ w n := by
  simp only [det₂, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add, Prod.smul_snd]
  ring

/-- A combination of two independent vectors of the plane vanishes only with its
coefficients. -/
theorem eq_zero_of_smul_add_eq_zero {w n : ℝ × ℝ} (hd : det₂ w n ≠ 0) {ξ y : ℝ}
    (h : ξ • w + y • n = 0) : ξ = 0 ∧ y = 0 := by
  have h1 := det₂_smul_add_left ξ y w n
  have h2 := det₂_smul_add_right ξ y w n
  rw [h] at h1 h2
  have e1 : det₂ 0 n = 0 := by simp [det₂]
  have e2 : det₂ w 0 = 0 := by simp [det₂]
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨(mul_eq_zero.1 h1.symm).resolve_right hd, (mul_eq_zero.1 h2.symm).resolve_right hd⟩

theorem contDiff_det₂ : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ × ℝ => det₂ z.1 z.2 :=
  ((contDiff_fst.comp contDiff_fst).mul (contDiff_snd.comp contDiff_snd)).sub
    ((contDiff_snd.comp contDiff_fst).mul (contDiff_fst.comp contDiff_snd))

/-- The derivative of the point over a curve of the plane at a variable height. -/
theorem hasDerivAt_atHeight {A : ℝ → ℝ × ℝ} {h : ℝ → ℝ} {A' : ℝ × ℝ} {h' x : ℝ}
    (hA : HasDerivAt A A' x) (hh : HasDerivAt h h' x) :
    HasDerivAt (fun ε => atHeight (A ε) (h ε)) (atHeight A' h') x := by
  have h1 : HasDerivAt (fun ε => (A ε).1) A'.1 x := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := A x)).comp_hasDerivAt x hA
    exact h
  have h2 : HasDerivAt (fun ε => (A ε).2) A'.2 x := by
    have h := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := A x)).comp_hasDerivAt x hA
    exact h
  exact h1.prodMk (h2.prodMk hh)

/-! ### The chart -/

/-- The chart of space at the time `y.1` that keeps the heights and is affine at every height:
the point `(x, y, z)` goes to the point at the height `z` over
`K (s, z) + (x - x₀) • w (s, z) + y • n (s, z)`. -/
def affineChart (K w n : ℝ × ℝ → ℝ × ℝ) (x₀ : ℝ) (y : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  atHeight (K (y.1, y.2.2.2) + (y.2.1 - x₀) • w (y.1, y.2.2.2) + y.2.2.1 • n (y.1, y.2.2.2))
    y.2.2.2

/-- The coordinates of a point of space in the chart of the time `y.1`, by Cramer's rule. -/
def chartCoord (K w n : ℝ × ℝ → ℝ × ℝ) (x₀ : ℝ) (y : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (x₀ + det₂ ((y.2.1, y.2.2.1) - K (y.1, y.2.2.2)) (n (y.1, y.2.2.2)) /
      det₂ (w (y.1, y.2.2.2)) (n (y.1, y.2.2.2)),
    det₂ (w (y.1, y.2.2.2)) ((y.2.1, y.2.2.1) - K (y.1, y.2.2.2)) /
      det₂ (w (y.1, y.2.2.2)) (n (y.1, y.2.2.2)), y.2.2.2)

/-- The rate at which the rows of the chart move with the height, at a point of the chart. -/
def chartTilt (K w n : ℝ × ℝ → ℝ × ℝ) (x₀ : ℝ) (y : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ :=
  fderiv ℝ K (y.1, y.2.2.2) (0, 1) + (y.2.1 - x₀) • fderiv ℝ w (y.1, y.2.2.2) (0, 1) +
    y.2.2.1 • fderiv ℝ n (y.1, y.2.2.2) (0, 1)

/-- The vector at the point `y.2.1` of the chart of the time `y.1` that the derivative of the
chart carries to the vector `y.2.2`, by Cramer's rule. -/
def chartFrame (K w n : ℝ × ℝ → ℝ × ℝ) (x₀ : ℝ) (y : ℝ × (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ :=
  (det₂ ((y.2.2.1, y.2.2.2.1) - y.2.2.2.2 • chartTilt K w n x₀ (y.1, y.2.1))
      (n (y.1, y.2.1.2.2)) / det₂ (w (y.1, y.2.1.2.2)) (n (y.1, y.2.1.2.2)),
    det₂ (w (y.1, y.2.1.2.2))
      ((y.2.2.1, y.2.2.2.1) - y.2.2.2.2 • chartTilt K w n x₀ (y.1, y.2.1)) /
      det₂ (w (y.1, y.2.1.2.2)) (n (y.1, y.2.1.2.2)), y.2.2.2.2)

section Chart

variable {K w n : ℝ × ℝ → ℝ × ℝ} {x₀ s : ℝ}

@[simp] theorem affineChart_snd_snd (p : ℝ × ℝ × ℝ) :
    (affineChart K w n x₀ (s, p)).2.2 = p.2.2 := rfl

@[simp] theorem chartCoord_snd_snd (P : ℝ × ℝ × ℝ) :
    (chartCoord K w n x₀ (s, P)).2.2 = P.2.2 := rfl

/-- The chart carries the coordinates of a point to the point. -/
theorem affineChart_chartCoord {P : ℝ × ℝ × ℝ} (hd : det₂ (w (s, P.2.2)) (n (s, P.2.2)) ≠ 0) :
    affineChart K w n x₀ (s, chartCoord K w n x₀ (s, P)) = P := by
  have h := det₂_div_smul_add hd ((P.1, P.2.1) - K (s, P.2.2))
  simp only [affineChart, chartCoord, add_sub_cancel_left]
  rw [add_assoc, h, add_sub_cancel]
  rfl

/-- The coordinates of the image of a point of the chart are the point. -/
theorem chartCoord_affineChart {p : ℝ × ℝ × ℝ} (hd : det₂ (w (s, p.2.2)) (n (s, p.2.2)) ≠ 0) :
    chartCoord K w n x₀ (s, affineChart K w n x₀ (s, p)) = p := by
  have e : ((affineChart K w n x₀ (s, p)).1, (affineChart K w n x₀ (s, p)).2.1) - K (s, p.2.2) =
      (p.1 - x₀) • w (s, p.2.2) + p.2.1 • n (s, p.2.2) := by
    simp only [affineChart, atHeight_fst, atHeight_snd_fst, Prod.mk.eta]
    abel
  simp only [chartCoord, affineChart_snd_snd]
  rw [e, det₂_smul_add_left, det₂_smul_add_right, mul_div_assoc, mul_div_assoc, div_self hd,
    mul_one, mul_one, add_sub_cancel]

/-- Where the core, the rows and the normals are those of the rotation, the chart is the
rotation of the box of tangles to the cube. -/
theorem affineChart_of_low {p : ℝ × ℝ × ℝ}
    (h : K (s, p.2.2) = (1 / 2, x₀) ∧ w (s, p.2.2) = (0, 1) ∧ n (s, p.2.2) = (-1, 0)) :
    affineChart K w n x₀ (s, p) = ofBox p := by
  simp only [affineChart, h.1, h.2.1, h.2.2, atHeight, ofBox]
  ext <;> simp
  ring

end Chart

/-! ### Smoothness and the derivative of the chart -/

section Smooth

variable {K w n : ℝ × ℝ → ℝ × ℝ} {x₀ s : ℝ} {U : Set ℝ}

theorem contDiff_timeHeight : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ × ℝ => (y.1, y.2.2.2) :=
  contDiff_fst.prodMk (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))

theorem mapsTo_timeHeight :
    ∀ y ∈ U ×ˢ (univ : Set (ℝ × ℝ × ℝ)), (y.1, y.2.2.2) ∈ U ×ˢ (univ : Set ℝ) :=
  fun _ hy => ⟨hy.1, mem_univ _⟩

/-- The chart is smooth, jointly in the time and the point. -/
theorem contDiffOn_affineChart (hK : ContDiffOn ℝ ∞ K (U ×ˢ univ))
    (hw : ContDiffOn ℝ ∞ w (U ×ˢ univ)) (hn : ContDiffOn ℝ ∞ n (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (affineChart K w n x₀) (U ×ˢ univ) := by
  have hK' := hK.comp contDiff_timeHeight.contDiffOn mapsTo_timeHeight
  have hw' := hw.comp contDiff_timeHeight.contDiffOn mapsTo_timeHeight
  have hn' := hn.comp contDiff_timeHeight.contDiffOn mapsTo_timeHeight
  have hx : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ × ℝ × ℝ => y.2.1 - x₀) (U ×ˢ univ) :=
    ((contDiff_fst.comp contDiff_snd).sub contDiff_const).contDiffOn
  have hy : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ × ℝ × ℝ => y.2.2.1) (U ×ˢ univ) :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  have hz : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ × ℝ × ℝ => y.2.2.2) (U ×ˢ univ) :=
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  have h := (hK'.add (hx.smul hw')).add (hy.smul hn')
  exact h.fst.prodMk (h.snd.prodMk hz)

/-- The chart of one time is smooth. -/
theorem contDiff_affineChart (hK : ContDiffOn ℝ ∞ K (U ×ˢ univ))
    (hw : ContDiffOn ℝ ∞ w (U ×ˢ univ)) (hn : ContDiffOn ℝ ∞ n (U ×ˢ univ)) (hs : s ∈ U) :
    ContDiff ℝ ∞ fun p => affineChart K w n x₀ (s, p) :=
  (contDiffOn_affineChart hK hw hn).comp_contDiff (contDiff_const.prodMk contDiff_id)
    fun _ => ⟨hs, mem_univ _⟩

/-- The coordinates in the chart are smooth where the rows and the normals are independent. -/
theorem contDiffAt_chartCoord (hU : IsOpen U) (hK : ContDiffOn ℝ ∞ K (U ×ˢ univ))
    (hw : ContDiffOn ℝ ∞ w (U ×ˢ univ)) (hn : ContDiffOn ℝ ∞ n (U ×ˢ univ))
    {y : ℝ × ℝ × ℝ × ℝ} (hy : y.1 ∈ U)
    (hd : det₂ (w (y.1, y.2.2.2)) (n (y.1, y.2.2.2)) ≠ 0) :
    ContDiffAt ℝ ∞ (chartCoord K w n x₀) y := by
  have hmem : (U ×ˢ (univ : Set (ℝ × ℝ × ℝ))) ∈ 𝓝 y :=
    (hU.prod isOpen_univ).mem_nhds ⟨hy, mem_univ _⟩
  have hK' : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ × ℝ => K (y.1, y.2.2.2)) y :=
    (hK.comp contDiff_timeHeight.contDiffOn mapsTo_timeHeight).contDiffAt hmem
  have hw' : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ × ℝ => w (y.1, y.2.2.2)) y :=
    (hw.comp contDiff_timeHeight.contDiffOn mapsTo_timeHeight).contDiffAt hmem
  have hn' : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ × ℝ => n (y.1, y.2.2.2)) y :=
    (hn.comp contDiff_timeHeight.contDiffOn mapsTo_timeHeight).contDiffAt hmem
  have hu : ContDiffAt ℝ ∞
      (fun y : ℝ × ℝ × ℝ × ℝ => (y.2.1, y.2.2.1) - K (y.1, y.2.2.2)) y :=
    ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))).contDiffAt.sub hK'
  have hd' : ContDiffAt ℝ ∞
      (fun y : ℝ × ℝ × ℝ × ℝ => det₂ (w (y.1, y.2.2.2)) (n (y.1, y.2.2.2))) y :=
    contDiff_det₂.contDiffAt.comp y (hw'.prodMk hn')
  have h1 : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ × ℝ =>
      det₂ ((y.2.1, y.2.2.1) - K (y.1, y.2.2.2)) (n (y.1, y.2.2.2))) y :=
    contDiff_det₂.contDiffAt.comp y (hu.prodMk hn')
  have h2 : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ × ℝ =>
      det₂ (w (y.1, y.2.2.2)) ((y.2.1, y.2.2.1) - K (y.1, y.2.2.2))) y :=
    contDiff_det₂.contDiffAt.comp y (hw'.prodMk hu)
  exact (contDiffAt_const.add (h1.div hd' hd)).prodMk ((h2.div hd' hd).prodMk
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffAt)

/-- The derivative of a curve of the plane along the height, as a partial derivative. -/
theorem hasDerivAt_comp_height {G : ℝ × ℝ → ℝ × ℝ} {z : ℝ}
    (hG : DifferentiableAt ℝ G (s, z)) (v₃ : ℝ) :
    HasDerivAt (fun ε : ℝ => G (s, z + ε * v₃)) (v₃ • fderiv ℝ G (s, z) (0, 1)) 0 := by
  have hz : HasDerivAt (fun ε : ℝ => z + ε * v₃) v₃ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v₃).const_add z
  have hℓ : HasDerivAt (fun ε : ℝ => (s, z + ε * v₃)) ((0 : ℝ), v₃) 0 :=
    (hasDerivAt_const (0 : ℝ) s).prodMk hz
  have hG' : HasFDerivAt G (fderiv ℝ G (s, z)) (s, z + (0 : ℝ) * v₃) := by
    rw [zero_mul, add_zero]
    exact hG.hasFDerivAt
  have h := hG'.comp_hasDerivAt (0 : ℝ) hℓ
  have e : (((0 : ℝ), v₃) : ℝ × ℝ) = v₃ • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [e, map_smul] at h
  exact h

/-- **The derivative of the chart.** -/
theorem fderiv_affineChart (hU : IsOpen U) (hK : ContDiffOn ℝ ∞ K (U ×ˢ univ))
    (hw : ContDiffOn ℝ ∞ w (U ×ˢ univ)) (hn : ContDiffOn ℝ ∞ n (U ×ˢ univ)) (hs : s ∈ U)
    (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun p => affineChart K w n x₀ (s, p)) p v =
      atHeight (v.1 • w (s, p.2.2) + v.2.1 • n (s, p.2.2) +
        v.2.2 • chartTilt K w n x₀ (s, p)) v.2.2 := by
  have hmem : (U ×ˢ (univ : Set ℝ)) ∈ 𝓝 (s, p.2.2) :=
    (hU.prod isOpen_univ).mem_nhds ⟨hs, mem_univ _⟩
  have hKd := hasDerivAt_comp_height ((hK.contDiffAt hmem).differentiableAt (by simp)) v.2.2
  have hwd := hasDerivAt_comp_height ((hw.contDiffAt hmem).differentiableAt (by simp)) v.2.2
  have hnd := hasDerivAt_comp_height ((hn.contDiffAt hmem).differentiableAt (by simp)) v.2.2
  have hz : HasDerivAt (fun ε : ℝ => p.2.2 + ε * v.2.2) v.2.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.2).const_add p.2.2
  have hx : HasDerivAt (fun ε : ℝ => p.1 + ε * v.1 - x₀) v.1 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1).sub_const x₀
  have hy : HasDerivAt (fun ε : ℝ => p.2.1 + ε * v.2.1) v.2.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).const_add p.2.1
  have h2 := hasDerivAt_atHeight ((hKd.add (hx.smul hwd)).add (hy.smul hnd)) hz
  have hline : HasDerivAt (fun ε : ℝ => p + ε • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hΦ : HasFDerivAt (fun p => affineChart K w n x₀ (s, p))
      (fderiv ℝ (fun p => affineChart K w n x₀ (s, p)) p) (p + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact (((contDiff_affineChart hK hw hn hs).differentiable (by simp)) p).hasFDerivAt
  have h1 := hΦ.comp_hasDerivAt (0 : ℝ) hline
  have h3 := h1.unique h2
  rw [h3]
  simp only [zero_mul, add_zero, chartTilt]
  congr 1
  module

/-- The derivative of the chart carries the vector given by Cramer's rule to the given
vector. -/
theorem fderiv_affineChart_chartFrame (hU : IsOpen U) (hK : ContDiffOn ℝ ∞ K (U ×ˢ univ))
    (hw : ContDiffOn ℝ ∞ w (U ×ˢ univ)) (hn : ContDiffOn ℝ ∞ n (U ×ˢ univ)) (hs : s ∈ U)
    {p : ℝ × ℝ × ℝ} (hd : det₂ (w (s, p.2.2)) (n (s, p.2.2)) ≠ 0) (V : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun p => affineChart K w n x₀ (s, p)) p (chartFrame K w n x₀ (s, p, V)) = V := by
  rw [fderiv_affineChart hU hK hw hn hs]
  have h := det₂_div_smul_add hd ((V.1, V.2.1) - V.2.2 • chartTilt K w n x₀ (s, p))
  simp only [chartFrame]
  rw [h, sub_add_cancel]
  rfl

/-- The derivative of the chart has no kernel where the rows and the normals are
independent. -/
theorem eq_zero_of_fderiv_affineChart (hU : IsOpen U) (hK : ContDiffOn ℝ ∞ K (U ×ˢ univ))
    (hw : ContDiffOn ℝ ∞ w (U ×ˢ univ)) (hn : ContDiffOn ℝ ∞ n (U ×ˢ univ)) (hs : s ∈ U)
    {p : ℝ × ℝ × ℝ} (hd : det₂ (w (s, p.2.2)) (n (s, p.2.2)) ≠ 0) {v : ℝ × ℝ × ℝ}
    (h : fderiv ℝ (fun p => affineChart K w n x₀ (s, p)) p v = 0) : v = 0 := by
  rw [fderiv_affineChart hU hK hw hn hs] at h
  have h3 : v.2.2 = 0 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h
  rw [h3, zero_smul, add_zero] at h
  obtain ⟨e1, e2⟩ := eq_zero_of_smul_add_eq_zero hd
    (atHeight_injective (v' := 0) (z' := 0) h).1
  ext
  · exact e1
  · exact e2
  · exact h3

/-- The rate at which the rows move with the height is smooth. -/
theorem contDiffOn_chartTilt (hU : IsOpen U) (hK : ContDiffOn ℝ ∞ K (U ×ˢ univ))
    (hw : ContDiffOn ℝ ∞ w (U ×ˢ univ)) (hn : ContDiffOn ℝ ∞ n (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (chartTilt K w n x₀) (U ×ˢ univ) := by
  have hopen : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
  have hd : ∀ {G : ℝ × ℝ → ℝ × ℝ}, ContDiffOn ℝ ∞ G (U ×ˢ univ) → ContDiffOn ℝ ∞
      (fun y : ℝ × ℝ × ℝ × ℝ => fderiv ℝ G (y.1, y.2.2.2) ((0 : ℝ), (1 : ℝ)))
      (U ×ˢ univ) := by
    intro G hG
    have h1 : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ => fderiv ℝ G y ((0 : ℝ), (1 : ℝ)))
        (U ×ˢ univ) :=
      (hG.fderiv_of_isOpen hopen (by simp)).clm_apply contDiffOn_const
    exact h1.comp contDiff_timeHeight.contDiffOn mapsTo_timeHeight
  have hx : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ × ℝ × ℝ => y.2.1 - x₀) (U ×ˢ univ) :=
    ((contDiff_fst.comp contDiff_snd).sub contDiff_const).contDiffOn
  have hy : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ × ℝ × ℝ => y.2.2.1) (U ×ˢ univ) :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  exact ((hd hK).add (hx.smul (hd hw))).add (hy.smul (hd hn))

/-- The vector given by Cramer's rule is smooth in the time, the point and the vector, where
the rows and the normals are independent. -/
theorem contDiffAt_chartFrame (hU : IsOpen U) (hK : ContDiffOn ℝ ∞ K (U ×ˢ univ))
    (hw : ContDiffOn ℝ ∞ w (U ×ˢ univ)) (hn : ContDiffOn ℝ ∞ n (U ×ˢ univ))
    {y : ℝ × (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ} (hy : y.1 ∈ U)
    (hd : det₂ (w (y.1, y.2.1.2.2)) (n (y.1, y.2.1.2.2)) ≠ 0) :
    ContDiffAt ℝ ∞ (chartFrame K w n x₀) y := by
  have hproj : ContDiff ℝ ∞ fun y : ℝ × (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ => (y.1, y.2.1.2.2) :=
    contDiff_fst.prodMk (contDiff_snd.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_snd)))
  have hmaps : ∀ y ∈ U ×ˢ (univ : Set ((ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ)),
      (y.1, y.2.1.2.2) ∈ U ×ˢ (univ : Set ℝ) := fun _ hy => ⟨hy.1, mem_univ _⟩
  have hmem : (U ×ˢ (univ : Set ((ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ))) ∈ 𝓝 y :=
    (hU.prod isOpen_univ).mem_nhds ⟨hy, mem_univ _⟩
  have hw' : ContDiffAt ℝ ∞
      (fun y : ℝ × (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ => w (y.1, y.2.1.2.2)) y :=
    (hw.comp hproj.contDiffOn hmaps).contDiffAt hmem
  have hn' : ContDiffAt ℝ ∞
      (fun y : ℝ × (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ => n (y.1, y.2.1.2.2)) y :=
    (hn.comp hproj.contDiffOn hmaps).contDiffAt hmem
  have hproj' : ContDiff ℝ ∞ fun y : ℝ × (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ => (y.1, y.2.1) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hmaps' : ∀ y ∈ U ×ˢ (univ : Set ((ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ)),
      (y.1, y.2.1) ∈ U ×ˢ (univ : Set (ℝ × ℝ × ℝ)) := fun _ hy => ⟨hy.1, mem_univ _⟩
  have ht : ContDiffAt ℝ ∞
      (fun y : ℝ × (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ => chartTilt K w n x₀ (y.1, y.2.1)) y :=
    ((contDiffOn_chartTilt hU hK hw hn).comp hproj'.contDiffOn hmaps').contDiffAt hmem
  have hV3 : ContDiff ℝ ∞ fun y : ℝ × (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ => y.2.2.2.2 :=
    contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have hu : ContDiffAt ℝ ∞ (fun y : ℝ × (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ =>
      (y.2.2.1, y.2.2.2.1) - y.2.2.2.2 • chartTilt K w n x₀ (y.1, y.2.1)) y :=
    ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk
      (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))).contDiffAt.sub
      (hV3.contDiffAt.smul ht)
  have hd' : ContDiffAt ℝ ∞ (fun y : ℝ × (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ =>
      det₂ (w (y.1, y.2.1.2.2)) (n (y.1, y.2.1.2.2))) y :=
    contDiff_det₂.contDiffAt.comp y (hw'.prodMk hn')
  have h1 : ContDiffAt ℝ ∞ (fun y : ℝ × (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ =>
      det₂ ((y.2.2.1, y.2.2.2.1) - y.2.2.2.2 • chartTilt K w n x₀ (y.1, y.2.1))
        (n (y.1, y.2.1.2.2))) y :=
    contDiff_det₂.contDiffAt.comp y (hu.prodMk hn')
  have h2 : ContDiffAt ℝ ∞ (fun y : ℝ × (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ =>
      det₂ (w (y.1, y.2.1.2.2))
        ((y.2.2.1, y.2.2.2.1) - y.2.2.2.2 • chartTilt K w n x₀ (y.1, y.2.1))) y :=
    contDiff_det₂.contDiffAt.comp y (hw'.prodMk hu)
  exact (h1.div hd' hd).prodMk ((h2.div hd' hd).prodMk hV3.contDiffAt)

end Smooth

/-- A smooth map of the line into the interval `[t₁ - η, t₂ + η]` that fixes the points of
`[t₁ - η / 2, t₂ + η / 2]`. -/
theorem exists_window_clamp {t₁ t₂ η : ℝ} (h : t₁ ≤ t₂) (hη : 0 < η) :
    ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ (∀ t ∈ Icc (t₁ - η / 2) (t₂ + η / 2), κ t = t) ∧
      ∀ t, κ t ∈ Icc (t₁ - η) (t₂ + η) := by
  obtain ⟨σ, hσ, -, hid, hb⟩ := SmoothReparam.exists_clamp (a := (t₂ - t₁) / 2 + η / 2)
    (b := (t₂ - t₁) / 2 + η) (by linarith) (by linarith)
  refine ⟨fun t => (t₁ + t₂) / 2 + σ (t - (t₁ + t₂) / 2),
    contDiff_const.add (hσ.comp (contDiff_id.sub contDiff_const)), fun t ht => ?_, fun t => ?_⟩
  · have h1 : |t - (t₁ + t₂) / 2| ≤ (t₂ - t₁) / 2 + η / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    show (t₁ + t₂) / 2 + σ (t - (t₁ + t₂) / 2) = t
    rw [hid _ h1]
    ring
  · have h1 := abs_lt.1 (hb (t - (t₁ + t₂) / 2))
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- An event of a smooth family of framed curves `γ r (s, ·)`, `ν r (s, ·)`, numbered by the
ribbons of the diagram `E`, in the charts `RibbonGraphB.affineChart K w n x₀` of space: the
ribbon `ρ` crosses the tube `|x - x₀| ≤ r`, `|y| ≤ ϱ`, `0 < z ≤ h₁` of the charts, which contains
nothing else than a thin cable in the plane `y = 0`.

The core `K`, the rows `w` and the normals `n` of the charts are smooth functions of the time
and the height; the rows and the normals are independent at the heights of the tube, and at the
heights `z ≤ c₀` the charts are the rotation `RibbonGraphB.ofBox`. The clauses on the window
`[t₁, t₂]` of the ribbon `ρ` are those of `RibbonGraphB.Diagram.CableEvent`, for the coordinates
`RibbonGraphB.chartCoord` of the ribbon in the charts and for the framing vectors
`RibbonGraphB.chartFrame` that the derivatives of the charts carry to those of the ribbon; on a
slightly longer window the ribbon lies at the heights of the tube. -/
structure ChartEvent (E : Diagram A B) where
  /-- The curves of the family. -/
  γ : Fin E.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The framing vectors of the family. -/
  ν : Fin E.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The lower end of the interval of times. -/
  a : ℝ
  /-- The upper end of the interval of times. -/
  b : ℝ
  /-- The ribbon that crosses the tube. -/
  ρ : Fin E.graph.ribbons
  /-- The lower end of the window of the ribbon. -/
  t₁ : ℝ
  /-- The upper end of the window of the ribbon. -/
  t₂ : ℝ
  /-- The core of the charts, as a function of the time and the height. -/
  K : ℝ × ℝ → ℝ × ℝ
  /-- The rows of the charts. -/
  w : ℝ × ℝ → ℝ × ℝ
  /-- The normals of the charts. -/
  n : ℝ × ℝ → ℝ × ℝ
  /-- The first coordinate of the axis of the tube. -/
  x₀ : ℝ
  /-- The half-width of the tube. -/
  r : ℝ
  /-- The half-depth of the tube. -/
  ϱ : ℝ
  /-- The height below which the charts are the rotation. -/
  c₀ : ℝ
  /-- The height of the tube. -/
  h₁ : ℝ
  /-- The direction in which the ribbon crosses the tube. -/
  e : ℝ
  /-- The side of the flat parts of the framing vectors. -/
  v₀ : ℝ × ℝ
  /-- The margin by which the window is prolonged. -/
  η : ℝ
  r_pos : 0 < r
  ϱ_pos : 0 < ϱ
  c₀_pos : 0 < c₀
  e_eq : e = 1 ∨ e = -1
  v₀_unit : v₀.1 ^ 2 + v₀.2 ^ 2 = 1
  t₁_pos : 0 < t₁
  t₁_le : t₁ ≤ t₂
  t₂_lt : t₂ < 1
  η_pos : 0 < η
  γ_contDiffOn : ∀ r', ContDiffOn ℝ ∞ (γ r') (Ioo a b ×ˢ univ)
  ν_contDiffOn : ∀ r', ContDiffOn ℝ ∞ (ν r') (Ioo a b ×ˢ univ)
  periodic : ∀ s ∈ Ioo a b, ∀ r', E.graph.annular r' = true →
    Function.Periodic (fun t => γ r' (s, t)) 1 ∧ Function.Periodic (fun t => ν r' (s, t)) 1
  ends : ∀ s ∈ Ioo a b, ∀ r', E.graph.annular r' = false → ∀ top : Bool,
    (fun t => γ r' (s, t)) =ᶠ[𝓝 (level top)] E.strand r' ∧
      (fun t => ν r' (s, t)) =ᶠ[𝓝 (level top)] E.framing r'
  independent : ∀ s ∈ Ioo a b, ∀ r', ∀ t ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![deriv (fun t => γ r' (s, t)) t, ν r' (s, t)]
  mem_openCube : ∀ s ∈ Ioo a b, ∀ r', ∀ t ∈ Icc (0 : ℝ) 1,
    (E.graph.annular r' = false → t ∈ Ioo (0 : ℝ) 1) → γ r' (s, t) ∈ openCube
  K_contDiffOn : ContDiffOn ℝ ∞ K (Ioo a b ×ˢ univ)
  w_contDiffOn : ContDiffOn ℝ ∞ w (Ioo a b ×ˢ univ)
  n_contDiffOn : ContDiffOn ℝ ∞ n (Ioo a b ×ˢ univ)
  det_ne_zero : ∀ s ∈ Ioo a b, ∀ z ∈ Ioc (0 : ℝ) h₁, det₂ (w (s, z)) (n (s, z)) ≠ 0
  low : ∀ s ∈ Ioo a b, ∀ z ≤ c₀, K (s, z) = (1 / 2, x₀) ∧ w (s, z) = (0, 1) ∧ n (s, z) = (-1, 0)
  chart_mem_openCube : ∀ s ∈ Ioo a b, ∀ p ∈ eventTube x₀ r ϱ h₁,
    affineChart K w n x₀ (s, p) ∈ openCube
  height_mem : ∀ s ∈ Ioo a b, ∀ t ∈ Icc (t₁ - η) (t₂ + η), (γ ρ (s, t)).2.2 ∈ Ioc (0 : ℝ) h₁
  pos_deriv : ∀ s ∈ Ioo a b, ∀ t ∈ Icc t₁ t₂,
    0 < e * deriv (fun t => (chartCoord K w n x₀ (s, γ ρ (s, t))).1) t
  left : ∀ s ∈ Ioo a b, r ≤ e * (x₀ - (chartCoord K w n x₀ (s, γ ρ (s, t₁))).1)
  right : ∀ s ∈ Ioo a b, r ≤ e * ((chartCoord K w n x₀ (s, γ ρ (s, t₂))).1 - x₀)
  mem_tube : ∀ s ∈ Ioo a b, ∀ t ∈ Icc t₁ t₂,
    |(chartCoord K w n x₀ (s, γ ρ (s, t))).1 - x₀| ≤ r →
      |(chartCoord K w n x₀ (s, γ ρ (s, t))).2.1| ≤ ϱ / 2 ∧ c₀ < (γ ρ (s, t)).2.2 ∧
        (γ ρ (s, t)).2.2 ≤ h₁
  half : ∀ s ∈ Ioo a b, ∀ t ∈ Icc t₁ t₂,
    |(chartCoord K w n x₀ (s, γ ρ (s, t))).1 - x₀| ≤ r →
      0 < (ChartDip.flat (deriv (fun t => chartCoord K w n x₀ (s, γ ρ (s, t))) t)
          (chartFrame K w n x₀ (s, chartCoord K w n x₀ (s, γ ρ (s, t)), ν ρ (s, t)))).1 * v₀.1 +
        (ChartDip.flat (deriv (fun t => chartCoord K w n x₀ (s, γ ρ (s, t))) t)
          (chartFrame K w n x₀ (s, chartCoord K w n x₀ (s, γ ρ (s, t)), ν ρ (s, t)))).2 * v₀.2
  injective : ∀ s ∈ Ioo a b, ∀ r' r'' t t', t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
    ¬(r' = ρ ∧ t ∈ Icc t₁ t₂ ∧ |(chartCoord K w n x₀ (s, γ ρ (s, t))).1 - x₀| ≤ r) →
    ¬(r'' = ρ ∧ t' ∈ Icc t₁ t₂ ∧ |(chartCoord K w n x₀ (s, γ ρ (s, t'))).1 - x₀| ≤ r) →
    γ r' (s, t) = γ r'' (s, t') →
      r' = r'' ∧ (t = t' ∨ E.graph.annular r' = true ∧ |t - t'| = 1)
  clear : ∀ s ∈ Ioo a b, ∀ r' t', t' ∈ Icc (0 : ℝ) 1 →
    ¬(r' = ρ ∧ t' ∈ Icc t₁ t₂ ∧ |(chartCoord K w n x₀ (s, γ ρ (s, t'))).1 - x₀| ≤ r) →
    ∀ p ∈ eventTube x₀ r ϱ h₁, γ r' (s, t') = affineChart K w n x₀ (s, p) →
      |p.1 - x₀| ≤ r / 16 ∧ p.2.1 = 0

namespace ChartEvent

variable {E : Diagram A B} (Y : E.ChartEvent)

/-- The coordinates of the ribbon `ρ` in the charts. -/
def coord (y : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  chartCoord Y.K Y.w Y.n Y.x₀ (y.1, Y.γ Y.ρ y)

/-- The framing vectors of the ribbon `ρ` in the charts. -/
def frame (y : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  chartFrame Y.K Y.w Y.n Y.x₀ (y.1, Y.coord y, Y.ν Y.ρ y)

variable {Y}

theorem mem_nhds_domain {y : ℝ × ℝ} (hs : y.1 ∈ Ioo Y.a Y.b) :
    Ioo Y.a Y.b ×ˢ (univ : Set ℝ) ∈ 𝓝 y :=
  (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs, mem_univ _⟩

/-- The coordinates of the ribbon `ρ` are smooth near the prolonged window. -/
theorem contDiffAt_coord {y : ℝ × ℝ} (hs : y.1 ∈ Ioo Y.a Y.b)
    (ht : y.2 ∈ Icc (Y.t₁ - Y.η) (Y.t₂ + Y.η)) : ContDiffAt ℝ ∞ Y.coord y := by
  have h1 : ContDiffAt ℝ ∞ (chartCoord Y.K Y.w Y.n Y.x₀) (y.1, Y.γ Y.ρ y) :=
    contDiffAt_chartCoord isOpen_Ioo Y.K_contDiffOn Y.w_contDiffOn Y.n_contDiffOn hs
      (Y.det_ne_zero y.1 hs _ (Y.height_mem y.1 hs y.2 ht))
  have h2 : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => (y.1, Y.γ Y.ρ y)) y :=
    contDiffAt_fst.prodMk ((Y.γ_contDiffOn Y.ρ).contDiffAt (mem_nhds_domain hs))
  exact h1.comp y h2

/-- The framing vectors of the ribbon `ρ` in the charts are smooth near the prolonged
window. -/
theorem contDiffAt_frame {y : ℝ × ℝ} (hs : y.1 ∈ Ioo Y.a Y.b)
    (ht : y.2 ∈ Icc (Y.t₁ - Y.η) (Y.t₂ + Y.η)) : ContDiffAt ℝ ∞ Y.frame y := by
  have h1 : ContDiffAt ℝ ∞ (chartFrame Y.K Y.w Y.n Y.x₀) (y.1, Y.coord y, Y.ν Y.ρ y) :=
    contDiffAt_chartFrame isOpen_Ioo Y.K_contDiffOn Y.w_contDiffOn Y.n_contDiffOn hs
      (Y.det_ne_zero y.1 hs _ (Y.height_mem y.1 hs y.2 ht))
  have h2 : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => (y.1, Y.coord y, Y.ν Y.ρ y)) y :=
    contDiffAt_fst.prodMk ((contDiffAt_coord hs ht).prodMk
      ((Y.ν_contDiffOn Y.ρ).contDiffAt (mem_nhds_domain hs)))
  exact h1.comp y h2

/-- The heights from the collar on lie above the dip: the affine charts, which keep the
heights, keep the points of the tube above the collar above the dip. -/
theorem dipHeight_lt (Y : E.ChartEvent) {z : ℝ} (hz : Y.c₀ ≤ z) :
    TangleB.dipHeight Y.c₀ Y.r (15 * Y.r / 32) < z := by
  have hc := Y.c₀_pos
  have hr := Y.r_pos
  have h1 := TangleB.dipHeight_le hc hr (15 * Y.r / 32)
  rw [abs_of_pos (by positivity : (0 : ℝ) < 15 * Y.r / 32)] at h1
  have h2 : Y.c₀ / (2 * Y.r) * (15 * Y.r / 32) = 15 * Y.c₀ / 64 := by
    field_simp
    norm_num
  rw [h2] at h1
  linarith

/-- **An event in affine charts is an event in normal form.** The family, the interval of
times, the window and the numbers of the event are those of the given one, its charts are the
affine charts, and on the window the ribbon `ρ` has the coordinates `coord` in the charts. -/
theorem exists_cableEvent (Y : E.ChartEvent) :
    ∃ X : E.CableEvent, X.γ = Y.γ ∧ X.ν = Y.ν ∧ X.a = Y.a ∧ X.b = Y.b ∧ X.ρ = Y.ρ ∧
      X.t₁ = Y.t₁ ∧ X.t₂ = Y.t₂ ∧ X.Φ = affineChart Y.K Y.w Y.n Y.x₀ ∧ X.x₀ = Y.x₀ ∧
      X.r = Y.r ∧ X.ϱ = Y.ϱ ∧ X.c₀ = Y.c₀ ∧ X.h₁ = Y.h₁ ∧ X.e = Y.e ∧
      ∀ s, ∀ t ∈ Icc Y.t₁ Y.t₂, X.c (s, t) = Y.coord (s, t) := by
  obtain ⟨κ, hκ, hκid, hκmem⟩ := exists_window_clamp Y.t₁_le Y.η_pos
  have hη := Y.η_pos
  have hκw : ∀ t ∈ Icc Y.t₁ Y.t₂, κ t = t := fun t ht =>
    hκid t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hnear : ∀ t ∈ Icc Y.t₁ Y.t₂, ∀ᶠ t' in 𝓝 t, κ t' = t' := by
    intro t ht
    filter_upwards [Ioo_mem_nhds (show Y.t₁ - Y.η / 2 < t by linarith [ht.1])
      (show t < Y.t₂ + Y.η / 2 by linarith [ht.2])] with t' ht'
    exact hκid t' ⟨ht'.1.le, ht'.2.le⟩
  have hwin : ∀ t ∈ Icc Y.t₁ Y.t₂, t ∈ Icc (Y.t₁ - Y.η) (Y.t₂ + Y.η) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hκc : ContDiff ℝ ∞ fun y : ℝ × ℝ => (y.1, κ y.2) :=
    contDiff_fst.prodMk (hκ.comp contDiff_snd)
  -- smoothness
  have hc : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ => Y.coord (y.1, κ y.2)) (Ioo Y.a Y.b ×ˢ univ) := by
    intro y hy
    exact (ContDiffAt.comp y (contDiffAt_coord (y := (y.1, κ y.2)) hy.1 (hκmem y.2))
      hκc.contDiffAt).contDiffWithinAt
  have hw : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ => Y.frame (y.1, κ y.2)) (Ioo Y.a Y.b ×ˢ univ) := by
    intro y hy
    exact (ContDiffAt.comp y (contDiffAt_frame (y := (y.1, κ y.2)) hy.1 (hκmem y.2))
      hκc.contDiffAt).contDiffWithinAt
  -- the core of the window
  have hcore : ∀ {s t : ℝ} {r' : Fin E.graph.ribbons},
      (r' = Y.ρ ∧ t ∈ Icc Y.t₁ Y.t₂ ∧ |(Y.coord (s, t)).1 - Y.x₀| ≤ Y.r) →
      (r' = Y.ρ ∧ t ∈ Icc Y.t₁ Y.t₂ ∧ |(Y.coord (s, κ t)).1 - Y.x₀| ≤ Y.r) := by
    rintro s t r' ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by rwa [hκw t h2]⟩
  have hdet : ∀ s ∈ Ioo Y.a Y.b, ∀ t ∈ Icc Y.t₁ Y.t₂,
      det₂ (Y.w (s, (Y.γ Y.ρ (s, t)).2.2)) (Y.n (s, (Y.γ Y.ρ (s, t)).2.2)) ≠ 0 :=
    fun s hs t ht => Y.det_ne_zero s hs _ (Y.height_mem s hs t (hwin t ht))
  -- the clauses
  have f_injOn : ∀ s ∈ Ioo Y.a Y.b,
      InjOn (fun p => affineChart Y.K Y.w Y.n Y.x₀ (s, p)) (eventTube Y.x₀ Y.r Y.ϱ Y.h₁) := by
    intro s hs p hp p' hp' heq
    have heq' : affineChart Y.K Y.w Y.n Y.x₀ (s, p) = affineChart Y.K Y.w Y.n Y.x₀ (s, p') := heq
    have h1 := chartCoord_affineChart (K := Y.K) (x₀ := Y.x₀)
      (Y.det_ne_zero s hs p.2.2 ⟨hp.2.2.1, hp.2.2.2⟩)
    have h2 := chartCoord_affineChart (K := Y.K) (x₀ := Y.x₀)
      (Y.det_ne_zero s hs p'.2.2 ⟨hp'.2.2.1, hp'.2.2.2⟩)
    rw [← h1, ← h2, heq']
  have f_imm : ∀ s ∈ Ioo Y.a Y.b, ∀ p ∈ eventTube Y.x₀ Y.r Y.ϱ Y.h₁, ∀ v,
      fderiv ℝ (fun p => affineChart Y.K Y.w Y.n Y.x₀ (s, p)) p v = 0 → v = 0 :=
    fun s hs p hp v h => eq_zero_of_fderiv_affineChart isOpen_Ioo Y.K_contDiffOn
      Y.w_contDiffOn Y.n_contDiffOn hs (Y.det_ne_zero s hs p.2.2 ⟨hp.2.2.1, hp.2.2.2⟩) h
  have f_low : ∀ s ∈ Ioo Y.a Y.b, ∀ p : ℝ × ℝ × ℝ, |p.1 - Y.x₀| ≤ Y.r → |p.2.1| ≤ Y.ϱ →
      p.2.2 ≤ Y.c₀ → affineChart Y.K Y.w Y.n Y.x₀ (s, p) = ofBox p :=
    fun s hs p _ _ hp => affineChart_of_low (Y.low s hs p.2.2 hp)
  have f_pos : ∀ s ∈ Ioo Y.a Y.b, ∀ t ∈ Icc Y.t₁ Y.t₂,
      0 < Y.e * deriv (fun t => (Y.coord (s, κ t)).1) t := by
    intro s hs t ht
    have e : (fun t' => (Y.coord (s, κ t')).1) =ᶠ[𝓝 t] fun t' => (Y.coord (s, t')).1 := by
      filter_upwards [hnear t ht] with t' ht'
      rw [ht']
    rw [e.deriv_eq]
    exact Y.pos_deriv s hs t ht
  have f_left : ∀ s ∈ Ioo Y.a Y.b, Y.r ≤ Y.e * (Y.x₀ - (Y.coord (s, κ Y.t₁)).1) := by
    intro s hs
    rw [hκw Y.t₁ ⟨le_rfl, Y.t₁_le⟩]
    exact Y.left s hs
  have f_right : ∀ s ∈ Ioo Y.a Y.b, Y.r ≤ Y.e * ((Y.coord (s, κ Y.t₂)).1 - Y.x₀) := by
    intro s hs
    rw [hκw Y.t₂ ⟨Y.t₁_le, le_rfl⟩]
    exact Y.right s hs
  have f_strand : ∀ s ∈ Ioo Y.a Y.b, ∀ t ∈ Icc Y.t₁ Y.t₂,
      |(Y.coord (s, κ t)).1 - Y.x₀| ≤ Y.r →
      Y.γ Y.ρ (s, t) = affineChart Y.K Y.w Y.n Y.x₀ (s, Y.coord (s, κ t)) := by
    intro s hs t ht _
    rw [hκw t ht]
    exact (affineChart_chartCoord (hdet s hs t ht)).symm
  have f_framing : ∀ s ∈ Ioo Y.a Y.b, ∀ t ∈ Icc Y.t₁ Y.t₂,
      |(Y.coord (s, κ t)).1 - Y.x₀| ≤ Y.r →
      Y.ν Y.ρ (s, t) = fderiv ℝ (fun p => affineChart Y.K Y.w Y.n Y.x₀ (s, p))
        (Y.coord (s, κ t)) (Y.frame (s, κ t)) := by
    intro s hs t ht _
    rw [hκw t ht]
    exact (fderiv_affineChart_chartFrame isOpen_Ioo Y.K_contDiffOn Y.w_contDiffOn
      Y.n_contDiffOn hs (p := Y.coord (s, t)) (hdet s hs t ht) (Y.ν Y.ρ (s, t))).symm
  have f_tube : ∀ s ∈ Ioo Y.a Y.b, ∀ t ∈ Icc Y.t₁ Y.t₂,
      |(Y.coord (s, κ t)).1 - Y.x₀| ≤ Y.r →
      |(Y.coord (s, κ t)).2.1| ≤ Y.ϱ / 2 ∧ Y.c₀ < (Y.coord (s, κ t)).2.2 ∧
        (Y.coord (s, κ t)).2.2 ≤ Y.h₁ := by
    intro s hs t ht h
    rw [hκw t ht] at h ⊢
    exact Y.mem_tube s hs t ht h
  have f_half : ∀ s ∈ Ioo Y.a Y.b, ∀ t ∈ Icc Y.t₁ Y.t₂,
      |(Y.coord (s, κ t)).1 - Y.x₀| ≤ Y.r →
      0 < (ChartDip.flat (deriv (fun t => Y.coord (s, κ t)) t) (Y.frame (s, κ t))).1 * Y.v₀.1 +
        (ChartDip.flat (deriv (fun t => Y.coord (s, κ t)) t) (Y.frame (s, κ t))).2 * Y.v₀.2 := by
    intro s hs t ht h
    have e : (fun t' => Y.coord (s, κ t')) =ᶠ[𝓝 t] fun t' => Y.coord (s, t') := by
      filter_upwards [hnear t ht] with t' ht'
      rw [ht']
    rw [hκw t ht] at h ⊢
    rw [e.deriv_eq]
    exact Y.half s hs t ht h
  have f_inj : ∀ s ∈ Ioo Y.a Y.b, ∀ r' r'' t t', t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
      ¬(r' = Y.ρ ∧ t ∈ Icc Y.t₁ Y.t₂ ∧ |(Y.coord (s, κ t)).1 - Y.x₀| ≤ Y.r) →
      ¬(r'' = Y.ρ ∧ t' ∈ Icc Y.t₁ Y.t₂ ∧ |(Y.coord (s, κ t')).1 - Y.x₀| ≤ Y.r) →
      Y.γ r' (s, t) = Y.γ r'' (s, t') →
        r' = r'' ∧ (t = t' ∨ E.graph.annular r' = true ∧ |t - t'| = 1) :=
    fun s hs r' r'' t t' ht ht' h1 h2 heq =>
      Y.injective s hs r' r'' t t' ht ht' (fun h => h1 (hcore h)) (fun h => h2 (hcore h)) heq
  have f_clear : ∀ s ∈ Ioo Y.a Y.b, ∀ r' t', t' ∈ Icc (0 : ℝ) 1 →
      ¬(r' = Y.ρ ∧ t' ∈ Icc Y.t₁ Y.t₂ ∧ |(Y.coord (s, κ t')).1 - Y.x₀| ≤ Y.r) →
      ∀ p ∈ eventTube Y.x₀ Y.r Y.ϱ Y.h₁, Y.γ r' (s, t') = affineChart Y.K Y.w Y.n Y.x₀ (s, p) →
        |p.1 - Y.x₀| ≤ Y.r / 16 ∧ p.2.1 = 0 :=
    fun s hs r' t' ht' h1 p hp heq => Y.clear s hs r' t' ht' (fun h => h1 (hcore h)) p hp heq
  refine ⟨{ γ := Y.γ, ν := Y.ν, a := Y.a, b := Y.b, ρ := Y.ρ, t₁ := Y.t₁, t₂ := Y.t₂
            Φ := affineChart Y.K Y.w Y.n Y.x₀
            c := fun y => Y.coord (y.1, κ y.2)
            w := fun y => Y.frame (y.1, κ y.2)
            x₀ := Y.x₀, r := Y.r, ϱ := Y.ϱ, c₀ := Y.c₀, h₁ := Y.h₁, e := Y.e, v₀ := Y.v₀
            r_pos := Y.r_pos, ϱ_pos := Y.ϱ_pos, c₀_pos := Y.c₀_pos, e_eq := Y.e_eq
            v₀_unit := Y.v₀_unit, t₁_pos := Y.t₁_pos, t₁_le := Y.t₁_le, t₂_lt := Y.t₂_lt
            γ_contDiffOn := Y.γ_contDiffOn, ν_contDiffOn := Y.ν_contDiffOn
            periodic := Y.periodic, ends := Y.ends, independent := Y.independent
            mem_openCube := Y.mem_openCube, injective := f_inj
            Φ_contDiffOn := contDiffOn_affineChart Y.K_contDiffOn Y.w_contDiffOn Y.n_contDiffOn
            c_contDiffOn := hc, w_contDiffOn := hw, injOn := f_injOn, immersion := f_imm
            low := f_low, chart_mem_openCube := Y.chart_mem_openCube, pos_deriv := f_pos
            left := f_left, right := f_right, strand_eq := f_strand, framing_eq := f_framing
            mem_tube := f_tube, half := f_half, clear := f_clear },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun s t ht => ?_⟩
  show Y.coord (s, κ t) = Y.coord (s, t)
  rw [hκw t ht]

end ChartEvent

end Diagram

end RibbonGraphB

end
