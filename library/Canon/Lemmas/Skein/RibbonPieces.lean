/-
The vertical ribbons of the standard pictures of tangles, with their ends laid flat.
-/
import Canon.Lemmas.Skein.RibbonFlatten
import Canon.Lemmas.Skein.CrossingModel
import Canon.Lemmas.Analysis.GaussLinking.LocalFormula

/-!
# The ribbons of the standard pictures, laid flat

The standard crossing of two vertical ribbons and its two smoothings consist of rectangles: the
ribbons over the two coordinate axes, at the heights `hill` and `-hill`, and the vertical ribbons
over the four arcs of the smoothings.  After the flattening diffeomorphism
`Skein.ribbonFlatten` these rectangles leave the standard ball through its vertical faces as flat
bands, along the ends of the two bands of the standard crossing of flat bands.

This file describes the flattened rectangles and computes the Gauss linking integrals of the
cone closures of their edges, the upper edges being closed upwards and the lower edges
downwards: `4π` times the sign of the chart for the crossing, and `0` for the smoothings.

## Main definitions and results

* `GaussLinking.gaussLinking_closure_eq_zero_of_nonneg`: an inside pair whose first arcs lie above
  the plane `z = 0` and whose second arcs lie below it has unlinked closures.
* `Skein.isInsidePair_of_rectangles`: the edges of two disjoint embedded rectangles of the
  standard ball with flat ends on its vertical faces form an inside pair.
* `Skein.ribbonArc`: the vertical ribbon over an arc of a smoothing.
* `Skein.flatOver`, `Skein.flatUnder`, `Skein.flatArc`: the flattened rectangles.
-/

open Set

open scoped ContDiff

noncomputable section

namespace GaussLinking

/-- The points of a cone closure of two arcs on the side `σ` of the plane `z = 0` lie on this
side. -/
theorem closure_height_nonneg_of_nonneg {j : Fin 2 → ℝ → ℝ × ℝ × ℝ} {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (h0 : ∀ r, ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ σ * (j r v).2.2) (q : ZMod 6)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : 0 ≤ σ * (closure j σ q v).2.2 := by
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  rcases closure_apply_eq_or_eq_cone j σ q v with ⟨r, h⟩ | ⟨r, e, w, he, h⟩
  · rw [h]
    exact h0 r v hv
  · rw [h]
    rcases cone_eq σ (j r e) w with ⟨z, hz, e1⟩ | ⟨l, hl, e1⟩
    · rw [e1]
      show 0 ≤ σ * (σ * z)
      rw [← mul_assoc, hσ2]
      linarith [hz.1]
    · rw [e1]
      show 0 ≤ σ * (2 * σ)
      nlinarith

/-- **Closed curves of a cube whose arcs lie on the two sides of the plane `z = 0` are unlinked
after closing up.**  If the arcs `jP` of an inside pair lie in the half-space `z ≥ 0` and the
arcs `jN` in the half-space `z ≤ 0`, the Gauss linking integral of the images under `Φ` of the
two cone closures (upwards for `jP`, downwards for `jN`) vanishes. -/
theorem gaussLinking_closure_eq_zero_of_nonneg {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hinj : InjOn Φ cube) {jP jN : Fin 2 → ℝ → ℝ × ℝ × ℝ}
    (hJ : IsInsidePair jP jN) (hP : ∀ r, ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ (jP r v).2.2)
    (hN : ∀ r, ∀ v ∈ Icc (0 : ℝ) 1, (jN r v).2.2 ≤ 0) :
    gaussLinking 1 (fun s => Φ (chain (closure jP 1) s))
      (fun t => Φ (chain (closure jN (-1)) t)) = 0 := by
  have hcP : ContDiff ℝ 2 (chain (closure jP 1)) :=
    contDiff_chain (n := 2) (fun q => contDiff_closure 1 (by norm_cast) hJ.contDiff_pos q)
      (closure_junction 1 fun r v hv => (hJ.end_pos r v hv).1)
  have hcN : ContDiff ℝ 2 (chain (closure jN (-1))) :=
    contDiff_chain (n := 2) (fun q => contDiff_closure (-1) (by norm_cast) hJ.contDiff_neg q)
      (closure_junction (-1) fun r v hv => (hJ.end_neg r v hv).1)
  refine gaussLinking_comp_eq_zero_of_above hΦ hinj hcP hcN (chain_periodic _) (chain_periodic _)
    (fun s => ?_) (fun t => ?_) (fun s t e1 e2 => ?_)
  · obtain ⟨q, u, hu, e⟩ := exists_chain_eq (closure jP 1) s
    rw [e]
    exact (closure_mem_cube (Or.inl rfl) hJ.mem_pos hJ.lt_pos q hu).1
  · obtain ⟨q, u, hu, e⟩ := exists_chain_eq (closure jN (-1)) t
    rw [e]
    exact (closure_mem_cube (Or.inr rfl) hJ.mem_neg hJ.lt_neg q hu).1
  · obtain ⟨q, u, hu, e⟩ := exists_chain_eq (closure jP 1) s
    obtain ⟨q', v, hv, e'⟩ := exists_chain_eq (closure jN (-1)) t
    rw [e] at e1 e2 ⊢
    rw [e'] at e1 e2 ⊢
    have hp := closure_height_nonneg_of_nonneg (Or.inl rfl)
      (fun r v hv => by rw [one_mul]; exact hP r v hv) q hu
    have hn := closure_height_nonneg_of_nonneg (j := jN) (Or.inr rfl)
      (fun r v hv => by linarith [hN r v hv]) q' hv
    by_contra hc
    have hz : (closure jP 1 q u).2.2 = (closure jN (-1) q' v).2.2 := by linarith
    exact hJ.closure_ne q q' hu hv (Prod.ext e1 (Prod.ext e2 hz))

end GaussLinking

namespace Skein

open Knot (coords3 coords3_injective coords3_apply)

open GaussLinking

/-! ### Rectangles with flat ends -/

/-- **The edges of two rectangles with flat ends form an inside pair.**  Let `J 0`, `J 1` be two
disjoint embedded rectangles of the standard ball with twice continuously differentiable long
edges, which stay in the slab `|z| ≤ 1`, meet the vertical faces of the ball only in their short
sides, and whose short sides lie in the plane `z = 0` on these faces.  Then the two edges
`t = 1` and the two edges `t = -1` form an inside pair of the cube. -/
theorem isInsidePair_of_rectangles {J : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ r, ContDiff ℝ 2 (fun v : ℝ => coords3 (J r (v, 1))) ∧
      ContDiff ℝ 2 (fun v : ℝ => coords3 (J r (v, -1))))
    (hinj : ∀ r, InjOn (J r) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hdisj : Disjoint (J 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
      (J 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)))
    (hmem : ∀ r, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, J r p ∈ standardBall ∧ |J r p 2| ≤ 1)
    (hlt : ∀ r, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, max |J r p 0| |J r p 1| < 3)
    (hend : ∀ r, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, p.1 = 0 ∨ p.1 = 1 →
      J r p 2 = 0 ∧ max |J r p 0| |J r p 1| = 3) :
    IsInsidePair (fun r v => coords3 (J r (v, 1))) (fun r v => coords3 (J r (v, -1))) := by
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hIoo : ∀ v : ℝ, v ∈ Ioo (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 := fun v hv => ⟨hv.1.le, hv.2.le⟩
  have hends : ∀ v : ℝ, v = 0 ∨ v = 1 → v ∈ Icc (0 : ℝ) 1 := by
    rintro v (rfl | rfl) <;> simp
  have key : ∀ r r', ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      coords3 (J r (u, 1)) ≠ coords3 (J r' (v, -1)) := by
    intro r r' u hu v hv h
    have h' := coords3_injective h
    have hne : ∀ p q, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 → q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 →
        J 0 p ≠ J 1 q := fun p q hp hq h4 =>
      disjoint_left.1 hdisj (mem_image_of_mem _ hp) (h4 ▸ mem_image_of_mem _ hq)
    have hsame : ∀ r, J r (u, 1) ≠ J r (v, -1) := fun r h4 => by
      have h5 := congrArg Prod.snd (hinj r ⟨hu, h1⟩ ⟨hv, hm1⟩ h4)
      norm_num at h5
    fin_cases r <;> fin_cases r'
    · exact hsame 0 h'
    · exact hne _ _ ⟨hu, h1⟩ ⟨hv, hm1⟩ h'
    · exact hne _ _ ⟨hv, hm1⟩ ⟨hu, h1⟩ h'.symm
    · exact hsame 1 h'
  refine ⟨fun r => (hc r).1, fun r => (hc r).2, fun r v hv => ?_, fun r v hv => ?_,
    fun r v hv => ?_, fun r v hv => ?_, fun r v hv => ?_, fun r v hv => ?_, key,
    fun r r' u v hu hv h => ?_⟩
  · rw [coords3_apply]
    exact ⟨(mem_standardBall_iff _).1 (hmem r (v, 1) ⟨hv, h1⟩).1, (hmem r (v, 1) ⟨hv, h1⟩).2⟩
  · rw [coords3_apply]
    exact ⟨(mem_standardBall_iff _).1 (hmem r (v, -1) ⟨hv, hm1⟩).1,
      (hmem r (v, -1) ⟨hv, hm1⟩).2⟩
  · rw [coords3_apply]
    exact hlt r (v, 1) ⟨hv, h1⟩
  · rw [coords3_apply]
    exact hlt r (v, -1) ⟨hv, hm1⟩
  · rw [coords3_apply]
    exact hend r (v, 1) ⟨hends v hv, h1⟩ hv
  · rw [coords3_apply]
    exact hend r (v, -1) ⟨hends v hv, hm1⟩ hv
  · have h' := Prod.mk.inj h
    have hzP := (hend r (u, 1) ⟨hends u hu, h1⟩ hu).1
    have hzN := (hend r' (v, -1) ⟨hends v hv, hm1⟩ hv).1
    refine key r r' u (hends u hu) v (hends v hv) (Prod.ext h'.1 (Prod.ext h'.2 ?_))
    rw [coords3_apply, coords3_apply]
    show J r (u, 1) 2 = J r' (v, -1) 2
    rw [hzP, hzN]

/-! ### The ribbons over the arcs of the smoothings -/

/-- The sum of the rounded absolute value and the absolute value of a number of absolute value
at most `c`, where `c ≥ 2`, is at most `2 c`. -/
theorem smoothAbs_add_abs_le {u c : ℝ} (hc : 2 ≤ c) (hu : |u| ≤ c) : smoothAbs u + |u| ≤ 2 * c := by
  rcases le_or_gt 2 (u * u) with h | h
  · rw [smoothAbs_eq_abs h]
    linarith
  · have h1 := smoothAbs_le u
    have h2 : |u| ≤ 3 / 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    linarith

/-- The sum of the rounded absolute value and the absolute value of a number of absolute value
less than `c`, where `c > 2`, is less than `2 c`. -/
theorem smoothAbs_add_abs_lt {u c : ℝ} (hc : 2 < c) (hu : |u| < c) : smoothAbs u + |u| < 2 * c := by
  rcases le_or_gt 2 (u * u) with h | h
  · rw [smoothAbs_eq_abs h]
    linarith
  · have h1 := smoothAbs_le u
    have h2 : |u| ≤ 3 / 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    linarith

/-- The vertical ribbon over an arc of a smoothing of the standard crossing of ribbons, for two
signs `α` and `β`: `ribbonArc α β (u, s)` is the point at the height `s / 4` over the point of
the plane with `β y - α x = u` and `α x + β y = smoothAbs u`.  The arc runs from the point
`x = 3 α` of the first axis (`u = -3`) to the point `y = 3 β` of the second axis (`u = 3`), and
lies on the two axes where `u² ≥ 2`. -/
def ribbonArc (α β : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[α * ((smoothAbs p.1 - p.1) / 2), β * ((p.1 + smoothAbs p.1) / 2), p.2 / 4]

/-- First coordinate of a point of the ribbon over an arc. -/
theorem ribbonArc_apply_zero (α β : ℝ) (p : ℝ × ℝ) :
    ribbonArc α β p 0 = α * ((smoothAbs p.1 - p.1) / 2) := by
  simp [ribbonArc]

/-- Second coordinate of a point of the ribbon over an arc. -/
theorem ribbonArc_apply_one (α β : ℝ) (p : ℝ × ℝ) :
    ribbonArc α β p 1 = β * ((p.1 + smoothAbs p.1) / 2) := by
  simp [ribbonArc]

/-- Third coordinate of a point of the ribbon over an arc. -/
theorem ribbonArc_apply_two (α β : ℝ) (p : ℝ × ℝ) : ribbonArc α β p 2 = p.2 / 4 := by
  simp [ribbonArc]

/-- The ribbon over an arc is smooth. -/
theorem contDiff_ribbonArc (α β : ℝ) : ContDiff ℝ ∞ (ribbonArc α β) := by
  have e : ribbonArc α β = fun p : ℝ × ℝ => ofCoords3
      (α * ((smoothAbs p.1 - p.1) / 2), β * ((p.1 + smoothAbs p.1) / 2), p.2 / 4) :=
    funext fun p => by rw [ofCoords3_apply]; rfl
  have h := contDiff_smoothAbs
  rw [e]
  exact ofCoords3.contDiff.comp (by fun_prop)

/-- The first two coordinates of the points of the ribbon over an arc with `|u| ≤ c`, where
`c ≥ 2`, are at most `c` in absolute value. -/
theorem abs_ribbonArc_le {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) {c : ℝ} (hc : 2 ≤ c)
    {p : ℝ × ℝ} (hu : |p.1| ≤ c) : |ribbonArc α β p 0| ≤ c ∧ |ribbonArc α β p 1| ≤ c := by
  have h1 := smoothAbs_add_abs_le hc hu
  have h2 := abs_le_smoothAbs p.1
  have h3 := le_abs_self p.1
  have h4 := neg_abs_le p.1
  rw [ribbonArc_apply_zero, ribbonArc_apply_one, abs_mul, abs_mul, hα, hβ, one_mul, one_mul]
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- The first two coordinates of the points of the ribbon over an arc with `|u| < c`, where
`c > 2`, are less than `c` in absolute value. -/
theorem abs_ribbonArc_lt {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) {c : ℝ} (hc : 2 < c)
    {p : ℝ × ℝ} (hu : |p.1| < c) : |ribbonArc α β p 0| < c ∧ |ribbonArc α β p 1| < c := by
  have h1 := smoothAbs_add_abs_lt hc hu
  have h2 := abs_le_smoothAbs p.1
  have h3 := le_abs_self p.1
  have h4 := neg_abs_le p.1
  rw [ribbonArc_apply_zero, ribbonArc_apply_one, abs_mul, abs_mul, hα, hβ, one_mul, one_mul]
  exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩

/-- The part of the ribbon over an arc with `|u| ≤ 3` and `|s| ≤ 1` lies in the standard
ball. -/
theorem ribbonArc_mem_standardBall {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) {p : ℝ × ℝ}
    (hp : p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) : ribbonArc α β p ∈ standardBall := by
  have h := abs_ribbonArc_le hα hβ (c := 3) (by norm_num) (abs_le.2 hp.1)
  rw [mem_standardBall_iff, ribbonArc_apply_two]
  exact ⟨h.1, h.2, abs_le.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩

/-- The coordinate along the arc of a point of the ribbon over an arc. -/
theorem ribbonArc_sub {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) (p : ℝ × ℝ) :
    β * ribbonArc α β p 1 - α * ribbonArc α β p 0 = p.1 := by
  have hα2 : α * α = 1 := by rw [← abs_mul_abs_self, hα, mul_one]
  have hβ2 : β * β = 1 := by rw [← abs_mul_abs_self, hβ, mul_one]
  rw [ribbonArc_apply_zero, ribbonArc_apply_one]
  linear_combination ((p.1 + smoothAbs p.1) / 2) * hβ2 - ((smoothAbs p.1 - p.1) / 2) * hα2

/-- The coordinate across the arc of a point of the ribbon over an arc. -/
theorem ribbonArc_add {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) (p : ℝ × ℝ) :
    α * ribbonArc α β p 0 + β * ribbonArc α β p 1 = smoothAbs p.1 := by
  have hα2 : α * α = 1 := by rw [← abs_mul_abs_self, hα, mul_one]
  have hβ2 : β * β = 1 := by rw [← abs_mul_abs_self, hβ, mul_one]
  rw [ribbonArc_apply_zero, ribbonArc_apply_one]
  linear_combination ((p.1 + smoothAbs p.1) / 2) * hβ2 + ((smoothAbs p.1 - p.1) / 2) * hα2

/-- The ribbon over an arc is embedded. -/
theorem ribbonArc_injective {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) :
    Function.Injective (ribbonArc α β) := by
  intro p q h
  have h1 : p.1 = q.1 := by rw [← ribbonArc_sub hα hβ p, ← ribbonArc_sub hα hβ q, h]
  have h2 : p.2 / 4 = q.2 / 4 := by rw [← ribbonArc_apply_two α β p, ← ribbonArc_apply_two α β q, h]
  exact Prod.ext h1 (by linarith)

/-- The ribbons over the two arcs of a smoothing are disjoint. -/
theorem ribbonArc_ne_neg {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) (p q : ℝ × ℝ) :
    ribbonArc α β p ≠ ribbonArc (-α) (-β) q := by
  intro h
  have h1 := ribbonArc_add hα hβ p
  have h2 := ribbonArc_add (α := -α) (β := -β) (by rwa [abs_neg]) (by rwa [abs_neg]) q
  rw [← h] at h2
  linarith [one_le_smoothAbs p.1, one_le_smoothAbs q.1]

/-- **The ribbon over an arc of a smoothing inside the standard ball.**  The rectangle
`[-3, 3] × [-1, 1]` is mapped onto the part in the standard ball of the vertical ribbon
`|z| ≤ 1/4` over the arc `α x + β y = smoothAbs (β y - α x)`. -/
theorem image_ribbonArc {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) :
    ribbonArc α β '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) =
      {p | |p 2| ≤ 1 / 4 ∧ α * p 0 + β * p 1 = smoothAbs (β * p 1 - α * p 0)} ∩ standardBall := by
  have hα2 : α * α = 1 := by rw [← abs_mul_abs_self, hα, mul_one]
  have hβ2 : β * β = 1 := by rw [← abs_mul_abs_self, hβ, mul_one]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨⟨?_, ?_⟩, ribbonArc_mem_standardBall hα hβ hq⟩
    · rw [ribbonArc_apply_two]
      exact abs_le.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
    · rw [ribbonArc_sub hα hβ, ribbonArc_add hα hβ]
  · rintro ⟨⟨hz, hc⟩, hB⟩
    rw [mem_standardBall_iff] at hB
    obtain ⟨hB0, hB1, -⟩ := hB
    have hge := abs_le_smoothAbs (β * p 1 - α * p 0)
    have h0 : |α * p 0| ≤ 3 := by rw [abs_mul, hα, one_mul]; exact hB0
    have h1 : |β * p 1| ≤ 3 := by rw [abs_mul, hβ, one_mul]; exact hB1
    have h0' := abs_le.1 h0
    have h1' := abs_le.1 h1
    have hge' := abs_le.1 hge
    have hz' := abs_le.1 hz
    refine ⟨(β * p 1 - α * p 0, 4 * p 2), ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
      ?_⟩
    ext i
    fin_cases i
    · show ribbonArc α β (β * p 1 - α * p 0, 4 * p 2) 0 = p 0
      rw [ribbonArc_apply_zero, ← hc]
      linear_combination p 0 * hα2
    · show ribbonArc α β (β * p 1 - α * p 0, 4 * p 2) 1 = p 1
      rw [ribbonArc_apply_one, ← hc]
      linear_combination p 1 * hβ2
    · show ribbonArc α β (β * p 1 - α * p 0, 4 * p 2) 2 = p 2
      rw [ribbonArc_apply_two]
      ring

/-- Where `u ≤ -3/2` the ribbon over an arc is the vertical ribbon along the first axis. -/
theorem ribbonArc_of_le {α β u s : ℝ} (hu : u ≤ -(3 / 2)) :
    ribbonArc α β (u, s) = !₂[α * -u, 0, s / 4] := by
  have h : smoothAbs u = -u := by
    rw [smoothAbs_eq_abs_of_le (by rw [abs_of_nonpos (by linarith)]; linarith),
      abs_of_nonpos (by linarith)]
  unfold ribbonArc
  simp only [h]
  congr 2 <;> ring_nf

/-- Where `u ≥ 3/2` the ribbon over an arc is the vertical ribbon along the second axis. -/
theorem ribbonArc_of_ge {α β u s : ℝ} (hu : 3 / 2 ≤ u) :
    ribbonArc α β (u, s) = !₂[0, β * u, s / 4] := by
  have h : smoothAbs u = u := by
    rw [smoothAbs_eq_abs_of_le (by rw [abs_of_nonneg (by linarith)]; exact hu),
      abs_of_nonneg (by linarith)]
  unfold ribbonArc
  simp only [h]
  congr 2 <;> ring_nf

/-! ### The flattened ribbons -/

/-- The upper ribbon of the standard crossing of ribbons, laid flat at its ends: the image under
the flattening diffeomorphism of the point `(t, 0, hill t + s / 4)`. -/
def flatOver (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ribbonFlatten !₂[p.1, 0, hill p.1 + p.2 / 4]

/-- The lower ribbon of the standard crossing of ribbons, laid flat at its ends: the image under
the flattening diffeomorphism of the point `(0, t, -hill t + s / 4)`. -/
def flatUnder (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ribbonFlatten !₂[0, p.1, -hill p.1 + p.2 / 4]

/-- The ribbon over an arc of a smoothing, laid flat at its ends. -/
def flatArc (α β : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ribbonFlatten (ribbonArc α β p)

/-- The inverse of the flattening diffeomorphism recovers the upper ribbon. -/
@[simp]
theorem ribbonChart_flatOver (p : ℝ × ℝ) :
    ribbonChart (flatOver p) = !₂[p.1, 0, hill p.1 + p.2 / 4] :=
  ribbonChart_ribbonFlatten _

/-- The inverse of the flattening diffeomorphism recovers the lower ribbon. -/
@[simp]
theorem ribbonChart_flatUnder (p : ℝ × ℝ) :
    ribbonChart (flatUnder p) = !₂[0, p.1, -hill p.1 + p.2 / 4] :=
  ribbonChart_ribbonFlatten _

/-- The inverse of the flattening diffeomorphism recovers the ribbon over an arc. -/
@[simp]
theorem ribbonChart_flatArc (α β : ℝ) (p : ℝ × ℝ) :
    ribbonChart (flatArc α β p) = ribbonArc α β p :=
  ribbonChart_ribbonFlatten _

/-- The flattened upper ribbon is smooth. -/
theorem contDiff_flatOver : ContDiff ℝ ∞ flatOver := by
  have e : flatOver = fun p : ℝ × ℝ => ribbonFlatten (ofCoords3 (p.1, 0, hill p.1 + p.2 / 4)) :=
    funext fun p => by rw [ofCoords3_apply]; rfl
  have h := contDiff_hill
  rw [e]
  exact contDiff_ribbonFlatten.comp (ofCoords3.contDiff.comp (by fun_prop))

/-- The flattened lower ribbon is smooth. -/
theorem contDiff_flatUnder : ContDiff ℝ ∞ flatUnder := by
  have e : flatUnder = fun p : ℝ × ℝ =>
      ribbonFlatten (ofCoords3 (0, p.1, -hill p.1 + p.2 / 4)) :=
    funext fun p => by rw [ofCoords3_apply]; rfl
  have h := contDiff_hill
  rw [e]
  exact contDiff_ribbonFlatten.comp (ofCoords3.contDiff.comp (by fun_prop))

/-- The flattened ribbon over an arc is smooth. -/
theorem contDiff_flatArc (α β : ℝ) : ContDiff ℝ ∞ (flatArc α β) :=
  contDiff_ribbonFlatten.comp (contDiff_ribbonArc α β)

/-- **The flattened upper ribbon in coordinates.**  Over the point `t` of the first axis the
ribbon is turned about the axis by the angle with sine `twistSin t` and cosine `twistCos t`, and
its heights are compressed. -/
theorem flatOver_eq {p : ℝ × ℝ} (hp : |p.2| ≤ 1) :
    flatOver p =
      !₂[p.1, p.2 / 4 * twistSin p.1, heightSquash (hill p.1 + p.2 / 4 * twistCos p.1)] := by
  have hp' := abs_le.1 hp
  rcases le_or_gt (p.1 * p.1) 4 with h | h
  · rw [flatOver, ribbonFlatten_of_sq_le (by simpa using h) (by simp), twistSin_eq_zero h,
      twistCos_eq_one h]
    simp
  · rw [flatOver, hill_eq_zero (by linarith), zero_add, zero_add,
      ribbonFlatten_fst_axis (by nlinarith)]

/-- **The flattened lower ribbon in coordinates.**  Over the point `t` of the second axis the
ribbon is turned about the axis by the angle with sine `twistSin t` and cosine `twistCos t`, and
its heights are compressed. -/
theorem flatUnder_eq {p : ℝ × ℝ} (hp : |p.2| ≤ 1) :
    flatUnder p =
      !₂[p.2 / 4 * twistSin p.1, p.1, heightSquash (-hill p.1 + p.2 / 4 * twistCos p.1)] := by
  have hp' := abs_le.1 hp
  rcases le_or_gt (p.1 * p.1) 4 with h | h
  · rw [flatUnder, ribbonFlatten_of_sq_le (by simp) (by simpa using h), twistSin_eq_zero h,
      twistCos_eq_one h]
    simp
  · rw [flatUnder, hill_eq_zero (by linarith), neg_zero, zero_add, zero_add,
      ribbonFlatten_snd_axis (by nlinarith)]

/-- The ends of the flattened upper ribbon are the ends of the upper band of the standard
crossing of flat bands. -/
theorem flatOver_end {x s : ℝ} (hx : x = 3 ∨ x = -3) (hs : |s| ≤ 1) :
    flatOver (x, s) = overStrip (x, s) := by
  have h9 : 9 / 2 ≤ x * x := by rcases hx with rfl | rfl <;> norm_num
  rw [flatOver_eq hs, overStrip]
  simp only [twistSin_eq_one h9, twistCos_eq_zero h9, hill_eq_zero (show 1 ≤ x * x by linarith)]
  simp

/-- The ends of the flattened lower ribbon are the ends of the lower band of the standard
crossing of flat bands. -/
theorem flatUnder_end {x s : ℝ} (hx : x = 3 ∨ x = -3) (hs : |s| ≤ 1) :
    flatUnder (x, s) = underStrip (x, s) := by
  have h9 : 9 / 2 ≤ x * x := by rcases hx with rfl | rfl <;> norm_num
  rw [flatUnder_eq hs, underStrip]
  simp only [twistSin_eq_one h9, twistCos_eq_zero h9, hill_eq_zero (show 1 ≤ x * x by linarith)]
  simp

/-- The heights of the flattened upper ribbon are at most `1` in absolute value. -/
theorem abs_flatOver_two_le {p : ℝ × ℝ} (hp : |p.2| ≤ 1) : |flatOver p 2| ≤ 1 := by
  have hp' := abs_le.1 hp
  have h1 := hill_nonneg p.1
  have h2 := hill_le_one p.1
  have h3 := twistCos_nonneg p.1
  have h4 := twistCos_le_one p.1
  rw [flatOver_eq hp]
  refine abs_heightSquash_le_one (abs_le.2 ⟨?_, ?_⟩) <;> nlinarith

/-- The heights of the flattened lower ribbon are at most `1` in absolute value. -/
theorem abs_flatUnder_two_le {p : ℝ × ℝ} (hp : |p.2| ≤ 1) : |flatUnder p 2| ≤ 1 := by
  have hp' := abs_le.1 hp
  have h1 := hill_nonneg p.1
  have h2 := hill_le_one p.1
  have h3 := twistCos_nonneg p.1
  have h4 := twistCos_le_one p.1
  rw [flatUnder_eq hp]
  refine abs_heightSquash_le_one (abs_le.2 ⟨?_, ?_⟩) <;> nlinarith

/-- The part of the flattened upper ribbon with `|t| ≤ 3` and `|s| ≤ 1` lies in the standard
ball. -/
theorem flatOver_mem_standardBall {p : ℝ × ℝ} (hp : p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) :
    flatOver p ∈ standardBall := by
  have h1 := hill_nonneg p.1
  have h2 := hill_le_one p.1
  refine ribbonFlatten_mem_standardBall ((mem_standardBall_iff _).2 ⟨?_, ?_, ?_⟩)
  · simpa using abs_le.2 hp.1
  · simp
  · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact abs_le.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩

/-- The part of the flattened lower ribbon with `|t| ≤ 3` and `|s| ≤ 1` lies in the standard
ball. -/
theorem flatUnder_mem_standardBall {p : ℝ × ℝ} (hp : p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) :
    flatUnder p ∈ standardBall := by
  have h1 := hill_nonneg p.1
  have h2 := hill_le_one p.1
  refine ribbonFlatten_mem_standardBall ((mem_standardBall_iff _).2 ⟨?_, ?_, ?_⟩)
  · simp
  · simpa using abs_le.2 hp.1
  · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact abs_le.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩

/-- The part of the flattened ribbon over an arc with `|u| ≤ 3` and `|s| ≤ 1` lies in the
standard ball. -/
theorem flatArc_mem_standardBall {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) {p : ℝ × ℝ}
    (hp : p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) : flatArc α β p ∈ standardBall :=
  ribbonFlatten_mem_standardBall (ribbonArc_mem_standardBall hα hβ hp)

/-- The flattened upper ribbon is embedded. -/
theorem flatOver_injective : Function.Injective flatOver := by
  intro p q h
  have h' := congrArg ribbonChart h
  rw [ribbonChart_flatOver, ribbonChart_flatOver] at h'
  have h0 := congrFun (congrArg WithLp.ofLp h') 0
  have h2 := congrFun (congrArg WithLp.ofLp h') 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    at h0 h2
  rw [h0] at h2
  exact Prod.ext h0 (by linarith)

/-- The flattened lower ribbon is embedded. -/
theorem flatUnder_injective : Function.Injective flatUnder := by
  intro p q h
  have h' := congrArg ribbonChart h
  rw [ribbonChart_flatUnder, ribbonChart_flatUnder] at h'
  have h1 := congrFun (congrArg WithLp.ofLp h') 1
  have h2 := congrFun (congrArg WithLp.ofLp h') 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at h1 h2
  rw [h1] at h2
  exact Prod.ext h1 (by linarith)

/-- The flattened ribbon over an arc is embedded. -/
theorem flatArc_injective {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) :
    Function.Injective (flatArc α β) := by
  intro p q h
  have h' := congrArg ribbonChart h
  rw [ribbonChart_flatArc, ribbonChart_flatArc] at h'
  exact ribbonArc_injective hα hβ h'

/-- The two flattened ribbons of the crossing are disjoint. -/
theorem flatOver_ne_flatUnder {p q : ℝ × ℝ} (hp : |p.2| ≤ 1) (hq : |q.2| ≤ 1) :
    flatOver p ≠ flatUnder q := by
  intro h
  have hp' := abs_le.1 hp
  have hq' := abs_le.1 hq
  have h' := congrArg ribbonChart h
  rw [ribbonChart_flatOver, ribbonChart_flatUnder] at h'
  have h0 := congrFun (congrArg WithLp.ofLp h') 0
  have h1 := congrFun (congrArg WithLp.ofLp h') 1
  have h2 := congrFun (congrArg WithLp.ofLp h') 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at h0 h1 h2
  rw [h0, ← h1, hill_zero] at h2
  linarith

/-- The flattened ribbons over the two arcs of a smoothing are disjoint. -/
theorem flatArc_ne_neg {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) (p q : ℝ × ℝ) :
    flatArc α β p ≠ flatArc (-α) (-β) q := by
  intro h
  have h' := congrArg ribbonChart h
  rw [ribbonChart_flatArc, ribbonChart_flatArc] at h'
  exact ribbonArc_ne_neg hα hβ p q h'

/-- Between its ends the flattened upper ribbon stays off the vertical faces of the ball. -/
theorem flatOver_lt {p : ℝ × ℝ} (hp : |p.1| < 3) (hs : |p.2| ≤ 1) :
    max |flatOver p 0| |flatOver p 1| < 3 := by
  have hs' := abs_le.1 hs
  have h1 := twistSin_nonneg p.1
  have h2 := twistSin_le_one p.1
  rw [flatOver_eq hs]
  refine max_lt (by simpa using hp) ?_
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩

/-- Between its ends the flattened lower ribbon stays off the vertical faces of the ball. -/
theorem flatUnder_lt {p : ℝ × ℝ} (hp : |p.1| < 3) (hs : |p.2| ≤ 1) :
    max |flatUnder p 0| |flatUnder p 1| < 3 := by
  have hs' := abs_le.1 hs
  have h1 := twistSin_nonneg p.1
  have h2 := twistSin_le_one p.1
  rw [flatUnder_eq hs]
  refine max_lt ?_ (by simpa using hp)
  simp only [Matrix.cons_val_zero]
  exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩

/-- Between its ends the flattened ribbon over an arc stays off the vertical faces of the
ball. -/
theorem flatArc_lt {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) {p : ℝ × ℝ} (hp : |p.1| < 3) :
    max |flatArc α β p 0| |flatArc α β p 1| < 3 := by
  have h := abs_ribbonArc_lt hα hβ (c := 3) (by norm_num) hp
  exact ribbonFlatten_lt (max_lt h.1 h.2)

/-- The flattened ribbon over an arc, where the arc lies on the first axis. -/
theorem flatArc_of_le {α β u s : ℝ} (hu : u ≤ -(3 / 2)) (hs : |s| ≤ 1) :
    flatArc α β (u, s) =
      !₂[α * -u, s / 4 * twistSin (α * -u), heightSquash (s / 4 * twistCos (α * -u))] := by
  have hs' := abs_le.1 hs
  rw [flatArc, ribbonArc_of_le hu, ribbonFlatten_fst_axis (by nlinarith)]

/-- The flattened ribbon over an arc, where the arc lies on the second axis. -/
theorem flatArc_of_ge {α β u s : ℝ} (hu : 3 / 2 ≤ u) (hs : |s| ≤ 1) :
    flatArc α β (u, s) =
      !₂[s / 4 * twistSin (β * u), β * u, heightSquash (s / 4 * twistCos (β * u))] := by
  have hs' := abs_le.1 hs
  rw [flatArc, ribbonArc_of_ge hu, ribbonFlatten_snd_axis (by nlinarith)]

/-- The flattened ribbon over an arc, away from the arms. -/
theorem flatArc_of_sq_le {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) {p : ℝ × ℝ}
    (hu : p.1 * p.1 ≤ 4) :
    flatArc α β p = !₂[ribbonArc α β p 0, ribbonArc α β p 1, heightSquash (p.2 / 4)] := by
  have h := abs_ribbonArc_le hα hβ (c := 2) le_rfl (p := p) (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
  have h0 := abs_le.1 h.1
  have h1 := abs_le.1 h.2
  rw [flatArc, ribbonFlatten_of_sq_le (by nlinarith) (by nlinarith), ribbonArc_apply_two]

/-- **The heights of the flattened ribbon over an arc.**  The point with transverse coordinate
`s` lies at the height `heightSquash (s / 4 * c)` for some `c` in `[0, 1]`: the ribbon is vertical,
turned by an angle of at most a quarter turn. -/
theorem exists_flatArc_apply_two {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) {p : ℝ × ℝ}
    (hs : |p.2| ≤ 1) : ∃ c ∈ Icc (0 : ℝ) 1, flatArc α β p 2 = heightSquash (p.2 / 4 * c) := by
  rcases le_or_gt (p.1 * p.1) 4 with h | h
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [flatArc_of_sq_le hα hβ h, mul_one]
    simp
  · rcases le_or_gt p.1 0 with h0 | h0
    · refine ⟨twistCos (α * -p.1), ⟨twistCos_nonneg _, twistCos_le_one _⟩, ?_⟩
      rw [show p = (p.1, p.2) from rfl, flatArc_of_le (by nlinarith) hs]
      simp
    · refine ⟨twistCos (β * p.1), ⟨twistCos_nonneg _, twistCos_le_one _⟩, ?_⟩
      rw [show p = (p.1, p.2) from rfl, flatArc_of_ge (by nlinarith) hs]
      simp

/-- The heights of the flattened ribbon over an arc are at most `1` in absolute value. -/
theorem abs_flatArc_two_le {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) {p : ℝ × ℝ}
    (hs : |p.2| ≤ 1) : |flatArc α β p 2| ≤ 1 := by
  obtain ⟨c, hc, e⟩ := exists_flatArc_apply_two hα hβ hs
  have hs' := abs_le.1 hs
  rw [e]
  refine abs_heightSquash_le_one (abs_le.2 ⟨?_, ?_⟩) <;> nlinarith [hc.1, hc.2]

/-- The end `u = -3` of the flattened ribbon over an arc is the end `x = 3α` of the upper band of
the standard crossing of flat bands. -/
theorem flatArc_neg_three {α β s : ℝ} (hα : |α| = 1) (hs : |s| ≤ 1) :
    flatArc α β (-3, s) = overStrip (3 * α, s) := by
  have hα2 : α * α = 1 := by rw [← abs_mul_abs_self, hα, mul_one]
  have h9 : 9 / 2 ≤ α * - -3 * (α * - -3) := by nlinarith
  rw [flatArc_of_le (by norm_num) hs, twistSin_eq_one h9, twistCos_eq_zero h9, overStrip,
    hill_eq_zero (by nlinarith)]
  simp only [mul_one, mul_zero, heightSquash_zero, neg_neg]
  rw [mul_comm]

/-- The end `u = 3` of the flattened ribbon over an arc is the end `y = 3β` of the lower band of
the standard crossing of flat bands. -/
theorem flatArc_three {α β s : ℝ} (hβ : |β| = 1) (hs : |s| ≤ 1) :
    flatArc α β (3, s) = underStrip (3 * β, s) := by
  have hβ2 : β * β = 1 := by rw [← abs_mul_abs_self, hβ, mul_one]
  have h9 : 9 / 2 ≤ β * 3 * (β * 3) := by nlinarith
  rw [flatArc_of_ge (by norm_num) hs, twistSin_eq_one h9, twistCos_eq_zero h9, underStrip,
    hill_eq_zero (by nlinarith)]
  simp only [mul_one, mul_zero, heightSquash_zero, neg_zero]
  rw [mul_comm]

/-! ### The model of the crossing of two ribbons -/

/-- The two flattened ribbons of the standard crossing of ribbons, as rectangles
`[0, 1] × [-1, 1]` of the standard ball: the upper ribbon run through from west to east, and the
lower ribbon from south to north, both with the transverse coordinate pointing upwards. -/
def flatCrossingPiece : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![fun p => flatOver (-3 + 6 * p.1, p.2), fun p => flatUnder (-3 + 6 * p.1, p.2)]

/-- The edges `s = τ` of the two flattened ribbons of the crossing, in coordinates. -/
def flatCrossingEdge (τ : ℝ) : Fin 2 → ℝ → ℝ × ℝ × ℝ :=
  fun r v => coords3 (flatCrossingPiece r (v, τ))

/-- The edge `s = τ` of the flattened upper ribbon. -/
theorem flatCrossingEdge_zero {τ : ℝ} (hτ : |τ| ≤ 1) (v : ℝ) :
    flatCrossingEdge τ 0 v = (-3 + 6 * v, τ / 4 * twistSin (-3 + 6 * v),
      heightSquash (hill (-3 + 6 * v) + τ / 4 * twistCos (-3 + 6 * v))) := by
  show coords3 (flatOver (-3 + 6 * v, τ)) = _
  rw [flatOver_eq (p := (-3 + 6 * v, τ)) hτ, coords3_apply]
  rfl

/-- The edge `s = τ` of the flattened lower ribbon. -/
theorem flatCrossingEdge_one {τ : ℝ} (hτ : |τ| ≤ 1) (v : ℝ) :
    flatCrossingEdge τ 1 v = (τ / 4 * twistSin (-3 + 6 * v), -3 + 6 * v,
      heightSquash (-hill (-3 + 6 * v) + τ / 4 * twistCos (-3 + 6 * v))) := by
  show coords3 (flatUnder (-3 + 6 * v, τ)) = _
  rw [flatUnder_eq (p := (-3 + 6 * v, τ)) hτ, coords3_apply]
  rfl

/-- The parameters of the rectangles of the crossing lie in the rectangle
`[-3, 3] × [-1, 1]`. -/
theorem flatCrossing_param_mem {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    ((-3 + 6 * p.1, p.2) : ℝ × ℝ) ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 :=
  ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩

/-- **The hypotheses of the local formula for the two flattened ribbons of the crossing.** -/
theorem flatCrossingPiece_pair :
    (∀ r, ContinuousOn (flatCrossingPiece r) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∧
      (∀ r, InjOn (flatCrossingPiece r) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∧
      (∀ r, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, flatCrossingPiece r p ∈ standardBall) ∧
      Disjoint (flatCrossingPiece 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
        (flatCrossingPiece 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∧
      IsInsidePair (flatCrossingEdge 1) (flatCrossingEdge (-1)) := by
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ :=
    (WithTop.coe_le_coe.2 le_top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
  have hcO : Continuous fun p : ℝ × ℝ => flatOver (-3 + 6 * p.1, p.2) :=
    contDiff_flatOver.continuous.comp (by fun_prop)
  have hcU : Continuous fun p : ℝ × ℝ => flatUnder (-3 + 6 * p.1, p.2) :=
    contDiff_flatUnder.continuous.comp (by fun_prop)
  have hJc : ∀ r, ContinuousOn (flatCrossingPiece r) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    intro r
    fin_cases r
    · exact hcO.continuousOn
    · exact hcU.continuousOn
  have hJi : ∀ r, InjOn (flatCrossingPiece r) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    intro r
    fin_cases r
    · intro p _ q _ hpq
      have h1 := flatOver_injective hpq
      rw [Prod.mk.injEq] at h1
      exact Prod.ext (by linarith [h1.1]) h1.2
    · intro p _ q _ hpq
      have h1 := flatUnder_injective hpq
      rw [Prod.mk.injEq] at h1
      exact Prod.ext (by linarith [h1.1]) h1.2
  have hJm : ∀ r, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      flatCrossingPiece r p ∈ standardBall := by
    intro r p hp
    fin_cases r
    · exact flatOver_mem_standardBall (flatCrossing_param_mem hp)
    · exact flatUnder_mem_standardBall (flatCrossing_param_mem hp)
  have hJd : Disjoint (flatCrossingPiece 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
      (flatCrossingPiece 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
    exact flatOver_ne_flatUnder (p := (-3 + 6 * p.1, p.2)) (q := (-3 + 6 * q.1, q.2))
      (abs_le.2 hp.2) (abs_le.2 hq.2) h.symm
  refine ⟨hJc, hJi, hJm, hJd, ?_⟩
  have hlin : ∀ τ : ℝ, ContDiff ℝ 2 fun v : ℝ => ((-3 + 6 * v, τ) : ℝ × ℝ) := fun τ => by
    fun_prop
  have habs : ∀ p : ℝ × ℝ, p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 → |-3 + 6 * p.1| < 3 :=
    fun p hp => abs_lt.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  have hx : ∀ p : ℝ × ℝ, p.1 = 0 ∨ p.1 = 1 → -3 + 6 * p.1 = 3 ∨ -3 + 6 * p.1 = -3 := by
    rintro p (h | h) <;> rw [h] <;> norm_num
  have h3 : ∀ x : ℝ, x = 3 ∨ x = -3 → |x| = 3 := by
    rintro x (rfl | rfl) <;> norm_num
  have hq : ∀ s : ℝ, s ∈ Icc (-1 : ℝ) 1 → |s / 4| ≤ 3 := fun s hs =>
    abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine isInsidePair_of_rectangles (J := flatCrossingPiece) (fun r => ?_) hJi hJd
    (fun r p hp => ⟨hJm r p hp, ?_⟩) (fun r p hp => ?_) (fun r p hp hp0 => ?_)
  · fin_cases r
    · exact ⟨coords3.contDiff.comp ((contDiff_flatOver.of_le h2).comp (hlin 1)),
        coords3.contDiff.comp ((contDiff_flatOver.of_le h2).comp (hlin (-1)))⟩
    · exact ⟨coords3.contDiff.comp ((contDiff_flatUnder.of_le h2).comp (hlin 1)),
        coords3.contDiff.comp ((contDiff_flatUnder.of_le h2).comp (hlin (-1)))⟩
  · fin_cases r
    · exact abs_flatOver_two_le (p := (-3 + 6 * p.1, p.2)) (abs_le.2 hp.2)
    · exact abs_flatUnder_two_le (p := (-3 + 6 * p.1, p.2)) (abs_le.2 hp.2)
  · fin_cases r
    · exact flatOver_lt (p := (-3 + 6 * p.1, p.2)) (habs p hp) (abs_le.2 hp.2)
    · exact flatUnder_lt (p := (-3 + 6 * p.1, p.2)) (habs p hp) (abs_le.2 hp.2)
  · fin_cases r
    · show flatOver (-3 + 6 * p.1, p.2) 2 = 0 ∧
        max |flatOver (-3 + 6 * p.1, p.2) 0| |flatOver (-3 + 6 * p.1, p.2) 1| = 3
      rw [flatOver_end (hx p hp0) (abs_le.2 hp.2), overStrip_apply_zero, overStrip_apply_one,
        overStrip_apply_two, h3 _ (hx p hp0)]
      exact ⟨hill_eq_zero (by rcases hx p hp0 with h | h <;> rw [h] <;> norm_num),
        max_eq_left (hq _ hp.2)⟩
    · show flatUnder (-3 + 6 * p.1, p.2) 2 = 0 ∧
        max |flatUnder (-3 + 6 * p.1, p.2) 0| |flatUnder (-3 + 6 * p.1, p.2) 1| = 3
      rw [flatUnder_end (hx p hp0) (abs_le.2 hp.2), underStrip_apply_zero, underStrip_apply_one,
        underStrip_apply_two, h3 _ (hx p hp0)]
      exact ⟨by rw [hill_eq_zero (by rcases hx p hp0 with h | h <;> rw [h] <;> norm_num),
        neg_zero], max_eq_right (hq _ hp.2)⟩

end Skein
