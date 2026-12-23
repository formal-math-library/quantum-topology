/-
The bigon without a point of its right edge: a surface with three boundary edges, and ribbons
in it.
-/
import Canon.Lemmas.Skein.BigonIsotopies
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# The bigon without a point of its right edge

The strip `[0, 1] × ℝ` without the point `(1, 1/2)` of its right edge is a disc without three
points of its boundary circle, an ideal triangle.  Its boundary has three connected components:
the left edge `x = 0`, and the two parts `y < 1/2` and `y > 1/2` of the right edge `x = 1`.

Ribbons over curves of the strip that do not end at the removed point are ribbons of this
surface.  Two of their ends on the right edge, one below and one above the removed point, lie on
different boundary edges, so their heights are independent.

## Main definitions and statements

* `Skein.BigonTriangle.surface`: the strip without the point `(1, 1/2)`.
* `Skein.BigonTriangle.connectedComponentIn_eq_iff`: two boundary points lie on one boundary
  edge exactly when they have the same first coordinate and, on the right edge, lie on the same
  side of the removed point.
* `Skein.BigonTriangle.IsRibbonFamily X Y H`: the curves `t ↦ (X j t, Y j t)` with the heights
  `H j` are the middle lines of the ribbons of a boundary tangle of the thickened surface.
* `Skein.BigonTriangle.ribbonTangle X Y H h σ`: the stated tangle of these ribbons.
* `Skein.BigonTriangle.isotopic_ribbonTangle`: a smooth family of families of ribbons is an
  isotopy.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace BigonTriangle

/-- The point `(1, 1/2)` of the right edge of the strip. -/
def notch : Icc (0 : ℝ) 1 × ℝ :=
  (⟨1, right_mem_Icc.2 zero_le_one⟩, 1 / 2)

/-- The strip `[0, 1] × ℝ` without the point `(1, 1/2)` of its right edge, as an open subset of
the strip. -/
def surface : TopologicalSpace.Opens (Icc (0 : ℝ) 1 × ℝ) :=
  ⟨{notch}ᶜ, isOpen_compl_singleton⟩

/-- A point of the strip lies in the surface when it is not the point `(1, 1/2)`. -/
theorem mem_surface_iff (z : Icc (0 : ℝ) 1 × ℝ) :
    z ∈ surface ↔ ((z.1 : ℝ) = 1 → z.2 ≠ 1 / 2) := by
  change z ∉ ({notch} : Set (Icc (0 : ℝ) 1 × ℝ)) ↔ _
  rw [mem_singleton_iff]
  constructor
  · intro h h1 h2
    exact h (Prod.ext (Subtype.ext h1) h2)
  · rintro h rfl
    exact h rfl rfl

/-- The identity of the strip as a map to the surface.  The point `(1, 1/2)`, which has no
image, is sent to the point `(0, 0)`. -/
def toSurface (z : Icc (0 : ℝ) 1 × ℝ) : surface :=
  open Classical in
  if h : z ∈ surface then ⟨z, h⟩
  else ⟨(⟨0, left_mem_Icc.2 zero_le_one⟩, 0),
    (mem_surface_iff _).2 fun h => absurd h zero_ne_one⟩

/-- On the surface the map `toSurface` is the identity. -/
theorem coe_toSurface {z : Icc (0 : ℝ) 1 × ℝ} (h : z ∈ surface) :
    (toSurface z : Icc (0 : ℝ) 1 × ℝ) = z := by
  simp [toSurface, h]

/-- A map into the strip with values in the surface, smooth on a set, is smooth on this set as a
map into the surface. -/
theorem contMDiffOn_toSurface_comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] {f : N → Icc (0 : ℝ) 1 × ℝ} {s : Set N}
    (hf : ContMDiffOn J ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ f s) (hmem : ∀ x ∈ s, f x ∈ surface) :
    ContMDiffOn J ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ (fun x => toSurface (f x)) s := by
  intro x hx
  rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
  exact (hf x hx).congr (fun y hy => coe_toSurface (hmem y hy)) (coe_toSurface (hmem x hx))

/-! ### The three boundary edges -/

/-- A point of the surface lies on its boundary exactly when its first coordinate is `0` or
`1`. -/
theorem mem_boundary_iff (y : surface) :
    y ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface ↔
      ((y : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 ∨ ((y : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 := by
  rw [← mem_boundary_strip_iff]
  change ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).IsBoundaryPoint y ↔
    ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).IsBoundaryPoint (y : Icc (0 : ℝ) 1 × ℝ)
  rw [ModelWithCorners.isBoundaryPoint_iff, ModelWithCorners.isBoundaryPoint_iff]
  rfl

/-- **The boundary edges.**  Two boundary points of the surface on the same connected component
of the boundary have the same first coordinate, and if they lie on the right edge they lie on
the same side of the removed point `(1, 1/2)`. -/
theorem ends_of_connectedComponentIn_eq {x y : surface}
    (hx : x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface)
    (hy : y ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface)
    (h : connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) x =
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) y) :
    ((x : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = ((y : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) ∧
      (((x : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 →
        (1 / 2 < (x : Icc (0 : ℝ) 1 × ℝ).2 ↔ 1 / 2 < (y : Icc (0 : ℝ) 1 × ℝ).2)) := by
  set B := ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface with hB
  have hxm : x ∈ connectedComponentIn B x := mem_connectedComponentIn hx
  have hym : y ∈ connectedComponentIn B x := by
    rw [h]
    exact mem_connectedComponentIn hy
  have hf : Continuous fun z : surface => ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hg : Continuous fun z : surface => (z : Icc (0 : ℝ) 1 × ℝ).2 :=
    continuous_snd.comp continuous_subtype_val
  have himf := (isPreconnected_connectedComponentIn (F := B) (x := x)).image _ hf.continuousOn
  have himg := (isPreconnected_connectedComponentIn (F := B) (x := x)).image _ hg.continuousOn
  -- the first coordinate is constant on the component
  have hconst : ∀ z ∈ connectedComponentIn B x,
      ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = ((x : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) := by
    intro z hz
    by_contra hne
    have hz' := (mem_boundary_iff z).1 (connectedComponentIn_subset _ _ hz)
    have hx' := (mem_boundary_iff x).1 hx
    have hhalf : (1 / 2 : ℝ) ∈ (fun z : surface => ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ)) ''
        connectedComponentIn B x := by
      rcases hz' with a | a <;> rcases hx' with b | b
      · exact absurd (a.trans b.symm) hne
      · exact himf.Icc_subset ⟨z, hz, a⟩ ⟨x, hxm, b⟩ ⟨by norm_num, by norm_num⟩
      · exact himf.Icc_subset ⟨x, hxm, b⟩ ⟨z, hz, a⟩ ⟨by norm_num, by norm_num⟩
      · exact absurd (a.trans b.symm) hne
    obtain ⟨w, hw, e⟩ := hhalf
    have e' : ((w : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 / 2 := e
    rcases (mem_boundary_iff w).1 (connectedComponentIn_subset _ _ hw) with a | a <;>
      rw [a] at e' <;> norm_num at e'
  refine ⟨(hconst y hym).symm, fun hx1 => ?_⟩
  have hno : ∀ a b : surface, a ∈ connectedComponentIn B x → b ∈ connectedComponentIn B x →
      1 / 2 < (a : Icc (0 : ℝ) 1 × ℝ).2 → 1 / 2 < (b : Icc (0 : ℝ) 1 × ℝ).2 := by
    intro a b ha hb hpos
    by_contra hneg
    obtain ⟨w, hw, e⟩ := himg.Icc_subset ⟨b, hb, rfl⟩ ⟨a, ha, rfl⟩
      (⟨not_lt.1 hneg, hpos.le⟩ : (1 / 2 : ℝ) ∈ Icc _ _)
    have e' : (w : Icc (0 : ℝ) 1 × ℝ).2 = 1 / 2 := e
    exact (mem_surface_iff _).1 w.2 ((hconst w hw).trans hx1) e'
  exact ⟨hno x y hxm hym, hno y x hym hxm⟩

/-- Two boundary points of the surface with the same first coordinate lie on the same connected
component of the boundary when the vertical segment between them lies in the surface. -/
theorem connectedComponentIn_eq_of_segment {x y : surface}
    (hx : x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface)
    (hxy : (x : Icc (0 : ℝ) 1 × ℝ).1 = (y : Icc (0 : ℝ) 1 × ℝ).1)
    (h : ∀ t ∈ uIcc (x : Icc (0 : ℝ) 1 × ℝ).2 (y : Icc (0 : ℝ) 1 × ℝ).2,
      ((x : Icc (0 : ℝ) 1 × ℝ).1, t) ∈ surface) :
    connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) x =
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) y := by
  set B := ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface with hB
  set J := uIcc (x : Icc (0 : ℝ) 1 × ℝ).2 (y : Icc (0 : ℝ) 1 × ℝ).2 with hJ
  let g : J → surface := fun t => ⟨((x : Icc (0 : ℝ) 1 × ℝ).1, (t : ℝ)), h t t.2⟩
  have hg : Continuous g :=
    Continuous.subtype_mk (continuous_const.prodMk continuous_subtype_val) _
  have : PreconnectedSpace J := Subtype.preconnectedSpace isPreconnected_uIcc
  have hpre : IsPreconnected (range g) := isPreconnected_range hg
  have hxr : x ∈ range g := ⟨⟨_, left_mem_uIcc⟩, Subtype.ext rfl⟩
  have hyr : y ∈ range g := ⟨⟨_, right_mem_uIcc⟩, Subtype.ext (Prod.ext hxy rfl)⟩
  have hsub : range g ⊆ B := by
    rintro _ ⟨t, rfl⟩
    exact (mem_boundary_iff _).2 ((mem_boundary_iff x).1 hx)
  exact connectedComponentIn_eq (hpre.subset_connectedComponentIn hxr hsub hyr)

/-- **The three boundary edges.**  Two boundary points of the surface lie on the same connected
component of its boundary exactly when they have the same first coordinate and, if they lie on
the right edge, lie on the same side of the removed point `(1, 1/2)`: the boundary edges are the
left edge and the two parts `y < 1/2` and `y > 1/2` of the right edge. -/
theorem connectedComponentIn_eq_iff {x y : surface}
    (hx : x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface)
    (hy : y ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) :
    connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) x =
        connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) y ↔
      ((x : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = ((y : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) ∧
        (((x : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 →
          (1 / 2 < (x : Icc (0 : ℝ) 1 × ℝ).2 ↔ 1 / 2 < (y : Icc (0 : ℝ) 1 × ℝ).2)) := by
  refine ⟨ends_of_connectedComponentIn_eq hx hy, fun ⟨h1, h2⟩ => ?_⟩
  refine connectedComponentIn_eq_of_segment hx (Subtype.ext h1) fun t ht => ?_
  rw [mem_surface_iff]
  intro hx1 ht'
  have hx1' : ((x : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 := hx1
  have ht2 : t = 1 / 2 := ht'
  have hxs := (mem_surface_iff _).1 x.2 hx1'
  have hys := (mem_surface_iff _).1 y.2 (h1 ▸ hx1')
  rw [ht2, mem_uIcc] at ht
  rcases lt_or_gt_of_ne hxs with hlt | hgt
  · have hy' : (y : Icc (0 : ℝ) 1 × ℝ).2 < 1 / 2 :=
      lt_of_le_of_ne (not_lt.1 fun hc => absurd ((h2 hx1').2 hc) (not_lt.2 hlt.le)) hys
    rcases ht with ⟨h, h'⟩ | ⟨h, h'⟩ <;> linarith
  · have hy' : 1 / 2 < (y : Icc (0 : ℝ) 1 × ℝ).2 := (h2 hx1').1 hgt
    rcases ht with ⟨h, h'⟩ | ⟨h, h'⟩ <;> linarith

/-! ### Ribbons over curves of the surface -/

open Bigon

/-- The curve of the surface with the coordinate functions `X` and `Y`. -/
def curve (X Y : ℝ → ℝ) (t : ℝ) : surface :=
  toSurface (stripCurve X Y t)

/-- The vertical band of half-width `1 / 4` over the curve `t ↦ (X t, Y t)` of the surface, with
its middle line at the height `H t`. -/
def ribbonBand (X Y H : ℝ → ℝ) : ℝ × ℝ → surface × ℝ :=
  verticalBand (curve X Y) H (1 / 4)

/-- The curves `t ↦ (X j t, Y j t)`, `0 ≤ t ≤ 1`, with the height functions `H j`, are the middle
lines of the ribbons of a boundary tangle of the thickened surface: they are smooth with nonzero
velocity, they lie in the strip and meet its two edges exactly at their end points, none of
which is the removed point `(1, 1/2)`; where two of them cross (or one crosses itself) the
heights differ by more than `1 / 2`, and so do the heights of two distinct end points on the
same boundary edge: on the left edge, or on the right edge on the same side of the removed
point. -/
structure IsRibbonFamily {m : ℕ} (X Y H : Fin m → ℝ → ℝ) : Prop where
  contDiffOn_fst : ∀ j, ContDiffOn ℝ ∞ (X j) (Icc 0 1)
  contDiffOn_snd : ∀ j, ContDiffOn ℝ ∞ (Y j) (Icc 0 1)
  contDiffOn_height : ∀ j, ContDiffOn ℝ ∞ (H j) (Icc 0 1)
  mem_Icc : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, X j t ∈ Icc (0 : ℝ) 1
  boundary_iff : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (X j t = 0 ∨ X j t = 1) ↔ (t = 0 ∨ t = 1)
  velocity : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
    (∃ d, d ≠ 0 ∧ HasDerivWithinAt (X j) d (Icc 0 1) t) ∨
      (∃ d, d ≠ 0 ∧ HasDerivWithinAt (Y j) d (Icc 0 1) t)
  separated : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, X j t = X j' t' →
    Y j t = Y j' t' → (j = j' ∧ t = t') ∨ 1 / 2 < |H j t - H j' t'|
  ne_notch : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), X j t = 1 → Y j t ≠ 1 / 2
  ends_separated : ∀ j j', ∀ t ∈ ({0, 1} : Set ℝ), ∀ t' ∈ ({0, 1} : Set ℝ), X j t = X j' t' →
    (X j t = 1 → (1 / 2 < Y j t ↔ 1 / 2 < Y j' t')) →
    (j = j' ∧ t = t') ∨ 1 / 2 < |H j t - H j' t'|

variable {m : ℕ} {L : Type*}

/-- Ribbons of a boundary tangle of the thickened strip none of which ends at the point
`(1, 1/2)` are ribbons of a boundary tangle of the thickened surface. -/
theorem _root_.Skein.Bigon.IsRibbonFamily.triangle {X Y H : Fin m → ℝ → ℝ}
    (h : Bigon.IsRibbonFamily X Y H)
    (hn : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), X j t = 1 → Y j t ≠ 1 / 2) : IsRibbonFamily X Y H where
  contDiffOn_fst := h.contDiffOn_fst
  contDiffOn_snd := h.contDiffOn_snd
  contDiffOn_height := h.contDiffOn_height
  mem_Icc := h.mem_Icc
  boundary_iff := h.boundary_iff
  velocity := h.velocity
  separated := h.separated
  ne_notch := hn
  ends_separated := fun j j' t ht t' ht' e _ => h.ends_separated j j' t ht t' ht' e

/-- The points of the curves of a family of ribbons lie in the surface. -/
theorem IsRibbonFamily.stripCurve_mem {X Y H : Fin m → ℝ → ℝ} (h : IsRibbonFamily X Y H)
    (j : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : stripCurve (X j) (Y j) t ∈ surface := by
  rw [mem_surface_iff, stripCurve_fst_coe _ (h.mem_Icc j t ht)]
  intro h1
  exact h.ne_notch j t ((h.boundary_iff j t ht).1 (Or.inr h1)) h1

/-- The points of the curves of a family of ribbons, as points of the strip. -/
theorem IsRibbonFamily.coe_curve {X Y H : Fin m → ℝ → ℝ} (h : IsRibbonFamily X Y H)
    (j : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (curve (X j) (Y j) t : Icc (0 : ℝ) 1 × ℝ) = stripCurve (X j) (Y j) t :=
  coe_toSurface (h.stripCurve_mem j ht)

/-- The first coordinate of a point of a curve of a family of ribbons. -/
theorem IsRibbonFamily.curve_fst {X Y H : Fin m → ℝ → ℝ} (h : IsRibbonFamily X Y H)
    (j : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((curve (X j) (Y j) t : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = X j t := by
  rw [h.coe_curve j ht]
  exact stripCurve_fst_coe _ (h.mem_Icc j t ht)

/-- The second coordinate of a point of a curve of a family of ribbons. -/
theorem IsRibbonFamily.curve_snd {X Y H : Fin m → ℝ → ℝ} (h : IsRibbonFamily X Y H)
    (j : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (curve (X j) (Y j) t : Icc (0 : ℝ) 1 × ℝ).2 = Y j t := by
  rw [h.coe_curve j ht]
  rfl

/-- Ribbons over curves of the surface form a boundary tangle. -/
theorem IsRibbonFamily.isTangleParam {X Y H : Fin m → ℝ → ℝ} (h : IsRibbonFamily X Y H)
    (c : Fin 0 → ℝ × ℝ → surface × ℝ) :
    IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) c
      (fun j => ribbonBand (X j) (Y j) (H j)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hbd : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      (curve (X j) (Y j) t ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface ↔ t = 0 ∨ t = 1) := by
    intro j t ht
    rw [mem_boundary_iff, h.curve_fst j ht]
    exact h.boundary_iff j t ht
  have hend : ∀ t ∈ ({0, 1} : Set ℝ), t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl)
    exacts [h0, h1]
  have hsm : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ (curve (X j) (Y j))
      (Icc 0 1) := fun j =>
    contMDiffOn_toSurface_comp
      (contMDiffOn_stripCurve (h.contDiffOn_fst j) (h.contDiffOn_snd j) (h.mem_Icc j))
      fun t ht => h.stripCurve_mem j ht
  show IsTangleParam _ _ c (fun j => verticalBand (curve (X j) (Y j)) (H j) (1 / 4))
  refine isTangleParam_verticalArcs (γ := fun j : Fin m => curve (X j) (Y j))
    (η := H) (r := fun _ => 1 / 4) (isBandFamily_fin_zero _ c) ?_ hsm ?_
    h.contDiffOn_height (fun _ => by norm_num) ?_ hbd ?_ ?_
  · rw [bandSet_fin_zero]
    exact disjoint_bot_left
  · intro j t ht
    have hγ := ((hsm j).mdifferentiableOn (by simp)) t ht
    have hu := uniqueDiffOn_Icc zero_lt_one t ht
    rcases h.velocity j t ht with ⟨d, hd, hder⟩ | ⟨d, hd, hder⟩
    · have hπ : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun p : surface => ((p : Icc (0 : ℝ) 1 × ℝ).1 : ℝ)) :=
        (contMDiff_subtypeVal_Icc.comp contMDiff_fst).comp contMDiff_subtype_val
      refine Manifold.mfderivWithin_ne_zero_of_comp (c := d) ((hπ.mdifferentiable (by simp)) _)
        hγ hu ?_ hd
      exact hder.congr (fun s hs => h.curve_fst j hs) (h.curve_fst j ht)
    · have hπ : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun p : surface => (p : Icc (0 : ℝ) 1 × ℝ).2) :=
        contMDiff_snd.comp contMDiff_subtype_val
      refine Manifold.mfderivWithin_ne_zero_of_comp (c := d) ((hπ.mdifferentiable (by simp)) _)
        hγ hu ?_ hd
      exact hder.congr (fun s hs => h.curve_snd j hs) (h.curve_snd j ht)
  · intro j j' t ht t' ht' e
    have e1 : X j t = X j' t' := by
      rw [← h.curve_fst j ht, ← h.curve_fst j' ht', e]
    have e2 : Y j t = Y j' t' := by
      rw [← h.curve_snd j ht, ← h.curve_snd j' ht', e]
    rcases h.separated j j' t ht t' ht' e1 e2 with hh | hh
    · exact Or.inl hh
    · right
      norm_num
      exact hh
  · intro j
    exact ⟨(hbd j 0 h0).2 (Or.inl rfl), (hbd j 1 h1).2 (Or.inr rfl)⟩
  · intro j j' t ht t' ht' e
    obtain ⟨e1, e2⟩ := ends_of_connectedComponentIn_eq ((hbd j t (hend t ht)).2 ht)
      ((hbd j' t' (hend t' ht')).2 ht') e
    rw [h.curve_fst j (hend t ht), h.curve_fst j' (hend t' ht')] at e1
    rw [h.curve_fst j (hend t ht), h.curve_snd j (hend t ht), h.curve_snd j' (hend t' ht')] at e2
    rcases h.ends_separated j j' t ht t' ht' e1 e2 with hh | hh
    · exact Or.inl hh
    · right
      norm_num
      exact hh

/-- The stated tangle of the ribbons over the curves `t ↦ (X j t, Y j t)` of the surface at the
heights `H j`, with the label `σ j false` on the end `t = 0` and `σ j true` on the end `t = 1`
of the `j`-th ribbon. -/
def ribbonTangle (X Y H : Fin m → ℝ → ℝ) (h : IsRibbonFamily X Y H) (σ : Fin m → Bool → L) :
    StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) L :=
  ⟨(bandSystemSet (fun i : Fin 0 => i.elim0) (fun j => ribbonBand (X j) (Y j) (H j)),
      bandEnds (fun j => ribbonBand (X j) (Y j) (H j)) σ),
    ⟨0, m, fun i => i.elim0, _, σ, h.isTangleParam _, rfl, rfl⟩⟩

/-- The points of the ribbons. -/
theorem mem_ribbonTangle_bands {X Y H : Fin m → ℝ → ℝ} (h : IsRibbonFamily X Y H)
    (σ : Fin m → Bool → L) (q : surface × ℝ) :
    q ∈ (ribbonTangle X Y H h σ).1.1 ↔
      ∃ j, ∃ t ∈ Icc (0 : ℝ) 1, ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = X j t ∧
        (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = Y j t ∧ |q.2 - H j t| ≤ 1 / 4 := by
  show q ∈ bandSystemSet (fun i : Fin 0 => i.elim0) (fun j => ribbonBand (X j) (Y j) (H j)) ↔ _
  rw [bandSystemSet, bandSet_fin_zero, empty_union, arcBandSet, mem_iUnion]
  refine exists_congr fun j => ?_
  rw [ribbonBand, image_verticalBand_bandRect _ _ (by norm_num : (0 : ℝ) < 1 / 4)]
  constructor
  · rintro ⟨t, ht, e, hq⟩
    refine ⟨t, ht, ?_, ?_, hq⟩
    · rw [e]
      exact h.curve_fst j ht
    · rw [e]
      exact h.curve_snd j ht
  · rintro ⟨t, ht, e1, e2, hq⟩
    refine ⟨t, ht, Subtype.ext ?_, hq⟩
    rw [h.coe_curve j ht]
    refine Prod.ext (Subtype.ext ?_) e2
    rw [e1]
    exact (stripCurve_fst_coe _ (h.mem_Icc j t ht)).symm

/-- The points of the ends of the ribbons with the label `l`. -/
theorem mem_ribbonTangle_ends {X Y H : Fin m → ℝ → ℝ} (h : IsRibbonFamily X Y H)
    (σ : Fin m → Bool → L) (l : L) (q : surface × ℝ) :
    q ∈ (ribbonTangle X Y H h σ).1.2 l ↔
      ∃ j, (σ j false = l ∧ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = X j 0 ∧
          (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = Y j 0 ∧ |q.2 - H j 0| ≤ 1 / 4) ∨
        (σ j true = l ∧ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = X j 1 ∧
          (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = Y j 1 ∧ |q.2 - H j 1| ≤ 1 / 4) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have key : ∀ (j : Fin m) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      ((∃ s ∈ Icc (-1 : ℝ) 1, ribbonBand (X j) (Y j) (H j) (t, s) = q) ↔
        ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = X j t ∧ (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = Y j t ∧
          |q.2 - H j t| ≤ 1 / 4) := by
    intro j t ht
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨h.curve_fst j ht, h.curve_snd j ht, ?_⟩
      simp only [ribbonBand, verticalBand_apply, add_sub_cancel_left, abs_mul]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      exact mul_le_of_le_one_right (by norm_num) (abs_le.2 hs)
    · rintro ⟨e1, e2, hq⟩
      rw [abs_le] at hq
      refine ⟨(q.2 - H j t) * 4, ⟨by linarith [hq.1], by linarith [hq.2]⟩,
        Prod.ext (Subtype.ext ?_) ?_⟩
      · show (curve (X j) (Y j) t : Icc (0 : ℝ) 1 × ℝ) = q.1
        rw [h.coe_curve j ht]
        refine Prod.ext (Subtype.ext ?_) e2.symm
        rw [e1]
        exact stripCurve_fst_coe _ (h.mem_Icc j t ht)
      · simp only [ribbonBand, verticalBand_apply]
        ring
  show q ∈ bandEnds (fun j => ribbonBand (X j) (Y j) (H j)) σ l ↔ _
  constructor
  · rintro ⟨j, s, hs, ⟨hσ, e⟩ | ⟨hσ, e⟩⟩
    · exact ⟨j, Or.inl ⟨hσ, (key j 0 h0).1 ⟨s, hs, e⟩⟩⟩
    · exact ⟨j, Or.inr ⟨hσ, (key j 1 h1).1 ⟨s, hs, e⟩⟩⟩
  · rintro ⟨j, ⟨hσ, e⟩ | ⟨hσ, e⟩⟩
    · obtain ⟨s, hs, e'⟩ := (key j 0 h0).2 e
      exact ⟨j, s, hs, Or.inl ⟨hσ, e'⟩⟩
    · obtain ⟨s, hs, e'⟩ := (key j 1 h1).2 e
      exact ⟨j, s, hs, Or.inr ⟨hσ, e'⟩⟩

/-- The points of a tangle of ribbons of the surface are the points of the tangle of the same
ribbons of the strip. -/
theorem mem_ribbonTangle_bands_iff {X Y H : Fin m → ℝ → ℝ} (h : IsRibbonFamily X Y H)
    (h' : Bigon.IsRibbonFamily X Y H) (σ : Fin m → Bool → L) (q : surface × ℝ) :
    q ∈ (ribbonTangle X Y H h σ).1.1 ↔
      ((q.1 : Icc (0 : ℝ) 1 × ℝ), q.2) ∈ (Bigon.ribbonTangle X Y H h' σ).1.1 := by
  rw [mem_ribbonTangle_bands, Bigon.mem_ribbonTangle_bands]

/-- The ends of a tangle of ribbons of the surface are the ends of the tangle of the same
ribbons of the strip, with the same labels. -/
theorem mem_ribbonTangle_ends_iff {X Y H : Fin m → ℝ → ℝ} (h : IsRibbonFamily X Y H)
    (h' : Bigon.IsRibbonFamily X Y H) (σ : Fin m → Bool → L) (l : L) (q : surface × ℝ) :
    q ∈ (ribbonTangle X Y H h σ).1.2 l ↔
      ((q.1 : Icc (0 : ℝ) 1 × ℝ), q.2) ∈ (Bigon.ribbonTangle X Y H h' σ).1.2 l := by
  rw [mem_ribbonTangle_ends, Bigon.mem_ribbonTangle_ends]

/-! ### Isotopies of ribbons -/

/-- A family of ribbons depending smoothly on a parameter `u ∈ [0, 1]`, which is a family of
ribbons of a tangle of the surface for each `u`, is an isotopy between its two ends. -/
theorem isotopic_ribbonTangle {X Y H : ℝ → Fin m → ℝ → ℝ}
    (hX : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => X p.1 j p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hY : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Y p.1 j p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hH : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => H p.1 j p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsRibbonFamily (X u) (Y u) (H u)) (σ : Fin m → Bool → L) :
    (ribbonTangle (X 0) (Y 0) (H 0) (h 0 (left_mem_Icc.2 zero_le_one)) σ).IsotopicB
      (ribbonTangle (X 1) (Y 1) (H 1) (h 1 (right_mem_Icc.2 zero_le_one)) σ) := by
  have hs01 : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine ⟨0, m, fun _ i => i.elim0,
    fun u j => ribbonBand (X (Real.smoothTransition u) j) (Y (Real.smoothTransition u) j)
      (H (Real.smoothTransition u) j), σ, ⟨fun i => i.elim0, fun j => ?_⟩,
    fun u _ => (h _ (hs01 u)).isTangleParam _, ?_, ?_⟩
  · have hmap : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => (Real.smoothTransition p.1, p.2.1)) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)
    have hmaps : MapsTo (fun p : ℝ × ℝ × ℝ => (Real.smoothTransition p.1, p.2.1))
        (univ ×ˢ bandRect) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      fun p hp => ⟨hs01 p.1, hp.2.1⟩
    have hXc : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => X (Real.smoothTransition p.1) j p.2.1)
        (univ ×ˢ bandRect) := (hX j).comp hmap.contDiffOn hmaps
    have hYc : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => Y (Real.smoothTransition p.1) j p.2.1)
        (univ ×ˢ bandRect) := (hY j).comp hmap.contDiffOn hmaps
    have hHc : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => H (Real.smoothTransition p.1) j p.2.1)
        (univ ×ˢ bandRect) := (hH j).comp hmap.contDiffOn hmaps
    have hproj : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 1) ∞
        (fun p : ℝ × ℝ × ℝ =>
          projIcc (0 : ℝ) 1 zero_le_one (X (Real.smoothTransition p.1) j p.2.1))
        (univ ×ˢ bandRect) :=
      contMDiffOn_projIcc.comp hXc.contMDiffOn
        fun p hp => (h _ (hs01 p.1)).mem_Icc j p.2.1 hp.2.1
    have hcurve : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ × ℝ => toSurface (stripCurve (X (Real.smoothTransition p.1) j)
          (Y (Real.smoothTransition p.1) j) p.2.1)) (univ ×ˢ bandRect) :=
      contMDiffOn_toSurface_comp (hproj.prodMk hYc.contMDiffOn)
        fun p hp => (h _ (hs01 p.1)).stripCurve_mem j hp.2.1
    have hht : ContDiffOn ℝ ∞
        (fun p : ℝ × ℝ × ℝ => H (Real.smoothTransition p.1) j p.2.1 + 1 / 4 * p.2.2)
        (univ ×ˢ bandRect) :=
      hHc.add (contDiff_const.mul (contDiff_snd.comp contDiff_snd)).contDiffOn
    exact hcurve.prodMk hht.contMDiffOn
  · show _ = (bandSystemSet (fun i : Fin 0 => i.elim0) (fun j =>
      ribbonBand (X (Real.smoothTransition 0) j) (Y (Real.smoothTransition 0) j)
        (H (Real.smoothTransition 0) j)), bandEnds (fun j =>
      ribbonBand (X (Real.smoothTransition 0) j) (Y (Real.smoothTransition 0) j)
        (H (Real.smoothTransition 0) j)) σ)
    rw [Real.smoothTransition.zero]
    rfl
  · show _ = (bandSystemSet (fun i : Fin 0 => i.elim0) (fun j =>
      ribbonBand (X (Real.smoothTransition 1) j) (Y (Real.smoothTransition 1) j)
        (H (Real.smoothTransition 1) j)), bandEnds (fun j =>
      ribbonBand (X (Real.smoothTransition 1) j) (Y (Real.smoothTransition 1) j)
        (H (Real.smoothTransition 1) j)) σ)
    rw [Real.smoothTransition.one]
    rfl

/-- A smooth family of families of ribbons of tangles of the surface is an isotopy between
tangles of ribbons that have the curves and heights of its two ends. -/
theorem isotopic_ribbonTangle_of_eq {X Y H : ℝ → Fin m → ℝ → ℝ}
    {X₀ Y₀ H₀ X₁ Y₁ H₁ : Fin m → ℝ → ℝ}
    (hX : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => X p.1 j p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hY : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Y p.1 j p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hH : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => H p.1 j p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsRibbonFamily (X u) (Y u) (H u))
    (h₀ : IsRibbonFamily X₀ Y₀ H₀) (h₁ : IsRibbonFamily X₁ Y₁ H₁)
    (eX₀ : X 0 = X₀) (eY₀ : Y 0 = Y₀) (eH₀ : H 0 = H₀) (eX₁ : X 1 = X₁) (eY₁ : Y 1 = Y₁)
    (eH₁ : H 1 = H₁) (σ : Fin m → Bool → L) :
    (ribbonTangle X₀ Y₀ H₀ h₀ σ).IsotopicB (ribbonTangle X₁ Y₁ H₁ h₁ σ) := by
  subst eX₀ eY₀ eH₀ eX₁ eY₁ eH₁
  exact isotopic_ribbonTangle hX hY hH h σ

/-- The straight-line homotopy between two families of ribbons of tangles of the surface is an
isotopy when each of its stages is a family of ribbons of a tangle of the surface. -/
theorem isotopic_ribbonTangle_segment {X₀ Y₀ H₀ X₁ Y₁ H₁ : Fin m → ℝ → ℝ}
    (h₀ : IsRibbonFamily X₀ Y₀ H₀) (h₁ : IsRibbonFamily X₁ Y₁ H₁)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsRibbonFamily (fun j t => (1 - u) * X₀ j t + u * X₁ j t)
      (fun j t => (1 - u) * Y₀ j t + u * Y₁ j t) (fun j t => (1 - u) * H₀ j t + u * H₁ j t))
    (σ : Fin m → Bool → L) :
    (ribbonTangle X₀ Y₀ H₀ h₀ σ).IsotopicB (ribbonTangle X₁ Y₁ H₁ h₁ σ) :=
  isotopic_ribbonTangle_of_eq (X := fun u j t => (1 - u) * X₀ j t + u * X₁ j t)
    (Y := fun u j t => (1 - u) * Y₀ j t + u * Y₁ j t)
    (H := fun u j t => (1 - u) * H₀ j t + u * H₁ j t)
    (fun j => contDiffOn_segment_prod (h₀.contDiffOn_fst j) (h₁.contDiffOn_fst j))
    (fun j => contDiffOn_segment_prod (h₀.contDiffOn_snd j) (h₁.contDiffOn_snd j))
    (fun j => contDiffOn_segment_prod (h₀.contDiffOn_height j) (h₁.contDiffOn_height j)) h h₀ h₁
    (by funext j t; simp) (by funext j t; simp) (by funext j t; simp) (by funext j t; simp)
    (by funext j t; simp) (by funext j t; simp) σ

end BigonTriangle

end Skein
