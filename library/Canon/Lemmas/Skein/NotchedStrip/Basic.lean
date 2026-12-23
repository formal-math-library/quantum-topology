/-
The strip without a closed set of points of its right edge: its boundary edges, ribbons in it,
and stacks of arcs across it.
-/
import Canon.Lemmas.Skein.BigonTriangleStack

/-!
# The strip without points of its right edge

Let `N` be a closed set of real numbers.  The strip `[0, 1] × ℝ` without the points `(1, y)`,
`y ∈ N`, of its right edge is a surface whose boundary consists of the left edge `x = 0` and of
the connected components of the rest of the right edge: two points `(1, y)` and `(1, y')` lie on
one boundary edge exactly when no point of `N` lies between `y` and `y'`.  For `N` empty this is
the bigon, for one removed point an ideal triangle, for two an ideal square, and for `n` removed
points an ideal polygon with `n + 2` sides.

Ribbons over curves of the strip that do not end at a removed point are ribbons of this surface,
and two of their ends on the right edge that are separated by a removed point lie on different
boundary edges, so their heights are independent.  The arcs across the strip at the levels
`y ∉ N` and the stacks of such arcs, one at each of the heights `0, 1, …`, are the tangles whose
classes generate the stated skein algebra of the surface.

## Main definitions and statements

* `Skein.NotchedStrip.surface N`: the strip without the points `(1, y)`, `y ∈ N`.
* `Skein.NotchedStrip.connectedComponentIn_eq_iff`: two boundary points lie on one boundary edge
  exactly when they have the same first coordinate and, on the right edge, no removed point lies
  between them.
* `Skein.NotchedStrip.IsRibbonFamily N X Y H`: the curves `t ↦ (X j t, Y j t)` with the heights
  `H j` are the middle lines of the ribbons of a boundary tangle of the thickened surface.
* `Skein.NotchedStrip.ribbonTangle N X Y H h σ`: the stated tangle of these ribbons.
* `Skein.NotchedStrip.arcTangle N y hy τ`: the arc across the strip at the level `y`.
* `Skein.NotchedStrip.flatStack N y hy σ`: the stack of the arcs at the levels `y k`, the `k`-th
  at the height `k`; `Skein.NotchedStrip.mk_flatStack`: its class is the product of the classes
  of its arcs.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace NotchedStrip

variable (N : TopologicalSpace.Closeds ℝ)

/-- The strip `[0, 1] × ℝ` without the points `(1, y)`, `y ∈ N`, of its right edge, as an open
subset of the strip. -/
def surface : TopologicalSpace.Opens (Icc (0 : ℝ) 1 × ℝ) :=
  ⟨{z | (z.1 : ℝ) = 1 → z.2 ∉ N}, by
    have h : {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1 → z.2 ∉ N} =
        ({z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1} ∩ {z | z.2 ∈ N})ᶜ := by
      ext z
      exact ⟨fun hz h' => hz h'.1 h'.2, fun hz h1 h2 => hz ⟨h1, h2⟩⟩
    rw [h]
    exact ((isClosed_eq (continuous_subtype_val.comp continuous_fst) continuous_const).inter
      (N.isClosed.preimage continuous_snd)).isOpen_compl⟩

variable {N}

/-- A point of the strip lies in the surface when it is not a removed point. -/
theorem mem_surface_iff (z : Icc (0 : ℝ) 1 × ℝ) :
    z ∈ surface N ↔ ((z.1 : ℝ) = 1 → z.2 ∉ N) :=
  Iff.rfl

variable (N) in
/-- The identity of the strip as a map to the surface.  The removed points, which have no image,
are sent to the point `(0, 0)`. -/
def toSurface (z : Icc (0 : ℝ) 1 × ℝ) : surface N :=
  open Classical in
  if h : z ∈ surface N then ⟨z, h⟩
  else ⟨(⟨0, left_mem_Icc.2 zero_le_one⟩, 0),
    (mem_surface_iff _).2 fun h => absurd h zero_ne_one⟩

/-- On the surface the map `toSurface` is the identity. -/
theorem coe_toSurface {z : Icc (0 : ℝ) 1 × ℝ} (h : z ∈ surface N) :
    (toSurface N z : Icc (0 : ℝ) 1 × ℝ) = z := by
  simp [toSurface, h]

/-- The surface is not empty. -/
instance : Nonempty (surface N) :=
  ⟨toSurface N (⟨0, left_mem_Icc.2 zero_le_one⟩, 0)⟩

/-- A map into the strip with values in the surface, smooth on a set, is smooth on this set as a
map into the surface. -/
theorem contMDiffOn_toSurface_comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H' M] {f : M → Icc (0 : ℝ) 1 × ℝ} {s : Set M}
    (hf : ContMDiffOn J ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ f s) (hmem : ∀ x ∈ s, f x ∈ surface N) :
    ContMDiffOn J ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ (fun x => toSurface N (f x)) s := by
  intro x hx
  rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
  exact (hf x hx).congr (fun y hy => coe_toSurface (hmem y hy)) (coe_toSurface (hmem x hx))

/-- A smooth map into the strip with values in the surface is smooth as a map into the
surface. -/
theorem contMDiff_toSurface_comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H' M] {f : M → Icc (0 : ℝ) 1 × ℝ}
    (hf : ContMDiff J ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ f) (hmem : ∀ x, f x ∈ surface N) :
    ContMDiff J ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ (fun x => toSurface N (f x)) :=
  contMDiffOn_univ.1 (contMDiffOn_toSurface_comp hf.contMDiffOn fun x _ => hmem x)

/-! ### The boundary edges -/

/-- A point of the surface lies on its boundary exactly when its first coordinate is `0` or
`1`. -/
theorem mem_boundary_iff (y : surface N) :
    y ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N) ↔
      ((y : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 ∨ ((y : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 := by
  rw [← mem_boundary_strip_iff]
  change ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).IsBoundaryPoint y ↔
    ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).IsBoundaryPoint (y : Icc (0 : ℝ) 1 × ℝ)
  rw [ModelWithCorners.isBoundaryPoint_iff, ModelWithCorners.isBoundaryPoint_iff]
  rfl

/-- **The boundary edges.**  Two boundary points of the surface on the same connected component
of the boundary have the same first coordinate, and if they lie on the right edge no removed
point lies between them. -/
theorem ends_of_connectedComponentIn_eq {x y : surface N}
    (hx : x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N))
    (hy : y ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N))
    (h : connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N)) x =
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N)) y) :
    ((x : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = ((y : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) ∧
      (((x : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 →
        ∀ t ∈ uIcc (x : Icc (0 : ℝ) 1 × ℝ).2 (y : Icc (0 : ℝ) 1 × ℝ).2, t ∉ N) := by
  set B := ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N) with hB
  have hxm : x ∈ connectedComponentIn B x := mem_connectedComponentIn hx
  have hym : y ∈ connectedComponentIn B x := by
    rw [h]
    exact mem_connectedComponentIn hy
  have hf : Continuous fun z : surface N => ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hg : Continuous fun z : surface N => (z : Icc (0 : ℝ) 1 × ℝ).2 :=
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
    have hhalf : (1 / 2 : ℝ) ∈ (fun z : surface N => ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ)) ''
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
  refine ⟨(hconst y hym).symm, fun hx1 t ht htN => ?_⟩
  -- the second coordinates of the component fill the interval between the two points
  obtain ⟨w, hw, e⟩ : t ∈ (fun z : surface N => (z : Icc (0 : ℝ) 1 × ℝ).2) ''
      connectedComponentIn B x := by
    rcases le_total (x : Icc (0 : ℝ) 1 × ℝ).2 (y : Icc (0 : ℝ) 1 × ℝ).2 with hle | hle
    · rw [uIcc_of_le hle] at ht
      exact himg.Icc_subset ⟨x, hxm, rfl⟩ ⟨y, hym, rfl⟩ ht
    · rw [uIcc_of_ge hle] at ht
      exact himg.Icc_subset ⟨y, hym, rfl⟩ ⟨x, hxm, rfl⟩ ht
  have e' : (w : Icc (0 : ℝ) 1 × ℝ).2 = t := e
  exact (mem_surface_iff _).1 w.2 ((hconst w hw).trans hx1) (e' ▸ htN)

/-- Two boundary points of the surface with the same first coordinate lie on the same connected
component of the boundary when the vertical segment between them lies in the surface. -/
theorem connectedComponentIn_eq_of_segment {x y : surface N}
    (hx : x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N))
    (hxy : (x : Icc (0 : ℝ) 1 × ℝ).1 = (y : Icc (0 : ℝ) 1 × ℝ).1)
    (h : ∀ t ∈ uIcc (x : Icc (0 : ℝ) 1 × ℝ).2 (y : Icc (0 : ℝ) 1 × ℝ).2,
      ((x : Icc (0 : ℝ) 1 × ℝ).1, t) ∈ surface N) :
    connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N)) x =
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N)) y := by
  set B := ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N) with hB
  set J := uIcc (x : Icc (0 : ℝ) 1 × ℝ).2 (y : Icc (0 : ℝ) 1 × ℝ).2 with hJ
  let g : J → surface N := fun t => ⟨((x : Icc (0 : ℝ) 1 × ℝ).1, (t : ℝ)), h t t.2⟩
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

/-- **The boundary edges of the surface.**  Two boundary points of the surface lie on the same
connected component of its boundary exactly when they have the same first coordinate and, if
they lie on the right edge, no removed point lies between them: the boundary edges are the left
edge and the connected components of the rest of the right edge. -/
theorem connectedComponentIn_eq_iff {x y : surface N}
    (hx : x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N))
    (hy : y ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N)) :
    connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N)) x =
        connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N)) y ↔
      ((x : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = ((y : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) ∧
        (((x : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 →
          ∀ t ∈ uIcc (x : Icc (0 : ℝ) 1 × ℝ).2 (y : Icc (0 : ℝ) 1 × ℝ).2, t ∉ N) := by
  refine ⟨ends_of_connectedComponentIn_eq hx hy, fun ⟨h1, h2⟩ => ?_⟩
  refine connectedComponentIn_eq_of_segment hx (Subtype.ext h1) fun t ht => ?_
  rw [mem_surface_iff]
  exact fun hx1 => h2 hx1 t ht

/-! ### Ribbons over curves of the surface -/

open Bigon

variable (N) in
/-- The curve of the surface with the coordinate functions `X` and `Y`. -/
def curve (X Y : ℝ → ℝ) (t : ℝ) : surface N :=
  toSurface N (stripCurve X Y t)

variable (N) in
/-- The vertical band of half-width `1 / 4` over the curve `t ↦ (X t, Y t)` of the surface, with
its middle line at the height `H t`. -/
def ribbonBand (X Y H : ℝ → ℝ) : ℝ × ℝ → surface N × ℝ :=
  verticalBand (curve N X Y) H (1 / 4)

variable (N) in
/-- The curves `t ↦ (X j t, Y j t)`, `0 ≤ t ≤ 1`, with the height functions `H j`, are the middle
lines of the ribbons of a boundary tangle of the thickened surface: they are smooth with nonzero
velocity, they lie in the strip and meet its two edges exactly at their end points, none of
which is a removed point; where two of them cross (or one crosses itself) the heights differ by
more than `1 / 2`, and so do the heights of two distinct end points on the same boundary edge:
on the left edge, or on the right edge with no removed point between them. -/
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
  notMem : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), X j t = 1 → Y j t ∉ N
  ends_separated : ∀ j j', ∀ t ∈ ({0, 1} : Set ℝ), ∀ t' ∈ ({0, 1} : Set ℝ), X j t = X j' t' →
    (X j t = 1 → ∀ s ∈ uIcc (Y j t) (Y j' t'), s ∉ N) →
    (j = j' ∧ t = t') ∨ 1 / 2 < |H j t - H j' t'|

variable {m : ℕ} {L : Type*}

/-- Ribbons of a boundary tangle of the thickened strip none of which ends at a removed point
are ribbons of a boundary tangle of the thickened surface. -/
theorem _root_.Skein.Bigon.IsRibbonFamily.notched {X Y H : Fin m → ℝ → ℝ}
    (h : Bigon.IsRibbonFamily X Y H)
    (hn : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), X j t = 1 → Y j t ∉ N) : IsRibbonFamily N X Y H where
  contDiffOn_fst := h.contDiffOn_fst
  contDiffOn_snd := h.contDiffOn_snd
  contDiffOn_height := h.contDiffOn_height
  mem_Icc := h.mem_Icc
  boundary_iff := h.boundary_iff
  velocity := h.velocity
  separated := h.separated
  notMem := hn
  ends_separated := fun j j' t ht t' ht' e _ => h.ends_separated j j' t ht t' ht' e

/-- The points of the curves of a family of ribbons lie in the surface. -/
theorem IsRibbonFamily.stripCurve_mem {X Y H : Fin m → ℝ → ℝ} (h : IsRibbonFamily N X Y H)
    (j : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : stripCurve (X j) (Y j) t ∈ surface N := by
  rw [mem_surface_iff, stripCurve_fst_coe _ (h.mem_Icc j t ht)]
  intro h1
  exact h.notMem j t ((h.boundary_iff j t ht).1 (Or.inr h1)) h1

/-- The points of the curves of a family of ribbons, as points of the strip. -/
theorem IsRibbonFamily.coe_curve {X Y H : Fin m → ℝ → ℝ} (h : IsRibbonFamily N X Y H)
    (j : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (curve N (X j) (Y j) t : Icc (0 : ℝ) 1 × ℝ) = stripCurve (X j) (Y j) t :=
  coe_toSurface (h.stripCurve_mem j ht)

/-- The first coordinate of a point of a curve of a family of ribbons. -/
theorem IsRibbonFamily.curve_fst {X Y H : Fin m → ℝ → ℝ} (h : IsRibbonFamily N X Y H)
    (j : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((curve N (X j) (Y j) t : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = X j t := by
  rw [h.coe_curve j ht]
  exact stripCurve_fst_coe _ (h.mem_Icc j t ht)

/-- The second coordinate of a point of a curve of a family of ribbons. -/
theorem IsRibbonFamily.curve_snd {X Y H : Fin m → ℝ → ℝ} (h : IsRibbonFamily N X Y H)
    (j : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (curve N (X j) (Y j) t : Icc (0 : ℝ) 1 × ℝ).2 = Y j t := by
  rw [h.coe_curve j ht]
  rfl

/-- Ribbons over curves of the surface form a boundary tangle. -/
theorem IsRibbonFamily.isTangleParam {X Y H : Fin m → ℝ → ℝ} (h : IsRibbonFamily N X Y H)
    (c : Fin 0 → ℝ × ℝ → surface N × ℝ) :
    IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N)) c
      (fun j => ribbonBand N (X j) (Y j) (H j)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hbd : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      (curve N (X j) (Y j) t ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N) ↔
        t = 0 ∨ t = 1) := by
    intro j t ht
    rw [mem_boundary_iff, h.curve_fst j ht]
    exact h.boundary_iff j t ht
  have hend : ∀ t ∈ ({0, 1} : Set ℝ), t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl)
    exacts [h0, h1]
  have hsm : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ (curve N (X j) (Y j))
      (Icc 0 1) := fun j =>
    contMDiffOn_toSurface_comp
      (contMDiffOn_stripCurve (h.contDiffOn_fst j) (h.contDiffOn_snd j) (h.mem_Icc j))
      fun t ht => h.stripCurve_mem j ht
  show IsTangleParam _ _ c (fun j => verticalBand (curve N (X j) (Y j)) (H j) (1 / 4))
  refine isTangleParam_verticalArcs (γ := fun j : Fin m => curve N (X j) (Y j))
    (η := H) (r := fun _ => 1 / 4) (isBandFamily_fin_zero _ c) ?_ hsm ?_
    h.contDiffOn_height (fun _ => by norm_num) ?_ hbd ?_ ?_
  · rw [bandSet_fin_zero]
    exact disjoint_bot_left
  · intro j t ht
    have hγ := ((hsm j).mdifferentiableOn (by simp)) t ht
    have hu := uniqueDiffOn_Icc zero_lt_one t ht
    rcases h.velocity j t ht with ⟨d, hd, hder⟩ | ⟨d, hd, hder⟩
    · have hπ : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun p : surface N => ((p : Icc (0 : ℝ) 1 × ℝ).1 : ℝ)) :=
        (contMDiff_subtypeVal_Icc.comp contMDiff_fst).comp contMDiff_subtype_val
      refine Manifold.mfderivWithin_ne_zero_of_comp (c := d) ((hπ.mdifferentiable (by simp)) _)
        hγ hu ?_ hd
      exact hder.congr (fun s hs => h.curve_fst j hs) (h.curve_fst j ht)
    · have hπ : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun p : surface N => (p : Icc (0 : ℝ) 1 × ℝ).2) :=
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

variable (N) in
/-- The stated tangle of the ribbons over the curves `t ↦ (X j t, Y j t)` of the surface at the
heights `H j`, with the label `σ j false` on the end `t = 0` and `σ j true` on the end `t = 1`
of the `j`-th ribbon. -/
def ribbonTangle (X Y H : Fin m → ℝ → ℝ) (h : IsRibbonFamily N X Y H) (σ : Fin m → Bool → L) :
    StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N)) L :=
  ⟨(bandSystemSet (fun i : Fin 0 => i.elim0) (fun j => ribbonBand N (X j) (Y j) (H j)),
      bandEnds (fun j => ribbonBand N (X j) (Y j) (H j)) σ),
    ⟨0, m, fun i => i.elim0, _, σ, h.isTangleParam _, rfl, rfl⟩⟩

/-- The points of the ribbons. -/
theorem mem_ribbonTangle_bands {X Y H : Fin m → ℝ → ℝ} (h : IsRibbonFamily N X Y H)
    (σ : Fin m → Bool → L) (q : surface N × ℝ) :
    q ∈ (ribbonTangle N X Y H h σ).1.1 ↔
      ∃ j, ∃ t ∈ Icc (0 : ℝ) 1, ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = X j t ∧
        (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = Y j t ∧ |q.2 - H j t| ≤ 1 / 4 := by
  show q ∈ bandSystemSet (fun i : Fin 0 => i.elim0)
    (fun j => ribbonBand N (X j) (Y j) (H j)) ↔ _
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
theorem mem_ribbonTangle_ends {X Y H : Fin m → ℝ → ℝ} (h : IsRibbonFamily N X Y H)
    (σ : Fin m → Bool → L) (l : L) (q : surface N × ℝ) :
    q ∈ (ribbonTangle N X Y H h σ).1.2 l ↔
      ∃ j, (σ j false = l ∧ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = X j 0 ∧
          (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = Y j 0 ∧ |q.2 - H j 0| ≤ 1 / 4) ∨
        (σ j true = l ∧ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = X j 1 ∧
          (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = Y j 1 ∧ |q.2 - H j 1| ≤ 1 / 4) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have key : ∀ (j : Fin m) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      ((∃ s ∈ Icc (-1 : ℝ) 1, ribbonBand N (X j) (Y j) (H j) (t, s) = q) ↔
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
      · show (curve N (X j) (Y j) t : Icc (0 : ℝ) 1 × ℝ) = q.1
        rw [h.coe_curve j ht]
        refine Prod.ext (Subtype.ext ?_) e2.symm
        rw [e1]
        exact stripCurve_fst_coe _ (h.mem_Icc j t ht)
      · simp only [ribbonBand, verticalBand_apply]
        ring
  show q ∈ bandEnds (fun j => ribbonBand N (X j) (Y j) (H j)) σ l ↔ _
  constructor
  · rintro ⟨j, s, hs, ⟨hσ, e⟩ | ⟨hσ, e⟩⟩
    · exact ⟨j, Or.inl ⟨hσ, (key j 0 h0).1 ⟨s, hs, e⟩⟩⟩
    · exact ⟨j, Or.inr ⟨hσ, (key j 1 h1).1 ⟨s, hs, e⟩⟩⟩
  · rintro ⟨j, ⟨hσ, e⟩ | ⟨hσ, e⟩⟩
    · obtain ⟨s, hs, e'⟩ := (key j 0 h0).2 e
      exact ⟨j, s, hs, Or.inl ⟨hσ, e'⟩⟩
    · obtain ⟨s, hs, e'⟩ := (key j 1 h1).2 e
      exact ⟨j, s, hs, Or.inr ⟨hσ, e'⟩⟩

/-! ### The orientation and the inclusion in the thickened strip -/

variable (N) in
/-- The orientation of the surface: the restriction of the orientation of the bigon. -/
def orientation : Manifold.Orientation ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (surface N) :=
  Bigon.orientation.restrictOpens (surface N)

variable (N) in
/-- The inclusion of the thickened surface in the thickened strip. -/
def incl (q : surface N × ℝ) : (Icc (0 : ℝ) 1 × ℝ) × ℝ :=
  ((q.1 : Icc (0 : ℝ) 1 × ℝ), q.2)

/-- The inclusion of the thickened surface is injective. -/
theorem incl_injective : Function.Injective (incl N) := by
  rintro ⟨a, s⟩ ⟨b, t⟩ h
  have h1 : (a : Icc (0 : ℝ) 1 × ℝ) = b := congrArg Prod.fst h
  have h2 : s = t := congrArg Prod.snd h
  rw [Subtype.ext h1, h2]

/-! ### Arcs across the strip and their stacks -/

/-- A point lies in a set raised by `1` when the point below it at distance `1` lies in the
set. -/
theorem mem_image_add_one {S : Type*} {A : Set (S × ℝ)} (q : S × ℝ) :
    q ∈ Prod.map (id : S → S) (fun h : ℝ => h + 1) '' A ↔ (q.1, q.2 - 1) ∈ A := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa using hp
  · intro h
    exact ⟨(q.1, q.2 - 1), h, by simp⟩

/-- Arcs across the strip at levels that are not removed, the `k`-th at the constant height `k`,
are ribbons of a tangle of the surface: arcs at the same level lie one above the other. -/
theorem isRibbonFamily_flatStack {n : ℕ} {y : Fin n → ℝ} (hy : ∀ k, y k ∉ N) :
    IsRibbonFamily N (fun (_ : Fin n) t => t) (fun k _ => y k) (fun k _ => ((k : ℕ) : ℝ)) :=
  (Bigon.isRibbonFamily_heights y).notched fun k _ _ _ => hy k

variable (N) in
/-- **A stack of arcs.**  The stated tangle of `n` arcs across the strip, the `k`-th at the
level `y k`, which is not removed, and at the constant height `k`, with the label `σ k false` on
its left end and `σ k true` on its right end. -/
def flatStack {n : ℕ} (y : Fin n → ℝ) (hy : ∀ k, y k ∉ N) (σ : Fin n → Bool → L) :
    StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N)) L :=
  ribbonTangle N _ _ _ (isRibbonFamily_flatStack hy) σ

variable (N) in
/-- The arc across the strip at the level `y`, which is not removed, at the height `0`, as a
stated tangle of the surface; `τ false` is the label of its left end and `τ true` the label of
its right end. -/
def arcTangle (y : ℝ) (hy : y ∉ N) (τ : Bool → L) :
    StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N)) L :=
  flatStack N (fun _ : Fin 1 => y) (fun _ => hy) fun _ => τ

/-- The points of a stack of arcs. -/
theorem mem_flatStack_bands {n : ℕ} {y : Fin n → ℝ} (hy : ∀ k, y k ∉ N)
    (σ : Fin n → Bool → L) (q : surface N × ℝ) :
    q ∈ (flatStack N y hy σ).1.1 ↔
      ∃ k, (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = y k ∧ |q.2 - ((k : ℕ) : ℝ)| ≤ 1 / 4 := by
  rw [flatStack, mem_ribbonTangle_bands]
  refine exists_congr fun k => ?_
  constructor
  · rintro ⟨t, -, -, e2, e3⟩
    exact ⟨e2, e3⟩
  · rintro ⟨h2, h3⟩
    exact ⟨_, (q.1 : Icc (0 : ℝ) 1 × ℝ).1.2, rfl, h2, h3⟩

/-- The points of the ends of a stack of arcs with the label `l`. -/
theorem mem_flatStack_ends {n : ℕ} {y : Fin n → ℝ} (hy : ∀ k, y k ∉ N) (σ : Fin n → Bool → L)
    (l : L) (q : surface N × ℝ) :
    q ∈ (flatStack N y hy σ).1.2 l ↔
      ∃ k, (σ k false = l ∧ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 ∧
          (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = y k ∧ |q.2 - ((k : ℕ) : ℝ)| ≤ 1 / 4) ∨
        (σ k true = l ∧ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 ∧
          (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = y k ∧ |q.2 - ((k : ℕ) : ℝ)| ≤ 1 / 4) := by
  rw [flatStack, mem_ribbonTangle_ends]

/-- The points of an arc. -/
theorem mem_arcTangle_bands {y : ℝ} (hy : y ∉ N) (τ : Bool → L) (q : surface N × ℝ) :
    q ∈ (arcTangle N y hy τ).1.1 ↔ (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = y ∧ |q.2| ≤ 1 / 4 := by
  rw [arcTangle, mem_flatStack_bands]
  constructor
  · rintro ⟨k, e2, e3⟩
    rw [Fin.val_eq_zero k, Nat.cast_zero, sub_zero] at e3
    exact ⟨e2, e3⟩
  · rintro ⟨h2, h3⟩
    exact ⟨0, h2, by rwa [Fin.val_zero, Nat.cast_zero, sub_zero]⟩

/-- The points of the ends of an arc with the label `l`. -/
theorem mem_arcTangle_ends {y : ℝ} (hy : y ∉ N) (τ : Bool → L) (l : L) (q : surface N × ℝ) :
    q ∈ (arcTangle N y hy τ).1.2 l ↔
      (τ false = l ∧ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 ∧
          (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = y ∧ |q.2| ≤ 1 / 4) ∨
        (τ true = l ∧ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 ∧
          (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = y ∧ |q.2| ≤ 1 / 4) := by
  rw [arcTangle, mem_flatStack_ends]
  constructor
  · rintro ⟨k, hk⟩
    rwa [Fin.val_eq_zero k, Nat.cast_zero, sub_zero] at hk
  · intro h
    exact ⟨0, by rwa [Fin.val_zero, Nat.cast_zero, sub_zero]⟩

/-- A stack of no arcs is the empty tangle. -/
theorem flatStack_zero (y : Fin 0 → ℝ) (hy : ∀ k, y k ∉ N) (σ : Fin 0 → Bool → L) :
    flatStack N y hy σ = StatedTangle.empty _ _ L := by
  apply Subtype.ext
  apply Prod.ext
  · ext q
    rw [mem_flatStack_bands]
    exact ⟨fun ⟨k, _⟩ => k.elim0, fun h => h.elim⟩
  · funext l
    ext q
    rw [mem_flatStack_ends]
    exact ⟨fun ⟨k, _⟩ => k.elim0, fun h => h.elim⟩

/-- **The lowest arc of a stack.**  A stack of `n + 1` arcs is isotopic to the stack of its
`n` upper arcs, stacked above its lowest arc. -/
theorem isotopic_stack_flatStack {n : ℕ} {y : Fin (n + 1) → ℝ} (hy : ∀ k, y k ∉ N)
    (σ : Fin (n + 1) → Bool → L) :
    ((flatStack N (fun k => y k.succ) (fun k => hy k.succ) fun k => σ k.succ).stack
      (arcTangle N (y 0) (hy 0) (σ 0))).IsotopicB (flatStack N y hy σ) := by
  have hsub : ∀ (x : ℝ) (k : Fin n), x - 1 - ((k : ℕ) : ℝ) = x - ((k.succ : ℕ) : ℝ) := by
    intro x k
    rw [Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring
  have hzero : ∀ x : ℝ, x - (((0 : Fin (n + 1)) : ℕ) : ℝ) = x := by
    intro x
    rw [Fin.val_zero, Nat.cast_zero, sub_zero]
  refine StatedTangle.isotopic_stack_of_le (fun p hp => ?_) (fun q hq => ?_)
    (Prod.ext (Set.ext fun q => ?_) (funext fun l => Set.ext fun q => ?_))
  · obtain ⟨k, -, hk⟩ := (mem_flatStack_bands _ _ p).1 hp
    have h1 := (abs_le.1 hk).1
    have h2 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · exact (abs_le.1 ((mem_arcTangle_bands _ _ q).1 hq).2).2
  · show q ∈ (flatStack N y hy σ).1.1 ↔ _
    rw [mem_flatStack_bands, mem_union, mem_image_add_one, Prod.map_id, image_id,
      mem_flatStack_bands, mem_arcTangle_bands]
    constructor
    · rintro ⟨k, hy', hq⟩
      induction k using Fin.cases with
      | zero => exact Or.inr ⟨hy', by rwa [hzero] at hq⟩
      | succ k => exact Or.inl ⟨k, hy', by rwa [hsub]⟩
    · rintro (⟨k, hy', hq⟩ | ⟨hy', hq⟩)
      · exact ⟨k.succ, hy', by rwa [hsub] at hq⟩
      · exact ⟨0, hy', by rwa [hzero]⟩
  · show q ∈ (flatStack N y hy σ).1.2 l ↔ _
    rw [mem_flatStack_ends, mem_union, mem_image_add_one, Prod.map_id, image_id,
      mem_flatStack_ends, mem_arcTangle_ends]
    constructor
    · rintro ⟨k, hk⟩
      induction k using Fin.cases with
      | zero =>
        rw [hzero] at hk
        exact Or.inr hk
      | succ k =>
        rw [← hsub] at hk
        exact Or.inl ⟨k, hk⟩
    · rintro (⟨k, hk⟩ | hk)
      · exact ⟨k.succ, by rwa [hsub] at hk⟩
      · exact ⟨0, by rwa [hzero]⟩

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- In the stated skein algebra, the class of a stack of `n + 1` arcs is the product of the
class of the stack of its `n` upper arcs and of the class of its lowest arc. -/
theorem mk_flatStack_succ {n : ℕ} {y : Fin (n + 1) → ℝ} (hy : ∀ k, y k ∉ N)
    (σ : Fin (n + 1) → Bool → ℤˣ) :
    StatedSkein.mk (orientation N) R r (flatStack N y hy σ) =
      StatedSkein.mk (orientation N) R r
          (flatStack N (fun k => y k.succ) (fun k => hy k.succ) fun k => σ k.succ) *
        StatedSkein.mk (orientation N) R r (arcTangle N (y 0) (hy 0) (σ 0)) := by
  rw [StatedSkein.mk_mul_mk]
  exact (StatedSkein.mk_eq_of_isotopic (isotopic_stack_flatStack hy σ)).symm

/-- **A stack of arcs is the product of its arcs.**  In the stated skein algebra of the surface,
the class of a stack of arcs is the product of the classes of its arcs, the higher arcs
first. -/
theorem mk_flatStack {n : ℕ} {y : Fin n → ℝ} (hy : ∀ k, y k ∉ N) (σ : Fin n → Bool → ℤˣ) :
    StatedSkein.mk (orientation N) R r (flatStack N y hy σ) =
      (List.ofFn fun k =>
        StatedSkein.mk (orientation N) R r (arcTangle N (y k) (hy k) (σ k))).reverse.prod := by
  induction n with
  | zero =>
    rw [flatStack_zero, List.ofFn_zero, List.reverse_nil, List.prod_nil, StatedSkein.one_def]
  | succ n ih =>
    rw [mk_flatStack_succ, ih, List.ofFn_succ, List.reverse_cons, List.prod_append,
      List.prod_singleton]

end NotchedStrip

end Skein
