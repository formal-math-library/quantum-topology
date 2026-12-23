/-
Vertical arcs of the bigon without a point of its right edge, and the bigon inside it.
-/
import Canon.Lemmas.Skein.BigonTriangleTriangulation
import Canon.Lemmas.Skein.BigonRotation
import Canon.Lemmas.Skein.VerticalArcEmbedding
import Canon.Lemmas.QuantumTrace.SquareArc

/-!
# Vertical arcs of the bigon without a point of its right edge

The strip `[0, 1] × ℝ` without the point `(1, 1/2)` is an ideal triangle
(`Skein.BigonTriangle.triangulation`): its sides `0`, `1`, `2` are the lower right edge, the upper
right edge and the left edge.  This file shows that the ribbons used for the relations of this
surface are vertical arcs between two of its sides, and it embeds the bigon as the part of the
surface above the removed point and as the part below it, so that the arc of the bigon becomes a
vertical arc from the left edge to the upper right edge, or to the lower right edge.

## Main definitions and statements

* `Skein.BigonTriangle.isVerticalArc_ribbonTangle`: one ribbon over an injective curve is a
  vertical arc.
* `Skein.BigonTriangle.exists_isVerticalArc_upperArc`, `exists_isVerticalArc_lowerArc`,
  `exists_isVerticalArc_rightCapTangle`: the two arcs across the strip and the cap around the
  removed point are vertical arcs, with their end points on the sides `2` and `1`, `2` and `0`,
  `0` and `1`.
* `Skein.BigonTriangle.stripEmbedding`, `isMarkedEmbedding_stripEmbedding`: a change of the
  second coordinate `(x, y) ↦ (x, g y)` embeds the bigon in the surface.
* `Skein.BigonTriangle.ofBigon`, `isMarkedEmbedding_ofBigon`: the map
  `(x, y) ↦ (x, 1/2 + exp y)` embeds the bigon in the surface above the removed point.
* `Skein.BigonTriangle.exists_isVerticalArc_mapEmbedding_ofBigon`: the image of the arc of the
  bigon is a vertical arc from the side `2` to the side `1`.
* `Skein.BigonTriangle.exists_algHom_ofBigon`: the homomorphism of stated skein algebras induced
  by the first embedding sends the arc of the bigon to the class of a vertical arc from the side
  `2` to the side `1`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace BigonTriangle

variable {L : Type*}

/-! ### Ribbons as vertical arcs -/

/-- **One ribbon over an injective curve is a vertical arc**, from the point over the start of
the curve to the point over its end, with the labels of these two ends. -/
theorem isVerticalArc_ribbonTangle {X Y H : ℝ → ℝ}
    (h : IsRibbonFamily (fun _ : Fin 1 => X) (fun _ => Y) fun _ => H) (τ : Bool → L)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, X t = X t' → Y t = Y t' → t = t') :
    (ribbonTangle _ _ _ h fun _ => τ).IsVerticalArc (curve X Y 0, H 0) (curve X Y 1, H 1)
      (τ false) (τ true) := by
  have hp : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface)
      (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand (curve X Y) H (1 / 4)) :=
    h.isTangleParam _
  have e : ribbonTangle _ _ _ h (fun _ => τ) = Skein.arcTangle hp (τ false) (τ true) := by
    refine Subtype.ext (Prod.ext rfl ?_)
    have eτ : (fun _ : Fin 1 => τ) = fun _ b => bif b then τ true else τ false := by
      funext _ b
      cases b <;> rfl
    show bandEnds (fun _ : Fin 1 => ribbonBand X Y H) (fun _ => τ) = _
    rw [eτ]
    rfl
  rw [e]
  refine isVerticalArc_arcTangle_verticalBand (by norm_num) hp (fun t ht t' ht' e' => ?_) _ _
  have e1 : X t = X t' :=
    (h.curve_fst 0 ht).symm.trans
      ((congrArg (fun z : surface => ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ)) e').trans
        (h.curve_fst 0 ht'))
  have e2 : Y t = Y t' :=
    (h.curve_snd 0 ht).symm.trans
      ((congrArg (fun z : surface => (z : Icc (0 : ℝ) 1 × ℝ).2) e').trans (h.curve_snd 0 ht'))
  exact hinj t ht t' ht' e1 e2

/-- An arc across the strip is a vertical arc from the left edge, the side `2`, to the right
edge: to its lower part, the side `0`, for the arc at the level `0`, and to its upper part, the
side `1`, for the arc at the level `1`. -/
theorem exists_isVerticalArc_arcTangle (k : Fin 2) (τ : Bool → L) :
    ∃ p₁ p₂ : surface × ℝ, (arcTangle k τ).IsVerticalArc p₁ p₂ (τ false) (τ true) ∧
      p₁.1 ∈ triangulation.edgeSet 2 ∧ p₂.1 ∈ triangulation.edgeSet (![0, 1] k) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h := isRibbonFamily_arc k
  refine ⟨_, _, isVerticalArc_ribbonTangle h τ fun t _ t' _ e _ => e,
    mem_edgeSet_two (h.curve_fst 0 h0), ?_⟩
  have hx := h.curve_fst 0 h1
  have hy := h.curve_snd 0 h1
  fin_cases k
  · refine mem_edgeSet_zero hx ?_
    rw [hy]
    norm_num
  · refine mem_edgeSet_one hx ?_
    rw [hy]
    norm_num

/-- The upper arc is a vertical arc from the left edge, the side `2`, to the upper right edge,
the side `1`. -/
theorem exists_isVerticalArc_upperArc (η μ : ℤˣ) :
    ∃ p₁ p₂ : surface × ℝ, (upperArc η μ).IsVerticalArc p₁ p₂ η μ ∧
      p₁.1 ∈ triangulation.edgeSet 2 ∧ p₂.1 ∈ triangulation.edgeSet 1 :=
  exists_isVerticalArc_arcTangle 1 fun e => bif e then μ else η

/-- The lower arc is a vertical arc from the left edge, the side `2`, to the lower right edge,
the side `0`. -/
theorem exists_isVerticalArc_lowerArc (η μ : ℤˣ) :
    ∃ p₁ p₂ : surface × ℝ, (lowerArc η μ).IsVerticalArc p₁ p₂ η μ ∧
      p₁.1 ∈ triangulation.edgeSet 2 ∧ p₂.1 ∈ triangulation.edgeSet 0 :=
  exists_isVerticalArc_arcTangle 0 fun e => bif e then μ else η

/-- The cap around the removed point is a vertical arc from the lower right edge, the side `0`,
to the upper right edge, the side `1`. -/
theorem exists_isVerticalArc_rightCapTangle (τ : Bool → L) :
    ∃ p₁ p₂ : surface × ℝ, (rightCapTangle τ).IsVerticalArc p₁ p₂ (τ false) (τ true) ∧
      p₁.1 ∈ triangulation.edgeSet 0 ∧ p₂.1 ∈ triangulation.edgeSet 1 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h : IsRibbonFamily (fun _ : Fin 1 => Bigon.capX 1) (fun _ => Bigon.capY 1)
      (fun _ => Bigon.capH 1) :=
    (Bigon.isRibbonFamily_cap.comp_injective (e := fun _ : Fin 1 => (1 : Fin 2))
      (Function.injective_of_subsingleton _)).triangle fun _ t ht h => ne_notch_cap 1 t ht h
  refine ⟨_, _, isVerticalArc_ribbonTangle h τ fun t _ t' _ _ e => ?_, ?_, ?_⟩
  · rw [Bigon.capY_apply, Bigon.capY_apply] at e
    linarith
  · refine mem_edgeSet_zero ((h.curve_fst 0 h0).trans ?_) ?_
    · norm_num [Bigon.capX]
    · rw [h.curve_snd 0 h0, Bigon.capY_apply]
      norm_num
  · refine mem_edgeSet_one ((h.curve_fst 0 h1).trans ?_) ?_
    · norm_num [Bigon.capX]
    · rw [h.curve_snd 0 h1, Bigon.capY_apply]
      norm_num

/-! ### The bigon above and below the removed point -/

/-- The arc of the bigon is a vertical arc from a point of the left edge to a point of the right
edge, both at the level `0`. -/
theorem _root_.Skein.Bigon.exists_isVerticalArc_arcs_tangle (s t : ℤˣ) :
    ∃ p₁ p₂ : (Icc (0 : ℝ) 1 × ℝ) × ℝ, (Bigon.arcs.tangle 1 ![s] ![t]).IsVerticalArc p₁ p₂ s t ∧
      (p₁.1.1 : ℝ) = 0 ∧ (p₂.1.1 : ℝ) = 1 ∧ p₁.1.2 = 0 ∧ p₂.1.2 = 0 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set hl : Fin 1 → ℝ := fun j => (((1 : ℤˣ) : ℤ) : ℝ) * ((j : ℕ) : ℝ) with hhl
  set hr : Fin 1 → ℝ := fun j => ((j : ℕ) : ℝ) with hhr
  have eb : Bigon.band hl hr = fun _ : Fin 1 =>
      verticalBand (Bigon.path ((0 : ℕ) : ℝ)) (fun u => hl 0 + (hr 0 - hl 0) * u) (1 / 4) := by
    funext j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl
  have hp : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 =>
        verticalBand (Bigon.path ((0 : ℕ) : ℝ)) (fun u => hl 0 + (hr 0 - hl 0) * u) (1 / 4)) := by
    rw [← eb]
    exact Bigon.isTangleParam_band (fun i j hij => absurd (Subsingleton.elim i j) hij)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) _
  have e : Bigon.arcs.tangle 1 ![s] ![t] = Skein.arcTangle hp s t := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · show bandSystemSet _ (Bigon.band hl hr) = _
      rw [eb]
      rfl
    · have eτ : (fun (j : Fin 1) (e : Bool) => bif e then ![t] j else ![s] j) =
          fun _ b => bif b then t else s := by
        funext j b
        obtain rfl : j = 0 := Subsingleton.elim _ _
        cases b <;> rfl
      show bandEnds (Bigon.band hl hr)
        (fun (j : Fin 1) (e : Bool) => bif e then ![t] j else ![s] j) = _
      rw [eb, eτ]
      rfl
  have hv : (Skein.arcTangle hp s t).IsVerticalArc _ _ s t :=
    isVerticalArc_arcTangle_verticalBand (by norm_num) hp
      (fun u hu u' hu' e' => (Bigon.path_eq hu hu' e').2) s t
  exact ⟨_, _, e ▸ hv, Bigon.path_fst_coe _ h0, Bigon.path_fst_coe _ h1, Nat.cast_zero,
    Nat.cast_zero⟩

/-- The map `(x, y) ↦ (x, g y)` of the strip, read in the surface. -/
def stripEmbedding (g : ℝ → ℝ) (z : Icc (0 : ℝ) 1 × ℝ) : surface :=
  toSurface (Prod.map id g z)

section StripEmbedding

variable {g : ℝ → ℝ}

/-- The points `(x, g y)` lie in the surface when `g` does not take the value `1/2`. -/
theorem stripEmbedding_mem (hne : ∀ y, g y ≠ 1 / 2) (z : Icc (0 : ℝ) 1 × ℝ) :
    Prod.map id g z ∈ surface :=
  (mem_surface_iff _).2 fun _ => hne z.2

/-- The coordinates of the image of a point of the strip. -/
theorem coe_stripEmbedding (hne : ∀ y, g y ≠ 1 / 2) (z : Icc (0 : ℝ) 1 × ℝ) :
    (stripEmbedding g z : Icc (0 : ℝ) 1 × ℝ) = (z.1, g z.2) :=
  coe_toSurface (stripEmbedding_mem hne z)

/-- **A change of the second coordinate embeds the bigon in the surface.**  For a smooth
function `g` with positive derivative which does not take the value `1/2`, the map
`(x, y) ↦ (x, g y)` is an embedding of surfaces with boundary of the bigon in the strip without
the point `(1, 1/2)`: it preserves orientation and sends each edge into the edge of the same
side. -/
theorem isMarkedEmbedding_stripEmbedding (hg : ContDiff ℝ ∞ g) (hd : ∀ t, 0 < deriv g t)
    (hne : ∀ y, g y ≠ 1 / 2) :
    IsMarkedEmbedding Bigon.orientation orientation
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) (stripEmbedding g) := by
  have hf : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) g) :=
    contMDiff_id.prodMap hg.contMDiff
  have ho : Bigon.orientation.Preserves Bigon.orientation
      (Prod.map (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) g) :=
    thickenedOrientation_preserves_prodMap_id _ (hg.differentiable (by simp)) hd
  have hb : ∀ x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ),
      stripEmbedding g x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface := by
    intro x hx
    rw [mem_boundary_iff, coe_stripEmbedding hne]
    exact (mem_boundary_strip_iff x).1 hx
  refine ⟨contMDiff_toSurface_comp hf (stripEmbedding_mem hne), fun x y e => ?_,
    preserves_toSurface_comp hf (stripEmbedding_mem hne) ho, hb, hb, fun x hx y hy e => ?_⟩
  · have e' := congrArg (Subtype.val : surface → Icc (0 : ℝ) 1 × ℝ) e
    rw [coe_stripEmbedding hne, coe_stripEmbedding hne] at e'
    obtain ⟨e1, e2⟩ := Prod.mk.inj e'
    exact Prod.ext e1 ((strictMono_of_deriv_pos hd).injective e2)
  · have e1 := (ends_of_connectedComponentIn_eq (hb x hx) (hb y hy) e).1
    rw [coe_stripEmbedding hne, coe_stripEmbedding hne] at e1
    rw [connectedComponentIn_boundary_strip hx, connectedComponentIn_boundary_strip hy, e1]

/-- The image of the arc of the bigon under the embedding `(x, y) ↦ (x, g y)` is a vertical arc
from the left edge, the side `2`, to the point `(1, g 0)` of the right edge. -/
theorem exists_isVerticalArc_mapEmbedding_stripEmbedding (hg : ContDiff ℝ ∞ g)
    (hd : ∀ t, 0 < deriv g t) (hne : ∀ y, g y ≠ 1 / 2) (s t : ℤˣ) :
    ∃ p₁ p₂ : surface × ℝ,
      ((Bigon.arcs.tangle 1 ![s] ![t]).mapEmbedding
        (isMarkedEmbedding_stripEmbedding hg hd hne)).IsVerticalArc p₁ p₂ s t ∧
      p₁.1 ∈ triangulation.edgeSet 2 ∧ ((p₂.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 ∧
      (p₂.1 : Icc (0 : ℝ) 1 × ℝ).2 = g 0 := by
  obtain ⟨p₁, p₂, h, h1, h2, -, h4⟩ := Bigon.exists_isVerticalArc_arcs_tangle s t
  refine ⟨_, _, h.mapEmbedding (isMarkedEmbedding_stripEmbedding hg hd hne),
    mem_edgeSet_two ?_, ?_, ?_⟩
  · rw [coe_stripEmbedding hne]
    exact h1
  · rw [coe_stripEmbedding hne]
    exact h2
  · rw [coe_stripEmbedding hne]
    exact congrArg g h4

end StripEmbedding

/-- The bigon inside the surface, above the removed point: the map `(x, y) ↦ (x, 1/2 + exp y)`
of the strip onto the part of the surface above the point `(1, 1/2)`. -/
def ofBigon : Icc (0 : ℝ) 1 × ℝ → surface :=
  stripEmbedding fun y => 1 / 2 + Real.exp y

/-- **The bigon embeds in the surface above the removed point.**  The map
`(x, y) ↦ (x, 1/2 + exp y)` is an embedding of surfaces with boundary of the bigon in the strip
without the point `(1, 1/2)`: it preserves orientation and sends the left edge into the left edge
and the right edge into the upper right edge. -/
theorem isMarkedEmbedding_ofBigon :
    IsMarkedEmbedding Bigon.orientation orientation
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) ofBigon :=
  isMarkedEmbedding_stripEmbedding (contDiff_const.add Real.contDiff_exp)
    (fun t => by
      rw [deriv_const_add, Real.deriv_exp]
      exact Real.exp_pos t)
    fun y h => (Real.exp_pos y).ne' (add_eq_left.1 h)

/-- The image of the arc of the bigon under the embedding above the removed point is a vertical
arc from the left edge, the side `2`, to the upper right edge, the side `1`. -/
theorem exists_isVerticalArc_mapEmbedding_ofBigon (s t : ℤˣ) :
    ∃ p₁ p₂ : surface × ℝ,
      ((Bigon.arcs.tangle 1 ![s] ![t]).mapEmbedding isMarkedEmbedding_ofBigon).IsVerticalArc
        p₁ p₂ s t ∧
      p₁.1 ∈ triangulation.edgeSet 2 ∧ p₂.1 ∈ triangulation.edgeSet 1 := by
  obtain ⟨p₁, p₂, h, h1, h2, h3⟩ := exists_isVerticalArc_mapEmbedding_stripEmbedding
    (contDiff_const.add Real.contDiff_exp)
    (fun t => by
      rw [deriv_const_add, Real.deriv_exp]
      exact Real.exp_pos t)
    (fun y h => (Real.exp_pos y).ne' (add_eq_left.1 h)) s t
  refine ⟨p₁, p₂, h, h1, mem_edgeSet_one h2 ?_⟩
  rw [h3]
  exact lt_add_of_pos_right _ (Real.exp_pos _)

/-- **The arc of the bigon in the surface.**  The embedding of the bigon above the removed point
induces a homomorphism of stated skein algebras which sends the arc of the bigon with the state
`s` on the left and `t` on the right to the class of a vertical arc from the left edge, the side
`2`, with the state `s`, to the upper right edge, the side `1`, with the state `t`. -/
theorem exists_algHom_ofBigon (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ G : StatedSkein Bigon.orientation R r →ₐ[R] StatedSkein orientation R r,
      ∀ s t : ℤˣ, ∃ (K : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
          (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) ℤˣ) (p₁ p₂ : surface × ℝ),
        G (Bigon.arcs R r ![s] ![t]) = StatedSkein.mk orientation R r K ∧
          K.IsVerticalArc p₁ p₂ s t ∧ p₁.1 ∈ triangulation.edgeSet 2 ∧
          p₂.1 ∈ triangulation.edgeSet 1 := by
  obtain ⟨G, hG⟩ := StatedSkein.exists_algHom_mapEmbedding R r isMarkedEmbedding_ofBigon
  refine ⟨G, fun s t => ?_⟩
  obtain ⟨p₁, p₂, h, h1, h2⟩ := exists_isVerticalArc_mapEmbedding_ofBigon s t
  exact ⟨_, p₁, p₂, hG _, h, h1, h2⟩

end BigonTriangle

end Skein
