/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.RescalingAdjust
import Canon.Lemmas.TangleSkeleton.Straighten

/-!
# Rescaling the box of a tangle

A pair of increasing smooth maps of the line, one for the coordinate `x` and one for the
coordinate `z`, that carries a box onto another box carries the tangles in the first box to
tangles in the second. This file builds the rescaled tangle, and a tangle with the same points
whose arcs are continued differently outside the parameter interval `[0, 1]`.

The rescalings in the definition of the equivalence of tangles are only constrained on the
coordinates of the points of one tangle. `Tangle.exists_boxMap` replaces such a pair of maps
by a rescaling of the whole box with the same effect on the tangle.

## Main definitions

* `Tangle.rescaleVec`: the map `(x, y, z) ↦ (φ x, y, γ z)` of space.
* `Tangle.BoxMap`: a rescaling of a box onto a box.
* `Tangle.rescale`: the rescaled tangle.
* `Tangle.shiftArcs`: the tangle with other continuations of its arcs.

## Main statements

* `Tangle.toFun_level`: a point of the skeleton lies on the bottom, on the top or inside the
  box, and this does not depend on the tangle.
* `Tangle.exists_boxMap`: rescalings of a tangle come from rescalings of its box.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Tangle

variable {X : TangleSkeleton}

/-! ### Rescaling space -/

/-- The map `(x, y, z) ↦ (φ x, y, γ z)` of space. -/
def rescaleVec (φ γ : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[φ (v 0), v 1, γ (v 2)]

theorem rescaleVec_injective {φ γ : ℝ → ℝ} (hφ : Function.Injective φ)
    (hγ : Function.Injective γ) : Function.Injective (rescaleVec φ γ) := by
  intro v w h
  have h0 : φ (v 0) = φ (w 0) := by
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) h
    exact this
  have h1 : v 1 = w 1 := by
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 1) h
    exact this
  have h2 : γ (v 2) = γ (w 2) := by
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 2) h
    exact this
  rw [← vec_apply_eq v, ← vec_apply_eq w, hφ h0, h1, hγ h2]

theorem rescaleVec_rescaleVec (φ γ φ' γ' : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    rescaleVec φ' γ' (rescaleVec φ γ v) = rescaleVec (φ' ∘ φ) (γ' ∘ γ) v :=
  rfl

theorem contDiff_rescaleVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ γ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hγ : ContDiff ℝ ∞ γ) {c : E → EuclideanSpace ℝ (Fin 3)}
    (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ fun p => rescaleVec φ γ (c p) :=
  contDiff_vec3 (hφ.comp (contDiff_euclidean.1 hc 0)) (contDiff_euclidean.1 hc 1)
    (hγ.comp (contDiff_euclidean.1 hc 2))

/-- The velocity of a rescaled curve. -/
theorem deriv_rescaleVec {φ γ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hγ : ContDiff ℝ ∞ γ)
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ} (hc : DifferentiableAt ℝ c s) :
    deriv (fun s => rescaleVec φ γ (c s)) s =
      !₂[deriv φ (c s 0) * deriv c s 0, deriv c s 1, deriv γ (c s 2) * deriv c s 2] := by
  have hd : ∀ i, HasDerivAt (fun s => c s i) (deriv c s i) s := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s hc.hasDerivAt
  exact (EuclideanSurface.hasDerivAt_vec3
    ((hφ.differentiable (by simp) (c s 0)).hasDerivAt.comp s (hd 0)) (hd 1)
    ((hγ.differentiable (by simp) (c s 2)).hasDerivAt.comp s (hd 2))).deriv

theorem deriv_rescaleVec_ne_zero {φ γ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hγ : ContDiff ℝ ∞ γ)
    (hφ' : ∀ x, 0 < deriv φ x) (hγ' : ∀ z, 0 < deriv γ z)
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ} (hc : DifferentiableAt ℝ c s)
    (h : deriv c s ≠ 0) : deriv (fun s => rescaleVec φ γ (c s)) s ≠ 0 := by
  intro h0
  rw [deriv_rescaleVec hφ hγ hc] at h0
  have e0 : deriv φ (c s 0) * deriv c s 0 = 0 :=
    congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) h0
  have e1 : deriv c s 1 = 0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 1) h0
  have e2 : deriv γ (c s 2) * deriv c s 2 = 0 :=
    congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 2) h0
  refine h ?_
  ext i
  fin_cases i
  · exact (mul_eq_zero.1 e0).resolve_left (hφ' _).ne'
  · exact e1
  · exact (mul_eq_zero.1 e2).resolve_left (hγ' _).ne'

/-! ### Rescaling a box -/

/-- A rescaling of the box of width `w` and height `h` into the box of width `w'` and height
`h'`: increasing smooth maps `φ` for the coordinate `x` and `γ` for the coordinate `z`, the
first sending `[0, w]` into `[0, w']`, the second sending `0` to `0` and `h` to `h'`. -/
structure BoxMap (w h w' h' : ℝ) where
  /-- The rescaling of the coordinate `x`. -/
  φ : ℝ → ℝ
  /-- The rescaling of the coordinate `z`. -/
  γ : ℝ → ℝ
  contDiff_φ : ContDiff ℝ ∞ φ
  contDiff_γ : ContDiff ℝ ∞ γ
  deriv_φ_pos : ∀ x, 0 < deriv φ x
  deriv_γ_pos : ∀ z, 0 < deriv γ z
  φ_zero : 0 ≤ φ 0
  φ_width : φ w ≤ w'
  γ_zero : γ 0 = 0
  γ_height : γ h = h'

namespace BoxMap

variable {w h w' h' : ℝ} (m : BoxMap w h w' h')

theorem strictMono_φ : StrictMono m.φ := strictMono_of_deriv_pos m.deriv_φ_pos

theorem strictMono_γ : StrictMono m.γ := strictMono_of_deriv_pos m.deriv_γ_pos

theorem φ_mem {x : ℝ} (hx : x ∈ Ioo 0 w) : m.φ x ∈ Ioo 0 w' :=
  ⟨m.φ_zero.trans_lt (m.strictMono_φ hx.1), (m.strictMono_φ hx.2).trans_le m.φ_width⟩

theorem γ_mem {z : ℝ} (hz : z ∈ Ioo 0 h) : m.γ z ∈ Ioo 0 h' := by
  have h0 := m.strictMono_γ hz.1
  have h1 := m.strictMono_γ hz.2
  rw [m.γ_zero] at h0
  rw [m.γ_height] at h1
  exact ⟨h0, h1⟩

theorem rescaleVec_mem {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ tangleBoxInterior w h) :
    rescaleVec m.φ m.γ v ∈ tangleBoxInterior w' h' :=
  ⟨m.φ_mem hv.1, hv.2.1, m.γ_mem hv.2.2⟩

end BoxMap

/-- The tangle `T` rescaled by a rescaling of its box. -/
def rescale (T : Tangle X) {w h w' h' : ℝ} (m : BoxMap w h w' h') (hw : T.width = w)
    (hh : T.height = h) : Tangle X where
  width := w'
  height := h'
  width_pos := (m.φ_mem (x := w / 2) ⟨by linarith [T.width_pos], by linarith [T.width_pos]⟩).1.trans
    (m.φ_mem (x := w / 2) ⟨by linarith [T.width_pos], by linarith [T.width_pos]⟩).2
  height_pos := (m.γ_mem (z := h / 2)
    ⟨by linarith [T.height_pos], by linarith [T.height_pos]⟩).1.trans
      (m.γ_mem (z := h / 2) ⟨by linarith [T.height_pos], by linarith [T.height_pos]⟩).2
  circ i z := rescaleVec m.φ m.γ (T.circ i z)
  arc j s := rescaleVec m.φ m.γ (T.arc j s)
  circ_contDiff i := contDiff_rescaleVec m.contDiff_φ m.contDiff_γ (T.circ_contDiff i)
  arc_contDiff j := contDiff_rescaleVec m.contDiff_φ m.contDiff_γ (T.arc_contDiff j)
  circ_deriv_ne_zero i t := deriv_rescaleVec_ne_zero m.contDiff_φ m.contDiff_γ m.deriv_φ_pos
    m.deriv_γ_pos ((T.circ_contDiff i).differentiable (by simp)).differentiableAt
    (T.circ_deriv_ne_zero i t)
  arc_deriv_ne_zero j s hs := deriv_rescaleVec_ne_zero m.contDiff_φ m.contDiff_γ m.deriv_φ_pos
    m.deriv_γ_pos ((T.arc_contDiff j).differentiable (by simp)).differentiableAt
    (T.arc_deriv_ne_zero j s hs)
  injective := by
    intro p q hpq
    refine T.injective (rescaleVec_injective m.strictMono_φ.injective m.strictMono_γ.injective ?_)
    rcases p with p | p <;> rcases q with q | q <;> exact hpq
  topX k := m.φ (T.topX k)
  bottomX k := m.φ (T.bottomX k)
  topX_strictMono := m.strictMono_φ.comp T.topX_strictMono
  bottomX_strictMono := m.strictMono_φ.comp T.bottomX_strictMono
  topX_mem k := m.φ_mem (by rw [← hw]; exact T.topX_mem k)
  bottomX_mem k := m.φ_mem (by rw [← hw]; exact T.bottomX_mem k)
  arc_end j b := by
    subst hw hh
    rw [T.arc_end j b]
    rcases X.ends (j, b) with k | k
    · exact vec_congr rfl rfl m.γ_height
    · exact vec_congr rfl rfl m.γ_zero
  circ_mem i z := m.rescaleVec_mem (by rw [← hw, ← hh]; exact T.circ_mem i z)
  arc_mem j s hs := m.rescaleVec_mem (by rw [← hw, ← hh]; exact T.arc_mem j s hs)

theorem rescale_toFun (T : Tangle X) {w h w' h' : ℝ} (m : BoxMap w h w' h') (hw : T.width = w)
    (hh : T.height = h) (p : X.Point) :
    (T.rescale m hw hh).toFun p = rescaleVec m.φ m.γ (T.toFun p) := by
  rcases p with p | p <;> rfl

/-- A rescaling keeps vertical pieces of arcs vertical. -/
theorem deriv_rescale_arc_apply (T : Tangle X) {w h w' h' : ℝ} (m : BoxMap w h w' h')
    (hw : T.width = w) (hh : T.height = h) (j : Fin X.arcs) {s : ℝ}
    (hs : deriv (T.arc j) s 0 = 0 ∧ deriv (T.arc j) s 1 = 0) :
    deriv ((T.rescale m hw hh).arc j) s 0 = 0 ∧ deriv ((T.rescale m hw hh).arc j) s 1 = 0 := by
  have hd : deriv ((T.rescale m hw hh).arc j) s = !₂[deriv m.φ (T.arc j s 0) * deriv (T.arc j) s 0,
      deriv (T.arc j) s 1, deriv m.γ (T.arc j s 2) * deriv (T.arc j) s 2] :=
    deriv_rescaleVec m.contDiff_φ m.contDiff_γ
      ((T.arc_contDiff j).differentiable (by simp)).differentiableAt
  rw [hd]
  exact ⟨by change deriv m.φ (T.arc j s 0) * deriv (T.arc j) s 0 = 0; rw [hs.1, mul_zero],
    hs.2⟩

/-! ### Other continuations of the arcs -/

/-- A smooth curve that vanishes on `[0, 1]` has no velocity there, at the end points too. -/
theorem deriv_eq_zero_of_eqOn_Icc {D : ℝ → EuclideanSpace ℝ (Fin 3)} (hD : ContDiff ℝ ∞ D)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, D s = 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : deriv D s = 0 := by
  have hd := ((hD.differentiable (by simp)).differentiableAt (x := s)).hasDerivAt.hasDerivWithinAt
    (s := Icc (0 : ℝ) 1)
  have hc : HasDerivWithinAt D 0 (Icc (0 : ℝ) 1) s :=
    (hasDerivWithinAt_const s (Icc (0 : ℝ) 1) (0 : EuclideanSpace ℝ (Fin 3))).congr
      (fun x hx => h0 x hx) (h0 s hs)
  exact (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv _ hd hc

/-- The tangle `T` with its arcs changed by curves that vanish on the parameter interval
`[0, 1]`: the same points, other continuations of the arcs outside the interval. -/
def shiftArcs (T : Tangle X) (D : Fin X.arcs → ℝ → EuclideanSpace ℝ (Fin 3))
    (hD : ∀ j, ContDiff ℝ ∞ (D j)) (hD0 : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, D j s = 0) : Tangle X :=
  { T with
    arc := fun j s => T.arc j s + D j s
    arc_contDiff := fun j => (T.arc_contDiff j).add (hD j)
    arc_deriv_ne_zero := fun j s hs => by
      have h := ((T.arc_contDiff j).differentiable (by simp) s).hasDerivAt.fun_add
        ((hD j).differentiable (by simp) s).hasDerivAt
      rw [h.deriv, deriv_eq_zero_of_eqOn_Icc (hD j) (hD0 j) hs, add_zero]
      exact T.arc_deriv_ne_zero j s hs
    injective := by
      have e : (Sum.elim (fun p : Fin X.circles × Circle => T.circ p.1 p.2)
          fun p : Fin X.arcs × unitInterval => T.arc p.1 p.2 + D p.1 p.2) =
          Sum.elim (fun p : Fin X.circles × Circle => T.circ p.1 p.2)
            fun p : Fin X.arcs × unitInterval => T.arc p.1 p.2 := by
        funext p
        rcases p with p | p
        · rfl
        · simp only [Sum.elim_inr, hD0 p.1 p.2 p.2.2, add_zero]
      rw [e]
      exact T.injective
    arc_end := fun j b => by
      have hb : (if b then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by
        cases b
        · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨zero_le_one, le_rfl⟩
      rw [hD0 j _ hb, add_zero]
      exact T.arc_end j b
    arc_mem := fun j s hs => by
      rw [hD0 j s ⟨hs.1.le, hs.2.le⟩, add_zero]
      exact T.arc_mem j s hs }

theorem shiftArcs_toFun (T : Tangle X) (D : Fin X.arcs → ℝ → EuclideanSpace ℝ (Fin 3))
    (hD : ∀ j, ContDiff ℝ ∞ (D j)) (hD0 : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, D j s = 0) (p : X.Point) :
    (T.shiftArcs D hD hD0).toFun p = T.toFun p := by
  rcases p with p | p
  · rfl
  · change T.arc p.1 p.2 + D p.1 p.2 = T.arc p.1 p.2
    rw [hD0 p.1 p.2 p.2.2, add_zero]

/-- The velocity of the arcs on the parameter interval does not depend on their
continuations. -/
theorem deriv_shiftArcs_arc (T : Tangle X) (D : Fin X.arcs → ℝ → EuclideanSpace ℝ (Fin 3))
    (hD : ∀ j, ContDiff ℝ ∞ (D j)) (hD0 : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, D j s = 0)
    (j : Fin X.arcs) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    deriv ((T.shiftArcs D hD hD0).arc j) s = deriv (T.arc j) s := by
  have h := ((T.arc_contDiff j).differentiable (by simp) s).hasDerivAt.fun_add
    ((hD j).differentiable (by simp) s).hasDerivAt
  rw [← add_zero (deriv (T.arc j) s), ← deriv_eq_zero_of_eqOn_Icc (hD j) (hD0 j) hs]
  exact h.deriv

/-! ### The level of a point of the skeleton -/

/-- The end `b` of the arc `j`, as a point of the tangle. -/
theorem toFun_endPoint (T : Tangle X) (j : Fin X.arcs) (b : Bool) :
    T.toFun (.inr (j, endPoint b)) =
      Sum.elim (fun k => !₂[T.topX k, 0, T.height]) (fun k => !₂[T.bottomX k, 0, 0])
        (X.ends (j, b)) := by
  rw [← T.arc_end j b, ← coe_endPoint]
  rfl

/-- A point of the skeleton lies on the bottom face, on the top face or inside the box, for all
tangles alike. -/
theorem toFun_level (T S : Tangle X) (p : X.Point) :
    T.toFun p 2 = 0 ∧ S.toFun p 2 = 0 ∨ T.toFun p 2 = T.height ∧ S.toFun p 2 = S.height ∨
      T.toFun p 2 ∈ Ioo 0 T.height ∧ S.toFun p 2 ∈ Ioo 0 S.height := by
  rcases p with ⟨i, z⟩ | ⟨j, s⟩
  · exact Or.inr (Or.inr ⟨(T.circ_mem i z).2.2, (S.circ_mem i z).2.2⟩)
  · have key : ∀ b : Bool, s = endPoint b →
        T.toFun (.inr (j, s)) 2 = 0 ∧ S.toFun (.inr (j, s)) 2 = 0 ∨
          T.toFun (.inr (j, s)) 2 = T.height ∧ S.toFun (.inr (j, s)) 2 = S.height ∨
            T.toFun (.inr (j, s)) 2 ∈ Ioo 0 T.height ∧
              S.toFun (.inr (j, s)) 2 ∈ Ioo 0 S.height := by
      rintro b rfl
      rw [T.toFun_endPoint j b, S.toFun_endPoint j b]
      rcases X.ends (j, b) with k | k
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
    rcases eq_or_lt_of_le s.2.1 with h0 | h0
    · exact key false (Subtype.ext (by rw [coe_endPoint]; exact h0.symm))
    · rcases eq_or_lt_of_le s.2.2 with h1 | h1
      · exact key true (Subtype.ext (by rw [coe_endPoint]; exact h1))
      · exact Or.inr (Or.inr ⟨(T.arc_mem j s ⟨h0, h1⟩).2.2, (S.arc_mem j s ⟨h0, h1⟩).2.2⟩)

/-- The coordinate `x` of a point of a tangle lies strictly between the walls of the box. -/
theorem toFun_apply_zero_mem (T : Tangle X) (p : X.Point) : T.toFun p 0 ∈ Ioo 0 T.width := by
  rcases p with ⟨i, z⟩ | ⟨j, s⟩
  · exact (T.circ_mem i z).1
  · have key : ∀ b : Bool, s = endPoint b → T.toFun (.inr (j, s)) 0 ∈ Ioo 0 T.width := by
      rintro b rfl
      rw [T.toFun_endPoint j b]
      rcases X.ends (j, b) with k | k
      · exact T.topX_mem k
      · exact T.bottomX_mem k
    rcases eq_or_lt_of_le s.2.1 with h0 | h0
    · exact key false (Subtype.ext (by rw [coe_endPoint]; exact h0.symm))
    · rcases eq_or_lt_of_le s.2.2 with h1 | h1
      · exact key true (Subtype.ext (by rw [coe_endPoint]; exact h1))
      · exact (T.arc_mem j s ⟨h0, h1⟩).1

/-- If the points of `S` are the rescaled points of `T`, then the top end points of `S` are the
rescaled top end points of `T`. -/
theorem topX_eq_of_toFun {T S : Tangle X} {f g : ℝ → ℝ}
    (hS : ∀ p, S.toFun p = rescaleVec f g (T.toFun p)) (k : Fin X.top) :
    S.topX k = f (T.topX k) := by
  have h := hS (.inr ((X.ends.symm (.inl k)).1, endPoint (X.ends.symm (.inl k)).2))
  rw [S.toFun_endPoint, T.toFun_endPoint, Prod.mk.eta, Equiv.apply_symm_apply] at h
  have := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) h
  exact this

/-- If the points of `S` are the rescaled points of `T`, then the bottom end points of `S` are
the rescaled bottom end points of `T`. -/
theorem bottomX_eq_of_toFun {T S : Tangle X} {f g : ℝ → ℝ}
    (hS : ∀ p, S.toFun p = rescaleVec f g (T.toFun p)) (k : Fin X.bottom) :
    S.bottomX k = f (T.bottomX k) := by
  have h := hS (.inr ((X.ends.symm (.inr k)).1, endPoint (X.ends.symm (.inr k)).2))
  rw [S.toFun_endPoint, T.toFun_endPoint, Prod.mk.eta, Equiv.apply_symm_apply] at h
  have := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) h
  exact this

/-- One coordinate of a rescaling of a tangle comes from a rescaling of the box: if a
coordinate `d` of the points of one tangle is `f` of the coordinate `c` of the points of
another, and the points lie at the two ends of the intervals `[0, w]` and `[0, w']` or inside
them alike, then a smooth map with positive derivative that tends to infinity on both sides
has the values of `f` on the coordinates `c` and sends `0` to `0` and `w` to `w'`. -/
theorem exists_adjust_coordinate {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ∀ x, 0 < deriv f x)
    {c d : X.Point → ℝ} (hc : Continuous c) (hd : ∀ p, d p = f (c p)) {w w' : ℝ} (hw : 0 < w)
    (hw' : 0 < w')
    (hl : ∀ p, c p = 0 ∧ d p = 0 ∨ c p = w ∧ d p = w' ∨ c p ∈ Ioo 0 w ∧ d p ∈ Ioo 0 w') :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ x, 0 < deriv F x) ∧ F 0 = 0 ∧ F w = w' ∧
      Tendsto F atBot atBot ∧ Tendsto F atTop atTop ∧ ∀ p, F (c p) = f (c p) := by
  rcases isEmpty_or_nonempty X.Point with he | hne
  · have hpos : 0 < w' / w := div_pos hw' hw
    have hd : ∀ x, HasDerivAt (fun x => w' / w * x) (w' / w) x := fun x => by
      simpa using (hasDerivAt_id' x).const_mul (w' / w)
    refine ⟨fun x => w' / w * x, contDiff_const.mul contDiff_id, fun x => ?_, mul_zero _,
      div_mul_cancel₀ _ hw.ne', tendsto_id.const_mul_atBot hpos,
      tendsto_id.const_mul_atTop hpos, fun p => he.elim p⟩
    rw [(hd x).deriv]
    exact hpos
  · obtain ⟨pa, -, hpa⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
    obtain ⟨pb, -, hpb⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
    have hmin : ∀ p, c pa ≤ c p := fun p => hpa (mem_univ p)
    have hmax : ∀ p, c p ≤ c pb := fun p => hpb (mem_univ p)
    have h0 : c pa = 0 ∧ f 0 = 0 ∨ 0 < c pa ∧ 0 < f (c pa) := by
      rcases hl pa with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, (congrArg f h1.symm).trans ((hd pa).symm.trans h2)⟩
      · exact Or.inr ⟨by rw [h1]; exact hw, by rw [← hd, h2]; exact hw'⟩
      · exact Or.inr ⟨h1.1, by rw [← hd]; exact h2.1⟩
    have h1 : c pb = w ∧ f w = w' ∨ c pb < w ∧ f (c pb) < w' := by
      rcases hl pb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨by rw [h1]; exact hw, by rw [← hd, h2]; exact hw'⟩
      · exact Or.inl ⟨h1, (congrArg f h1.symm).trans ((hd pb).symm.trans h2)⟩
      · exact Or.inr ⟨h1.2, by rw [← hd]; exact h2.2⟩
    obtain ⟨F, hF, hF', hFf, hF0, hFw, hbot, htop⟩ :=
      RescalingAdjust.exists_adjust hf hf' (hmin pb) h0 h1
    exact ⟨F, hF, hF', hF0, hFw, hbot, htop, fun p => hFf ⟨hmin p, hmax p⟩⟩

/-- **Rescalings of a tangle come from rescalings of its box.** If the points of a tangle `S`
are the points of `T` rescaled by `f` in the direction of `x` and by `g` in the direction of
`z`, then a rescaling of the box of `T` onto the box of `S` carries the points of `T` to the
points of `S`, and a rescaling of the box of `S` onto the box of `T` undoes it. -/
theorem exists_boxMap {T S : Tangle X} {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ x, 0 < deriv f x) (hg : ContDiff ℝ ∞ g) (hg' : ∀ z, 0 < deriv g z)
    (hS : ∀ p, S.toFun p = rescaleVec f g (T.toFun p)) :
    ∃ (m : BoxMap T.width T.height S.width S.height)
      (n : BoxMap S.width S.height T.width T.height),
      (∀ p, rescaleVec m.φ m.γ (T.toFun p) = S.toFun p) ∧ (∀ x, n.φ (m.φ x) = x) ∧
        ∀ z, n.γ (m.γ z) = z := by
  have hx : ∀ p, S.toFun p 0 = f (T.toFun p 0) := fun p => by
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) (hS p)
    exact this
  have hz : ∀ p, S.toFun p 2 = g (T.toFun p 2) := fun p => by
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 2) (hS p)
    exact this
  obtain ⟨F, hF, hF', hF0, hFw, hFbot, hFtop, hFf⟩ := exists_adjust_coordinate hf hf'
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp T.continuous_toFun) hx
    T.width_pos S.width_pos
    fun p => Or.inr (Or.inr ⟨T.toFun_apply_zero_mem p, S.toFun_apply_zero_mem p⟩)
  obtain ⟨G, hG, hG', hG0, hGh, hGbot, hGtop, hGg⟩ := exists_adjust_coordinate hg hg'
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp T.continuous_toFun) hz
    T.height_pos S.height_pos (T.toFun_level S)
  obtain ⟨Φ, hΦ, hΦ', hΦF, -⟩ := RescalingAdjust.exists_inverse hF hF' hFbot hFtop
  obtain ⟨Γ, hΓ, hΓ', hΓG, -⟩ := RescalingAdjust.exists_inverse hG hG' hGbot hGtop
  refine ⟨⟨F, G, hF, hG, hF', hG', hF0.ge, hFw.le, hG0, hGh⟩,
    ⟨Φ, Γ, hΦ, hΓ, hΦ', hΓ', ?_, ?_, ?_, ?_⟩, fun p => ?_, hΦF, hΓG⟩
  · have := hΦF 0
    rw [hF0] at this
    exact this.ge
  · have := hΦF T.width
    rw [hFw] at this
    exact this.le
  · have := hΓG 0
    rw [hG0] at this
    exact this
  · have := hΓG T.height
    rw [hGh] at this
    exact this
  · rw [hS p]
    exact vec_congr (hFf p) rfl (hGg p)

end Tangle
