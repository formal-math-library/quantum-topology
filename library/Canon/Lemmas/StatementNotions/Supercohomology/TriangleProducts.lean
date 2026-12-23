import Canon.Lemmas.StatementNotions.Supercohomology.GridOperation
import Canon.Lemmas.StatementNotions.Supercohomology.Homotopy

/-!
# Phases on products of triangles

The phases of an operation on cocycles that only has phases are, up to a coboundary, its phases on
products of two triangles.

## Main definitions

* `StatementNotions.PairOperation.onTriangles`: the phases on products of two triangles.
* `StatementNotions.PairOperation.HasPhases`: the operation only has phases.

## Main results

* `StatementNotions.PairOperation.phase_eq`: the phases of the operation.
-/

namespace StatementNotions.PairOperation

open Supercocycle Supersimplex OverEdges FurtherProofs.EmergentFermions

variable {ι κ : Type} {D : PairOperation}

/-- The phases of an operation on the product of the triangle `a b c` for the first cocycle and the
triangle `c d e` for the second one. -/
noncomputable def onTriangles (D : PairOperation) (x y : Supersimplex ι) (a b c d e : ι) :
    Additive ℂˣ :=
  triangles (D.gridPhase x y) a b c d e

theorem gridPhase_eq (x y : Supersimplex ι) (v u : Fin 5 → ι) :
    D.gridPhase x y (v 0, u 0) (v 1, u 1) (v 2, u 2) (v 3, u 3) (v 4, u 4) =
      .ofMul ((D.val (pullback (fun i => (v i, u i)) (spread x)) (pullback u y)).phase 0 1 2 3 4) :=
  congrArg (fun z => Additive.ofMul (z.phase 0 1 2 3 4))
    (D.val_pullback (fun i : Fin 5 => (v i, u i)) (spread x) (pullback Prod.snd y)).symm

theorem onTriangles_pullback (φ : κ → ι) (x y : Supersimplex ι) (a b c d e : κ) :
    D.onTriangles (pullback φ x) (pullback φ y) a b c d e =
      D.onTriangles x y (φ a) (φ b) (φ c) (φ d) (φ e) := by
  simp only [onTriangles, triangles, gridPhase, grid_pullback]
  rfl

/-- The phases of the value on one of the simplices of the product of two triangles. -/
noncomputable def trianglePhase (D : PairOperation) (x y : Supersimplex ι) (v u : Fin 3 → ι)
    (s t : Fin 5 → Fin 3) : Additive ℂˣ :=
  .ofMul ((D.val (pullback (fun i => (v (s i), u (t i))) (spread x))
    (pullback (fun i => u (t i)) y)).phase 0 1 2 3 4)

theorem onTriangles_eq (x y : Supersimplex ι) (a b c d e : ι) :
    let f := D.trianglePhase x y ![a, b, c] ![c, d, e]
    D.onTriangles x y a b c d e = f ![0, 1, 2, 2, 2] ![0, 0, 0, 1, 2] -
      f ![0, 1, 1, 2, 2] ![0, 0, 1, 1, 2] + f ![0, 1, 1, 1, 2] ![0, 0, 1, 2, 2] +
      f ![0, 0, 1, 2, 2] ![0, 1, 1, 1, 2] - f ![0, 0, 1, 1, 2] ![0, 1, 1, 2, 2] +
      f ![0, 0, 0, 1, 2] ![0, 1, 2, 2, 2] := by
  intro f
  have h (s t : Fin 5 → Fin 3) : D.gridPhase x y (![a, b, c] (s 0), ![c, d, e] (t 0))
      (![a, b, c] (s 1), ![c, d, e] (t 1)) (![a, b, c] (s 2), ![c, d, e] (t 2))
      (![a, b, c] (s 3), ![c, d, e] (t 3)) (![a, b, c] (s 4), ![c, d, e] (t 4)) = f s t :=
    gridPhase_eq x y (fun i => ![a, b, c] (s i)) fun i => ![c, d, e] (t i)
  simp only [← h]
  rfl

/-- The value depends only on the first cocycle on the first triangle, on the second cocycle on the
second triangle and on the trivialisation of the twist. -/
theorem onTriangles_eq_of_pullback {x y x' y' : Supersimplex ι} {a b c d e : ι}
    (hx : x.parity = x'.parity) (h : pullback ![a, b, c] x = pullback ![a, b, c] x')
    (h' : pullback ![c, d, e] y = pullback ![c, d, e] y') :
    D.onTriangles x y a b c d e = D.onTriangles x' y' a b c d e := by
  have h0 (s t : Fin 5 → Fin 3) : D.trianglePhase x y ![a, b, c] ![c, d, e] s t =
      D.trianglePhase x' y' ![a, b, c] ![c, d, e] s t := by
    unfold trianglePhase
    rw [pullback_spread, pullback_spread, hx,
      show pullback (fun i => ![a, b, c] (s i)) x = pullback (fun i => ![a, b, c] (s i)) x' from
        congrArg (pullback s) h,
      show pullback (fun i => ![c, d, e] (t i)) y = pullback (fun i => ![c, d, e] (t i)) y' from
        congrArg (pullback t) h']
  simp only [onTriangles_eq, h0]

/-- The value is zero if one of the two cocycles is zero on its triangle. -/
theorem IsPointed.onTriangles_eq_zero (hD : D.IsPointed) {x y : Supersimplex ι}
    (h : y.parity = x.parity) {a b c d e : ι}
    (hz : (∃ γ, pullback ![a, b, c] x = zeroWith γ) ∨ ∃ γ, pullback ![c, d, e] y = zeroWith γ) :
    D.onTriangles x y a b c d e = 0 := by
  have h0 (s t : Fin 5 → Fin 3) : D.trianglePhase x y ![a, b, c] ![c, d, e] s t = 0 := by
    have h1 := hD.pullback_grid h (w := fun i : Fin 5 => (![a, b, c] (s i), ![c, d, e] (t i)))
      (hz.imp (fun ⟨γ, hγ⟩ => ⟨fun i j => γ (s i) (s j), congrArg (pullback s) hγ⟩)
        fun ⟨γ, hγ⟩ => ⟨fun i j => γ (t i) (t j), congrArg (pullback t) hγ⟩)
    have h2 := D.val_pullback (fun i : Fin 5 => (![a, b, c] (s i), ![c, d, e] (t i))) (spread x)
      (pullback Prod.snd y)
    exact congrArg (fun z => Additive.ofMul (z.phase 0 1 2 3 4)) (h2.trans h1)
  simp only [onTriangles_eq, h0, sub_zero, add_zero]

/-- The Majorana and fermion layers of the values on two reduced cocycles are zero. -/
def HasPhases (D : PairOperation) : Prop :=
  ∀ {ι : Type} {x y : Supersimplex ι}, x.IsReduced → y.IsReduced → y.parity = x.parity →
    (D.val x y).majorana = 0 ∧ (D.val x y).fermion = 0

/-- The cochain that the phases of the value on two reduced cocycles are the coboundary of, up to
their values on products of triangles. -/
noncomputable def fillPhase (D : PairOperation) (x y : Supersimplex ι) (a b c d : ι) :
    Additive ℂˣ :=
  fillDiagonalFour (D.gridPhase x y) a b c d

variable (hD : D.IsPointed) (hD' : D.HasPhases) {x y : Supersimplex ι} (hx : x.IsReduced)
  (hy : y.IsReduced) (h : y.parity = x.parity)

include hD hD' hx hy h

/-- The phases of the value on two reduced cocycles are those on products of triangles, up to a
coboundary. -/
theorem phase_eq (a b c d e : ι) : Additive.ofMul ((D.val x y).phase a b c d e) =
    deltaThree (D.fillPhase x y) a b c d e + D.onTriangles x y a b c d e := by
  have h1 := hD' (isReduced_spread hx) (isReduced_pullback hy Prod.snd) (parity_snd h)
  conv_lhs => rw [← D.grid_diagonal x y]
  refine diagonal_four (f := D.gridPhase x y) (deltaFour_gridPhase h1.1 h1.2)
    (fun a b c d e p q r s t hw => ?_) a b c d e
  exact congrArg (fun z => Additive.ofMul (z.phase 0 1 2 3 4))
    (hD.pullback_grid_of_twoValued hx hy h (v := ![a, b, c, d, e]) (u := ![p, q, r, s, t]) hw)

/-- The phases on products of triangles form a cocycle. -/
theorem deltaFour_onTriangles (a b c d e f : ι) :
    deltaFour (D.onTriangles x y) a b c d e f = 0 := by
  have h1 := congrArg Additive.ofMul ((D.val x y).coboundary_phase a b c d e f)
  obtain ⟨h2, h3⟩ := hD' hx hy h
  rw [h2, h3] at h1
  have h4 : phaseCoboundary (twist (D.val x y).parity) 0
      (fermionCoboundary (twist (D.val x y).parity) 0) a b c d e f = 1 := by
    simp [phaseCoboundary, cupOneSelf, cupTwo, fermionCoboundary]
  rw [h4] at h1
  simp only [ofMul_mul, ofMul_div, phase_eq hD hD' hx hy h, ofMul_one] at h1
  simp only [deltaFour, deltaThree] at *
  linear_combination (norm := module) h1

end StatementNotions.PairOperation
