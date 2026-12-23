/-
The function of the model curve.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Glue
import Canon.Geometry.Manifold.RiemannSurface.Basic

/-!
# The cover of the sphere by a model curve

A function `f` on the curve is normalised by the discs when, up to one scale `r`, it is `z²` at
the critical points and `z` at branches and marks, up to constants, and unramified elsewhere.  It
then extends to each model curve: it is `f` on the core and the model functions on the models, so
the parameters are its critical values and its values at the marks.

## Main definitions

* `CoverDiscs.Normalises F f P r`, `CoverDiscs.coverFun`.

## Main results

* `CoverDiscs.coverFun_ofCore`, `CoverDiscs.coverFun_ofPiece`.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

namespace CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n}

/-- The discs normalise `f`, of poles `P`, at the scale `r`. -/
structure Normalises (F : CoverDiscs C) (f : C.carrier → ℂ) (P : Finset C.carrier) (r : ℂ) :
    Prop where
  scale_ne_zero : r ≠ 0
  /-- The function is holomorphic off its poles. -/
  mdifferentiableAt : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x
  /-- The poles are simple. -/
  order_pole : ∀ p ∈ P, RiemannSurface.order f p = ((-1 : ℤ) : WithTop ℤ)
  /-- The function descends to the nodal curve. -/
  node_eq : ∀ k, f (C.node k).1 = f (C.node k).2
  /-- No pole is in a disc. -/
  pole_notMem : ∀ p ∈ P, ∀ s, p ∉ (F.coord s).symm '' closedBall 0 2
  crit_eq : ∀ (j : Fin F.crit) (z : ℂ), ‖z‖ ≤ 2 →
    f ((F.coord (.inl (.inl j))).symm z) = f (F.center (.inl (.inl j))) + r ^ 2 * z ^ 2
  branch_eq : ∀ (p : Fin C.nodes × Bool) (z : ℂ), ‖z‖ ≤ 2 →
    f ((F.coord (.inl (.inr p))).symm z) = f (F.center (.inl (.inr p))) + r * z
  mark_eq : ∀ (i : Fin n) (z : ℂ), ‖z‖ ≤ 2 →
    f ((F.coord (.inr i)).symm z) = f (F.center (.inr i)) + r * z
  /-- There are no other critical points. -/
  regular : ∀ x ∉ P, (∀ j, x ≠ F.center (.inl (.inl j))) →
    RiemannSurface.order (fun y => f y - f x) x = ((1 : ℤ) : WithTop ℤ)

variable (F : CoverDiscs C) (f : C.carrier → ℂ) (r : ℂ) (w : Param F.crit C.nodes n)

/-- The function on a model. -/
def pieceFun : Cut F.crit C.nodes → ℂ → ℂ
  | .inl j, u => f (F.center (.inl (.inl j))) + r ^ 2 * (u ^ 2 + w.1 j)
  | .inr (k, _), u =>
    f (F.center (.inl (.inr (k, false)))) + r * (u + (w.2.1 k).2 / u + (w.2.1 k).1)

open scoped Classical in
/-- The function on the models, side by side in the plane. -/
def piecesFun (y : ℂ) : ℂ :=
  if h : ∃ p, y - F.shift p ∈ pieceDom w p then F.pieceFun f r w h.choose (y - F.shift h.choose)
  else 0

/-- The function of the model curve. -/
def coverFun (hw : ‖w‖ < 1 / 8) (x : F.Carrier w hw) : ℂ :=
  Sum.elim (fun x : F.core => f x) (fun y => F.piecesFun f r w y.1) x.val

variable {F f r w}

/-- On a given model it is the model function. -/
theorem piecesFun_eq (hw : ‖w‖ < 1 / 8) {y : ℂ} {p : Cut F.crit C.nodes}
    (hy : y - F.shift p ∈ pieceDom w p) :
    F.piecesFun f r w y = F.pieceFun f r w p (y - F.shift p) := by
  have h : ∃ p, y - F.shift p ∈ pieceDom w p := ⟨p, hy⟩
  obtain rfl := piece_unique hw hy h.choose_spec
  rw [piecesFun, dif_pos h]

variable {P : Finset C.carrier}

/-- The normal forms agree with the model functions along the collars. -/
theorem Normalises.pieceFun_toPiece (hF : F.Normalises f P r) (hw : ‖w‖ < 1 / 8)
    (s : Cut F.crit C.nodes) {z : ℂ} (h₁ : 1 < ‖z‖) (h₂ : ‖z‖ ≤ 2) :
    F.pieceFun f r w (pieceSource w s) (toPiece w s z) = f ((F.coord (.inl s)).symm z) := by
  rcases s with j | ⟨k, b⟩
  · rw [hF.crit_eq j z h₂]
    simp only [pieceSource, toPiece, pieceFun]
    rw [critRoot_sq (norm_crit_lt_sq hw j h₁), neg_add_cancel_right]
  · rw [hF.branch_eq (k, b) z h₂]
    have hc : f (F.center (.inl (.inr (k, false)))) = f (F.center (.inl (.inr (k, b)))) := by
      rw [center, center, F.coord_branch, F.coord_branch]
      cases b
      · rfl
      · exact hF.node_eq k
    have hv : fromPiece w (pieceSource w (.inr (k, b) : Cut F.crit C.nodes))
        (toPiece w (.inr (k, b)) z) = z := (from_toPiece hw _ h₁).2
    simp only [pieceSource, fromPiece] at hv
    simp only [pieceSource, pieceFun, hc, hv]

variable (hF : F.Normalises f P r) (hw : ‖w‖ < 1 / 8)

/-- On the core the function is `f`. -/
@[simp]
theorem coverFun_ofCore (x : F.core) : F.coverFun f r w hw (F.ofCore w hw x) = f x :=
  rfl

include hF in
/-- On a model it is the model function. -/
theorem coverFun_ofPiece (y : F.pieces w) :
    F.coverFun f r w hw (F.ofPiece w hw y) = F.piecesFun f r w y := by
  by_cases hy : y ∈ (F.model w hw).V
  · rw [ofPiece, (F.model w hw).inr_of_mem hy]
    obtain ⟨p, hp⟩ := hy
    obtain ⟨e₁, e₂, e₃⟩ := to_fromPiece hw hp.1.1 hp.2
    change f (F.gluingInv w hw y : C.carrier) = _
    rw [F.gluingInv_eq w hw hp, piecesFun_eq hw hp.1,
      ← hF.pieceFun_toPiece hw _ (e₃.symm ▸ hp.2) (e₃.trans_le hp.1.2.le), e₁, e₂]
  · rw [ofPiece, (F.model w hw).inr_of_notMem hy]
    rfl

end CoverDiscs

end StableMappingClass.Moduli
