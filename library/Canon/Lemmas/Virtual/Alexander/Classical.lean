/-
The two-variable determinant vanishes for diagrams in the sphere.
-/
import Canon.Lemmas.Diagram.PlanarityCriterion
import Canon.Lemmas.Virtual.Alexander.CodeDet
import Canon.Lemmas.Virtual.Alexander.MoveInvariance
import Canon.Lemmas.Virtual.Arrow.LinkInvariance
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor

/-!
# Diagrams without virtual crossings

A numbering of the edges of a code that rises by the sign along each upper passage and agrees
across each crossing gives the powers of `a` as a solution of the linear system of the code, so
the determinant vanishes.  For a planar code the regions to the left of the edges give such a
numbering.

## Main results

* `Reidemeister.GaussCode.codeAlexander_eq_zero_of_numbering`: the kernel vector of a numbering.
* `Virtual.Alexander.exists_numbering_gaussOfPD`: the numbering of a planar code.
* `Virtual.Alexander.codeAlexander_eq_zero_of_classical`: a diagram with a component and without
  virtual crossings has determinant zero.
* `Virtual.Alexander.codeAlexander_eq_zero_of_equivalent_classical`: so has every diagram of a
  classical link.
-/

open Matrix Diagram

namespace Reidemeister.GaussCode

variable {C : Type*} [DecidableEq C] [Fintype C] {R : Type*} [CommRing R]

/-- The step of a numbering at a crossing of a given sign. -/
def signStep (s : Bool) : ℤ := if s then 1 else -1

/-- A numbering makes the determinant vanish. -/
theorem codeAlexander_eq_zero_of_numbering (a b : Rˣ) (G : GaussCode C)
    (hne : G.loops ≠ 0 ∨ Nonempty C) (N : C × Bool → ℤ)
    (hN : ∀ c, N (c, true) = N (G.nxt.symm (c, true)) + signStep (G.sgn c) ∧
      N (c, false) = N (G.nxt.symm (c, true)) ∧
      N (G.nxt.symm (c, false)) = N (G.nxt.symm (c, true)) + signStep (G.sgn c)) :
    codeAlexander a b G = 0 := by
  unfold codeAlexander
  split_ifs with hl
  swap
  · rfl
  obtain ⟨c₀⟩ := hne.resolve_left (not_not.2 hl)
  unfold transferDet
  set M := 1 - (crossingBlocks a b G.sgn).submatrix id G.nxt with hM
  set v : C × Bool → R := fun q => ((a ^ N q : Rˣ) : R) with hv
  have hstep : ∀ (n : ℤ) (s : Bool),
      ((a ^ (n + signStep s) : Rˣ) : R) = signUnit a s * ((a ^ n : Rˣ) : R) := by
    intro n s
    rw [zpow_add, Units.val_mul, mul_comm]
    cases s <;> simp [signUnit, signStep]
  have hker : M *ᵥ v = 0 := by
    funext ⟨c, β⟩
    rw [hM, Matrix.sub_mulVec, Matrix.one_mulVec, submatrix_mulVec_equiv, Pi.sub_apply,
      Pi.zero_apply, sub_eq_zero, Function.comp_apply, id_eq]
    obtain ⟨h1, h2, h3⟩ := hN c
    cases β
    · rw [crossingBlocks_mulVec_false]
      simp only [hv, Function.comp_apply, h2, h3, hstep]
      ring
    · rw [crossingBlocks_mulVec_true]
      simp only [hv, Function.comp_apply, h1, hstep]
  have h : M.det • v = 0 := by
    rw [← one_mulVec v, ← smul_mulVec, ← adjugate_mul, ← mulVec_mulVec, hker, mulVec_zero]
  exact ((a ^ N (c₀, true)).isUnit.mul_left_eq_zero).1 (congrFun h (c₀, true))

end Reidemeister.GaussCode

namespace Virtual.Alexander

open Reidemeister Reidemeister.GaussCode

variable {R : Type*} [CommRing R]

/-- The regions to the left of the edges number the code of a planar diagram. -/
theorem exists_numbering_gaussOfPD (P : PD) (o : P.Orientation) (hP : P.IsPlanar) :
    ∃ N : P.Crossing × Bool → ℤ, ∀ c,
      N (c, true) = N ((gaussOfPD P o).nxt.symm (c, true)) + signStep ((gaussOfPD P o).sgn c) ∧
      N (c, false) = N ((gaussOfPD P o).nxt.symm (c, true)) ∧
      N ((gaussOfPD P o).nxt.symm (c, false)) =
        N ((gaussOfPD P o).nxt.symm (c, true)) + signStep ((gaussOfPD P o).sgn c) := by
  obtain ⟨g, hface, hjump⟩ := hP.exists_flow_potential (fun d => if o.out d then 1 else -1)
    (fun d => by cases h : o.out d <;> simp [o.out_edge, h]) fun c => by
      rw [PD.sum_zmod_four]
      have h0 : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
      have h1 : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
      cases h : o.out (c, 0) <;> cases h' : o.out (c, 1) <;> simp [h0, h1, h, h']
  refine ⟨fun q => ⌊g (pdOutDart P o q)⌋, fun c => ?_⟩
  have hin : ∀ q, ⌊g (pdOutDart P o ((gaussOfPD P o).nxt.symm q))⌋ =
      ⌊g (pdInDart P o q)⌋ + 1 := by
    intro q
    have he : o.out (P.edge (pdInDart P o q)) = true := by
      rw [o.out_edge, out_pdInDart]; rfl
    show ⌊g (pdOutDart P o (pdPassage P (P.edge (pdInDart P o q))))⌋ = _
    rw [pdOutDart_pdPassage P o _ he, ← Int.floor_add_one]
    congr 1
    have h := hjump (pdInDart P o q)
    rw [out_pdInDart] at h
    simp only [Bool.false_eq_true, if_false] at h
    push_cast at h
    linarith
  have hrot : ∀ i : ZMod 4, g (c, i + 1) = g (c, i) - if o.out (c, i) then 1 else -1 := by
    intro i
    have h := hface (P.edge (c, i))
    rw [P.edge_edge] at h
    have h' := hjump (c, i)
    have e : P.rot (c, i) = (c, i + 1) := rfl
    rw [e] at h
    cases ho : o.out (c, i) <;> simp [ho] at h' ⊢ <;> linarith
  have h1 : g (c, 1) = _ := hrot 0
  have h2 : g (c, 2) = _ := hrot 1
  have h3 : g (c, 3) = _ := hrot 2
  simp only [hin]
  obtain ⟨x₀, x₁, hloc⟩ : ∃ x₀ x₁, ∀ i, o.out (c, i) = localOut x₀ x₁ i :=
    ⟨_, _, out_eq_localOut P o c⟩
  simp only [hloc, pdInDart, pdOutDart, gaussOfPD, strandSlot] at h1 h2 h3 ⊢
  cases P.oddOver c <;> cases x₀ <;> cases x₁ <;>
    simp [localOut, signStep, h1, h2, h3, Int.floor_sub_one, Int.floor_add_one, ← sub_eq_add_neg,
      show ((1 : ZMod 4) + 2) = 3 from rfl, show (1 : ZMod 4) ≠ 0 by decide,
      show (2 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide]

/-- A diagram with a component and without virtual crossings has determinant zero. -/
theorem codeAlexander_eq_zero_of_classical (a b : Rˣ) (X : OrientedDiagram)
    (hV : ∀ c, X.isVirtual c = false) (hX : 0 < X.code.numComponentsB) :
    codeAlexander a b (Arrow.diagramCode X) = 0 := by
  classical
  have hcs : GaussCode.virtualList X.isVirtual = [] :=
    List.eq_nil_iff_forall_not_mem.2 fun c hc => by simp [GaussCode.mem_virtualList, hV] at hc
  have hem : (Arrow.diagramCode X).Embeds (gaussOfPD X.code X.orientation) Subtype.val := by
    have h := GaussCode.classicalCode_embeds (gaussOfPD X.code X.orientation) X.isVirtual
    rwa [hcs] at h
  have hsurj : Function.Surjective (Subtype.val : X.ClassicalCrossing → X.code.Crossing) :=
    fun c => ⟨⟨c, hV c⟩, rfl⟩
  obtain ⟨N, hN⟩ := exists_numbering_gaussOfPD X.code X.orientation X.code.isPlanar
  rw [codeAlexander_eq_of_embeds a b hem hsurj]
  refine codeAlexander_eq_zero_of_numbering a b _ ?_ N hN
  by_contra h
  rw [not_or, not_not, not_nonempty_iff] at h
  obtain ⟨hl, hC⟩ := h
  have hpos := (Arrow.componentCount_diagramCode_pos X).2 hX
  rw [← Arrow.componentCount_of_embeds hem hsurj, Arrow.componentCount, hl] at hpos
  simp [Diagram.numCycles] at hpos

/-- A diagram with a component of a classical link has determinant zero. -/
theorem codeAlexander_eq_zero_of_equivalent_classical (a b : Rˣ) {X Y : OrientedDiagram}
    (h : X.Equivalent Y) (hV : ∀ c, Y.isVirtual c = false) (hX : 0 < X.code.numComponentsB) :
    codeAlexander a b (Arrow.diagramCode X) = 0 := by
  obtain ⟨n, hn⟩ := codeAlexander_of_equivalent a b h
  rw [codeAlexander_eq_zero_of_classical a b Y hV ((Arrow.invariant_of_equivalent h).1.1 hX)] at hn
  exact ((a * b) ^ n).isUnit.mul_right_eq_zero.1 hn.symm

end Virtual.Alexander
