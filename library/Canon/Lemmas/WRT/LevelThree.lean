/-
The coloured bracket at level 3 of a framed diagram of a knot, through the Jones polynomial.
-/
import Canon.WRT.Bracket
import Canon.Lemmas.WRT.BracketTools
import Canon.Lemmas.WRT.KnotSurgery
import Canon.Lemmas.LinkPoly.NormalisedBracket
import Canon.Lemmas.Knot.TwistKnotJones
import Canon.Lemmas.Diagram.FramedOfPresents

/-!
# Level 3 on framed diagrams of knots

At level `3` the Kirby colour is `1 + ⟨e_1⟩ e_1`.  On a framed diagram `(D, f)` with one component
the coloured bracket is therefore `1 + δ μ^(f - w) ⟨D⟩`, with `δ = -A² - A⁻²`, the twist factor
`μ = -A³` and the writhe `w` of `D`.  Since `(-A³)^(-w) ⟨D⟩` is `δ` times the Jones state sum of
`D` at `A⁻²`, this is `1 + δ² (-A³)^f V(D)`.  Two diagrams of one knot are joined by Reidemeister
moves, under which the Jones state sum does not change; so at level `3` the coloured bracket of a
framed diagram of a framed knot, and the number given by the surgery formula, depend only on the
framed knot.

## Main results

* `Diagram.PD.IsFramedDiagramOfSphere.isDiagramOfSphere`: a diagram of a framed link is a diagram
  of its link.
* `WRT.colouredSum_three_of_unique`: the coloured bracket at level `3` of a framed diagram with
  one component, through the Jones state sum.
* `WRT.colouredSum_three_eq_of_isFramedDiagramOfSphere`: at level `3` two framed diagrams of one
  framed knot in the 3-sphere have the same coloured bracket.
* `WRT.diagramInvariant_of_unique`: the surgery formula on a framed diagram with one component.
* `WRT.diagramInvariant_three_eq_of_isFramedDiagramOfSphere`: at level `3` the surgery formula
  gives the same number on two framed diagrams of one framed knot.
-/

open scoped Manifold ContDiff
open Metric Polynomial

namespace Diagram.PD

variable {k : ℕ} {P : PD} {o : P.Orientation} {f : P.Component → ℤ}

/-- A diagram with a component has a crossing or a circle without crossings. -/
theorem numCrossings_pos_or_loops_pos (D : PD) [h : Nonempty D.Component] :
    0 < D.numCrossings ∨ 0 < D.loops := by
  obtain ⟨q | i⟩ := h
  · induction q using Quotient.inductionOn with
    | h d => exact Or.inl d.1.pos
  · exact Or.inr i.pos

/-- A diagram of a framed link in the 3-sphere is a diagram of its link. -/
theorem IsFramedDiagramOfSphere.isDiagramOfSphere
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : P.IsFramedDiagramOfSphere o f L) : P.IsDiagramOfSphere o L.toLink := by
  obtain ⟨K, D, comp, par, e, h1, h2, h3, -, -⟩ := h
  exact ⟨K, h1, D, ⟨comp, par, h3⟩, K, Knot.Link.IsotopicB.refl K, h2⟩

/-- A diagram of a framed knot has exactly one component. -/
theorem IsFramedDiagramOfSphere.nonempty_unique
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : P.IsFramedDiagramOfSphere o f L) : Nonempty (Unique P.Component) := by
  obtain ⟨K, D, comp, par, e, -⟩ := h
  exact ⟨e.unique⟩

/-- On a diagram of a framed knot the integer is the framing of the knot. -/
theorem IsFramedDiagramOfSphere.apply_eq_framing
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : P.IsFramedDiagramOfSphere o f L) (s : P.Component) : f s = L.framing 0 := by
  obtain ⟨K, D, comp, par, e, -, -, -, -, h5⟩ := h
  rw [h5 s, Subsingleton.elim (e s) 0]

end Diagram.PD

namespace WRT

open Diagram

variable {R : Type*} [CommRing R]

/-- The coloured bracket at level `3` of a framed diagram with one component is
`1 + δ² (-A³)^f V`, where `δ = -A² - A⁻²` is the value of a circle, `f` is the framing and `V` is
the Jones state sum of the diagram at `A⁻²`. -/
theorem colouredSum_three_of_unique [Nontrivial R] (A : Rˣ) (D : PD) [Unique D.Component]
    (o : D.Orientation) (f : D.Component → ℤ) :
    colouredSum A (Finset.range 2) D o f =
      1 + (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 * (((-A ^ 3) ^ f default : Rˣ) : R) *
        LinkPoly.jonesAt (A⁻¹ ^ 2) D o := by
  have hfun : (fun c => twistedColor A (Finset.range 2) (f c - D.linking o c c)) =
      fun _ => ∑ i ∈ Finset.range 2,
        C ((Chebyshev.S R i).eval (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) *
          ((twistFactor A i ^ (f default - D.writhe o) : Rˣ) : R)) * Chebyshev.S R i := by
    funext c
    rw [Subsingleton.elim c default, D.linking_eq_writhe_of_subsingleton o]
    rfl
  have hn : LinkPoly.normBracket A D =
      (((-A ^ 3) ^ D.writhe o : Rˣ) : R) * LinkPoly.jonesAt (A⁻¹ ^ 2) D o := by
    rw [LinkPoly.jonesAt_eq_zpow_mul_normBracket, ← mul_assoc, ← Units.val_mul, ← zpow_add,
      add_neg_cancel, zpow_zero, Units.val_one, one_mul]
  have h0 : twistFactor A 0 = 1 := by simp [twistFactor]
  have h1 : twistFactor A 1 = -A ^ 3 := by simp [twistFactor]
  have hsplit : (((-A ^ 3) ^ f default : Rˣ) : R) =
      (((-A ^ 3) ^ (f default - D.writhe o) : Rˣ) : R) * (((-A ^ 3) ^ D.writhe o : Rˣ) : R) := by
    rw [← Units.val_mul, ← zpow_add, sub_add_cancel]
  unfold colouredSum
  rw [hfun, LinkPoly.multiBracketAt_linear_of_unique,
    ← LinkPoly.delta_mul_normBracket A D D.numCrossings_pos_or_loops_pos, hn, h0, h1,
    neg_sq_sub_inv_sq, hsplit]
  simp only [Nat.cast_zero, Nat.cast_one, Chebyshev.S_zero, Chebyshev.S_one, eval_one, eval_X,
    one_zpow, Units.val_one, mul_one]
  ring

/-- At level `3` two framed diagrams of one framed knot in the 3-sphere have the same coloured
bracket: the diagrams are joined by Reidemeister moves, and the Jones polynomial does not change
under these. -/
theorem colouredSum_three_eq_of_isFramedDiagramOfSphere [Nontrivial R] (A : Rˣ)
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {D D' : PD} {o : D.Orientation} {o' : D'.Orientation} {f : D.Component → ℤ}
    {f' : D'.Component → ℤ} (h : D.IsFramedDiagramOfSphere o f L)
    (h' : D'.IsFramedDiagramOfSphere o' f' L) :
    colouredSum A (Finset.range 2) D o f = colouredSum A (Finset.range 2) D' o' f' := by
  obtain ⟨u⟩ := h.nonempty_unique
  obtain ⟨u'⟩ := h'.nonempty_unique
  rw [colouredSum_three_of_unique, colouredSum_three_of_unique, h.apply_eq_framing,
    h'.apply_eq_framing,
    LinkPoly.jonesAt_eq_of_isDiagramOfSphere _ h.isDiagramOfSphere h'.isDiagramOfSphere]

section Formula

variable {K : Type*} [Field K]

/-- On a framed diagram with one component, at a level `r ≠ 1`, the surgery formula divides the
coloured bracket by the bracket `I(U₊)` if the framing is positive, by `I(U₋)` if it is negative,
and by `1` if it is `0`. -/
theorem diagramInvariant_of_unique (A : Kˣ) {r : ℕ} (hr : r ≠ 1) (D : PD) [Unique D.Component]
    (o : D.Orientation) (f : D.Component → ℤ) :
    diagramInvariant A r D o f = colouredSum A (Finset.range (r - 1)) D o f /
      (colouredStabilizer A (Finset.range (r - 1)) 1 ^ (if 0 < f default then 1 else 0) *
        colouredStabilizer A (Finset.range (r - 1)) (-1) ^ (if f default < 0 then 1 else 0)) := by
  have hM : framedLinkingMatrix D o f = Matrix.of fun a b => if a = b then f a else 0 := by
    ext a c
    simp [framedLinkingMatrix, Subsingleton.elim a c]
  have hpos : Fintype.card {c : D.Component // 0 < f c} = if 0 < f default then 1 else 0 := by
    split_ifs with h
    · rw [Fintype.card_subtype,
        Finset.filter_true_of_mem fun c _ => by rwa [Subsingleton.elim c default],
        Finset.card_univ, Fintype.card_unique]
    · rw [Fintype.card_subtype,
        Finset.filter_false_of_mem fun c _ => by rwa [Subsingleton.elim c default],
        Finset.card_empty]
  have hneg : Fintype.card {c : D.Component // f c < 0} = if f default < 0 then 1 else 0 := by
    split_ifs with h
    · rw [Fintype.card_subtype,
        Finset.filter_true_of_mem fun c _ => by rwa [Subsingleton.elim c default],
        Finset.card_univ, Fintype.card_unique]
    · rw [Fintype.card_subtype,
        Finset.filter_false_of_mem fun c _ => by rwa [Subsingleton.elim c default],
        Finset.card_empty]
  unfold diagramInvariant
  rw [if_neg hr, hM, Matrix.posInertia_map_intCast_of_diag,
    Matrix.negInertia_map_intCast_of_diag, hpos, hneg]

/-- At level `3` the surgery formula gives the same number on two framed diagrams of one framed
knot in the 3-sphere. -/
theorem diagramInvariant_three_eq_of_isFramedDiagramOfSphere (A : Kˣ)
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {D D' : PD} {o : D.Orientation} {o' : D'.Orientation} {f : D.Component → ℤ}
    {f' : D'.Component → ℤ} (h : D.IsFramedDiagramOfSphere o f L)
    (h' : D'.IsFramedDiagramOfSphere o' f' L) :
    diagramInvariant A 3 D o f = diagramInvariant A 3 D' o' f' := by
  obtain ⟨u⟩ := h.nonempty_unique
  obtain ⟨u'⟩ := h'.nonempty_unique
  have e : (3 - 1 : ℕ) = 2 := rfl
  rw [diagramInvariant_of_unique A (by norm_num), diagramInvariant_of_unique A (by norm_num), e,
    h.apply_eq_framing, h'.apply_eq_framing,
    colouredSum_three_eq_of_isFramedDiagramOfSphere A h h']

end Formula

end WRT
