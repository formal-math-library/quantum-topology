import Canon.Other.Proofs.Lemmas.Knot.Flyping.Realisation.Link
import Canon.Other.Proofs.Lemmas.Knot.PolygonDiagram.Linking

/-!
# Push-offs into the two surfaces of a layout

Along the route of an alternating code the white corners lie to the left where the route sets off
over a crossing and to the right where it sets off under one. A push-off that points straight down
at the upper visits and straight up at the lower ones, as both surfaces do, and level to the side
of one colour between them, makes quarter turns in one sense: forwards for white, backwards for
black.

## Main definitions

* `Canon.UnorientedDiagram.Layout.IsValid.surfaceTurn`: the quarter turns of the two push-offs.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.isQuarterTurning_surface`
* `Canon.UnorientedDiagram.Layout.IsValid.exists_isQuarterTurning_surface`
-/

noncomputable section

open Complex
open scoped RealInnerProductSpace

namespace Canon.UnorientedDiagram.Layout.IsValid

variable {D : UnorientedDiagram} {P : D.Layout} (hP : P.IsValid)
  {E : LinkDiagram} (e : Fin E.numCrossings ≃ Fin D.numCrossings) (r : Fin E.numCrossings → Bool)
  (hedge : ∀ x, slotEquiv e r (E.edge x) = D.edge (slotEquiv (D := E.toUnorientedDiagram) e r x))

/-- Whether a path sets off over its crossing. -/
def startsOver (w : Fin E.numCrossings × Bool) : Bool :=
  ((slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w)).2 : ℕ) % 2 == 1

/-- The quarter turns of the push-off into the white surface for `white = true`, else of that
into the black one: down at upper visits, up at lower ones, level towards the colour between. -/
def surfaceTurn (white : Bool) (x : (hP.routeDrawing e r hedge).Place) : ℤ :=
  if (x.2 : ℕ) = 0 then if startsOver e r x.1 then 3 else 1
  else if startsOver e r x.1 = white then 0 else 2

omit hP in
include hedge in
/-- Along an alternating code the paths set off over and under in turn. -/
theorem startsOver_visitPerm (halt : D.IsAlternating) (w : Fin E.numCrossings × Bool) :
    startsOver e r (E.visitPerm w) = !startsOver e r w := by
  have h := halt (slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w))
  rw [← hedge, ← E.visitIn_visitPerm] at h
  simp only [startsOver]
  rw [E.visitOut_eq_opposite (E.visitPerm w)]
  generalize slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w) = x at h ⊢
  generalize E.visitIn (E.visitPerm w) = z at h ⊢
  obtain ⟨c, s⟩ := x
  obtain ⟨c', t⟩ := z
  have key : ∀ (b : Bool) (s t : Fin 4), (s : ℕ) % 2 ≠ ((t + if b then 2 else 0 : Fin 4) : ℕ) % 2 →
      (((t + 2 + if b then 2 else 0 : Fin 4) : ℕ) % 2 == 1) = !((s : ℕ) % 2 == 1) := by decide
  exact key (r c') s t h

include hP in
/-- **The push-off into one surface makes quarter turns**, forwards into the white one and
backwards into the black one, for spokes that point down at upper visits, up at lower ones and
level to the side of the colour between. -/
theorem isQuarterTurning_surface (halt : D.IsAlternating) (white : Bool)
    {S : (hP.routeDrawing e r hedge).Place → EuclideanSpace ℝ (Fin 3)}
    (hvert : ∀ x, (x.2 : ℕ) = 0 → S x 0 = 0 ∧ S x 1 = 0 ∧
      if startsOver e r x.1 then S x 2 < 0 else 0 < S x 2)
    (hside : ∀ x, (x.2 : ℕ) ≠ 0 →
      ∀ y, y = x ∨ y = (hP.routeDrawing e r hedge).next.symm x →
      0 < (if startsOver e r x.1 = white then (1 : ℝ) else -1) *
        Link.planeCross ((hP.routeDrawing e r hedge).step y 0,
          (hP.routeDrawing e r hedge).step y 1) (S x 0, S x 1)) :
    (hP.routeDrawing e r hedge).IsQuarterTurning S (hP.surfaceTurn e r hedge white)
      (if white then 1 else -1) where
  sense := by cases white <;> simp
  next_eq x := by
    obtain ⟨w, a, ha⟩ := x
    have hl := (hP.routeDrawing e r hedge).two_le_length w
    by_cases hlast : a + 1 < (hP.routeDrawing e r hedge).length w
    · have hn : (hP.routeDrawing e r hedge).next ⟨w, a, ha⟩ = ⟨w, a + 1, hlast⟩ := by
        show (hP.routeDrawing e r hedge).nextFun _ = _
        rw [LinkDiagram.PathDrawing.nextFun, dif_pos hlast]
      rw [LinkDiagram.PathDrawing.turnStep, hn]
      rcases a with _ | a
      · cases white <;> cases hw : startsOver e r w <;> simp [surfaceTurn, hw, Int.ModEq]
      · simp [surfaceTurn, Int.ModEq]
    · have hn : (hP.routeDrawing e r hedge).next ⟨w, a, ha⟩ =
          (hP.routeDrawing e r hedge).atVisit (E.visitPerm w) := by
        show (hP.routeDrawing e r hedge).nextFun _ = _
        rw [LinkDiagram.PathDrawing.nextFun, dif_neg hlast]
      rw [LinkDiagram.PathDrawing.turnStep, hn]
      obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      simp only [surfaceTurn, LinkDiagram.PathDrawing.atVisit,
        startsOver_visitPerm e r hedge halt w, Nat.succ_ne_zero, if_false, if_true]
      cases white <;> cases hw : startsOver e r w <;> simp [Int.ModEq]
  odd_visit x hx := by
    by_contra h
    revert hx
    simp only [surfaceTurn, if_neg h]
    split_ifs <;> decide
  vertical x hx := by
    have h : (x.2 : ℕ) = 0 := by
      by_contra h
      revert hx
      simp only [surfaceTurn, if_neg h]
      split_ifs <;> decide
    obtain ⟨h0, h1, h2⟩ := hvert x h
    refine ⟨h0, h1, ?_⟩
    cases hw : startsOver e r x.1 <;> simp [hw] at h2 <;>
      simp [surfaceTurn, h, hw, zpow_ofNat, pow_succ] <;> linarith
  side x hx y hy := by
    have h : (x.2 : ℕ) ≠ 0 := fun h => by
      revert hx
      simp only [surfaceTurn, if_pos h]
      split_ifs <;> decide
    have := hside x h y hy
    simp only [surfaceTurn, if_neg h]
    split_ifs with hc
    · simpa [hc] using this
    · simpa [hc, zpow_ofNat] using this

include hP in
/-- Such spokes exist. -/
theorem exists_isQuarterTurning_surface (halt : D.IsAlternating) (white : Bool) :
    ∃ S, (hP.routeDrawing e r hedge).IsQuarterTurning S (hP.surfaceTurn e r hedge white)
      (if white then 1 else -1) := by
  choose a ha ha' using (hP.routeDrawing e r hedge).exists_acute_step
  let σ : (hP.routeDrawing e r hedge).Place → ℝ := fun x =>
    if startsOver e r x.1 = white then 1 else -1
  refine ⟨fun x => if (x.2 : ℕ) = 0 then
      (if startsOver e r x.1 then (-1 : ℝ) else 1) • !₂[(0 : ℝ), 0, 1]
    else σ x • !₂[-(a x 1), a x 0, 0],
    hP.isQuarterTurning_surface e r hedge halt white (fun x h => ?_) fun x h y hy => ?_⟩
  · simp [h]; cases startsOver e r x.1 <;> simp
  · have hpos : 0 < ⟪a x, (hP.routeDrawing e r hedge).step y⟫ := by
      rcases hy with hy | hy <;> rw [hy]
      exacts [ha' x, ha x]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] at hpos
    simp only [if_neg h, σ, Link.planeCross]
    split_ifs <;> simp <;> linarith

end Canon.UnorientedDiagram.Layout.IsValid
