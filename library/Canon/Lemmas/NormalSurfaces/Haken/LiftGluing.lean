/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Haken.ExactSurface
import Canon.Lemmas.NormalSurfaces.Haken.Normalise
import Canon.Lemmas.NormalSurface.Gluing.CellFlags

/-!
# The lifted gluing

Translations of the face slots with values in a group glue copies of the tetrahedra, one for each
element of the group.  Coordinates of the gluing lift to coordinates of the copies, whose flags
are the pairs of a flag and an element, so a developing surface lifts to an exact one.

* `NormalSurfaces.Haken.liftGluing`: the gluing of the copies.
* `NormalSurfaces.Haken.hasNoReversedEdge_liftGluing`: it has no reversed edge either.
* `NormalSurfaces.Haken.liftCoordinates`, `NormalSurfaces.Haken.liftFlag`: lifted coordinates and
  flags.
* `NormalSurfaces.Haken.isExactSurface_lift`: the lift of a developing surface is exact.
-/

open Equiv NormalSurface TetrahedralGluing

namespace NormalSurfaces

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}

/-- Translations that come from positions of the edges cancel on the two sides of a face. -/
theorem IsEdgePlaced.mul_partner (hκ : IsEdgePlaced g κ) (f : τ × Fin 4) :
    κ f * κ (g.partner f) = 1 := by
  obtain ⟨U, -, hU⟩ := hκ
  have key : ∀ a : Fin 4, ∃ x y : Fin 4, x ≠ y ∧ a ≠ x ∧ a ≠ y := by decide
  obtain ⟨x, y, hxy, hx, hy⟩ := key f.2
  have hne : ∀ z, f.2 ≠ z → (g.partner f).2 ≠ g.vertexMap f z := fun z hz =>
    g.vertexMap_self f ▸ (g.vertexMap f).injective.ne hz
  rw [hU f x y hxy hx hy,
    hU (g.partner f) _ _ ((g.vertexMap f).injective.ne hxy) (hne x hx) (hne y hy),
    g.partner_partner, g.vertexMap_partner]
  simp [mul_assoc]

namespace Haken

variable (hκ : ∀ f, κ f * κ (g.partner f) = 1)

variable (g κ) in
/-- Copies of the tetrahedra, one for each element, glued with the translations of the faces. -/
def liftGluing (hκ : ∀ f, κ f * κ (g.partner f) = 1) : TetrahedralGluing (τ × G) where
  partner F := (((g.partner (F.1.1, F.2)).1, F.1.2 * κ (F.1.1, F.2)),
    (g.partner (F.1.1, F.2)).2)
  vertexMap F := g.vertexMap (F.1.1, F.2)
  partner_partner F := by
    obtain ⟨⟨t, h⟩, a⟩ := F
    simp [g.partner_partner, mul_assoc, hκ]
  partner_ne F h := g.partner_ne (F.1.1, F.2)
    (Prod.ext (congrArg (fun G => G.1.1) h) (congrArg (fun G => G.2) h))
  vertexMap_self F := g.vertexMap_self (F.1.1, F.2)
  vertexMap_partner F := g.vertexMap_partner (F.1.1, F.2)

/-- The partner in the lift. -/
theorem liftGluing_partner (t : τ) (h : G) (a : Fin 4) :
    (liftGluing g κ hκ).partner ((t, h), a) =
      (((g.partner (t, a)).1, h * κ (t, a)), (g.partner (t, a)).2) :=
  rfl

/-- The classes of end pairs of the lift lie over those of the gluing. -/
theorem endPair_fst_of_lift {p q : (τ × G) × Fin 4 × Fin 4}
    (h : (liftGluing g κ hκ).endPair p = (liftGluing g κ hκ).endPair q) :
    g.endPair (p.1.1, p.2) = g.endPair (q.1.1, q.2) :=
  congrArg (Quot.lift (fun p : (τ × G) × Fin 4 × Fin 4 => g.endPair (p.1.1, p.2))
    fun _ _ ⟨a, ha, hb, h⟩ => h ▸ Quot.sound ⟨a, ha, hb, rfl⟩) h

/-- The lift of a gluing without reversed edge has none. -/
theorem hasNoReversedEdge_liftGluing (hrev : g.HasNoReversedEdge) :
    (liftGluing g κ hκ).HasNoReversedEdge :=
  fun T i j hij e => hrev T.1 i j hij (endPair_fst_of_lift hκ e)

/-- Coordinates on all copies. -/
def liftCoordinates (G : Type) (x : τ × Fin 10 → ℕ) : (τ × G) × Fin 10 → ℕ :=
  fun p => x (p.1.1, p.2)

variable {x : τ × Fin 10 → ℕ}

/-- Lifted coordinates match in the lift. -/
theorem lift_matching (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))
    (F : (τ × G) × Fin 4) (b : Fin 4) :
    arcSum (liftCoordinates G x) F b = arcSum (liftCoordinates G x)
      ((liftGluing g κ hκ).partner F) ((liftGluing g κ hκ).vertexMap F b) :=
  hx (F.1.1, F.2) b

/-- A flag in one copy. -/
def liftFlag (φ : CellFlag x) (h : G) : CellFlag (liftCoordinates G x) :=
  ⟨(φ.tetrahedron, h), φ.face, φ.corner, φ.far, φ.index, φ.face_ne_corner, φ.face_ne_far,
    φ.corner_ne_far, φ.index_lt⟩

omit [Group G] in
/-- Every flag of the lift is a flag in one copy. -/
theorem exists_liftFlag (ψ : CellFlag (liftCoordinates G x)) :
    ∃ (φ : CellFlag x) (h : G), ψ = liftFlag φ h :=
  ⟨⟨ψ.tetrahedron.1, ψ.face, ψ.corner, ψ.far, ψ.index, ψ.face_ne_corner, ψ.face_ne_far,
    ψ.corner_ne_far, ψ.index_lt⟩, ψ.tetrahedron.2, rfl⟩

omit [Group G] in
/-- The end changes in one copy. -/
theorem endPerm_liftFlag (φ : CellFlag x) (h : G) :
    endPerm (liftCoordinates G x) (liftFlag φ h) = liftFlag (endPerm x φ) h :=
  rfl

omit [Group G] in
/-- An edge of a copy has the points of its edge. -/
theorem edgeCount_liftCoordinates (t : τ) (h : G) (a b : Fin 4) (hab : a ≠ b) :
    edgeCount (liftCoordinates G x) ⟨((t, h), a, b), hab⟩ = edgeCount x ⟨(t, a, b), hab⟩ :=
  rfl

omit [Group G] in
/-- The flag at a point of a copy is in that copy. -/
theorem flagAt_liftCoordinates (t : τ) (h : G) (a b : Fin 4) (hab : a ≠ b) (c : Fin 4)
    (hca : c ≠ a) (hcb : c ≠ b) (i : ℕ) (hi : i < edgeCount x ⟨(t, a, b), hab⟩) :
    flagAt (liftCoordinates G x) ⟨((t, h), a, b), hab⟩ c hca hcb i
      ((edgeCount_liftCoordinates t h a b hab).symm ▸ hi) =
      liftFlag (flagAt x ⟨(t, a, b), hab⟩ c hca hcb i hi) h := by
  by_cases hp : i < arcSum x (t, c) a
  · rw [flagAt_of_lt (x := x) ⟨(t, a, b), hab⟩ c hca hcb i hi hp]
    exact flagAt_of_lt (x := liftCoordinates G x) ⟨((t, h), a, b), hab⟩ c hca hcb i _ hp
  · obtain ⟨_, e⟩ := flagAt_of_not_lt (x := x) ⟨(t, a, b), hab⟩ c hca hcb i hi hp
    obtain ⟨_, e'⟩ := flagAt_of_not_lt (x := liftCoordinates G x) ⟨((t, h), a, b), hab⟩ c hca hcb i
      ((edgeCount_liftCoordinates t h a b hab).symm ▸ hi) hp
    rw [e, e']
    exact CellFlag.ext rfl rfl rfl rfl
      (congrArg (oppositeIndex · i) (edgeCount_liftCoordinates t h a b hab))

omit [Group G] in
/-- The face at the end changes in one copy. -/
theorem sidePerm_liftFlag (φ : CellFlag x) (h : G) :
    sidePerm (liftCoordinates G x) (liftFlag φ h) = liftFlag (sidePerm x φ) h :=
  flagAt_liftCoordinates φ.tetrahedron h φ.corner φ.far φ.corner_ne_far _ _ _ φ.index
    φ.index_lt_edgeCount

/-- The tetrahedron changes with the translation of the face. -/
theorem sheetPerm_liftFlag (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))
    (φ : CellFlag x) (h : G) :
    (liftGluing g κ hκ).sheetPerm (lift_matching hκ hx) (liftFlag φ h) =
      liftFlag (g.sheetPerm hx φ) (h * κ (φ.tetrahedron, φ.face)) :=
  rfl

/-- **The lift of a developing surface is exact.** -/
theorem isExactSurface_lift (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))
    (hD : FlagMove.Develops (endPerm x) (sidePerm x) (g.sheetPerm hx)
      fun φ => κ (φ.tetrahedron, φ.face)) :
    IsExactSurface (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
      ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)) := by
  intro H _ F hF₁ hF₂
  obtain ⟨P, hP₁, hP₂, hP⟩ := hD H (fun φ h => F (liftFlag φ h))
    (fun φ h => by rw [← sidePerm_liftFlag, hF₁]) fun φ h => by
      rw [← sheetPerm_liftFlag hκ hx, ← endPerm_liftFlag, ← endPerm_liftFlag]
      exact hF₂ (liftFlag φ h)
  let Q : CellFlag (liftCoordinates G x) → H := fun ψ =>
    P ⟨ψ.tetrahedron.1, ψ.face, ψ.corner, ψ.far, ψ.index, ψ.face_ne_corner, ψ.face_ne_far,
      ψ.corner_ne_far, ψ.index_lt⟩ ψ.tetrahedron.2
  have hQ : ∀ φ h, Q (liftFlag φ h) = P φ h := fun _ _ => rfl
  refine ⟨Q, fun ψ => ?_, fun ψ => ?_, fun ψ => ?_⟩ <;> obtain ⟨φ, h, rfl⟩ := exists_liftFlag ψ
  · rw [sidePerm_liftFlag, hQ, hQ, hP₁]
  · rw [sheetPerm_liftFlag hκ hx, hQ, hQ, hP₂]
  · rw [endPerm_liftFlag, hQ, hQ, hP]

end Haken

end NormalSurfaces
