/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Reindex.EnlargeCap
import Canon.Lemmas.QuantumTrace.Reindex.EnlargeHomotopy
import Canon.Lemmas.QuantumTrace.Reindex.SelfGluingHomotopy

/-!
# Two more triangles and a cap

Let `lam` and `lam'` be face-homotopic ideal triangulations of a surface.  A triangle is glued
to a common boundary edge, then a second triangle to another common boundary edge, and the
sides `1` of the two new triangles are glued to each other.  This file shows that the two
triangulations of the resulting surface, by the faces of `lam` and by the faces of `lam'`
(`Surface.IdealTriangulation.shrinkGlued`, `Surface.IdealTriangulation.capGlued`), are again
face-homotopic.

## Main statements

* `Surface.IdealTriangulation.isBoundaryEdge_addTriangle_inl`,
  `Surface.IdealTriangulation.isBoundaryEdge_addTriangle_inr`: the boundary edges of a surface
  with one more triangle.
* `Surface.IdealTriangulation.isSidePoint_enlarge_none_one`,
  `Surface.IdealTriangulation.isSidePoint_enlarge_some_iff`: the two triangulations of the
  enlarged surfaces parametrise the sides `1` of the new triangles in the same way.
* `Surface.IdealTriangulation.isFaceHomotopic_capGlued`: a homotopy that follows the faces and
  fixes the points of two boundary edges descends to the surface with these edges glued.
* `Surface.IdealTriangulation.isFaceHomotopic_capGlued_enlarge_enlarge`: the two triangulations
  of the surface with two more triangles and a cap are face-homotopic;
  `Surface.IdealTriangulation.exists_isFaceHomotopic_capGlued_enlarge_enlarge`: the same, with
  the conditions on the two glued sides proved.
-/

open Set Topology

universe u v t v' t'

noncomputable section

namespace Surface

namespace IdealTriangulation

/-! ### Boundary edges of the surface with one more triangle -/

section Boundary

variable {S : Type u} [TopologicalSpace S] {F : Type v} {E : Type t}
  {lam : IdealTriangulation S F E} [Small.{u} F] {e : E}

/-- A boundary edge of a triangulation, other than the edge to which the triangle is glued, is
a boundary edge of the surface with one more triangle. -/
theorem isBoundaryEdge_addTriangle_inl (he : lam.IsBoundaryEdge e) {a : E}
    (ha : lam.IsBoundaryEdge a) (hae : a ≠ e) :
    (addTriangle e he).IsBoundaryEdge (Sum.inl a) := by
  obtain ⟨p, hp, huniq⟩ := ha
  have hp' : lam.side p.1 p.2 = a := hp
  refine ⟨(some p.1, p.2), ?_, ?_⟩
  · change (addTriangle e he).side (some p.1) p.2 = Sum.inl a
    rw [addTriangle_side_some, hp']
  · rintro ⟨f, k⟩ hq
    have hq' : (addTriangle e he).side f k = Sum.inl a := hq
    cases f with
    | none =>
      exfalso
      have h : newTriangleSide e k = Sum.inl a := hq'
      fin_cases k <;> simp [newTriangleSide] at h
      exact hae h.symm
    | some f =>
      rw [addTriangle_side_some] at hq'
      have h := huniq (f, k) (Sum.inl_injective hq')
      rw [← h]

/-- The two free sides of the new triangle are boundary edges of the surface with one more
triangle. -/
theorem isBoundaryEdge_addTriangle_inr (he : lam.IsBoundaryEdge e) (b : Bool) :
    (addTriangle e he).IsBoundaryEdge (Sum.inr b) := by
  refine ⟨(none, if b then 1 else 2), ?_, ?_⟩
  · change newTriangleSide e (if b then 1 else 2) = Sum.inr b
    cases b <;> simp [newTriangleSide]
  · rintro ⟨f, k⟩ hq
    have hq' : (addTriangle e he).side f k = Sum.inr b := hq
    cases f with
    | none =>
      have h : newTriangleSide e k = Sum.inr b := hq'
      have hk : k = if b then 1 else 2 := by
        fin_cases k <;> cases b <;> simp [newTriangleSide] at h ⊢
      rw [hk]
    | some f =>
      rw [addTriangle_side_some] at hq'
      exact absurd hq' Sum.inl_ne_inr

/-- The side `1` of the new triangle is a boundary edge of the surface with one more
triangle. -/
theorem isBoundaryEdge_addTriangle_side_none_one (he : lam.IsBoundaryEdge e) :
    (addTriangle e he).IsBoundaryEdge ((addTriangle e he).side none 1) :=
  isBoundaryEdge_addTriangle_inr he true

/-- A boundary side of a given face, other than the edge to which the triangle is glued, is a
boundary edge of the surface with one more triangle. -/
theorem isBoundaryEdge_addTriangle_side_some (he : lam.IsBoundaryEdge e) {f : F} {k : Fin 3}
    (ha : lam.IsBoundaryEdge (lam.side f k)) (hne : lam.side f k ≠ e) :
    (addTriangle e he).IsBoundaryEdge ((addTriangle e he).side (some f) k) := by
  rw [addTriangle_side_some]
  exact isBoundaryEdge_addTriangle_inl he ha hne

/-- A side of a given face and the side `1` of the new triangle carry different labels. -/
theorem addTriangle_side_some_ne_side_none_one (he : lam.IsBoundaryEdge e) (f : F)
    (k : Fin 3) : (addTriangle e he).side (some f) k ≠ (addTriangle e he).side none 1 := by
  rw [addTriangle_side_some]
  exact Sum.inl_ne_inr

/-- A point of the surface with one more triangle lies on a side of a given face exactly when
it is the image of a point of the surface on that side, at the same parameter. -/
theorem isSidePoint_addTriangle_some (he : lam.IsBoundaryEdge e) (f : F) (k : Fin 3) (τ : ℝ)
    (z : IdealRealization (lam.addTriangleSide e)) :
    (addTriangle e he).IsSidePoint (some f) k τ z ↔
      ∃ s, lam.IsSidePoint f k τ s ∧ lam.addTriangleMap e s = z := by
  have hfm : ∀ x : idealTriangle, (addTriangle e he).faceMap (some f) x =
      lam.addTriangleMap e (lam.faceMap f x) := fun x => by
    rw [addTriangleMap_faceMap]
    rfl
  constructor
  · rintro ⟨x, hx, hτ, rfl⟩
    exact ⟨lam.faceMap f x, ⟨x, hx, hτ, rfl⟩, (hfm x).symm⟩
  · rintro ⟨s, ⟨x, hx, hτ, rfl⟩, rfl⟩
    exact ⟨x, hx, hτ, hfm x⟩

end Boundary

/-! ### The enlarged second triangulation -/

section Enlarge

variable {S : Type u} [TopologicalSpace S] {F : Type v} {E : Type t} {F' : Type v'}
  {E' : Type t'} {lam : IdealTriangulation S F E} {lam' : IdealTriangulation S F' E'}
  {f₀ : F} {k₀ : Fin 3} {f₀' : F'} {k₀' : Fin 3} {β : idealTriangle ≃ₜ idealTriangle}
  [Small.{u} F] [Small.{u} F']
  (hb : lam.IsBoundaryEdge (lam.side f₀ k₀)) (hb' : lam'.IsBoundaryEdge (lam'.side f₀' k₀'))
  (hβ : IsSideMatch lam lam' f₀ k₀ f₀' k₀' β)

/-- The side `1` of the new triangle is a boundary edge of the enlarged second
triangulation. -/
theorem isBoundaryEdge_enlarge_side_none_one :
    (enlarge lam lam' β hb hb' hβ).IsBoundaryEdge ((enlarge lam lam' β hb hb' hβ).side none 1) :=
  isBoundaryEdge_addTriangle_inr hb' true

/-- A boundary side of a face of the second triangulation, other than the common edge, is a
boundary edge of the enlarged second triangulation. -/
theorem isBoundaryEdge_enlarge_side_some {f' : F'} {k : Fin 3}
    (ha : lam'.IsBoundaryEdge (lam'.side f' k)) (hne : lam'.side f' k ≠ lam'.side f₀' k₀') :
    (enlarge lam lam' β hb hb' hβ).IsBoundaryEdge
      ((enlarge lam lam' β hb hb' hβ).side (some f') k) :=
  isBoundaryEdge_addTriangle_side_some hb' ha hne

/-- A side of a face of the second triangulation and the side `1` of the new triangle carry
different labels in the enlarged second triangulation. -/
theorem enlarge_side_some_ne_side_none_one (f' : F') (k : Fin 3) :
    (enlarge lam lam' β hb hb' hβ).side (some f') k ≠
      (enlarge lam lam' β hb hb' hβ).side none 1 :=
  addTriangle_side_some_ne_side_none_one hb' f' k

/-- A point of the surface with one more triangle lies on a side of a face of the second
triangulation exactly when it is the image of a point of the surface on that side, at the same
parameter. -/
theorem isSidePoint_enlarge_some (f' : F') (k : Fin 3) (τ : ℝ)
    (z : IdealRealization (lam.addTriangleSide (lam.side f₀ k₀))) :
    (enlarge lam lam' β hb hb' hβ).IsSidePoint (some f') k τ z ↔
      ∃ s, lam'.IsSidePoint f' k τ s ∧ lam.addTriangleMap (lam.side f₀ k₀) s = z := by
  constructor
  · rintro ⟨x, hx, hτ, rfl⟩
    exact ⟨lam'.faceMap f' x, ⟨x, hx, hτ, rfl⟩, (enlarge_faceMap_some hb hb' hβ f' x).symm⟩
  · rintro ⟨s, ⟨x, hx, hτ, rfl⟩, rfl⟩
    exact ⟨x, hx, hτ, enlarge_faceMap_some hb hb' hβ f' x⟩

/-- **The side `1` of the new triangle has the same parametrisation in the two
triangulations**, when the change of coordinates `β` fixes the points of the two free sides. -/
theorem isSidePoint_enlarge_none_one
    (hβfix : ∀ x : idealTriangle, (x : Fin 3 → ℝ) 0 = 0 ∨ (x : Fin 3 → ℝ) 1 = 0 → β x = x)
    (τ : ℝ) (z : IdealRealization (lam.addTriangleSide (lam.side f₀ k₀))) :
    (enlarge lam lam' β hb hb' hβ).IsSidePoint none 1 τ z ↔
      (addTriangle (lam.side f₀ k₀) hb).IsSidePoint none 1 τ z := by
  constructor
  · rintro ⟨x, hx, hτ, rfl⟩
    exact ⟨x, hx, hτ, (enlarge_faceMap_none_of_fix hb hb' hβ hβfix (Or.inl hx)).symm⟩
  · rintro ⟨x, hx, hτ, rfl⟩
    exact ⟨x, hx, hτ, enlarge_faceMap_none_of_fix hb hb' hβ hβfix (Or.inl hx)⟩

/-- Two sides of the given triangulations with the same parametrisation have the same
parametrisation in the two triangulations of the surface with one more triangle. -/
theorem isSidePoint_enlarge_some_iff {f₁ : F} {k₁ : Fin 3} {f₁' : F'} {k₁' : Fin 3}
    (hp : ∀ τ s, lam'.IsSidePoint f₁' k₁' τ s ↔ lam.IsSidePoint f₁ k₁ τ s) (τ : ℝ)
    (z : IdealRealization (lam.addTriangleSide (lam.side f₀ k₀))) :
    (enlarge lam lam' β hb hb' hβ).IsSidePoint (some f₁') k₁' τ z ↔
      (addTriangle (lam.side f₀ k₀) hb).IsSidePoint (some f₁) k₁ τ z := by
  rw [isSidePoint_enlarge_some, isSidePoint_addTriangle_some]
  exact exists_congr fun s => and_congr_left fun _ => hp τ s

end Enlarge

/-! ### The class of two triangulations of a surface with two boundary arcs glued -/

section Cap

variable {X : Type u} [TopologicalSpace X] {F : Type v} {E : Type t} {F' : Type v'}
  {E' : Type t'} {T : IdealTriangulation X F E} {T' : IdealTriangulation X F' E'}
  [Small.{u} F] [Small.{u} F'] {f₁ f₂ : F} {k₁ k₂ : Fin 3} {f₁' f₂' : F'} {k₁' k₂' : Fin 3}

/-- **A face homotopy that fixes two boundary arcs descends to the surface with these arcs
glued.**  Let two boundary sides of the triangulation `T'` be the same parametrised arcs as two
boundary sides of the triangulation `T`, and let `H` be a homotopy of the surface from the
identity which keeps the other boundary edges of `T`, fixes the points of these two arcs, and
ends at a map carrying every face `f` of `T` into the face `τ f` of `T'`, the side `k` into the
side `k + r f`.  Then the two triangulations of the surface with the two arcs glued, by the
faces of `T` and by the faces of `T'`, are face-homotopic, for the same `τ` and `r`. -/
theorem isFaceHomotopic_capGlued (hne : T.side f₁ k₁ ≠ T.side f₂ k₂)
    (hne' : T'.side f₁' k₁' ≠ T'.side f₂' k₂') (h₁ : T.IsBoundaryEdge (T.side f₁ k₁))
    (h₂ : T.IsBoundaryEdge (T.side f₂ k₂)) (h₁' : T'.IsBoundaryEdge (T'.side f₁' k₁'))
    (h₂' : T'.IsBoundaryEdge (T'.side f₂' k₂'))
    (hp₁ : ∀ τ s, T'.IsSidePoint f₁' k₁' τ s ↔ T.IsSidePoint f₁ k₁ τ s)
    (hp₂ : ∀ τ s, T'.IsSidePoint f₂' k₂' τ s ↔ T.IsSidePoint f₂ k₂ τ s)
    {τ : F → F'} {r : F → Fin 3} (H : C(unitInterval × X, X)) (h0 : ∀ x, H (0, x) = x)
    (hbd : ∀ (t : unitInterval) (a : E), T.IsBoundaryEdge a → a ≠ T.side f₁ k₁ →
      a ≠ T.side f₂ k₂ → MapsTo (fun x => H (t, x)) (T.edgeSet a) (T.edgeSet a))
    (hfix : ∀ (t : unitInterval),
      ∀ x ∈ T.edgeSet (T.side f₁ k₁) ∪ T.edgeSet (T.side f₂ k₂), H (t, x) = x)
    (hface : ∀ f, ∃ ψ : idealTriangle → idealTriangle, Continuous ψ ∧
      (∀ x, H (1, T.faceMap f x) = T'.faceMap (τ f) (ψ x)) ∧
      ∀ (k : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) k = 0 →
        ((ψ x : idealTriangle) : Fin 3 → ℝ) (k + r f) = 0) :
    (T.shrinkGlued hne h₁ h₂).IsFaceHomotopic
      (capGlued T T' hne hne' h₁ h₂ h₁' h₂' hp₁ hp₂) τ r :=
  (T.shrinkGluedSelfGluing hne h₁ h₂).isFaceHomotopic_of_fixed
    (capGluedSelfGluing T T' hne hne' h₁ h₂ h₁' h₂' hp₁ hp₂) rfl (fun _ => rfl) (fun _ => rfl)
    H h0 hbd hfix hface

end Cap

/-! ### One more triangle, and a cap on its side `1` -/

section EnlargeCap

variable {S : Type u} [TopologicalSpace S] {F : Type v} {E : Type t} {F' : Type v'}
  {E' : Type t'} {lam : IdealTriangulation S F E} {lam' : IdealTriangulation S F' E'}
  {f₀ : F} {k₀ : Fin 3} {f₀' : F'} {k₀' : Fin 3} {β : idealTriangle ≃ₜ idealTriangle}
  [Small.{u} F] [Small.{u} F'] [Small.{u} (Option F)] [Small.{u} (Option F')]
  {f₁ : F} {k₁ : Fin 3} {f₁' : F'} {k₁' : Fin 3}

/-- **A face homotopy that fixes a boundary arc, after one more triangle and a cap.**  Let `H`
be a homotopy of the surface from the identity which keeps the boundary edges of the
triangulation `lam`, fixes the points of the side `(f₁, k₁)`, and ends at a map following the
faces of `lam'`.  Glue a triangle to a common boundary edge of `lam` and `lam'`, and then glue
the side `1` of the new triangle to the side `(f₁, k₁)`, which `lam'` parametrises in the same
way as its side `(f₁', k₁')`.  The two triangulations of the resulting surface, by the faces of
`lam` and the new triangle and by the faces of `lam'` and the re-parametrised new triangle, are
face-homotopic. -/
theorem isFaceHomotopic_capGlued_enlarge (hb : lam.IsBoundaryEdge (lam.side f₀ k₀))
    (hb' : lam'.IsBoundaryEdge (lam'.side f₀' k₀'))
    (hβ : IsSideMatch lam lam' f₀ k₀ f₀' k₀' β)
    (hβside : ∀ (i : Fin 3) (x : idealTriangle),
      (x : Fin 3 → ℝ) i = 0 ↔ ((β x : idealTriangle) : Fin 3 → ℝ) i = 0)
    (hne : (addTriangle (lam.side f₀ k₀) hb).side (some f₁) k₁ ≠
      (addTriangle (lam.side f₀ k₀) hb).side none 1)
    (hne' : (enlarge lam lam' β hb hb' hβ).side (some f₁') k₁' ≠
      (enlarge lam lam' β hb hb' hβ).side none 1)
    (h₁ : (addTriangle (lam.side f₀ k₀) hb).IsBoundaryEdge
      ((addTriangle (lam.side f₀ k₀) hb).side (some f₁) k₁))
    (h₂ : (addTriangle (lam.side f₀ k₀) hb).IsBoundaryEdge
      ((addTriangle (lam.side f₀ k₀) hb).side none 1))
    (h₁' : (enlarge lam lam' β hb hb' hβ).IsBoundaryEdge
      ((enlarge lam lam' β hb hb' hβ).side (some f₁') k₁'))
    (h₂' : (enlarge lam lam' β hb hb' hβ).IsBoundaryEdge
      ((enlarge lam lam' β hb hb' hβ).side none 1))
    (hp₁ : ∀ τ s, (enlarge lam lam' β hb hb' hβ).IsSidePoint (some f₁') k₁' τ s ↔
      (addTriangle (lam.side f₀ k₀) hb).IsSidePoint (some f₁) k₁ τ s)
    (hp₂ : ∀ τ s, (enlarge lam lam' β hb hb' hβ).IsSidePoint none 1 τ s ↔
      (addTriangle (lam.side f₀ k₀) hb).IsSidePoint none 1 τ s)
    {τ : F → F'} {r : F → Fin 3} (H : C(unitInterval × S, S)) (h0 : ∀ x, H (0, x) = x)
    (hbd : ∀ (t : unitInterval) (a : E), lam.IsBoundaryEdge a →
      MapsTo (fun x => H (t, x)) (lam.edgeSet a) (lam.edgeSet a))
    (hfix : ∀ (t : unitInterval), ∀ x ∈ lam.edgeSet (lam.side f₁ k₁), H (t, x) = x)
    (hface : ∀ f, ∃ ψ : idealTriangle → idealTriangle, Continuous ψ ∧
      (∀ x, H (1, lam.faceMap f x) = lam'.faceMap (τ f) (ψ x)) ∧
      ∀ (k : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) k = 0 →
        ((ψ x : idealTriangle) : Fin 3 → ℝ) (k + r f) = 0) :
    ((addTriangle (lam.side f₀ k₀) hb).shrinkGlued hne h₁ h₂).IsFaceHomotopic
      (capGlued (addTriangle (lam.side f₀ k₀) hb) (enlarge lam lam' β hb hb' hβ) hne hne' h₁ h₂
        h₁' h₂' hp₁ hp₂) (Option.map τ) fun f => f.elim 0 r := by
  obtain ⟨H', h0', hι, hnew, hbd', hface'⟩ :=
    exists_homotopy_enlarge hb hb' hβ hβside H h0 hbd hface
  refine isFaceHomotopic_capGlued hne hne' h₁ h₂ h₁' h₂' hp₁ hp₂ H' h0'
    (fun t a ha _ _ => hbd' t a ha) (fun t x hx => ?_) hface'
  rcases hx with ⟨f, k, z, hside, hz, rfl⟩ | ⟨f, k, z, hside, hz, rfl⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h₁.unique (y₁ := (f, k)) (y₂ := (some f₁, k₁)) hside rfl)
    have hfm : (addTriangle (lam.side f₀ k₀) hb).faceMap (some f₁) z =
        lam.addTriangleMap (lam.side f₀ k₀) (lam.faceMap f₁ z) := by
      rw [addTriangleMap_faceMap]
      rfl
    rw [hfm, hι, hfix t _ ⟨f₁, _, z, rfl, hz, rfl⟩]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h₂.unique (y₁ := (f, k)) (y₂ := (none, 1)) hside rfl)
    exact hnew t z (Or.inl hz)

end EnlargeCap

/-! ### Two more triangles and a cap -/

section TwoTriangles

variable {S : Type u} [TopologicalSpace S] {F : Type v} {E : Type t} {F' : Type v'}
  {E' : Type t'} {lam : IdealTriangulation S F E} {lam' : IdealTriangulation S F' E'}
  {f₁ : F} {k₁ : Fin 3} {f₁' : F'} {k₁' : Fin 3} {β₁ β₂ : idealTriangle ≃ₜ idealTriangle}
  [Small.{u} F] [Small.{u} F'] [Small.{u} (Option F)] [Small.{u} (Option F')]
  [Small.{u} (Option (Option F))] [Small.{u} (Option (Option F'))]
  {g₂ : Option F} {l₂ : Fin 3} {g₂' : Option F'} {l₂' : Fin 3}

/-- **Two more triangles and a cap.**  Let `lam` and `lam'` be face-homotopic triangulations of
a surface.  Glue a triangle to a common boundary edge, matched by `β₁`; glue a second triangle
to a common boundary edge of the two enlarged triangulations, matched by `β₂`; then glue the
sides `1` of the two new triangles to each other, which the two triangulations of the surface
with two more triangles parametrise in the same way.  The two triangulations of the resulting
surface, by the faces of `lam` and by the faces of `lam'` with the two new triangles, are
face-homotopic, the new triangles corresponding to themselves without rotation. -/
theorem isFaceHomotopic_capGlued_enlarge_enlarge {τ : F → F'} {r : F → Fin 3}
    (h : lam.IsFaceHomotopic lam' τ r) (hb₁ : lam.IsBoundaryEdge (lam.side f₁ k₁))
    (hb₁' : lam'.IsBoundaryEdge (lam'.side f₁' k₁'))
    (hβ₁ : IsSideMatch lam lam' f₁ k₁ f₁' k₁' β₁)
    (hβ₁side : ∀ (i : Fin 3) (x : idealTriangle),
      (x : Fin 3 → ℝ) i = 0 ↔ ((β₁ x : idealTriangle) : Fin 3 → ℝ) i = 0)
    (hb₂ : (addTriangle (lam.side f₁ k₁) hb₁).IsBoundaryEdge
      ((addTriangle (lam.side f₁ k₁) hb₁).side g₂ l₂))
    (hb₂' : (enlarge lam lam' β₁ hb₁ hb₁' hβ₁).IsBoundaryEdge
      ((enlarge lam lam' β₁ hb₁ hb₁' hβ₁).side g₂' l₂'))
    (hβ₂ : IsSideMatch (addTriangle (lam.side f₁ k₁) hb₁) (enlarge lam lam' β₁ hb₁ hb₁' hβ₁)
      g₂ l₂ g₂' l₂' β₂)
    (hβ₂side : ∀ (i : Fin 3) (x : idealTriangle),
      (x : Fin 3 → ℝ) i = 0 ↔ ((β₂ x : idealTriangle) : Fin 3 → ℝ) i = 0)
    (hne : (addTriangle ((addTriangle (lam.side f₁ k₁) hb₁).side g₂ l₂) hb₂).side (some none) 1 ≠
      (addTriangle ((addTriangle (lam.side f₁ k₁) hb₁).side g₂ l₂) hb₂).side none 1)
    (hne' : (enlarge (addTriangle (lam.side f₁ k₁) hb₁) (enlarge lam lam' β₁ hb₁ hb₁' hβ₁) β₂
        hb₂ hb₂' hβ₂).side (some none) 1 ≠
      (enlarge (addTriangle (lam.side f₁ k₁) hb₁) (enlarge lam lam' β₁ hb₁ hb₁' hβ₁) β₂
        hb₂ hb₂' hβ₂).side none 1)
    (h₁ : (addTriangle ((addTriangle (lam.side f₁ k₁) hb₁).side g₂ l₂) hb₂).IsBoundaryEdge
      ((addTriangle ((addTriangle (lam.side f₁ k₁) hb₁).side g₂ l₂) hb₂).side (some none) 1))
    (h₂ : (addTriangle ((addTriangle (lam.side f₁ k₁) hb₁).side g₂ l₂) hb₂).IsBoundaryEdge
      ((addTriangle ((addTriangle (lam.side f₁ k₁) hb₁).side g₂ l₂) hb₂).side none 1))
    (h₁' : (enlarge (addTriangle (lam.side f₁ k₁) hb₁) (enlarge lam lam' β₁ hb₁ hb₁' hβ₁) β₂
        hb₂ hb₂' hβ₂).IsBoundaryEdge
      ((enlarge (addTriangle (lam.side f₁ k₁) hb₁) (enlarge lam lam' β₁ hb₁ hb₁' hβ₁) β₂
        hb₂ hb₂' hβ₂).side (some none) 1))
    (h₂' : (enlarge (addTriangle (lam.side f₁ k₁) hb₁) (enlarge lam lam' β₁ hb₁ hb₁' hβ₁) β₂
        hb₂ hb₂' hβ₂).IsBoundaryEdge
      ((enlarge (addTriangle (lam.side f₁ k₁) hb₁) (enlarge lam lam' β₁ hb₁ hb₁' hβ₁) β₂
        hb₂ hb₂' hβ₂).side none 1))
    (hp₁ : ∀ τ s, (enlarge (addTriangle (lam.side f₁ k₁) hb₁)
        (enlarge lam lam' β₁ hb₁ hb₁' hβ₁) β₂ hb₂ hb₂' hβ₂).IsSidePoint (some none) 1 τ s ↔
      (addTriangle ((addTriangle (lam.side f₁ k₁) hb₁).side g₂ l₂) hb₂).IsSidePoint
        (some none) 1 τ s)
    (hp₂ : ∀ τ s, (enlarge (addTriangle (lam.side f₁ k₁) hb₁)
        (enlarge lam lam' β₁ hb₁ hb₁' hβ₁) β₂ hb₂ hb₂' hβ₂).IsSidePoint none 1 τ s ↔
      (addTriangle ((addTriangle (lam.side f₁ k₁) hb₁).side g₂ l₂) hb₂).IsSidePoint none 1 τ s) :
    ((addTriangle ((addTriangle (lam.side f₁ k₁) hb₁).side g₂ l₂) hb₂).shrinkGlued hne h₁
        h₂).IsFaceHomotopic
      (capGlued (addTriangle ((addTriangle (lam.side f₁ k₁) hb₁).side g₂ l₂) hb₂)
        (enlarge (addTriangle (lam.side f₁ k₁) hb₁) (enlarge lam lam' β₁ hb₁ hb₁' hβ₁) β₂
          hb₂ hb₂' hβ₂) hne hne' h₁ h₂ h₁' h₂' hp₁ hp₂)
      (Option.map (Option.map τ)) fun f => f.elim 0 fun f => f.elim 0 r := by
  obtain ⟨H, h0, hbd, hface⟩ := h
  obtain ⟨H', h0', -, hnew, hbd', hface'⟩ :=
    exists_homotopy_enlarge hb₁ hb₁' hβ₁ hβ₁side H h0 hbd hface
  refine isFaceHomotopic_capGlued_enlarge hb₂ hb₂' hβ₂ hβ₂side hne hne' h₁ h₂ h₁' h₂' hp₁ hp₂
    H' h0' hbd' (fun t x hx => ?_) hface'
  obtain ⟨f, k, z, hside, hz, rfl⟩ := hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((isBoundaryEdge_addTriangle_side_none_one hb₁).unique
    (y₁ := (f, k)) (y₂ := (none, 1)) hside rfl)
  exact hnew t z (Or.inl hz)

/-- **Two more triangles and a cap: all the conditions hold.**  In the situation of
`Surface.IdealTriangulation.isFaceHomotopic_capGlued_enlarge_enlarge`, let the changes of
coordinates `β₁` and `β₂` fix the points of the two free sides of the triangle, and let the
second triangle be glued to an edge other than the side `1` of the first new triangle.  Then
the sides `1` of the two new triangles are different boundary edges of the two triangulations
of the surface with two more triangles, which parametrise them in the same way, and the two
triangulations of the surface with these two sides glued are face-homotopic. -/
theorem exists_isFaceHomotopic_capGlued_enlarge_enlarge {τ : F → F'} {r : F → Fin 3}
    (h : lam.IsFaceHomotopic lam' τ r) (hb₁ : lam.IsBoundaryEdge (lam.side f₁ k₁))
    (hb₁' : lam'.IsBoundaryEdge (lam'.side f₁' k₁'))
    (hβ₁ : IsSideMatch lam lam' f₁ k₁ f₁' k₁' β₁)
    (hβ₁side : ∀ (i : Fin 3) (x : idealTriangle),
      (x : Fin 3 → ℝ) i = 0 ↔ ((β₁ x : idealTriangle) : Fin 3 → ℝ) i = 0)
    (hβ₁fix : ∀ x : idealTriangle, (x : Fin 3 → ℝ) 0 = 0 ∨ (x : Fin 3 → ℝ) 1 = 0 → β₁ x = x)
    (hb₂ : (addTriangle (lam.side f₁ k₁) hb₁).IsBoundaryEdge
      ((addTriangle (lam.side f₁ k₁) hb₁).side g₂ l₂))
    (hb₂' : (enlarge lam lam' β₁ hb₁ hb₁' hβ₁).IsBoundaryEdge
      ((enlarge lam lam' β₁ hb₁ hb₁' hβ₁).side g₂' l₂'))
    (hβ₂ : IsSideMatch (addTriangle (lam.side f₁ k₁) hb₁) (enlarge lam lam' β₁ hb₁ hb₁' hβ₁)
      g₂ l₂ g₂' l₂' β₂)
    (hβ₂side : ∀ (i : Fin 3) (x : idealTriangle),
      (x : Fin 3 → ℝ) i = 0 ↔ ((β₂ x : idealTriangle) : Fin 3 → ℝ) i = 0)
    (hβ₂fix : ∀ x : idealTriangle, (x : Fin 3 → ℝ) 0 = 0 ∨ (x : Fin 3 → ℝ) 1 = 0 → β₂ x = x)
    (hsecond : (addTriangle (lam.side f₁ k₁) hb₁).side none 1 ≠
      (addTriangle (lam.side f₁ k₁) hb₁).side g₂ l₂)
    (hsecond' : (enlarge lam lam' β₁ hb₁ hb₁' hβ₁).side none 1 ≠
      (enlarge lam lam' β₁ hb₁ hb₁' hβ₁).side g₂' l₂') :
    ∃ (hne : (addTriangle ((addTriangle (lam.side f₁ k₁) hb₁).side g₂ l₂) hb₂).side
          (some none) 1 ≠
        (addTriangle ((addTriangle (lam.side f₁ k₁) hb₁).side g₂ l₂) hb₂).side none 1)
      (hne' : (enlarge (addTriangle (lam.side f₁ k₁) hb₁) (enlarge lam lam' β₁ hb₁ hb₁' hβ₁) β₂
          hb₂ hb₂' hβ₂).side (some none) 1 ≠
        (enlarge (addTriangle (lam.side f₁ k₁) hb₁) (enlarge lam lam' β₁ hb₁ hb₁' hβ₁) β₂
          hb₂ hb₂' hβ₂).side none 1)
      (h₁ : (addTriangle ((addTriangle (lam.side f₁ k₁) hb₁).side g₂ l₂) hb₂).IsBoundaryEdge
        ((addTriangle ((addTriangle (lam.side f₁ k₁) hb₁).side g₂ l₂) hb₂).side (some none) 1))
      (h₂ : (addTriangle ((addTriangle (lam.side f₁ k₁) hb₁).side g₂ l₂) hb₂).IsBoundaryEdge
        ((addTriangle ((addTriangle (lam.side f₁ k₁) hb₁).side g₂ l₂) hb₂).side none 1))
      (h₁' : (enlarge (addTriangle (lam.side f₁ k₁) hb₁) (enlarge lam lam' β₁ hb₁ hb₁' hβ₁) β₂
          hb₂ hb₂' hβ₂).IsBoundaryEdge
        ((enlarge (addTriangle (lam.side f₁ k₁) hb₁) (enlarge lam lam' β₁ hb₁ hb₁' hβ₁) β₂
          hb₂ hb₂' hβ₂).side (some none) 1))
      (h₂' : (enlarge (addTriangle (lam.side f₁ k₁) hb₁) (enlarge lam lam' β₁ hb₁ hb₁' hβ₁) β₂
          hb₂ hb₂' hβ₂).IsBoundaryEdge
        ((enlarge (addTriangle (lam.side f₁ k₁) hb₁) (enlarge lam lam' β₁ hb₁ hb₁' hβ₁) β₂
          hb₂ hb₂' hβ₂).side none 1))
      (hp₁ : ∀ τ s, (enlarge (addTriangle (lam.side f₁ k₁) hb₁)
          (enlarge lam lam' β₁ hb₁ hb₁' hβ₁) β₂ hb₂ hb₂' hβ₂).IsSidePoint (some none) 1 τ s ↔
        (addTriangle ((addTriangle (lam.side f₁ k₁) hb₁).side g₂ l₂) hb₂).IsSidePoint
          (some none) 1 τ s)
      (hp₂ : ∀ τ s, (enlarge (addTriangle (lam.side f₁ k₁) hb₁)
          (enlarge lam lam' β₁ hb₁ hb₁' hβ₁) β₂ hb₂ hb₂' hβ₂).IsSidePoint none 1 τ s ↔
        (addTriangle ((addTriangle (lam.side f₁ k₁) hb₁).side g₂ l₂) hb₂).IsSidePoint
          none 1 τ s),
      ((addTriangle ((addTriangle (lam.side f₁ k₁) hb₁).side g₂ l₂) hb₂).shrinkGlued hne h₁
          h₂).IsFaceHomotopic
        (capGlued (addTriangle ((addTriangle (lam.side f₁ k₁) hb₁).side g₂ l₂) hb₂)
          (enlarge (addTriangle (lam.side f₁ k₁) hb₁) (enlarge lam lam' β₁ hb₁ hb₁' hβ₁) β₂
            hb₂ hb₂' hβ₂) hne hne' h₁ h₂ h₁' h₂' hp₁ hp₂)
        (Option.map (Option.map τ)) fun f => f.elim 0 fun f => f.elim 0 r :=
  ⟨addTriangle_side_some_ne_side_none_one hb₂ none 1,
    enlarge_side_some_ne_side_none_one hb₂ hb₂' hβ₂ none 1,
    isBoundaryEdge_addTriangle_side_some hb₂ (isBoundaryEdge_addTriangle_side_none_one hb₁)
      hsecond,
    isBoundaryEdge_addTriangle_side_none_one hb₂,
    isBoundaryEdge_enlarge_side_some hb₂ hb₂' hβ₂
      (isBoundaryEdge_enlarge_side_none_one hb₁ hb₁' hβ₁) hsecond',
    isBoundaryEdge_enlarge_side_none_one hb₂ hb₂' hβ₂,
    isSidePoint_enlarge_some_iff hb₂ hb₂' hβ₂
      (isSidePoint_enlarge_none_one hb₁ hb₁' hβ₁ hβ₁fix),
    isSidePoint_enlarge_none_one hb₂ hb₂' hβ₂ hβ₂fix,
    isFaceHomotopic_capGlued_enlarge_enlarge h hb₁ hb₁' hβ₁ hβ₁side hb₂ hb₂' hβ₂ hβ₂side _ _ _ _
      _ _ _ _⟩

end TwoTriangles

end IdealTriangulation

end Surface
