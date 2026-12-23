/-
A homotopy which follows the faces of a second triangulation extends to the surface with one
more triangle.
-/
import Canon.Lemmas.QuantumTrace.Reindex.Enlarge
import Canon.Lemmas.QuantumTrace.Reindex.FaceIsotopic
import Canon.Lemmas.QuantumTrace.Reindex.SideHomotopy

/-!
# Face-homotopic triangulations, enlarged by one triangle

Let `lam` and `lam'` be ideal triangulations of a surface `S` with a common boundary edge, the
side `(f₀, k₀)` of `lam` and the side `(f₀', k₀')` of `lam'`, and let a triangle be glued to
that edge.  The enlarged surface is triangulated by the faces of `lam` and the new triangle
(`Surface.IdealTriangulation.addTriangle`), and by the faces of `lam'` and the new triangle
re-parametrised by a homeomorphism `β` of the ideal triangle that matches the two sides
(`Surface.IdealTriangulation.enlarge`).

A homotopy `H` of `S` which starts at the identity, keeps the boundary edges of `lam` and ends
at a map following the faces of `lam'` extends to such a homotopy of the enlarged surface, for
the two enlarged triangulations: it is `H` on `S`, and on the new triangle it is the extension
along parabolas of `Surface.IdealTriangulation.exists_homotopy_addTriangle`, which fixes the
two free sides of the new triangle point by point.  So face-homotopic triangulations stay
face-homotopic when a triangle is glued to a common boundary edge.

## Main statements

* `Surface.IdealTriangulation.exists_homotopy_enlarge`: the extended homotopy, with its values
  on `S` and on the free sides of the new triangle.
* `Surface.IdealTriangulation.IsFaceHomotopic.enlarge`: the enlarged triangulations are
  face-homotopic.
-/

open Set Topology

universe u v t v' t'

noncomputable section

namespace Surface

namespace IdealTriangulation

variable {S : Type u} [TopologicalSpace S] {F : Type v} {E : Type t} {F' : Type v'}
  {E' : Type t'} {lam : IdealTriangulation S F E} {lam' : IdealTriangulation S F' E'}
  {f₀ : F} {k₀ : Fin 3} {f₀' : F'} {k₀' : Fin 3} {β : idealTriangle ≃ₜ idealTriangle}
  [Small.{u} F] [Small.{u} F']

omit [Small.{u} F'] in
/-- A boundary edge of the surface with one more triangle which is a side of a given face is a
boundary edge of the given triangulation. -/
theorem isBoundaryEdge_of_addTriangle {e : E} (he : lam.IsBoundaryEdge e) {f : F} {k : Fin 3}
    (h : (addTriangle e he).IsBoundaryEdge (Sum.inl (lam.side f k))) :
    lam.IsBoundaryEdge (lam.side f k) := by
  obtain ⟨p, -, huniq⟩ := h
  refine ⟨(f, k), rfl, fun q hq => ?_⟩
  have hq' : lam.side q.1 q.2 = lam.side f k := hq
  have h1 := huniq (some q.1, q.2) (by
    change (addTriangle e he).side (some q.1) q.2 = _
    rw [addTriangle_side_some, hq'])
  have h2 := huniq (some f, k) (addTriangle_side_some e he f k)
  have h3 := h1.trans h2.symm
  simp only [Prod.mk.injEq, Option.some.injEq] at h3
  exact Prod.ext h3.1 h3.2

omit [Small.{u} F'] in
/-- The side `0` of the new triangle, which is glued, is not a boundary edge of the surface with
one more triangle. -/
theorem not_isBoundaryEdge_addTriangle_newTriangleSide_zero
    (hb : lam.IsBoundaryEdge (lam.side f₀ k₀)) :
    ¬(addTriangle (lam.side f₀ k₀) hb).IsBoundaryEdge (newTriangleSide (lam.side f₀ k₀) 0) := by
  rintro ⟨p, -, huniq⟩
  have h1 := huniq (none, 0) rfl
  have h2 := huniq (some f₀, k₀) (addTriangle_side_some _ hb f₀ k₀)
  have h3 := h1.trans h2.symm
  simp at h3

/-- **A homotopy following the faces of a second triangulation extends over one more
triangle.**  Let the side `(f₀, k₀)` of the triangulation `lam` and the side `(f₀', k₀')` of the
triangulation `lam'` of `S` be boundary edges matched by the homeomorphism `β` of the ideal
triangle, which maps every side onto itself, and let `H` be a homotopy of `S` from the identity
which keeps every boundary edge of `lam` and ends at a map carrying every face `f` of `lam` into
the face `τ f` of `lam'`, the side `k` into the side `k + r f`.  On the surface with one more
triangle there is a homotopy `H'` from the identity which

* is `H` on the surface `S`;
* fixes the points of the two free sides of the new triangle;
* keeps every boundary edge of the triangulation by the faces of `lam` and the new triangle;
* ends at a map carrying every face of that triangulation into the corresponding face of the
  triangulation by the faces of `lam'` and the re-parametrised new triangle, the new triangle
  going to itself without rotation. -/
theorem exists_homotopy_enlarge (hb : lam.IsBoundaryEdge (lam.side f₀ k₀))
    (hb' : lam'.IsBoundaryEdge (lam'.side f₀' k₀'))
    (hβ : IsSideMatch lam lam' f₀ k₀ f₀' k₀' β)
    (hβside : ∀ (i : Fin 3) (x : idealTriangle),
      (x : Fin 3 → ℝ) i = 0 ↔ ((β x : idealTriangle) : Fin 3 → ℝ) i = 0)
    {τ : F → F'} {r : F → Fin 3} (H : C(unitInterval × S, S)) (h0 : ∀ x, H (0, x) = x)
    (hbd : ∀ (t : unitInterval) (a : E), lam.IsBoundaryEdge a →
      MapsTo (fun x => H (t, x)) (lam.edgeSet a) (lam.edgeSet a))
    (hface : ∀ f, ∃ ψ : idealTriangle → idealTriangle, Continuous ψ ∧
      (∀ x, H (1, lam.faceMap f x) = lam'.faceMap (τ f) (ψ x)) ∧
      ∀ (k : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) k = 0 →
        ((ψ x : idealTriangle) : Fin 3 → ℝ) (k + r f) = 0) :
    ∃ H' : C(unitInterval × IdealRealization (lam.addTriangleSide (lam.side f₀ k₀)),
        IdealRealization (lam.addTriangleSide (lam.side f₀ k₀))),
      (∀ z, H' (0, z) = z) ∧
      (∀ (t : unitInterval) (s : S), H' (t, lam.addTriangleMap (lam.side f₀ k₀) s) =
        lam.addTriangleMap (lam.side f₀ k₀) (H (t, s))) ∧
      (∀ (t : unitInterval) (y : idealTriangle),
        (y : Fin 3 → ℝ) 0 = 0 ∨ (y : Fin 3 → ℝ) 1 = 0 →
        H' (t, IdealRealization.mk (lam.addTriangleSide (lam.side f₀ k₀)) none y) =
          IdealRealization.mk (lam.addTriangleSide (lam.side f₀ k₀)) none y) ∧
      (∀ (t : unitInterval) (a : E ⊕ Bool),
        (addTriangle (lam.side f₀ k₀) hb).IsBoundaryEdge a →
        MapsTo (fun x => H' (t, x)) ((addTriangle (lam.side f₀ k₀) hb).edgeSet a)
          ((addTriangle (lam.side f₀ k₀) hb).edgeSet a)) ∧
      ∀ f : Option F, ∃ ψ : idealTriangle → idealTriangle, Continuous ψ ∧
        (∀ x, H' (1, (addTriangle (lam.side f₀ k₀) hb).faceMap f x) =
          (enlarge lam lam' β hb hb' hβ).faceMap (Option.map τ f) (ψ x)) ∧
        ∀ (k : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) k = 0 →
          ((ψ x : idealTriangle) : Fin 3 → ℝ) (k + f.elim 0 r) = 0 := by
  obtain ⟨H', D, hH'ι, hH'new, hDfix, hDside, hzero⟩ :=
    lam.exists_homotopy_addTriangle hb H fun t => hbd t _ hb
  obtain ⟨-, hH'0⟩ := hzero h0
  -- a given face in the enlarged surface
  have hfm : ∀ (f : F) (x : idealTriangle),
      (addTriangle (lam.side f₀ k₀) hb).faceMap (some f) x =
        lam.addTriangleMap (lam.side f₀ k₀) (lam.faceMap f x) := fun f x => by
    rw [addTriangleMap_faceMap]
    rfl
  refine ⟨H', hH'0, hH'ι, fun t y hy => ?_, fun t a ha => ?_, ?_⟩
  · rw [hH'new, hDfix t y hy]
  · rintro z ⟨f, k, x, hside, hx, rfl⟩
    cases f with
    | none =>
      -- a free side of the new triangle: its points are fixed
      have hk : k ≠ 0 := by
        rintro rfl
        rw [← hside] at ha
        exact not_isBoundaryEdge_addTriangle_newTriangleSide_zero hb ha
      have hx' : (x : Fin 3 → ℝ) 0 = 0 ∨ (x : Fin 3 → ℝ) 1 = 0 := by
        fin_cases k
        · exact absurd rfl hk
        · exact Or.inl hx
        · exact Or.inr hx
      have hfix : H' (t, (addTriangle (lam.side f₀ k₀) hb).faceMap none x) =
          (addTriangle (lam.side f₀ k₀) hb).faceMap none x := by
        change H' (t, IdealRealization.mk (lam.addTriangleSide (lam.side f₀ k₀)) none x) =
          IdealRealization.mk (lam.addTriangleSide (lam.side f₀ k₀)) none x
        rw [hH'new, hDfix t x hx']
      change H' (t, _) ∈ _
      rw [hfix]
      exact ⟨none, k, x, hside, hx, rfl⟩
    | some f₁ =>
      -- a boundary edge of the given triangulation
      have hside' : Sum.inl (lam.side f₁ k) = a := by
        rw [← addTriangle_side_some _ hb]
        exact hside
      subst hside'
      have hb₁ : lam.IsBoundaryEdge (lam.side f₁ k) := isBoundaryEdge_of_addTriangle hb ha
      obtain ⟨f₂, k₂, x₂, hs₂, hx₂, h₂⟩ := hbd t _ hb₁ ⟨f₁, k, x, rfl, hx, rfl⟩
      have h₂' : lam.faceMap f₂ x₂ = H (t, lam.faceMap f₁ x) := h₂
      change H' (t, (addTriangle (lam.side f₀ k₀) hb).faceMap (some f₁) x) ∈ _
      rw [hfm, hH'ι, ← h₂', ← hfm]
      exact ⟨some f₂, k₂, x₂, by rw [addTriangle_side_some, hs₂], hx₂, rfl⟩
  · rintro (_ | f)
    · -- the new triangle
      have hkey : ∀ (i : Fin 3) (z : idealTriangle), (z : Fin 3 → ℝ) i = 0 →
          ((β.symm z : idealTriangle) : Fin 3 → ℝ) i = 0 := fun i z hz =>
        (hβside i (β.symm z)).2 (by rwa [Homeomorph.apply_symm_apply])
      refine ⟨fun x => β.symm (D (1, x)), β.symm.continuous.comp
        (D.continuous.comp (Continuous.prodMk continuous_const continuous_id)),
        fun x => ?_, fun k x hx => ?_⟩
      · change H' (1, IdealRealization.mk (lam.addTriangleSide (lam.side f₀ k₀)) none x) =
          IdealRealization.mk (lam.addTriangleSide (lam.side f₀ k₀)) none
            (β (β.symm (D (1, x))))
        rw [hH'new, Homeomorph.apply_symm_apply]
      · change ((β.symm (D (1, x)) : idealTriangle) : Fin 3 → ℝ) (k + 0) = 0
        rw [add_zero]
        apply hkey
        fin_cases k
        · rw [hDfix 1 x (Or.inl hx)]
          exact hx
        · rw [hDfix 1 x (Or.inr hx)]
          exact hx
        · exact hDside 1 x hx
    · -- a given face
      obtain ⟨ψ, hψc, hψ, hψs⟩ := hface f
      refine ⟨ψ, hψc, fun x => ?_, hψs⟩
      change H' (1, (addTriangle (lam.side f₀ k₀) hb).faceMap (some f) x) =
        (enlarge lam lam' β hb hb' hβ).faceMap (some (τ f)) (ψ x)
      rw [enlarge_faceMap_some, ← hψ, ← hH'ι, hfm]

/-- **Face-homotopic triangulations stay face-homotopic when a triangle is glued to a common
boundary edge.**  If `lam` and `lam'` are face-homotopic for the map `τ` of the faces and the
rotations `r`, the triangulations of the surface with one more triangle by the faces of `lam`,
resp. of `lam'`, and the new triangle are face-homotopic, the new triangle corresponding to
itself without rotation. -/
theorem IsFaceHomotopic.enlarge {τ : F → F'} {r : F → Fin 3}
    (h : lam.IsFaceHomotopic lam' τ r) (hb : lam.IsBoundaryEdge (lam.side f₀ k₀))
    (hb' : lam'.IsBoundaryEdge (lam'.side f₀' k₀'))
    (hβ : IsSideMatch lam lam' f₀ k₀ f₀' k₀' β)
    (hβside : ∀ (i : Fin 3) (x : idealTriangle),
      (x : Fin 3 → ℝ) i = 0 ↔ ((β x : idealTriangle) : Fin 3 → ℝ) i = 0) :
    (addTriangle (lam.side f₀ k₀) hb).IsFaceHomotopic (IdealTriangulation.enlarge lam lam' β hb
      hb' hβ) (Option.map τ) fun f => f.elim 0 r := by
  obtain ⟨H, h0, hbd, hface⟩ := h
  obtain ⟨H', h0', -, -, hbd', hface'⟩ :=
    exists_homotopy_enlarge hb hb' hβ hβside H h0 hbd hface
  exact ⟨H', h0', hbd', hface'⟩

end IdealTriangulation

end Surface
