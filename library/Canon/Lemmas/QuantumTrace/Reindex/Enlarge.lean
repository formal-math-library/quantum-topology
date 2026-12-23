/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Reindex.BoundaryTransition
import Canon.Lemmas.QuantumTrace.Reindex.SideExtension
import Canon.Lemmas.Surface.IdealTriangulation.GlueTriangle

/-!
# Two triangulations of a surface, enlarged by one triangle on a common boundary edge

Let `lam` and `lam'` be two ideal triangulations of a surface `S` which have a boundary edge in
common: the side `(f₀, k₀)` of `lam` and the side `(f₀', k₀')` of `lam'` are boundary edges and
cover the same arc of `S`.  Gluing one more triangle to that arc gives a surface `S⁺`, which is
built from `lam` as a glued space of triangles (`Surface.IdealTriangulation.addTriangle`), and
which `lam` together with the new triangle triangulates.  This file triangulates the same
surface `S⁺` by the faces of `lam'` and the new triangle: since `lam` and `lam'` parametrise
the common edge differently, the new triangle has to be re-parametrised by a homeomorphism `β`
of the ideal triangle which carries one parametrisation of its glued side to the other
(`Surface.IdealTriangulation.IsSideMatch`).

## Main definitions and results

* `Surface.IdealTriangulation.IsSideMatch`: the condition on `β`.
* `Surface.IdealTriangulation.enlargeHomeomorph`: the homeomorphism from the surface built from
  `lam'` onto the surface built from `lam`, which is the identity on `S` and `β` on the new
  triangle.
* `Surface.IdealTriangulation.enlarge`: the triangulation of `S⁺` by the faces of `lam'` and the
  new triangle re-parametrised by `β`.
* `Surface.IsTriangleReparam`: a homeomorphism of the ideal triangle which, read in the plane,
  is smooth with positive Jacobian up to the sides; `Surface.IdealTriangulation.isSmooth_enlarge`:
  for such a `β` and a smooth `lam'` the enlarged triangulation is smooth.
* `Surface.IdealTriangulation.IsSmooth.exists_isSideMatch`: two smooth triangulations with a
  common boundary edge are matched by such a `β`, which fixes the points of the two other sides.
* `Surface.IdealTriangulation.IsFlat`: the surface has the smooth structure of the glued
  triangles of the triangulation; then its inclusion in `S⁺` is smooth, and `S⁺` with its
  triangles is again flat (`Surface.IdealTriangulation.isFlat_addTriangle`).
-/

open Set Topology Module
open scoped Manifold ContDiff

universe u v t v' t'

noncomputable section

namespace Surface

namespace IdealTriangulation

variable {S : Type u} [TopologicalSpace S] {F : Type v} {E : Type t} {F' : Type v'}
  {E' : Type t'} (lam : IdealTriangulation S F E) (lam' : IdealTriangulation S F' E')

/-! ### Matching two parametrisations of a boundary edge -/

/-- The homeomorphism `β` of the ideal triangle *matches* the side `(f₀', k₀')` of the
triangulation `lam'` with the side `(f₀, k₀)` of the triangulation `lam`: it maps the side `0`
of the triangle, the points with `x 2 = 0`, onto itself, and a point `x` of that side whose
coordinate `x 0` is the parameter of a point `s` of the surface on the side `(f₀', k₀')` of
`lam'` goes to the point whose coordinate `0` is the parameter of `s` on the side `(f₀, k₀)` of
`lam`.  So a triangle glued along its side `0` to the common edge for `lam'`, in barycentric
coordinates, is glued to it for `lam` after the change of coordinates `β`. -/
def IsSideMatch (f₀ : F) (k₀ : Fin 3) (f₀' : F') (k₀' : Fin 3)
    (β : idealTriangle ≃ₜ idealTriangle) : Prop :=
  ∀ x : idealTriangle,
    ((x : Fin 3 → ℝ) 2 = 0 ↔ ((β x : idealTriangle) : Fin 3 → ℝ) 2 = 0) ∧
      ((x : Fin 3 → ℝ) 2 = 0 → ∀ s : S, lam'.IsSidePoint f₀' k₀' ((x : Fin 3 → ℝ) 0) s ↔
        lam.IsSidePoint f₀ k₀ (((β x : idealTriangle) : Fin 3 → ℝ) 0) s)

variable {lam lam'} {f₀ : F} {k₀ : Fin 3} {f₀' : F'} {k₀' : Fin 3}
  {β : idealTriangle ≃ₜ idealTriangle}

/-- The inverse of a homeomorphism that matches two sides matches them in the other
direction. -/
theorem IsSideMatch.symm (h : IsSideMatch lam lam' f₀ k₀ f₀' k₀' β) :
    IsSideMatch lam' lam f₀' k₀' f₀ k₀ β.symm := by
  intro y
  have hx := h (β.symm y)
  rw [Homeomorph.apply_symm_apply] at hx
  exact ⟨hx.1.symm, fun hy s => ((hx.2 (hx.1.2 hy) s)).symm⟩

variable [Small.{u} F] [Small.{u} F']

/-! ### The surface with one more triangle, seen from the second triangulation -/

variable (lam lam') in
/-- The faces of the second triangulation and the new triangle, in the surface with one more
triangle built from the first triangulation: a face of `lam'` is included by the inclusion of
the surface, and the new triangle is re-parametrised by `β`. -/
def enlargeFace (e : E) (β : idealTriangle ≃ₜ idealTriangle) :
    Option (Shrink.{u} F') → idealTriangle → IdealRealization (lam.addTriangleSide e)
  | some i, x => lam.addTriangleMap e (lam'.faceMap ((equivShrink F').symm i) x)
  | none, x => IdealRealization.mk (lam.addTriangleSide e) none (β x)

omit [Small.{u} F'] in
/-- The inclusion of a triangulated surface in the surface with one more triangle is
continuous. -/
theorem continuous_addTriangleMap (e : E) : Continuous (lam.addTriangleMap e) :=
  (IdealRealization.continuous_map _ _ _ _).comp lam.toHomeomorph.symm.continuous

/-- A point of the new triangle and a point of a face of the second triangulation which are
glued in the surface built from the second triangulation have the same image in the surface
built from the first one. -/
theorem enlargeFace_none_eq_some (hb' : lam'.IsBoundaryEdge (lam'.side f₀' k₀'))
    (hβ : IsSideMatch lam lam' f₀ k₀ f₀' k₀' β) {j : Shrink.{u} F'} {x y : idealTriangle}
    (h : SideGlued (lam'.addTriangleSide (lam'.side f₀' k₀')) ⟨none, x⟩ ⟨some j, y⟩) :
    enlargeFace lam lam' (lam.side f₀ k₀) β none x =
      enlargeFace lam lam' (lam.side f₀ k₀) β (some j) y := by
  obtain ⟨k, l, -, hs, hx, hy, h1, h2⟩ := h
  have hside : lam'.side ((equivShrink F').symm j) l = lam'.side f₀' k₀' :=
    side_eq_of_addTriangleSide_eq _ hs.symm
  have hk : k = 0 := by
    have hs' : newTriangleSide (lam'.side f₀' k₀') k =
        Sum.inl (lam'.side ((equivShrink F').symm j) l) := hs
    fin_cases k <;> simp [newTriangleSide] at hs' ⊢
  subst hk
  obtain ⟨hj, rfl⟩ := Prod.mk.inj
    (hb'.unique (y₁ := ((equivShrink F').symm j, l)) (y₂ := (f₀', k₀')) hside rfl)
  simp only [zero_add] at hx h1 h2
  have hx2 : (x : Fin 3 → ℝ) 2 = 0 := hx
  have hpt : lam'.IsSidePoint f₀' l ((x : Fin 3 → ℝ) 0)
      (lam'.faceMap ((equivShrink F').symm j) y) := ⟨y, hy, h2, by rw [hj]⟩
  obtain ⟨z, hz2, hz1, hz⟩ := ((hβ x).2 hx2 _).1 hpt
  have hβ2 : ((β x : idealTriangle) : Fin 3 → ℝ) 2 = 0 := (hβ x).1.1 hx2
  have hsumz := idealTriangle_sum z.2 k₀
  have hsumβ := idealTriangle_sum_three (β x).2
  change IdealRealization.mk _ none (β x) =
    lam.addTriangleMap _ (lam'.faceMap ((equivShrink F').symm j) y)
  rw [← hz, addTriangleMap_faceMap]
  refine IdealRealization.mk_eq_mk_of_glued ⟨0, k₀, by simp, ?_, ?_, hz2, ?_, ?_⟩
  · rw [addTriangleSide_some]
    rfl
  · simpa using hβ2
  · simp only [zero_add]
    linarith
  · simpa using hz1

/-- Points which are glued in the surface built from the second triangulation have the same
image in the surface built from the first one. -/
theorem enlargeFace_eq_of_sideGlued (hb' : lam'.IsBoundaryEdge (lam'.side f₀' k₀'))
    (hβ : IsSideMatch lam lam' f₀ k₀ f₀' k₀' β)
    (p q : (_ : Option (Shrink.{u} F')) × idealTriangle)
    (h : SideGlued (lam'.addTriangleSide (lam'.side f₀' k₀')) p q) :
    enlargeFace lam lam' (lam.side f₀ k₀) β p.1 p.2 =
      enlargeFace lam lam' (lam.side f₀ k₀) β q.1 q.2 := by
  obtain ⟨i, x⟩ := p
  obtain ⟨j, y⟩ := q
  cases i with
  | none =>
    cases j with
    | none =>
      obtain ⟨k, l, hne, hs, -⟩ := h
      have hkl : k = l := newTriangleSide_injective (lam'.side f₀' k₀') hs
      exact absurd (by rw [hkl]) hne
    | some j => exact enlargeFace_none_eq_some hb' hβ h
  | some i =>
    cases j with
    | none => exact (enlargeFace_none_eq_some hb' hβ h.symm).symm
    | some j =>
      obtain ⟨k, l, hne, hs, rest⟩ := h
      have hglued : SideGlued lam'.side ⟨(equivShrink F').symm i, x⟩
          ⟨(equivShrink F').symm j, y⟩ := by
        refine ⟨k, l, fun hkl => hne ?_, Sum.inl_injective hs, rest⟩
        obtain ⟨h1, h2⟩ := Prod.mk.inj hkl
        rw [(equivShrink F').symm.injective h1, h2]
      change lam.addTriangleMap _ (lam'.faceMap _ x) = lam.addTriangleMap _ (lam'.faceMap _ y)
      rw [lam'.faceMap_eq_faceMap_iff.2 (Or.inr hglued)]

variable (lam lam') in
/-- The map from the surface with one more triangle built from the second triangulation to the
one built from the first triangulation: the identity on the given surface, and the change of
coordinates `β` on the new triangle. -/
def enlargeMap (β : idealTriangle ≃ₜ idealTriangle)
    (hb' : lam'.IsBoundaryEdge (lam'.side f₀' k₀'))
    (hβ : IsSideMatch lam lam' f₀ k₀ f₀' k₀' β) :
    IdealRealization (lam'.addTriangleSide (lam'.side f₀' k₀')) →
      IdealRealization (lam.addTriangleSide (lam.side f₀ k₀)) :=
  IdealRealization.lift (enlargeFace lam lam' (lam.side f₀ k₀) β)
    (enlargeFace_eq_of_sideGlued hb' hβ)

/-- The map between the two surfaces with one more triangle is continuous. -/
theorem continuous_enlargeMap (hb' : lam'.IsBoundaryEdge (lam'.side f₀' k₀'))
    (hβ : IsSideMatch lam lam' f₀ k₀ f₀' k₀' β) : Continuous (enlargeMap lam lam' β hb' hβ) := by
  refine IdealRealization.continuous_lift _ fun i => ?_
  cases i with
  | none => exact (IdealRealization.continuous_mk _ none).comp β.continuous
  | some i => exact (continuous_addTriangleMap _).comp (lam'.continuous_faceMap _)

/-- The map between the two surfaces with one more triangle, on the new triangle. -/
theorem enlargeMap_mk_none (hb' : lam'.IsBoundaryEdge (lam'.side f₀' k₀'))
    (hβ : IsSideMatch lam lam' f₀ k₀ f₀' k₀' β) (x : idealTriangle) :
    enlargeMap lam lam' β hb' hβ (IdealRealization.mk _ none x) =
      IdealRealization.mk _ none (β x) :=
  rfl

/-- The map between the two surfaces with one more triangle commutes with the inclusions of
the given surface. -/
theorem enlargeMap_addTriangleMap (hb' : lam'.IsBoundaryEdge (lam'.side f₀' k₀'))
    (hβ : IsSideMatch lam lam' f₀ k₀ f₀' k₀' β) (s : S) :
    enlargeMap lam lam' β hb' hβ (lam'.addTriangleMap (lam'.side f₀' k₀') s) =
      lam.addTriangleMap (lam.side f₀ k₀) s := by
  obtain ⟨f', x, rfl⟩ := lam'.exists_faceMap_eq s
  rw [addTriangleMap_faceMap]
  change lam.addTriangleMap _ (lam'.faceMap ((equivShrink F').symm (equivShrink F' f')) x) = _
  rw [Equiv.symm_apply_apply]

/-- The map between the two surfaces with one more triangle, on a face of the second
triangulation. -/
theorem enlargeMap_mk_some (hb' : lam'.IsBoundaryEdge (lam'.side f₀' k₀'))
    (hβ : IsSideMatch lam lam' f₀ k₀ f₀' k₀' β) (f' : F') (x : idealTriangle) :
    enlargeMap lam lam' β hb' hβ (IdealRealization.mk _ (some (equivShrink F' f')) x) =
      lam.addTriangleMap (lam.side f₀ k₀) (lam'.faceMap f' x) := by
  rw [← enlargeMap_addTriangleMap hb' hβ, addTriangleMap_faceMap]

variable (lam lam') in
/-- **The two surfaces with one more triangle are the same.**  The surface obtained by gluing a
triangle to a common boundary edge of two triangulations, built from the second triangulation,
is homeomorphic to the one built from the first: by the identity on the given surface, and by
a change of coordinates `β` matching the two parametrisations of the edge on the new
triangle. -/
def enlargeHomeomorph (β : idealTriangle ≃ₜ idealTriangle)
    (hb : lam.IsBoundaryEdge (lam.side f₀ k₀)) (hb' : lam'.IsBoundaryEdge (lam'.side f₀' k₀'))
    (hβ : IsSideMatch lam lam' f₀ k₀ f₀' k₀' β) :
    IdealRealization (lam'.addTriangleSide (lam'.side f₀' k₀')) ≃ₜ
      IdealRealization (lam.addTriangleSide (lam.side f₀ k₀)) where
  toFun := enlargeMap lam lam' β hb' hβ
  invFun := enlargeMap lam' lam β.symm hb hβ.symm
  left_inv z := by
    obtain ⟨i, x, rfl⟩ := IdealRealization.exists_rep z
    cases i with
    | none => rw [enlargeMap_mk_none, enlargeMap_mk_none, Homeomorph.symm_apply_apply]
    | some i =>
      obtain ⟨f', rfl⟩ := (equivShrink F').surjective i
      rw [enlargeMap_mk_some, enlargeMap_addTriangleMap, addTriangleMap_faceMap]
  right_inv z := by
    obtain ⟨i, x, rfl⟩ := IdealRealization.exists_rep z
    cases i with
    | none => rw [enlargeMap_mk_none, enlargeMap_mk_none, Homeomorph.apply_symm_apply]
    | some i =>
      obtain ⟨f, rfl⟩ := (equivShrink F).surjective i
      rw [enlargeMap_mk_some, enlargeMap_addTriangleMap, addTriangleMap_faceMap]
  continuous_toFun := continuous_enlargeMap hb' hβ
  continuous_invFun := continuous_enlargeMap hb hβ.symm

/-! ### The second triangulation of the surface with one more triangle -/

variable (lam lam') in
/-- **The enlarged second triangulation.**  The triangulation of the surface with one more
triangle, built from the first triangulation `lam`, by the faces of the second triangulation
`lam'` and the new triangle re-parametrised by `β`. -/
def enlarge (β : idealTriangle ≃ₜ idealTriangle) (hb : lam.IsBoundaryEdge (lam.side f₀ k₀))
    (hb' : lam'.IsBoundaryEdge (lam'.side f₀' k₀'))
    (hβ : IsSideMatch lam lam' f₀ k₀ f₀' k₀' β) :
    IdealTriangulation (IdealRealization (lam.addTriangleSide (lam.side f₀ k₀))) (Option F')
      (E' ⊕ Bool) :=
  (addTriangle (lam'.side f₀' k₀') hb').congr (enlargeHomeomorph lam lam' β hb hb' hβ)

section Enlarge

variable (hb : lam.IsBoundaryEdge (lam.side f₀ k₀))
  (hb' : lam'.IsBoundaryEdge (lam'.side f₀' k₀')) (hβ : IsSideMatch lam lam' f₀ k₀ f₀' k₀' β)

/-- The sides of a face of the second triangulation, in the enlarged triangulation. -/
theorem enlarge_side_some (f' : F') (k : Fin 3) :
    (enlarge lam lam' β hb hb' hβ).side (some f') k = Sum.inl (lam'.side f' k) :=
  addTriangle_side_some _ hb' f' k

/-- A face of the second triangulation, in the enlarged triangulation: the face, followed by
the inclusion of the surface. -/
theorem enlarge_faceMap_some (f' : F') (x : idealTriangle) :
    (enlarge lam lam' β hb hb' hβ).faceMap (some f') x =
      lam.addTriangleMap (lam.side f₀ k₀) (lam'.faceMap f' x) :=
  enlargeMap_mk_some hb' hβ f' x

/-- The new triangle, in the enlarged triangulation: its parametrisation in barycentric
coordinates, after the change of coordinates `β`. -/
theorem enlarge_faceMap_none (x : idealTriangle) :
    (enlarge lam lam' β hb hb' hβ).faceMap none x =
      IdealRealization.mk (lam.addTriangleSide (lam.side f₀ k₀)) none (β x) :=
  rfl

/-- The sides of the two triangulations of the surface with one more triangle correspond, when
the sides of the two given triangulations do: for bijections `σ` of the edges and `τ` of the
faces and rotations `r` such that the side `k + r f` of the face `τ f` of `lam'` has the label
`σ` of the side `k` of the face `f` of `lam`, the same holds for the enlarged triangulations,
the new triangle corresponding to itself without rotation and the new edges to themselves. -/
theorem enlarge_side_optionCongr (σ : E ≃ E') (τ : F ≃ F') (r : F → Fin 3)
    (hσ : σ (lam.side f₀ k₀) = lam'.side f₀' k₀')
    (hside : ∀ f k, lam'.side (τ f) (k + r f) = σ (lam.side f k)) (f : Option F) (k : Fin 3) :
    (enlarge lam lam' β hb hb' hβ).side (Equiv.optionCongr τ f) (k + f.elim 0 r) =
      Equiv.sumCongr σ (Equiv.refl Bool) ((addTriangle (lam.side f₀ k₀) hb).side f k) := by
  cases f with
  | none =>
    have h1 : (enlarge lam lam' β hb hb' hβ).side (Equiv.optionCongr τ none) (k + 0) =
        newTriangleSide (lam'.side f₀' k₀') k := by
      rw [add_zero]
      rfl
    have h2 : (addTriangle (lam.side f₀ k₀) hb).side none k =
        newTriangleSide (lam.side f₀ k₀) k := rfl
    change (enlarge lam lam' β hb hb' hβ).side (Equiv.optionCongr τ none) (k + 0) = _
    rw [h1, h2]
    fin_cases k <;> simp [newTriangleSide, hσ]
  | some f =>
    change (enlarge lam lam' β hb hb' hβ).side (some (τ f)) (k + r f) = _
    rw [enlarge_side_some, addTriangle_side_some, hside]
    rfl

/-- On the two free sides of the new triangle, which a change of coordinates `β` that fixes
their points does not move, the two triangulations of the surface with one more triangle have
the same parametrisation. -/
theorem enlarge_faceMap_none_of_fix
    (hβfix : ∀ x : idealTriangle, (x : Fin 3 → ℝ) 0 = 0 ∨ (x : Fin 3 → ℝ) 1 = 0 → β x = x)
    {x : idealTriangle} (hx : (x : Fin 3 → ℝ) 0 = 0 ∨ (x : Fin 3 → ℝ) 1 = 0) :
    (enlarge lam lam' β hb hb' hβ).faceMap none x =
      (addTriangle (lam.side f₀ k₀) hb).faceMap none x := by
  rw [enlarge_faceMap_none, hβfix x hx]
  rfl

end Enlarge

/-! ### Smoothness -/

section Pushforward

variable {F₁ E₁ : Type*} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  {S₂ : Type*} [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂]

/-- **A smooth face carried by a smooth orientation preserving map.**  The composition of a
face of a smooth ideal triangulation with a smooth map which preserves the orientations is,
read in the plane, smooth up to the sides, immersed and positively oriented: it satisfies the
condition that `Surface.IdealTriangulation.IsSmooth` asks of a face. -/
theorem IsSmooth.exists_planeMap_comp {T : IdealTriangulation S₁ F₁ E₁}
    {o₁ : Manifold.Orientation I S₁} {o₂ : Manifold.Orientation I S₂} (h : T.IsSmooth I o₁)
    {j : S₁ → S₂} (hj : ContMDiff I I ∞ j) (ho : o₁.Preserves o₂ j) (hdim : finrank ℝ V = 2)
    (f : F₁) :
    ∃ g : EuclideanSpace ℝ (Fin 2) → S₂,
      (∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : planeToTriangle p ∈ idealTriangle),
        g p = j (T.faceMap f ⟨planeToTriangle p, hp⟩)) ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ g (planeToTriangle ⁻¹' idealTriangle) ∧
      ∀ p ∈ planeToTriangle ⁻¹' idealTriangle,
        ∃ b : Basis (Fin 2) ℝ (TangentSpace I (g p)),
          (∀ i : Fin 2, b i = mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g
            (planeToTriangle ⁻¹' idealTriangle) p (EuclideanSpace.single i (1 : ℝ))) ∧
          (b.reindex (finCongr hdim.symm)).orientation = o₂.toFun (g p) := by
  obtain ⟨hdim', hf⟩ := h
  obtain ⟨g, hg, hsm, hb⟩ := hf f
  refine ⟨j ∘ g, fun p hp => ?_, hj.comp_contMDiffOn hsm, fun p hp => ?_⟩
  · rw [Function.comp_apply, hg p hp]
  · obtain ⟨b, hb1, hb2⟩ := hb p hp
    obtain ⟨A, hA, hAo⟩ := (Manifold.Orientation.preserves_iff o₁ o₂ j).1 ho (g p)
    have hchain : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (j ∘ g)
        (planeToTriangle ⁻¹' idealTriangle) p =
        (mfderiv I I j (g p)).comp
          (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g
            (planeToTriangle ⁻¹' idealTriangle) p) :=
      mfderiv_comp_mfderivWithin p (hj.mdifferentiableAt (by simp))
        ((hsm p hp).mdifferentiableWithinAt (by simp))
        (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_planeTriangle p hp))
    refine ⟨b.map A, fun i => ?_, ?_⟩
    · rw [Basis.map_apply, hA, hb1 i, hchain]
      rfl
    · change _ = o₂.toFun (j (g p))
      rw [← hAo, ← hb2, ← Basis.orientation_map]
      rfl

end Pushforward

end IdealTriangulation

namespace IdealRealization

variable {F₁ E₁ : Type*} {side : F₁ → Fin 3 → E₁}

/-- **A face of a glued space of triangles, re-parametrised.**  Let `g` be a map of the plane
which is smooth with positive Jacobian on an open set containing the plane triangle minus its
vertices, and which maps that triangle into itself.  At every point of the triangle the
differential of a face of the glued space, read in the plane and composed with `g`, sends the
standard basis of the plane to a basis of the tangent space which defines the standard
orientation of the plane. -/
theorem exists_basis_mfderivWithin_planeFace_comp [Fact (SideLeTwo side)] (f : F₁)
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hAU : planeToTriangle ⁻¹' idealTriangle ⊆ U) (hg : ContDiffOn ℝ ∞ g U)
    (hdet : ∀ p ∈ U, 0 < (fderiv ℝ g p).det)
    (hmaps : MapsTo g (planeToTriangle ⁻¹' idealTriangle) (planeToTriangle ⁻¹' idealTriangle))
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : planeToTriangle p₀ ∈ idealTriangle) :
    ∃ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (planeFace side f (g p₀))),
      (∀ i : Fin 2, b i = mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2)
        (planeFace side f ∘ g) (planeToTriangle ⁻¹' idealTriangle) p₀
        (EuclideanSpace.single i (1 : ℝ))) ∧
      (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation
        = planeOrientation := by
  have hgp : planeToTriangle (g p₀) ∈ idealTriangle := hmaps hp₀
  obtain ⟨Φ, hΦ, hev⟩ := exists_isPosAffine_planeFace (side := side) f hgp
  obtain ⟨L, hL, hd⟩ := hΦ.hasFDerivAt
  have hgd : HasFDerivAt g (fderiv ℝ g p₀) p₀ :=
    ((hg.contDiffAt (hU.mem_nhds (hAU hp₀))).differentiableAt (by simp)).hasFDerivAt
  have hgc : ContinuousWithinAt g (planeToTriangle ⁻¹' idealTriangle) p₀ :=
    hgd.continuousAt.continuousWithinAt
  have htend : Filter.Tendsto g (𝓝[planeToTriangle ⁻¹' idealTriangle] p₀)
      (𝓝[planeToTriangle ⁻¹' idealTriangle] (g p₀)) := hgc.tendsto_nhdsWithin hmaps
  have hev' : ∀ᶠ p in 𝓝[planeToTriangle ⁻¹' idealTriangle] p₀,
      (chartAt (EuclideanHalfSpace 2) (planeFace side f (g p₀)) (planeFace side f (g p))).1 =
        Φ (g p) := htend.eventually hev
  have hmf : HasMFDerivWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (planeFace side f ∘ g)
      (planeToTriangle ⁻¹' idealTriangle) p₀ (L.comp (fderiv ℝ g p₀)) := by
    refine ⟨((continuousOn_planeFace side f) (g p₀) hgp).comp hgc hmaps, ?_⟩
    simp only [writtenInExtChartAt, mfld_simps]
    exact ((hd (g p₀)).comp p₀ hgd).hasFDerivWithinAt.congr_of_eventuallyEq hev'
      (hev'.self_of_nhdsWithin hp₀)
  have hmd := hmf.mfderivWithin
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_planeTriangle p₀ hp₀))
  have hL' : 0 < LinearMap.det ((L.comp (fderiv ℝ g p₀) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    have hpos : 0 < LinearMap.det ((fderiv ℝ g p₀ :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := hdet p₀ (hAU hp₀)
    have hcomp : LinearMap.det ((L.comp (fderiv ℝ g p₀) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) *
          LinearMap.det ((fderiv ℝ g p₀ :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
            EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      SideExtension.det_comp_eq L (fderiv ℝ g p₀)
    rw [hcomp]
    exact mul_pos hL hpos
  let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.equivOfDetNeZero ((L.comp (fderiv ℝ g p₀) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) hL'.ne'
  let b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map A
  have h1 : ∀ i, b i = (L.comp (fderiv ℝ g p₀)) (EuclideanSpace.single i 1) := by
    intro i
    rw [Module.Basis.map_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rfl
  have hb : b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
      = ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).map A := by
    apply Module.Basis.eq_of_apply_eq
    intro i
    simp [b]
  have h2 : (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation
      = planeOrientation := by
    rw [hb, Module.Basis.orientation_map]
    exact (_root_.Orientation.map_eq_iff_det_pos planeOrientation A (by simp)).2 hL'
  exact ⟨b, fun i => (h1 i).trans (DFunLike.congr_fun hmd.symm _), h2⟩

end IdealRealization

/-- The homeomorphism `β` of the ideal triangle is a *smooth re-parametrisation of the
triangle*: read in the plane, it is the restriction of a map `g` which is smooth, with positive
Jacobian determinant, on an open set containing the plane triangle minus its vertices. -/
def IsTriangleReparam (β : idealTriangle ≃ₜ idealTriangle) : Prop :=
  ∃ (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (U : Set (EuclideanSpace ℝ (Fin 2))),
    IsOpen U ∧ planeToTriangle ⁻¹' idealTriangle ⊆ U ∧ ContDiffOn ℝ ∞ g U ∧
      (∀ p ∈ U, 0 < (fderiv ℝ g p).det) ∧
      ∀ x : idealTriangle, triangleToPlane (β x) = g (triangleToPlane x)

namespace IdealTriangulation

variable {S : Type u} [TopologicalSpace S] {F : Type v} {E : Type t} {F' : Type v'}
  {E' : Type t'} {lam : IdealTriangulation S F E} {lam' : IdealTriangulation S F' E'}
  {f₀ : F} {k₀ : Fin 3} {f₀' : F'} {k₀' : Fin 3} {β : idealTriangle ≃ₜ idealTriangle}
  [Small.{u} F] [Small.{u} F']
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}

section Smooth

variable (hb : lam.IsBoundaryEdge (lam.side f₀ k₀))
  (hb' : lam'.IsBoundaryEdge (lam'.side f₀' k₀')) (hβ : IsSideMatch lam lam' f₀ k₀ f₀' k₀' β)
  [Fact (SideLeTwo (lam.addTriangleSide (lam.side f₀ k₀)))]

/-- **The enlarged second triangulation is smooth.**  Let `lam'` be a smooth triangulation of
the oriented surface `S`, let the inclusion of `S` in the surface with one more triangle built
from `lam` be smooth and preserve the orientations, and let `β` be a smooth re-parametrisation
of the triangle.  Then the faces of `lam'` and the new triangle re-parametrised by `β` form a
smooth triangulation of the surface with one more triangle. -/
theorem isSmooth_enlarge (hT' : lam'.IsSmooth (𝓡∂ 2) o)
    (hι : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (lam.addTriangleMap (lam.side f₀ k₀)))
    (hιo : o.Preserves (IdealRealization.orientation
      (side := lam.addTriangleSide (lam.side f₀ k₀))) (lam.addTriangleMap (lam.side f₀ k₀)))
    (hβs : IsTriangleReparam β) :
    (enlarge lam lam' β hb hb' hβ).IsSmooth (𝓡∂ 2) IdealRealization.orientation := by
  refine ⟨finrank_euclideanSpace_fin, fun f => ?_⟩
  cases f with
  | some f' =>
    obtain ⟨g, hg, hsm, hbas⟩ := hT'.exists_planeMap_comp hι hιo finrank_euclideanSpace_fin f'
    exact ⟨g, fun p hp => by rw [hg p hp, enlarge_faceMap_some], hsm, hbas⟩
  | none =>
    obtain ⟨g, U, hU, hAU, hg, hdet, hβg⟩ := hβs
    have hgβ : ∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : planeToTriangle p ∈ idealTriangle),
        g p = triangleToPlane (β ⟨planeToTriangle p, hp⟩ : Fin 3 → ℝ) := fun p hp =>
      ((hβg ⟨planeToTriangle p, hp⟩).trans
        (congrArg g (triangleToPlane_planeToTriangle p))).symm
    have hmem : ∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : planeToTriangle p ∈ idealTriangle),
        planeToTriangle (g p) = (β ⟨planeToTriangle p, hp⟩ : Fin 3 → ℝ) := fun p hp => by
      rw [hgβ p hp, planeToTriangle_triangleToPlane (β _).2]
    have hmaps : MapsTo g (planeToTriangle ⁻¹' idealTriangle)
        (planeToTriangle ⁻¹' idealTriangle) := fun p hp => by
      change planeToTriangle (g p) ∈ idealTriangle
      rw [hmem p hp]
      exact (β _).2
    refine ⟨IdealRealization.planeFace _ none ∘ g, fun p hp => ?_, ?_, fun p hp => ?_⟩
    · rw [Function.comp_apply, IdealRealization.planeFace_of_mem none (hmaps hp),
        enlarge_faceMap_none]
      congr 1
      exact Subtype.ext (hmem p hp)
    · exact (IdealRealization.contMDiffOn_planeFace none).comp (hg.mono hAU).contMDiffOn hmaps
    · exact IdealRealization.exists_basis_mfderivWithin_planeFace_comp none hU hAU hg hdet
        hmaps hp

end Smooth

/-! ### A change of coordinates matching two smooth parametrisations of a boundary edge -/

omit [Small.{u} F] [Small.{u} F'] in
/-- **Two smooth triangulations with a common boundary edge are matched by a smooth
re-parametrisation of the triangle.**  Let `lam` and `lam'` be smooth triangulations of an
oriented surface, and let a boundary side of `lam` and a boundary side of `lam'` cover the same
arc.  Then some homeomorphism `β` of the ideal triangle matches the two sides; it is a smooth
re-parametrisation of the triangle, it maps every side onto itself, and it fixes every point of
the sides `1` and `2`. -/
theorem IsSmooth.exists_isSideMatch (hT : lam.IsSmooth (𝓡∂ 2) o) (hT' : lam'.IsSmooth (𝓡∂ 2) o)
    (hb : lam.IsBoundaryEdge (lam.side f₀ k₀)) (hb' : lam'.IsBoundaryEdge (lam'.side f₀' k₀'))
    (hedge : lam'.edgeSet (lam'.side f₀' k₀') = lam.edgeSet (lam.side f₀ k₀)) :
    ∃ β : idealTriangle ≃ₜ idealTriangle, IsSideMatch lam lam' f₀ k₀ f₀' k₀' β ∧
      IsTriangleReparam β ∧
      (∀ (i : Fin 3) (x : idealTriangle),
        (x : Fin 3 → ℝ) i = 0 ↔ ((β x : idealTriangle) : Fin 3 → ℝ) i = 0) ∧
      ∀ x : idealTriangle, (x : Fin 3 → ℝ) 0 = 0 ∨ (x : Fin 3 → ℝ) 1 = 0 → β x = x := by
  obtain ⟨u, hu, hu', humaps, husurj, hside⟩ := hT.exists_sideTransition hT' hb hb' hedge
  have hflip : ∀ s : ℝ, s ∈ Ioo (0 : ℝ) 1 → 1 - s ∈ Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  -- the transition in the parameter of the side of the new triangle
  set c : ℝ → ℝ := fun s => 1 - u (1 - s) with hcdef
  have hc : ContDiffOn ℝ ∞ c (Ioo 0 1) :=
    contDiffOn_const.sub (hu.comp (contDiffOn_const.sub contDiffOn_id) hflip)
  have hc' : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < deriv c s := by
    intro s hs
    have hd : HasDerivAt u (deriv u (1 - s)) (1 - s) :=
      ((hu.contDiffAt (isOpen_Ioo.mem_nhds (hflip s hs))).differentiableAt
        (by simp)).hasDerivAt
    have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub 1
    have h2 : HasDerivAt c (deriv u (1 - s)) s := by
      have h3 := (hd.scomp s h1).const_sub 1
      simpa using h3
    rw [h2.deriv]
    exact hu' _ (hflip s hs)
  have hcmaps : MapsTo c (Ioo 0 1) (Ioo 0 1) := fun s hs => hflip _ (humaps (hflip s hs))
  have hcsurj : SurjOn c (Ioo 0 1) (Ioo 0 1) := by
    intro y hy
    obtain ⟨τ, hτ, hτy⟩ := husurj (hflip y hy)
    refine ⟨1 - τ, hflip τ hτ, ?_⟩
    change 1 - u (1 - (1 - τ)) = y
    rw [sub_sub_cancel, hτy, sub_sub_cancel]
  obtain ⟨β, g, U, N, hU, hAU, hg, hdet, hβg, hβside, -, -, -, -, hβfix⟩ :=
    exists_homeomorph_idealTriangle_of_side hc hc' hcmaps hcsurj
  have humono : StrictMonoOn u (Ioo 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Ioo 0 1) hu.continuousOn (by rwa [interior_Ioo])
  -- the side `0` is mapped onto itself
  have h2iff : ∀ x : idealTriangle,
      (x : Fin 3 → ℝ) 2 = 0 ↔ ((β x : idealTriangle) : Fin 3 → ℝ) 2 = 0 := by
    intro x
    refine ⟨fun h => (hβside x h).1, fun h => ?_⟩
    have hpos := idealTriangle_pos_of_side (β x).2 (k := 0) h
    have hsum := idealTriangle_sum_three (β x).2
    simp only [zero_add] at hpos
    obtain ⟨s, hs, hsy⟩ := hcsurj (show ((β x : idealTriangle) : Fin 3 → ℝ) 1 ∈ Ioo (0 : ℝ) 1
      from ⟨hpos.2, by linarith⟩)
    let x' : idealTriangle := ⟨![1 - s, s, 0], sideZero_mem hs.1 hs.2⟩
    have hx' := hβside x' rfl
    have hx'1 : ((β x' : idealTriangle) : Fin 3 → ℝ) 1 = c s := hx'.2
    have hsum' := idealTriangle_sum_three (β x').2
    have hxx : β x' = β x := idealTriangle_ext (by linarith [hx'.1]) (by rw [hx'1, hsy])
      (by rw [hx'.1, h])
    rw [← β.injective hxx]
    rfl
  refine ⟨β, fun x => ⟨h2iff x, fun hx2 s => ?_⟩, ⟨g, U, hU, hAU, hg, hdet, hβg⟩, ?_, hβfix⟩
  · have hpos := idealTriangle_pos_of_side x.2 (k := 0) hx2
    have hsum := idealTriangle_sum_three x.2
    have hsumβ := idealTriangle_sum_three (β x).2
    simp only [zero_add] at hpos
    obtain ⟨hβ2, hβ1⟩ := hβside x hx2
    have hx0 : (x : Fin 3 → ℝ) 0 ∈ Ioo (0 : ℝ) 1 := ⟨hpos.1, by linarith⟩
    have hβ0 : ((β x : idealTriangle) : Fin 3 → ℝ) 0 = u ((x : Fin 3 → ℝ) 0) := by
      have h1 : c ((x : Fin 3 → ℝ) 1) = 1 - u ((x : Fin 3 → ℝ) 0) := by
        change 1 - u (1 - (x : Fin 3 → ℝ) 1) = _
        congr 2
        linarith
      linarith
    rw [hβ0]
    refine ⟨fun h => hside _ _ h, fun h => ?_⟩
    obtain ⟨τ, hτ⟩ := exists_isSidePoint_of_edgeSet_eq hb' hedge.symm h
    have hτ01 := hτ.pos_lt_one
    have heq : u τ = u ((x : Fin 3 → ℝ) 0) := (hside _ _ hτ).param_eq h
    rw [← humono.injOn ⟨hτ01.1, hτ01.2⟩ hx0 heq]
    exact hτ
  · intro i x
    have hback : ∀ j : Fin 3, (j = 0 ∨ j = 1) →
        ((β x : idealTriangle) : Fin 3 → ℝ) j = 0 → (x : Fin 3 → ℝ) j = 0 := by
      intro j hj h
      have hy : ((β x : idealTriangle) : Fin 3 → ℝ) 0 = 0 ∨
          ((β x : idealTriangle) : Fin 3 → ℝ) 1 = 0 := by
        rcases hj with rfl | rfl
        · exact Or.inl h
        · exact Or.inr h
      have hxx : β (β x) = β x := hβfix (β x) hy
      rw [← β.injective hxx]
      exact h
    have hforth : ∀ j : Fin 3, (j = 0 ∨ j = 1) →
        (x : Fin 3 → ℝ) j = 0 → ((β x : idealTriangle) : Fin 3 → ℝ) j = 0 := by
      intro j hj h
      have hy : (x : Fin 3 → ℝ) 0 = 0 ∨ (x : Fin 3 → ℝ) 1 = 0 := by
        rcases hj with rfl | rfl
        · exact Or.inl h
        · exact Or.inr h
      rw [hβfix x hy]
      exact h
    fin_cases i
    · exact ⟨hforth 0 (Or.inl rfl), hback 0 (Or.inl rfl)⟩
    · exact ⟨hforth 1 (Or.inr rfl), hback 1 (Or.inr rfl)⟩
    · exact h2iff x

/-! ### Flat triangulations -/

variable (lam) in
/-- The triangulation `lam` of the oriented smooth surface `S` is *flat*: `S` has the smooth
structure and the orientation of the space obtained by gluing the triangles of `lam` affinely,
in that the homeomorphism of `lam` from `S` onto that glued space is smooth and preserves the
orientations.  The inclusion of a flat triangulated surface in the surface with one more
triangle is smooth, and the surface with one more triangle is again flat. -/
def IsFlat (o : Manifold.Orientation (𝓡∂ 2) S) : Prop :=
  letI : Fact (SideLeTwo lam.side) := ⟨lam.side_le_two⟩
  ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ lam.toHomeomorph.symm ∧
    o.Preserves (IdealRealization.orientation (side := lam.side)) lam.toHomeomorph.symm

omit [Small.{u} F'] in
/-- The inclusion of a flat triangulated surface in the surface with one more triangle is
smooth. -/
theorem IsFlat.contMDiff_addTriangleMap (h : lam.IsFlat o) (e : E)
    [Fact (SideLeTwo (lam.addTriangleSide e))] :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (lam.addTriangleMap e) := by
  have : Fact (SideLeTwo lam.side) := ⟨lam.side_le_two⟩
  exact (IdealRealization.contMDiff_map _ _ _ _ _).comp h.1

omit [Small.{u} F'] in
/-- The inclusion of a flat triangulated surface in the surface with one more triangle
preserves the orientations. -/
theorem IsFlat.preserves_addTriangleMap (h : lam.IsFlat o) (e : E)
    [Fact (SideLeTwo (lam.addTriangleSide e))] :
    o.Preserves (IdealRealization.orientation (side := lam.addTriangleSide e))
      (lam.addTriangleMap e) := by
  have : Fact (SideLeTwo lam.side) := ⟨lam.side_le_two⟩
  have hm := IdealRealization.contMDiff_map (side₁ := lam.side)
    (side := lam.addTriangleSide e) (fun f => some (equivShrink F f))
    ((Option.some_injective _).comp (equivShrink F).injective) Sum.inl
    (fun f k => lam.addTriangleSide_some e f k) ∞
  exact (IdealRealization.preserves_map _ _ _ _).comp h.2 (hm.mdifferentiable (by simp))
    (h.1.mdifferentiable (by simp))

/-- A glued space of triangles, triangulated by its own triangles, is flat. -/
theorem isFlat_ofSideEquiv {ι F₁ E₁ : Type*} {side : ι → Fin 3 → E₁} {ε : F₁ ≃ ι}
    [hs : Fact (SideLeTwo side)] (hfin : Finite F₁) (hsurj : ∀ e, ∃ i k, side i k = e) :
    (ofSideEquiv side ε hfin hsurj hs.out).IsFlat IdealRealization.orientation := by
  have : Fact (SideLeTwo (ofSideEquiv side ε hfin hsurj hs.out).side) :=
    ⟨(ofSideEquiv side ε hfin hsurj hs.out).side_le_two⟩
  have hside : ∀ (i : ι) (k : Fin 3), (ofSideEquiv side ε hfin hsurj hs.out).side (ε.symm i) k =
      (Equiv.refl E₁).symm (side i k) := fun i k => by
    rw [ofSideEquiv_side, Equiv.apply_symm_apply]
    rfl
  exact ⟨IdealRealization.contMDiff_map (side₁ := side)
      (side := (ofSideEquiv side ε hfin hsurj hs.out).side) ε.symm ε.symm.injective
      (Equiv.refl E₁).symm hside ∞,
    IdealRealization.preserves_map (side₁ := side)
      (side := (ofSideEquiv side ε hfin hsurj hs.out).side) ε.symm ε.symm.injective
      (Equiv.refl E₁).symm hside⟩

omit [Small.{u} F'] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The surface with one more triangle, triangulated by the given faces and the new triangle,
is flat. -/
theorem isFlat_addTriangle (e : E) (he : lam.IsBoundaryEdge e)
    [Fact (SideLeTwo (lam.addTriangleSide e))] :
    (addTriangle e he).IsFlat IdealRealization.orientation :=
  isFlat_ofSideEquiv _ _

end IdealTriangulation

end Surface
