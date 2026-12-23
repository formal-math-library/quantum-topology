/-
Two maps of triangulated surfaces that carry the faces to the faces in the same way are joined by
the straight-line homotopy of the faces.
-/
import Canon.Lemmas.Surface.IdealRealization.FaceIsotopy
import Canon.Lemmas.QuantumTrace.Components.FaceChain
import Canon.Lemmas.QuantumTrace.Isotopy.BoundaryEdges
import Canon.Lemmas.QuantumTrace.Reindex.FaceIsotopic

/-!
# Face-wise straight-line homotopies

Let `T` and `T'` be ideal triangulations of two spaces `S` and `S'`, and let `Ψ, h : S → S'` be
two maps which carry the faces to the faces in the same way: there are a map `τ` of faces and
rotations `r f` such that on the face `f` both maps are given by continuous self-maps `β f`,
`ψ f` of the ideal triangle into the face `τ f`, sending the side `k` into the side `k + r f`.
Then the straight-line homotopy from `β f` to `ψ f` in barycentric coordinates is compatible
with the gluing of the sides, so `Ψ` and `h` are homotopic, through maps which still send the
side `k` of the face `f` into the side `k + r f` of the face `τ f`.

No map of faces has to be injective, and the maps of the triangles are only continuous.

## Main definitions

* `Surface.triangleSegment`: the point at time `t` of the segment between two points of the
  ideal triangle.

## Main statements

* `Surface.IdealTriangulation.exists_homotopy_of_faceMap_comm`: the face-wise straight-line
  homotopy between two maps given on the faces by the same pattern.
* `Surface.IdealTriangulation.IsFaceIsotopic.isFaceHomotopic`: ideal triangulations that are
  isotopic face by face are face-homotopic.
-/

open Set Topology
open scoped unitInterval

namespace Surface

/-- The point at time `t` of the segment from `x` to `y` in the ideal triangle. -/
noncomputable def triangleSegment (t : I) (x y : idealTriangle) : idealTriangle :=
  ⟨(1 - (t : ℝ)) • (x : Fin 3 → ℝ) + (t : ℝ) • (y : Fin 3 → ℝ),
    convex_idealTriangle x.2 y.2 (sub_nonneg.2 t.2.2) t.2.1 (by ring)⟩

/-- The barycentric coordinates of a point of a segment of the ideal triangle. -/
theorem triangleSegment_apply (t : I) (x y : idealTriangle) (j : Fin 3) :
    (triangleSegment t x y : Fin 3 → ℝ) j =
      (1 - (t : ℝ)) * (x : Fin 3 → ℝ) j + (t : ℝ) * (y : Fin 3 → ℝ) j :=
  rfl

/-- A segment of the ideal triangle starts at its first end. -/
@[simp]
theorem triangleSegment_zero (x y : idealTriangle) : triangleSegment 0 x y = x :=
  Subtype.ext <| funext fun j => by simp [triangleSegment_apply]

/-- A segment of the ideal triangle stops at its second end. -/
@[simp]
theorem triangleSegment_one (x y : idealTriangle) : triangleSegment 1 x y = y :=
  Subtype.ext <| funext fun j => by simp [triangleSegment_apply]

/-- The point of a segment of the ideal triangle depends continuously on the time and on the two
ends. -/
theorem continuous_triangleSegment {X : Type*} [TopologicalSpace X] {t : X → I}
    {x y : X → idealTriangle} (ht : Continuous t) (hx : Continuous x) (hy : Continuous y) :
    Continuous fun p => triangleSegment (t p) (x p) (y p) := by
  refine Continuous.subtype_mk ?_ _
  have ht' : Continuous fun p => ((t p : I) : ℝ) := continuous_subtype_val.comp ht
  exact ((continuous_const.sub ht').smul (continuous_subtype_val.comp hx)).add
    (ht'.smul (continuous_subtype_val.comp hy))

/-- A coordinate which vanishes at both ends of a segment of the ideal triangle vanishes on the
segment. -/
theorem triangleSegment_eq_zero (t : I) {x y : idealTriangle} {j : Fin 3}
    (hx : (x : Fin 3 → ℝ) j = 0) (hy : (y : Fin 3 → ℝ) j = 0) :
    (triangleSegment t x y : Fin 3 → ℝ) j = 0 := by
  rw [triangleSegment_apply, hx, hy]
  simp

namespace IdealTriangulation

variable {S S' F E F' E' : Type*} [TopologicalSpace S] [TopologicalSpace S']
  (T : IdealTriangulation S F E) (T' : IdealTriangulation S' F' E')

/-- If two maps of triangulated surfaces are given on the faces by self-maps of the ideal
triangle with the same map of faces and the same rotations of the sides, then the segments
between the two images of two glued points are glued point by point. -/
theorem faceMap_triangleSegment_eq_of_sideGlued (τ : F → F') (r : F → Fin 3) {Ψ h : S → S'}
    {β ψ : F → idealTriangle → idealTriangle}
    (hΨ : ∀ f x, Ψ (T.faceMap f x) = T'.faceMap (τ f) (β f x))
    (hh : ∀ f x, h (T.faceMap f x) = T'.faceMap (τ f) (ψ f x))
    (hβ : ∀ (f : F) (k : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) k = 0 →
      ((β f x : idealTriangle) : Fin 3 → ℝ) (k + r f) = 0)
    (hψ : ∀ (f : F) (k : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) k = 0 →
      ((ψ f x : idealTriangle) : Fin 3 → ℝ) (k + r f) = 0)
    (t : I) {p q : (_ : F) × idealTriangle} (hpq : SideGlued T.side p q) :
    T'.faceMap (τ p.1) (triangleSegment t (β p.1 p.2) (ψ p.1 p.2)) =
      T'.faceMap (τ q.1) (triangleSegment t (β q.1 q.2) (ψ q.1 q.2)) := by
  obtain ⟨f, x⟩ := p
  obtain ⟨g, y⟩ := q
  have hglue : T.faceMap f x = T.faceMap g y := T.faceMap_eq_faceMap_iff.2 (Or.inr hpq)
  obtain ⟨k, l, -, -, hx, hy, -, -⟩ := hpq
  have hx' : (x : Fin 3 → ℝ) (k + 2) = 0 := hx
  have hy' : (y : Fin 3 → ℝ) (l + 2) = 0 := hy
  have eβ : T'.faceMap (τ f) (β f x) = T'.faceMap (τ g) (β g y) := by
    rw [← hΨ, ← hΨ, hglue]
  have eψ : T'.faceMap (τ f) (ψ f x) = T'.faceMap (τ g) (ψ g y) := by
    rw [← hh, ← hh, hglue]
  -- the sides of the four image points
  have zβx : ((β f x : idealTriangle) : Fin 3 → ℝ) (k + r f + 2) = 0 := by
    rw [add_right_comm]
    exact hβ f (k + 2) x hx'
  have zβy : ((β g y : idealTriangle) : Fin 3 → ℝ) (l + r g + 2) = 0 := by
    rw [add_right_comm]
    exact hβ g (l + 2) y hy'
  have zψx : ((ψ f x : idealTriangle) : Fin 3 → ℝ) (k + r f + 2) = 0 := by
    rw [add_right_comm]
    exact hψ f (k + 2) x hx'
  have zψy : ((ψ g y : idealTriangle) : Fin 3 → ℝ) (l + r g + 2) = 0 := by
    rw [add_right_comm]
    exact hψ g (l + 2) y hy'
  change T'.faceMap (τ f) (triangleSegment t (β f x) (ψ f x)) =
    T'.faceMap (τ g) (triangleSegment t (β g y) (ψ g y))
  rcases T'.faceMap_eq_faceMap_iff.1 eβ with ⟨hτ, hβe⟩ | ⟨k', l', hne', hs', hx', hy', h1', h2'⟩
  · -- the two first images are the same point of the same face
    have hkl : k + r f = l + r g := by
      refine side_unique (β g y).2 ?_ zβy
      rw [← hβe]
      exact zβx
    rcases T'.faceMap_eq_faceMap_iff.1 eψ with ⟨-, hψe⟩ | ⟨k'', l'', hne'', -, hx'', hy'', -, -⟩
    · rw [hτ, hβe, hψe]
    · have hk : k'' = k + r f := side_unique (ψ f x).2 hx'' zψx
      have hl : l'' = l + r g := side_unique (ψ g y).2 hy'' zψy
      exact absurd (by rw [hτ, hk, hl, hkl]) hne''
  · -- the two first images are glued along the sides `k + r f` and `l + r g`
    have hk : k' = k + r f := side_unique (β f x).2 hx' zβx
    have hl : l' = l + r g := side_unique (β g y).2 hy' zβy
    subst hk hl
    rcases T'.faceMap_eq_faceMap_iff.1 eψ with ⟨hτ, hψe⟩ |
      ⟨k'', l'', -, -, hx'', hy'', h1'', h2''⟩
    · have hkl : k + r f = l + r g := by
        refine side_unique (ψ g y).2 ?_ zψy
        rw [← hψe]
        exact zψx
      exact absurd (by rw [hτ, hkl]) hne'
    · have hk : k'' = k + r f := side_unique (ψ f x).2 hx'' zψx
      have hl : l'' = l + r g := side_unique (ψ g y).2 hy'' zψy
      subst hk
      rw [hl] at h1'' h2''
      have h1' : ((β g y : idealTriangle) : Fin 3 → ℝ) (l + r g) =
          ((β f x : idealTriangle) : Fin 3 → ℝ) (k + r f + 1) := h1'
      have h2' : ((β g y : idealTriangle) : Fin 3 → ℝ) (l + r g + 1) =
          ((β f x : idealTriangle) : Fin 3 → ℝ) (k + r f) := h2'
      have h1'' : ((ψ g y : idealTriangle) : Fin 3 → ℝ) (l + r g) =
          ((ψ f x : idealTriangle) : Fin 3 → ℝ) (k + r f + 1) := h1''
      have h2'' : ((ψ g y : idealTriangle) : Fin 3 → ℝ) (l + r g + 1) =
          ((ψ f x : idealTriangle) : Fin 3 → ℝ) (k + r f) := h2''
      refine T'.faceMap_eq_faceMap_iff.2 (Or.inr ⟨k + r f, l + r g, hne', hs',
        triangleSegment_eq_zero t zβx zψx, triangleSegment_eq_zero t zβy zψy, ?_, ?_⟩)
      · change (triangleSegment t (β g y) (ψ g y) : Fin 3 → ℝ) (l + r g) =
          (triangleSegment t (β f x) (ψ f x) : Fin 3 → ℝ) (k + r f + 1)
        rw [triangleSegment_apply, triangleSegment_apply, h1', h1'']
      · change (triangleSegment t (β g y) (ψ g y) : Fin 3 → ℝ) (l + r g + 1) =
          (triangleSegment t (β f x) (ψ f x) : Fin 3 → ℝ) (k + r f)
        rw [triangleSegment_apply, triangleSegment_apply, h2', h2'']

/-- **The face-wise straight-line homotopy.**  Let `Ψ` and `h` be two maps between spaces with
ideal triangulations `T` and `T'`, given on every face `f` of `T` by continuous self-maps
`β f` and `ψ f` of the ideal triangle followed by the face `τ f` of `T'`, where both `β f` and
`ψ f` send the side `k` of the triangle into the side `k + r f`.  Then `Ψ` and `h` are joined by
a homotopy which on every face is the straight-line homotopy from `β f` to `ψ f` in barycentric
coordinates. -/
theorem exists_homotopy_of_faceMap_comm (τ : F → F') (r : F → Fin 3) {Ψ h : S → S'}
    {β ψ : F → idealTriangle → idealTriangle} (hβc : ∀ f, Continuous (β f))
    (hψc : ∀ f, Continuous (ψ f))
    (hΨ : ∀ f x, Ψ (T.faceMap f x) = T'.faceMap (τ f) (β f x))
    (hh : ∀ f x, h (T.faceMap f x) = T'.faceMap (τ f) (ψ f x))
    (hβ : ∀ (f : F) (k : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) k = 0 →
      ((β f x : idealTriangle) : Fin 3 → ℝ) (k + r f) = 0)
    (hψ : ∀ (f : F) (k : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) k = 0 →
      ((ψ f x : idealTriangle) : Fin 3 → ℝ) (k + r f) = 0) :
    ∃ H : C(I × S, S'), (∀ x, H (0, x) = Ψ x) ∧ (∀ x, H (1, x) = h x) ∧
      ∀ (t : I) (f : F) (x : idealTriangle),
        H (t, T.faceMap f x) = T'.faceMap (τ f) (triangleSegment t (β f x) (ψ f x)) := by
  set Φ : I → F → idealTriangle → S' := fun t f x =>
    T'.faceMap (τ f) (triangleSegment t (β f x) (ψ f x)) with hΦdef
  have hglue : ∀ (t : I) (p q : (_ : F) × idealTriangle), SideGlued T.side p q →
      Φ t p.1 p.2 = Φ t q.1 q.2 := fun t p q hpq =>
    T.faceMap_triangleSegment_eq_of_sideGlued T' τ r hΨ hh hβ hψ t hpq
  have hcont : Continuous fun p : I × IdealRealization T.side =>
      IdealRealization.lift (Φ p.1) (hglue p.1) p.2 :=
    IdealRealization.continuous_lift_prod (Φ := Φ) hglue fun f =>
      (T'.continuous_faceMap (τ f)).comp (continuous_triangleSegment continuous_fst
        ((hβc f).comp continuous_snd) ((hψc f).comp continuous_snd))
  have hface : ∀ (t : I) (f : F) (x : idealTriangle),
      IdealRealization.lift (Φ t) (hglue t) (T.toHomeomorph.symm (T.faceMap f x)) =
        T'.faceMap (τ f) (triangleSegment t (β f x) (ψ f x)) := by
    intro t f x
    change IdealRealization.lift (Φ t) (hglue t) (T.toHomeomorph.symm (T.toHomeomorph
      (IdealRealization.mk T.side f x))) = _
    rw [T.toHomeomorph.symm_apply_apply, IdealRealization.lift_mk]
  refine ⟨⟨fun p => IdealRealization.lift (Φ p.1) (hglue p.1) (T.toHomeomorph.symm p.2),
    hcont.comp (continuous_fst.prodMk (T.toHomeomorph.symm.continuous.comp continuous_snd))⟩,
    fun z => ?_, fun z => ?_, hface⟩
  · obtain ⟨f, x, rfl⟩ := T.exists_faceMap_eq z
    change IdealRealization.lift (Φ 0) (hglue 0) (T.toHomeomorph.symm (T.faceMap f x)) = _
    rw [hface, triangleSegment_zero, hΨ]
  · obtain ⟨f, x, rfl⟩ := T.exists_faceMap_eq z
    change IdealRealization.lift (Φ 1) (hglue 1) (T.toHomeomorph.symm (T.faceMap f x)) = _
    rw [hface, triangleSegment_one, hh]

/-- Ideal triangulations that are isotopic face by face are face-homotopic: the isotopy is the
homotopy, and its stages, being homeomorphisms, keep the boundary edges. -/
theorem IsFaceIsotopic.isFaceHomotopic {S F E : Type*} [TopologicalSpace S]
    {T T' : IdealTriangulation S F E} {ρ : E ≃ E} {τ : F ≃ F} {r : F → Fin 3}
    (h : T.IsFaceIsotopic T' ρ τ r) : T.IsFaceHomotopic T' τ r := by
  obtain ⟨-, k, hk, -, hface⟩ := h
  obtain ⟨H, h0, h1, hH⟩ := Homeomorph.isotopic_iff.1 hk
  have h0' : ∀ x, H (0, x) = x := fun x => (h0 x).trans rfl
  refine ⟨H, h0', fun t e he x hx => ?_, fun f => ?_⟩
  · rw [← T.image_edgeSet_of_isHomeomorph H h0' hH he t]
    exact mem_image_of_mem _ hx
  · obtain ⟨ψ, hkψ, hψ⟩ := hface f
    exact ⟨ψ, ψ.continuous, fun x => (h1 _).trans (hkψ x), hψ⟩

end IdealTriangulation

end Surface
