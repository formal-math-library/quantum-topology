/-
A topological ideal triangulation of a smooth oriented surface of finite type can be replaced by
a smooth one with the same sides.
-/
import Canon.Lemmas.Manifold.GlueOpenPartition
import Canon.Lemmas.Surface.IdealTriangulation.CongrDiffeomorph
import Canon.Lemmas.Surface.IdealTriangulation.GlueSide
import Canon.Lemmas.Surface.PuncturedClassification

/-!
# Smooth ideal triangulations with prescribed sides

An ideal triangulation in the sense of `Surface.IdealTriangulation` is topological: a
homeomorphism from a glued space of ideal triangles onto the surface.  The glued space is itself
a smooth oriented surface, triangulated smoothly by its own triangles.  If the components of the
surface are of finite type, the glued space is diffeomorphic to the surface, component by
component, since two smooth oriented surfaces of the same type `(g, 0, p)` are diffeomorphic by
an orientation-preserving diffeomorphism (`Surface.exists_diffeomorph_of_isOfType_punctured`).
Its triangulation is carried to a smooth ideal triangulation of the surface with the same
labelling of the sides as the given one.

## Main results

* `Surface.exists_diffeomorph_of_homeomorph_of_forall_isOfType`: homeomorphic smooth oriented
  surfaces whose components are of finite type are diffeomorphic by an orientation-preserving
  diffeomorphism.
* `Surface.IdealTriangulation.exists_isSmooth_side_eq`: a smooth ideal triangulation with the
  sides of a given topological one.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace Module

universe u v w

noncomputable section

namespace Surface

/-- **From a homeomorphism to a diffeomorphism, component by component.**  Let `X` and `S` be
homeomorphic smooth oriented surfaces, with or without boundary in their charts, such that every
connected component of `S` is of some type `(g, 0, p)`: a closed orientable surface with
finitely many points removed.  Then there is an orientation-preserving diffeomorphism from `X`
onto `S`. -/
theorem exists_diffeomorph_of_homeomorph_of_forall_isOfType
    {X : Type v} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    [IsManifold (𝓡∂ 2) ∞ X] {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (oX : Manifold.Orientation (𝓡∂ 2) X) (o : Manifold.Orientation (𝓡∂ 2) S) (h : X ≃ₜ S)
    (hS : ∀ x : S, ∃ g p : ℕ, IsOfType (connectedComponent x) g 0 p) :
    ∃ Φ : X ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S, oX.Preserves o Φ := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  -- the components of `S` and their preimages in `X`
  have hopen : ∀ c : ConnectedComponents S, IsOpen (ConnectedComponents.mk ⁻¹' {c} : Set S) := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [connectedComponents_preimage_singleton]
    exact isOpen_connectedComponent
  let W : ConnectedComponents S → Opens S := fun c => ⟨ConnectedComponents.mk ⁻¹' {c}, hopen c⟩
  let V : ConnectedComponents S → Opens X := fun c => ⟨h ⁻¹' (W c : Set S),
    (W c).isOpen.preimage h.continuous⟩
  have hV : ∀ x : X, ∃! c, x ∈ V c :=
    fun x => ⟨ConnectedComponents.mk (h x), rfl, fun c hc => Eq.symm hc⟩
  have hW : ∀ y : S, ∃! c, y ∈ W c :=
    fun y => ⟨ConnectedComponents.mk y, rfl, fun c hc => Eq.symm hc⟩
  have key : ∀ c, ∃ e : V c ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ W c,
      (oX.restrictOpens (V c)).Preserves (o.restrictOpens (W c)) e := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨g, p, hgp⟩ := hS x
    have hWset : (W (ConnectedComponents.mk x) : Set S) = connectedComponent x :=
      connectedComponents_preimage_singleton
    have hWt : IsOfType (W (ConnectedComponents.mk x)) g 0 p :=
      IsOfType.of_homeomorph hgp (Homeomorph.setCongr hWset.symm)
    have hVt : IsOfType (V (ConnectedComponents.mk x)) g 0 p :=
      IsOfType.of_homeomorph hWt (h.subtype fun _ => Iff.rfl).symm
    exact exists_diffeomorph_of_isOfType_punctured _ _ hVt hWt
  choose e he using key
  obtain ⟨Φ, hΦ, -⟩ := Manifold.exists_diffeomorph_of_open_partition oX o V W hV hW e he
  exact ⟨Φ, hΦ⟩

namespace IdealTriangulation

/-- **A smooth ideal triangulation with the sides of a topological one.**  Let `Δ` be an ideal
triangulation of a smooth oriented surface `S` whose connected components are of finite type,
each of some type `(g, 0, p)`.  Then `S` has an ideal triangulation with the same faces, the same
edges and the same labelling of the sides as `Δ` which is smooth and compatible with the
orientation: the glued space of the triangles of `Δ`, a smooth oriented surface triangulated by
its own triangles, is homeomorphic to `S`, hence diffeomorphic to it. -/
theorem exists_isSmooth_side_eq {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) {F : Type v} {E : Type w}
    (Δ : IdealTriangulation S F E)
    (hS : ∀ x : S, ∃ g p : ℕ, IsOfType (connectedComponent x) g 0 p) :
    ∃ lam : IdealTriangulation S F E, lam.side = Δ.side ∧ lam.IsSmooth (𝓡∂ 2) o := by
  have : Fact (SideLeTwo Δ.side) := ⟨Δ.sideLeTwo⟩
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_homeomorph_of_forall_isOfType
    IdealRealization.orientation o Δ.toHomeomorph hS
  exact ⟨(ofSideEquiv Δ.side (Equiv.refl F) Δ.finite_faces Δ.side_surjective Δ.sideLeTwo).congr
    Φ.toHomeomorph, rfl,
    (isSmooth_ofSideEquiv Δ.finite_faces Δ.side_surjective).congr_diffeomorph Φ hΦ⟩

end IdealTriangulation

end Surface
