/-
Injectivity of the triangular decomposition passes from the glued space of the triangles of a
triangulation to the triangulated surface.
-/
import Canon.Lemmas.QuantumTrace.Naturality.Decomposition
import Canon.Lemmas.QuantumTrace.StatedTraceExists
import Canon.Lemmas.Surface.FlatComparison.Diffeomorph
import Canon.Lemmas.Surface.IdealRealization.MapSmooth

/-!
# The triangular decomposition: from the flat model to the surface

A smoothly triangulated surface is diffeomorphic to the glued space of its triangles, by an
orientation-preserving diffeomorphism which carries every triangle onto the corresponding face
(`Surface.IdealTriangulation.IsSmooth.exists_diffeomorph_idealRealization_faceMap`).  The
triangular decomposition of stated skein algebras is natural under such diffeomorphisms
(`Skein.IsTriangularDecomposition.injective_of_faceMap`).  So the triangular decomposition of a
smoothly triangulated surface, read on any smooth ideal triangle, is injective as soon as the
triangular decompositions of the glued spaces of triangles, read on the model triangle, are
injective.

The glued space of the triangles is taken in the universe of the surface, whatever the universe
of the index type of the faces: the faces are re-indexed by a type of that universe.

## Main results

* `Skein.IsTriangularDecomposition.injective_of_forall_ofSide`: the reduction of injectivity to
  glued spaces of triangles.
-/

open Function
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe u v t

namespace Skein

open Surface Surface.IdealTriangulation

variable {R : Type*} [CommRing R] {r : Rˣ}
  {S D : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o : Manifold.Orientation (𝓡∂ 2) S}
  {o' : Manifold.Orientation (𝓡∂ 2) D} {F : Type v} {E : Type t}
  {lam : IdealTriangulation S F E} {τ : IdealTriangulation D Unit (Fin 3)}
  {ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o' R r}

/-- **Injectivity of the triangular decomposition is a question about glued spaces of
triangles.**  Suppose that for every finite family of ideal triangles, indexed by a type of the
universe of the surface, with a labelling of their sides by the edges in which every label is
used, at most twice, the triangular decomposition of the stated skein algebra of the glued
space, for its triangulation by the triangles and read on the model triangle, is injective.
Then the triangular decomposition of every smooth ideal triangulation with these edges of a
surface of this universe, read on any smooth ideal triangle, is injective. -/
theorem IsTriangularDecomposition.injective_of_forall_ofSide
    (hρ : IsTriangularDecomposition lam τ ρ)
    (hflat : ∀ (ι : Type u) [Finite ι] (side : ι → Fin 3 → E) [hs : Fact (SideLeTwo side)]
      (hsurj : ∀ e, ∃ i k, side i k = e)
      (ρ₀ : StatedSkein (IdealRealization.orientation (side := side)) R r →ₐ[R]
        ⨂[R] _ : ι, StatedSkein ModelTriangle.orientation.{u} R r),
      IsTriangularDecomposition (ofSide side hsurj hs.out) ModelTriangle.triangulation.{u} ρ₀ →
        Injective ρ₀) :
    Injective ρ := by
  have hfin : Finite F := lam.finite_faces
  have : Fact (SideLeTwo lam.side) := ⟨lam.side_le_two⟩
  -- the faces re-indexed in the universe of the surface
  have : Small.{u} F := Countable.toSmall F
  let ε : Shrink.{u} F ≃ F := (equivShrink.{u} F).symm
  let side' : Shrink.{u} F → Fin 3 → E := fun i k => lam.side (ε i) k
  have hs' : Fact (SideLeTwo side') :=
    ⟨(show SideLeTwo lam.side from lam.side_le_two).comp_injective ε.injective⟩
  have hsurj' : ∀ e, ∃ i k, side' i k = e := fun e => by
    obtain ⟨f, k, h⟩ := lam.side_surjective e
    exact ⟨ε.symm f, k, by simpa [side'] using h⟩
  have hsm₁ : (ofSide side' hsurj' hs'.out).IsSmooth (𝓡∂ 2) IdealRealization.orientation :=
    ⟨finrank_euclideanSpace_fin, fun f =>
      ⟨IdealRealization.planeFace side' f,
        fun _ hp => IdealRealization.planeFace_of_mem f hp,
        IdealRealization.contMDiffOn_planeFace f,
        fun _ hp => IdealRealization.exists_basis_mfderivWithin_planeFace f hp⟩⟩
  have : Fintype (Shrink.{u} F) := Fintype.ofFinite _
  obtain ⟨ρ₁, hρ₁⟩ := exists_isTriangularDecomposition_of_isSmooth R r
    ModelTriangle.isSmooth_triangulation.{u} hsm₁
  have hinj₁ : Injective ρ₁ := hflat (Shrink.{u} F) side' hsurj' ρ₁ hρ₁
  -- the comparison of the glued space with the surface
  obtain ⟨Θ, hΘo, hΘf⟩ := hρ.1.exists_diffeomorph_idealRealization_faceMap
  let m : IdealRealization side' → IdealRealization lam.side :=
    IdealRealization.map ε ε.injective id fun _ _ => rfl
  let m' : IdealRealization lam.side → IdealRealization side' :=
    IdealRealization.map ε.symm ε.symm.injective id fun f k => by simp [side']
  have hmm' : ∀ z, m' (m z) = z := fun z => by
    obtain ⟨i, x, rfl⟩ := IdealRealization.exists_rep z
    simp [m, m']
  have hm'm : ∀ z, m (m' z) = z := fun z => by
    obtain ⟨f, x, rfl⟩ := IdealRealization.exists_rep z
    simp [m, m']
  have hms : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ m := IdealRealization.contMDiff_map _ _ _ _ _
  have hm's : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ m' := IdealRealization.contMDiff_map _ _ _ _ _
  have hmo : (IdealRealization.orientation (side := side')).Preserves
      (IdealRealization.orientation (side := lam.side)) m := IdealRealization.preserves_map _ _ _ _
  have hm'o : (IdealRealization.orientation (side := lam.side)).Preserves
      (IdealRealization.orientation (side := side')) m' := IdealRealization.preserves_map _ _ _ _
  refine hρ₁.injective_of_faceMap hρ ε (j := fun z => Θ (m z)) (k := fun s => m' (Θ.symm s))
    (fun z => by simp [hmm']) (fun s => by simp [hm'm]) (Θ.contMDiff.comp hms)
    (hm's.comp Θ.symm.contMDiff)
    (Manifold.Orientation.Preserves.comp hΘo hmo (Θ.contMDiff.mdifferentiable (by simp))
      (hms.mdifferentiable (by simp)))
    (Manifold.Orientation.Preserves.comp hm'o hΘo.diffeomorph_symm
      (hm's.mdifferentiable (by simp)) (Θ.symm.contMDiff.mdifferentiable (by simp)))
    (fun i => ?_) hinj₁
  obtain ⟨κ, hκ, -⟩ := hΘf (ε i)
  exact ⟨κ, fun x => hκ x⟩

end Skein
