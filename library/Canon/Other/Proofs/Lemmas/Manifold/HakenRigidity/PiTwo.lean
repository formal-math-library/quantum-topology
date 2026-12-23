import Canon.Other.Proofs.Lemmas.Manifold.Irreducible.Transport
import Canon.Other.Proofs.Lemmas.Manifold.Open.EuclideanSubset
import Canon.Other.Proofs.Lemmas.Manifold.PL.ManifoldAtlas
import Canon.Other.Proofs.Lemmas.Manifold.PL.RoundSphere
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Bicollar
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.SeparatingSphere
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.PolyhedralModel

/-!
# Irreducible 3-manifolds have trivial second homotopy

By the sphere theorem a non-trivial second homotopy group of a compact orientable 3-manifold gives
an essential embedded sphere with a bicollar, and in an irreducible manifold such a sphere bounds
a ball.

## Main results

* `Canon.IsIrreducible.subsingleton_piTwo`
-/

noncomputable section

open Set Metric Topology Geometry
open scoped Manifold ContDiff Topology.Homotopy

namespace Canon

/-- A map onto a sphere that bounds a ball is null-homotopic. -/
theorem nullhomotopic_of_boundsBall {Y M : Type*} [TopologicalSpace Y] [TopologicalSpace M]
    {g : C(Y, M)} {S : Set M} (hg : range g ⊆ S) (hS : BoundsBall S) : g.Nullhomotopic := by
  obtain ⟨f, hf, rfl⟩ := hS
  have hr : ∀ y, g y ∈ range f := fun y ↦ image_subset_range _ _ (hg (mem_range_self y))
  let q : C(Y, closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun y ↦ hf.toHomeomorph.symm ⟨g y, hr y⟩,
      hf.toHomeomorph.symm.continuous.comp (g.continuous.subtype_mk hr)⟩
  have hgq : g = (⟨f, hf.continuous⟩ : C(_, M)).comp q := ContinuousMap.ext fun y ↦
    (congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨g y, hr y⟩)).symm
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  rw [hgq]
  exact ((id_nullhomotopic _).comp_left q).comp_right _

/-- Trivial second homotopy passes along a homeomorphism. -/
theorem subsingleton_piTwo_of_homeomorph {K M : Type*} [TopologicalSpace K] [TopologicalSpace M]
    (e : K ≃ₜ M) {x : M} (h : Subsingleton (π_ 2 K (e.symm x))) : Subsingleton (π_ 2 M x) := by
  have key : ∀ u : Ω^ (Fin 2) M x, GenLoop.Homotopic u GenLoop.const := fun u ↦ by
    let v : Ω^ (Fin 2) K (e.symm x) :=
      ⟨(e.symm : C(M, K)).comp u.1, fun y hy ↦ congrArg e.symm (u.2 y hy)⟩
    obtain ⟨F⟩ := Quotient.exact (h.elim (Quotient.mk _ v) (Quotient.mk _ GenLoop.const))
    have h' : ((e : C(K, M)).comp v.1).HomotopicRel
        ((e : C(K, M)).comp (GenLoop.const : Ω^ (Fin 2) K (e.symm x)).1) (Cube.boundary (Fin 2)) :=
      ⟨F.compContinuousMap _⟩
    rw [show (e : C(K, M)).comp v.1 = u.1 from
        ContinuousMap.ext fun y ↦ e.apply_symm_apply (u.1 y),
      show (e : C(K, M)).comp (GenLoop.const : Ω^ (Fin 2) K (e.symm x)).1 =
          (GenLoop.const : Ω^ (Fin 2) M x).1 from
        ContinuousMap.ext fun _ ↦ e.apply_symm_apply x] at h'
    exact h'
  exact ⟨fun a b ↦ Quotient.inductionOn₂ a b fun u v ↦
    Quotient.sound ((key u).trans (key v).symm)⟩

/-- An irreducible orientable piecewise-linear 3-manifold has trivial second homotopy. -/
theorem IsIrreducible.subsingleton_piTwo_of_pl {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsPLManifold (𝓡∂ 3) M] (hirr : IsIrreducible M)
    (hor : IsOrientableManifold 3 M) (x : M) : Subsingleton (π_ 2 M x) := by
  by_contra hcon
  obtain ⟨X, _, _, p, E, _, _, _, K, ρ, P, S, h, j, hp, hS, hj⟩ :=
    SphereTheorem.exists_separatingSphere hor ⟨x, not_subsingleton_iff_nontrivial.1 hcon⟩
  obtain ⟨-, g, -, hinj, hrange⟩ := hS.exists_embedded_sphere hj
  refine hS.not_nullhomotopic hp hinj hrange (nullhomotopic_of_boundsBall hrange.subset
    (hirr.2 (ρ '' S) ?_ hS.isTwoSided_image))
  have : CompactSpace (plSphere 2) := isCompact_iff_compactSpace.1 (isCompact_plSphere 2)
  exact ⟨((Homeomorph.setCongr hrange).symm.trans
    (g.continuous.isClosedEmbedding hinj).isEmbedding.toHomeomorph.symm).trans
      (plSphereHomeomorph 2)⟩

/-- A compact irreducible orientable smooth 3-manifold has trivial second homotopy. -/
theorem IsIrreducible.subsingleton_piTwo {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hirr : IsIrreducible M) (hor : IsOrientableManifold 3 M) (x : M) :
    Subsingleton (π_ 2 M x) := by
  have : Nonempty M := ⟨x⟩
  obtain ⟨m, K, hK, hX, ⟨e⟩⟩ := exists_isPLManifoldSet_homeomorph M
  obtain ⟨_, _⟩ := hX.exists_isPLManifold hK
  exact subsingleton_piTwo_of_homeomorph e
    ((hirr.of_homeomorph e.symm).subsingleton_piTwo_of_pl (hor.of_homeomorph e.symm) _)

end Canon
