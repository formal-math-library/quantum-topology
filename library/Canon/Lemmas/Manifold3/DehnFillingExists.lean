/-
Existence of Dehn fillings: solid tori can be glued to a space along disjoint parametrised tori.
-/
import Canon.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.DehnFillingBoundary
import Canon.Lemmas.Topology.GluedSpace

/-!
# Existence of Dehn fillings

* `Manifold3.isDehnFillingGluing_gluedSpace_sigma`: for pairwise disjoint tori in a space `N`,
  given as closed embeddings `φ i` of `S¹ × S¹`, the space obtained by gluing solid tori to `N`
  along the `φ i` comes with gluing maps, with the slopes `u ↦ φ i (u, 1)`;
  `Manifold3.exists_isDehnFillingGluing` says so without naming the space.
* `Manifold3.exists_isDehnFilling`: if moreover `N` is a 3-manifold and the tori lie in its
  boundary, this space is a Dehn filling of `N` along these tori with these slopes.
-/

open Set Metric Topology

universe u v

namespace Manifold3

open SolidTorusExtension

/-- Let `φ i` be closed embeddings of the torus `S¹ × S¹` into a space `N`, with disjoint images.
Take the disjoint union of `N` and of one solid torus `D² × S¹` for each `i`, and identify each
boundary point `(u, v)` of the `i`-th solid torus with `φ i (u, v)`. The inclusions of `N` and of
the solid tori are gluing maps: they attach the solid tori along the tori `φ i (S¹ × S¹)` with the
slopes `u ↦ φ i (u, 1)`. -/
theorem isDehnFillingGluing_gluedSpace_sigma {ι : Type*} [Finite ι] {N : Type*} [TopologicalSpace N]
    {φ : ι → Circle × Circle → N} (hφ : ∀ i, IsClosedEmbedding (φ i))
    (hdisj : ∀ i k, i ≠ k → Disjoint (range (φ i)) (range (φ k))) :
    IsDehnFillingGluing
      (GluedSpace.inl (fun x : Σ _ : ι, Circle × Circle => φ x.1 x.2)
        (fun x => (⟨x.1, torusToSolidTorus x.2⟩ : Σ _ : ι, closedBall (0 : ℂ) 1 × Circle)))
      (fun i x => GluedSpace.inr _ _ ⟨i, x⟩) (fun i => range (φ i)) (fun i u => φ i (u, 1)) := by
  have ha : IsClosedEmbedding fun x : Σ _ : ι, Circle × Circle => φ x.1 x.2 := by
    refine IsClosedEmbedding.of_continuous_injective_isClosedMap
      (continuous_sigma fun i => (hφ i).continuous) ?_ fun C hC => ?_
    · rintro ⟨i, x⟩ ⟨k, y⟩ h
      obtain rfl : i = k := by
        by_contra hne
        exact Set.disjoint_left.1 (hdisj i k hne) ⟨x, rfl⟩ ⟨y, h.symm⟩
      have hxy : x = y := (hφ i).injective h
      rw [hxy]
    · have : (fun x : Σ _ : ι, Circle × Circle => φ x.1 x.2) '' C =
          ⋃ i, φ i '' ((@Sigma.mk ι (fun _ => Circle × Circle) i) ⁻¹' C) := by
        ext y
        simp only [mem_image, mem_iUnion, mem_preimage, Sigma.exists]
      rw [this]
      exact isClosed_iUnion_of_finite fun i =>
        (hφ i).isClosedMap _ (isClosed_sigma_iff.1 hC i)
  have hb : IsClosedEmbedding fun x : Σ _ : ι, Circle × Circle =>
      (⟨x.1, torusToSolidTorus x.2⟩ : Σ _ : ι, closedBall (0 : ℂ) 1 × Circle) := by
    refine (continuous_sigma fun i => (IsClosedEmbedding.sigmaMk
      (σ := fun _ : ι => closedBall (0 : ℂ) 1 × Circle) (i := i)).continuous.comp
        isEmbedding_torusToSolidTorus.continuous).isClosedEmbedding ?_
    rintro ⟨i, x⟩ ⟨k, y⟩ h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj h
    exact congrArg (fun z => (⟨i, z⟩ : Σ _ : ι, Circle × Circle))
      (isEmbedding_torusToSolidTorus.injective (eq_of_heq h2))
  refine ⟨GluedSpace.isClosedEmbedding_inl ha hb,
    fun i => (GluedSpace.isClosedEmbedding_inr ha hb).comp IsClosedEmbedding.sigmaMk,
    fun i k hik => Set.disjoint_left.2 ?_, eq_univ_of_forall fun x => ?_, fun i => ?_,
    fun i => ?_, fun i u => (GluedSpace.inl_seam (⟨i, (u, 1)⟩ : Σ _ : ι, Circle × Circle)).symm⟩
  · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact hik (congrArg Sigma.fst
      (GluedSpace.inr_injective ha.injective hb.injective hy)).symm
  · rcases GluedSpace.exists_inl_or_inr x with ⟨p, rfl⟩ | ⟨⟨i, q⟩, rfl⟩
    · exact Or.inl ⟨p, rfl⟩
    · exact Or.inr (mem_iUnion.2 ⟨i, q, rfl⟩)
  · ext x
    constructor
    · rintro ⟨⟨p, rfl⟩, ⟨q, hq⟩⟩
      obtain ⟨⟨k, y⟩, hy1, hy2⟩ :=
        (GluedSpace.inl_eq_inr_iff ha.injective hb.injective).1 hq.symm
      obtain ⟨rfl, -⟩ := Sigma.mk.inj hy2
      exact ⟨p, ⟨y, hy1.symm⟩, rfl⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨⟨_, rfl⟩, ⟨torusToSolidTorus y,
        (GluedSpace.inl_seam (⟨i, y⟩ : Σ _ : ι, Circle × Circle)).symm⟩⟩
  · rw [← range_torusToSolidTorus]
    ext x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨φ i y, ⟨y, rfl⟩, GluedSpace.inl_seam (⟨i, y⟩ : Σ _ : ι, Circle × Circle)⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨torusToSolidTorus y, ⟨y, rfl⟩,
        (GluedSpace.inl_seam (⟨i, y⟩ : Σ _ : ι, Circle × Circle)).symm⟩

/-- Existence of gluings: given pairwise disjoint tori in a space `N`, parametrised by closed
embeddings `φ i` of `S¹ × S¹`, there is a space with gluing maps that attach solid tori to `N`
along these tori with the first circles `u ↦ φ i (u, 1)` as slopes: solid tori are glued to `N`
along the parametrisations. -/
theorem exists_isDehnFillingGluing {ι : Type u} [Finite ι] {N : Type v} [TopologicalSpace N]
    (φ : ι → Circle × Circle → N) (hφ : ∀ i, IsClosedEmbedding (φ i))
    (hdisj : ∀ i k, i ≠ k → Disjoint (range (φ i)) (range (φ k))) :
    ∃ (M : Type (max u v)) (_ : TopologicalSpace M) (j : N → M)
      (g : ι → closedBall (0 : ℂ) 1 × Circle → M),
      IsDehnFillingGluing j g (fun i => range (φ i)) (fun i u => φ i (u, 1)) :=
  ⟨_, _, _, _, isDehnFillingGluing_gluedSpace_sigma hφ hdisj⟩

/-- Existence of Dehn fillings: given pairwise disjoint tori in the boundary of a 3-manifold `N`,
parametrised by closed embeddings `φ i` of `S¹ × S¹`, there is a space obtained from `N` by Dehn
filling along these tori with the first circles `u ↦ φ i (u, 1)` as slopes: solid tori are glued
to `N` along the parametrisations. -/
theorem exists_isDehnFilling {ι : Type u} [Finite ι] {N : Type v} [TopologicalSpace N]
    (φ : ι → Circle × Circle → N) (hφ : ∀ i, IsClosedEmbedding (φ i))
    (hdisj : ∀ i k, i ≠ k → Disjoint (range (φ i)) (range (φ k)))
    (hN : TopManifold.IsTopologicalManifold 3 N)
    (hT : ∀ i, range (φ i) ⊆ TopManifold.boundary 3 N) :
    ∃ (M : Type (max u v)) (_ : TopologicalSpace M),
      IsDehnFilling N (fun i => range (φ i)) (fun i u => φ i (u, 1)) M := by
  obtain ⟨M, tM, j, g, h⟩ := exists_isDehnFillingGluing φ hφ hdisj
  exact ⟨M, tM, h.isDehnFilling_of_subset_boundary hN hT⟩

end Manifold3
