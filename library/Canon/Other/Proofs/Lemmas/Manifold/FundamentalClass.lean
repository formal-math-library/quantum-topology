import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Homeomorph
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Sphere
import Canon.Other.Proofs.Manifold.FundamentalClass

/-!
# Fundamental classes of connected manifolds, of spheres and their transport

On a connected manifold a fundamental class is a free generator of the top homology. The 2-sphere
has a fundamental class, the opposite of a fundamental class is one, and homeomorphisms carry
fundamental classes to fundamental classes.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace Canon

variable {n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- An empty space has no homology. -/
theorem subsingleton_singularHomology_of_isEmpty (n : ℕ) (X : Type) [TopologicalSpace X]
    [IsEmpty X] : Subsingleton (singularHomology n X) := by
  have : IsEmpty (TopCat.of X) := ‹_›
  refine ModuleCat.subsingleton_of_isZero ?_
  rcases eq_or_ne n 0 with rfl | hn
  · refine IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun i => isEmptyElim i))
      (singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ)
        (TopCat.of X))
  · exact isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} ℤ) n
      (ModuleCat.of ℤ ℤ) (TopCat.of X) hn

/-- On a connected closed manifold the fundamental classes are the free generators of the top
homology. -/
theorem isFundamentalClass_iff_bijective [ConnectedSpace X] {g : singularHomology n X} :
    IsFundamentalClass n X g ↔
      IsClosedTopologicalManifold n X ∧ Function.Bijective fun k : ℤ => k • g := by
  have hC : ∀ x : X, connectedComponent x = Set.univ := PreconnectedSpace.connectedComponent_eq_univ
  have hb := fun x : X => bijective_singularHomologyMap_subtype (n := n) (hC x)
  refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, fun x => ?_⟩⟩
  · obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨a, b, rfl, ha⟩ := h.2 x
    have : IsEmpty ((connectedComponent x)ᶜ : Set X) := by simp [hC x]
    have := subsingleton_singularHomology_of_isEmpty n ((connectedComponent x)ᶜ : Set X)
    rw [Subsingleton.elim b 0, map_zero, add_zero]
    exact (bijective_zsmul_map (hb x)).2 ha
  · obtain ⟨a, rfl⟩ := (hb x).2 g
    exact ⟨a, 0, by rw [map_zero, add_zero], (bijective_zsmul_map (hb x)).1 h.2⟩

/-- A fundamental class of a connected manifold generates the top homology freely. -/
theorem IsFundamentalClass.bijective [ConnectedSpace X] {g : singularHomology n X}
    (h : IsFundamentalClass n X g) : Function.Bijective fun k : ℤ => k • g :=
  (isFundamentalClass_iff_bijective.1 h).2

/-- A free generator of the top homology of a closed connected manifold is a fundamental class. -/
theorem IsClosedTopologicalManifold.isFundamentalClass [ConnectedSpace X]
    (hX : IsClosedTopologicalManifold n X) {g : singularHomology n X}
    (hg : Function.Bijective fun k : ℤ => k • g) : IsFundamentalClass n X g :=
  isFundamentalClass_iff_bijective.2 ⟨hX, hg⟩

/-- The opposite of a fundamental class is a fundamental class. -/
theorem IsFundamentalClass.neg {g : singularHomology n X} (h : IsFundamentalClass n X g) :
    IsFundamentalClass n X (-g) := by
  refine ⟨h.1, fun x => ?_⟩
  obtain ⟨a, b, rfl, ha⟩ := h.2 x
  exact ⟨-a, -b, by rw [map_neg, map_neg, neg_add],
    (bijective_zsmul_map (f := -AddMonoidHom.id _) neg_involutive.bijective).2 ha⟩

/-- A homeomorphism carries fundamental classes to fundamental classes. -/
theorem IsFundamentalClass.map_homeomorph {g : singularHomology n X}
    (h : IsFundamentalClass n X g) (φ : X ≃ₜ Y) :
    IsFundamentalClass n Y (singularHomologyMap n ⟨φ, φ.continuous⟩ g) := by
  have : T2Space X := h.1.t2Space
  have : SecondCountableTopology X := h.1.secondCountable
  have : CompactSpace X := h.1.compactSpace
  refine ⟨⟨φ.compactSpace, φ.t2Space, φ.symm.isEmbedding.isInducing.secondCountableTopology, ?_⟩,
    fun y => ?_⟩
  · rw [← image_manifoldInterior φ, h.1.interior_eq_univ, Set.image_univ, φ.surjective.range_eq]
  obtain ⟨x, rfl⟩ := φ.surjective y
  obtain ⟨a, b, rfl, ha⟩ := h.2 x
  have hC : φ '' connectedComponent x = connectedComponent (φ x) := by
    have := φ.image_connectedComponentIn (Set.mem_univ x)
    rwa [Set.image_univ, φ.surjective.range_eq, connectedComponentIn_univ,
      connectedComponentIn_univ] at this
  let eC := (φ.image (connectedComponent x)).trans (Homeomorph.setCongr hC)
  let eD := (φ.image (connectedComponent x)ᶜ).trans (Homeomorph.setCongr
    (show φ '' (connectedComponent x)ᶜ = (connectedComponent (φ x))ᶜ by
      rw [Set.image_compl_eq φ.bijective, hC]))
  refine ⟨singularHomologyMap n ⟨eC, eC.continuous⟩ a,
    singularHomologyMap n ⟨eD, eD.continuous⟩ b, ?_,
    (bijective_zsmul_map (bijective_singularHomologyMap_homeomorph n eC)).2 ha⟩
  simp only [map_add, ← singularHomologyMap_comp]
  rfl

/-- The round 2-sphere has a fundamental class. -/
theorem exists_isFundamentalClass_sphere :
    ∃ g : singularHomology 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      IsFundamentalClass 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) g := by
  obtain ⟨e⟩ := nonempty_singularHomology_sphere_equiv (E := EuclideanSpace ℝ (Fin 3)) (m := 1)
    finrank_euclideanSpace_fin
  have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPathConnected_iff_pathConnectedSpace.1 <| isPathConnected_sphere
      (Module.lt_rank_of_lt_finrank (by simp)) 0 zero_le_one
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine ⟨e.symm 1, IsClosedTopologicalManifold.isFundamentalClass ⟨inferInstance, inferInstance,
    inferInstance, manifoldInterior_eq_univ_of_chartedSpace⟩ ?_⟩
  have h : (fun k : ℤ => k • e.symm 1) = e.symm := by
    funext k
    rw [← map_zsmul, smul_eq_mul, mul_one]
  rw [h]
  exact e.symm.bijective

end Canon

end
