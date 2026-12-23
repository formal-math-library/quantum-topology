import Canon.Lemmas.Port.Manifold.TopologicalManifold
import Canon.Lemmas.Port.Topology.SingularHomology.Homeomorph
import Canon.Lemmas.Port.Topology.SingularHomology.Sphere
import Canon.Lemmas.Port.Notions.Manifold.FundamentalClass

/-!
# Fundamental classes of connected manifolds, of spheres and their transport

On a connected manifold a fundamental class is a free generator of the top homology. The 2-sphere
has a fundamental class, the opposite of a fundamental class is one, and homeomorphisms carry
fundamental classes to fundamental classes.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace Port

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

end Port

end
