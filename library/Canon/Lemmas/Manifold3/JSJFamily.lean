/-
Families of tori in the thickened torus: the empty family and the families of level tori.
-/
import Canon.Lemmas.Manifold3.EmptyFamily
import Canon.Lemmas.Manifold3.SeifertProduct
import Canon.Lemmas.Manifold3.ThickenedTorus
import Canon.Lemmas.Manifold3.VerticalAnnulus

/-!
# Level tori of the thickened torus as geometric decompositions

The thickened torus `T² × [0, 1]`, in the form `(S¹ × [0, 1]) × S¹`, is Seifert fibred, so the
empty family of tori is a geometric decomposition of it, and so is every finite family of level
tori `T² × {t}` with `0 < t < 1`: the slabs between consecutive levels are Seifert fibred.

* `Manifold3.isGeometricDecomposition_empty_of_seifertFibration`: the empty family in a connected
  Seifert fibred space.
* `Manifold3.ThickenedTorus.isGeometricDecomposition_empty`: the empty family in the thickened
  torus.
* `Manifold3.ThickenedTorus.isGeometricDecomposition_image_levelTorus`: finite families of level
  tori.
* `Manifold3.ThickenedTorus.isGeometricDecomposition_singleton_levelTorus_half`: the level
  torus at height `1 / 2`.
-/

open Set

namespace Manifold3

/-- The empty family of tori is a geometric decomposition of a connected space that carries a
Seifert fibration. -/
theorem isGeometricDecomposition_empty_of_seifertFibration {M : Type*} [TopologicalSpace M]
    [PreconnectedSpace M] (S : SeifertFibration M) :
    IsGeometricDecomposition (∅ : Set (Set M)) := by
  rw [isGeometricDecomposition_empty_iff_forall_connectedComponent]
  intro x
  left
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  exact ⟨S.map (Homeomorph.Set.univ M).symm⟩

namespace ThickenedTorus

/-- The empty family of tori is a geometric decomposition of the thickened torus, which is
Seifert fibred by the circles `{x} × S¹`. -/
theorem isGeometricDecomposition_empty :
    IsGeometricDecomposition (∅ : Set (Set ((Circle × Icc (0 : ℝ) 1) × Circle))) :=
  isGeometricDecomposition_empty_of_seifertFibration
    (SeifertFibration.prodCircle hasDiscNhds_annulus isOrientableManifold)

/-- Every finite family of level tori `T² × {t}`, `0 < t < 1`, is a geometric decomposition of
the thickened torus: the pieces are the slabs between consecutive levels. -/
theorem isGeometricDecomposition_image_levelTorus {s : Set ℝ} (hs : s.Finite)
    (h : s ⊆ Ioo 0 1) : IsGeometricDecomposition (levelTorus '' s) := by
  refine ⟨hs.image _, ?_, ?_, fun x _ => Or.inl ?_⟩
  · rintro _ ⟨t, -, rfl⟩ _ ⟨t', -, rfl⟩ hne
    exact disjoint_graphTorus fun _ htt => hne (congrArg levelTorus htt)
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨⟨graphTorusHomeomorph continuous_const fun _ => ⟨(h ht).1.le, (h ht).2.le⟩⟩,
      isTwoSided_graphTorus continuous_const fun _ => h ht,
      (isLoopIncompressible_graphTorus continuous_const
        fun _ => ⟨(h ht).1.le, (h ht).2.le⟩).isIncompressible_of_torus
        isTopologicalManifold_annulus_prod_circle
        ⟨graphTorusHomeomorph continuous_const fun _ => ⟨(h ht).1.le, (h ht).2.le⟩⟩⟩
  · have h1 := sUnion_image_levelTorus s
    have h2 := nonempty_seifertFibration_piece (isClosed_levels hs.isClosed) x
    rw [← h1] at h2
    exact h2

/-- The level torus `T² × {1 / 2}` alone is a geometric decomposition of the thickened torus: it
cuts it into two thickened tori. -/
theorem isGeometricDecomposition_singleton_levelTorus_half :
    IsGeometricDecomposition {levelTorus (1 / 2)} := by
  have h := isGeometricDecomposition_image_levelTorus (finite_singleton (1 / 2 : ℝ)) (by
    rintro t rfl
    constructor <;> norm_num)
  rwa [image_singleton] at h

end ThickenedTorus

end Manifold3
