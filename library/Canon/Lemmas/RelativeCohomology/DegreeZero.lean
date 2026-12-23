/-
Classes of degree `0` are determined by their values at the points.
-/
import Canon.Lemmas.RelativeCohomology.ThomClassExamples
import Canon.Lemmas.RelativeCohomology.ThomMap

/-!
# Classes of degree `0` and the bundles of rank `0`

A class of `H^0(X, T; R)` whose pull-back to every point is zero is zero.  It follows that, over
any base, the unit class is the only class of the trivial bundle of rank `0` that restricts to
the unit class `e_0` on every fibre.

* `AlgebraicTopology.relativeCohomology.eq_zero_of_forall_map_const_eq_zero`.
* `Bundle.forall_map_fiberInclusion_eq_iff_unitClass`.
-/

open AlgebraicTopology

namespace AlgebraicTopology.relativeCohomology

/-- **A class of degree `0` is determined by its values at the points.**  A class of
`H^0(X, T; R)` whose pull-back to every point of `X` is zero is zero. -/
theorem eq_zero_of_forall_map_const_eq_zero (R : Type) [CommRing R] {X : Type}
    [TopologicalSpace X] {T : Set X} (x : relativeCohomology R X R T 0)
    (h : ∀ a : X, map R R 0 (ContinuousMap.const Unit a)
      (Set.mapsTo_empty _ _ : Set.MapsTo _ (∅ : Set Unit) T) x = 0) : x = 0 := by
  obtain ⟨ξ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [relativeCohomology.mk_eq_zero_iff, mem_relativeCoboundaries_zero_iff]
  funext v
  obtain ⟨a, rfl⟩ := SingularSimplex.exists_vertexAt v
  have ha := h a
  rw [relativeCohomology.map_mk_of_const R rfl (ContinuousMap.const Unit a) a (fun _ => rfl)]
    at ha
  exact (smul_unitClass_eq_zero_iff R rfl _).1 ha

end AlgebraicTopology.relativeCohomology

namespace Bundle

open AlgebraicTopology.relativeCohomology

variable (B : Type) [TopologicalSpace B]

/-- The classes of the trivial bundle of rank `0`, over any base, that restrict to `e_0` on every
fibre pair: the unit class only. -/
theorem forall_map_fiberInclusion_eq_iff_unitClass
    (u : relativeCohomology ℤ (TotalSpace (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ))) ℤ
      (deletedSpace (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ))) 0) :
    (∀ b : B, map ℤ ℤ 0 (fiberInclusion (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ)) b)
        (mapsTo_fiberInclusion (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ)) b) u =
      euclideanGenerator ℤ 0) ↔ u = unitClass ℤ (deletedSpace_trivial_fin_zero B) := by
  have hmap : ∀ b : B, map ℤ ℤ 0 (fiberInclusion (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ)) b)
      (mapsTo_fiberInclusion (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ)) b)
      (unitClass ℤ (deletedSpace_trivial_fin_zero B)) = euclideanGenerator ℤ 0 := fun b =>
    map_unitClass ℤ _ _ compl_zero_eq_empty_of_fin_zero (deletedSpace_trivial_fin_zero B)
  constructor
  · intro h
    refine sub_eq_zero.1 (eq_zero_of_forall_map_const_eq_zero ℤ _ fun p => ?_)
    have key : ∀ c : relativeCohomology ℤ (TotalSpace (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ))) ℤ
        (deletedSpace (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ))) 0,
        map ℤ ℤ 0 (ContinuousMap.const Unit p) (Set.mapsTo_empty _ _) c =
          map ℤ ℤ 0 (ContinuousMap.const Unit p.2)
            (Set.mapsTo_empty _ _ : Set.MapsTo _ (∅ : Set Unit) ({0}ᶜ : Set (Fin 0 → ℝ)))
            (map ℤ ℤ 0 (fiberInclusion (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ)) p.1)
              (mapsTo_fiberInclusion (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ)) p.1) c) := fun c =>
      (map_map ℤ ℤ 0 (fiberInclusion (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ)) p.1)
        (ContinuousMap.const Unit p.2) (mapsTo_fiberInclusion _ _ p.1) (Set.mapsTo_empty _ _) c
        (Set.mapsTo_empty _ _)).symm
    rw [map_sub, key u, key (unitClass ℤ (deletedSpace_trivial_fin_zero B)), h p.1, hmap p.1,
      sub_self]
  · intro h b
    rw [h, hmap]

end Bundle
