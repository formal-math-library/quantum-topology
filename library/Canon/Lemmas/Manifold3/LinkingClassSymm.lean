/-
In the 3-sphere the vanishing of the class of one component in the complement of another is
symmetric in the two components.
-/
import Canon.Manifold3.FiniteType
import Canon.Lemmas.Knot.SphereLinkingClass
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.TubeTwist
import Canon.Lemmas.Knot.TubePreservesOrientation

/-!
# The symmetry of the vanishing of linking classes in the 3-sphere

The class of the component `j` in the first homology of the complement of the component `i` is
the meridian raised to the linking number of the two components, and the meridian has infinite
order.  As the linking number is symmetric, so is the vanishing of the class.

## Main results

* `Manifold3.linkingHomology_eq_one_iff_sphereLinkingNumber`
* `Manifold3.linkingHomology_eq_one_symm`
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {n : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- In the 3-sphere a component is null-homologous in the complement of another one exactly when
their linking number is zero. -/
theorem linkingHomology_eq_one_iff_sphereLinkingNumber {i j : Fin n} (h : i ≠ j) :
    linkingHomology L h = 1 ↔ L.sphereLinkingNumber i j = 0 := by
  obtain ⟨T, -, hT, -⟩ :=
    Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere L isOpen_univ (Set.subset_univ _)
  have hpos := (Knot.Tube.preservesOrientation_sphere_iff T).1 hT i (0, 0)
  have : PathConnectedSpace ↥(Set.range (L i))ᶜ := L.pathConnectedSpace_compl_range_sphere i
  let δ : Path (linkingBase L h) (T.framingBase i) := PathConnectedSpace.somePath _ _
  have h1 := T.abelianization_component_eq_meridian_zpow h hpos (componentLoop L h)
    (T.meridianLoop i) δ (fun _ => rfl) (fun _ => rfl)
  have h2 : Abelianization.of (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (componentLoop L h)))) =
      MulEquiv.abelianizationCongr (FundamentalGroup.fundamentalGroupMulEquivOfPath δ)
        (linkingHomology L h) := rfl
  constructor
  · intro h3
    rw [h2, h3, map_one] at h1
    exact T.abelianization_meridian_zpow_injective_sphere i (T.meridianLoop i) (fun _ => rfl)
      (show _ ^ L.sphereLinkingNumber i j = _ ^ (0 : ℤ) by rw [← h1, zpow_zero])
  · intro h3
    rw [h3, zpow_zero, h2] at h1
    exact (EmbeddingLike.map_eq_one_iff).1 h1

/-- In the 3-sphere the vanishing of the class of one component in the complement of another one
is symmetric in the two. -/
theorem linkingHomology_eq_one_symm {i j : Fin n} (h : i ≠ j) (h1 : linkingHomology L h.symm = 1) :
    linkingHomology L h = 1 := by
  rw [linkingHomology_eq_one_iff_sphereLinkingNumber] at h1 ⊢
  rw [Knot.Link.sphereLinkingNumber_symm L i j]
  exact h1

end Manifold3

end
