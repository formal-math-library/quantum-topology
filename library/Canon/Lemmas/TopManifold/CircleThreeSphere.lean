/-
The product of the circle and the 3-sphere as a spin 4-manifold with a first homology class.
-/
import Canon.TopManifold.Spin
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.RelativeCohomology.CupComm
import Canon.Lemmas.SingularCohomology.TwoCocycleExact
import Canon.Lemmas.SingularHomology.CircleProductBound
import Canon.Lemmas.SingularHomology.FirstHomologyUnion
import Canon.Lemmas.SingularHomology.HurewiczCircle
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Lemmas.TopManifold.Basic
import Canon.Manifold.Orientation.Prod
import Canon.Manifold.Orientation.Sphere
import Canon.Surface.Torus

/-!
# The product of the circle and the 3-sphere

The closed 4-manifold `S¹ × S³` is spin, its second homology vanishes with every coefficients and
its first integral homology does not.

## Main results

* `TopManifold.CircleThreeSphere.subsingleton_homology_two`: no second homology.
* `TopManifold.CircleThreeSphere.nontrivial_integralH1`: some first homology.
* `TopManifold.CircleThreeSphere.isSpinFourManifold`, `TopManifold.CircleThreeSphere.boundary_eq`.
-/

open CategoryTheory AlgebraicTopology Set Metric SingularHomology
open scoped Manifold ContDiff

noncomputable section

namespace SingularHomology

/-- If a subset of `Z` is contractible, its product with a space without homology in degree `n`
has none either. -/
theorem subsingleton_subspaceHomology_univ_prod {R : Type} [CommRing R] (M : ModuleCat.{0} R)
    {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {J : Set Z} [ContractibleSpace J]
    {n : ℕ}
    (h : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).obj (TopCat.of X))) :
    Subsingleton (subspaceHomology M ((univ : Set X) ×ˢ J : Set (X × Z)) n) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit J
  let g : ContinuousMap.HomotopyEquiv (((univ : Set X) ×ˢ J : Set (X × Z))) X :=
    ((Homeomorph.Set.prod (univ : Set X) J).toHomotopyEquiv.trans
      ((Homeomorph.Set.univ X).toHomotopyEquiv.prodCongr e)).trans
      (Homeomorph.prodPUnit X).toHomotopyEquiv
  exact (singularHomologyLinearEquivOfHomotopyEquiv M n g).toEquiv.subsingleton

/-- The product with the circle of a space without first and second homology has no second
homology. -/
theorem subsingleton_homology_two_prod_circle {R : Type} [CommRing R] (M : ModuleCat.{0} R)
    (X : Type) [TopologicalSpace X]
    (h1 : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} R) 1).obj M).obj (TopCat.of X)))
    (h2 : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} R) 2).obj M).obj (TopCat.of X))) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} R) 2).obj M).obj
      (TopCat.of (X × UnitAddCircle))) := by
  let c : ℝ → UnitAddCircle := fun t => (t : UnitAddCircle)
  let W : Set ℝ → Set (X × UnitAddCircle) := fun s => (univ : Set X) ×ˢ (c '' s)
  have hW : ∀ a b : ℝ, IsOpen (W (Ioo a b)) := fun a b =>
    isOpen_univ.prod (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo)
  have hc : ∀ {s t : ℝ}, c s = c t ↔ ∃ m : ℤ, (m : ℝ) = s - t := by
    intro s t
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    simp [zsmul_eq_mul, eq_comm]
  -- the arcs (0, 1) and (-1/2, 1/2) meet in the disjoint arcs (0, 1/2) and (-1/2, 0)
  have hcap : W (Ioo 0 1) ∩ W (Ioo (-(1 / 2)) (1 / 2)) =
      W (Ioo 0 (1 / 2)) ∪ W (Ioo (-(1 / 2)) 0) := by
    ext ⟨x, q⟩
    simp only [W, mem_inter_iff, mem_union, mem_prod, mem_univ, true_and, mem_image, mem_Ioo]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, t, ht, hts⟩
      rcases lt_trichotomy t 0 with h | h | h
      · exact Or.inr ⟨t, ⟨ht.1, h⟩, hts⟩
      · obtain ⟨m, hm⟩ := hc.1 hts
        subst h
        have h1 : m < 0 := by exact_mod_cast (show (m : ℝ) < 0 by linarith)
        have h2 : -1 < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith)
        omega
      · exact Or.inl ⟨t, ⟨h, ht.2⟩, hts⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨⟨t, ⟨ht.1, by linarith⟩, rfl⟩, t, ⟨by linarith, ht.2⟩, rfl⟩
      · exact ⟨⟨t + 1, ⟨by linarith, by linarith⟩, hc.2 ⟨1, by simp⟩⟩,
          t, ⟨ht.1, by linarith⟩, rfl⟩
  have hcup : W (Ioo 0 1) ∪ W (Ioo (-(1 / 2)) (1 / 2)) = univ := by
    refine eq_univ_iff_forall.2 fun ⟨x, q⟩ => ?_
    obtain ⟨⟨t, ht⟩, rfl⟩ := (AddCircle.equivIco (1 : ℝ) 0).symm.surjective q
    rcases eq_or_lt_of_le ht.1 with h | h
    · exact Or.inr ⟨mem_univ _, t, ⟨by linarith, by linarith⟩, rfl⟩
    · exact Or.inl ⟨mem_univ _, t, ⟨h, by simpa using ht.2⟩, rfl⟩
  have hdisj : W (Ioo 0 (1 / 2)) ∩ W (Ioo (-(1 / 2)) 0) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro ⟨x, q⟩ ⟨⟨-, s, hs, rfl⟩, -, t, ht, hts⟩
    obtain ⟨m, hm⟩ := hc.1 hts
    have h1 : m < 0 := by exact_mod_cast (show (m : ℝ) < 0 by linarith [ht.2, hs.1])
    have h2 : -1 < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith [ht.1, hs.2])
    omega
  have hC : IsCoverSquare (W (Ioo 0 (1 / 2)) ∪ W (Ioo (-(1 / 2)) 0)) (W (Ioo 0 1))
      (W (Ioo (-(1 / 2)) (1 / 2))) univ := ⟨hW _ _, hW _ _, hcap, hcup⟩
  have hD : IsCoverSquare (∅ : Set (X × UnitAddCircle)) (W (Ioo 0 (1 / 2)))
      (W (Ioo (-(1 / 2)) 0)) (W (Ioo 0 (1 / 2)) ∪ W (Ioo (-(1 / 2)) 0)) :=
    ⟨hW _ _, hW _ _, hdisj, rfl⟩
  have := contractibleSpace_image_Ioo (a := (0 : ℝ)) (b := 1 / 2) (by norm_num) (by norm_num)
  have := contractibleSpace_image_Ioo (a := (0 : ℝ)) (b := 1) (by norm_num) (by norm_num)
  have := contractibleSpace_image_Ioo (a := (-(1 / 2) : ℝ)) (b := 1 / 2) (by norm_num)
    (by norm_num)
  have := contractibleSpace_image_Ioo (a := (-(1 / 2) : ℝ)) (b := 0) (by norm_num) (by norm_num)
  have : Subsingleton (subspaceHomology M (W (Ioo 0 1)) (1 + 1)) :=
    subsingleton_subspaceHomology_univ_prod M h2
  have : Subsingleton (subspaceHomology M (W (Ioo (-(1 / 2)) (1 / 2))) (1 + 1)) :=
    subsingleton_subspaceHomology_univ_prod M h2
  have : Subsingleton (subspaceHomology M (W (Ioo 0 (1 / 2))) (0 + 1)) :=
    subsingleton_subspaceHomology_univ_prod M h1
  have : Subsingleton (subspaceHomology M (W (Ioo (-(1 / 2)) 0)) (0 + 1)) :=
    subsingleton_subspaceHomology_univ_prod M h1
  have : Subsingleton (subspaceHomology M (∅ : Set (X × UnitAddCircle)) 0) := by
    have : IsEmpty ((∅ : Set (X × UnitAddCircle)) : Type) := isEmpty_coe_sort.2 rfl
    exact (singularHomologyZeroLinearEquivOfTotallyDisconnected M _).toEquiv.subsingleton
  have : Subsingleton
      (subspaceHomology M (W (Ioo 0 (1 / 2)) ∪ W (Ioo (-(1 / 2)) 0)) 1) :=
    hD.subsingleton_succ M 0
  have := hC.subsingleton_succ M 1
  exact (univHomologyEquiv M 2).symm.toEquiv.subsingleton

end SingularHomology

namespace TopManifold

/-- The product of the circle and the unit sphere of `ℝ⁴`. -/
abbrev CircleThreeSphere : Type := Circle × sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1

namespace CircleThreeSphere

/-- The second homology of `S¹ × S³` vanishes with every coefficients. -/
theorem subsingleton_homology_two {R : Type} [CommRing R] (M : ModuleCat.{0} R) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} R) 2).obj M).obj
      (TopCat.of CircleThreeSphere)) := by
  have := subsingleton_homology_two_prod_circle M (sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)
    (subsingleton_singularHomology_sphere one_ne_zero (by omega))
    (subsingleton_singularHomology_sphere two_ne_zero (by omega))
  exact (singularHomologyLinearEquivOfHomeomorph M 2
    ((Homeomorph.prodComm Circle (sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)).trans
      ((Homeomorph.refl _).prodCongr
        (AddCircle.homeomorphCircle one_ne_zero).symm))).toEquiv.subsingleton

/-- The first integral homology of `S¹ × S³` is not zero: it maps onto that of the circle. -/
theorem nontrivial_integralH1 : Nontrivial (integralH1 CircleThreeSphere) := by
  obtain ⟨x₀⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have : Nontrivial (integralH1 Circle) :=
    (Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)).toEquiv.nontrivial
  exact (integralH1.surjective_map_of_comp_homotopic_id
    (f := (ContinuousMap.fst : C(CircleThreeSphere, Circle)))
    (g := (ContinuousMap.id Circle).prodMk (ContinuousMap.const _ x₀)) (.refl _)).nontrivial

/-- The boundary of `S¹ × S³` is empty. -/
theorem boundary_eq : boundary 4 CircleThreeSphere = ∅ :=
  boundary_eq_empty_of_forall_exists_chart fun p => exists_chart_prod (k := 1) (m := 3)
    (exists_chart_circle p.1) ⟨chartAt (EuclideanSpace ℝ (Fin 3)) p.2, mem_chart_source _ _⟩

/-- The product of the circle and the 3-sphere is orientable. -/
theorem nonempty_orientation : Nonempty (Orientation 4 CircleThreeSphere) := by
  have h := (Manifold.isOrientableB_iff_nonempty_orientation
    (I := (𝓡 1).prod (𝓡 3)) (M := CircleThreeSphere)).1
      ⟨Surface.circleOrientation.prod (Manifold.sphereOrientation 3)⟩
  rwa [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) = 4 by simp]
    at h

/-- The product of the circle and the 3-sphere is a closed spin 4-manifold. -/
theorem isSpinFourManifold : IsSpinFourManifold CircleThreeSphere := by
  refine ⟨isTopologicalManifold_of_forall_exists_euclidean_chart fun p =>
    exists_chart_prod (k := 1) (m := 3) (exists_chart_circle p.1)
      ⟨chartAt (EuclideanSpace ℝ (Fin 3)) p.2, mem_chart_source _ _⟩,
    inferInstance, nonempty_orientation, fun φ hφ => ?_⟩
  have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) 0 zero_le_one)
  have h2 : Subsingleton ((singularChainsOver (ZMod 2) CircleThreeSphere).homology 2) :=
    subsingleton_homology_two (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)))
  have : Module.Projective (ZMod 2) ((singularChainsOver (ZMod 2) CircleThreeSphere).homology 1) :=
    Module.Projective.of_free
  obtain ⟨ψ, hψ⟩ := exists_singularCoboundary_eq_of_homology_two (ZMod 2)
    CircleThreeSphere (ZMod 2) h2 hφ.2
  have hφ' : φ ∈ relativeCoboundaries (ZMod 2) CircleThreeSphere (ZMod 2) (∅ : Set _) 2 := by
    refine mem_relativeCoboundaries_succ_iff.2 ⟨ψ, ?_, hψ⟩
    rw [mem_relativeCochains_iff_forall]
    exact fun σ hσ => (hσ (Classical.arbitrary _)).elim
  obtain ⟨θ, hθ, h⟩ := exists_coboundaryTo_eq_cochainCup_left
    (LinearMap.mul (ZMod 2) (ZMod 2)) hφ' hφ
  exact mem_relativeCoboundaries_iff.2 ⟨θ, hθ.2, h⟩

end CircleThreeSphere

end TopManifold
