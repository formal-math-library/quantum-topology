/-
The product of two 2-spheres as a spin 4-manifold.
-/
import Canon.TopManifold.Spin
import Canon.Lemmas.RelativeCohomology.CupCover
import Canon.Lemmas.SingularCohomology.ClosedMayerVietoris
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.SingularHomology.SphereTopology
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.TopManifold.Basic
import Canon.Manifold.Orientation.Prod
import Canon.Manifold.Orientation.Sphere

/-!
# `S² × S²` is spin

The product is covered by two open sets on each of which the second factor carries the
cohomology.  So a class of degree two is a class pulled back from the second factor plus one
that is exact on both sets, and both squares vanish; the cross terms cancel modulo two.

## Main results

* `TopManifold.SphereProduct.isSpinFourManifold`: `S² × S²` is a spin 4-manifold.
-/

open CategoryTheory AlgebraicTopology Metric Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace TopManifold.SphereProduct

/-- The factor of the product: the unit sphere of `ℝ³`. -/
abbrev Factor : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Every point of `S² × S²` has a chart into `ℝ⁴`. -/
theorem exists_chart (p : Factor × Factor) :
    ∃ Ψ : OpenPartialHomeomorph (Factor × Factor) (EuclideanSpace ℝ (Fin 4)), p ∈ Ψ.source :=
  exists_chart_prod (k := 2) (m := 2) ⟨chartAt _ p.1, mem_chart_source _ _⟩
    ⟨chartAt _ p.2, mem_chart_source _ _⟩

/-- `S² × S²` is a 4-manifold. -/
theorem isTopologicalManifold : IsTopologicalManifold 4 (Factor × Factor) :=
  ⟨inferInstance, inferInstance, fun p => Or.inl (exists_chart p)⟩

/-- `S² × S²` has empty boundary. -/
theorem boundary_eq : boundary 4 (Factor × Factor) = ∅ :=
  boundary_eq_empty_of_forall_exists_chart exists_chart

/-- The sphere is connected and simply connected. -/
theorem simplyConnectedSpace_sphere : SimplyConnectedSpace Factor :=
  EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl

/-- `S² × S²` is simply connected. -/
theorem simplyConnectedSpace : SimplyConnectedSpace (Factor × Factor) :=
  have := simplyConnectedSpace_sphere
  SimplyConnectedSpace.prod

/-- `S² × S²` is connected. -/
theorem connectedSpace : ConnectedSpace (Factor × Factor) :=
  have := simplyConnectedSpace
  inferInstance

/-- `S² × S²` has no first homology. -/
theorem subsingleton_homologyOne : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Factor × Factor))) :=
  have := simplyConnectedSpace
  Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv

/-- A point of the sphere. -/
def pole : Factor := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The set of the pairs whose first point is not `v`. -/
def offPole (v : Factor) : Set (Factor × Factor) := ({v}ᶜ : Set Factor) ×ˢ univ

/-- These sets are open. -/
theorem isOpen_offPole (v : Factor) : IsOpen (offPole v) := isOpen_compl_singleton.prod isOpen_univ

/-- The poles give a cover. -/
theorem offPole_union : offPole pole ∪ offPole (-pole) = univ := by
  refine eq_univ_iff_forall.2 fun p => ?_
  by_cases h : p.1 = pole
  · exact Or.inr ⟨fun h' => (ne_neg_of_mem_unit_sphere ℝ pole) (h.symm.trans h'), trivial⟩
  · exact Or.inl ⟨h, trivial⟩

/-- Off a point of the first factor the slice through any other point is a homotopy
equivalence. -/
theorem exists_homotopyEquiv_slice (v : Factor) {a : Factor} (ha : a ≠ v) :
    ∃ h : ContinuousMap.HomotopyEquiv Factor (offPole v),
      h.toFun = ⟨fun x => ⟨(a, x), ha, trivial⟩, by fun_prop⟩ := by
  have := Metric.contractibleSpace_sphere_compl_singleton v
  obtain ⟨c, hc⟩ := id_nullhomotopic ({v}ᶜ : Set Factor)
  obtain ⟨γ⟩ := PathConnectedSpace.joined c (⟨a, ha⟩ : ({v}ᶜ : Set Factor))
  obtain ⟨K⟩ : (ContinuousMap.id ({v}ᶜ : Set Factor)).Homotopic (ContinuousMap.const _ ⟨a, ha⟩) :=
    hc.trans ⟨⟨⟨fun q => γ q.1, by fun_prop⟩, fun _ => γ.source, fun _ => γ.target⟩⟩
  let f : C(unitInterval × offPole v, ({v}ᶜ : Set Factor)) :=
    K.toContinuousMap.comp ⟨fun q => (q.1, ⟨q.2.1.1, q.2.2.1⟩), by fun_prop⟩
  refine ⟨⟨⟨fun x => ⟨(a, x), ha, trivial⟩, by fun_prop⟩,
    ⟨fun q => q.1.2, by fun_prop⟩, .refl _, .symm ⟨⟨⟨fun q => ⟨((f q).1, q.2.1.2), (f q).2,
      trivial⟩, by fun_prop⟩, fun q => ?_, fun q => ?_⟩⟩⟩, rfl⟩
  · exact Subtype.ext (Prod.ext (congrArg Subtype.val (K.apply_zero _)) rfl)
  · exact Subtype.ext (Prod.ext (congrArg Subtype.val (K.apply_one _)) rfl)

/-- A cocycle that vanishes on a slice is exact off a pole. -/
theorem exists_coboundary_eq_restrict (v : Factor) {a : Factor} (ha : a ≠ v)
    {φ : singularCochain (Factor × Factor) (ZMod 2) 2}
    (hφ : φ ∈ singularCocyclesB (ZMod 2) (Factor × Factor) (ZMod 2) 2)
    (h0 : singularCochainMap (ZMod 2) (ZMod 2) 2
      (⟨fun x => (a, x), by fun_prop⟩ : C(Factor, Factor × Factor))
      φ = 0) :
    ∃ ζ, singularCoboundary (ZMod 2) (offPole v) (ZMod 2) 1 ζ =
      singularCochainMap (ZMod 2) (ZMod 2) 2
        ((ContinuousMap.id (Factor × Factor)).restrict (offPole v)) φ := by
  obtain ⟨h, hh⟩ := exists_homotopyEquiv_slice v ha
  let b := singularCocycleMap (ZMod 2) (ZMod 2) 2
    ((ContinuousMap.id (Factor × Factor)).restrict (offPole v)) ⟨φ, hφ⟩
  have hb : (Submodule.Quotient.mk b : singularCohomologyB (ZMod 2) (offPole v) (ZMod 2) 2) = 0 :=
    (singularCohomologyB.bijective_map_of_homotopyEquiv h _ hh 2).1 (by
      refine (singularCohomologyB.map_mk _ _ _ _ b).trans ?_
      refine (congrArg Submodule.Quotient.mk ?_).trans (map_zero _).symm
      refine Subtype.ext ?_
      show singularCochainMap (ZMod 2) (ZMod 2) 2 _ (singularCochainMap (ZMod 2) (ZMod 2) 2 _ φ) = 0
      rw [← LinearMap.comp_apply, ← singularCochainMap_comp]
      exact h0)
  exact singularCohomologyB.mk_eq_zero_iff.1 hb

/-- Every class of degree two of the sphere is exact off each point. -/
theorem exists_coboundary_eq_restrict_sphere (v : Factor) {ψ : singularCochain Factor (ZMod 2) 2}
    (hψ : ψ ∈ singularCocyclesB (ZMod 2) Factor (ZMod 2) 2) :
    ∃ ζ, singularCoboundary (ZMod 2) ({v}ᶜ : Set Factor) (ZMod 2) 1 ζ =
      singularCochainMap (ZMod 2) (ZMod 2) 2
        ((ContinuousMap.id Factor).restrict ({v}ᶜ : Set Factor)) ψ := by
  have := Metric.contractibleSpace_sphere_compl_singleton v
  have h := subsingleton_singularCohomology_of_contractibleSpace (R := ZMod 2) (A := ZMod 2)
    (X := ({v}ᶜ : Set Factor)) (two_ne_zero : (2 : ℕ) ≠ 0)
  exact singularCohomologyB.mk_eq_zero_iff.1 (@Subsingleton.elim _ h (Submodule.Quotient.mk
    (singularCocycleMap (ZMod 2) (ZMod 2) 2 ((ContinuousMap.id Factor).restrict ({v}ᶜ : Set Factor))
      ⟨ψ, hψ⟩)) 0)

/-- The cup squares of `S² × S²` modulo two vanish. -/
theorem cup_self_mem {φ : singularCochain (Factor × Factor) (ZMod 2) 2}
    (hφ : φ ∈ singularCocyclesB (ZMod 2) (Factor × Factor) (ZMod 2) 2) :
    cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 φ φ ∈
      relativeCoboundaries (ZMod 2) (Factor × Factor) (ZMod 2) (∅ : Set (Factor × Factor)) 4 := by
  let m := LinearMap.mul (ZMod 2) (ZMod 2)
  obtain ⟨a, hap, han⟩ : ∃ a : Factor, a ≠ pole ∧ a ≠ -pole :=
    ⟨⟨EuclideanSpace.single 1 1, by simp⟩, fun h => by
      simpa [pole] using congrArg (fun x : Factor => x.1 1) h, fun h => by
      simpa [pole] using congrArg (fun x : Factor => x.1 1) h⟩
  let s : C(Factor, Factor × Factor) := ⟨fun x => (a, x), by fun_prop⟩
  let q : C(Factor × Factor, Factor) := ContinuousMap.snd
  let ψ := singularCocycleMap (ZMod 2) (ZMod 2) 2 s ⟨φ, hφ⟩
  let p := singularCocycleMap (ZMod 2) (ZMod 2) 2 q ψ
  have hψ0 : singularCochainMap (ZMod 2) (ZMod 2) 2 s (φ - p.1) = 0 := by
    rw [map_sub, sub_eq_zero]
    show _ = singularCochainMap (ZMod 2) (ZMod 2) 2 s (singularCochainMap (ZMod 2) (ZMod 2) 2 q ψ.1)
    rw [← LinearMap.comp_apply, ← singularCochainMap_comp]
    rfl
  have hc : φ - p.1 ∈ singularCocyclesB (ZMod 2) (Factor × Factor) (ZMod 2) 2 :=
    Submodule.sub_mem _ hφ p.2
  obtain ⟨ζ, hζ⟩ := exists_coboundary_eq_restrict pole hap hc hψ0
  obtain ⟨ξ, hξ⟩ := exists_coboundary_eq_restrict (-pole) han hc hψ0
  have hcc := cochainCup_mem_relativeCoboundaries_empty_of_cover m (isOpen_offPole pole)
    (isOpen_offPole (-pole)) offPole_union hc hζ hc hξ
  obtain ⟨ζ', hζ'⟩ := exists_coboundary_eq_restrict_sphere pole ψ.2
  obtain ⟨ξ', hξ'⟩ := exists_coboundary_eq_restrict_sphere (-pole) ψ.2
  have hψψ := cochainCup_mem_relativeCoboundaries_empty_of_cover m isOpen_compl_singleton
    isOpen_compl_singleton (eq_univ_iff_forall.2 fun x => by
      by_cases h : x = pole
      · exact Or.inr fun h' => (ne_neg_of_mem_unit_sphere ℝ pole) (h.symm.trans h')
      · exact Or.inl h) ψ.2 hζ' ψ.2 hξ'
  have hpp : cochainCup m 2 2 p.1 p.1 ∈
      relativeCoboundaries (ZMod 2) (Factor × Factor) (ZMod 2) (∅ : Set (Factor × Factor)) 4 := by
    obtain ⟨η, -, hη⟩ := mem_relativeCoboundaries_succ_iff.1 hψψ
    refine mem_relativeCoboundaries_succ_iff.2
      ⟨singularCochainMap (ZMod 2) (ZMod 2) 3 q η, mem_relativeCochains_empty _, ?_⟩
    rw [← singularCochainMap_singularCoboundary, hη]
    exact singularCochainMap_cochainCup q m 2 2 ψ.1 ψ.1
  have hcross := cochainCup_sub_mem_relativeCoboundaries m (S := (∅ : Set (Factor × Factor)))
    ⟨mem_relativeCochains_empty _, hc⟩ ⟨mem_relativeCochains_empty _, p.2⟩
  have hflip : m.flip = m := by
    ext
    rfl
  rw [hflip, show ((-1 : ℤ) ^ (2 * 2)) = 1 from rfl, one_smul] at hcross
  rw [cochainCup_eq_cochainCupAux] at hcc hpp hcross ⊢
  have hφeq : φ = (φ - p.1) + p.1 := (sub_add_cancel _ _).symm
  convert Submodule.add_mem _ (Submodule.add_mem _ hcc hpp) hcross using 1
  conv_lhs => rw [hφeq]
  simp only [map_add, LinearMap.add_apply]
  funext σ
  simp only [Pi.add_apply, Pi.sub_apply]
  have h2 : ∀ x y z w : ZMod 2, x + z + (w + y) = x + y + (w - z) := by decide
  exact h2 _ _ _ _

/-- The product of two spheres is orientable. -/
theorem nonempty_orientation : Nonempty (Orientation 4 (Factor × Factor)) := by
  have h := (Manifold.isOrientableB_iff_nonempty_orientation
    (I := (𝓡 2).prod (𝓡 2)) (M := Factor × Factor)).1
      ⟨(Manifold.sphereOrientation 2).prod (Manifold.sphereOrientation 2)⟩
  rwa [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) = 4 by simp]
    at h

/-- **`S² × S²` is a spin 4-manifold.** -/
theorem isSpinFourManifold : IsSpinFourManifold (Factor × Factor) := by
  have := connectedSpace
  refine ⟨isTopologicalManifold, inferInstance,
    nonempty_orientation, fun φ hφ => ?_⟩
  rw [boundary_eq] at hφ ⊢
  exact cup_self_mem hφ.2

end TopManifold.SphereProduct
