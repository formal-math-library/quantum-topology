/-
The two-sphere in the complement of a real three-space in ℂ³.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.SphereGenerator
import Canon.Lemmas.SkeinCount.HoledSpace
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# The sphere about the missing imaginary part

* `SkeinsOnBranes.Holed.sphere`: the sphere of radius `1 / 2`.
* `SkeinsOnBranes.Holed.eq_zero_of_smul_sphereClass`: its class relative to `ℝ³` has infinite order.
-/

noncomputable section

open AlgebraicTopology CategoryTheory JHolomorphic Module Set Topology SingularSubdivision

namespace SkeinsOnBranes.Holed

/-- The Riemann sphere as the unit sphere of `ℝ³`. -/
def toUnitSphere : OnePoint ℂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])

/-- The imaginary part seen from the missing one. -/
def offset (z : Fin 3 → ℂ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun k => (z k).im - (Pi.single 0 1 : Fin 3 → ℝ) k

theorem continuous_offset : Continuous offset :=
  (PiLp.continuous_toLp 2 _).comp (by fun_prop)

theorem offset_ne_zero_iff {z : Fin 3 → ℂ} : offset z ≠ 0 ↔ z ∈ space := by
  refine not_congr ⟨fun h => funext fun k => sub_eq_zero.1 (congrFun (congrArg WithLp.ofLp h) k),
    fun h => PiLp.ext fun k => sub_eq_zero.2 (congrFun h k)⟩

/-- The imaginary point with given offset. -/
def lift (v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) : ℂ :=
  ((v k + (Pi.single 0 1 : Fin 3 → ℝ) k : ℝ) : ℂ) * Complex.I

theorem offset_lift (v : EuclideanSpace ℝ (Fin 3)) : offset (lift v) = v :=
  PiLp.ext fun k => by simp [offset, lift]

theorem toUnitSphere_ne_zero (p : OnePoint ℂ) : (toUnitSphere p).1 ≠ 0 :=
  Metric.ne_of_mem_sphere (toUnitSphere p).2 one_ne_zero

/-- The unit sphere about the missing imaginary part. -/
def sphere (p : OnePoint ℂ) : space :=
  ⟨lift (toUnitSphere p).1, offset_ne_zero_iff.1 ((offset_lift _).symm ▸ toUnitSphere_ne_zero p)⟩

theorem continuous_sphere : Continuous sphere := by
  refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
  have h : Continuous fun p => (toUnitSphere p).1 k :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
      (continuous_subtype_val.comp toUnitSphere.continuous)
  exact (Complex.continuous_ofReal.comp (h.add continuous_const)).mul continuous_const

/-- The direction of a point from the missing imaginary part. -/
def direction : C(space, OnePoint ℂ) where
  toFun z := toUnitSphere.symm ⟨‖offset z‖⁻¹ • offset z, mem_sphere_zero_iff_norm.2
    (norm_smul_inv_norm (𝕜 := ℝ) (offset_ne_zero_iff.2 z.2))⟩
  continuous_toFun := by
    have h : Continuous fun z : space => offset z := continuous_offset.comp continuous_subtype_val
    exact toUnitSphere.symm.continuous.comp (Continuous.subtype_mk
      ((h.norm.inv₀ fun z => norm_ne_zero_iff.2 (offset_ne_zero_iff.2 z.2)).smul h) _)

theorem direction_sphere (p : OnePoint ℂ) : direction (sphere p) = p := by
  refine (toUnitSphere.symm_apply_eq).2 (Subtype.ext ?_)
  show ‖offset (lift (toUnitSphere p).1)‖⁻¹ • offset (lift (toUnitSphere p).1) = _
  rw [offset_lift, mem_sphere_zero_iff_norm.1 (toUnitSphere p).2, inv_one, one_smul]

/-- The direction is constant on `ℝ³`. -/
theorem direction_real (x y : EuclideanSpace ℝ (Fin 3)) :
    direction (real x) = direction (real y) := by
  have h : offset (real x).1 = offset (real y).1 :=
    PiLp.ext fun k => by simp [offset, real, Flat.real_apply]
  exact congrArg toUnitSphere.symm (Subtype.ext (by show _ • _ = _ • _; rw [h]))

/-- The second homology of a space injects into that of the pair with a contractible part. -/
theorem injective_map_id {Y : Type} [TopologicalSpace Y] (L : Set Y) [ContractibleSpace L] :
    Function.Injective (relativeHomology.map ℤ (ContinuousMap.id Y) (subset_univ ∅) (subset_univ L)
      (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  obtain ⟨x, rfl⟩ := (relativeHomology.bijective_fromAbsolute_of_isEmpty ℤ
    (subset_univ (∅ : Set Y)) 2).2 c
  have hn : relativeHomology.fromAbsolute ℤ (univ : Set Y) ∅ (subset_univ _) 2 ≫
      relativeHomology.map ℤ (ContinuousMap.id Y) (subset_univ ∅) (subset_univ L)
        (mapsTo_univ _ _) (mapsTo_empty _ _) 2 =
      relativeHomology.fromAbsolute ℤ (univ : Set Y) L (subset_univ _) 2 := by
    rw [relativeHomology.fromAbsolute_naturality, restrictPair_id, singularChainMap_id,
      HomologicalComplex.homologyMap_id, Category.id_comp]
  obtain ⟨y, rfl⟩ := (relativeHomology.fromAbsolute_eq_zero_iff ℤ _ _ _ 2 x).1
    ((congrArg (fun f => f.hom x) hn).symm.trans hc)
  have : Subsingleton ((singularChainComplexB ℤ L).homology 2) :=
    subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ (ULift.{0} ℤ)) two_ne_zero L
  rw [Subsingleton.elim y 0, map_zero, map_zero]

/-- **The class of the sphere has infinite order**, also relative to `ℝ³`. -/
theorem eq_zero_of_smul_sphereClass {A : Set space} (hA : A ⊆ range real) {k : ℤ}
    (h : k • (relativeHomology.map ℤ (ContinuousMap.id space) (subset_univ ∅) (subset_univ A)
      (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom (sphereClass sphere) = 0) : k = 0 := by
  have hd : MapsTo direction A {direction (real 0)} := fun z hz => by
    obtain ⟨x, rfl⟩ := hA hz
    exact direction_real x 0
  have hc : ContractibleSpace ({direction (real 0)} : Set (OnePoint ℂ)) := inferInstance
  have h1 := congrArg (fun f => f.hom (sphereClass sphere)) ((relativeHomology.map_comp ℤ
    (ContinuousMap.id space) direction (subset_univ ∅) (subset_univ A)
      (subset_univ {direction (real 0)}) (mapsTo_univ _ _) (mapsTo_empty _ _) (mapsTo_univ _ _) hd
      2).symm.trans (relativeHomology.map_comp ℤ direction (ContinuousMap.id (OnePoint ℂ))
        (subset_univ ∅) (subset_univ ∅) (subset_univ {direction (real 0)}) (mapsTo_univ _ _)
        (mapsTo_empty _ _) (mapsTo_univ _ _) (mapsTo_empty _ _) 2))
  have h2 : (relativeHomology.map ℤ direction (subset_univ ∅) (subset_univ ∅) (mapsTo_univ _ _)
      (mapsTo_empty _ _) 2).hom (sphereClass sphere) = sphereClass id :=
    (SkeinCount.map_sphereClass direction continuous_sphere).trans
      (congrArg sphereClass (funext direction_sphere))
  have h3 := congrArg (relativeHomology.map ℤ direction (subset_univ A)
    (subset_univ {direction (real 0)}) (mapsTo_univ _ _) hd 2).hom h
  rw [map_zsmul, map_zero] at h3
  have h4 : (relativeHomology.map ℤ (ContinuousMap.id (OnePoint ℂ)) (subset_univ ∅)
      (subset_univ {direction (real 0)}) (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom
        (k • sphereClass id) = 0 := by
    rw [map_zsmul, ← h2]
    exact (congrArg (k • ·) h1.symm).trans h3
  have h5 := injective_map_id _ (h4.trans (map_zero _).symm)
  exact SkeinCount.bijective_zsmul_sphereClass.1 (h5.trans (zero_zsmul _).symm)

end SkeinsOnBranes.Holed
