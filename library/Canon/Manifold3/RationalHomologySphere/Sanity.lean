/-
Tests for rational homology 3-spheres and the order of their first homology.
-/
import Canon.AlgebraicTopology.BettiNumber
import Canon.Manifold3.RationalHomologySphere
import Canon.Manifold3.HomologySphere
import Canon.Manifold3.LensSpace
import Canon.Lemmas.FundamentalGroup.Abelianization
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Manifold3.LensSpace.Covering
import Canon.Lemmas.Manifold3.PoincareSphere
import Canon.Lemmas.Manifold3.ProjectiveSpace
import Canon.Lemmas.SingularHomology.Betti
import Canon.Lemmas.SingularHomology.HurewiczCyclic
import Canon.Lemmas.Topology.DoubledPoint
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-!
# Tests for rational homology 3-spheres

* The order of the first homology is the number of elements of the abelianised fundamental group:
  `1` for the 3-sphere and the Poincaré sphere, `2` for projective space, `p` for the lens space
  `L(p, q)`, `0` for `S¹ × S²`.
* Rational homology spheres: the orbit spaces of the finite groups of unit quaternions, among
  them projective space, which is no integral homology sphere.  The integral homology spheres are
  those of order `1`, and the first rational homology of a rational homology sphere vanishes.
* For a closed connected 3-manifold the condition is `b₁(M) = 0`.
* Not rational homology spheres: `S¹ × S²`, the 2-sphere and the 4-sphere, Euclidean space,
  `S² × [0, 1]`, the 3-sphere with a doubled point and the empty manifold.
-/

namespace Manifold3

namespace RationalHomologySphereSanity

open scoped Manifold Quaternion
open Metric AlgebraicTopology

universe u

/-- The order of the first homology of a path-connected space is the number of elements of its
abelianised fundamental group (Hurewicz). -/
theorem firstHomologyOrder_eq_card_abelianization (X : Type u) [TopologicalSpace X]
    [PathConnectedSpace X] (x : X) :
    firstHomologyOrder X = Nat.card (Abelianization (FundamentalGroup X x)) :=
  (Nat.card_congr (Hurewicz.hurewiczAddEquiv ULift.moduleEquiv x).toEquiv).symm.trans
    (Nat.card_congr Additive.toMul)

/-- The order of the first homology is a homeomorphism invariant. -/
theorem firstHomologyOrder_eq_of_homeomorph {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : firstHomologyOrder X = firstHomologyOrder Y :=
  Nat.card_congr (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).mapIso (TopCat.isoOfHomeo (X := TopCat.of X)
      (Y := TopCat.of Y) e)).toLinearEquiv.toEquiv

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- The order of the first homology of a rational homology sphere is positive. -/
theorem firstHomologyOrder_pos (h : IsRationalHomologySphere I M) : 0 < firstHomologyOrder M :=
  haveI := h.2.2.2.2.2
  Nat.card_pos

/-- The integral homology spheres are the rational homology spheres whose first homology has
order one. -/
theorem isIntegralHomologySphere_iff :
    IsIntegralHomologySphere I M ↔
      IsRationalHomologySphere I M ∧ firstHomologyOrder M = 1 := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨h1, h2, h3, h4, h5, Finite.of_subsingleton⟩, Nat.card_unique⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6⟩, h⟩
    exact ⟨h1, h2, h3, h4, h5, (Nat.card_eq_one_iff_unique.1 h).1⟩

/-- The first rational homology of a rational homology sphere vanishes. -/
theorem subsingleton_homology_one_rat {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (h : IsRationalHomologySphere I M) {A₀ : ModuleCat.{0} ℚ} (φ : A₀ ≃ₗ[ℚ] ℚ) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj A₀).obj
      (TopCat.of M)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
  obtain ⟨x⟩ := h5.toNonempty
  have : Finite (Additive (Abelianization (FundamentalGroup M x))) :=
    Finite.of_equiv _ (Hurewicz.hurewiczAddEquiv
      (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv x).symm.toEquiv
  have := Hurewicz.subsingleton_tensorProduct_of_isUnit_card (R := ℚ)
    (Additive (Abelianization (FundamentalGroup M x)))
    (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 Nat.card_pos.ne'))
  exact (Hurewicz.hurewiczLinearEquiv φ x).symm.subsingleton

/-- For a closed connected 3-manifold the condition is that the first Betti number vanishes. -/
theorem isRationalHomologySphere_iff_bettiNumber {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [BoundarylessManifold I M] [ConnectedSpace M] (h3 : Module.finrank ℝ E = 3) :
    IsRationalHomologySphere I M ↔ bettiNumber 1 M = 0 := by
  obtain ⟨n, hn⟩ := exists_isHomologyFinite_of_compactSpace I M
  have := hn.1 1
  rw [bettiNumber_eq_rank, Module.rank_eq_zero_iff_isTorsion]
  refine ⟨fun h => ?_, fun h => ⟨h3, inferInstance, inferInstance, inferInstance, inferInstance,
    Module.finite_of_fg_torsion _ h⟩⟩
  have := h.2.2.2.2.2
  exact fun x => ⟨⟨Nat.card _, mem_nonZeroDivisors_of_ne_zero
    (Nat.cast_ne_zero.2 Nat.card_pos.ne')⟩,
    (Nat.cast_smul_eq_nsmul ℤ _ x).trans card_nsmul_eq_zero'⟩

/-- A closed connected 3-manifold whose fundamental group has a finite abelianisation is a
rational homology sphere. -/
theorem isRationalHomologySphere_of_finite_abelianization (h3 : Module.finrank ℝ E = 3)
    [T2Space M] [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M] (x : M)
    [Finite (Abelianization (FundamentalGroup M x))] : IsRationalHomologySphere I M :=
  haveI := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
  haveI : Finite (Additive (Abelianization (FundamentalGroup M x))) :=
    Finite.of_equiv _ Additive.ofMul
  ⟨h3, inferInstance, inferInstance, inferInstance, inferInstance,
    Finite.of_equiv _ (Hurewicz.hurewiczAddEquiv ULift.moduleEquiv x).toEquiv⟩

/-! ### Values and examples -/

/-- The first homology of a simply connected space has order one. -/
theorem firstHomologyOrder_of_simplyConnectedSpace (X : Type u) [TopologicalSpace X]
    [SimplyConnectedSpace X] : firstHomologyOrder X = 1 :=
  haveI := Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace (X := X)
    (A₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) ULift.moduleEquiv
  Nat.card_unique

/-- The 3-sphere is a rational homology sphere of order one. -/
theorem isRationalHomologySphere_sphere :
    IsRationalHomologySphere (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      firstHomologyOrder (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = 1 := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact ⟨⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
      haveI := Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace
        (X := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
        ULift.moduleEquiv
      Finite.of_subsingleton⟩,
    firstHomologyOrder_of_simplyConnectedSpace _⟩

/-- The first homology of the Poincaré sphere, whose fundamental group has 120 elements, has
order one. -/
theorem firstHomologyOrder_poincareSphere : firstHomologyOrder PoincareSphere = 1 := by
  rw [firstHomologyOrder_eq_card_abelianization _ (PoincareSphere.mk 1)]
  exact Nat.card_unique

/-- The orbit space of the unit quaternions under a finite subgroup `G` is a rational homology
sphere whose order is that of the abelianisation of `G`. -/
theorem isRationalHomologySphere_sphereQuotient (G : Subgroup (sphere (0 : ℍ[ℝ]) 1)) [Finite G] :
    IsRationalHomologySphere (𝓡 3) (SphereQuotient G) ∧
      firstHomologyOrder (SphereQuotient G) = Nat.card (Abelianization G) := by
  obtain ⟨e⟩ := SphereQuotient.nonempty_fundamentalGroup_mulEquiv G (SphereQuotient.mk G 1)
  have := SphereQuotient.boundarylessManifold G
  have : Finite (Abelianization G) := Finite.of_surjective _ QuotientGroup.mk_surjective
  have : Finite (Abelianization (FundamentalGroup (SphereQuotient G) (SphereQuotient.mk G 1))) :=
    Finite.of_equiv _ e.abelianizationCongr.symm.toEquiv
  refine ⟨isRationalHomologySphere_of_finite_abelianization (by simp) (SphereQuotient.mk G 1),
    ?_⟩
  rw [firstHomologyOrder_eq_card_abelianization _ (SphereQuotient.mk G 1)]
  exact Nat.card_congr e.abelianizationCongr.toEquiv

/-- Projective space is a rational homology sphere of order two, not an integral one. -/
theorem isRationalHomologySphere_projectiveSpace :
    IsRationalHomologySphere (𝓡 3) (SphereQuotient Quaternion.signSubgroup) ∧
      firstHomologyOrder (SphereQuotient Quaternion.signSubgroup) = 2 ∧
      ¬ IsIntegralHomologySphere (𝓡 3) (SphereQuotient Quaternion.signSubgroup) := by
  obtain ⟨h, hcard⟩ := isRationalHomologySphere_sphereQuotient Quaternion.signSubgroup
  have hc : IsCyclic Quaternion.signSubgroup :=
    isCyclic_of_prime_card (hp := Fact.mk Nat.prime_two) Quaternion.card_signSubgroup
  let _ : CommGroup Quaternion.signSubgroup := IsCyclic.commGroup
  rw [Nat.card_congr (Abelianization.equivOfComm (H := Quaternion.signSubgroup)).symm.toEquiv,
    Quaternion.card_signSubgroup] at hcard
  exact ⟨h, hcard, fun hi => by simpa [hcard] using (isIntegralHomologySphere_iff.1 hi).2⟩

/-- The first homology of the lens space `L(p, q)` has order `p`. -/
theorem firstHomologyOrder_lensSpace (p : ℕ) (hp : 0 < p) (q : ℤ) (hpq : IsCoprime (p : ℤ) q) :
    firstHomologyOrder (LensSpace p q) = p := by
  obtain ⟨e⟩ := Hurewicz.nonempty_homologyOne_linearEquiv_zmod_of_cyclic
    (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
    (isQuotientMap_quotient_mk' (s := lensSetoid p q))
    (Circle.isPrimitiveRoot_exp_two_pi_div p hp.ne') hp hpq (fun x y => Quotient.eq)
  exact (Nat.card_congr e.toEquiv).trans (Nat.card_zmod p)

/-- The first homology of `S¹ × S²` is infinite, so the order is `0`, and `S¹ × S²` is not a
rational homology sphere. -/
theorem not_isRationalHomologySphere_circle_prod_sphere :
    firstHomologyOrder (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 0 ∧
      ¬ IsRationalHomologySphere ((𝓡 1).prod (𝓡 2))
        (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) (by norm_num)
  obtain ⟨p⟩ : Nonempty (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := inferInstance
  let f := (Circle.fundamentalGroupEquiv p.1).toMonoidHom.comp
    (FundamentalGroup.map (ContinuousMap.fst :
      C(Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Circle)) p)
  have hf : Function.Surjective (Abelianization.lift f) := fun a => by
    obtain ⟨g, hg⟩ := (Circle.fundamentalGroupEquiv p.1).surjective.comp
      (FundamentalGroup.map_fst_surjective p.1 p.2) a
    exact ⟨Abelianization.of g, hg⟩
  have := Infinite.of_surjective _ hf
  have h0 : firstHomologyOrder (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 0 := by
    rw [firstHomologyOrder_eq_card_abelianization _ p]
    exact Nat.card_eq_zero_of_infinite
  exact ⟨h0, fun h => (firstHomologyOrder_pos h).ne' h0⟩

/-! ### Non-examples -/

/-- The 2-sphere is not a rational homology 3-sphere. -/
theorem not_isRationalHomologySphere_sphere_two :
    ¬ IsRationalHomologySphere (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun h => by
  have := h.1
  simp at this

/-- The 4-sphere is not a rational homology 3-sphere. -/
theorem not_isRationalHomologySphere_sphere_four :
    ¬ IsRationalHomologySphere (𝓡 4) (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) := fun h => by
  have := h.1
  simp at this

/-- Euclidean space is not a rational homology sphere: it is not compact. -/
theorem not_isRationalHomologySphere_euclideanSpace :
    ¬ IsRationalHomologySphere (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := fun h =>
  (RealNormedSpace.noncompactSpace (EuclideanSpace ℝ (Fin 3))).noncompact_univ
    h.2.2.1.isCompact_univ

/-- `S² × [0, 1]` has a boundary, so it is not a rational homology sphere. -/
theorem not_isRationalHomologySphere_sphere_prod_Icc :
    ¬ IsRationalHomologySphere ((𝓡 2).prod (𝓡∂ 1))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Set.Icc (0 : ℝ) 1) := by
  intro h
  obtain ⟨p⟩ := h.2.2.2.2.1.toNonempty
  have hb := h.2.2.2.1
  have hempty := ModelWithCorners.Boundaryless.boundary_eq_empty
    (I := (𝓡 2).prod (𝓡∂ 1)) (M := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Set.Icc (0 : ℝ) 1)
  rw [ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc] at hempty
  have hp : (p.1, (⊥ : Set.Icc (0 : ℝ) 1)) ∈
      (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).prod {⊥, ⊤} :=
    ⟨Set.mem_univ _, by simp⟩
  rw [hempty] at hp
  exact hp

/-- The 3-sphere with a doubled point is not a rational homology sphere: it is not Hausdorff. -/
theorem not_isRationalHomologySphere_doubledPoint
    (N : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    [ChartedSpace (EuclideanSpace ℝ (Fin 3))
      (DoubledPoint (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) N)] :
    ¬ IsRationalHomologySphere (𝓡 3)
      (DoubledPoint (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) N) := by
  intro h
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  refine DoubledPoint.not_t2Space (fun hN => ?_) h.2.1
  have hu := IsClopen.eq_univ ⟨isClosed_singleton, hN⟩ (Set.singleton_nonempty N)
  exact (ne_neg_of_mem_unit_sphere ℝ N).symm (by simpa using Set.eq_univ_iff_forall.1 hu (-N))

/-- The empty manifold is not a rational homology sphere. -/
theorem not_isRationalHomologySphere_empty :
    ¬ @IsRationalHomologySphere _ _ _ _ _ (𝓡 3) Empty _ (ChartedSpace.empty _ _) := fun h =>
  h.2.2.2.2.1.toNonempty.elim (fun x => x.elim)

end RationalHomologySphereSanity

end Manifold3
