/-
A face is linear in the product of the factors.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.GraphPointFactors
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.StratumIntegrable

/-!
# Linearity of the faces inside

If in all straight coordinates the product of a list of factors is a fixed combination of the
products of other lists, then so is the face of a cluster at an interior point and its integral.

## Main results

* `QuantisationTheory.BVBFV.interiorClusterFace_eq_sum`: the face at a configuration of distinct
  points.
* `QuantisationTheory.BVBFV.stratumFace_eq_sum`: **the integral of the face.**

This file contains lemmas and auxiliary definitions only.
-/

open Filter Function MeasureTheory Module Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n k m : ℕ} {P : PolarisedManifold n}

/-- The base of straight coordinates at distinct points off the boundary is such a point. -/
theorem straightBase_mem_interior {x : Fin k → P.M} {y : Fin m → P.N} (hx : Injective x)
    (hy : Injective y) (hxi : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) :
    straightBase P x y ∈ straightInterior P x y := by
  refine ⟨⟨straightBase_mem_region P x y, fun b => ?_, ?_, ?_⟩, fun v => ?_⟩
  · rw [straightBoundary_straightBase]
    exact mem_extChartAt_source _
  · rwa [straightBulk_straightBase]
  · rwa [straightBoundary_straightBase]
  · exact lt_of_le_of_ne (configurationPosition_nonneg (straightBase_mem_region P x y) (Sum.inl v))
      fun h => ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hxi v)
        ((Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (by simp)).2 h.symm)

/-- At their base straight coordinates reach every tangent vector. -/
theorem surjective_straightTangent_base (x : Fin k → P.M) (y : Fin m → P.N) :
    Surjective (straightTangent P x y (straightBase P x y)) := fun w => by
  have hb : ∀ b, ∃ v, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (boundaryParam P (y b))
      ((straightBase P x y).2 b) v = w.2 b := fun b => by
    obtain ⟨v, hv⟩ := ((Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2
      (det_mfderiv_boundaryParam_ne_zero (P := P) (y := y b)
        ((straightBase_mem_region P x y).2 b)).isUnit)).surjective (w.2 b)
    exact ⟨v, hv⟩
  choose v hv using hb
  refine ⟨(w.1, v), Prod.ext (funext fun i => ?_) (funext hv)⟩
  simp only [straightTangent, straightBulk_straightBase]
  exact tangentCoordChange_self (I := 𝓡∂ (n + 1)) (v := w.1 i) (mem_extChartAt_source (x i))

section Interior

variable {j o : ℕ} (σ : Fin (j + 2) ⊕ Fin o ≃ Fin k) {G G' : GaugeData n P.M P.N}
  {L : List (PointFactor n k m P.M P.N)} {C : Type*} [Fintype C] (a : C → ℝ)
  {M : C → List (PointFactor n k m P.M P.N)}
  (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta) (hincl' : G'.incl = P.incl)
  (heta' : IsSmoothOnTwoPoints P G'.eta) (hL : ∀ f ∈ L, f.IsRegular)
  (hM : ∀ c, ∀ f ∈ M c, f.IsRegular)
  (hexp : ∀ (x₀ : Fin k → P.M) (y₀ : Fin m → P.N) (v : ConfigurationVector n k m) {N : ℕ}
    (w : Fin N → ConfigurationVector n k m),
    wedgeValue (L.map fun f => (⟨f.degree, straightValue P x₀ y₀ G' v f⟩ :
        HomForm (ConfigurationVector n k m))) w =
      ∑ c, a c * wedgeValue ((M c).map fun f => (⟨f.degree, straightValue P x₀ y₀ G v f⟩ :
        HomForm (ConfigurationVector n k m))) w)

include hincl heta hincl' heta' hL hM hexp in
/-- **The face of a combination** at distinct points off the boundary. -/
theorem interiorClusterFace_eq_sum {x' : Fin (o + 1) → P.M} {y : Fin m → P.N}
    (hx : Injective x') (hy : Injective y) (hxi : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x' v))
    (w : Fin ((o + 1) * (n + 1) + m * n) → ConfigurationVector n (o + 1) m) :
    interiorClusterFace σ P.orientation (valueList G' L) x' y w =
      ∑ c, a c * interiorClusterFace σ P.orientation (valueList G (M c)) x' y w := by
  set z := interiorCollapse P σ x' y with hz
  have hcons : (Fin.cons (x' 0) (outerBulk P z.1 σ) : Fin (o + 1) → P.M) = x' := funext fun i => by
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [hz, interiorCollapse, Fin.tail]
  have hz₀ : x' 0 = z.1 (σ (Sum.inl 0)) := by simp [hz, interiorCollapse]
  have hy' : z.2 = y := rfl
  have hlocus : (z.1, z.2) ∈ interiorLocus P σ := fun i => by simp [hz, interiorCollapse]
  set b := straightBase P x' y with hbdef
  have hbase : interiorModelMap σ 0 (b, 0) = straightBase P z.1 z.2 := by
    refine Prod.ext (funext fun v => ?_) rfl
    obtain ⟨i | i, rfl⟩ := σ.surjective v
    · simp [interiorModelMap_fst_inl, hbdef, straightBase, hz, interiorCollapse]
    · simp [interiorModelMap_fst_inr, hbdef, straightBase, hz, interiorCollapse, Fin.tail]
  have hcol : interiorModelMap σ 0 (b, 0) ∈ straightRegion P z.1 z.2 :=
    hbase ▸ straightBase_mem_region P z.1 z.2
  have hb : b ∈ straightInterior P (Fin.cons (x' 0) (outerBulk P z.1 σ)) z.2 := by
    rw [hcons, hy']
    exact straightBase_mem_interior hx hy hxi
  -- the densities
  have hden : ∀ (ε : ℝ), ∫ u in interiorDomain ε, interiorDensity σ P z.1 z.2 G' L ε (b, u) =
      ∑ c, a c * ∫ u in interiorDomain ε, interiorDensity σ P z.1 z.2 G (M c) ε (b, u) := by
    intro ε
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun c _ =>
      (integrableOn_interiorDensity_fibre heta hlocus hz₀ (hM c) hb hcol ε).const_mul _]
    refine setIntegral_congr_fun (isOpen_interiorSliceDomain ε).measurableSet fun u hu => ?_
    have hmem : ((0 : ℝ), b, interiorSlice ε u) ∈
        interiorBlowupRegion σ P z.1 z.2 (x' 0) := by
      refine ⟨le_rfl, ?_, hb, ?_, fun h => absurd h (lt_irrefl _)⟩
      · show Injective (Fin.cons 0 (interiorSlice ε u) : Fin (j + 2) → _)
        rw [show (Fin.cons 0 (interiorSlice ε u) : Fin (j + 2) → EuclideanSpace ℝ (Fin (n + 1))) =
            interiorRelative ε u from funext fun i => by
          obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ <;> simp [interiorSlice, interiorRelative]]
        exact hu
      · rw [interiorBlowup, interiorModelMap_eq_add, zero_smul, add_zero]
        exact hcol
    refine tendsto_nhds_unique
      ((exists_interiorDensity_limit heta' hlocus hz₀ hL ε).2 (b, u) hmem) ?_
    exact (tendsto_finsetSum _ fun c _ =>
      ((exists_interiorDensity_limit heta hlocus hz₀ (hM c) ε).2 (b, u) hmem).const_mul
        (a c)).congr fun t => (hexp z.1 z.2 _ _).symm
  -- the frame
  choose w' hw' using fun i => surjective_straightTangent_base x' y (w i)
  have hw : straightTangent P x' y b ∘ w' = w := funext hw'
  have key : ∀ {H : GaugeData n P.M P.N} (_ : H.incl = P.incl)
      (_ : IsSmoothOnTwoPoints P H.eta) {S : List (PointFactor n k m P.M P.N)}
      (_ : ∀ f ∈ S, f.IsRegular),
      straightSign P x' y b * interiorClusterFace σ P.orientation (valueList H S) x' y w =
        -straightSign P z.1 z.2 (interiorModelMap σ 0 (b, 0)) *
          ((-1) ^ (n * m) *
            (((sortingSign (interiorClusterOrder (n := n) (m := m) σ) : ℤˣ) : ℤ) : ℝ)) *
          (configurationBasis n (o + 1) m).det w' *
          ((∫ u in interiorDomain 1, interiorDensity σ P z.1 z.2 H S 1 (b, u)) -
            ∫ u in interiorDomain (-1), interiorDensity σ P z.1 z.2 H S (-1) (b, u)) :=
    fun {H} hi he {S} hS => by
      have h := interiorClusterFace_straight hi he hlocus hz₀ hS hb hcol w'
      rw [hcons, hy', hbdef, straightBulk_straightBase, straightBoundary_straightBase, ← hbdef,
        hw] at h
      exact h
  have hs : straightSign P x' y b ≠ 0 := fun h => by
    have h1 := abs_straightSign (P := P) (x₀ := x') (y₀ := y) b
    rw [h, abs_zero] at h1
    exact zero_ne_one h1
  refine mul_left_cancel₀ hs ?_
  rw [key hincl' heta' hL, hden, hden, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_left_comm (straightSign P x' y b), key hincl heta (hM c)]
  ring

end Interior

variable {G G' : GaugeData n P.M P.N} {L : List (PointFactor n k m P.M P.N)} {C : Type*}
  [Fintype C] (a : C → ℝ) {M : C → List (PointFactor n k m P.M P.N)}

/-- **The face of an interior stratum of a combination** is that combination of the faces. -/
theorem stratumFace_eq_sum (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta)
    (hincl' : G'.incl = P.incl) (heta' : IsSmoothOnTwoPoints P G'.eta)
    (hL : ∀ f ∈ L, f.IsRegular) (hM : ∀ c, ∀ f ∈ M c, f.IsRegular)
    (hexp : ∀ (x₀ : Fin k → P.M) (y₀ : Fin m → P.N) (v : ConfigurationVector n k m) {N : ℕ}
      (w : Fin N → ConfigurationVector n k m),
      wedgeValue (L.map fun f => (⟨f.degree, straightValue P x₀ y₀ G' v f⟩ :
          HomForm (ConfigurationVector n k m))) w =
        ∑ c, a c * wedgeValue ((M c).map fun f => (⟨f.degree, straightValue P x₀ y₀ G v f⟩ :
          HomForm (ConfigurationVector n k m))) w)
    (T : InteriorStratum k) :
    stratumFace G' L (Sum.inr T) (fun _ => 1) =
      ∑ c, (a c : ℂ) * stratumFace G (M c) (Sum.inr T) (fun _ => 1) := by
  simp only [stratumFace, Complex.ofReal_one, one_mul]
  simp only [← configurationIntegral_mul_left]
  rw [← (configurationIntegral_finsetSum Finset.univ _ fun c _ =>
    IsConfigurationIntegrable.const_mul
      (isConfigurationIntegrable_interiorClusterFace T.points hincl heta (hM c)) (a c : ℂ)).2]
  refine (configurationIntegral_congr fun x' y hx hy hxi w => ?_).2
  rw [interiorClusterFace_eq_sum T.points a hincl heta hincl' heta' hL hM hexp hx hy hxi]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]

end QuantisationTheory.BVBFV
