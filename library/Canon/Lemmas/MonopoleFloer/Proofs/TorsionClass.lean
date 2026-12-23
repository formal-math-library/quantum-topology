/-
A spin-c structure has a flat connection on its determinant line if its Chern class is torsion.
-/
import Canon.Lemmas.AlgebraicTopology.CapLeibniz
import Canon.Lemmas.HeegaardFloer.DomainClass.Proofs.ChernPairing
import Canon.Lemmas.Manifold.AngularFormFrame
import Canon.Lemmas.Manifold.CircleValuedRealisation
import Canon.Lemmas.MonopoleFloer.ChernClass
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.GaugeEnergy
import Canon.Lemmas.MixedLemmas.Duality.Closed

/-!
# Flat connections and torsion first Chern classes

Let `Y` be a closed oriented three-manifold with a positive frame, and let `n` be the direction of a
vector field without zeros.  The first Chern class of its spin-c structure is the difference of the
pull-backs by `n` and by `-n` of the generator of the second cohomology of the sphere.

## Main results

* `MonopoleFloer.hasFlatConnection_iff_isOfFinAddOrder`: the determinant line has a flat connection
  exactly if this class is torsion.
* `MonopoleFloer.isAdmissiblePerturbation_iff_isOfFinAddOrder`: admissible perturbations in terms
  of this class.
-/

open AlgebraicTopology Manifold MeasureTheory Metric Module FurtherProofs.MonopoleKnot
open SeibergWitten Set
open FurtherNotions.DirectionClass (directionMap degree_eq_capChain hasSmoothCycle
  degree_eq_linearCombination_capChain turnCocycle)
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {o : Manifold.Orientation (𝓡 3) Y}
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- The values of the Chern class vanish if there is a flat connection. -/
theorem degree_eq_zero_of_hasFlatConnection
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) (hu0 : ∀ x, u x ≠ 0)
    (hf : HasFlatConnection he u) {θ : Y → ℂ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ)
    (hθ1 : ∀ x, ‖θ x‖ = 1) : IsTuraevClass.degree o he θ u = 0 := by
  borelize Y
  obtain ⟨a, ha, h0⟩ := hf
  have h1 := integral_gaugeForm he u hu hu0 ⟨hθ, hθ1⟩ ha
  have h2 : ∀ y k, starCurvature he u 0 y k =
      -areaComponent e (direction he u) (k + 1) (k + 2) y := fun y k => by
    simp [starCurvature, curvature, areaComponent, FrameHodge.frameDeriv_constant]
  simp only [h0, h2, Pi.zero_apply, mul_zero, Finset.sum_const_zero, integral_zero, mul_neg,
    Finset.sum_neg_distrib, integral_neg, zero_eq_neg] at h1
  rw [IsTuraevClass.degree, integral_wedgeOne_angularForm_halfChernForm o he ho hθ he u hu hu0]
  refine mul_eq_zero_of_right _ ((integral_congr_ae (ae_of_all _ fun y => ?_)).trans
    ((integral_const_mul (2 * Real.pi)⁻¹ _).trans (mul_eq_zero_of_right _ h1)))
  simp only [angularForm_apply_frame, Finset.mul_sum, mul_assoc]

/-- The pull-back of the generator is torsion if the values of the Chern class vanish. -/
theorem isOfFinAddOrder_map_directionMap {z : singularChain Y 3} (hz : IsFundamentalCycle o z)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) (hu0 : ∀ x, u x ≠ 0)
    {μ : singularCohomologyB ℤ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ 2}
    (hμ : FurtherNotions.DirectionClass.IsSphereGenerator μ)
    (h : ∀ θ : Y → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ → (∀ x, ‖θ x‖ = 1) →
      IsTuraevClass.degree o he θ u = 0) :
    IsOfFinAddOrder (singularCohomologyB.map ℤ ℤ 2 (directionMap he hu.continuous hu0) μ) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ μ
  set ψ := singularCochainMap ℤ ℤ 2 (directionMap he hu.continuous hu0)
    (φ : singularCochain _ ℤ 2) with hψe
  have hψ : singularCoboundary ℤ Y ℤ 2 ψ = 0 := by
    rw [← singularCochainMap_singularCoboundary, mem_singularCocycles.1 φ.2, map_zero]
  have hz0 := hz.boundary_eq_zero
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have h1 := Manifold.mk_eq_mk_of_forall_isWindingHom (𝓡 3) (c := 0)
    (c' := cycleClass ℤ (singularChainComplexB ℤ Y) 1
      ((singularChainLinearEquivFinsupp ℤ Y 1).symm (capChain 1 2 3 ψ z))) fun θ α hθ hα => by
    have h2 := degree_eq_capChain he hu hu0 (hasSmoothCycle hz) hz0 hμ hθ hα
    rw [h θ hθ hα.2.1] at h2
    rw [map_zero]
    exact_mod_cast h2
  have key {A : Type} [AddCommGroup A] {a : A} (h : ((0 : A) : A ⧸ AddCommGroup.torsion A) = a) :
      ∃ m : ℕ, 0 < m ∧ m • a = 0 :=
    isOfFinAddOrder_iff_nsmul_eq_zero.1 ((AddCommGroup.mem_torsion _).1 (by
      simpa using QuotientAddGroup.eq.1 h))
  obtain ⟨m, hm, h3⟩ := key h1
  have hc := singularChainBoundary_capChain_eq_zero 1 2 3 rfl _ hψ z hz0
  have h4 : (m : ℤ) • cycleClass ℤ (singularChainComplexB ℤ Y) 1
      ((singularChainLinearEquivFinsupp ℤ Y 1).symm (capChain 1 2 3 ψ z)) = 0 := by
    rw [natCast_zsmul]
    exact h3
  obtain ⟨f, hf⟩ := (cycleClass_symm_eq_iff ((m : ℤ) • capChain 1 2 3 ψ z) 0
    (by rw [map_smul, hc, smul_zero]) (map_zero _)).1 (((congrArg _ ((map_zsmul _ _ _).trans
      (int_smul_eq_zsmul _ _ _).symm)).trans
      ((cycleClass_smul ℤ 1 (m : ℤ) _ (isCycle_singularChainLinearEquivFinsupp_symm _ hc)).trans
        ((int_smul_eq_zsmul _ _ _).trans h4))).trans
          ((congrArg _ (map_zero _)).trans (cycleClass_zero ℤ 1)).symm)
  obtain ⟨β, hβ⟩ := MixedLemmas.Duality.exists_singularCoboundary_eq hz (p := 1) (q := 1) rfl
    (β := (m : ℤ) • ψ) (by rw [map_smul, hψ, smul_zero]) (f := f)
    (by rw [hf, sub_zero, capChain_zsmul_left])
  refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, hm, ?_⟩
  rw [← natCast_zsmul]
  exact singularCohomologyB.mk_eq_zero_iff.2 (mem_singularCoboundaries_succ.2 ⟨β, hβ⟩)

omit [T2Space Y] [CompactSpace Y] in
/-- The direction of a field is the map to the sphere of which it is a positive multiple. -/
theorem eq_directionMap (hu : Continuous fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))
    (hu0 : ∀ x, u x ≠ 0) {n : C(Y, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hn : ∀ x, ∃ r : ℝ, 0 < r ∧ u x = r • ∑ i, (n x : EuclideanSpace ℝ (Fin 3)) i • e i x) :
    n = directionMap he hu hu0 := by
  refine ContinuousMap.ext fun x => Subtype.ext (WithLp.ofLp_injective 2 ?_)
  obtain ⟨r, hr, hx⟩ := hn x
  have hc : ∀ i, he.coeff i x (u x) = r * (n x : EuclideanSpace ℝ (Fin 3)) i := fun i => by
    rw [hx, map_smul, he.coeff_sum_smul (mem_univ x), smul_eq_mul]
  have h1 : ∑ i, (n x : EuclideanSpace ℝ (Fin 3)) i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, norm_eq_of_mem_sphere, one_pow]
  rw [FurtherNotions.DirectionClass.ofLp_directionMap, SeibergWitten.direction]
  simp only [hc, mul_pow, ← Finset.mul_sum, h1, mul_one, Real.sqrt_sq hr.le]
  exact funext fun i => (inv_mul_cancel_left₀ hr.ne' _).symm

/-- **There is a flat connection exactly if the first Chern class is torsion.**  Let `Y` be a closed
oriented three-manifold, `e` a positive frame and `u` a smooth field without zeros.  The map `n` to
the sphere is the direction of `u`, and `μ` is the class in the second cohomology of the sphere with
the value one on the fundamental class.  The first Chern class of the spin-c structure of `u`, the
difference of this structure and its conjugate, is `n^* μ - (-n)^* μ`.  It is torsion exactly if the
determinant line has a flat connection. -/
theorem hasFlatConnection_iff_isOfFinAddOrder (o : Manifold.Orientation (𝓡 3) Y)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) (hu0 : ∀ x, u x ≠ 0)
    {n : C(Y, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hn : ∀ x, ∃ r : ℝ, 0 < r ∧ u x = r • ∑ i, (n x : EuclideanSpace ℝ (Fin 3)) i • e i x)
    {μ : singularCohomologyB ℤ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ 2}
    (hμ : ∀ ζ, IsFundamentalCycle (sphereOrientation 2) ζ →
      singularCohomologyB.kronecker ℤ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ 2 μ
        (cycleClass ℤ (singularChainComplexB ℤ _) 2
          ((singularChainLinearEquivFinsupp ℤ _ 2).symm ζ)) = 1) :
    HasFlatConnection he u ↔ IsOfFinAddOrder
      (singularCohomologyB.map ℤ ℤ 2 n μ - singularCohomologyB.map ℤ ℤ 2 (-n) μ) := by
  borelize Y
  obtain ⟨z, hz⟩ := exists_isFundamentalCycle_of_compactSpace o (n := 3) (by simp)
  have hz0 := hz.boundary_eq_zero
  have hu' : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun x => (⟨x, -u x⟩ : TangentBundle (𝓡 3) Y) := hu.neg_section
  have hu0' : ∀ x, -u x ≠ 0 := fun x => neg_ne_zero.2 (hu0 x)
  have hn' : -n = directionMap he hu'.continuous hu0' := eq_directionMap he hu'.continuous hu0'
    fun x => by
      obtain ⟨r, hr, hx⟩ := hn x
      exact ⟨r, hr, by simp [hx]⟩
  obtain rfl := eq_directionMap he hu.continuous hu0 hn
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ μ
  have hφ := mem_singularCocycles.1 φ.2
  -- the values of the class of the direction on the duals of the maps to the circle
  have hcap : ∀ {θ : Y → ℂ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ → (∀ x, ‖θ x‖ = 1) →
      singularChainBoundary Y 2 (capChain 2 1 3 (SpinorCocycle.factorCochain θ) z) = 0 :=
    fun hθ hθ1 => singularChainBoundary_capChain_eq_zero 2 1 3 rfl _
      (mem_singularCocycles.1 (turnCocycle hθ.continuous hθ1).2) z hz0
  have hdeg {θ : Y → ℂ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1) :=
    degree_eq_linearCombination_capChain he hu hu0 (hasSmoothCycle hz) hz0 hμ hθ hθ1
      (b := SpinorCocycle.factorCochain θ) (by rw [sub_self]; exact Submodule.zero_mem _)
  have hdeg' {θ : Y → ℂ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1) :=
    degree_eq_linearCombination_capChain he hu' hu0' (hasSmoothCycle hz) hz0 hμ hθ hθ1
      (b := SpinorCocycle.factorCochain θ) (by rw [sub_self]; exact Submodule.zero_mem _)
  constructor
  · intro hf
    have h0 := fun (θ : Y → ℂ) hθ hθ1 => degree_eq_zero_of_hasFlatConnection he ho hu hu0 hf
      (θ := θ) hθ hθ1
    have h1 := isOfFinAddOrder_map_directionMap he hz hu hu0 hμ h0
    have h2 := isOfFinAddOrder_map_directionMap he hz hu' hu0' hμ fun θ hθ hθ1 => by
      rw [hdeg' hθ hθ1, ← hn', HeegaardFloer.linearCombination_singularCochainMap_neg _ hφ
        (hcap hθ hθ1), Int.cast_neg, ← hdeg hθ hθ1, h0 θ hθ hθ1, neg_zero]
    rw [hn', sub_eq_add_neg]
    exact h1.add h2.neg
  · intro hf
    refine hasFlatConnection_of_integral_eq_zero he hu hu0 fun g hg => ?_
    obtain ⟨m, hm, h1⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hf
    rw [← natCast_zsmul] at h1
    have h2 : Finsupp.linearCombination ℤ ((m : ℤ) • (singularCochainMap ℤ ℤ 2
        (directionMap he hu.continuous hu0) φ - singularCochainMap ℤ ℤ 2
          (-directionMap he hu.continuous hu0) (φ : singularCochain _ ℤ 2)))
        (capChain 2 1 3 (SpinorCocycle.factorCochain g) z) = 0 :=
      linearCombination_eq_zero_of_mem_singularCoboundaries
        (singularCohomologyB.mk_eq_zero_iff.1 h1) _ (hcap hg.1 hg.2)
    rw [linearCombination_zsmul_fun, linearCombination_sub_fun,
      HeegaardFloer.linearCombination_singularCochainMap_neg _ hφ (hcap hg.1 hg.2), sub_neg_eq_add,
      ← two_mul] at h2
    have h3 := hdeg hg.1 hg.2
    rw [(mul_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 hm.ne'))).resolve_left
      two_ne_zero, IsTuraevClass.degree,
      integral_wedgeOne_angularForm_halfChernForm o he ho hg.1 he u hu hu0] at h3
    simpa [Real.pi_ne_zero] using h3

/-- **Admissible perturbations and the first Chern class.**  On a closed oriented three-manifold the
perturbation `q` is admissible for the spin-c structure of `u` exactly if every critical point is
non-degenerate, every trajectory is regular, and there is no reducible critical point unless the
first Chern class `n^* μ - (-n)^* μ` of the spin-c structure is torsion. -/
theorem isAdmissiblePerturbation_iff_isOfFinAddOrder [MeasurableSpace Y] [BorelSpace Y]
    (o : Manifold.Orientation (𝓡 3) Y)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) (hu0 : ∀ x, u x ≠ 0)
    {n : C(Y, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hn : ∀ x, ∃ r : ℝ, 0 < r ∧ u x = r • ∑ i, (n x : EuclideanSpace ℝ (Fin 3)) i • e i x)
    {μ : singularCohomologyB ℤ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ 2}
    (hμ : ∀ ζ, IsFundamentalCycle (sphereOrientation 2) ζ →
      singularCohomologyB.kronecker ℤ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ 2 μ
        (cycleClass ℤ (singularChainComplexB ℤ _) 2
          ((singularChainLinearEquivFinsupp ℤ _ 2).symm ζ)) = 1) (q : Field Y → Field Y) :
    IsAdmissiblePerturbation he u q ↔
      (∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) ∧
        (∀ a b : CriticalClass he u q, IsRegular he u q a b) ∧
        (¬ IsOfFinAddOrder
            (singularCohomologyB.map ℤ ℤ 2 n μ - singularCohomologyB.map ℤ ℤ 2 (-n) μ) →
          ∀ c, IsCriticalPoint he u q c → c.radius ≠ 0) := by
  rw [← hasFlatConnection_iff_isOfFinAddOrder he o ho hu hu0 hn hμ]
  rfl

end MonopoleFloer
