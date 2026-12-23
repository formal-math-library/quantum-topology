/-
Closed forms of a simply connected closed three-manifold.
-/
import Canon.Lemmas.Manifold.DifferentialForm.CompLinear
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Canon.Lemmas.Manifold.LocalCohomology.ClosedDuality
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Manifold.Propagator.OneForms

/-!
# Closed forms of a simply connected closed three-manifold

A closed form of positive degree is exact, in degree three if its integral vanishes: in degree one
because the manifold is simply connected, in the other degrees by Poincaré duality.

* `StatementNotions.Berger.exists_extDeriv_eq_of_integral_eq_zero`: real forms.
* `StatementNotions.Berger.exists_extDeriv_eq_of_integral_comp_eq_zero`: forms with values in a vector
  space.
-/

open Set Filter Module Manifold Manifold.LocalCohomology
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.Berger

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [SimplyConnectedSpace M] {k : ℕ}

/-- **A closed one-form of a simply connected manifold is exact.** -/
theorem exists_extDeriv_eq_of_simplyConnectedSpace
    {ν : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hν : IsSmoothForm (𝓡 3) ν)
    (hd : Manifold.extDeriv (𝓡 3) ν = 0) :
    ∃ β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 0]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 3) β ∧ Manifold.extDeriv (𝓡 3) β = ν := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 3) M
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  have : Finite (Additive (Abelianization (FundamentalGroup M x₀))) :=
    Finite.of_surjective _
      (Additive.ofMul.surjective.comp (QuotientGroup.mk'_surjective _))
  have : Finite (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) :=
    Finite.of_equiv _ (Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      ULift.moduleEquiv x₀).toEquiv
  exact exists_extDeriv_eq_of_finite_homology hν hd

variable [T2Space M] [CompactSpace M]

/-- **A closed form of positive degree is exact**, in degree three if its integral vanishes. -/
theorem exists_extDeriv_eq_of_integral_eq_zero (o : Manifold.Orientation (𝓡 3) M)
    {ν : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hν : IsSmoothForm (𝓡 3) ν)
    (hd : Manifold.extDeriv (𝓡 3) ν = 0) (h0 : Manifold.integral (𝓡 3) o ν = 0) :
    ∃ β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 3) β ∧ Manifold.extDeriv (𝓡 3) β = ν := by
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hD : IsDualityDetermined (I := 𝓡 3) o unrestricted unrestricted (univ : Set M) :=
    isDualityDetermined_of_isCompact isCompact_univ
  have hc : ν ∈ cocyclesOn (I := 𝓡 3) unrestricted univ (k + 1) :=
    ⟨IsSmoothForm.mem_smoothFormsOn_unrestricted hν univ, fun x _ => congrFun hd x⟩
  have hsmooth : ∀ {q : ℕ} {θ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin q]→L[ℝ] ℝ},
      θ ∈ smoothFormsOn (I := 𝓡 3) unrestricted univ q → IsSmoothForm (𝓡 3) θ := fun hθ =>
    isSmoothForm_of_forall_contDiffWithinAt fun x => (hθ x (mem_univ x)).1
  have hex : ν ∈ coboundariesOn (I := 𝓡 3) unrestricted univ (k + 1) →
      ∃ β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ,
        IsSmoothForm (𝓡 3) β ∧ Manifold.extDeriv (𝓡 3) β = ν := fun ⟨β, hβ, hβd⟩ =>
    ⟨β, hsmooth hβ, funext fun x => hβd x (mem_univ x)⟩
  match k with
  | 0 => exact exists_extDeriv_eq_of_simplyConnectedSpace hν hd
  | 1 =>
    refine hex (mem_coboundariesOn_of_pairing_eq_zero (q := 1) hD hfin.symm hc fun θ hθ => ?_)
    obtain ⟨g, hg, hgd⟩ := exists_extDeriv_eq_of_simplyConnectedSpace (hsmooth hθ.1)
      (funext fun x => hθ.2 x (mem_univ x))
    exact pairing_coboundary_eq_zero (isStokesPair_unrestricted o) hfin.symm isOpen_univ hc
      ⟨g, ⟨IsSmoothForm.mem_smoothFormsOn_unrestricted hg univ, univ, isCompact_univ, subset_rfl,
        fun x hx => absurd (mem_univ x) hx⟩, fun x => congrFun hgd x⟩
  | 2 =>
    refine hex (mem_coboundariesOn_of_pairing_eq_zero (q := 0) hD hfin.symm hc fun θ hθ => ?_)
    obtain ⟨x₀⟩ : Nonempty M := inferInstance
    have h1 : pairing o ν θ = pairing o θ ν := by
      rw [pairing, wedgeForms_comm, Nat.mul_zero, pow_zero, one_smul, integral_castForm]
      rfl
    rw [h1, pairing_degree_zero (t := θ x₀ ![]) hfin.symm fun x => Or.inl
      (eq_of_extDeriv_eq_zero (hsmooth hθ.1) (funext fun x => hθ.2 x (mem_univ x)) x x₀), h0,
      mul_zero]
  | k + 3 =>
    have hk : finrank ℝ (EuclideanSpace ℝ (Fin 3)) < k + 3 + 1 := by omega
    have hz : ν = 0 := eq_zero_of_finrank_lt hk ν
    refine ⟨0, isSmoothForm_zero, ?_⟩
    rw [hz]
    simpa using extDeriv_smul (I := 𝓡 3) (0 : ℝ)
      (0 : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin (k + 3)]→L[ℝ] ℝ)

/-- **A closed form with values in a vector space** is exact if the integrals of its components
vanish. -/
theorem exists_extDeriv_eq_of_integral_comp_eq_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (o : Manifold.Orientation (𝓡 3) M)
    {ν : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin (k + 1)]→L[ℝ] V} (hν : IsSmoothForm (𝓡 3) ν)
    (hd : Manifold.extDeriv (𝓡 3) ν = 0)
    (h0 : ∀ ℓ : V →L[ℝ] ℝ,
      Manifold.integral (𝓡 3) o (fun x => ℓ.compContinuousAlternatingMap (ν x)) = 0) :
    ∃ β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] V,
      IsSmoothForm (𝓡 3) β ∧ Manifold.extDeriv (𝓡 3) β = ν := by
  let b := finBasis ℝ V
  let c : Fin (finrank ℝ V) → V →L[ℝ] ℝ := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  have h1 : ∀ i, ∃ β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 3) β ∧
        Manifold.extDeriv (𝓡 3) β = fun x => (c i).compContinuousAlternatingMap (ν x) := fun i =>
    exists_extDeriv_eq_of_integral_eq_zero o (IsSmoothForm.clm_comp contMDiff_const hν)
      (funext fun x => by
        rw [extDeriv_comp_continuousLinearMap _ hν, hd]
        exact ContinuousAlternatingMap.ext fun _ => map_zero (c i)) (h0 _)
  choose β hβ hβd using h1
  have h2 := Finset.sum_induction
    (fun i => ((fun x => (ContinuousLinearMap.toSpanSingleton ℝ (b i)).compContinuousAlternatingMap
        (β i x) : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] V),
      (fun x => (ContinuousLinearMap.toSpanSingleton ℝ (b i)).compContinuousAlternatingMap
        ((c i).compContinuousAlternatingMap (ν x)) :
          (x : M) → TangentSpace (𝓡 3) x [⋀^Fin (k + 1)]→L[ℝ] V)))
    (fun p => IsSmoothForm (𝓡 3) p.1 ∧ Manifold.extDeriv (𝓡 3) p.1 = p.2)
    (fun p q hp hq => ⟨hp.1.add hq.1, by
      rw [Prod.fst_add, extDeriv_add hp.1 hq.1, hp.2, hq.2, Prod.snd_add]⟩)
    ⟨isSmoothForm_zero, by
      simpa using extDeriv_smul (I := 𝓡 3) (0 : ℝ)
        (0 : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] V)⟩
    (s := Finset.univ) fun i _ => ⟨IsSmoothForm.clm_comp contMDiff_const (hβ i), funext fun x => by
      rw [extDeriv_comp_continuousLinearMap _ (hβ i), hβd]⟩
  refine ⟨_, h2.1, h2.2.trans ?_⟩
  rw [Prod.snd_sum]
  funext x
  rw [Finset.sum_apply]
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [ContinuousAlternatingMap.sum_apply]
  exact b.sum_repr (ν x v)

end StatementNotions.Berger

end
