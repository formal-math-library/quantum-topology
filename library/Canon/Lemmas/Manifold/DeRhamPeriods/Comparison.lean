/-
The relative de Rham theorem.
-/
import Canon.Lemmas.Geometry.Manifold.SmoothHomology
import Canon.Lemmas.Manifold.DeRhamPeriods.Boundary
import Canon.Lemmas.Manifold.DeRhamPeriods.Periods
import Canon.Lemmas.RelativeCohomology.EvalChain

/-!
# The relative de Rham theorem

A class in the real singular cohomology of `(M, R)` has the periods of a form `η` when its value on
every smooth relative cycle is the integral of `η` over it.  When `M` is determined by periods
relative to `R` each closed form has one class with its periods, and this gives an isomorphism of
the cohomology of the forms with the condition `P` and `H^q(M, R; ℝ)`.  A compact manifold with
boundary is determined by periods relative to a part of its boundary which is closed and open in
it.

## Main definitions

* `Manifold.DeRhamPeriods.HasPeriods R η ξ`: the class `ξ` has the periods of `η`.
* `Manifold.DeRhamPeriods.IsPeriodDetermined.periodEquiv`: the isomorphism.

## Main results

* `Manifold.DeRhamPeriods.IsPeriodDetermined.existsUnique_hasPeriods`
* `Manifold.DeRhamPeriods.IsPeriodDetermined.hasPeriods_periodEquiv`
* `Manifold.DeRhamPeriods.exists_relativeDeRham_equiv`: the theorem for compact manifolds with
  boundary.
-/

open Set Finsupp SingularSubdivision AlgebraicTopology
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace Manifold.DeRhamPeriods

open LocalCohomology

section Chains

variable {X : Type u} [TopologicalSpace X] {S : Set X} {k : ℕ}

/-- The chains carried by a subset, in the two descriptions of singular chains. -/
theorem mem_singularChainsIn_iff_chainsIn {c : singularChain X k} :
    c ∈ singularChainsIn X S k ↔ chainEquiv (TopCat.of X) k c ∈ chainsIn S k := by
  rw [mem_singularChainsIn_iff]
  constructor
  · intro h σ hσ
    obtain ⟨σ', rfl⟩ := (simplexEquiv (TopCat.of X) k).surjective σ
    rintro _ ⟨t, rfl⟩
    exact h σ' ((mem_support_chainEquiv (TopCat.of X) k c σ').2 hσ) t
  · intro h σ hσ t
    exact h ((mem_support_chainEquiv (TopCat.of X) k c σ).1 hσ) ⟨t, rfl⟩

/-- The relative cycles, in the two descriptions of singular chains. -/
theorem mem_relativeCycles_iff_isRelCycle {c : singularChain X k} :
    c ∈ relativeCycles X S k ↔ IsRelCycle S k (chainEquiv (TopCat.of X) k c) := by
  cases k with
  | zero => exact ⟨fun _ => trivial, fun _ => mem_relativeCycles.2 (Submodule.zero_mem _)⟩
  | succ k =>
    rw [mem_relativeCycles]
    exact mem_singularChainsIn_iff_chainsIn.trans
      (iff_of_eq (congrArg (· ∈ chainsIn S k) (chainEquiv_singularChainBoundary c)))

end Chains

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {R : Set M} {q : ℕ}

/-- A smooth relative cycle is a relative cycle. -/
theorem symm_mem_relativeCycles {z : SChain M q} (hz : z ∈ relCycles I R univ q) :
    ((chainEquiv (TopCat.of M) q).symm z : singularChain M q) ∈ relativeCycles M R q :=
  mem_relativeCycles_iff_isRelCycle.2 <| by
    rw [show chainEquiv (TopCat.of M) q ((chainEquiv (TopCat.of M) q).symm z) = z from
      (chainEquiv (TopCat.of M) q).apply_symm_apply z]
    exact (mem_relCycles.1 hz).2

variable (R) in
/-- The class `ξ` has the periods of the form `η`: its value on a smooth relative cycle is the
integral of `η`. -/
def HasPeriods (η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ)
    (ξ : relativeCohomology ℝ M ℝ R q) : Prop :=
  ∀ z (hz : z ∈ relCycles I R univ q),
    relativeCohomology.evalChain ℝ ℝ ((chainEquiv (TopCat.of M) q).symm z)
      (symm_mem_relativeCycles hz) ξ = schainIntegral I η z

variable [IsManifold I ∞ M]
  {P : (q : ℕ) → (x : M) → Submodule ℝ (TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ)}

namespace IsPeriodDetermined

variable (h : IsPeriodDetermined P R (univ : Set M))
include h

/-- **A class with zero periods is zero.** -/
theorem eq_zero_of_hasPeriods_zero {ξ : relativeCohomology ℝ M ℝ R q}
    (hξ : HasPeriods R (0 : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) ξ) : ξ = 0 := by
  obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  obtain ⟨hφc, hφd⟩ := mem_relativeCocycles_iff.1 hφ
  have hzero : ∀ z ∈ relativeCycles M R q, Finsupp.linearCombination ℤ φ z = 0 := by
    intro z hz
    obtain ⟨a, ha, w, r, hr, e⟩ := h.exists_relCycle_eq_add (mem_relativeCycles_iff_isRelCycle.1 hz)
    have hw : singularChainBoundary M (q + 1) ((chainEquiv (TopCat.of M) (q + 1)).symm w) =
        (chainEquiv (TopCat.of M) q).symm (sbdry M q w) := by
      refine (chainEquiv (TopCat.of M) q).injective ?_
      rw [chainEquiv_singularChainBoundary, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]
    have he : z = ((chainEquiv (TopCat.of M) q).symm a : singularChain M q) +
        (show singularChain M q from
          singularChainBoundary M (q + 1) ((chainEquiv (TopCat.of M) (q + 1)).symm w)) +
          (show singularChain M q from (chainEquiv (TopCat.of M) q).symm r) := by
      rw [hw]
      refine (chainEquiv (TopCat.of M) q).injective ?_
      simp only [map_add, LinearEquiv.apply_symm_apply]
      exact e
    have hr' : ((chainEquiv (TopCat.of M) q).symm r : singularChain M q) ∈
        singularChainsIn M R q :=
      mem_singularChainsIn_iff_chainsIn.2 (by simpa using hr)
    have hB : Finsupp.linearCombination ℤ φ
        (singularChainBoundary M (q + 1) ((chainEquiv (TopCat.of M) (q + 1)).symm w)) = 0 := by
      have e₁ := linearCombination_singularCoboundaryTo (R := ℝ) (A := ℝ) (n := q + 1)
        (η := φ) ((chainEquiv (TopCat.of M) (q + 1)).symm w)
      rw [show singularCoboundaryTo ℝ M ℝ (q + 1) φ = singularCoboundary ℝ M ℝ q φ from rfl,
        hφd] at e₁
      rw [← e₁]
      simp
    rw [he, map_add, map_add, hB, linearCombination_eq_zero_of_mem_relativeCochains hφc hr',
      add_zero, add_zero]
    exact (relativeCohomology.evalChain_mk _ _ ⟨φ, hφ⟩).symm.trans
      ((hξ a ha).trans (schainIntegral_zero a))
  rw [Submodule.Quotient.mk_eq_zero]
  show φ ∈ relativeCoboundaries ℝ M ℝ R q
  cases q with
  | zero => rw [eq_zero_of_forall_relativeCycles hzero]; exact Submodule.zero_mem _
  | succ m =>
    obtain ⟨χ, hχ, e⟩ :=
      exists_isVanishingOn_coboundary_eq (R := ℝ) (Module.Baer.of_divisible ℝ) hzero
    exact ⟨χ, LinearMap.mem_ker.2 ((singularCochainMap_restrict_eq_zero_iff ℝ).2 hχ), e⟩

/-- **Every class has the periods of a closed form.** -/
theorem exists_cocycle_hasPeriods (ξ : relativeCohomology ℝ M ℝ R q) :
    ∃ η ∈ cocyclesOn P univ q, HasPeriods R η ξ := by
  obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  obtain ⟨hφc, hφd⟩ := mem_relativeCocycles_iff.1 hφ
  obtain ⟨η, hη, he⟩ := h.exists_cocycle_periods
    (Finsupp.linearCombination ℤ φ ∘ₗ (chainEquiv (TopCat.of M) q).symm.toLinearMap)
    (fun w => by
      obtain ⟨w', rfl⟩ := (chainEquiv (TopCat.of M) (q + 1)).surjective w
      rw [LinearMap.comp_apply, ← chainEquiv_singularChainBoundary, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply]
      have e₁ := linearCombination_singularCoboundaryTo (R := ℝ) (A := ℝ) (n := q + 1)
        (η := φ) w'
      rw [show singularCoboundaryTo ℝ M ℝ (q + 1) φ = singularCoboundary ℝ M ℝ q φ from rfl,
        hφd] at e₁
      exact e₁.symm.trans (by simp))
    fun r hr => linearCombination_eq_zero_of_mem_relativeCochains hφc
      (mem_singularChainsIn_iff_chainsIn.2 (by simpa using hr))
  exact ⟨η, hη, fun z hz => (he z hz).symm⟩

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
  (hvan : IntegralVanishesOn P R)
include hvan

/-- **A closed form has exactly one class with its periods.** -/
theorem existsUnique_hasPeriods {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hη : η ∈ cocyclesOn P univ q) :
    ∃! ξ : relativeCohomology ℝ M ℝ R q, HasPeriods R η ξ := by
  obtain ⟨c, hb, hR, hc⟩ := h.exists_periodFunctional hvan hη
  set φ : singularCochain M ℝ q :=
    cochainOfLinearMap (c ∘ₗ (chainEquiv (TopCat.of M) q).toLinearMap)
  have hφ : φ ∈ relativeCocycles ℝ M ℝ R q := by
    refine mem_relativeCocycles_iff.2
      ⟨LinearMap.mem_ker.2 ((singularCochainMap_restrict_eq_zero_iff ℝ).2 fun σ hσ => ?_),
        funext fun τ => ?_⟩
    · exact hR _ (mem_singularChainsIn_iff_chainsIn.1
        (single_mem_singularChainsIn_of_forall_mem σ hσ 1))
    · rw [singularCoboundary_cochainOfLinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        chainEquiv_singularChainBoundary, hb]
      rfl
  refine ⟨Submodule.Quotient.mk ⟨φ, hφ⟩, fun z hz => ?_, fun ξ hξ => ?_⟩
  · refine (relativeCohomology.evalChain_mk _ _ ⟨φ, hφ⟩).trans ?_
    rw [linearCombination_cochainOfLinearMap,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hc z hz]
  · refine sub_eq_zero.1 (h.eq_zero_of_hasPeriods_zero fun z hz => ?_)
    rw [map_sub, hξ z hz, schainIntegral_zero]
    refine (congrArg (schainIntegral I η z - ·)
      (relativeCohomology.evalChain_mk _ _ ⟨φ, hφ⟩)).trans ?_
    rw [linearCombination_cochainOfLinearMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, hc z hz, sub_self]

/-- The class with the periods of a closed form, linearly in the form. -/
def periodClass (q : ℕ) : cocyclesOn P univ q →ₗ[ℝ] relativeCohomology ℝ M ℝ R q where
  toFun η := (h.existsUnique_hasPeriods hvan η.2).exists.choose
  map_add' η θ := by
    refine (h.existsUnique_hasPeriods hvan (η + θ).2).unique
      (h.existsUnique_hasPeriods hvan (η + θ).2).exists.choose_spec fun z hz => ?_
    rw [map_add, (h.existsUnique_hasPeriods hvan η.2).exists.choose_spec z hz,
      (h.existsUnique_hasPeriods hvan θ.2).exists.choose_spec z hz, Submodule.coe_add,
      schainIntegral_add isOpen_univ η.2.1 θ.2.1 (relCycles_le_smoothIn hz).1
        (relCycles_le_smoothIn hz).2]
  map_smul' r η := by
    refine (h.existsUnique_hasPeriods hvan (r • η).2).unique
      (h.existsUnique_hasPeriods hvan (r • η).2).exists.choose_spec fun z hz => ?_
    rw [RingHom.id_apply, map_smul, (h.existsUnique_hasPeriods hvan η.2).exists.choose_spec z hz,
      Submodule.coe_smul, schainIntegral_smul, smul_eq_mul]

/-- The class of a closed form has its periods. -/
theorem hasPeriods_periodClass (η : cocyclesOn P univ q) :
    HasPeriods R (η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) (h.periodClass hvan q η) :=
  (h.existsUnique_hasPeriods hvan η.2).exists.choose_spec

/-- The forms with zero class are the exact ones. -/
theorem ker_periodClass :
    LinearMap.ker (h.periodClass hvan q) =
      (coboundariesOn P univ q).comap (cocyclesOn P univ q).subtype := by
  refine le_antisymm (fun η hη => h.mem_coboundariesOn_univ η.2 fun z hz => ?_) fun η hη => ?_
  · refine (h.hasPeriods_periodClass hvan η z hz).symm.trans ?_
    rw [LinearMap.mem_ker.1 hη, map_zero]
  · refine LinearMap.mem_ker.2 (h.eq_zero_of_hasPeriods_zero fun z hz => ?_)
    rw [h.hasPeriods_periodClass hvan η z hz, schainIntegral_zero]
    exact schainIntegral_eq_zero_of_mem_coboundariesOn hvan isOpen_univ hη hz

/-- Every class comes from a closed form. -/
theorem surjective_periodClass : Function.Surjective (h.periodClass hvan q) := fun ξ => by
  obtain ⟨η, hη, hξ⟩ := h.exists_cocycle_hasPeriods ξ
  exact ⟨⟨η, hη⟩, (h.existsUnique_hasPeriods hvan hη).unique
    (h.hasPeriods_periodClass hvan ⟨η, hη⟩) hξ⟩

/-- **The de Rham isomorphism.** -/
def periodEquiv (q : ℕ) :
    (cocyclesOn P univ q ⧸ (coboundariesOn P univ q).comap (cocyclesOn P univ q).subtype) ≃ₗ[ℝ]
      relativeCohomology ℝ M ℝ R q :=
  (Submodule.quotEquivOfEq _ _ (h.ker_periodClass hvan).symm).trans
    ((h.periodClass hvan q).quotKerEquivOfSurjective (h.surjective_periodClass hvan))

/-- **The de Rham isomorphism is given by periods.** -/
theorem hasPeriods_periodEquiv (η : cocyclesOn P univ q) :
    HasPeriods R (η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ)
      (h.periodEquiv hvan q (Submodule.Quotient.mk η)) :=
  h.hasPeriods_periodClass hvan η

end IsPeriodDetermined

end Manifold.DeRhamPeriods

namespace Manifold.DeRhamPeriods

open LocalCohomology

/-- **The relative de Rham theorem.**  For a compact manifold with boundary and a part `R` of its
boundary closed and open in it, the cohomology of the forms vanishing on the vectors tangent to
`R` is `H^q(M, R; ℝ)`, by periods. -/
theorem exists_relativeDeRham_equiv {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M]
    {R : Set M} (hRc : IsClosed R) (hRb : R ⊆ (𝓡∂ n).boundary M)
    (hRo : ∀ x ∈ R, ∀ᶠ y in nhds x, y ∈ (𝓡∂ n).boundary M → y ∈ R) (q : ℕ) :
    ∃ e : (cocyclesOn (I := 𝓡∂ n) (tangentialZero R) univ q ⧸
        (coboundariesOn (I := 𝓡∂ n) (tangentialZero R) univ q).comap
          (cocyclesOn (I := 𝓡∂ n) (tangentialZero R) univ q).subtype) ≃ₗ[ℝ]
        relativeCohomology ℝ M ℝ R q,
      ∀ η : cocyclesOn (I := 𝓡∂ n) (tangentialZero R) univ q,
        HasPeriods R (η : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin q]→L[ℝ] ℝ)
          (e (Submodule.Quotient.mk η)) :=
  ⟨(isPeriodDetermined_univ hRc hRb hRo).periodEquiv (integralVanishesOn_tangentialZero hRb) q,
    (isPeriodDetermined_univ hRc hRb hRo).hasPeriods_periodEquiv
      (integralVanishesOn_tangentialZero hRb)⟩

end Manifold.DeRhamPeriods
