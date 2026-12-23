/-
A class pushing forward to a non-zero number is non-trivial over every open set of the base.
-/
import Canon.Lemmas.StableMappingClass.Recon.Comparison.Basic

/-!
# The degree on the fibres is not zero

Let a class `e` of degree two push forward to a number `κ ≠ 0` between compact orbifolds.  Over
every open set `V` of the base some cycle of the preimage has a non-zero value of `e`: otherwise
`e` is cohomologous to a cocycle vanishing on the preimage, and its product with the pull-back
of a cocycle with compact support in `V` and integral one has integral zero.  Where the preimage
is a product with a fibre this says that `e` is not zero on the fibre, and no surface fibration
is assumed.

## Main results

* `StableMappingClass.FibreTransfer.exists_cycle_linearCombination_ne_zero`.
-/

open CategoryTheory Simplicial Opposite
open AlgebraicTopology Set StableMappingClass.Moduli ModuliIntersectionData

noncomputable section

namespace StableMappingClass.FibreTransfer

variable {d : ℕ} {X Y : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] {weight : X → ℕ}
  {chart : X → OrbifoldChart (d + 1) X} {weight' : Y → ℕ} {chart' : Y → OrbifoldChart d Y}
  {p : C(X, Y)} {e : singularCocyclesB ℂ X ℂ 2} {κ : ℂ}

/-- **A class pushing forward to a non-zero number has a non-zero value on a cycle over every
open set of the base.** -/
theorem exists_cycle_linearCombination_ne_zero (h : IsOrbifoldAtlas weight chart)
    (h' : IsOrbifoldAtlas weight' chart') (hd : d ≠ 0) (hκ : κ ≠ 0)
    (he : IsPushforward p h.integral h'.integral (ComplexCohomology.of 2 (Submodule.Quotient.mk e))
      (κ • 1))
    {V : Set Y} (hV : IsOpen V) {y : Y} (hy : y ∈ V) :
    ∃ w : singularChain (p ⁻¹' V) 2, singularChainBoundary (p ⁻¹' V) 2 w = 0 ∧
      Finsupp.linearCombination ℤ
        (singularCochainMap ℂ ℂ 2 ((ContinuousMap.id X).restrict (p ⁻¹' V)) e.1) w ≠ 0 := by
  by_contra hne
  have h0 : ∀ w : singularChain (p ⁻¹' V) 2, singularChainBoundary (p ⁻¹' V) 2 w = 0 →
      Finsupp.linearCombination ℤ
        (singularCochainMap ℂ ℂ 2 ((ContinuousMap.id X).restrict (p ⁻¹' V)) e.1) w = 0 :=
    fun w hw => by_contra fun hw' => hne ⟨w, hw, hw'⟩
  obtain ⟨u, hu⟩ := mem_singularCoboundariesB_of_forall h0
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hzX := h.isIntegrationCycle.boundary_eq_zero
  obtain ⟨K, φ, hK, hKV, hφK, hφ, hφz⟩ := exists_pointCocycle_of_duality (M := 2 * m + 1)
    h'.isIntegrationCycle.boundary_eq_zero hV (h'.isIntegrationCycle.isCycleDualityOn hd V hV) hy
  -- the class is cohomologous to a cocycle vanishing over the open set
  let u' : singularCochain X ℂ 1 := extendByZero (p ⁻¹' V) u
  let e' : singularCochain X ℂ 2 := e.1 - singularCoboundary ℂ X ℂ 1 u'
  have hres : singularCochainMap ℂ ℂ 1 (subsetInclusion (p ⁻¹' V)) u' = u :=
    funext (extendByZero_singularSimplexMap u)
  have he'V : IsVanishingOn e' (p ⁻¹' V) := by
    refine (isVanishingOn_iff_comp_singularSimplexMap _).2 fun τ => ?_
    have h1 := congrFun
      (singularCochainMap_singularCoboundary ℂ ℂ 1 (subsetInclusion (p ⁻¹' V)) u') τ
    rw [hres, hu] at h1
    exact sub_eq_zero.2 h1.symm
  let pφ := singularCochainMap ℂ ℂ (2 * (m + 1)) p φ
  have hpφ : singularCoboundary ℂ X ℂ (2 * (m + 1)) pφ = 0 :=
    (singularCochainMap_singularCoboundary ℂ ℂ _ p φ).symm.trans
      ((congrArg (singularCochainMap ℂ ℂ _ p) hφ).trans (map_zero _))
  let v := cup (2 * (m + 1)) 2 (2 * (m + 1 + 1)) pφ e'
  have he' : singularCoboundary ℂ X ℂ 2 e' = 0 := by
    rw [map_sub, mem_singularCocycles_iff.1 e.2, singularCoboundary_singularCoboundary, sub_zero]
  have hv : singularCoboundary ℂ X ℂ (2 * (m + 1 + 1)) v = 0 := by
    have h1 := coboundary_cup_of_cocycle (X := TopCat.toSSet.obj (TopCat.of X))
      (φ := pφ) hpφ 2 e'
    rw [show SSet.coboundary e' = 0 from he', cup, cup, map_zero, smul_zero] at h1
    exact h1
  -- the two products have the same value on the cycle
  have hsame : Finsupp.linearCombination ℤ v h.fundamentalCycle.1 =
      Finsupp.linearCombination ℤ (cup (2 * (m + 1)) 2 (2 * (m + 1 + 1)) pφ e.1)
        h.fundamentalCycle.1 := by
    have h1 := coboundary_cup_of_cocycle (X := TopCat.toSSet.obj (TopCat.of X))
      (φ := pφ) hpφ 1 u'
    rw [pow_mul, neg_one_sq, one_pow, one_smul] at h1
    have h3 : Finsupp.linearCombination ℤ
        (cup (2 * (m + 1)) 2 (2 * (m + 1 + 1)) pφ (singularCoboundary ℂ X ℂ 1 u'))
        h.fundamentalCycle.1 = 0 := by
      rw [show cup (2 * (m + 1)) 2 (2 * (m + 1 + 1)) pφ (singularCoboundary ℂ X ℂ 1 u') =
        singularCoboundary ℂ X ℂ (2 * (m + 1) + 1)
          (cup (2 * (m + 1)) 1 (2 * (m + 1) + 1) pφ u') from h1.symm]
      rw [linearCombination_singularCoboundary_eq]
      exact (congrArg _ hzX).trans (map_zero _)
    have h4 : v = cup (2 * (m + 1)) 2 (2 * (m + 1 + 1)) pφ e.1 -
        cup (2 * (m + 1)) 2 (2 * (m + 1 + 1)) pφ (singularCoboundary ℂ X ℂ 1 u') :=
      map_sub _ _ _
    rw [h4, linearCombination_sub_cochain, h3, sub_zero]
  -- the product vanishes over the open set and off a compact subset of it
  have hKc : IsClosed (p ⁻¹' K) := hK.isClosed.preimage p.continuous
  obtain ⟨b, hb, hbz⟩ := exists_mem_homologousRel (z := h.fundamentalCycle.1) hKc
    (hV.preimage p.continuous) (preimage_mono hKV) (by rw [hzX]; exact Submodule.zero_mem _)
  have hvK : IsVanishingOn v (p ⁻¹' K)ᶜ :=
    (hφK.singularCochainMap ℂ p).cochainCupAux_left _ _ _ _
  have hvV : IsVanishingOn v (p ⁻¹' V) := he'V.cochainCupAux_right _ _ _ _
  have hzero : Finsupp.linearCombination ℤ v h.fundamentalCycle.1 = 0 :=
    (hbz.linearCombination_eq (R := ℂ) hvK hv).trans (hvV.linearCombination_eq_zero hb)
  have key := mul_linearCombination_cup_eq_of_isPushforward_one h h' he (φ := φ) hφ
  rw [← hsame, hzero, mul_zero,
    show Finsupp.linearCombination ℤ φ h'.fundamentalCycle.1 = 1 from hφz, mul_one] at key
  exact mul_ne_zero (Int.cast_ne_zero.2 h.isIntegrationCycle.ne_zero) hκ key.symm

end StableMappingClass.FibreTransfer
