/-
The cross products of cycles detect the cohomology of a product.
-/
import Canon.Lemmas.StableMappingClass.Recon.Kunneth.Bicochain
import Canon.Lemmas.Duality.UniversalCoefficient

/-!
# Cross products detect the cohomology of a product

A cocycle of a product with complex coefficients which vanishes on every cross product of two
integral cycles is a coboundary.  Its values on cross products of simplices form a cocycle in two
variables; a generalised inverse of the coboundary in the second variable makes it the coboundary
of a family plus a family of cocycles which vanishes on the cycles of the first factor, and such
a family is a coboundary as complex vector spaces are divisible groups.

## Main results

* `StableMappingClass.Recon.baer_of_complex`.
* `StableMappingClass.Recon.eq_zero_of_evalClass_crossChain`.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite
open StableMappingClass.Moduli StableMappingClass.Moduli.VertexList

universe u v

noncomputable section

namespace StableMappingClass.Recon

/-- A complex vector space is an injective abelian group. -/
theorem baer_of_complex (V : Type v) [AddCommGroup V] [Module ℂ V] : Module.Baer ℤ V :=
  letI : DivisibleBy V ℤ :=
    { div := fun v n => (n : ℂ)⁻¹ • v
      div_zero := fun v => by simp
      div_cancel := fun {n} v hn => by
        rw [← Int.cast_smul_eq_zsmul ℂ, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.2 hn),
          one_smul] }
  Module.Baer.of_divisible V

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- A relative cycle of the empty set is a cycle. -/
theorem boundary_eq_zero_of_mem_relativeCycles {k : ℕ} {z : singularChain X k}
    (hz : z ∈ relativeCycles X (∅ : Set X) k) : singularChainBoundary X k z = 0 :=
  Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun σ hσ =>
    (mem_singularChainsIn_iff _).1 (mem_relativeCycles.1 hz) σ hσ
      (Classical.arbitrary _))

/-- A cochain vanishing on all cycles is zero in degree zero and a coboundary in the others. -/
theorem exists_coboundary_eq {V : Type v} [AddCommGroup V] [Module ℂ V] {m : ℕ}
    {φ : singularCochain X V (m + 1)}
    (h : ∀ z, singularChainBoundary X (m + 1) z = 0 → Finsupp.linearCombination ℤ φ z = 0) :
    ∃ χ, singularCoboundary ℂ X V m χ = φ :=
  let ⟨χ, _, hχ⟩ := exists_isVanishingOn_coboundary_eq (R := ℂ) (S := ∅) (baer_of_complex V)
    fun z hz => h z (boundary_eq_zero_of_mem_relativeCycles hz)
  ⟨χ, hχ⟩

/-- A generalised inverse of the coboundary. -/
theorem exists_generalisedInverse (Y : Type u) [TopologicalSpace Y] (q : ℕ) :
    ∃ K : singularCochain Y ℂ (q + 1) →ₗ[ℂ] singularCochain Y ℂ q,
      ∀ x, singularCoboundary ℂ Y ℂ q (K (singularCoboundary ℂ Y ℂ q x)) =
        singularCoboundary ℂ Y ℂ q x := by
  obtain ⟨s, hs⟩ := (singularCoboundary ℂ Y ℂ q).rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  obtain ⟨K, hK⟩ := LinearMap.exists_extend s
  refine ⟨K, fun x => ?_⟩
  have h1 := LinearMap.congr_fun hK ⟨_, LinearMap.mem_range_self (singularCoboundary ℂ Y ℂ q) x⟩
  rw [LinearMap.comp_apply, Submodule.subtype_apply] at h1
  rw [h1]
  exact congrArg Subtype.val (LinearMap.congr_fun hs _)

/-- Cocycles which vanish on the cycles, as values of cochains. -/
theorem exists_cocycle_valued {p q : ℕ} {w : singularCochain X (singularCochain Y ℂ q) (p + 1)}
    (hw : ∀ σ, w σ ∈ singularCocyclesB ℂ Y ℂ q)
    (hz : ∀ z, singularChainBoundary X (p + 1) z = 0 → Finsupp.linearCombination ℤ w z = 0) :
    ∃ θ : singularCochain X (singularCochain Y ℂ q) p,
      (∀ σ, θ σ ∈ singularCocyclesB ℂ Y ℂ q) ∧
        singularCoboundary ℂ X (singularCochain Y ℂ q) p θ = w := by
  let w' : singularCochain X (singularCocyclesB ℂ Y ℂ q) (p + 1) := fun σ => ⟨w σ, hw σ⟩
  obtain ⟨χ, hχ⟩ := exists_coboundary_eq (φ := w') fun z h => Subtype.ext (by
    rw [Submodule.coe_zero, ← hz z h, ← Submodule.subtype_apply]
    simp only [Finsupp.linearCombination_apply, map_finsuppSum, map_zsmul]
    rfl)
  refine ⟨fun σ => (χ σ).1, fun σ => (χ σ).2, funext fun σ => ?_⟩
  have h1 := congrArg Subtype.val (congrFun hχ σ)
  simp only [singularCoboundary, LinearMap.coe_mk, AddHom.coe_mk] at h1 ⊢
  rw [AddSubmonoidClass.coe_finsetSum] at h1
  exact h1

section Projection

variable {K : ∀ q, singularCochain Y ℂ (q + 1) →ₗ[ℂ] singularCochain Y ℂ q}

/-- The projection to the cocycles which kills the coboundaries. -/
def cocycleProjection (K : ∀ q, singularCochain Y ℂ (q + 1) →ₗ[ℂ] singularCochain Y ℂ q) :
    ∀ q, singularCochain Y ℂ q →ₗ[ℂ] singularCochain Y ℂ q := fun q =>
  match q with
  | 0 => LinearMap.id - (K 0).comp (singularCoboundary ℂ Y ℂ 0)
  | q + 1 => LinearMap.id - (singularCoboundary ℂ Y ℂ q).comp (K q) -
      (K (q + 1)).comp (singularCoboundary ℂ Y ℂ (q + 1))

variable (hK : ∀ q x, singularCoboundary ℂ Y ℂ q (K q (singularCoboundary ℂ Y ℂ q x)) =
  singularCoboundary ℂ Y ℂ q x)
include hK

/-- Its values are cocycles. -/
theorem cocycleProjection_mem (q : ℕ) (x : singularCochain Y ℂ q) :
    cocycleProjection K q x ∈ singularCocyclesB ℂ Y ℂ q := by
  refine LinearMap.mem_ker.2 ?_
  cases q with
  | zero => simp [cocycleProjection, hK]
  | succ q => simp [cocycleProjection, hK, singularCoboundary_singularCoboundary]

/-- It kills cochains which vanish on the cycles. -/
theorem cocycleProjection_eq_zero (q : ℕ) {x : singularCochain Y ℂ q}
    (h : ∀ z, singularChainBoundary Y q z = 0 → Finsupp.linearCombination ℤ x z = 0) :
    cocycleProjection K q x = 0 := by
  cases q with
  | zero =>
    obtain rfl : x = 0 := funext fun σ => by simpa using h (Finsupp.single σ 1) rfl
    exact map_zero _
  | succ q =>
    obtain ⟨y, rfl⟩ := exists_coboundary_eq h
    simp [cocycleProjection, hK, singularCoboundary_singularCoboundary]

end Projection

/-- **A family vanishing on cycles in both variables is a coboundary.** -/
theorem exists_biCoboundary_eq {n : ℕ} (β : Bicochain X Y)
    (hβ : ∀ p q, p + q = n + 2 → biCoboundary β p q = 0)
    (hz : ∀ p q, p + q = n + 1 → ∀ z w, singularChainBoundary X p z = 0 →
      singularChainBoundary Y q w = 0 →
        Finsupp.linearCombination ℤ (Finsupp.linearCombination ℤ (β p q) z) w = 0) :
    ∃ η : Bicochain X Y, ∀ p q, p + q = n + 1 → biCoboundary η p q = β p q := by
  choose K hK using exists_generalisedInverse Y
  -- what is left after inverting the coboundary of the second variable
  have hkill : ∀ p q, p + q = n + 1 → ∀ z, singularChainBoundary X p z = 0 →
      Finsupp.linearCombination ℤ (fun σ => cocycleProjection K q (β p q σ)) z = 0 := by
    intro p q hpq z hzc
    have e : Finsupp.linearCombination ℤ (fun σ => cocycleProjection K q (β p q σ)) z =
        cocycleProjection K q (Finsupp.linearCombination ℤ (β p q) z) := by
      simp only [Finsupp.linearCombination_apply, map_finsuppSum, map_zsmul]
    rw [e]
    exact cocycleProjection_eq_zero hK q fun w hwc => hz p q hpq z w hzc hwc
  have hθ : ∀ p q, ∃ θ : singularCochain X (singularCochain Y ℂ q) p,
      (∀ σ, θ σ ∈ singularCocyclesB ℂ Y ℂ q) ∧ (p + 1 + q = n + 1 →
        singularCoboundary ℂ X (singularCochain Y ℂ q) p θ =
          fun σ => cocycleProjection K q (β (p + 1) q σ)) := by
    intro p q
    by_cases h : p + 1 + q = n + 1
    · obtain ⟨θ, h1, h2⟩ := exists_cocycle_valued (fun σ => cocycleProjection_mem hK q _)
        (hkill (p + 1) q h)
      exact ⟨θ, h1, fun _ => h2⟩
    · exact ⟨0, fun σ => Submodule.zero_mem _, fun h' => absurd h' h⟩
  choose θ hθc hθd using hθ
  refine ⟨fun p q σ => (-1 : ℤ) ^ p • K q (β p (q + 1) σ) + θ p q σ, fun p q hpq => ?_⟩
  funext σ
  rw [biCoboundary, Pi.add_apply, Pi.smul_apply]
  have hrel := congrFun (hβ p (q + 1) (by omega)) σ
  rw [biCoboundary, Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at hrel
  change leftCoboundary β p (q + 1) σ +
    (-1 : ℤ) ^ p • singularCoboundary ℂ Y ℂ q (β p q σ) = 0 at hrel
  -- the terms of the first variable
  have hleft : leftCoboundary (fun p q σ => (-1 : ℤ) ^ p • K q (β p (q + 1) σ) + θ p q σ) p q σ =
      K q (singularCoboundary ℂ Y ℂ q (β p q σ)) + cocycleProjection K q (β p q σ) := by
    cases p with
    | zero =>
      obtain rfl : q = n + 1 := by omega
      have h0 : cocycleProjection K (n + 1) (β 0 (n + 1) σ) = 0 := by
        have := hkill 0 (n + 1) hpq (Finsupp.single σ 1) rfl
        rwa [Finsupp.linearCombination_single, one_smul] at this
      change (0 : singularCochain Y ℂ (n + 1 + 1)) + _ = 0 at hrel
      rw [pow_zero, one_smul, zero_add] at hrel
      rw [hrel, map_zero, h0, add_zero]
      rfl
    | succ p =>
      have hd := congrFun (hθd p q (by omega)) σ
      change (∑ i : Fin (p + 2), ((-1) ^ (i : ℕ) : ℤ) • _) = _ at hd
      change (∑ i : Fin (p + 2), ((-1) ^ (i : ℕ) : ℤ) • _) + _ = 0 at hrel
      change (∑ i : Fin (p + 2), ((-1) ^ (i : ℕ) : ℤ) • _) = _
      simp only [smul_add, Finset.sum_add_distrib]
      rw [hd]
      congr 1
      simp only [smul_comm _ ((-1 : ℤ) ^ p), ← Finset.smul_sum, ← map_zsmul, ← map_sum]
      rw [eq_neg_of_add_eq_zero_left hrel, pow_succ, mul_neg_one, neg_smul, neg_neg,
        smul_smul, ← pow_add, Even.neg_one_pow ⟨p, rfl⟩, one_smul]
  rw [hleft]
  cases q with
  | zero =>
    change K 0 _ + cocycleProjection K 0 _ + (-1 : ℤ) ^ p • (0 : singularCochain Y ℂ 0) = _
    simp [cocycleProjection]
  | succ q =>
    change _ + (-1 : ℤ) ^ p • singularCoboundary ℂ Y ℂ q
      ((-1 : ℤ) ^ p • K q (β p (q + 1) σ) + θ p q σ) = _
    rw [map_add, LinearMap.mem_ker.1 (hθc p q σ), add_zero, map_zsmul, smul_smul, ← pow_add,
      Even.neg_one_pow ⟨p, rfl⟩, one_smul]
    simp [cocycleProjection]

/-- **Detection.**  A class of a product which vanishes on all cross products of integral cycles
is zero. -/
theorem eq_zero_of_evalClass_crossChain {r : ℕ} (c : singularCohomologyB ℂ (X × Y) ℂ r)
    (h : ∀ (p q : ℕ) (hr : p + q = r) (z : singularChain X p) (w : singularChain Y q)
      (hz : singularChainBoundary X p z = 0) (hw : singularChainBoundary Y q w = 0),
      evalClass (crossChain r z w) (singularChainBoundary_crossChain hr hz hw) c = 0) :
    c = 0 := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  cases r with
  | zero =>
    refine (Submodule.mem_bot ℂ).2 (funext fun ρ => ?_)
    have h1 := h 0 0 rfl (Finsupp.single (fstSimplex ρ) 1) (Finsupp.single (sndSimplex ρ) 1)
      rfl rfl
    change Finsupp.linearCombination ℤ φ.1 _ = 0 at h1
    rw [crossChain, Finsupp.linearCombination_single, one_smul,
      Finsupp.linearCombination_single, one_smul] at h1
    have e : shuffle (List.finRange (0 + 1)) (List.finRange (0 + 1)) =
        Finsupp.single (diagonalList 0) 1 := by
      simp [diagonalList, List.finRange_succ, shuffle_singleton_right]
    rw [e, readList_diagonalList, Finsupp.linearCombination_single, one_smul] at h1
    exact h1
  | succ n =>
    obtain ⟨η, hη⟩ := exists_biCoboundary_eq (n := n) (crossValue φ.1)
      (fun p q hpq => biCoboundary_crossValue φ.2 hpq) fun p q hpq z w hz hw => by
        rw [← linearCombination_crossChain]
        exact (evalClass_mk _ _ φ).symm.trans (h p q hpq z w hz hw)
    obtain ⟨ψ, hψ⟩ := exists_sub_cutValue_crossValue φ.2
    refine ⟨cutValue η n - ψ, ?_⟩
    rw [map_sub, singularCoboundary_cutValue, cutValue_congr hη, hψ, sub_sub_cancel]
    rfl

end StableMappingClass.Recon
