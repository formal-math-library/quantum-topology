/-
The twisted Alexander polynomials of a fibred knot.
-/
import Canon.Knot.Tube
import Canon.TwistedAlexander.Basic
import Canon.TwistedAlexander.Divisibility
import Canon.Algebra.LaurentBreadth
import Canon.Lemmas.Surface.CoveringHomology
import Canon.Lemmas.TwistedAlexander.Detection.KnotFibre
import Canon.Lemmas.TwistedAlexander.FibredOrder
import Canon.Lemmas.TwistedAlexander.IndexCount
import Canon.Lemmas.TwistedAlexander.Space

/-!
# The twisted Alexander polynomials of a fibred knot

Let `φ` generate the first cohomology of the exterior of a knot of the 3-sphere.  Then `φ` maps
onto the integers with the commutator subgroup as kernel, and when the knot is fibred this kernel
is the group of a surface of type `(g(K), 1, 0)`.  For a surjection `α` onto a finite group the
twisted Alexander module is then free over `ℤ` of rank `|G| (2 g(K) - 1) + div φ_α`, so its order
is monic of that breadth.  The unknot is included.

## Main results

* `TwistedAlexanderB.surjective_and_ker_eq_commutator_of_zpowers_eq_top`
* `TwistedAlexanderB.isMonic_and_breadth_of_isFibred_knot`
-/

open Set Metric Topology
open scoped Manifold ContDiff LaurentPolynomial

namespace TwistedAlexanderB

/-- A generator of the homomorphisms to the integers of the group of a knot exterior is onto,
and its kernel is the commutator subgroup. -/
theorem surjective_and_ker_eq_commutator_of_zpowers_eq_top
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    (x₀ : T.exterior) (φ : FundamentalGroup T.exterior x₀ →* Multiplicative ℤ)
    (hφ : Subgroup.zpowers φ = ⊤) :
    Function.Surjective φ ∧ φ.ker = commutator (FundamentalGroup T.exterior x₀) := by
  let e := FundamentalGroup.mulEquivOfHomotopyEquiv T.exteriorHomotopyEquiv x₀
  obtain ⟨ψ, hψ⟩ := K.exists_surjective_fundamentalGroup_complement (T.exteriorHomotopyEquiv x₀)
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1
    (hφ.ge (Subgroup.mem_top (ψ.comp e.toMonoidHom)))
  have hs : Function.Surjective φ := by
    obtain ⟨γ, hγ⟩ := (hψ.comp e.surjective) (Multiplicative.ofAdd 1)
    have h1 : φ γ ^ m = Multiplicative.ofAdd 1 :=
      (DFunLike.congr_fun hm γ).trans hγ
    have h2 : (φ γ).toAdd * m = 1 := by
      rw [mul_comm]
      simpa [smul_eq_mul] using congrArg Multiplicative.toAdd h1
    intro z
    refine ⟨γ ^ (z.toAdd * (φ γ).toAdd), Multiplicative.toAdd.injective ?_⟩
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h2 with h | h <;> simp [map_zpow, h]
  have hcyc : IsCyclic (Abelianization (FundamentalGroup T.exterior x₀)) := by
    have := K.isCyclic_abelianization_fundamentalGroup_complement (T.exteriorHomotopyEquiv x₀)
    exact isCyclic_of_surjective e.abelianizationCongr.symm e.abelianizationCongr.symm.surjective
  exact ⟨hs, φ.ker_eq_commutator_of_isCyclic_abelianization hs⟩

/-- A homomorphism onto the integers has divisibility `1`. -/
theorem divisibility_eq_one_of_surjective {G : Type} [Group G] (ψ : G →* Multiplicative ℤ)
    (hψ : Function.Surjective ψ) : ψ.divisibility = 1 := by
  obtain ⟨γ, hγ⟩ := hψ (Multiplicative.ofAdd 1)
  have hψ1 : ψ ≠ 1 := by
    rintro rfl
    exact absurd (congrArg Multiplicative.toAdd hγ) (by simp)
  have hroot : ψ.divisibility = sSup (rootSet ψ) := by
    unfold MonoidHom.divisibility
    rw [if_neg hψ1]
    rfl
  obtain ⟨χ, hχ⟩ := sSup_rootSet_mem hψ1
  have h1 : (χ γ) ^ sSup (rootSet ψ) = Multiplicative.ofAdd 1 := by
    rw [← hγ]
    conv_rhs => rw [hχ]
    rfl
  have h2 : ((sSup (rootSet ψ) : ℕ) : ℤ) * (χ γ).toAdd = 1 := by
    simpa [smul_eq_mul] using congrArg Multiplicative.toAdd h1
  rw [hroot]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h2 with h | h <;> omega

/-- **Fibred knots satisfy the degree condition.**  If the knot `K` of the 3-sphere is fibred and
`φ` generates the homomorphisms of the group of its exterior to the integers, every surjection
`α` onto a finite group gives a monic twisted Alexander polynomial of breadth
`|G| (2 g(K) - 1) + div φ_α`. -/
theorem isMonic_and_breadth_of_isFibred_knot
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hK : Knot.IsFibred K)
    (T : Knot.Tube K) (x₀ : T.exterior)
    (φ : FundamentalGroup T.exterior x₀ →* Multiplicative ℤ) (hφ : Subgroup.zpowers φ = ⊤)
    (G : Type) [Group G] [Finite G] (α : FundamentalGroup T.exterior x₀ →* G)
    (hα : Function.Surjective α) :
    ∃ Δ : LaurentPolynomial ℤ,
      IsModuleOrder φ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧
      Δ.IsMonic ∧
      WithBot.map (Nat.cast : ℕ → ℤ) Δ.breadth =
        ((Nat.card G * (2 * Knot.genus K - 1) + (φ.comp α.ker.subtype).divisibility : ℤ) :
          WithBot ℤ) := by
  obtain ⟨hs, hker⟩ := surjective_and_ker_eq_commutator_of_zpowers_eq_top T x₀ φ hφ
  have hφ1 : φ ≠ 1 := by
    rintro rfl
    obtain ⟨γ, hγ⟩ := hs (Multiplicative.ofAdd 1)
    exact absurd (congrArg Multiplicative.toAdd hγ) (by simp)
  let e := FundamentalGroup.mulEquivOfHomotopyEquiv T.exteriorHomotopyEquiv x₀
  obtain ⟨S, _, s, hS, ⟨ε⟩⟩ :=
    hK.exists_isOfType_mulEquiv_commutator (T.exteriorHomotopyEquiv x₀)
  obtain ⟨δ⟩ := e.symm.nonempty_commutator_mulEquiv
  let ε' : FundamentalGroup S s ≃* ↥φ.ker :=
    (ε.trans δ).trans (MulEquiv.subgroupCongr hker.symm)
  let ι := φ.ker.subtype.comp ε'.toMonoidHom
  have hinj : Function.Injective ι := φ.ker.subtype_injective.comp ε'.injective
  have hrange : ι.range = φ.ker := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 ε'.surjective, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype]
  obtain ⟨-, ⟨e'⟩⟩ := index_ker_comp_and_nonempty_mulEquiv φ α ι hinj hrange
  have hcardQ : Nat.card ↥(α.comp ι).range = Nat.card ↥(φ.ker.map α) := by
    rw [MonoidHom.range_comp, hrange]
  obtain ⟨r, ⟨a⟩, hpos, -⟩ := hS.exists_addEquiv_abelianization_ker _
    (α.comp ι).rangeRestrict (α.comp ι).rangeRestrict_surjective
  have hr := hpos one_pos
  rw [hcardQ] at hr
  let b : (Fin r → ℤ) ≃ₗ[ℤ] Additive (Abelianization ↥(φ.comp α.ker.subtype).ker) :=
    (a.symm.trans (MulEquiv.toAdditive (((MulEquiv.subgroupCongr
      (α.comp ι).ker_rangeRestrict).trans e').abelianizationCongr))).toIntLinearEquiv
  have : Module.Free ℤ (Additive (Abelianization ↥(φ.comp α.ker.subtype).ker)) :=
    Module.Free.of_equiv b
  have : Module.Finite ℤ (Additive (Abelianization ↥(φ.comp α.ker.subtype).ker)) :=
    Module.Finite.equiv b
  obtain ⟨Δ, hΔ, hmon, hbr⟩ := exists_isGroupPolynomial_isMonic_breadth φ hφ1 α hα
  rw [← b.finrank_eq, Module.finrank_pi, Fintype.card_fin] at hbr
  refine ⟨Δ, (isModuleOrder_iff_isGroupPolynomial φ _ le_rfl Δ).2 hΔ, hmon, ?_⟩
  have hcount := card_map_ker_mul_divisibility φ hφ1 α hα
  rw [divisibility_eq_one_of_surjective φ hs, mul_one] at hcount
  rw [hbr]
  show ((((φ.comp α.ker.subtype).divisibility * r : ℕ) : ℤ) : WithBot ℤ) = _
  refine WithBot.coe_inj.2 ?_
  zify at hr hcount
  push_cast
  linear_combination ((φ.comp α.ker.subtype).divisibility : ℤ) * hr +
    (2 * (Knot.genus K : ℤ) - 1) * hcount

end TwistedAlexanderB
