import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Basic
import Canon.Lemmas.LanglandsStatement.LocalSystems.PlaceValuation

/-!
# Bundles with connection on a curve are bounded

A bundle with connection on a curve is a lattice family `L` of `V` with an additive map on `V`
satisfying the Leibniz rule for the derivation dual to a differential `η` of divisor `c`, which
sends each lattice into its multiples by that differential. The twist of `L` by a divisor has no
sections in low degree and no first cohomology in high degree, with bounds that depend only on
the rank and the degree of `c`. This is what bounds the image of local systems among bundles,
hence the quasi-compactness of their stack.

## Main results

* `CurveField.degree_eq_zero_of_line_connection`: line bundles with connection have degree zero.
-/

open AlgebraicSet Module

namespace SatakeTheory.RankOne.CurveField

open _root_.CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]
  [CharZero k]

omit [CharZero k] in
variable (k K) in
/-- There is a nonzero differential. -/
theorem exists_form_ne_zero : ∃ η : Ω[K⁄k], η ≠ 0 := by
  obtain ⟨t, ht⟩ := exists_transcendental (k := k) (K := K)
  obtain ⟨x, -⟩ := exists_notMem_ring (K := K) ht
  obtain ⟨π, -, hπ⟩ := exists_ord_eq_one x
  exact ⟨_, D_ne_zero_of_ord_eq_one x hπ⟩

variable {η : Ω[K⁄k]}

omit [IsAlgClosed k] in
/-- The derivation dual to a nonzero differential. -/
theorem exists_formDerivation (hη : η ≠ 0) :
    ∃ δ : Derivation k K K, ∀ g, δ g • η = KaehlerDifferential.D k K g := by
  let e : K →ₗ[K] Ω[K⁄k] := LinearMap.toSpanSingleton K _ η
  have he : Function.Bijective e :=
    ⟨smul_left_injective K hη, fun ω => exists_smul_eq_of_ne_zero hη ω⟩
  refine ⟨(LinearEquiv.ofBijective e he).symm.toLinearMap.compDer (KaehlerDifferential.D k K),
    fun g => ?_⟩
  exact (LinearEquiv.ofBijective e he).apply_symm_apply _

/-- The divisor of a differential. -/
theorem exists_formDivisor (hη : η ≠ 0) :
    ∃ c : Place k K →₀ ℤ, ∀ x h, h • η ∈ regularForms x ↔
      ((-c x : ℤ) : WithTop ℤ) ≤ placeOrd x h := by
  classical
  choose n hn using fun x : Place k K => exists_smul_mem_regularForms_iff x hη
  obtain ⟨t, ht⟩ := exists_transcendental (k := k) (K := K)
  have hbad := finite_setOf_notMem_regularForms (k := k) η
  have hneg : ∀ x, η ∈ regularForms x → n x ≤ 0 := fun x hx => by
    have h := (hn x 1).1 (by rwa [one_smul])
    rw [mem_ordGE, or_iff_right one_ne_zero, ord_one] at h
    exact h
  have hfin : (Function.support n).Finite := by
    by_contra hinf
    have hinf' : {x | η ∈ regularForms x ∧ n x < 0}.Infinite := fun hf =>
      hinf ((hf.union hbad).subset fun x hx => by
        by_cases h : η ∈ regularForms x
        · exact Or.inl ⟨h, lt_of_le_of_ne (hneg x h) hx⟩
        · exact Or.inr h)
    -- many zeros of `η` would give more regular forms than the genus
    set B := hbad.toFinset
    set M := (∑ x ∈ B, n x).natAbs + 2 * genus k K + 1
    obtain ⟨S, hSsub, hScard⟩ := hinf'.exists_subset_card_eq M
    let E : Place k K →₀ ℤ := Finsupp.onFinset (B ∪ S)
      (fun x => (if x ∈ S then 1 else 0) - if x ∈ B then n x else 0) fun x hx => by
        by_contra h
        rw [Finset.mem_union, not_or] at h
        simp [h.1, h.2] at hx
    have hdisj : ∀ x ∈ S, x ∉ B := fun x hx hB => hbad.mem_toFinset.1 hB (hSsub hx).1
    have hE : ∀ x f, f ∈ ordGE x (-E x) → f • η ∈ regularForms x := fun x f hf => by
      refine (hn x f).2 (hf.imp_right fun h => le_trans ?_ h)
      rw [Finsupp.onFinset_apply]
      by_cases hS : x ∈ S
      · rw [if_pos hS, if_neg (hdisj x hS)]
        have := (hSsub hS).2
        omega
      · by_cases hB : x ∈ B
        · rw [if_neg hS, if_pos hB]
          omega
        · rw [if_neg hS, if_neg hB]
          have := hneg x (not_not.1 fun h => hB (hbad.mem_toFinset.2 h))
          omega
    let T : H0 (divisorLattice E) →ₗ[k] dualForms (regular : Place k K → Submodule k K) :=
      { toFun := fun f => ⟨LinearMap.toSpanSingleton K _ ((f : K) • η), fun x v hv =>
          smul_mem_regularForms (mem_regular.1 hv) (hE x f (mem_H0.1 f.2 x))⟩
        map_add' := fun f g => Subtype.ext (LinearMap.ext fun v => by simp [add_smul])
        map_smul' := fun a f => Subtype.ext (LinearMap.ext fun v => by
          simp [smul_assoc, smul_comm v a]) }
    have hT : Function.Injective T := fun f g h => Subtype.ext (smul_left_injective K hη (by
      simpa [T] using LinearMap.congr_fun (congrArg Subtype.val h) 1))
    have hL := isLatticeFamily_regular (k := k) (K := K)
    have := hL.isFiniteFamily.2
    have : FiniteDimensional k (dualForms (regular : Place k K → Submodule k K)) :=
      Module.Finite.equiv (LinearEquiv.ofBijective _ (bijective_dualityPairing hL)).symm
    have hle := LinearMap.finrank_le_finrank_of_injective hT
    rw [finrank_dualForms hL] at hle
    have hchi := chi_divisorLattice E
    have hdeg : degree E = (M : ℤ) - ∑ x ∈ B, n x := by
      rw [degree, Finsupp.onFinset_sum _ fun _ => rfl, Finset.sum_sub_distrib,
        Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.union_inter_cancel_right,
        Finset.union_inter_cancel_left]
      simp [hScard]
    rw [chi] at hchi
    have hg : genus k K = finrank k (H1 (regular : Place k K → Submodule k K)) := rfl
    have hM : M = (∑ x ∈ B, n x).natAbs + 2 * genus k K + 1 := rfl
    omega
  refine ⟨-Finsupp.ofSupportFinite n hfin, fun x h => ?_⟩
  rw [hn x h, le_placeOrd_iff, Finsupp.neg_apply, neg_neg, Finsupp.ofSupportFinite_coe]

variable {δ : Derivation k K K} {c : Place k K →₀ ℤ}

/-- **A line bundle with connection has degree zero**: if `θ` becomes regular at each place after
adding the logarithmic derivative of an element of order `z x`, then the `z x` add up to zero. -/
theorem degree_eq_zero_of_line_connection (hδ : ∀ g, δ g • η = KaehlerDifferential.D k K g)
    (hc : ∀ x h, h • η ∈ regularForms x ↔ ((-c x : ℤ) : WithTop ℤ) ≤ placeOrd x h)
    (θ : K) (z : Place k K → ℤ) (hz : ∀ x, ∃ f : K, placeOrd x f = z x ∧
      ((-c x : ℤ) : WithTop ℤ) ≤ placeOrd x (θ + δ f / f)) :
    (Function.support z).Finite ∧ ∑ᶠ x, z x = 0 := by
  have hres : ∀ x, placeResidue x (θ • η) = -(z x : k) := fun x => by
    obtain ⟨f, hf, hreg⟩ := hz x
    have hf0 : f ≠ 0 := (placeOrd x).ne_top_iff.1 (hf ▸ WithTop.coe_ne_top)
    rw [placeOrd_apply x hf0, WithTop.coe_eq_coe] at hf
    obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
    set u := f * π ^ (-z x) with hu
    have hu0 : u ≠ 0 := mul_ne_zero hf0 (zpow_ne_zero _ hπ0)
    have humem : u ∈ x.ring ∧ u⁻¹ ∈ x.ring := by
      have hord : ord x u = 0 := by rw [hu, ← hf]; exact ord_mul_zpow_neg x hf0 hπ0 hπ
      exact ⟨mem_ring_of_ord_nonneg x hord.ge,
        mem_ring_of_ord_nonneg x (by rw [ord_inv, hord, neg_zero])⟩
    have hlog : (δ f / f) • η = (z x : k) • (π⁻¹ • KaehlerDifferential.D k K π) +
        u⁻¹ • KaehlerDifferential.D k K u := by
      have hfu : f = u * π ^ z x := by
        rw [hu, mul_assoc, ← zpow_add₀ hπ0, neg_add_cancel, zpow_zero, mul_one]
      have hquot : δ f / f = (z x : K) * (π⁻¹ * δ π) + u⁻¹ * δ u := by
        rw [hfu, δ.leibniz, δ.leibniz_zpow, zpow_sub_one₀ hπ0]
        simp only [zsmul_eq_mul, smul_eq_mul]
        field_simp
      rw [hquot, add_smul, mul_smul, mul_smul, mul_smul, hδ, hδ, ← map_intCast (algebraMap k K),
        algebraMap_smul]
    have h0 := placeResidue_eq_zero ((hc x _).2 hreg)
    rw [add_smul, map_add, hlog, map_add, map_smul (placeResidue x) (z x : k),
      placeResidue_inv_smul_D x hπ,
      placeResidue_eq_zero (smul_mem_regularForms humem.2 (D_mem_regularForms humem.1)),
      smul_eq_mul, mul_one, add_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hfin : (Function.support z).Finite := by
    refine (finite_setOf_placeResidue_ne_zero (θ • η)).subset fun x hx => ?_
    show placeResidue x (θ • η) ≠ 0
    rw [hres, neg_ne_zero, Int.cast_ne_zero]
    exact hx
  refine ⟨hfin, Int.cast_injective (α := k) ?_⟩
  rw [Int.cast_zero, show ((∑ᶠ x, z x : ℤ) : k) = ∑ᶠ x, (z x : k) from
      (Int.castAddHom k).map_finsum hfin, ← neg_eq_zero, ← finsum_neg_distrib,
    ← finsum_placeResidue_eq_zero (k := k) (θ • η)]
  exact finsum_congr fun x => (hres x).symm

end SatakeTheory.RankOne.CurveField
