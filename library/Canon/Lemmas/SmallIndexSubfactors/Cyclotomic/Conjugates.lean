import Canon.FieldTheory.MaxCyclotomic
import Canon.Lemmas.FieldTheory.RootsOfUnityClosure
import Canon.Lemmas.SmallIndexSubfactors.Cyclotomic.SmallMeanSquare
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/-!
# Conjugates of a cyclotomic integer of small mean square

The conjugates of a cyclotomic integer `f z`, `z` a primitive `N`th root of unity, are the `f w`
over the primitive `N`th roots of unity, each taken equally often. So a real cyclotomic integer
`β > 2` whose other conjugates are real of absolute value below `2` and whose squared conjugates
have mean below `9 / 4` is neither a sum of two roots of unity nor of degree above `48`.

## Main results

* `SmallIndexSubfactors.exists_aeval_conjugates`: the conjugates as values at primitive roots.
* `SmallIndexSubfactors.natDegree_minpoly_le`: the bound on the degree.
-/

open Polynomial Finset

namespace SmallIndexSubfactors

/-- The roots of the minimal polynomial of an algebraic integer are distinct. -/
theorem card_toFinset_aroots_minpoly {β : ℂ} (hint : IsIntegral ℤ β) :
    ((minpoly ℤ β).aroots ℂ).toFinset.card = (minpoly ℤ β).natDegree := by
  classical
  rw [Multiset.toFinset_card_of_nodup, IsAlgClosed.card_aroots_eq_natDegree_of_leadingCoeff_ne_zero
    (by rw [(minpoly.monic hint).leadingCoeff, map_one]; exact one_ne_zero)]
  rw [aroots_def, ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ |>.symm, ← Polynomial.map_map,
    ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint]
  exact nodup_roots ((minpoly.irreducible (hint.tower_top (A := ℚ))).separable.map)

/-- An algebraic integer in a cyclotomic field is a polynomial in a root of unity, and the values
of that polynomial at the primitive roots run through its conjugates equally often. -/
theorem exists_aeval_conjugates {β : ℂ} (hβ : β ∈ maxCyclotomic ℂ) (hint : IsIntegral ℤ β) :
    ∃ (N : ℕ) (f : ℤ[X]) (z : ℂ), 0 < N ∧ IsPrimitiveRoot z N ∧ aeval z f = β ∧
      ∀ F : ℂ → ℝ, ((minpoly ℤ β).natDegree : ℝ) * ∑ w ∈ primitiveRoots N ℂ, F (aeval w f) =
        N.totient * ∑ r ∈ ((minpoly ℤ β).aroots ℂ).toFinset, F r := by
  classical
  obtain ⟨N, z, hN, hz, hmem⟩ := (RootsOfUnityClosure.mem_closure_iff_exists_mem_adjoin ℂ).1 hβ
  have : NeZero N := ⟨hN⟩
  have hN0 := Nat.pos_of_ne_zero hN
  have hK : IsCyclotomicExtension {N} ℚ (IntermediateField.adjoin ℚ {z}) := by
    change IsCyclotomicExtension {N} ℚ (IntermediateField.adjoin ℚ {z}).toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      ((hz.isIntegral hN0).tower_top).isAlgebraic]
    exact hz.adjoin_isCyclotomicExtension ℚ
  let ζ : IntermediateField.adjoin ℚ {z} := IntermediateField.AdjoinSimple.gen ℚ z
  have hζ : IsPrimitiveRoot ζ N := IsPrimitiveRoot.coe_submonoidClass_iff.mp hz
  have hint' : IsIntegral ℤ (⟨β, hmem⟩ : IntermediateField.adjoin ℚ {z}) :=
    (isIntegral_algHom_iff ((IntermediateField.adjoin ℚ {z}).val.restrictScalars ℤ)
      Subtype.val_injective).1 hint
  have := IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton (n := N) hζ
  obtain ⟨⟨y, hy⟩, hyβ⟩ := (IsIntegralClosure.isIntegral_iff (A := Algebra.adjoin ℤ {ζ})).1 hint'
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨f, rfl⟩ := hy
  have hzf : aeval z f = β := by
    have := congrArg Subtype.val hyβ
    simp only at this
    rw [← this]
    exact aeval_algHom_apply ((IntermediateField.adjoin ℚ {z}).val.restrictScalars ℤ) ζ f
  refine ⟨N, f, z, hN0, hz, hzf, fun F => ?_⟩
  have hmin : minpoly ℚ β = (minpoly ℤ β).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  set G := minpoly ℤ β
  have hGm : G.Monic := minpoly.monic hint
  -- the values at the primitive roots are roots, and every root is taken
  have hroot : ∀ w : ℂ, IsPrimitiveRoot w N → aeval (aeval w f) G = 0 := fun w hw => by
    rw [← aeval_comp]
    exact aeval_eq_zero_of_isPrimitiveRoot hN0 hz hw (by
      rw [aeval_comp, hzf]; exact minpoly.aeval _ _)
  have hsurj : ∀ r ∈ (G.aroots ℂ).toFinset, ∃ w : ℂ, IsPrimitiveRoot w N ∧ aeval w f = r := by
    intro r hr
    have hr' : r ∈ (minpoly ℚ (⟨β, hmem⟩ : IntermediateField.adjoin ℚ {z})).rootSet ℂ := by
      have : minpoly ℚ (⟨β, hmem⟩ : IntermediateField.adjoin ℚ {z}) = minpoly ℚ β :=
        (minpoly.algHom_eq (IntermediateField.adjoin ℚ {z}).val Subtype.val_injective _).symm
      rw [this, mem_rootSet, hmin]
      rw [Multiset.mem_toFinset, mem_aroots] at hr
      exact ⟨(hGm.map _).ne_zero, by rw [aeval_map_algebraMap]; exact hr.2⟩
    have hfin : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {z}) :=
      IntermediateField.adjoin.finiteDimensional ((hz.isIntegral hN0).tower_top)
    rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly ℂ] at hr'
    obtain ⟨σ, hσ⟩ := hr'
    refine ⟨σ ζ, hζ.map_of_injective σ.toRingHom.injective, ?_⟩
    rw [← hσ]
    simp only [← hyβ]
    exact aeval_algHom_apply (σ.restrictScalars ℤ) ζ f
  have hmaps : ∀ w ∈ primitiveRoots N ℂ, aeval w f ∈ (G.aroots ℂ).toFinset := fun w hw =>
    Multiset.mem_toFinset.2 (mem_aroots.2 ⟨hGm.ne_zero, hroot w ((mem_primitiveRoots hN0).1 hw)⟩)
  -- all fibres have the same size
  set m : ℂ → ℕ := fun r => ((primitiveRoots N ℂ).filter fun w => aeval w f = r).card
  have hle : ∀ r ∈ (G.aroots ℂ).toFinset, ∀ s ∈ (G.aroots ℂ).toFinset, m r ≤ m s := by
    intro r hr s hs
    obtain ⟨u, hu, hur⟩ := hsurj r hr
    obtain ⟨v, hv, hvs⟩ := hsurj s hs
    obtain ⟨j, -, hj, rfl⟩ := hu.isPrimitiveRoot_iff.1 hv
    refine Finset.card_le_card_of_injOn (· ^ j) (fun w hw => ?_) fun a ha b hb hab => ?_
    · obtain ⟨hw, hwr⟩ := Finset.mem_filter.1 hw
      rw [mem_primitiveRoots hN0] at hw
      refine Finset.mem_filter.2 ⟨(mem_primitiveRoots hN0).2 (hw.pow_of_coprime j hj), ?_⟩
      obtain ⟨i, -, rfl⟩ := hu.eq_pow_of_pow_eq_one hw.pow_eq_one
      have h0 : aeval u (f.comp (X ^ i) - f) = 0 := by
        rw [map_sub, aeval_comp, map_pow, aeval_X, hwr, hur, sub_self]
      have h1 := aeval_eq_zero_of_isPrimitiveRoot hN0 hu hv h0
      rw [map_sub, aeval_comp, map_pow, aeval_X, sub_eq_zero, hvs] at h1
      change aeval ((u ^ i) ^ j) f = s
      rw [← h1, ← pow_mul, ← pow_mul, mul_comm]
    · have ha' := (mem_primitiveRoots hN0).1 (Finset.mem_filter.1 ha).1
      have hb' := (mem_primitiveRoots hN0).1 (Finset.mem_filter.1 hb).1
      obtain ⟨i, hi, rfl⟩ := ha'.eq_pow_of_pow_eq_one hb'.pow_eq_one
      have h2 : (a ^ j) ^ i = a ^ j := by rw [← pow_mul, mul_comm, pow_mul]; exact hab.symm
      have hp := ha'.pow_of_coprime j hj
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hN0) with h1 | h1
      · obtain rfl : a = 1 := IsPrimitiveRoot.one_right_iff.1 (by rwa [← h1] at ha')
        rw [one_pow]
      · rw [hp.pow_inj hi h1 (h2.trans (pow_one _).symm), pow_one]
  have hcard : (G.aroots ℂ).toFinset.card = G.natDegree := card_toFinset_aroots_minpoly hint
  obtain ⟨r₀, hr₀⟩ : ∃ r, r ∈ (G.aroots ℂ).toFinset := ⟨_, hmaps z ((mem_primitiveRoots hN0).2 hz)⟩
  have hm : ∀ r ∈ (G.aroots ℂ).toFinset, m r = m r₀ := fun r hr =>
    le_antisymm (hle r hr r₀ hr₀) (hle r₀ hr₀ r hr)
  have htot : N.totient = G.natDegree * m r₀ := by
    rw [← Complex.card_primitiveRoots, Finset.card_eq_sum_card_fiberwise hmaps, ← hcard,
      ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl hm
  rw [htot, Nat.cast_mul, mul_assoc, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum _ _
    (m r₀ : ℝ)]
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.1 hw).2], Finset.sum_const,
    nsmul_eq_mul, ← hm r hr]

/-- **Small mean square bounds the degree.** A real cyclotomic integer `β > 2` all other
conjugates of which are real of absolute value below `2`, the squares of the conjugates having
mean below `9 / 4`, has degree at most `48`. -/
theorem natDegree_minpoly_le {β : ℝ} (hβ : (β : ℂ) ∈ maxCyclotomic ℂ)
    (hint : IsIntegral ℤ (β : ℂ)) (h2 : 2 < β)
    (hout : ∀ r ∈ ((minpoly ℤ (β : ℂ)).aroots ℂ).toFinset, r ≠ β → r.im = 0 ∧ ‖r‖ < 2)
    (hsum : ∑ r ∈ ((minpoly ℤ (β : ℂ)).aroots ℂ).toFinset, ‖r‖ ^ 2 <
      9 / 4 * (minpoly ℤ (β : ℂ)).natDegree) :
    (minpoly ℤ (β : ℂ)).natDegree ≤ 48 := by
  classical
  obtain ⟨N, f, z, hN, hz, hzf, hconj⟩ := exists_aeval_conjugates hβ hint
  set G := minpoly ℤ (β : ℂ)
  have hd : (0 : ℝ) < G.natDegree := by exact_mod_cast minpoly.natDegree_pos hint
  have hms : ∑ w ∈ primitiveRoots N ℂ, ‖aeval w f‖ ^ 2 < 9 / 4 * N.totient := by
    refine lt_of_mul_lt_mul_left ?_ hd.le
    rw [hconj fun r => ‖r‖ ^ 2]
    calc _ < (N.totient : ℝ) * (9 / 4 * G.natDegree) :=
          mul_lt_mul_of_pos_left hsum (by exact_mod_cast Nat.totient_pos.2 hN)
      _ = _ := by ring
  rcases exists_of_sum_sq_lt hN hz hms with ⟨x, y, hx, hy, hxy⟩ | ⟨ξ, ζ, g, hξ, hζ, hg⟩
  · exfalso
    have := congrArg norm (hzf.symm.trans hxy)
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
    have h := norm_add_le x y
    rw [hx.norm_eq_one, hy.norm_eq_one] at h
    linarith
  rw [hzf] at hg
  -- the square lies in the field of 210th roots of unity
  set b : ℂ := (β : ℂ) ^ 2
  have hb : b = aeval ζ (g * g.comp (X ^ 209)) := by
    have hζinv : (starRingEnd ℂ) ζ = ζ ^ 209 := by
      rw [← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hζ (by norm_num))]
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← pow_succ', hζ]
    have hξ1 : ξ * (starRingEnd ℂ) ξ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hξ.norm_eq_one]
      norm_num
    calc b = (β : ℂ) * (starRingEnd ℂ) (β : ℂ) := by rw [Complex.conj_ofReal]; exact pow_two _
      _ = ξ * (starRingEnd ℂ) ξ * (aeval ζ g * (starRingEnd ℂ) (aeval ζ g)) := by
        rw [hg, map_mul]; ring
      _ = _ := by
        rw [hξ1, one_mul, map_mul, aeval_comp, map_pow, aeval_X, ← hζinv]
        congr 1
        exact (aeval_algHom_apply (Complex.conjAe.toAlgHom.restrictScalars ℤ) ζ g).symm
  have hζint : IsIntegral ℚ ζ :=
    IsIntegral.of_pow (by norm_num : 0 < 210) (hζ ▸ isIntegral_one)
  have hM : (minpoly ℚ b).natDegree ≤ 48 := by
    have hmem : b ∈ IntermediateField.adjoin ℚ {ζ} := by
      rw [hb]
      exact (aeval_algHom_apply ((IntermediateField.adjoin ℚ {ζ}).val.restrictScalars ℤ)
        (IntermediateField.AdjoinSimple.gen ℚ ζ) _).symm ▸ SetLike.coe_mem _
    have := IntermediateField.adjoin.finiteDimensional hζint
    refine le_trans ?_ ((minpoly.natDegree_le (A := ℚ)
      (⟨b, hmem⟩ : IntermediateField.adjoin ℚ {ζ})).trans ?_)
    · exact (congrArg natDegree (minpoly.algHom_eq (IntermediateField.adjoin ℚ {ζ}).val
        Subtype.val_injective (⟨b, hmem⟩ : IntermediateField.adjoin ℚ {ζ}))).le
    have hord : orderOf ζ ∣ 210 := orderOf_dvd_of_pow_eq_one hζ
    rw [IntermediateField.adjoin.finrank hζint,
      ← cyclotomic_eq_minpoly_rat (IsPrimitiveRoot.orderOf ζ) (Nat.pos_of_dvd_of_pos hord
        (by norm_num)), natDegree_cyclotomic]
    exact (Nat.le_of_dvd (Nat.totient_pos.2 (by norm_num)) (Nat.totient_dvd_of_dvd hord)).trans
      (by decide)
  -- no two conjugates have the same square
  set s := (G.aroots ℂ).toFinset
  have hs : ∀ r ∈ s, aeval r G = 0 := fun r hr => (mem_aroots.1 (Multiset.mem_toFinset.1 hr)).2
  have hneg : ∀ r ∈ s, -r ∈ s → r = 0 := by
    intro r hr hr'
    by_contra hne
    have hdvd : G ∣ G.comp (-X) := by
      refine minpoly.isIntegrallyClosed_dvd hint ?_
      have hrint : IsIntegral ℤ r := ⟨G, minpoly.monic hint, by rw [← aeval_def]; exact hs r hr⟩
      have hmr : minpoly ℤ r = G :=
        eq_of_monic_of_associated (minpoly.monic hrint) (minpoly.monic hint)
          ((minpoly.irreducible hrint).associated_of_dvd (minpoly.irreducible hint)
            (minpoly.isIntegrallyClosed_dvd hrint (hs r hr)))
      obtain ⟨c, hc⟩ := minpoly.isIntegrallyClosed_dvd (p := G.comp (-X)) hrint
        (by rw [aeval_comp, map_neg, aeval_X]; exact hs _ hr')
      rw [hc, hmr, map_mul, minpoly.aeval, zero_mul]
    have h0 : aeval (-(β : ℂ)) G = 0 := by
      obtain ⟨c, hc⟩ := hdvd
      have : aeval (β : ℂ) (G.comp (-X)) = 0 := by rw [hc, map_mul, minpoly.aeval, zero_mul]
      simpa [aeval_comp] using this
    have hb0 := (hout _ (Multiset.mem_toFinset.2 (mem_aroots.2
      ⟨(minpoly.monic hint).ne_zero, h0⟩)) fun h => by
        have := congrArg Complex.re h
        simp at this
        linarith).2
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hb0
    linarith
  have hbint : IsIntegral ℚ b := (hint.tower_top (A := ℚ)).pow 2
  have hsq : ∀ r ∈ s, aeval (r ^ 2) (minpoly ℚ b) = 0 := by
    intro r hr
    have hβroot : aeval (β : ℂ) ((minpoly ℚ b).comp (X ^ 2)) = 0 := by
      rw [aeval_comp, map_pow, aeval_X]; exact minpoly.aeval _ _
    obtain ⟨c, hc⟩ := minpoly.dvd ℚ (β : ℂ) hβroot
    have : aeval r ((minpoly ℚ b).comp (X ^ 2)) = 0 := by
      rw [hc, map_mul, minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, aeval_map_algebraMap,
        hs r hr, zero_mul]
    rwa [aeval_comp, map_pow, aeval_X] at this
  have hinj : Set.InjOn (· ^ 2) (s : Set ℂ) := fun r hr r' hr' h => by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ h with h | h
    · exact h
    · have := hneg r' hr' (h ▸ hr)
      rw [h, this, neg_zero]
  calc G.natDegree ≤ s.card := (card_toFinset_aroots_minpoly hint).ge
    _ ≤ ((minpoly ℚ b).aroots ℂ).toFinset.card :=
        Finset.card_le_card_of_injOn (· ^ 2) (fun r hr => Multiset.mem_toFinset.2
          (mem_aroots.2 ⟨minpoly.ne_zero hbint, hsq r hr⟩)) hinj
    _ ≤ (minpoly ℚ b).natDegree := (Multiset.toFinset_card_le _).trans
        (by rw [aroots_def, ← natDegree_map (algebraMap ℚ ℂ)]; exact card_roots' _)
    _ ≤ 48 := hM

end SmallIndexSubfactors
