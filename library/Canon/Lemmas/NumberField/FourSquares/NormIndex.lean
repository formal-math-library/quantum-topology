import Canon.Lemmas.NumberField.FourSquares.QuadraticPlaces
import Canon.Lemmas.NumberField.FourSquares.ClassGenerators

/-!
# The index of the norms of `S`-units in a quadratic extension

For a totally complex number field, a nonsquare `x` and a finite set `S` of finite places that
generates the class group and contains the places where `x` is no unit or that divide `2`, the
`S`-units modulo norms from the quadratic extension number at most half of `2 ^ n`, where `n`
counts the places of `S` at which `x` is not a square.
-/

open IsDedekindDomain WithZero NumberField

namespace NumberField.LocalSquares

/-- All but finitely many places give valuation one to a nonzero element. -/
theorem exists_finset_valuation_eq_one {K : Type*} [Field K] [NumberField K] {m : K} (hm : m ≠ 0) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 K)), ∀ v ∉ T, v.valuation K m = 1 := by
  classical
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) m
  have hr : r ≠ 0 := fun h => hm (by simp [h])
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have fin : ∀ a : 𝓞 K, a ≠ 0 →
      {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ Ideal.span {a}}.Finite :=
    fun a ha => Ideal.finite_factors (by simpa using ha)
  refine ⟨(fin r hr).toFinset ∪ (fin s hs0).toFinset, fun v hv => ?_⟩
  simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or] at hv
  have h1 : ∀ a : 𝓞 K, ¬ v.asIdeal ∣ Ideal.span {a} → v.valuation K (algebraMap _ K a) = 1 :=
    fun a ha => le_antisymm (v.valuation_le_one a)
      (not_lt.1 fun h => ha ((v.valuation_lt_one_iff_dvd a).1 h))
  rw [map_div₀, h1 r hv.1, h1 s hv.2, div_one]

variable {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K]

/-- The norms of `S`-units from a quadratic extension have small index in the `S`-units. -/
theorem exists_norms_index_le {x : K} (hx : x ≠ 0) (hsq : ¬ IsSquare x)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (hgen : Generates S)
    (hS : ∀ v ∉ S, v.valuation K x = 1 ∧ v.valuation K 2 = 1)
    (N : Finset (HeightOneSpectrum (𝓞 K)))
    (hN : ∀ v ∈ S, v ∉ N → Units.mk0 x hx ∈ localSquares v) :
    ∃ H : Subgroup Kˣ, H ≤ norms x ∧ H.relIndex (sUnits S) ≠ 0 ∧
      2 * H.relIndex (sUnits S) ≤ 2 ^ N.card := by
  classical
  obtain ⟨M, _, _, _, ⟨D⟩⟩ := exists_quadraticData hsq
  choose w₀ hw₀ using QuadraticData.exists_below_eq (K := K) (M := M)
  set S' := S.biUnion fun v => {w₀ v, D.conj (w₀ v)} with hS'def
  have hmem : ∀ w, w ∈ S' ↔ QuadraticData.below (K := K) w ∈ S := by
    intro w
    simp only [hS'def, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨v, hv, rfl | rfl⟩
      · rwa [hw₀]
      · rwa [D.below_conj, hw₀]
    · exact fun h => ⟨_, h, D.eq_or_eq_conj (by rw [hw₀])⟩
  set A := sUnits S' with hA
  let τ : M ≃+* M := D.σ.toRingEquiv
  have hστ : ∀ m, τ (τ m) = m := D.σ_σ
  let emb : Kˣ →* Mˣ := Units.map (algebraMap K M : K →* M)
  have hemb : Function.Injective emb :=
    Units.map_injective (FaithfulSMul.algebraMap_injective K M)
  have hneg : (-1 : Mˣ) ∈ A := (mem_sUnits _).2 fun w _ => by simp
  have hstable : ∀ a ∈ A, Units.map (τ : M →* M) a ∈ A := by
    intro a ha
    rw [hA, mem_sUnits] at ha ⊢
    intro w hw
    show w.valuation M (D.σ a) = 1
    rw [← D.valuation_conj]
    exact ha _ fun h => hw ((hmem w).2 (D.below_conj w ▸ (hmem _).1 h))
  have hfix : A ⊓ (Subgroup.involutionDiv τ).ker = (sUnits S).map emb := by
    ext m
    rw [Subgroup.mem_inf, MonoidHom.mem_ker, Subgroup.involutionDiv_apply, div_eq_one,
      Subgroup.mem_map]
    constructor
    · rintro ⟨hm, hfixed⟩
      obtain ⟨k, hk⟩ := D.exists_of_fixed (m := (m : M)) (congrArg Units.val hfixed).symm
      have hk0 : k ≠ 0 := fun h => m.ne_zero (by rw [← hk, h, map_zero])
      refine ⟨Units.mk0 k hk0, (mem_sUnits S).2 fun v hv => ?_, Units.ext hk⟩
      have := (mem_sUnits S').1 hm (w₀ v) (fun h => hv (hw₀ v ▸ (hmem _).1 h))
      rw [← hk, QuadraticData.valuation_algebraMap (K := K), hw₀] at this
      exact (pow_eq_one_iff.1 this).resolve_right (QuadraticData.ram_pos _).ne'
    · rintro ⟨k, hk, rfl⟩
      refine ⟨(mem_sUnits S').2 fun w hw => ?_, Units.ext (D.σ.commutes (k : K)).symm⟩
      show w.valuation M (algebraMap K M k) = 1
      rw [QuadraticData.valuation_algebraMap (K := K),
        (mem_sUnits S).1 hk _ (fun h => hw ((hmem w).2 h)), one_pow]
  have h90 : A ⊓ (Subgroup.involutionNorm τ).ker ≤ A.map (Subgroup.involutionDiv τ) := by
    rintro u ⟨huA, hu⟩
    have hu1 : (u : M) * D.σ u = 1 := congrArg Units.val (MonoidHom.mem_ker.1 hu)
    obtain ⟨m, hm⟩ : ∃ m : Mˣ, (m : M) = (u : M) * D.σ m := by
      by_cases h : (1 : M) + u = 0
      · refine ⟨Units.mk0 D.j D.j_ne, ?_⟩
        rw [Units.val_mk0, D.σ_j, eq_neg_of_add_eq_zero_right h, neg_one_mul, neg_neg]
      · exact ⟨Units.mk0 _ h, by rw [Units.val_mk0, map_add, map_one, mul_add, hu1]; ring⟩
    have hequal : ∀ w, w ∉ S' → (D.conj w).valuation M (m : M) = w.valuation M (m : M) := by
      intro w hw
      rw [D.valuation_conj]
      conv_rhs => rw [hm, map_mul, (mem_sUnits S').1 huA w hw, one_mul]
    choose k hk using fun v : {v // v ∉ S} => D.exists_valuation_eq (w₀ v.1)
      (by rw [hw₀]; exact (hS _ v.2).1) (by rw [hw₀]; exact (hS _ v.2).2) m.ne_zero
    obtain ⟨T₀, hT₀⟩ := exists_finset_valuation_eq_one (m.ne_zero)
    let n : HeightOneSpectrum (𝓞 K) → ℤ :=
      fun v => if h : v ∈ S then 0 else log (v.valuation K (k ⟨v, h⟩))
    obtain ⟨l, hl⟩ := exists_of_valuations hgen n (T₀.image (QuadraticData.below (K := K))) (by
      intro v hvT hvS
      have h1 := hT₀ (w₀ v) fun h => hvT (Finset.mem_image.2 ⟨_, h, hw₀ v⟩)
      rw [hk ⟨v, hvS⟩, QuadraticData.valuation_algebraMap (K := K), hw₀] at h1
      simp only [n, dif_neg hvS, (pow_eq_one_iff.1 h1).resolve_right (QuadraticData.ram_pos _).ne',
        log_one])
    refine ⟨m / emb l, (mem_sUnits S').2 fun w hw => ?_, ?_⟩
    · set v := QuadraticData.below (K := K) w
      have hv : v ∉ S := fun h => hw ((hmem w).2 h)
      have hk0 : k ⟨v, hv⟩ ≠ 0 := fun h => m.ne_zero
        ((w₀ v).valuation M |>.zero_iff.1 (by rw [hk ⟨v, hv⟩, h, map_zero, map_zero]))
      have hw0 : w₀ v ∉ S' := fun h => hv (hw₀ v ▸ (hmem _).1 h)
      have hmw : ∀ w', w' = w₀ v ∨ w' = D.conj (w₀ v) →
          w'.valuation M (m : M) = w'.valuation M (algebraMap K M (l : K)) := by
        have h0 : (w₀ v).valuation M (m : M) = (w₀ v).valuation M (algebraMap K M (l : K)) := by
          rw [hk ⟨v, hv⟩, QuadraticData.valuation_algebraMap (K := K),
            QuadraticData.valuation_algebraMap (K := K), hw₀, hl v hv]
          simp only [n, dif_neg hv, exp_log ((v.valuation K).ne_zero_iff.2 hk0)]
        rintro w' (rfl | rfl)
        · exact h0
        · rw [hequal _ hw0, D.valuation_conj, D.σ.commutes, h0]
      rw [Units.val_div_eq_div_val, map_div₀, hmw w (D.eq_or_eq_conj (hw₀ v).symm)]
      exact div_self (by simp)
    · refine Units.ext ?_
      rw [Subgroup.involutionDiv_apply, map_div, div_div_div_eq, Units.val_div_eq_div_val]
      simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_coe, emb, τ]
      show (m : M) * D.σ (algebraMap K M l) / (algebraMap K M l * D.σ m) = u
      rw [D.σ.commutes]
      nth_rw 1 [hm]
      field_simp
  have hsqA : A.sqIndex ≠ 0 := by rw [hA, sqIndex_sUnits]; positivity
  have key := Subgroup.relIndex_norm_mul τ A hστ hneg hstable hsqA h90
  rw [hfix, Subgroup.sqIndex_eq_map_of_injective emb hemb] at key
  refine ⟨(A.map (Subgroup.involutionNorm τ)).comap emb, ?_, ?_, ?_⟩
  · rintro k ⟨a, -, hka⟩
    obtain ⟨y, z, hyz⟩ := D.coords (a : M)
    refine ⟨y, z, FaithfulSMul.algebraMap_injective K M ?_⟩
    rw [← D.norm_coords, ← hyz]
    exact (congrArg Units.val hka).symm
  · rw [Subgroup.relIndex_comap]
    intro h
    rw [h, zero_mul, sqIndex_sUnits] at key
    exact (pow_pos (pow_pos two_pos _) 2).ne key
  · rw [Subgroup.relIndex_comap]
    rw [hA, sqIndex_sUnits, sqIndex_sUnits, D.card_infinitePlace] at key
    set h := (A.map (Subgroup.involutionNorm τ)).relIndex ((sUnits S).map emb)
    have hcard : 2 * S.card ≤ S'.card + N.card := by
      rw [hS'def, Finset.card_biUnion]
      · calc 2 * S.card = ∑ v ∈ S, 2 := by simp [mul_comm]
          _ ≤ ∑ v ∈ S, (({w₀ v, D.conj (w₀ v)} : Finset _).card + if v ∈ N then 1 else 0) := by
            refine Finset.sum_le_sum fun v hv => ?_
            by_cases hvN : v ∈ N
            · rw [if_pos hvN]
              have := Finset.card_pos.2 ⟨w₀ v, Finset.mem_insert_self _ {D.conj (w₀ v)}⟩
              omega
            · rw [if_neg hvN, Finset.card_pair]
              exact (D.conj_ne hx _ (by rw [hw₀]; exact hN v hv hvN)).symm
          _ ≤ _ := by
            rw [Finset.sum_add_distrib, Finset.sum_boole]
            exact Nat.add_le_add_left (by
              simpa using Finset.card_le_card (fun v hv => (Finset.mem_filter.1 hv).2)) _
      · intro a _ b _ hab
        simp only [Function.onFun, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
        rintro w (rfl | rfl) (h | h) <;> apply hab <;>
          first
          | (have h' := congrArg (QuadraticData.below (K := K)) h
             simpa only [D.below_conj, hw₀] using h')
    have h2 : h * (2 * 2 ^ (2 * Fintype.card (InfinitePlace K) + S'.card))
        = 2 ^ (2 * Fintype.card (InfinitePlace K) + 2 * S.card) := by
      rw [key, ← pow_mul]; ring_nf
    refine Nat.le_of_mul_le_mul_right (?_ : _ * 2 ^ (2 * Fintype.card (InfinitePlace K) + S'.card)
      ≤ _ * 2 ^ (2 * Fintype.card (InfinitePlace K) + S'.card)) (pow_pos two_pos _)
    calc 2 * h * _ = h * (2 * 2 ^ (2 * Fintype.card (InfinitePlace K) + S'.card)) := by ring
      _ ≤ 2 ^ (2 * Fintype.card (InfinitePlace K) + (S'.card + N.card)) := by
        rw [h2]; exact Nat.pow_le_pow_right two_pos (by omega)
      _ = _ := by rw [← pow_add]; ring_nf

end NumberField.LocalSquares
