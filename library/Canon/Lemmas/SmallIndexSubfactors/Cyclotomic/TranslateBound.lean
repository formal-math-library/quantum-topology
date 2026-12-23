import Canon.Lemmas.SmallIndexSubfactors.Cyclotomic.Conjugates
import Canon.Lemmas.SmallIndexSubfactors.Cyclotomic.TranslateCheck
import Canon.Lemmas.SmallIndexSubfactors.NumberTheory.NormalSplitting
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# The moduli of the translates are not cyclotomic

For a checked family the root `y > 2` of the equation of a translate is not cyclotomic. The other
factors of the equation have only roots `z + z⁻¹` with `z` a root of unity of one of the checked
orders (Kronecker), so their degree is bounded. For a large translate the degree of `y` then
exceeds `48` while the squares of its conjugates have mean below `9 / 4`, which the descent
forbids. For a small translate the minimal polynomial of `y` has a simple root modulo the
certifying prime without splitting there.

This is the statement that Calegari, Morrison and Snyder prove for all translates beyond a bound.

## Main results

* `SmallIndexSubfactors.Translates.Family.notMem_maxCyclotomic`: the root `y` is not cyclotomic.
* `SmallIndexSubfactors.Translates.Family.sq_notMem_maxCyclotomic`: the square of the modulus is
  not cyclotomic.
-/

open Polynomial

namespace SmallIndexSubfactors.Translates

/-- An algebraic integer all conjugates of which lie strictly between `-2` and `2` is `z + z⁻¹`
for a root of unity `z`. -/
theorem exists_add_inv_eq {H : ℤ[X]} (hH : H.Monic) {ρ : ℂ} (hρ : aeval ρ H = 0)
    (hroots : ∀ w : ℂ, aeval w H = 0 → w.im = 0 ∧ -2 < w.re ∧ w.re < 2) :
    ∃ (N : ℕ) (z : ℂ), 3 ≤ N ∧ IsPrimitiveRoot z N ∧ z + z⁻¹ = ρ := by
  obtain ⟨him, hlo, hhi⟩ := hroots ρ hρ
  set b := Real.sqrt (1 - ρ.re ^ 2 / 4)
  have hb2 : b ^ 2 = 1 - ρ.re ^ 2 / 4 := Real.sq_sqrt (by nlinarith)
  set z : ℂ := ⟨ρ.re / 2, b⟩
  have hquad : z * z - ρ * z + 1 = 0 := by
    apply Complex.ext <;> simp [z, him] <;> nlinarith
  have hz0 : z ≠ 0 := fun h => by simp [h] at hquad
  have hsum : z + z⁻¹ = ρ := by
    field_simp
    linear_combination hquad
  have hint : IsIntegral ℤ z := by
    refine isIntegral_trans (A := integralClosure ℤ ℂ) z ⟨X ^ 2 - C (⟨ρ, H, hH, ?_⟩ :
      integralClosure ℤ ℂ) * X + 1, ?_, ?_⟩
    · rw [← aeval_def]; exact hρ
    · monicity!
    · simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_one]
      change z ^ 2 - ρ * z + 1 = 0
      rw [pow_two]
      exact hquad
  have := IntermediateField.adjoin.finiteDimensional (hint.tower_top (A := ℚ))
  have : NumberField (IntermediateField.adjoin ℚ {z}) := {}
  let z' : IntermediateField.adjoin ℚ {z} := IntermediateField.AdjoinSimple.gen ℚ z
  have hz' : z' ≠ 0 := fun h => hz0 (congrArg Subtype.val h)
  have hH' : aeval (z' + z'⁻¹) H = 0 := Subtype.val_injective <| by
    rw [show ((aeval (z' + z'⁻¹) H : IntermediateField.adjoin ℚ {z}) : ℂ) =
      aeval ((z' + z'⁻¹ : IntermediateField.adjoin ℚ {z}) : ℂ) H from
      (aeval_algHom_apply ((IntermediateField.adjoin ℚ {z}).val.restrictScalars ℤ) _ H).symm]
    simp [z', hsum, hρ]
  obtain ⟨k, hk, hk1⟩ := NumberField.Embeddings.pow_eq_one_of_norm_eq_one
    (IntermediateField.adjoin ℚ {z}) ℂ
    ((isIntegral_algHom_iff ((IntermediateField.adjoin ℚ {z}).val.restrictScalars ℤ)
      Subtype.val_injective).1 hint) (x := z') fun φ => by
    have h0 : φ z' ≠ 0 := (map_ne_zero φ).2 hz'
    have hw := hroots (φ z' + (φ z')⁻¹) (by
      rw [← map_inv₀, ← map_add]
      exact (aeval_algHom_apply φ.toIntAlgHom _ H).trans (by rw [hH', map_zero]))
    obtain ⟨hwim, hwlo, hwhi⟩ := hw
    set w := φ z'
    have hn : 0 < Complex.normSq w := Complex.normSq_pos.2 h0
    have hre : (w + w⁻¹).re = w.re + w.re / Complex.normSq w := by simp [Complex.inv_re]
    have him' : w.im * (Complex.normSq w - 1) = 0 := by
      have : w.im + -w.im / Complex.normSq w = 0 := by simpa [Complex.inv_im] using hwim
      field_simp at this
      linarith
    rw [hre] at hwlo hwhi
    have hsq : ‖w‖ ^ 2 = 1 := by
      rw [Complex.sq_norm]
      rcases mul_eq_zero.1 him' with h | h
      · exfalso
        have hns : Complex.normSq w = w.re * w.re := by simp [Complex.normSq_apply, h]
        rw [hns] at hn hwlo hwhi
        have hre0 : w.re ≠ 0 := fun h' => by simp [h'] at hn
        rw [div_mul_cancel_left₀ hre0] at hwlo hwhi
        rcases lt_or_gt_of_ne hre0 with hneg | hpos
        · have := mul_lt_mul_of_neg_left hwlo hneg
          rw [mul_add, mul_inv_cancel₀ hre0] at this
          nlinarith [sq_nonneg (w.re + 1)]
        · have := mul_lt_mul_of_pos_left hwhi hpos
          rw [mul_add, mul_inv_cancel₀ hre0] at this
          nlinarith [sq_nonneg (w.re - 1)]
      · linarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero).1 hsq
  have hzk : z ^ k = 1 := congrArg Subtype.val hk1
  refine ⟨orderOf z, z, ?_, IsPrimitiveRoot.orderOf z, hsum⟩
  have hpos : 0 < orderOf z := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, hzk⟩)
  by_contra hlt
  have h2 : z ^ 2 = 1 := by
    refine orderOf_dvd_iff_pow_eq_one.1 ?_
    rcases (show orderOf z = 1 ∨ orderOf z = 2 by omega) with h | h <;> simp [h]
  have hρ2 : ρ = 2 * z := by
    rw [← hsum, inv_eq_of_mul_eq_one_right ((pow_two z).symm.trans h2)]
    ring
  rcases sq_eq_one_iff.1 h2 with h | h <;> rw [h] at hρ2 <;> rw [hρ2] at hlo hhi
  · norm_num at hhi
  · norm_num at hlo

/-- The sums `z + z⁻¹` over the primitive `N`th roots of unity are at most half as many. -/
theorem two_mul_card_image_add_inv_le {N : ℕ} (hN : 3 ≤ N) :
    2 * ((primitiveRoots N ℂ).image fun z => z + z⁻¹).card ≤ N.totient := by
  classical
  rw [← Complex.card_primitiveRoots, mul_comm]
  refine le_trans ?_ (Finset.card_eq_sum_card_image (fun z : ℂ => z + z⁻¹) _).ge
  rw [← smul_eq_mul]
  refine Finset.card_nsmul_le_sum _ _ _ fun y hy => ?_
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
  have hz' := (mem_primitiveRoots (by omega : 0 < N)).1 hz
  have hne : z ≠ z⁻¹ := fun h => by
    have h2 : z ^ 2 = 1 := by
      rw [pow_two]
      conv_lhs => arg 2; rw [h]
      exact mul_inv_cancel₀ (hz'.ne_zero (by omega))
    exact absurd (Nat.le_of_dvd two_pos (hz'.dvd_of_pow_eq_one 2 h2)) (by omega)
  calc 2 = ({z, z⁻¹} : Finset ℂ).card := (Finset.card_pair hne).symm
    _ ≤ _ := Finset.card_le_card fun w hw => by
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact Finset.mem_filter.2 ⟨hz, rfl⟩
      · obtain rfl := Finset.mem_singleton.1 hw
        exact Finset.mem_filter.2
          ⟨(mem_primitiveRoots (by omega : 0 < N)).2 hz'.inv, by rw [inv_inv, add_comm]⟩

/-- A monic polynomial with distinct roots, each `z + z⁻¹` with `z` of order in `L`, vanishes
modulo `p` only where some `dickson N - 2`, `N` in `L`, does. -/
theorem exists_dickson_eq_two {H : ℤ[X]} (hHm : H.Monic) (hHnd : (H.aroots ℂ).Nodup) {L : List ℕ}
    (hH : ∀ w : ℂ, aeval w H = 0 →
      ∃ (N : ℕ) (z : ℂ), N ∈ L ∧ 3 ≤ N ∧ IsPrimitiveRoot z N ∧ z + z⁻¹ = w)
    {p : ℕ} [Fact p.Prime] {t : ZMod p} (ht : aeval t H = 0) :
    ∃ N ∈ L, aeval t (dickson 1 (1 : ℤ) N) = 2 := by
  classical
  set Q : ℤ[X] := (L.map fun N => dickson 1 (1 : ℤ) N - 2).prod
  have hQ : H ∣ Q := by
    refine (Polynomial.map_dvd_map (Int.castRingHom ℂ) Int.cast_injective hHm).1 ?_
    rw [(IsAlgClosed.splits (H.map (Int.castRingHom ℂ))).eq_prod_roots_of_monic (hHm.map _)]
    rw [show ((H.map (Int.castRingHom ℂ)).roots.map fun a => X - Polynomial.C a).prod =
        ∏ w ∈ (H.aroots ℂ).toFinset, (X - Polynomial.C w) by
      rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hHnd,
        aroots_def, algebraMap_int_eq]]
    refine Finset.prod_dvd_of_coprime
      (fun a _ b _ hab => pairwise_coprime_X_sub_C Function.injective_id hab) fun w hw => ?_
    rw [dvd_iff_isRoot, IsRoot, eval_map, ← algebraMap_int_eq, ← aeval_def]
    obtain ⟨N, z, hNL, hN, hz, rfl⟩ := hH w (mem_aroots.1 (Multiset.mem_toFinset.1 hw)).2
    rw [map_list_prod, List.prod_eq_zero_iff, List.mem_map]
    refine ⟨_, List.mem_map.2 ⟨N, hNL, rfl⟩, ?_⟩
    have hdick := dickson_one_one_eval_add_inv z z⁻¹
      (mul_inv_cancel₀ (hz.ne_zero (by omega))) N
    rw [map_sub, map_ofNat, aeval_def, ← eval_map, map_dickson, map_one, hdick, inv_pow,
      hz.pow_eq_one, inv_one]
    norm_num
  obtain ⟨W, hW⟩ := hQ
  have h0 : aeval t Q = 0 := by rw [hW, map_mul, ht, zero_mul]
  rw [map_list_prod, List.prod_eq_zero_iff, List.mem_map] at h0
  obtain ⟨_, hD, hD0⟩ := h0
  obtain ⟨N, hNL, rfl⟩ := List.mem_map.1 hD
  rw [map_sub, map_ofNat, sub_eq_zero] at hD0
  exact ⟨N, hNL, hD0⟩

namespace Family

variable {F : Family}

/-- The number of the values `z + z⁻¹` of the given orders is at most `bound`. -/
theorem card_le_bound (L : List ℕ) (T : Finset ℂ)
    (h : ∀ ρ ∈ T, ∃ (N : ℕ) (z : ℂ), N ∈ L ∧ 3 ≤ N ∧ IsPrimitiveRoot z N ∧ z + z⁻¹ = ρ) :
    T.card ≤ bound L := by
  classical
  induction L generalizing T with
  | nil =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨ρ, hρ⟩
    · simp
    · obtain ⟨N, z, hN, -⟩ := h ρ hρ
      simp at hN
  | cons M L ih =>
    by_cases hM : 3 ≤ M
    · rw [show bound (M :: L) = M.totient / 2 + bound L by simp [bound]]
      set U := (primitiveRoots M ℂ).image fun z => z + z⁻¹
      have h1 := ih (T \ U) fun ρ hρ => by
        obtain ⟨hρ, hρU⟩ := Finset.mem_sdiff.1 hρ
        obtain ⟨N, z, hN, hN3, hz, rfl⟩ := h ρ hρ
        rcases List.mem_cons.1 hN with rfl | hN
        · exact absurd (Finset.mem_image.2 ⟨z, (mem_primitiveRoots (by omega)).2 hz, rfl⟩) hρU
        · exact ⟨N, z, hN, hN3, hz, rfl⟩
      have h2 : 2 * U.card ≤ M.totient := two_mul_card_image_add_inv_le hM
      have h3 := Finset.card_le_card_sdiff_add_card (s := T) (t := U)
      omega
    · refine (ih T fun ρ hρ => ?_).trans (by simp [bound])
      obtain ⟨N, z, hN, hN3, hz, rfl⟩ := h ρ hρ
      rcases List.mem_cons.1 hN with rfl | hN
      · exact absurd hN3 hM
      · exact ⟨N, z, hN, hN3, hz, rfl⟩

/-- The roots of unity on a translate have one of the orders left open. -/
theorem mem_orders (hcheck : F.check = true) {j : ℕ} {z : ℂ} {N : ℕ} (hN : 3 ≤ N)
    (hz : IsPrimitiveRoot z N) (hP : aeval (z + z⁻¹) (F.P (j + 1)) = 0) :
    N ∈ F.orders (F.m₀ + 2 * (j + 1)) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨hshape, -⟩, hord⟩, hS⟩, -⟩, -⟩, -⟩ := hcheck
  have hN0 : 0 < N := by omega
  have heq : z ^ (F.m₀ + 2 * (j + 1)) * aeval z (coeffPoly F.g) =
      aeval z (coeffPoly F.g.reverse) := by
    rw [← sub_eq_zero, ← equation hshape (hz.ne_zero hN0.ne') (j + 1), hP, mul_zero, mul_zero]
  have hmem := order_mem_of_eq hord (m := F.m₀ + 2 * (j + 1))
    (by rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]) hN hz heq
  obtain ⟨⟨N', q, u⟩, he, rfl⟩ := List.mem_map.1 hmem
  refine List.mem_map.2 ⟨(N', q, u), List.mem_filter.2 ⟨he, ?_⟩, rfl⟩
  obtain ⟨hq, hprim⟩ := isPrimitiveRoot_of_primitiveCheck (hS _ he)
  have : Fact q.Prime := ⟨hq⟩
  simp only at hprim ⊢
  rw [beq_iff_eq, ← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  obtain ⟨R, hR⟩ : cyclotomic N' ℤ ∣
      X ^ (F.m₀ + 2 * (j + 1)) * coeffPoly F.g - coeffPoly F.g.reverse := by
    rw [cyclotomic_eq_minpoly hz hN0]
    exact minpoly.isIntegrallyClosed_dvd (hz.isIntegral hN0) (by simp [heq])
  have h0 := congrArg (aeval (u : ZMod q)) hR
  rw [map_mul, aeval_def _ (cyclotomic N' ℤ), ← eval_map, map_cyclotomic,
    (hprim.isRoot_cyclotomic hN0).eq_zero, zero_mul] at h0
  push_cast
  rw [intCast_evalMod, intCast_evalMod]
  simpa using h0

/-- A certifying prime excludes a cyclotomic root of a factor `G` of the equation, if the other
factor has only roots `z + z⁻¹` with orders left open. -/
theorem notMem_of_smallCheck {j p : ℕ} (hc : F.smallCheck p j = true) {G H : ℤ[X]} {α : ℂ}
    (hGm : G.Monic) (hGirr : Irreducible G) (hGα : aeval α G = 0) (hHm : H.Monic)
    (hHnd : (H.aroots ℂ).Nodup) (hGH : F.P (j + 1) = G * H)
    (hHorders : ∀ w : ℂ, aeval w H = 0 → ∃ (N : ℕ) (z : ℂ),
      N ∈ F.orders (F.m₀ + 2 * (j + 1)) ∧ 3 ≤ N ∧ IsPrimitiveRoot z N ∧ z + z⁻¹ = w)
    (hHdeg : H.natDegree ≤ bound (F.orders (F.m₀ + 2 * (j + 1))))
    (hdegs : G.natDegree + H.natDegree = F.n + j + 1)
    (hα : ∀ k ∈ ([-1, 0, 1] : List ℤ), α ≠ k) : α ∉ maxCyclotomic ℂ := by
  classical
  have hcount := of_decide_eq_true ((Bool.and_eq_true _ _).mp hc).2
  simp only [smallCheck, Bool.and_eq_true, List.all_eq_true,
    List.any_eq_true, bne_iff_ne, ne_eq,
    ← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hc
  obtain ⟨⟨⟨hp, hsimple⟩, ⟨t, ht', htL⟩⟩, -⟩ := hc
  have : Fact p.Prime := ⟨prime_of_primeCheck hp⟩
  have hroot := fun t => mem_rootsMod (F := F) (t := t) (NeZero.pos p) j
  have hval := fun t : ℤ => intCast_values (F := F) p t j
  have ht : aeval ((t : ℤ) : ZMod p) (F.P (j + 1)) = 0 := by
    simpa using ((hroot t).1 ht').2
  have hsimple' : ∀ u : ZMod p, aeval u (F.P (j + 1)) = 0 →
      aeval u (derivative (F.P (j + 1))) ≠ 0 := fun u hu h0 => by
    have hu' : ((u.val : ℤ) : ZMod p) = u := by simp
    refine hsimple u.val ((hroot _).2 ⟨ZMod.val_lt u, by simpa using hu⟩) ?_
    rw [(hval u.val).2.2.2, hu', h0]
  have hGt : aeval ((t : ℤ) : ZMod p) G = 0 := by
    refine (mul_eq_zero.1 (show aeval ((t : ℤ) : ZMod p) G * aeval ((t : ℤ) : ZMod p) H = 0 by
      rw [← map_mul, ← hGH, ht])).resolve_right fun hHt => ?_
    obtain ⟨N, hNL, hN⟩ := exists_dickson_eq_two hHm hHnd hHorders hHt
    refine htL N hNL ?_
    rw [Int.cast_sub, Int.cast_ofNat, (intCast_dicksonValues p t N).1, hN, sub_self]
  have hGder : ∀ u : ZMod p, aeval u G = 0 → aeval u (derivative G) ≠ 0 := fun u hu h0 => by
    refine hsimple' u (by rw [hGH, map_mul, hu, zero_mul]) ?_
    rw [hGH, derivative_mul, map_add, map_mul, map_mul, hu, h0, zero_mul, zero_mul, add_zero]
  refine notMem_maxCyclotomic_of_simple_root hGm hGirr hGα hGt (hGder _ hGt) fun hsplit => ?_
  set Gp := G.map (algebraMap ℤ (ZMod p)) with hGp
  have hGp0 : Gp ≠ 0 := (hGm.map _).ne_zero
  have hnd : Gp.roots.Nodup := Multiset.nodup_iff_count_le_one.2 fun u => by
    rw [count_roots]
    by_contra hlt'
    obtain ⟨h1, h2⟩ := (one_lt_rootMultiplicity_iff_isRoot hGp0).1 (not_le.1 hlt')
    refine hGder u ?_ ?_
    · rwa [aeval_def, ← eval_map]
    · rwa [aeval_def, ← eval_map, ← derivative_map]
  have hsub : Gp.roots.toFinset ⊆
      ((F.rootsMod p j).filter fun t : ℕ =>
        (F.integralRoots j).all fun k => ((t : ℤ) - k) % p != 0).toFinset.image
        fun t : ℕ => ((t : ℤ) : ZMod p) := fun u hu => by
    rw [Multiset.mem_toFinset, mem_roots hGp0, IsRoot, hGp, eval_map, ← aeval_def] at hu
    refine Finset.mem_image.2 ⟨u.val, List.mem_toFinset.2 (List.mem_filter.2
      ⟨(hroot _).2 ⟨ZMod.val_lt u, by simp [hGH, hu]⟩, ?_⟩), by simp⟩
    rw [List.all_eq_true]
    intro k hk
    rw [bne_iff_ne, ne_eq, ← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hk0
    have huk : u = (k : ZMod p) := by simpa [sub_eq_zero] using hk0
    obtain ⟨hkmem, hPk⟩ := List.mem_filter.1 hk
    have hk0' : (F.P (j + 1)).eval k = 0 := by
      have h := (intCast_values (F := F) 0 k j).2.2.1
      rw [beq_iff_eq.1 hPk, ← eq_intCast (algebraMap ℤ (ZMod 0)) k, aeval_algebraMap_apply] at h
      simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using h.symm
    have hHk : H.eval k = 0 := by
      refine (mul_eq_zero.1 (by rwa [← eval_mul, ← hGH])).resolve_left fun hG0 => hα k hkmem ?_
      have hX := eq_of_monic_of_associated (monic_X_sub_C k) hGm
        ((irreducible_X_sub_C k).associated_of_dvd hGirr (dvd_iff_isRoot.2 hG0))
      rw [← hX] at hGα
      simpa [sub_eq_zero] using hGα
    refine hsimple' u (by rw [hGH, map_mul, hu, zero_mul]) ?_
    have hHu : aeval u H = 0 := by
      rw [huk, show (k : ZMod p) = algebraMap ℤ (ZMod p) k from rfl, aeval_algebraMap_apply]
      simp [hHk]
    rw [hGH, derivative_mul, map_add, map_mul, map_mul, hu, hHu, mul_zero, zero_mul, add_zero]
  have hcard := ((Finset.card_le_card hsub).trans Finset.card_image_le).trans
    (List.toFinset_card_le _)
  rw [Multiset.toFinset_card_of_nodup hnd, ← hsplit.natDegree_eq_card_roots,
    hGm.natDegree_map] at hcard
  omega

/-- **The root above `2` of the equation of a translate is not cyclotomic.** -/
theorem notMem_maxCyclotomic (hcheck : F.check = true) {j : ℕ} (hj : j ∉ F.exc) {y : ℝ}
    (hy : 2 < y) (hroot : aeval (y : ℂ) (F.P (j + 1)) = 0) : (y : ℂ) ∉ maxCyclotomic ℂ := by
  classical
  intro hmem
  have hparts := hcheck
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    List.mem_range, List.contains_iff_mem] at hparts
  obtain ⟨⟨⟨⟨⟨⟨hshape, hrts⟩, -⟩, -⟩, hsmall⟩, hdeg⟩, hsq⟩ := hparts
  obtain ⟨hP0, hP1⟩ := monic hshape
  obtain ⟨hPm, hPd⟩ := monic_natDegree (P := F.P) (fun _ => P_add_two _) hP0 hP1 (j + 1)
  obtain ⟨r, hr, hprod, hlast, hin⟩ := exists_roots_P hshape hrts j
  -- the roots in `ℂ`
  have hmapC : (F.P (j + 1)).map (Int.castRingHom ℂ) =
      ∏ i, (X - Polynomial.C ((r i : ℂ))) := by
    have := congrArg (Polynomial.map Complex.ofRealHom) hprod
    rw [Polynomial.map_map, RingHom.ext_int (Complex.ofRealHom.comp (Int.castRingHom ℝ))
      (Int.castRingHom ℂ), Polynomial.map_prod] at this
    simpa using this
  have hroots : (F.P (j + 1)).aroots ℂ = Finset.univ.val.map fun i => (r i : ℂ) := by
    rw [aroots_def, algebraMap_int_eq, hmapC,
      show ∏ i, (X - Polynomial.C (r i : ℂ)) =
        ((Finset.univ.val.map fun i => (r i : ℂ)).map fun a => X - Polynomial.C a).prod by
        rw [Multiset.map_map]; rfl,
      roots_multiset_prod_X_sub_C]
  have hnodup : ((F.P (j + 1)).aroots ℂ).Nodup := by
    rw [hroots]
    exact Finset.univ.nodup.map (Complex.ofReal_injective.comp hr.injective)
  have hclass : ∀ w : ℂ, aeval w (F.P (j + 1)) = 0 →
      w = y ∨ (w.im = 0 ∧ -2 < w.re ∧ w.re < 2) := by
    have hmem' : ∀ w : ℂ, aeval w (F.P (j + 1)) = 0 → ∃ i, (r i : ℂ) = w := fun w hw => by
      have := mem_aroots.2 ⟨hPm.ne_zero, hw⟩
      rw [hroots, Multiset.mem_map] at this
      obtain ⟨i, -, hi⟩ := this
      exact ⟨i, hi⟩
    have hylast : r (Fin.last _) = y := by
      obtain ⟨i, hi⟩ := hmem' _ hroot
      rw [Complex.ofReal_inj] at hi
      rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
      · linarith [(hin k).2]
      · exact hi
    intro w hw
    obtain ⟨i, rfl⟩ := hmem' w hw
    rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
    · exact Or.inr ⟨Complex.ofReal_im _, by simpa using (hin k).1, by simpa using (hin k).2⟩
    · exact Or.inl (by rw [hylast])
  have hint : IsIntegral ℤ (y : ℂ) := ⟨F.P (j + 1), hPm, by rw [← aeval_def]; exact hroot⟩
  obtain ⟨H, hGH⟩ := minpoly.isIntegrallyClosed_dvd hint hroot
  set G := minpoly ℤ (y : ℂ) with hG
  have hGm : G.Monic := minpoly.monic hint
  have hHm : H.Monic := hGm.of_mul_monic_left (hGH ▸ hPm)
  have haroots : (F.P (j + 1)).aroots ℂ = G.aroots ℂ + H.aroots ℂ := by
    rw [hGH, aroots_mul (mul_ne_zero hGm.ne_zero hHm.ne_zero)]
  rw [haroots, Multiset.nodup_add] at hnodup
  obtain ⟨hGnd, hHnd, hdisj⟩ := hnodup
  have hyG : (y : ℂ) ∈ G.aroots ℂ := mem_aroots.2 ⟨hGm.ne_zero, minpoly.aeval _ _⟩
  have hHroots : ∀ w : ℂ, aeval w H = 0 → w.im = 0 ∧ -2 < w.re ∧ w.re < 2 := fun w hw => by
    refine (hclass w (by rw [hGH, map_mul, hw, mul_zero])).resolve_left ?_
    rintro rfl
    exact Multiset.disjoint_left.1 hdisj hyG (mem_aroots.2 ⟨hHm.ne_zero, hw⟩)
  set L := F.orders (F.m₀ + 2 * (j + 1))
  have hHorders : ∀ w : ℂ, aeval w H = 0 →
      ∃ (N : ℕ) (z : ℂ), N ∈ L ∧ 3 ≤ N ∧ IsPrimitiveRoot z N ∧ z + z⁻¹ = w := fun w hw => by
    obtain ⟨N, z, hN, hz, rfl⟩ := exists_add_inv_eq hHm hw hHroots
    exact ⟨N, z, mem_orders hcheck hN hz (by rw [hGH, map_mul, hw, mul_zero]), hN, hz, rfl⟩
  have hHdeg : H.natDegree ≤ bound L := by
    have hc := IsAlgClosed.card_aroots_eq_natDegree_of_leadingCoeff_ne_zero (B := ℂ) (p := H)
      (by rw [hHm.leadingCoeff, map_one]; exact one_ne_zero)
    rw [← hc, ← Multiset.toFinset_card_of_nodup hHnd]
    exact card_le_bound L _ fun w hw =>
      hHorders w (mem_aroots.1 (Multiset.mem_toFinset.1 hw)).2
  have hdegs : G.natDegree + H.natDegree = F.n + j + 1 := by
    rw [← hGm.natDegree_mul hHm, ← hGH, hPd, add_assoc]
  rcases Nat.lt_or_ge j F.ps.length with hlt | hge
  · refine notMem_of_smallCheck ((hsmall j hlt).resolve_left hj) hGm (minpoly.irreducible hint)
      (minpoly.aeval _ _) hHm hHnd hGH hHorders hHdeg hdegs (fun k hk h => ?_) hmem
    have hky : y = k := Complex.ofReal_injective (by simpa using h)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> norm_num at hky <;> linarith
  · -- the mean square
    have hB : bound L ≤ bound (F.S.map Prod.fst) :=
      ((List.filter_sublist.map _).map _).sum_le_sum fun _ _ => Nat.zero_le _
    have h48 := natDegree_minpoly_le hmem hint hy (fun w hw hwy => ?_) ?_
    · rw [← hG] at h48
      omega
    · rw [Multiset.mem_toFinset, mem_aroots] at hw
      obtain ⟨him, hlo, hhi⟩ := (hclass w (by rw [hGH, map_mul, hw.2, zero_mul])).resolve_left hwy
      refine ⟨him, ?_⟩
      rw [← Complex.abs_re_eq_norm.2 him]
      exact abs_lt.2 ⟨hlo, hhi⟩
    · have hss := sum_sq_roots (P := F.P) (fun _ => P_add_two _) hP0 hP1 hprod
      have hK : (F.P 1 * X ^ 2).coeff (F.n + 2) ^ 2 - 2 * (F.P 1 * X ^ 2).coeff (F.n + 1) =
          F.squareSum := by
        have hn : 1 ≤ F.n := by
          simp only [shapeCheck, Bool.and_eq_true, decide_eq_true_eq] at hshape
          exact hshape.1.1.1.1.1.1
        rw [show F.n + 1 = F.n - 1 + 2 by omega, coeff_mul_X_pow, coeff_mul_X_pow,
          show F.P 1 = coeffPoly F.b from rfl, coeff_coeffPoly, coeff_coeffPoly]
        rfl
      rw [hK] at hss
      have hle : ∑ w ∈ (G.aroots ℂ).toFinset, ‖w‖ ^ 2 ≤ ∑ i, r i ^ 2 := by
        have : ∑ i, r i ^ 2 = (((F.P (j + 1)).aroots ℂ).map fun w => ‖w‖ ^ 2).sum := by
          rw [hroots, Multiset.map_map]
          simp [Finset.sum, Complex.norm_real]
        rw [this, haroots, Multiset.map_add, Multiset.sum_add, ← Multiset.toFinset_eq hGnd]
        exact le_add_of_nonneg_right (Multiset.sum_nonneg fun x hx => by
          obtain ⟨w, -, rfl⟩ := Multiset.mem_map.1 hx
          exact sq_nonneg _)
      rw [hss] at hle
      refine hle.trans_lt ?_
      rw [← hG]
      have hnum : 4 * (F.squareSum + 2 * (j : ℤ)) < 9 * (G.natDegree : ℤ) := by omega
      have hnum' : (4 : ℝ) * ((F.squareSum : ℝ) + 2 * (j : ℝ)) < 9 * (G.natDegree : ℝ) := by
        exact_mod_cast hnum
      push_cast
      linarith

/-- **The square of the modulus of a translate is not cyclotomic**: for `x > 1` with
`x ^ m * g x = g' x` the number `x + 2 + x⁻¹` is not cyclotomic. -/
theorem sq_notMem_maxCyclotomic (hcheck : F.check = true) {j : ℕ} (hj : j ∉ F.exc) {x : ℝ}
    (hx : 1 < x) (heq : x ^ (F.m₀ + 2 * (j + 1)) * aeval x (coeffPoly F.g) =
      aeval x (coeffPoly F.g.reverse)) :
    ((x + 2 + x⁻¹ : ℝ) : ℂ) ∉ maxCyclotomic ℂ := by
  intro hmem
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hx).ne'
  have hy : (2 : ℝ) < x + x⁻¹ := by
    have h0 := mul_inv_cancel₀ (zero_lt_one.trans hx).ne'
    have h1 : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
    nlinarith
  have hparts := hcheck
  simp only [check, Bool.and_eq_true] at hparts
  obtain ⟨⟨⟨⟨⟨⟨hshape, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hparts
  have hzero : (x : ℂ) ^ (F.m₀ + 2 * (j + 1)) * aeval (x : ℂ) (coeffPoly F.g) -
      aeval (x : ℂ) (coeffPoly F.g.reverse) = 0 := by
    have hv : ∀ P : ℤ[X], aeval (x : ℂ) P = ((aeval x P : ℝ) : ℂ) := fun P =>
      aeval_algHom_apply (Complex.ofRealAm.restrictScalars ℤ) x P
    rw [hv, hv, ← Complex.ofReal_pow, ← Complex.ofReal_mul, heq, sub_self]
  have hs : (x : ℂ) ^ F.s - 1 ≠ 0 := by
    have h := hshape
    simp only [shapeCheck, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨-, hs⟩, -⟩, -⟩, -⟩, -⟩ := h
    rw [sub_ne_zero]
    exact_mod_cast (one_lt_pow₀ hx (by omega : F.s ≠ 0)).ne'
  rw [← equation hshape hx0 (j + 1)] at hzero
  refine notMem_maxCyclotomic hcheck hj hy ?_ ?_
  · push_cast
    exact (mul_eq_zero.1 ((mul_eq_zero.1 hzero).resolve_left hs)).resolve_left
      (pow_ne_zero _ hx0)
  · have := sub_mem hmem (ofNat_mem (maxCyclotomic ℂ) 2)
    convert this using 1
    push_cast
    ring

end Family

end SmallIndexSubfactors.Translates
