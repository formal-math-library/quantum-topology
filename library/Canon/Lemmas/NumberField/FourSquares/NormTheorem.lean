import Canon.Lemmas.NumberField.FourSquares.NonSquarePrimes
import Canon.Lemmas.NumberField.FourSquares.Approximation

/-!
# The norm theorem for quadratic extensions of totally complex number fields

An element that is a norm from a quadratic extension at every finite place is a global norm. The
proof compares two indices of `S`-units: the norms have index at most half of the number of local
classes, and with auxiliary split places the local classes of the units miss at most one factor
`2`.
-/

open IsDedekindDomain WithZero NumberField

namespace NumberField.LocalSquares

variable {K : Type*} [Field K] [NumberField K]

/-- At a place prime to `2` the product of two units that are no squares is a square. -/
theorem mul_mem_localSquares_of_odd (v : HeightOneSpectrum (𝓞 K)) (h2 : v.valuation K 2 = 1)
    {a b : Kˣ} (ha : v.valuation K (a : K) = 1) (hb : v.valuation K (b : K) = 1)
    (ha' : a ∉ localSquares v) (hb' : b ∉ localSquares v) : a * b ∈ localSquares v := by
  have he : twoExp v = 0 := by
    have := valuation_two v
    rw [h2, ← exp_zero, exp_inj] at this
    omega
  have h := relIndex_localSquares v
  rw [he, pow_zero, mul_one] at h
  have hm := Subgroup.mul_mem_iff_of_index_two h (a := ⟨a, (mem_unitsAt v).2 ha⟩)
    (b := ⟨b, (mem_unitsAt v).2 hb⟩)
  simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul] at hm
  exact hm.2 (iff_of_false ha' hb')

/-- A square at a place stays a square at a place above. -/
theorem map_mem_localSquares {M : Type*} [Field M] [NumberField M] [Algebra K M]
    (w : HeightOneSpectrum (𝓞 M)) {c : Kˣ}
    (hc : c ∈ localSquares (QuadraticData.below (K := K) w)) :
    Units.map (algebraMap K M : K →* M) c ∈ localSquares w := by
  obtain ⟨y, hy⟩ := hc
  refine ⟨algebraMap K M y, ?_⟩
  have := QuadraticData.valuation_algebraMap_lt w hy
  rw [map_sub, map_mul, map_pow, map_one, map_ofNat] at this
  exact this

/-- If `u` is outside the classes of `1` and `x` modulo squares, some place makes `x` a square and
`u` no square. -/
theorem exists_place_separating {x u : Kˣ} (hu : ¬ IsSquare (u : K))
    (hux : ¬ IsSquare ((u : K) * x)) (B : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ v ∉ B, v.valuation K 2 = 1 ∧ v.valuation K (u : K) = 1 ∧ u ∉ localSquares v ∧
      x ∈ localSquares v := by
  classical
  by_cases hx : IsSquare (x : K)
  · obtain ⟨v, hv, h2, h1, hns⟩ := exists_nonsquare_place hu B
    obtain ⟨r, hr⟩ := hx
    have hr0 : r ≠ 0 := fun h => x.ne_zero (by rw [hr, h, mul_zero])
    refine ⟨v, hv, h2, h1, hns, ?_⟩
    rw [show x = Units.mk0 r hr0 ^ 2 from Units.ext (by simp [hr, sq])]
    exact sq_mem_localSquares v _
  obtain ⟨M, _, _, _, ⟨D⟩⟩ := exists_quadraticData hx
  set emb : Kˣ →* Mˣ := Units.map (algebraMap K M : K →* M)
  have hnsM : ¬ IsSquare ((emb u : Mˣ) : M) := by
    rintro ⟨m, hm⟩
    obtain ⟨y, z, rfl⟩ := D.coords m
    have hm' : algebraMap K M (u : K) =
        algebraMap K M (y ^ 2 + x * z ^ 2) + algebraMap K M (2 * y * z) * D.j := by
      rw [show algebraMap K M (u : K) = _ from hm]
      simp only [map_add, map_mul, map_pow, map_ofNat, ← D.sq_j]
      ring
    have hσ := congrArg D.σ hm'
    rw [D.σ_coords, AlgEquiv.commutes] at hσ
    have hz : algebraMap K M (2 * y * z) * D.j * 2 = 0 := by linear_combination hσ - hm'
    have hyz : y * z = 0 := by simpa [D.j_ne] using hz
    have hval : (u : K) = y ^ 2 + x * z ^ 2 := by
      apply FaithfulSMul.algebraMap_injective K M
      rw [hm', mul_assoc 2 y z, hyz, mul_zero, map_zero, zero_mul, add_zero]
    rcases mul_eq_zero.1 hyz with rfl | rfl
    · exact hux ⟨x * z, by rw [hval]; ring⟩
    · exact hu ⟨y, by rw [hval]; ring⟩
  obtain ⟨T₂, hT₂⟩ := exists_finset_valuation_eq_one (K := K) (m := 2) two_ne_zero
  obtain ⟨T, hT⟩ := exists_finset_valuation_eq_one (K := K) u.ne_zero
  obtain ⟨T', hT'⟩ := exists_finset_valuation_eq_one (K := K) x.ne_zero
  choose w₀ hw₀ using QuadraticData.exists_below_eq (K := K) (M := M)
  set B' := B ∪ T₂ ∪ T ∪ T' with hB'
  obtain ⟨w, hw, -, -, hns⟩ := exists_nonsquare_place hnsM
    (B'.biUnion fun v => {w₀ v, D.conj (w₀ v)})
  set v := QuadraticData.below (K := K) w with hv
  have hvB : v ∉ B' := fun h => hw (Finset.mem_biUnion.2 ⟨v, h, by
    rcases D.eq_or_eq_conj (w := w₀ v) (u := w) (by rw [hw₀]) with h' | h' <;> simp [h'.symm]⟩)
  simp only [hB', Finset.mem_union, not_or] at hvB
  obtain ⟨⟨⟨hvB, hv2⟩, hvu⟩, hvx⟩ := hvB
  have hnsK : u ∉ localSquares v := fun h => hns (map_mem_localSquares w h)
  refine ⟨v, hvB, hT₂ v hv2, hT v hvu, hnsK, by_contra fun hxns => hns ?_⟩
  have hprod := map_mem_localSquares w
    (mul_mem_localSquares_of_odd v (hT₂ v hv2) (hT v hvu) (hT' v hvx) hnsK hxns)
  have hxw : emb x ∈ localSquares w := by
    rw [show emb x = Units.mk0 D.j D.j_ne ^ 2 from Units.ext (by simp [emb, D.sq_j])]
    exact sq_mem_localSquares w _
  rw [map_mul] at hprod
  have := mul_mem hprod (inv_mem hxw)
  rwa [mul_inv_cancel_right] at this

/-- A unit square of an element of a group of `S`-units comes from an `S`-unit. -/
theorem mem_map_sq_of_isSquare (S : Finset (HeightOneSpectrum (𝓞 K))) {u : Kˣ}
    (hu : u ∈ sUnits S) (h : IsSquare (u : K)) :
    u ∈ (sUnits S).map (powMonoidHom 2) := by
  obtain ⟨r, hr⟩ := h
  have hr0 : r ≠ 0 := fun h0 => u.ne_zero (by rw [hr, h0, mul_zero])
  refine ⟨Units.mk0 r hr0, (mem_sUnits S).2 fun v hv => ?_, Units.ext (by simp [hr, sq])⟩
  have := (mem_sUnits S).1 hu v hv
  rw [hr, map_mul, ← sq] at this
  exact (pow_eq_one_iff.1 this).resolve_right two_ne_zero

/-- Auxiliary places at which a nonsquare `x` is a square and the `S`-units realise all classes of
units, as few as the index of the squares allows. -/
theorem exists_auxiliary (S : Finset (HeightOneSpectrum (𝓞 K))) {x : Kˣ} (hxU : x ∈ sUnits S)
    (hx : ¬ IsSquare (x : K)) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 K)), Disjoint S T ∧
      (∀ v ∈ T, v.valuation K 2 = 1 ∧ x ∈ localSquares v) ∧
      (∀ c : Kˣ, (∀ v ∈ T, v.valuation K (c : K) = 1) →
        ∃ y ∈ sUnits S, ∀ v ∈ T, y⁻¹ * c ∈ localSquares v) ∧
      (sUnits S).sqIndex = 2 ^ (T.card + 1) := by
  classical
  set U := sUnits S
  set V := U.map (powMonoidHom 2) ⊔ Subgroup.zpowers x with hV
  have hVU : V ≤ U := sup_le (Subgroup.map_sq_le U) (Subgroup.zpowers_le.2 hxU)
  have hxU2 : x ∉ U.map (powMonoidHom 2) := by
    rintro ⟨a, -, ha⟩
    exact hx ⟨a, by rw [← ha]; simp [sq]⟩
  have hV2 : (U.map (powMonoidHom 2)).relIndex V = 2 := by
    rw [Subgroup.relIndex_eq_two_iff]
    refine ⟨x, Subgroup.mem_sup_right (Subgroup.mem_zpowers x), fun b hb => ?_⟩
    obtain ⟨a, ha, _, ⟨n, rfl⟩, rfl⟩ := Subgroup.mem_sup.1 hb
    have hsq : ∀ k : ℤ, x ^ (2 * k) ∈ U.map (powMonoidHom 2) := fun k =>
      ⟨x ^ k, U.zpow_mem hxU k, by rw [powMonoidHom_apply, ← zpow_natCast, ← zpow_mul]; ring_nf⟩
    beta_reduce at hb ⊢
    rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine Or.inr ⟨Subgroup.mul_mem _ ha (by simpa [hk, ← two_mul] using hsq k), fun h => hxU2 ?_⟩
      have hin := Subgroup.mul_mem _ ha (by simpa [hk, ← two_mul] using hsq k :
        x ^ n ∈ U.map (powMonoidHom 2))
      exact (Subgroup.mul_mem_cancel_left _ hin).1 h
    · refine Or.inl ⟨?_, fun h => hxU2 ?_⟩
      · rw [hk, mul_assoc, zpow_add_one, mul_assoc (x ^ (2 * k)) x x]
        refine Subgroup.mul_mem _ ha (Subgroup.mul_mem _ (hsq k) ⟨x, hxU, ?_⟩)
        simp [sq]
      · rw [hk, zpow_add_one] at h
        exact (Subgroup.mul_mem_cancel_left _ (hsq k)).1
          ((Subgroup.mul_mem_cancel_left _ ha).1 h)
  have hfinU : (U.map (powMonoidHom 2)).relIndex U ≠ 0 := by
    have := sqIndex_sUnits S
    rw [Subgroup.sqIndex] at this
    rw [this]; positivity
  have hfin : V.relIndex U ≠ 0 := fun h => hfinU (by
    rw [← Subgroup.relIndex_mul_relIndex _ V U le_sup_left hVU, h, mul_zero])
  -- the invariant of the construction
  let good : Finset (HeightOneSpectrum (𝓞 K)) → Prop := fun T =>
    Disjoint S T ∧ (∀ v ∈ T, v.valuation K 2 = 1 ∧ x ∈ localSquares v) ∧
      (∀ c : Kˣ, (∀ v ∈ T, v.valuation K (c : K) = 1) →
        ∃ y ∈ U, ∀ v ∈ T, y⁻¹ * c ∈ localSquares v) ∧
      (U ⊓ ⨅ v ∈ T, localSquares v).relIndex U = 2 ^ T.card
  suffices h : ∀ n T, good T → V.relIndex (U ⊓ ⨅ v ∈ T, localSquares v) = n →
      ∃ T, good T ∧ U ⊓ ⨅ v ∈ T, localSquares v ≤ V by
    obtain ⟨T, ⟨hd, hT, hsurj, hidx⟩, hle⟩ := h _ ∅
      ⟨Finset.disjoint_empty_right _, by simp, fun c _ => ⟨1, one_mem _, by simp⟩, by simp⟩ rfl
    refine ⟨T, hd, hT, hsurj, ?_⟩
    have hge : V ≤ U ⊓ ⨅ v ∈ T, localSquares v := by
      refine le_inf hVU (sup_le ?_ (Subgroup.zpowers_le.2 ?_))
      · rintro _ ⟨a, -, rfl⟩
        simp only [Subgroup.mem_iInf, powMonoidHom_apply]
        exact fun v _ => sq_mem_localSquares v a
      · simp only [Subgroup.mem_iInf]; exact fun v hv => (hT v hv).2
    rw [le_antisymm hle hge] at hidx
    rw [Subgroup.sqIndex, ← Subgroup.relIndex_mul_relIndex _ V U le_sup_left hVU, hV2, hidx,
      pow_succ, mul_comm]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hT hn
  obtain ⟨hd, hTp, hsurj, hidx⟩ := hT
  set I := U ⊓ ⨅ v ∈ T, localSquares v with hI
  by_cases hle : I ≤ V
  · exact ⟨T, ⟨hd, hTp, hsurj, hidx⟩, hle⟩
  obtain ⟨u, huI, huV⟩ := SetLike.not_le_iff_exists.1 hle
  have huU : u ∈ U := huI.1
  have huns : ¬ IsSquare (u : K) := fun h =>
    huV (Subgroup.mem_sup_left (mem_map_sq_of_isSquare S huU h))
  have huxns : ¬ IsSquare ((u : K) * x) := fun h => huV (by
    have := mem_map_sq_of_isSquare S (U.mul_mem huU hxU) (by simpa using h)
    rw [show u = u * x * x⁻¹ by simp]
    exact Subgroup.mul_mem_sup this (inv_mem (Subgroup.mem_zpowers x)))
  obtain ⟨v, hv, h2, hu1, hns, hxv⟩ := exists_place_separating huns huxns (S ∪ T)
  simp only [Finset.mem_union, not_or] at hv
  have hUv : ∀ y ∈ U, v.valuation K ((y : Kˣ) : K) = 1 := fun y hy => (mem_sUnits S).1 hy v hv.1
  have hI' : U ⊓ ⨅ w ∈ insert v T, localSquares w = localSquares v ⊓ I := by
    rw [hI, Finset.iInf_insert, inf_left_comm]
  have hone : ∀ b ∈ I, b ∉ localSquares v → b * u ∈ localSquares v := fun b hb hbns =>
    mul_mem_localSquares_of_odd v h2 (hUv b hb.1) hu1 hbns hns
  have h2' : (localSquares v ⊓ I).relIndex I = 2 := by
    rw [Subgroup.inf_relIndex_right, Subgroup.relIndex_eq_two_iff]
    refine ⟨u, huI, fun b hb => ?_⟩
    by_cases hbL : b ∈ localSquares v
    · exact Or.inr ⟨hbL, fun h => hns ((Subgroup.mul_mem_cancel_left _ hbL).1 h)⟩
    · exact Or.inl ⟨hone b hb hbL, hbL⟩
  have hge : V ≤ localSquares v ⊓ I := by
    refine le_inf (sup_le ?_ (Subgroup.zpowers_le.2 hxv)) (le_inf hVU (sup_le ?_ ?_))
    · rintro _ ⟨a, -, rfl⟩; exact sq_mem_localSquares v a
    · rintro _ ⟨a, -, rfl⟩
      simp only [Subgroup.mem_iInf, powMonoidHom_apply]
      exact fun w _ => sq_mem_localSquares w a
    · refine Subgroup.zpowers_le.2 ?_
      simp only [Subgroup.mem_iInf]
      exact fun w hw => (hTp w hw).2
  refine ih (V.relIndex (localSquares v ⊓ I)) ?_ (insert v T) ⟨?_, ?_, ?_, ?_⟩ (by rw [hI'])
  · have := Subgroup.relIndex_mul_relIndex V _ I hge inf_le_right
    rw [h2', hn] at this
    have hn0 : n ≠ 0 := hn ▸ fun h0 => hfin (by
      rw [← Subgroup.relIndex_mul_relIndex V I U (hge.trans inf_le_right) inf_le_left, h0,
        zero_mul])
    omega
  · exact Finset.disjoint_insert_right.2 ⟨hv.1, hd⟩
  · intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw
    exacts [⟨h2, hxv⟩, hTp w hw]
  · intro c hc
    obtain ⟨y, hy, hyT⟩ := hsurj c fun w hw => hc w (Finset.mem_insert_of_mem hw)
    by_cases hyv : y⁻¹ * c ∈ localSquares v
    · exact ⟨y, hy, fun w hw => (Finset.mem_insert.1 hw).elim (fun h => h ▸ hyv) (hyT w)⟩
    · refine ⟨y * u⁻¹, U.mul_mem hy (inv_mem huU), fun w hw => ?_⟩
      rw [mul_inv_rev, inv_inv, mul_assoc]
      rcases Finset.mem_insert.1 hw with rfl | hw
      · refine mul_comm (y⁻¹ * c) u ▸ mul_mem_localSquares_of_odd w h2 ?_ hu1 hyv hns
        rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, hUv y hy,
          hc w (Finset.mem_insert_self w T), inv_one, one_mul]
      · have : u ∈ localSquares w :=
          Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 huI).2 w) hw
        exact mul_mem this (hyT w hw)
  · rw [hI', ← Subgroup.relIndex_mul_relIndex (localSquares v ⊓ I) I U inf_le_right inf_le_left,
      h2', hidx, Finset.card_insert_of_notMem hv.2, pow_succ, mul_comm]

/-- The product over a set of places containing those over `2` of the norms of the parts of `2`. -/
theorem prod_absNorm_twoExp (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v ∉ S, v.valuation K 2 = 1) :
    ∏ v ∈ S, Ideal.absNorm v.asIdeal ^ twoExp v = 2 ^ Module.finrank ℚ K := by
  classical
  have h0 : (Ideal.span {(2 : 𝓞 K)}) ≠ 0 := by simp
  have hfac := Ideal.finprod_heightOneSpectrum_factorization h0
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := S)] at hfac
  · have h := congrArg Ideal.absNorm hfac
    rw [map_prod, show (2 : 𝓞 K) = ((2 : ℕ) : 𝓞 K) from Nat.cast_ofNat.symm,
      Ideal.absNorm_span_natCast, RingOfIntegers.rank] at h
    rw [← h]
    exact Finset.prod_congr rfl fun v _ => by
      simp only [HeightOneSpectrum.maxPowDividing, map_pow]; rfl
  · intro v hv
    by_contra hvS
    refine hv ?_
    have h1 := hS v hvS
    rw [valuation_two, ← exp_zero, exp_inj] at h1
    have : twoExp v = 0 := by omega
    simp only [HeightOneSpectrum.maxPowDividing]
    show v.asIdeal ^ twoExp v = 1
    rw [this, pow_zero]

variable [IsTotallyComplex K]

/-- An element that is a norm class at every finite place is a norm. -/
theorem mem_norms_of_forall {x : K} (hx0 : x ≠ 0) (hx : ¬ IsSquare x)
    (hgood : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K x = 1 ∨ v.valuation K 2 = 1) {d : Kˣ}
    (hd : ∀ v : HeightOneSpectrum (𝓞 K), d ∈ localNorms v x) : d ∈ norms x := by
  classical
  obtain ⟨S₀, hS₀⟩ := exists_generates (K := K)
  obtain ⟨T₂, hT₂⟩ := exists_finset_valuation_eq_one (K := K) (m := 2) two_ne_zero
  obtain ⟨Tx, hTx⟩ := exists_finset_valuation_eq_one hx0
  obtain ⟨Td, hTd⟩ := exists_finset_valuation_eq_one (K := K) d.ne_zero
  set S := S₀ ∪ T₂ ∪ Tx ∪ Td with hSdef
  have hgen : Generates S := hS₀.mono fun v hv => by simp [hSdef, hv]
  have hS : ∀ v ∉ S, v.valuation K 2 = 1 ∧ v.valuation K x = 1 ∧ v.valuation K (d : K) = 1 := by
    intro v hv
    simp only [hSdef, Finset.mem_union, not_or] at hv
    exact ⟨hT₂ v hv.1.1.2, hTx v hv.1.2, hTd v hv.2⟩
  set X := Units.mk0 x hx0
  obtain ⟨T, hdisj, hT, hsurj, hcard⟩ := exists_auxiliary S (x := X)
    ((mem_sUnits S).2 fun v hv => (hS v hv).2.1) hx
  set S' := S ∪ T with hS'
  set U' := sUnits S'
  have hgen' : Generates S' := hgen.mono Finset.subset_union_left
  have hSS' : ∀ v ∉ S', v ∉ S := fun v hv h => hv (Finset.mem_union_left _ h)
  have hUle : sUnits S ≤ U' := fun y hy =>
    (mem_sUnits S').2 fun v hv => (mem_sUnits S).1 hy v (hSS' v hv)
  set r := Fintype.card (InfinitePlace K)
  set L₀ := ⨅ v ∈ S, localSquares v
  have hdeg : Module.finrank ℚ K = 2 * r := by
    have h := InfinitePlace.card_add_two_mul_card_eq_rank K
    rw [(nrRealPlaces_eq_zero_iff (K := K)).2 inferInstance, zero_add] at h
    simp only [r, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      (nrRealPlaces_eq_zero_iff (K := K)).2 inferInstance, zero_add]
    omega
  have hL₀ : L₀.index = 2 ^ (2 * (r + S.card)) := by
    rw [index_iInf_eq_prod S _ fun v _ => le_rfl]
    simp only [index_localSquares]
    rw [Finset.prod_mul_distrib, Finset.prod_const, prod_absNorm_twoExp S fun v hv => (hS v hv).1,
      hdeg, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
    ring_nf
  have hU' : U'.sqIndex = 2 ^ (r + S.card + T.card) := by
    rw [sqIndex_sUnits, Finset.card_union_of_disjoint hdisj, add_assoc]
  have hrel : r + S.card = T.card + 1 := by
    have := (sqIndex_sUnits S).symm.trans hcard
    exact Nat.pow_right_injective le_rfl this
  -- units of `S ∪ T` that are squares at every place of `S` are squares
  have hkernel : U' ⊓ L₀ ≤ U'.map (powMonoidHom 2) := by
    rintro y ⟨hyU, hyL⟩
    by_contra hys
    have hyns : ¬ IsSquare (y : K) := fun h => hys (mem_map_sq_of_isSquare S' hyU h)
    have hyL' : ∀ v ∈ S, y ∈ localSquares v := by
      simpa [L₀, Subgroup.mem_iInf] using hyL
    set N := T.filter fun v => y ∉ localSquares v with hN
    obtain ⟨H, hHn, hH0, hH2⟩ := exists_norms_index_le y.ne_zero hyns S' hgen'
      (fun v hv => ⟨(mem_sUnits S').1 hyU v hv, (hS v (hSS' v hv)).1⟩) N (fun v hv hvN => by
        rw [Units.mk0_val]
        rcases Finset.mem_union.1 hv with h | h
        · exact hyL' v h
        · by_contra hns; exact hvN (Finset.mem_filter.2 ⟨h, hns⟩))
    set Ln := ⨅ v ∈ N, localNorms v (y : K)
    have hindex : 2 ^ N.card ≤ Ln.index := by
      rw [index_iInf_eq_prod N (fun v => localNorms v (y : K)) fun v _ => le_sup_right]
      refine Finset.pow_card_le_prod _ _ _ fun v hv => ?_
      obtain ⟨hvT, hvns⟩ := Finset.mem_filter.1 hv
      have hne := localNorms_ne_top v (a := (y : K)) y.ne_zero (Or.inr (hT v hvT).1)
        (by rwa [Units.mk0_val])
      have : (localNorms v (y : K)).index ≠ 0 := fun h => by
        have := Subgroup.index_dvd_of_le (show localSquares v ≤ localNorms v (y : K) from le_sup_right)
        rw [h, index_localSquares] at this
        have hq : Ideal.absNorm v.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot
        simp [hq] at this
      have := Subgroup.index_eq_one.not.2 hne
      omega
    have htop : U' ⊔ Ln = ⊤ := by
      rw [eq_top_iff]
      rintro c -
      obtain ⟨l, hl⟩ := exists_of_valuations hgen
        (fun v => if v ∈ T then log (v.valuation K (c : K)) else 0) T
        (fun v hv _ => if_neg hv)
      have hlU : l ∈ U' := (mem_sUnits S').2 fun v hv => by
        rw [hl v (hSS' v hv), if_neg fun h => hv (Finset.mem_union_right _ h), exp_zero]
      obtain ⟨z, hz, hzT⟩ := hsurj (l⁻¹ * c) fun v hv => by
        rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀,
          hl v (Finset.disjoint_right.1 hdisj hv), if_pos hv, exp_log (by simp),
          inv_mul_cancel₀ (by simp)]
      rw [show c = l * z * (z⁻¹ * (l⁻¹ * c)) by
        rw [mul_assoc, mul_inv_cancel_left, mul_inv_cancel_left]]
      refine Subgroup.mul_mem_sup (U'.mul_mem hlU (hUle hz)) ?_
      simp only [Ln, Subgroup.mem_iInf]
      exact fun v hv => Subgroup.mem_sup_right (hzT v (Finset.mem_filter.1 hv).1)
    have hle : H ≤ Ln := le_iInf₂ fun v _ => hHn.trans le_sup_left
    have h1 := Subgroup.relIndex_sup_left (H := U') (K := Ln)
    rw [sup_comm, htop, Subgroup.relIndex_top_right] at h1
    have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero hH0) (Subgroup.relIndex_dvd_of_le_left U' hle)
    rw [← h1] at h2
    omega
  have hL₀rel : L₀.relIndex U' = 2 ^ (r + S.card + T.card) := by
    rw [← Subgroup.inf_relIndex_right, inf_comm, ← hU', Subgroup.sqIndex]
    congr 1
    refine le_antisymm hkernel (le_inf (Subgroup.map_sq_le U') ?_)
    rintro _ ⟨a, -, rfl⟩
    simp only [L₀, Subgroup.mem_iInf, powMonoidHom_apply]
    exact fun v _ => sq_mem_localSquares v a
  have hsup : (U' ⊔ L₀).index = 2 := by
    have h1 := Subgroup.relIndex_mul_index (le_sup_right : L₀ ≤ U' ⊔ L₀)
    rw [sup_comm, Subgroup.relIndex_sup_left, hL₀rel, hL₀,
      show 2 * (r + S.card) = (r + S.card + T.card) + 1 by omega, pow_succ] at h1
    rw [sup_comm]
    exact Nat.eq_of_mul_eq_mul_left (pow_pos two_pos _) h1
  -- the norm theorem
  set N := S.filter fun v => X ∉ localSquares v with hN
  obtain ⟨H, hHn, hH0, hH2⟩ := exists_norms_index_le hx0 hx S' hgen'
    (fun v hv => ⟨(hS v (hSS' v hv)).2.1, (hS v (hSS' v hv)).1⟩) N (fun v hv hvN => by
      rcases Finset.mem_union.1 hv with h | h
      · by_contra hns; exact hvN (Finset.mem_filter.2 ⟨h, hns⟩)
      · exact (hT v h).2)
  set Ln := ⨅ v ∈ N, localNorms v x
  have hindex : 2 ^ N.card ≤ Ln.index := by
    rw [index_iInf_eq_prod N (fun v => localNorms v x) fun v _ => le_sup_right]
    refine Finset.pow_card_le_prod _ _ _ fun v hv => ?_
    have hne := localNorms_ne_top v hx0 (hgood v) (Finset.mem_filter.1 hv).2
    have : (localNorms v x).index ≠ 0 := fun h => by
      have := Subgroup.index_dvd_of_le (show localSquares v ≤ localNorms v x from le_sup_right)
      rw [h, index_localSquares] at this
      have hq : Ideal.absNorm v.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot
      simp [hq] at this
    have := Subgroup.index_eq_one.not.2 hne
    omega
  have hL₀Ln : L₀ ≤ Ln := le_iInf₂ fun v hv =>
    (iInf₂_le v (Finset.mem_filter.1 hv).1).trans le_sup_right
  have hHle : H ≤ Ln := le_iInf₂ fun v _ => hHn.trans le_sup_left
  have h1 := Subgroup.relIndex_mul_index (le_sup_right : Ln ≤ U' ⊔ Ln)
  rw [sup_comm, Subgroup.relIndex_sup_left] at h1
  have h3 : (Ln ⊔ U').index ∣ 2 := by
    rw [← hsup, sup_comm Ln]
    exact Subgroup.index_dvd_of_le (sup_le_sup_left hL₀Ln U')
  have h3' := Nat.le_of_dvd two_pos h3
  have h4 : H.relIndex U' = (H ⊓ U').relIndex (Ln ⊓ U') * Ln.relIndex U' := by
    rw [← Subgroup.inf_relIndex_right H, ← Subgroup.inf_relIndex_right Ln,
      Subgroup.relIndex_mul_relIndex _ _ _ (inf_le_inf_right _ hHle) inf_le_right]
  set a := (H ⊓ U').relIndex (Ln ⊓ U')
  have hb : 2 ^ N.card ≤ 2 * Ln.relIndex U' := by
    rw [mul_comm]; exact hindex.trans (h1 ▸ Nat.mul_le_mul_left _ h3')
  have ha : a = 1 := by
    rw [h4] at hH0 hH2
    obtain ⟨ha0, hb0⟩ := mul_ne_zero_iff.1 hH0
    by_contra ha1
    have : 2 * Ln.relIndex U' ≤ a * Ln.relIndex U' := Nat.mul_le_mul_right _ (by omega)
    omega
  refine hHn (Subgroup.mem_inf.1 (Subgroup.relIndex_eq_one.1 ha (Subgroup.mem_inf.2 ⟨?_, ?_⟩))).1
  · simp only [Ln, Subgroup.mem_iInf]; exact fun v _ => hd v
  · exact (mem_sUnits S').2 fun v hv => (hS v (hSS' v hv)).2.2

end NumberField.LocalSquares
