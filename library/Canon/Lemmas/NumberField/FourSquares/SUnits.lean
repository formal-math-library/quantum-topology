import Canon.Lemmas.NumberField.FourSquares.SquareIndex
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.DedekindDomain.SInteger

/-!
# The squares among the `S`-units

For a finite set `S` of finite places of a number field the squares have index `2 ^ (r + #S)` in
the `S`-units, `r` the number of infinite places.
-/

open IsDedekindDomain WithZero NumberField

namespace NumberField.LocalSquares

/-- The index of the squares in the image of an injective homomorphism. -/
theorem sqIndex_range {K G : Type*} [Field K] [CommGroup G] (f : G →* Kˣ)
    (hf : Function.Injective f) : f.range.sqIndex = (powMonoidHom 2 : G →* G).range.index := by
  have h : f.range.map (powMonoidHom 2) = (powMonoidHom 2 : G →* G).range.map f := by
    rw [MonoidHom.map_range, MonoidHom.map_range]
    congr 1
    ext x
    simp
  rw [Subgroup.sqIndex, h, MonoidHom.range_eq_map f,
    Subgroup.relIndex_map_map_of_injective _ _ hf, Subgroup.relIndex_top_right]

/-- The index of the squares in a finite free abelian group. -/
theorem index_range_sq_free (ι : Type*) [Fintype ι] :
    (powMonoidHom 2 : Multiplicative (ι → ℤ) →* _).range.index = 2 ^ Fintype.card ι := by
  classical
  let f : Multiplicative (ι → ℤ) →* Multiplicative (ι → ZMod 2) :=
    AddMonoidHom.toMultiplicative (AddMonoidHom.compLeft (Int.castAddHom (ZMod 2)) ι)
  have hker : f.ker = (powMonoidHom 2 : Multiplicative (ι → ℤ) →* _).range := by
    ext x
    constructor
    · intro hx
      have h : ∀ i, (2 : ℤ) ∣ x.toAdd i := fun i => by
        have := congrFun (congrArg Multiplicative.toAdd (MonoidHom.mem_ker.1 hx)) i
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (by simpa [f] using this)
      choose m hm using h
      refine ⟨Multiplicative.ofAdd m, Multiplicative.toAdd.injective (funext fun i => ?_)⟩
      simp [hm i]
    · rintro ⟨y, rfl⟩
      rw [MonoidHom.mem_ker]
      refine Multiplicative.toAdd.injective (funext fun i => ?_)
      simp [f, show (2 : ZMod 2) = 0 from rfl]
  have hsurj : Function.Surjective f := fun y => by
    refine ⟨Multiplicative.ofAdd fun i => (((y.toAdd i).val : ℕ) : ℤ),
      Multiplicative.toAdd.injective (funext fun i => ?_)⟩
    simp [f]
  rw [← hker, Subgroup.index_ker, MonoidHom.range_eq_top.2 hsurj, Subgroup.card_top]
  simp

variable {K : Type*} [Field K] [NumberField K]

/-- The index of the squares among the roots of unity of a number field is two. -/
theorem index_range_sq_torsion :
    (powMonoidHom 2 : Units.torsion K →* _).range.index = 2 := by
  classical
  have h1 := Subgroup.card_mul_index (powMonoidHom 2 : Units.torsion K →* _).ker
  rw [Subgroup.index_ker] at h1
  have h2 := Subgroup.card_mul_index (powMonoidHom 2 : Units.torsion K →* _).range
  rw [← h2, mul_comm] at h1
  rw [← Nat.eq_of_mul_eq_mul_left Nat.card_pos h1]
  have hm : (-1 : (𝓞 K)ˣ) ∈ Units.torsion K :=
    (Units.mem_torsion K).2 fun w => by
      rw [← InfinitePlace.norm_embedding_eq]; simp
  have hne : (⟨-1, hm⟩ : Units.torsion K) ≠ 1 := fun h => by
    have := congrArg (fun x : Units.torsion K => ((x : (𝓞 K)ˣ) : K)) h
    norm_num at this
  have hset : ((powMonoidHom 2 : Units.torsion K →* _).ker : Set (Units.torsion K))
      = {1, ⟨-1, hm⟩} := by
    ext x
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, powMonoidHom_apply, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · intro h
      have h' : ((x : (𝓞 K)ˣ)) ^ 2 = 1 ^ 2 := by rw [← SubmonoidClass.coe_pow, h]; simp
      rcases Units.eq_or_eq_neg_of_sq_eq_sq _ _ h' with h'' | h''
      · exact Or.inl (Subtype.ext h'')
      · exact Or.inr (Subtype.ext h'')
    · rintro (rfl | rfl)
      · simp
      · exact Subtype.ext (by simp)
  rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, hset, Set.ncard_pair hne.symm]

/-- The valuation of a product of integer powers. -/
theorem valuation_prod_zpow (v : HeightOneSpectrum (𝓞 K)) {ι : Type*} (s : Finset ι) (f : ι → Kˣ)
    (n : ι → ℤ) :
    v.valuation K ((∏ i ∈ s, f i ^ n i : Kˣ) : K) = ∏ i ∈ s, v.valuation K (f i : K) ^ n i := by
  rw [Units.coe_prod, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [Units.val_zpow_eq_zpow_val, map_zpow₀]

/-- An element of valuation one everywhere comes from a unit of the integers. -/
theorem exists_unit_of_valuation_eq_one {x : Kˣ}
    (h : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K (x : K) = 1) :
    ∃ e : (𝓞 K)ˣ, Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e = x := by
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K (x : K) fun v => (h v).le
  obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K ((x⁻¹ : Kˣ) : K)
    fun v => by rw [Units.val_inv_eq_inv_val, map_inv₀, h v, inv_one]
  have hab : a * b = 1 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    rw [map_mul, map_one, ha, hb, Units.mul_inv]
  exact ⟨⟨a, b, hab, by rw [mul_comm, hab]⟩, Units.ext ha⟩

open scoped Classical in
/-- A power of each prime is principal: there is an element whose valuations are trivial except at
that prime. -/
theorem exists_prime_generator (v : HeightOneSpectrum (𝓞 K)) :
    ∃ π : Kˣ, v.valuation K (π : K) = exp (-(classNumber K : ℤ)) ∧
      ∀ w ≠ v, w.valuation K (π : K) = 1 := by
  set h := classNumber K with hh
  have hmem : v.asIdeal ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero v.ne_bot
  have hp : (v.asIdeal ^ h).IsPrincipal := by
    rw [show v.asIdeal ^ h = ((⟨v.asIdeal, hmem⟩ ^ h : nonZeroDivisors (Ideal (𝓞 K))) :
      Ideal (𝓞 K)) from rfl]
    refine (ClassGroup.mk0_eq_one_iff (I := _) (SetLike.coe_mem _)).1 ?_
    rw [Subtype.coe_eta, map_pow, hh, classNumber, pow_card_eq_one]
  obtain ⟨a, ha⟩ := hp.principal
  have ha0 : a ≠ 0 := fun h0 => by
    rw [h0] at ha
    exact pow_ne_zero h v.ne_bot (by simpa using ha)
  have hval : ∀ w : HeightOneSpectrum (𝓞 K), w.valuation K (algebraMap _ K a) =
      exp (-((Associates.mk w.asIdeal).count (Associates.mk (v.asIdeal ^ h)).factors : ℤ)) := by
    intro w
    rw [w.valuation_of_algebraMap, w.intValuation_if_neg ha0, ha]
  refine ⟨Units.mk0 (algebraMap _ K a)
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ K)).2 ha0), ?_, fun w hw => ?_⟩
  · rw [Units.val_mk0, hval, Associates.mk_pow, Associates.count_pow (Associates.mk_ne_zero.2 v.ne_bot)
      v.associates_irreducible, Associates.count_self v.associates_irreducible, mul_one]
  · rw [Units.val_mk0, hval, Associates.mk_pow, Associates.count_pow (Associates.mk_ne_zero.2 v.ne_bot)
      w.associates_irreducible, Associates.count_eq_zero_of_ne w.associates_irreducible
      v.associates_irreducible, mul_zero, Nat.cast_zero, neg_zero, exp_zero]
    · exact fun h => hw (HeightOneSpectrum.ext (Associates.mk_injective h))

variable (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- The `S`-units for a finite set of finite places. -/
noncomputable abbrev sUnits : Subgroup Kˣ := (S : Set (HeightOneSpectrum (𝓞 K))).unit K

/-- Membership in the `S`-units. -/
theorem mem_sUnits {x : Kˣ} : x ∈ sUnits S ↔ ∀ v ∉ S, v.valuation K (x : K) = 1 :=
  Iff.rfl

/-- The index of the squares among the `S`-units. -/
theorem sqIndex_sUnits :
    (sUnits S).sqIndex = 2 ^ (Fintype.card (InfinitePlace K) + S.card) := by
  classical
  choose π hπv hπw using exists_prime_generator (K := K)
  set r := Units.rank K
  let emb : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K)
  let φ : Units.torsion K × Multiplicative (Fin r ⊕ S → ℤ) →* Kˣ :=
    MonoidHom.mk' (fun p => emb ((p.1 : (𝓞 K)ˣ) *
        ∏ i, Units.fundSystem K i ^ p.2.toAdd (Sum.inl i)) *
      ∏ v : S, π v ^ p.2.toAdd (Sum.inr v)) fun p q => by
      simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, Pi.add_apply, zpow_add,
        Finset.prod_mul_distrib, Subgroup.coe_mul, map_mul]
      ac_rfl
  have hemb : ∀ (e : (𝓞 K)ˣ) (v : HeightOneSpectrum (𝓞 K)), v.valuation K (emb e : K) = 1 := by
    intro e v
    show v.valuation K (algebraMap (𝓞 K) K e) = 1
    rw [v.valuation_of_algebraMap]
    exact v.intValuation_eq_one_iff.2 fun h =>
      v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h e.isUnit)
  have hval : ∀ p (v : HeightOneSpectrum (𝓞 K)), v.valuation K (φ p : K) =
      ∏ w : S, v.valuation K (π w : K) ^ p.2.toAdd (Sum.inr w) := by
    intro p v
    simp only [φ, MonoidHom.mk'_apply, Units.val_mul, map_mul, valuation_prod_zpow, hemb, one_mul]
  have hvalS : ∀ p (v : S), v.1.valuation K (φ p : K) =
      exp (-(classNumber K : ℤ) * p.2.toAdd (Sum.inr v)) := by
    intro p v
    rw [hval, Finset.prod_eq_single v]
    · rw [hπv, ← exp_zsmul, smul_eq_mul, mul_comm]
    · intro w _ hw
      rw [hπw _ _ (fun h => hw (Subtype.ext h.symm)), one_zpow]
    · simp
  have hvalN : ∀ p (v : HeightOneSpectrum (𝓞 K)), v ∉ S → v.valuation K (φ p : K) = 1 := by
    intro p v hv
    rw [hval]
    refine Finset.prod_eq_one fun w _ => ?_
    rw [hπw _ _ (fun h : v = w.1 => hv (h ▸ w.2)), one_zpow]
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro p hp
    have hz : ∀ v : S, p.2.toAdd (Sum.inr v) = 0 := fun v => by
      have := hvalS p v
      rw [hp, Units.val_one, map_one, ← exp_zero, exp_inj] at this
      exact (mul_eq_zero.1 this.symm).resolve_left
        (neg_ne_zero.2 (Int.natCast_ne_zero.2 (classNumber_pos K).ne'))
    have he : (p.1 : (𝓞 K)ˣ) * ∏ i, Units.fundSystem K i ^ p.2.toAdd (Sum.inl i) = 1 := by
      simp only [φ, MonoidHom.mk'_apply, hz, zpow_zero, Finset.prod_const_one, mul_one] at hp
      exact Units.map_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K) (hp.trans (map_one emb).symm)
    have := (Units.exist_unique_eq_mul_prod K 1).unique (y₁ := (p.1, fun i => p.2.toAdd (Sum.inl i)))
      (y₂ := (1, 0)) he.symm (by simp)
    obtain ⟨h1, h2⟩ := Prod.mk.inj this
    refine Prod.ext h1 (Multiplicative.toAdd.injective (funext fun i => ?_))
    rcases i with i | v
    · exact congrFun h2 i
    · exact hz v
  have hle : φ.range ≤ sUnits S := by
    rintro _ ⟨p, rfl⟩ v hv
    exact hvalN p v hv
  let ψ : sUnits S →* Multiplicative (S → ZMod (classNumber K)) := MonoidHom.mk'
    (fun x => Multiplicative.ofAdd fun v : S => ((log (v.1.valuation K ((x : Kˣ) : K)) : ℤ) :
      ZMod (classNumber K)))
    fun x y => by
      rw [← ofAdd_add]
      congr 1
      funext v
      rw [Pi.add_apply, ← Int.cast_add, ← log_mul (by simp) (by simp), ← map_mul]
      simp
  have hker : ψ.ker ≤ φ.range.subgroupOf (sUnits S) := by
    intro x hx
    have h : ∀ v : S, (classNumber K : ℤ) ∣ log (v.1.valuation K ((x : Kˣ) : K)) := fun v => by
      have := congrFun (congrArg Multiplicative.toAdd (MonoidHom.mem_ker.1 hx)) v
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simpa [ψ] using this)
    choose m hm using h
    set z := φ (1, Multiplicative.ofAdd (Sum.elim (0 : Fin r → ℤ) fun v => - m v)) with hz
    obtain ⟨e, he⟩ := exists_unit_of_valuation_eq_one (x := (x : Kˣ) * z⁻¹) fun v => by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
      by_cases hv : v ∈ S
      · rw [show v = (⟨v, hv⟩ : S).1 from rfl, hz, hvalS, ← exp_log (show
          (⟨v, hv⟩ : S).1.valuation K ((x : Kˣ) : K) ≠ 0 by simp), hm, ← exp_neg, ← exp_add,
          exp_eq_one]
        simp
      · rw [(mem_sUnits S).1 x.2 v hv, hz, hvalN _ _ hv, inv_one, mul_one]
    obtain ⟨⟨ζ, n⟩, hn, -⟩ := Units.exist_unique_eq_mul_prod K e
    have hζ : φ (ζ, Multiplicative.ofAdd (Sum.elim n (0 : S → ℤ))) = emb e := by
      rw [hn]; simp [φ]
    refine Subgroup.mem_subgroupOf.2 ⟨(ζ, Multiplicative.ofAdd (Sum.elim n (0 : S → ℤ))) *
      (1, Multiplicative.ofAdd (Sum.elim (0 : Fin r → ℤ) fun v => - m v)), ?_⟩
    rw [map_mul, hζ, ← hz, show emb e = _ from he, inv_mul_cancel_right]
  have : NeZero (classNumber K) := ⟨(classNumber_pos K).ne'⟩
  have hfin : φ.range.relIndex (sUnits S) ≠ 0 := by
    have h1 : ψ.ker.index ≠ 0 := by
      rw [Subgroup.index_ker]; exact Nat.card_pos.ne'
    exact fun h => h1 (Nat.eq_zero_of_zero_dvd (by
      rw [← h]; exact Subgroup.index_dvd_of_le hker))
  have hneg : (-1 : Kˣ) ∈ φ.range := by
    refine ⟨(⟨-1, (Units.mem_torsion K).2 fun w => by
      rw [← InfinitePlace.norm_embedding_eq]; simp⟩, 1), Units.ext ?_⟩
    simp [φ, emb]
  rw [Subgroup.sqIndex_eq_of_le hle hneg hfin, sqIndex_range φ hinj]
  have hr : (powMonoidHom 2 : Units.torsion K × Multiplicative (Fin r ⊕ S → ℤ) →* _).range =
      (powMonoidHom 2 : Units.torsion K →* _).range.prod
        (powMonoidHom 2 : Multiplicative (Fin r ⊕ S → ℤ) →* _).range := by
    ext ⟨a, b⟩
    simp [Subgroup.mem_prod]
  rw [hr, Subgroup.index_prod, index_range_sq_torsion, index_range_sq_free, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_coe, ← pow_succ']
  have : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
  congr 1
  simp only [r, Units.rank]
  omega

end NumberField.LocalSquares
