import Canon.NumberTheory.NumberField.Computational
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings

noncomputable section

open scoped NumberField nonZeroDivisors
open Polynomial

namespace NumberField

/-- The units of `𝓞 ℚ` are those of `ℤ`. -/
def ratUnitsEquiv : (𝓞 ℚ)ˣ ≃* ℤˣ :=
  Units.mapEquiv Rat.ringOfIntegersEquiv.toMulEquiv

/-- Every unit of `𝓞 ℚ` squares to `1`. -/
theorem rat_units_sq (u : (𝓞 ℚ)ˣ) : u ^ 2 = 1 :=
  ratUnitsEquiv.injective (by rw [map_pow, map_one, Int.units_sq])

/-- Every unit of `𝓞 ℚ` is torsion. -/
theorem rat_mem_torsion (u : (𝓞 ℚ)ˣ) : u ∈ Units.torsion ℚ := by
  rw [Units.torsion, CommGroup.mem_torsion]
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, rat_units_sq u⟩

/-- The torsion subgroup of `(𝓞 ℚ)ˣ` is everything. -/
theorem rat_torsion_eq_top : Units.torsion ℚ = ⊤ :=
  (Subgroup.eq_top_iff' _).mpr rat_mem_torsion

/-- `[ℚ : ℚ] = 1` is odd. -/
theorem rat_odd_finrank : Odd (Module.finrank ℚ ℚ) := by
  rw [Module.finrank_self]; exact odd_one

/-- Every unit of `𝓞 ℚ` is `1` or `-1`. -/
theorem rat_units_eq_one_or (u : (𝓞 ℚ)ˣ) : u = 1 ∨ u = -1 :=
  Units.torsion_eq_one_or_neg_one_of_odd_finrank rat_odd_finrank ⟨u, rat_mem_torsion u⟩

/-- The unit rank of `ℚ` is `0`. -/
theorem rat_rank_eq_zero : Units.rank ℚ = 0 := by
  have h := InfinitePlace.card_add_two_mul_card_eq_rank ℚ
  rw [Module.finrank_self] at h
  rw [Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

/-- `ℤ/wℤ` is nontrivial for `K = ℚ` (`w = 2`). -/
theorem rat_zmod_torsionOrder_nontrivial : Nontrivial (ZMod (Units.torsionOrder ℚ)) := by
  rw [Units.torsionOrder_eq_two_of_odd_finrank rat_odd_finrank]; infer_instance

/-- `𝓞 ℚ` is a principal ideal ring. -/
theorem rat_isPrincipalIdealRing : IsPrincipalIdealRing (𝓞 ℚ) :=
  IsPrincipalIdealRing.of_surjective Rat.ringOfIntegersEquiv.symm
    Rat.ringOfIntegersEquiv.symm.surjective

/-- Every element of `Cl 𝓞_ℚ`, written additively, is `0`. -/
theorem rat_classGroup_eq_zero (y : Additive (ClassGroup (𝓞 ℚ))) : y = 0 := by
  have := rat_isPrincipalIdealRing
  obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective (Additive.toMul y)
  have h1 : Additive.toMul y = 1 := by
    rw [← hI]; exact (ClassGroup.mk0_eq_one_iff I.2).mpr (IsPrincipalIdealRing.principal _)
  calc y = Additive.ofMul (Additive.toMul y) := rfl
    _ = 0 := by rw [h1]; rfl

/-- Dirichlet's decomposition `(ζ, f) ↦ ζ · ∏ ε_i^{f_i}` over Mathlib's fundamental system, as an
additive map `torsion K × ℤ^{r+s-1} → 𝒪_K^*`. -/
def dirichletHom (K : Type*) [Field K] [NumberField K] :
    Additive (Units.torsion K) × (Fin (Units.rank K) → ℤ) →+ Additive (𝓞 K)ˣ :=
  AddMonoidHom.coprod (Units.torsion K).subtype.toAdditive
    { toFun := fun f => ∑ i, f i • Additive.ofMul (Units.fundSystem K i)
      map_zero' := by simp
      map_add' := fun f g => by simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib] }

/-- Dirichlet's unit theorem (`Units.exist_unique_eq_mul_prod`): `dirichletHom K` is bijective. -/
theorem dirichletHom_bijective (K : Type*) [Field K] [NumberField K] :
    Function.Bijective (dirichletHom K) := by
  have hφ : ∀ (ζ : Additive (Units.torsion K)) (f : Fin (Units.rank K) → ℤ),
      Additive.toMul (dirichletHom K (ζ, f)) =
        ((Additive.toMul ζ : Units.torsion K) : (𝓞 K)ˣ) * ∏ i, Units.fundSystem K i ^ f i :=
    fun ζ f => by simp [dirichletHom, toMul_sum]
  constructor
  · rintro ⟨a, f⟩ ⟨b, g⟩ h
    have h' := congrArg Additive.toMul h
    rw [hφ, hφ] at h'
    obtain ⟨_, -, hu⟩ := Units.exist_unique_eq_mul_prod K
      (Additive.toMul (dirichletHom K (a, f)))
    have h1 := hu (Additive.toMul a, f) (hφ a f)
    have h2 := hu (Additive.toMul b, g) ((hφ a f).trans h')
    have h3 := h1.trans h2.symm
    simp only [Prod.mk.injEq] at h3
    exact Prod.ext (congrArg Additive.ofMul h3.1) h3.2
  · intro x
    obtain ⟨⟨ζ, f⟩, h, -⟩ := Units.exist_unique_eq_mul_prod K (Additive.toMul x)
    exact ⟨(Additive.ofMul ζ, f), by
      apply Additive.toMul.injective; rw [hφ]; exact h.symm⟩

/-- The unit rank of `ℚ(ζ_5)` is `1`: no real places and `φ(5)/2 = 2` complex places. -/
theorem cyclotomicField_five_rank : Units.rank (CyclotomicField 5 ℚ) = 1 := by
  have : NeZero ((5 : ℕ) : ℚ) := ⟨by norm_num⟩
  have : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) := by
    convert CyclotomicField.isCyclotomicExtension 5 ℚ
    · rfl
    · exact Subsingleton.elim _ _
  have h1 := IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero (n := 5) (CyclotomicField 5 ℚ)
    (by norm_num)
  have h2 := IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 5
    (CyclotomicField 5 ℚ)
  have h5 : Nat.totient 5 = 4 := by decide
  rw [h5] at h2
  rw [Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, h1, h2]

/-- Example: the compact product `2^3 · 3^{-1}` in `ℚ^×` is `8/3`. -/
theorem compactProduct_rat :
    (compactProduct ℚ (Finsupp.single (Units.mk0 2 two_ne_zero) 3 +
      Finsupp.single (Units.mk0 3 three_ne_zero) (-1)) : ℚ) = 8 / 3 := by
  rw [compactProduct, Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _),
    Finsupp.prod_single_index (zpow_zero _), Finsupp.prod_single_index (zpow_zero _)]
  norm_num [Units.val_zpow_eq_zpow_val]

/-- Agreement with `Finsupp.prod` in `K`: the value of a compact product, read in `K`, is
`∏ γ^{k(γ)}` computed with integer powers in `K`. -/
theorem val_compactProduct (K : Type*) [Field K] [NumberField K] (k : Kˣ →₀ ℤ) :
    (compactProduct K k : K) = Finsupp.prod k fun γ n => (γ : K) ^ n := by
  simp only [compactProduct, Finsupp.prod, Units.coe_prod, Units.val_zpow_eq_zpow_val]

/-- A nondegenerate compact representation: `-1 = 2 · (-1/2)` in `ℚ`. -/
theorem nonempty_compactRepresentation_neg_one : Nonempty (CompactRepresentation ℚ (-1)) :=
  ⟨{ exponents := Finsupp.single (Units.mk0 2 two_ne_zero) 1 +
       Finsupp.single (Units.mk0 (-1 / 2) (by norm_num)) 1
     compactProduct_eq := by
       apply Units.ext
       rw [compactProduct, Finsupp.prod_add_index' (fun _ => zpow_zero _)
         (fun _ _ _ => zpow_add _ _ _), Finsupp.prod_single_index (zpow_zero _),
         Finsupp.prod_single_index (zpow_zero _)]
       norm_num }⟩

/-- A non-instance: no compact representation of the unit `1` has exponent function `2 ↦ 1`
(its product is `2 ≠ 1`). -/
theorem compactRepresentation_one_exponents_ne (r : CompactRepresentation ℚ 1) :
    r.exponents ≠ Finsupp.single (Units.mk0 2 two_ne_zero) 1 := by
  intro h
  have := congrArg (fun v : ℚˣ => (v : ℚ)) r.compactProduct_eq
  rw [h, compactProduct, Finsupp.prod_single_index (zpow_zero _)] at this
  norm_num at this

/-- A specification of `𝒪_ℚ^* = {±1}` exists: `ℤ/2ℤ × ℤ^0 ≃ {±1}`. Degenerate: the unit rank of
`ℚ` is `0`, so the free factor is `Fin 0 → ℤ`, a point. -/
theorem nonempty_unitGroupSpecification_rat : Nonempty (UnitGroupSpecification ℚ) :=
  haveI : IsEmpty (Fin (Units.rank ℚ)) := by rw [rat_rank_eq_zero]; infer_instance
  ⟨⟨AddEquiv.prodUnique.trans
    ((MulEquiv.toAdditiveRight (zmodCyclicMulEquiv inferInstance)).trans
      (MulEquiv.toAdditive ((MulEquiv.subgroupCongr rat_torsion_eq_top).trans
        Subgroup.topEquiv)))⟩⟩

/-- A specification of `𝒪_K^*` exists for every number field `K`. The torsion factor
is `ℤ/wℤ ≃ torsion K` (cyclic of order `w = torsionOrder K`), the free factor is `f ↦ ∏ ε_i^{f_i}`
over Mathlib's fundamental system; bijectivity is Dirichlet's unit theorem. Catches a free part
of the wrong rank (`r + s` instead of `r + s - 1`). -/
theorem nonempty_unitGroupSpecification (K : Type*) [Field K] [NumberField K] :
    Nonempty (UnitGroupSpecification K) :=
  ⟨⟨(AddEquiv.prodCongr (MulEquiv.toAdditiveRight (zmodCyclicMulEquiv inferInstance))
      (AddEquiv.refl _)).trans (AddEquiv.ofBijective _ (dirichletHom_bijective K))⟩⟩

/-- The MODEL at a field of positive unit rank: a specification of `𝒪^*` for `ℚ(ζ_5)`, where the
free factor is `ℤ^1` (`cyclotomicField_five_rank`). -/
theorem nonempty_unitGroupSpecification_cyclotomicField_five :
    Nonempty (UnitGroupSpecification (CyclotomicField 5 ℚ)) :=
  nonempty_unitGroupSpecification _

/-- In every specification the torsion factor lands in the roots of unity: `s.equiv (a, 0)` is
torsion. Catches a first factor `ℤ` in place of `ℤ/wℤ`. -/
theorem toMul_equiv_fst_mem_torsion {K : Type*} [Field K] [NumberField K]
    (s : UnitGroupSpecification K) (a : ZMod (Units.torsionOrder K)) :
    Additive.toMul (s.equiv (a, 0)) ∈ Units.torsion K := by
  rw [Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
  refine ⟨Units.torsionOrder K, Units.torsionOrder_pos K, ?_⟩
  rw [← toMul_nsmul, ← map_nsmul, Prod.smul_mk, smul_zero, nsmul_eq_mul, ZMod.natCast_self,
    zero_mul, Prod.mk_zero_zero, map_zero, toMul_zero]

/-- In every specification the free factor maps isomorphically onto `𝒪_K^*` modulo torsion:
`f ↦ [s.equiv (0, f)]` is a bijection `ℤ^{r+s-1} → 𝒪_K^* / μ(K)`. Catches a free factor with
torsion (`ZMod m` in place of `ℤ`) or of the wrong rank. -/
theorem unitGroupSpecification_mk_bijective {K : Type*} [Field K] [NumberField K]
    (s : UnitGroupSpecification K) :
    Function.Bijective fun f : Fin (Units.rank K) → ℤ =>
      (QuotientGroup.mk (Additive.toMul (s.equiv (0, f))) : (𝓞 K)ˣ ⧸ Units.torsion K) := by
  constructor
  · intro f g hfg
    simp only [QuotientGroup.eq, ← toMul_neg, ← toMul_add, ← map_neg, ← map_add,
      Prod.neg_mk, Prod.mk_add_mk, neg_zero, zero_add] at hfg
    rw [Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one] at hfg
    obtain ⟨m, hm, hpow⟩ := hfg
    rw [← toMul_nsmul, ← map_nsmul, Prod.smul_mk, smul_zero] at hpow
    have h0 : s.equiv (0, m • (-f + g)) = s.equiv 0 := by
      rw [map_zero]; exact Additive.toMul.injective hpow
    have h1 := congrArg Prod.snd (s.equiv.injective h0)
    have h2 := (smul_eq_zero.mp h1).resolve_left hm.ne'
    exact neg_add_eq_zero.mp h2
  · intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨⟨a, f⟩, hx⟩ := s.equiv.surjective (Additive.ofMul x)
    refine ⟨f, ?_⟩
    have hsplit : ((a, f) : ZMod (Units.torsionOrder K) × (Fin (Units.rank K) → ℤ)) =
        (a, 0) + (0, f) := by simp
    rw [hsplit, map_add] at hx
    have hx' : x = Additive.toMul (s.equiv (a, 0)) * Additive.toMul (s.equiv (0, f)) := by
      rw [← toMul_add, hx]; rfl
    simp only
    rw [hx', QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr
      (toMul_equiv_fst_mem_torsion s a)]
    exact (one_mul (_ : (𝓞 K)ˣ ⧸ Units.torsion K)).symm

/-- The images `ε_i = s.equiv (0, e_i)` of the standard generators of `ℤ^{r+s-1}` form a basis of
`𝒪_K^*` modulo torsion: every class is `∏ ε_i^{f_i}` for exactly one `f`. -/
theorem unitGroupSpecification_basis {K : Type*} [Field K] [NumberField K]
    (s : UnitGroupSpecification K) :
    Function.Bijective fun f : Fin (Units.rank K) → ℤ =>
      ∏ i, (QuotientGroup.mk (Additive.toMul (s.equiv (0, Pi.single i 1))) :
        (𝓞 K)ˣ ⧸ Units.torsion K) ^ f i := by
  convert unitGroupSpecification_mk_bijective s using 1
  funext f
  have hf : ((0, f) : ZMod (Units.torsionOrder K) × (Fin (Units.rank K) → ℤ)) =
      ∑ i, f i • (0, Pi.single i 1) := by
    ext j
    · rw [Prod.fst_sum]; simp
    · rw [Prod.snd_sum, Finset.sum_apply]; simp [Pi.single_apply]
  rw [hf, map_sum, toMul_sum, QuotientGroup.mk_prod]
  simp only [map_zsmul, toMul_zsmul, QuotientGroup.mk_zpow]

/-- No image `s.equiv (0, e_i)` of a standard generator of the free factor is a root of unity.
Catches a free factor with torsion (`ZMod m` in place of `ℤ`). -/
theorem toMul_equiv_single_notMem_torsion {K : Type*} [Field K] [NumberField K]
    (s : UnitGroupSpecification K) (i : Fin (Units.rank K)) :
    Additive.toMul (s.equiv (0, Pi.single i 1)) ∉ Units.torsion K := by
  intro h
  have h1 : (QuotientGroup.mk (Additive.toMul (s.equiv (0, Pi.single i 1))) :
      (𝓞 K)ˣ ⧸ Units.torsion K) = QuotientGroup.mk (Additive.toMul (s.equiv (0, 0))) := by
    rw [(QuotientGroup.eq_one_iff _).mpr h, Prod.mk_zero_zero, map_zero, toMul_zero,
      QuotientGroup.mk_one]
  have h2 := (unitGroupSpecification_mk_bijective s).1 h1
  have h3 := congrFun h2 i
  simp at h3

/-- At positive rank: for `ℚ(ζ_5)` (unit rank `1`) the image of the generator of the free factor
`ℤ^1` is a unit of infinite order, in every specification. -/
theorem unitGroupSpecification_cyclotomicField_five_notMem_torsion
    (s : UnitGroupSpecification (CyclotomicField 5 ℚ)) :
    Additive.toMul (s.equiv (0, Pi.single ⟨0, by rw [cyclotomicField_five_rank]; norm_num⟩ 1)) ∉
      Units.torsion (CyclotomicField 5 ℚ) :=
  toMul_equiv_single_notMem_torsion s _

/-- Every specification of `𝒪_ℚ^*` sends the generator `1 ∈ ℤ/wℤ` to `-1`. -/
theorem unitGroupSpecification_rat_generator (s : UnitGroupSpecification ℚ) :
    Additive.toMul (s.equiv (1, 0)) = -1 := by
  have := rat_zmod_torsionOrder_nontrivial
  refine (rat_units_eq_one_or _).resolve_left fun h =>
    (one_ne_zero : (1 : ZMod (Units.torsionOrder ℚ)) ≠ 0) ?_
  have h0 : s.equiv (1, 0) = s.equiv 0 := by
    rw [map_zero]
    calc s.equiv (1, 0) = Additive.ofMul (Additive.toMul (s.equiv (1, 0))) := rfl
      _ = 0 := by rw [h]; rfl
  exact congrArg Prod.fst (s.equiv.injective h0)

/-- A specification of `Cl 𝒪_ℚ = 1` exists: the empty family (`t = 0`). -/
theorem nonempty_classGroupSpecification_rat : Nonempty (ClassGroupSpecification ℚ) :=
  ⟨{ t := 0
     d := Fin.elim0
     d_pos := fun i => i.elim0
     a := Fin.elim0
     exists_equiv :=
       ⟨{ toFun := fun _ => 0
          invFun := fun _ => 0
          left_inv := fun _ => funext fun i => i.elim0
          right_inv := fun y => (rat_classGroup_eq_zero y).symm
          map_add' := fun _ _ => (add_zero (0 : Additive (ClassGroup (𝓞 ℚ)))).symm },
        fun i => i.elim0⟩ }⟩

/-- Every specification of `Cl 𝒪_ℚ` has all `d_i = 1`: a factor `ℤ/dℤ` with `d ≥ 2` cannot embed
in the trivial class group. -/
theorem classGroupSpecification_rat_d_eq_one (s : ClassGroupSpecification ℚ) (i : Fin s.t) :
    s.d i = 1 := by
  obtain ⟨e, -⟩ := s.exists_equiv
  by_contra h
  have : Fact (1 < s.d i) := ⟨by have := s.d_pos i; omega⟩
  have h1 : (Pi.single i 1 : ∀ j, ZMod (s.d j)) = 0 :=
    e.injective ((rat_classGroup_eq_zero _).trans (map_zero e).symm)
  have := congrFun h1 i
  simp at this

/-- In degree `1` the candidate orders are `{1, 2}` (`φ(m) = 1`). -/
theorem cyclotomicOrderCandidates_one : cyclotomicOrderCandidates 1 = {1, 2} := by
  ext m
  simp only [cyclotomicOrderCandidates, Set.mem_ofPred_eq, Nat.dvd_one, Nat.totient_eq_one_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- `3` is not a candidate in degree `3`: `φ(3) = 2 ∤ 3`. -/
theorem three_notMem_cyclotomicOrderCandidates_three : 3 ∉ cyclotomicOrderCandidates 3 := by
  simp only [cyclotomicOrderCandidates, Set.mem_ofPred_eq, Nat.totient_prime Nat.prime_three]
  decide

/-- The test finds `μ(ℚ) = {1, -1}` (roots of `Φ_1 = X - 1` and `Φ_2 = X + 1`). -/
theorem rootsOfUnityByCyclotomicTest_rat : rootsOfUnityByCyclotomicTest ℚ = {1, -1} := by
  ext x
  simp [rootsOfUnityByCyclotomicTest, cyclotomicOrderCandidates_one, sub_eq_zero,
    add_eq_zero_iff_eq_neg]

/-- If `K` has a primitive `m`-th root of unity then `m` is a candidate for `[K : ℚ]`:
`φ(m) = [ℚ(ζ_m) : ℚ]` divides `[K : ℚ]`. -/
theorem mem_cyclotomicOrderCandidates_of_isPrimitiveRoot (K : Type*) [Field K] [NumberField K]
    {ζ : K} {m : ℕ} (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    m ∈ cyclotomicOrderCandidates (Module.finrank ℚ K) := by
  have : NeZero (m : ℚ) := ⟨Nat.cast_ne_zero.mpr hm.ne'⟩
  have hmin := hζ.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hm)
  have hdvd := minpoly.degree_dvd (Algebra.IsIntegral.isIntegral (R := ℚ) ζ)
  rw [← hmin, Polynomial.natDegree_cyclotomic] at hdvd
  exact ⟨hm, hdvd⟩

/-- The test's output is exactly `μ(K)`: `x` passes the test iff `x ^ n = 1` for some `n > 0`,
for every number field `K`. Catches a test run at the wrong degree (e.g. `[K : ℚ] + 1`, which
misses `±i` in `ℚ(i)`). -/
theorem mem_rootsOfUnityByCyclotomicTest_iff (K : Type*) [Field K] [NumberField K] (x : K) :
    x ∈ rootsOfUnityByCyclotomicTest K ↔ ∃ n, 0 < n ∧ x ^ n = 1 := by
  simp only [rootsOfUnityByCyclotomicTest, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, hm, hx⟩
    refine ⟨m, hm.1, ?_⟩
    obtain ⟨q, hq⟩ := Polynomial.cyclotomic.dvd_X_pow_sub_one m ℚ
    have := congrArg (Polynomial.aeval x) hq
    simp [hx] at this
    exact sub_eq_zero.mp this
  · rintro ⟨n, hn, hxn⟩
    have hpos : 0 < orderOf x :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hxn⟩)
    refine ⟨orderOf x,
      mem_cyclotomicOrderCandidates_of_isPrimitiveRoot K hpos (IsPrimitiveRoot.orderOf x), ?_⟩
    have := (IsPrimitiveRoot.orderOf x).isRoot_cyclotomic hpos (R := K)
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact this

/-- In degree `2`: the test finds a square root of `-1` in `ℚ(i) = ℚ(ζ_4)`, namely `ζ_4`. Catches
a test run at the wrong degree (`[K : ℚ] + 1 = 3` has candidates `{1, 2}` only). -/
theorem exists_mem_rootsOfUnityByCyclotomicTest_cyclotomicField_four :
    ∃ ζ ∈ rootsOfUnityByCyclotomicTest (CyclotomicField 4 ℚ), ζ ^ 2 = -1 := by
  have : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) := by
    convert CyclotomicField.isCyclotomicExtension 4 ℚ
    · rfl
    · exact Subsingleton.elim _ _
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)
  refine ⟨IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ), ?_, ?_⟩
  · exact (mem_rootsOfUnityByCyclotomicTest_iff _ _).mpr ⟨4, by norm_num, hζ.pow_eq_one⟩
  · exact (hζ.pow_of_dvd two_ne_zero (by norm_num)).eq_neg_one_of_two_right

end NumberField

namespace ZMod.IdealEncoding

/-- `4 ∣ 12`. -/
theorem four_dvd_twelve : 4 ∣ 12 := by norm_num

/-- The ideal of `ℤ/12ℤ` of index `4` contains `8` and not `3`. -/
theorem ideal_index_four :
    (8 : ZMod 12) ∈ (index 4 four_dvd_twelve).ideal ∧
      (3 : ZMod 12) ∉ (index 4 four_dvd_twelve).ideal := by
  simp only [ideal, Ideal.mem_span_singleton]
  refine ⟨⟨2, by decide⟩, ?_⟩
  rintro ⟨c, hc⟩
  revert c
  decide

/-- An element of the ideal of index `4` in `ℤ/12ℤ` is never `2` (its representative
must be divisible by `4`). -/
theorem decode_index_four_ne_two (x : (index 4 four_dvd_twelve : IdealEncoding 12).Element) :
    decode _ x ≠ 2 := by
  obtain ⟨y, hy⟩ := x
  rintro rfl
  exact absurd hy (by decide)

/-- The combination `2 · 4 + 1 · 6` of the generators `4, 6` of an ideal of `ℤ/12ℤ`
is `2`. -/
theorem decode_generators :
    decode (generators 2 ![4, 6] : IdealEncoding 12) (![2, 1] : Fin 2 → ZMod 12) = 2 := by
  simp only [decode, Fin.sum_univ_two]
  decide

/-- Every encoded element lies in the encoded ideal (`n > 0`). -/
theorem decode_mem {n : ℕ} [NeZero n] (e : IdealEncoding n) (x : e.Element) :
    e.decode x ∈ e.ideal := by
  cases e with
  | index d hd =>
    obtain ⟨y, m, hm⟩ := x
    simp only [decode, ideal, Ideal.mem_span_singleton]
    exact ⟨(m : ZMod n), by rw [← ZMod.natCast_zmod_val y, hm, Nat.cast_mul]⟩
  | generators k g =>
    simp only [decode, ideal]
    exact sum_mem fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  | generator a =>
    simp only [decode, ideal]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self a)

/-- Degenerate case: the encoding by the index `n` is the zero ideal. Catches the index confused
with the order (the generator `n / n = 1` gives the whole ring). -/
theorem ideal_index_self_eq_bot (n : ℕ) : (index n dvd_rfl : IdealEncoding n).ideal = ⊥ := by
  simp only [ideal, ZMod.natCast_self, Ideal.span_singleton_eq_bot]

/-- Degenerate case `n = 0` (`ℤ/0ℤ = ℤ`, wider than the source): the index-`d` ideal is `dℤ`.
Catches a definition with the generator `0 / d = 0`. -/
theorem ideal_index_zero (d : ℕ) :
    (index d (dvd_zero d) : IdealEncoding 0).ideal = Ideal.span {(d : ℤ)} := rfl

/-- Degenerate case `n = 0`: an element of the index-`3` ideal of `ℤ` is never `1` (its
representative `|x|` must be divisible by `3`). Catches a definition using `|x| ∣ 3`, which admits `1`. -/
theorem decode_index_zero_ne_one
    (x : (index 3 (dvd_zero 3) : IdealEncoding 0).Element) : decode _ x ≠ 1 := by
  obtain ⟨y, hy⟩ := x
  rintro rfl
  exact absurd hy (by decide)

end ZMod.IdealEncoding
