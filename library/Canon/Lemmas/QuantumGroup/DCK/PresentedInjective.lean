/-
The presented algebra injects into the specialised form.
-/
import Canon.Lemmas.QuantumGroup.DCK.PresentedMap
import Canon.Lemmas.QuantumGroup.DCK.StringPreimage
import Canon.Lemmas.QuantumGroup.DCK.PresentedBraid

/-!
# The kernel of `U_ζ^pres → U_ζ`

Let `ζ` be a good value.  An algebra map from the presented algebra kills the kernel of the map to
the specialised form as soon as it belongs to a family of algebra maps that contains with each `Ψ`
maps `Ψ T_i` with the values of the braid operators.  Where every `T_i` is an endomorphism of the
presented algebra, all algebra maps are such a family, and the kernel is zero.

* `Uq.specHom_eq_zero_of_sum_E_pow_mul`: in `U_ζ` the decomposition `∑ E_i^n s_n` is unique.
* `Uq.map_eq_zero_of_specHom_eq_zero_of_mem_monomialSpan`: the family kills the kernel in `U⁺`, by
  induction on the degree.
* `Uq.map_eq_zero_of_specHom_eq_zero`: hence everywhere, if it is stable under the Chevalley
  involution.
* `Uq.specHom_injOn_posPart`, `Uq.specHom_bijective`: the map is bijective where the `T_i` exist.
-/

noncomputable section

open Finsupp TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} {k : Type*} [Field k] {C : CartanDatum I} {ζ : kˣ}

/-- The quantum numbers of the strings of `E_i` are not zero at a good value. -/
theorem IsGoodValue.pow_two_mul_ne_one (hζ : IsGoodValue C ζ) {i j : I} (hj : j ≠ i) {t : ℕ}
    (h0 : 0 < t) (ht : t ≤ (-C.cartan i j).toNat) : (ζ ^ C.d i) ^ (2 * t) ≠ 1 := fun h => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 h0
  have h1 := hζ.qFactorial_ne_zero i j hj.symm _ ht
  rw [qFactorial_succ] at h1
  have h2 := hζ.sub_inv_ne_zero i
  rw [Units.val_inv_eq_inv_val] at h2
  refine right_ne_zero_of_mul h1 ((qInt_eq_zero_iff _ h2 _).2 ?_)
  rw [← h, ← zpow_natCast]
  rfl

variable [Fintype I] [DecidableEq I] (hC : C.IsFiniteType) (hζ : IsGoodValue C ζ)
include hC hζ

/-- **In `U_ζ` the decomposition `∑ E_i ^ n s_n` with `s_n` in the string algebra is unique.** -/
theorem specHom_eq_zero_of_sum_E_pow_mul (i : I) (N : ℕ)
    (s : ℕ → Uq k ζ (RootDatum.rootLattice C)) (hs : ∀ n, s n ∈ dckStrings k ζ C i)
    (h : specHom hζ (∑ n ∈ Finset.range N, E k ζ (RootDatum.rootLattice C) i ^ n * s n) = 0) :
    ∀ n < N, specHom hζ (s n) = 0 := by
  have hS := isFormRing_regularAt hζ
  have hq := genericParameter_not_root (k := k)
  have hrad : ∀ x ∈ Words.radical (genericParameter k) C,
      Words.eval (k := RatFunc k) (E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))
        x = 0 :=
    fun _ hx => eval_E_eq_zero_of_mem_radical hC hq hx
  choose X hX hX' using fun n => exists_lift_of_mem_dckStrings hζ i (hs n)
  obtain ⟨Y, hY, hXY⟩ := exists_eq_smul_of_dckLocalMk_eq_zero
    (x := ∑ n ∈ Finset.range N, localE C ζ i ^ n * X n) (by
      rw [← h, map_sum, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, map_pow, map_mul, map_pow, hX', specHom_E, dckLocalMk_localE])
  rw [AddSubmonoidClass.coe_finsetSum] at hXY
  simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, coe_localE] at hXY
  set c : RatFunc k := RatFunc.X - RatFunc.C (ζ : k) with hc
  have hc0 : c ≠ 0 := by
    rw [hc, ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero _)
  have hYpos : Y ∈ dckPos (regularAt k (ζ : k)) (genericParameter k) C := by
    refine mem_dckPos_of_mem_posPart hS (Subalgebra.mem_restrictScalars k |>.mp hY) ?_
    rw [show Y = c⁻¹ • (c • Y) from (inv_smul_smul₀ hc0 Y).symm, ← hXY]
    refine Subalgebra.smul_mem _ (sum_mem fun n _ => mul_mem (pow_mem ?_ n) ?_) _
    · exact Algebra.subset_adjoin ⟨i, rfl⟩
    · exact mem_posPart_of_mem_dckPos (dckStrings_le_dckPos hS i (hX n))
  obtain ⟨g, hg, hYg⟩ :=
    exists_sum_of_mem_span_pow_mul i (dckPos_le_span_pow_mul_strings hS i hYpos)
  obtain ⟨M, hNM, hgM⟩ : ∃ M, N ≤ M ∧ g.support ⊆ Finset.range M :=
    ⟨max N (g.support.sup id + 1), le_max_left _ _, fun n hn => Finset.mem_range.mpr
      (lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)) (le_max_right _ _))⟩
  have hdiff := eq_zero_of_sum_E_pow_mul hq (eval_E_eq_zero_iff hq hrad) i M
    (fun n => (if n < N then (X n : Uq (RatFunc k) (genericParameter k)
      (RootDatum.rootLattice C)) else 0) - c • g n)
    (fun n => Submodule.sub_mem _ (by
        split_ifs
        · exact mem_kerR_of_mem_dckStrings hC hq (hX n)
        · exact zero_mem _)
      (Submodule.smul_mem _ _ (mem_kerR_of_mem_dckStrings hC hq (hg n)))) (by
      simp only [mul_sub, mul_ite, mul_zero, mul_smul_comm]
      rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_filter,
        show (Finset.range M).filter (· < N) = Finset.range N by ext a; simp; omega, hXY, hYg,
        sub_eq_zero]
      congr 1
      exact Finsupp.sum_of_support_subset g hgM _ fun _ _ => mul_zero _)
  intro n hn
  have h1 := hdiff n (lt_of_lt_of_le hn hNM)
  rw [if_pos hn, sub_eq_zero] at h1
  rw [← hX']
  exact dckLocalMk_eq_zero_of_eq_sub_smul (Subalgebra.mem_restrictScalars k |>.mpr
    (dckPos_le_dckForm (dckStrings_le_dckPos hS i (hg n)))) h1

variable {A : Type*} [Ring A] [Algebra k A]
  {P : (Uq k ζ (RootDatum.rootLattice C) →ₐ[k] A) → Prop}
  (hP : ∀ Ψ, P Ψ → ∀ i, ∃ Ψ', P Ψ' ∧
    ∀ j, Ψ' (E k ζ (RootDatum.rootLattice C) j) = Ψ (braidE k ζ C i j))

section Family

include hP

/-- **The maps of the family kill the kernel** in every homogeneous part of `U⁺`. -/
theorem map_eq_zero_of_specHom_eq_zero_of_mem_monomialSpan (ν : I →₀ ℤ)
    {Ψ : Uq k ζ (RootDatum.rootLattice C) →ₐ[k] A} (hΨ : P Ψ)
    {x : Uq k ζ (RootDatum.rootLattice C)}
    (hx : x ∈ monomialSpan k ζ C (E k ζ (RootDatum.rootLattice C)) ν)
    (h0 : specHom hζ x = 0) : Ψ x = 0 := by
  induction hn : (height ν).toNat using Nat.strong_induction_on generalizing ν x Ψ with
  | _ n ih =>
  subst hn
  by_cases hpos : 0 ≤ ν
  swap
  · rw [monomialSpan_eq_bot _ hpos, Submodule.mem_bot] at hx
    rw [hx, map_zero]
  have hsingle : ∀ (j : I) (a : ℤ), height (Finsupp.single j a) = a := fun j a => by
    simp [height]
  by_cases hν : ν = 0
  · subst hν
    rw [monomialSpan_zero, Submodule.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [map_smul, map_one] at h0
    obtain ⟨w, hw⟩ := hC.exists_isLongestWord
    obtain ⟨b, -⟩ := exists_basis_specMonomial hC hζ hw
    have : Nontrivial (deConciniKacSpecialization k C ζ) :=
      b.repr.toEquiv.nontrivial
    rcases smul_eq_zero.mp h0 with h | h
    · rw [h, zero_smul, map_zero]
    · exact absurd h one_ne_zero
  have h1 : 0 < height ν := by
    rw [height, Finsupp.liftAddHom_apply]
    refine (Finset.sum_nonneg fun j _ => hpos j).lt_of_ne fun he =>
      hν (Finsupp.ext fun j => le_antisymm ?_ (hpos j))
    by_cases hj : j ∈ ν.support
    · exact ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => hpos j).mp he.symm j hj).le
    · simp [Finsupp.notMem_support_iff.mp hj]
  obtain ⟨i, hi⟩ := hC.exists_simpleCoroot_pos hpos hν
  have hk : IsFormRing k ζ C :=
    ⟨⟨_, rfl⟩, ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩, fun _ _ _ _ _ => ⟨_, rfl⟩⟩
  classical
  set G := {s : Uq k ζ (RootDatum.rootLattice C) |
    ∃ j, j ≠ i ∧ ∃ m : ℕ, s = stringE k ζ C i j m} with hG
  obtain ⟨Ψ', hΨ', hE⟩ := hP Ψ hΨ i
  let T := ((braidSpec hC hζ i).toAlgHom.comp (specHom hζ)).prod Ψ'
  choose μ hμ y hy hTy using fun s : Submonoid.closure G =>
    exists_preimage_of_mem_closure i (T := T) (θ := (specHom hζ).prod Ψ)
      (fun j => Prod.ext (specHom_braidE hζ hC i j).symm (hE j))
      (fun _ hj _ => hζ.pow_two_mul_ne_one hj) s.2
  let f : ℕ × Submonoid.closure G → Uq k ζ (RootDatum.rootLattice C) :=
    fun p => E k ζ (RootDatum.rootLattice C) i ^ p.1 * p.2
  let d : ℕ × Submonoid.closure G → I →₀ ℤ := fun p => p.1 • Finsupp.single i 1 + μ p.2
  have hf : ∀ p, f p ∈ gradedPart k ζ (RootDatum.rootLattice C) (d p) := fun p => by
    have hEi := E_mem_gradedPart k ζ (RootDatum.rootLattice C) i
    rw [LatticeDatum.rootLattice_root] at hEi
    exact SetLike.mul_mem_graded (SetLike.pow_mem_graded p.1 hEi) (hμ p.2)
  have hall : x ∈ Submodule.span k (f '' Set.univ) := by
    have h1 := dckPos_le_span_pow_mul_strings hk i
      (show x ∈ dckPos k ζ C from monomialSpan_E_le_posPart ν hx)
    refine (Submodule.span_le.mpr ?_) h1
    rintro _ ⟨m, s, hs, rfl⟩
    rw [dckStrings, ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hs
    have h2 := Submodule.mem_map_of_mem
      (f := LinearMap.mulLeft k (E k ζ (RootDatum.rootLattice C) i ^ m)) hs
    rw [Submodule.map_span] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨(m, ⟨t, ht⟩), trivial, rfl⟩
  have hxg : x ∈ gradedPart k ζ (RootDatum.rootLattice C) ν := by
    refine (Submodule.span_le.mpr ?_) hx
    rintro _ ⟨l, hl, rfl⟩
    exact hl ▸ prod_E_mem_gradedPart _ _ l
  obtain ⟨c, hc, hxc⟩ := (Finsupp.mem_span_image_iff_linearCombination k).mp
    (mem_span_image_of_mem_gradedPart f d hf _ hall hxg)
  let xs : ℕ → Uq k ζ (RootDatum.rootLattice C) :=
    fun m => ∑ p ∈ c.support.filter (fun p => p.1 = m), c p • (p.2 : Uq k ζ _)
  set N := (c.support.image Prod.fst).sup id + 1 with hN
  have hxs : x = ∑ m ∈ Finset.range N, E k ζ (RootDatum.rootLattice C) i ^ m * xs m := by
    rw [← hxc, Finsupp.linearCombination_apply, Finsupp.sum,
      ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.range N) (fun p hp => by
        rw [Finset.mem_range, hN, Nat.lt_succ_iff]
        exact Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hp))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_filter] at hp
    rw [mul_smul_comm, ← hp.2]
  have hstr : ∀ m, xs m ∈ dckStrings k ζ C i := fun m => sum_mem fun p _ =>
    Subalgebra.smul_mem _ ((Submonoid.closure_le (S := (dckStrings k ζ C i).toSubmonoid)).mpr
      Algebra.subset_adjoin p.2.2) _
  have hdeg : ∀ p ∈ c.support, μ p.2 = ν - p.1 • Finsupp.single i 1 := fun p hp => by
    rw [← (hc hp).2]
    simp [d]
  have hxsm : ∀ m, xs m ∈ monomialSpan k ζ C (E k ζ (RootDatum.rootLattice C))
      (ν - m • Finsupp.single i 1) := fun m => by
    refine mem_monomialSpan_E_of_mem_posPart
      (mem_posPart_of_mem_dckPos (dckStrings_le_dckPos hk i (hstr m))) ?_
    refine Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ ?_
    rw [Finset.mem_filter] at hp
    rw [← hp.2, ← hdeg p hp.1]
    exact hμ p.2
  have hzero := specHom_eq_zero_of_sum_E_pow_mul hC hζ i N xs hstr (by rw [← hxs, h0])
  have hlow : ∀ m, m ∈ Finset.range N → m ≠ 0 → Ψ (xs m) = 0 := fun m hm hm0 => by
    refine ih _ ?_ _ hΨ (hxsm m) (hzero m (Finset.mem_range.mp hm)) rfl
    rw [map_sub, map_nsmul, hsingle, nsmul_eq_mul, mul_one]
    omega
  have hx0 : Ψ x = Ψ (xs 0) := by
    rw [hxs, map_sum, Finset.sum_eq_single 0
      (fun m hm hm0 => by rw [map_mul, hlow m hm hm0, mul_zero])
      (fun h => absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h), pow_zero, one_mul]
  let z := ∑ p ∈ c.support.filter (fun p => p.1 = 0), c p • y p.2
  have hTz : T z = (specHom hζ).prod Ψ (xs 0) := by
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [map_smul, map_smul, hTy]
  have hzm : z ∈ monomialSpan k ζ C (E k ζ (RootDatum.rootLattice C))
      (C.rootLatticeReflection i ν) := by
    refine Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ ?_
    rw [Finset.mem_filter] at hp
    have := hy p.2
    rwa [hdeg p hp.1, hp.2, zero_smul, sub_zero] at this
  have hψz : specHom hζ z = 0 := (braidSpec hC hζ i).injective
    ((congrArg Prod.fst hTz).trans ((hzero 0 (Nat.succ_pos _)).trans (map_zero _).symm))
  refine hx0.trans ((congrArg Prod.snd hTz).symm.trans (ih _ ?_ _ hΨ' hzm hψz rfl))
  rw [CartanDatum.rootLatticeReflection_apply, map_sub, hsingle]
  omega

/-- **The maps of the family kill the kernel** in `U⁺`. -/
theorem map_eq_zero_of_specHom_eq_zero_of_mem_posPart
    {Ψ : Uq k ζ (RootDatum.rootLattice C) →ₐ[k] A} (hΨ : P Ψ)
    {x : Uq k ζ (RootDatum.rootLattice C)} (hx : x ∈ posPart k ζ (RootDatum.rootLattice C))
    (h0 : specHom hζ x = 0) : Ψ x = 0 := by
  rw [← sum_coeff_degreeHom k ζ (RootDatum.rootLattice C) x, map_finsuppSum]
  refine Finset.sum_eq_zero fun ν _ => ?_
  exact map_eq_zero_of_specHom_eq_zero_of_mem_monomialSpan hC hζ hP ν hΨ
    (degreeProj_mem_monomialSpan ν hx) (specHom_degreeProj_eq_zero hζ hx h0 ν)

/-- **The maps of the family kill the kernel**, if the Chevalley involution preserves it. -/
theorem map_eq_zero_of_specHom_eq_zero
    (hPω : ∀ Ψ, P Ψ → P (Ψ.comp (chevalleyHom k ζ (RootDatum.rootLattice C))))
    {Ψ : Uq k ζ (RootDatum.rootLattice C) →ₐ[k] A} (hΨ : P Ψ)
    {x : Uq k ζ (RootDatum.rootLattice C)} (h0 : specHom hζ x = 0) : Ψ x = 0 := by
  classical
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  have hS := isFormRing_regularAt hζ
  have hq := genericParameter_not_root (k := k)
  set ω := chevalleyHom k ζ (RootDatum.rootLattice C)
  set Up := posPart k ζ (RootDatum.rootLattice C)
  let M : (Fin w.length → ℕ) → dckLocalForm k C ζ := fun b =>
    ⟨OrderedMonomial.monoInc (E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))
      (braidHomFamily hC hq) w b, Subalgebra.mem_restrictScalars k |>.mpr (dckPos_le_dckForm (by
        rw [← Subalgebra.mem_toSubmodule, ← span_monoInc_eq_dckPos hS hC hq hw]
        exact Submodule.subset_span ⟨b, rfl⟩))⟩
  have himg : ∀ X : dckLocalForm k C ζ,
      (X : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) ∈
        dckPos (regularAt k (ζ : k)) (genericParameter k) C →
      dckLocalMk k C ζ X ∈ Submodule.span k (Set.range fun b => dckLocalMk k C ζ (M b)) := by
    intro X hX
    have hXs := (SetLike.ext_iff.mp (span_monoInc_eq_dckPos hS hC hq hw) _).mpr hX
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hXs
    have e : X = ∑ b ∈ c.support, localSMul (c b) (M b) := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum, ← hc]
      exact Finset.sum_congr rfl fun b _ => by
        rw [coe_localSMul]; exact (IsScalarTower.algebraMap_smul (RatFunc k) _ _).symm
    rw [e, map_sum]
    exact Submodule.sum_mem _ fun b _ => by
      rw [dckLocalMk_localSMul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  have hex : ∀ b, ∃ y ∈ Up, specHom hζ y = dckLocalMk k C ζ (M b) := by
    intro b
    suffices H : ∀ (Z : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)),
        Z ∈ dckPos (regularAt k (ζ : k)) (genericParameter k) C → ∀ h : Z ∈ dckLocalForm k C ζ,
          ∃ y ∈ Up, specHom hζ y = dckLocalMk k C ζ ⟨Z, h⟩ from
      H _ (by
        rw [← Subalgebra.mem_toSubmodule, ← span_monoInc_eq_dckPos hS hC hq hw]
        exact Submodule.subset_span ⟨b, rfl⟩) (M b).2
    intro Z hZ
    induction hZ using Algebra.adjoin_induction with
    | mem Z hZ =>
      obtain ⟨j, rfl⟩ := hZ
      exact fun h => ⟨_, Algebra.subset_adjoin ⟨j, rfl⟩,
        (specHom_E hζ j).trans (dckLocalMk_localE j).symm⟩
    | algebraMap r =>
      intro h
      refine ⟨algebraMap k _ (evalAt k (ζ : k) r), Up.algebraMap_mem _, ?_⟩
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, ← map_one (dckLocalMk k C ζ),
        ← dckLocalMk_localSMul]
      refine congrArg _ (Subtype.ext ?_)
      rw [coe_localSMul, OneMemClass.coe_one, ← Algebra.algebraMap_eq_smul_one]
      rfl
    | add Y Z hY hZ ihY ihZ =>
      intro h
      obtain ⟨y, hy, ey⟩ := ihY (Subalgebra.mem_restrictScalars k |>.mpr (dckPos_le_dckForm hY))
      obtain ⟨z, hz, ez⟩ := ihZ (Subalgebra.mem_restrictScalars k |>.mpr (dckPos_le_dckForm hZ))
      exact ⟨y + z, add_mem hy hz, by rw [map_add, ey, ez, ← map_add]; rfl⟩
    | mul Y Z hY hZ ihY ihZ =>
      intro h
      obtain ⟨y, hy, ey⟩ := ihY (Subalgebra.mem_restrictScalars k |>.mpr (dckPos_le_dckForm hY))
      obtain ⟨z, hz, ez⟩ := ihZ (Subalgebra.mem_restrictScalars k |>.mpr (dckPos_le_dckForm hZ))
      exact ⟨y * z, mul_mem hy hz, by rw [map_mul, ey, ez, ← map_mul]; rfl⟩
  choose Q hQ hQM using hex
  -- the values of a map of the family on `U⁺` are combinations of those on the monomials
  have hpos (Ψ) (hΨ : P Ψ) (x) (hx : x ∈ Up) : (specHom hζ).prod Ψ x ∈
      Submodule.span k (Set.range fun b => (specHom hζ).prod Ψ (Q b)) := by
    have hx' : specHom hζ x ∈ Submodule.span k (Set.range fun b => dckLocalMk k C ζ (M b)) := by
      rw [← sum_coeff_degreeHom k ζ (RootDatum.rootLattice C) x, map_finsuppSum]
      refine Submodule.sum_mem _ fun ν _ => ?_
      obtain ⟨X, hX, -, hX'⟩ := exists_lift_of_mem_monomialSpan hζ
        (degreeProj_mem_monomialSpan ν hx)
      exact (congrArg (· ∈ _) hX').mp (himg X hX)
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx'
    have h1 : specHom hζ (x - c.sum fun b a => a • Q b) = 0 := by
      rw [map_sub, map_finsuppSum]
      simp only [map_smul, hQM]
      rw [hc, sub_self]
    have h2 := map_eq_zero_of_specHom_eq_zero_of_mem_posPart hC hζ hP hΨ
      (sub_mem hx (sum_mem fun b _ => Subalgebra.smul_mem _ (hQ b) _)) h1
    rw [show (specHom hζ).prod Ψ x = (specHom hζ).prod Ψ (c.sum fun b a => a • Q b) from
      sub_eq_zero.1 ((map_sub _ _ _).symm.trans (Prod.ext h1 h2)), map_finsuppSum]
    simp only [map_smul]
    exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  set θ := (specHom hζ).prod Ψ with hθ
  have hneg : ∀ u ∈ Algebra.adjoin k (Set.range (F k ζ (RootDatum.rootLattice C))),
      θ u ∈ Submodule.span k (Set.range fun a => θ (ω (Q a))) := by
    intro u hu
    have h1 : Algebra.adjoin k (Set.range (F k ζ (RootDatum.rootLattice C))) ≤ Up.map ω :=
      Algebra.adjoin_le (by
        rintro _ ⟨j, rfl⟩
        exact ⟨_, Algebra.subset_adjoin ⟨j, rfl⟩, chevalleyHom_E j⟩)
    obtain ⟨v, hv, rfl⟩ := h1 hu
    let D := (dckDescend _ (chevalleyHom_mem_dckLocalForm (k := k) (C := C) (ζ := ζ))).toLinearMap
    have h2 (x) : θ (ω x) = D.prodMap LinearMap.id ((specHom hζ).prod (Ψ.comp ω) x) :=
      Prod.ext (specHom_chevalleyHom hζ x) rfl
    have h3 := Submodule.mem_map_of_mem (f := D.prodMap LinearMap.id) (hpos _ (hPω Ψ hΨ) v hv)
    rw [Submodule.map_span, ← Set.range_comp] at h3
    change θ (ω v) ∈ _
    simp only [h2]
    exact h3
  have hcar : ∀ u ∈ Algebra.adjoin k (Set.range (K k ζ (RootDatum.rootLattice C))),
      θ u ∈ Submodule.span k (Set.range fun μ => θ (K k ζ (RootDatum.rootLattice C) μ)) := by
    intro u hu
    have h1 := Submodule.mem_map_of_mem (f := θ.toLinearMap)
      ((SetLike.ext_iff.mp (span_K_eq_dckCartan (S := k) (q := ζ) (C := C)) u).mpr hu)
    rwa [Submodule.map_span, ← Set.range_comp] at h1
  let g : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ) →
      Uq k ζ (RootDatum.rootLattice C) :=
    fun p => ω (Q p.1) * K k ζ (RootDatum.rootLattice C) p.2.1 * Q p.2.2
  obtain ⟨φ, hφ⟩ := exists_triangular_equiv k ζ (RootDatum.rootLattice C)
  have hg (x) : θ x ∈ Submodule.span k (Set.range fun p => θ (g p)) := by
    obtain ⟨t, rfl⟩ := φ.surjective x
    induction t using TensorProduct.induction_on with
    | zero => rw [φ.map_zero, map_zero]; exact zero_mem _
    | add a b ha hb => rw [φ.map_add, map_add]; exact add_mem ha hb
    | tmul uv c =>
      induction uv using TensorProduct.induction_on with
      | zero => rw [TensorProduct.zero_tmul, φ.map_zero, map_zero]; exact zero_mem _
      | add a b ha hb => rw [TensorProduct.add_tmul, φ.map_add, map_add]; exact add_mem ha hb
      | tmul a b =>
        rw [hφ, map_mul, map_mul]
        have h3 := Submodule.mul_mem_mul (Submodule.mul_mem_mul (hneg a a.2) (hcar b b.2))
          (hpos Ψ hΨ c c.2)
        rw [Submodule.span_mul_span, Submodule.span_mul_span] at h3
        refine Submodule.span_mono ?_ h3
        rintro _ ⟨_, ⟨_, ⟨a, rfl⟩, _, ⟨μ, rfl⟩, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
        exact ⟨(a, μ, b), by simp only [g, map_mul, hθ]⟩
  have hgM : ∀ p, specHom hζ (g p) = specMonomial hC hζ hw p := fun p => by
    rw [map_mul, map_mul, specHom_chevalleyHom, hQM, hQM, specHom_K, dckDescend_mk,
      ← dckLocalMk_localK, ← map_mul, ← map_mul]
    exact congrArg _ (Subtype.ext rfl)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hg x)
  have hli := linearIndependent_specMonomial hC hζ hw
  rw [linearIndependent_iff] at hli
  have hc0 : c = 0 := hli c (by
    rw [Finsupp.linearCombination_apply]
    simp only [← hgM]
    have h1 := congrArg (LinearMap.fst k _ A) hc
    rw [map_finsuppSum] at h1
    exact h1.trans h0)
  rw [hc0, Finsupp.sum_zero_index] at hc
  exact (congrArg Prod.snd hc).symm

end Family

variable (hT : ∀ i, ∃ T : Uq k ζ (RootDatum.rootLattice C) →ₐ[k] Uq k ζ (RootDatum.rootLattice C),
    ∀ j, T (E k ζ (RootDatum.rootLattice C) j) = braidE k ζ C i j)
include hT

/-- **`specHom` is injective on `U⁺`**, where the braid operators exist. -/
theorem specHom_injOn_posPart {x : Uq k ζ (RootDatum.rootLattice C)}
    (hx : x ∈ posPart k ζ (RootDatum.rootLattice C)) (h0 : specHom hζ x = 0) : x = 0 :=
  map_eq_zero_of_specHom_eq_zero_of_mem_posPart hC hζ (P := fun _ => True) (fun Ψ _ i =>
    (hT i).elim fun T h => ⟨Ψ.comp T, trivial, fun j => congrArg Ψ (h j)⟩) 
    (Ψ := AlgHom.id k _) trivial hx h0

/-- **The presented algebra is the specialised form**: `specHom` is bijective, where the braid
operators exist. -/
theorem specHom_bijective : Function.Bijective (specHom hζ) :=
  ⟨(injective_iff_map_eq_zero _).2 fun _ => map_eq_zero_of_specHom_eq_zero hC hζ
    (P := fun _ => True) (fun Ψ _ i => (hT i).elim fun T h => ⟨Ψ.comp T, trivial, fun j =>
      congrArg Ψ (h j)⟩)  (fun _ _ => trivial) (Ψ := AlgHom.id k _) trivial,
    specHom_surjective hζ⟩

end Uq

end QuantumGroup
