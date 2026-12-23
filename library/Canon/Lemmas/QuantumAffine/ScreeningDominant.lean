import Canon.Lemmas.QuantumAffine.MonomialWeight
import Canon.Lemmas.QuantumAffine.ScreeningOperator
import Canon.Lemmas.QuantumAffine.ScreeningTop
import Mathlib.Data.Int.Interval
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Highest monomials of elements killed by the screening operators

The weight of a monomial adds its exponents at each node. If the screening operator `S_i` kills an
element of `ℤ[Y^{±1}]`, a monomial of it with a negative exponent at node `i` has another one
above it by a product of factors `A_{i,c}`, hence of weight higher by a positive multiple of `α_i`.

## Main statements

* `QuantumGroup.QuantumAffine.exists_higher_monomial_aExponent`.
* `QuantumGroup.QuantumAffine.exists_higher_monomial`.
-/

open AddMonoidAlgebra

namespace QuantumAffine

variable {M : Type*} [AddCommGroup M]

/-- Every family on the integers has a primitive vanishing at zero. -/
theorem exists_primitive (A : ℤ → M) : ∃ F : ℤ → M, F 0 = 0 ∧ ∀ k, F (k + 1) = F k + A k := by
  refine ⟨fun k => match k with
    | .ofNat n => ∑ j ∈ Finset.range n, A j
    | .negSucc n => -∑ j ∈ Finset.range (n + 1), A (.negSucc j), Finset.sum_range_zero _, fun k => ?_⟩
  rcases k with n | n
  · exact Finset.sum_range_succ _ n
  · rcases n with - | n
    · simp
    · rw [show Int.negSucc (n + 1) + 1 = Int.negSucc n from rfl]
      simp only [Finset.sum_range_succ _ (n + 1)]
      abel

end QuantumAffine

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ) (i : I)

/-- The weight of `A_{i,a}` is the `i`th column of the Cartan matrix. -/
theorem monomialWeight_aExponent (a : ℂˣ) :
    monomialWeight (aExponent C q i a) = fun j => C.cartan j i := by
  rw [aExponent, rootExponent, map_sub, map_add, map_sum, monomialWeight_single,
    monomialWeight_single]
  funext j
  simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, map_sum, monomialWeight_single]
  rcases eq_or_ne j i with rfl | hj
  · rw [Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun k _ =>
      Pi.single_eq_of_ne (Finset.ne_of_mem_erase hl).symm _, Pi.single_eq_same, C.cartan_diag]
    ring
  · rw [Finset.sum_eq_single j (fun l _ hl => Finset.sum_eq_zero fun k _ =>
      Pi.single_eq_of_ne hl.symm _) (fun h => absurd (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) h)]
    have := C.cartan_nonpos j i hj
    simp [Pi.single_eq_same, Pi.single_eq_of_ne hj]
    omega

/-- A function on the symbols that respects the relations gives an additive map on the screening
module, semilinear for the change of coefficients. -/
theorem exists_semilinearMap {R : Type*} [CommRing R] (ι : QCharacterRing I →+* R) (g : ℂˣ → R)
    (hg : ∀ x, g (x * qPow C q i ^ 2) =
      ι (single (aExponent C q i (x * qPow C q i)) 1) * g x) :
    ∃ Ψ : ScreeningModule C q i →+ R, ∀ (r : QCharacterRing I) (x : ℂˣ),
      Ψ (r • Submodule.Quotient.mk (Finsupp.single x 1)) = ι r * g x := by
  let Ψ₀ : (ℂˣ →₀ QCharacterRing I) →+ R :=
    Finsupp.liftAddHom fun x => (AddMonoidHom.mulRight (g x)).comp ι.toAddMonoidHom
  have hsingle : ∀ x f, Ψ₀ (Finsupp.single x f) = ι f * g x := fun x f => by
    simp [Ψ₀]
  have hsmul : ∀ r v, Ψ₀ (r • v) = ι r * Ψ₀ v := fun r v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp only [smul_add, map_add, hv, hw, mul_add]
    | single x f => rw [Finsupp.smul_single, hsingle, hsingle, smul_eq_mul, map_mul, mul_assoc]
  have hker : (screeningRelations C q i).toAddSubgroup ≤ Ψ₀.ker := fun v hv => by
    rw [AddMonoidHom.mem_ker]
    induction hv using Submodule.span_induction with
    | zero => exact map_zero _
    | add v w _ _ hv hw => rw [map_add, hv, hw, add_zero]
    | smul r v _ hv => rw [hsmul, hv, mul_zero]
    | mem v hv =>
      obtain ⟨x, rfl⟩ := hv
      rw [map_sub, hsingle, hsingle, map_one, one_mul, hg, sub_self]
  refine ⟨QuotientAddGroup.lift (screeningRelations C q i).toAddSubgroup Ψ₀ hker, fun r x => ?_⟩
  rw [← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact hsingle x r

/-- A monomial with a negative exponent at node `i` of an element killed by `S_i` has a monomial
above it by a product of factors `A_{i,c}`. -/
theorem exists_higher_monomial_aExponent (hq : ¬ IsOfFinOrder q) {P : QCharacterRing I}
    (hP : screeningOperator C q i P = 0) {m : I × ℂˣ →₀ ℤ} (hm : P.coeff m ≠ 0) {a : ℂˣ}
    (hneg : m (i, a) < 0) :
    ∃ m', P.coeff m' ≠ 0 ∧
      m' - m ∈ AddSubsemigroup.closure (Set.range (aExponent C q i)) := by
  classical
  set r := qPow C q i with hr
  have hinj : Function.Injective fun k : ℤ => r ^ (2 * k) := fun k l h => by
    have : ¬ IsOfFinOrder r := fun h => hq (h.of_pow (C.d_pos i).ne')
    have := injective_zpow_iff_not_isOfFinOrder.2 this h
    omega
  -- a window of the orbit through `a` with all points of `P`
  have hfin : {k : ℤ | (i, a * r ^ (2 * k)) ∈ P.coeff.support.biUnion Finsupp.support}.Finite :=
    Set.Finite.preimage (f := fun k : ℤ => (i, a * r ^ (2 * k)))
      (fun k _ l _ h => hinj (mul_left_cancel (congrArg Prod.snd h))) (Finset.finite_toSet _)
  set B := hfin.toFinset.sup Int.natAbs with hB
  set x : ℤ → ℂˣ := fun k => a * r ^ (2 * (k - B)) with hx
  have hxinj : Function.Injective x := fun k l h => by
    have := hinj (mul_left_cancel h)
    omega
  have hxsucc : ∀ k, x (k + 1) = x k * r ^ 2 := fun k => by
    simp only [hx]
    rw [mul_assoc, ← zpow_natCast r 2, ← zpow_add]
    congr 2
    push_cast
    ring
  obtain ⟨F, hF0, hFsucc⟩ := exists_primitive fun k => aExponent C q i (x k * r)
  set π : ℕ → (I × ℂˣ →₀ ℤ) →+ ℤ := fun k => Finsupp.applyAddHom (i, x k) with hπ
  set y : ℕ → (I × ℂˣ →₀ ℤ) := fun k => Finsupp.single (i, x k) 1 with hy
  set A : ℕ → (I × ℂˣ →₀ ℤ) := fun k => aExponent C q i (x k * r) - y k - y (k + 1) with hA
  have hxy : ∀ k : ℕ, x ((k + 1 : ℕ) : ℤ) = x k * r ^ 2 := fun k => by
    rw [Nat.cast_add, Nat.cast_one, hxsucc]
  have hexp : ∀ k : ℕ, screeningExponent y A k = F k := fun k => by
    induction k with
    | zero => exact hF0.symm
    | succ k ih =>
      rw [screeningExponent, ih, Nat.cast_add, Nat.cast_one, hFsucc]
      simp only [hA]
      abel
  have hπy : ∀ k ≤ 2 * B, ∀ l ≤ 2 * B, π k (y l) = if k = l then 1 else 0 := fun k _ l _ => by
    simp only [hπ, hy, Finsupp.applyAddHom_apply, Finsupp.single_apply, Prod.mk.injEq, true_and]
    by_cases h : k = l
    · simp [h]
    · rw [if_neg h, if_neg fun he => h (Int.ofNat_inj.1 (hxinj he)).symm]
  have hπA : ∀ k ≤ 2 * B, ∀ l < 2 * B, π k (A l) = 0 := fun k _ l _ => by
    have h : nodeExponent i (aExponent C q i (x l * r)) =
        (Finsupp.single ((), x (l + 1 : ℕ)) 1 + Finsupp.single ((), x l) 1 : Unit × ℂˣ →₀ ℤ) := by
      rw [aExponent, nodeExponent_rootExponent, rootExponent,
        show (Finset.univ : Finset Unit).erase () = ∅ from rfl, Finset.sum_empty, sub_zero, hxy,
        pow_one, ← show qPow C q i = q ^ C.d i from rfl, ← hr, mul_inv_cancel_right, mul_assoc,
        ← pow_two, add_comm]
    have h' := DFunLike.congr_fun h ((), x k)
    rw [nodeExponent_apply] at h'
    simp only [hπ, hA, hy, Finsupp.applyAddHom_apply, Finsupp.sub_apply, h', Finsupp.add_apply,
      Finsupp.single_apply, Prod.mk.injEq, true_and]
    ring
  have hwt : ∀ k < 2 * B, monomialWeight (y k + y (k + 1) + A k) = fun l => C.cartan l i :=
    fun k _ => by
      rw [hA, show y k + y (k + 1) + (aExponent C q i (x k * r) - y k - y (k + 1)) =
        aExponent C q i (x k * r) by abel, monomialWeight_aExponent]
  have hα : ∀ n : ℤ, (n • fun l => C.cartan l i) = 0 → n = 0 := fun n h => by
    have := congrFun h i
    simp [C.cartan_diag] at this
    exact this
  -- the component of the screening operator on the orbit
  let ι : QCharacterRing I →+* AddMonoidAlgebra ℚ (I × ℂˣ →₀ ℤ) :=
    mapRingHom _ (Int.castRingHom ℚ)
  have hι : ∀ (u : I × ℂˣ →₀ ℤ) (c : ℤ), ι (single u c) = single u (c : ℚ) := fun u c => by
    simp [ι]
  let g : ℂˣ → AddMonoidAlgebra ℚ (I × ℂˣ →₀ ℤ) := fun z =>
    if h : ∃ k, x k = z then single (F h.choose) 1 else 0
  have hgk : ∀ k, g (x k) = single (F k) 1 := fun k => by
    have h : ∃ l, x l = x k := ⟨k, rfl⟩
    simp only [g, dif_pos h, hxinj h.choose_spec]
  obtain ⟨Ψ, hΨ⟩ := exists_semilinearMap C q i ι g fun z => by
    by_cases h : ∃ k, x k = z
    · obtain ⟨k, rfl⟩ := h
      rw [← hr, ← hxsucc, hgk, hgk, hFsucc, hι, single_mul_single, Int.cast_one, one_mul, add_comm]
    · have h' : ¬ ∃ k, x k = z * r ^ 2 := fun ⟨k, hk⟩ =>
        h ⟨k - 1, mul_right_cancel ((hxsucc (k - 1)).symm.trans (by rw [sub_add_cancel, hk]))⟩
      simp only [g, ← hr, dif_neg h, dif_neg h', mul_zero]
  have hmon : ∀ u ∈ P.coeff.support, ∀ c : ℤ,
      Ψ (screeningOperator C q i (single u c)) =
        logDerivation (screeningLog π y A (2 * B)) (ι (single u c)) := by
    intro u hu c
    have hsum : Ψ ((single u c : QCharacterRing I) • screeningSum C q i (nodeExponent i u)) =
        ι (single u c) * (nodeExponent i u).sum fun z n => n • g z.2 := by
      rw [screeningSum, Finsupp.liftAddHom_apply, Finsupp.sum, Finset.smul_sum, map_sum,
        Finsupp.sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by
        rw [zmultiplesHom_apply, smul_comm, map_zsmul, hΨ, mul_smul_comm]
    rw [screeningOperator_single, ← smul_assoc, smul_single, smul_eq_mul, mul_one, hsum, hι,
      logDerivation_single, screeningLog_apply]
    congr 1
    set S := (Finset.range (2 * B + 1)).image fun k : ℕ => ((), x k)
    rw [Finsupp.sum]
    have h1 : ∀ z ∈ (nodeExponent i u).support, z ∉ S → g z.2 = 0 := by
      intro z hz hzS
      by_contra hne
      obtain ⟨⟨⟩, z⟩ := z
      have h : ∃ k, x k = z := by
        by_contra h
        exact hne (dif_neg h)
      obtain ⟨k, rfl⟩ := h
      have hk : k - B ∈ hfin.toFinset := by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_biUnion]
        exact ⟨u, hu, Finsupp.mem_support_iff.2
          (show u (i, x k) ≠ 0 from
            (nodeExponent_apply i u (x k)).symm.trans_ne (Finsupp.mem_support_iff.1 hz))⟩
      have := Finset.le_sup (f := Int.natAbs) hk
      rw [← hB] at this
      exact hzS (Finset.mem_image.2 ⟨k.toNat, Finset.mem_range.2 (by omega),
        by rw [Int.toNat_of_nonneg (by omega)]⟩)
    calc ∑ z ∈ (nodeExponent i u).support, nodeExponent i u z • g z.2
        = ∑ z ∈ (nodeExponent i u).support ∪ S, nodeExponent i u z • g z.2 :=
          Finset.sum_subset Finset.subset_union_left fun z _ hz => by
            rw [Finsupp.notMem_support_iff.1 hz, zero_smul]
      _ = ∑ z ∈ S, nodeExponent i u z • g z.2 :=
          (Finset.sum_subset Finset.subset_union_right fun z hz hzS => by
            by_cases h0 : z ∈ (nodeExponent i u).support
            · rw [h1 z h0 hzS, smul_zero]
            · rw [Finsupp.notMem_support_iff.1 h0, zero_smul]).symm
      _ = _ := by
          rw [Finset.sum_image fun k _ l _ h => Int.ofNat_inj.1 (hxinj (congrArg Prod.snd h))]
          exact Finset.sum_congr rfl fun k _ => by
            rw [nodeExponent_apply, hgk, hexp, smul_single, zsmul_one]
            rfl
  have hlog : logDerivation (screeningLog π y A (2 * B)) (ι P) = 0 := by
    have h := congrArg Ψ hP
    rw [← sum_coeff_single P, map_finsuppSum, map_zero, map_finsuppSum] at h
    rw [← sum_coeff_single P, map_finsuppSum, map_finsuppSum, ← h]
    exact Finset.sum_congr rfl fun u hu => (hmon u hu _).symm
  have hcoeff : ∀ u, (ι P).coeff u = (P.coeff u : ℚ) := fun u => by simp [ι]
  obtain ⟨m', hm', hj⟩ := exists_higher_of_screening π y A hπy hπA monomialWeight
    (fun l => C.cartan l i) hα hwt hlog (q := m) (by rw [hcoeff]; exact_mod_cast hm)
    ⟨B, by omega, by simpa [hπ, hx] using hneg⟩
  refine ⟨m', fun h => hm' (by rw [hcoeff, h, Int.cast_zero]),
    AddSubsemigroup.closure_mono ?_ hj⟩
  rintro _ ⟨k, -, rfl⟩
  exact ⟨x k * r, by simp only [hA]; abel⟩

/-- A monomial with a negative exponent at node `i` of an element killed by `S_i` has a monomial
of higher weight in the direction `α_i`. -/
theorem exists_higher_monomial (hq : ¬ IsOfFinOrder q) {P : QCharacterRing I}
    (hP : screeningOperator C q i P = 0) {m : I × ℂˣ →₀ ℤ} (hm : P.coeff m ≠ 0) {a : ℂˣ}
    (hneg : m (i, a) < 0) :
    ∃ m', P.coeff m' ≠ 0 ∧ ∃ j : ℕ, 0 < j ∧
      monomialWeight m + (j • fun l => C.cartan l i) = monomialWeight m' := by
  obtain ⟨m', hm', h⟩ := exists_higher_monomial_aExponent C q i hq hP hm hneg
  have hw : ∀ x ∈ AddSubsemigroup.closure (Set.range (aExponent C q i)),
      ∃ j : ℕ, 0 < j ∧ monomialWeight x = j • fun l => C.cartan l i := fun x hx => by
    induction hx using AddSubsemigroup.closure_induction with
    | mem x hx =>
      obtain ⟨c, rfl⟩ := hx
      exact ⟨1, Nat.one_pos, by rw [one_nsmul, monomialWeight_aExponent]⟩
    | add x x' _ _ hx hx' =>
      obtain ⟨k, hk, hwk⟩ := hx
      obtain ⟨l, -, hwl⟩ := hx'
      exact ⟨k + l, by omega, by rw [map_add, hwk, hwl, add_nsmul]⟩
  obtain ⟨j, hj, hwj⟩ := hw _ h
  exact ⟨m', hm', j, hj, by rw [← hwj, map_sub, add_sub_cancel]⟩

end QuantumGroup.QuantumAffine
