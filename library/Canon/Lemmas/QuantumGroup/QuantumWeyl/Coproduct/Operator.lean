/-
The operators of the quantum Weyl group element `w_i` on weight modules.
-/
import Canon.Lemmas.QuantumGroup.QuantumWeyl.Coproduct.StringOperator
import Canon.Lemmas.QuantumGroup.QuantumWeyl.WeightModule
import Canon.QuantumGroup.QuantumWeylGroup
import Canon.Lemmas.QuantumGroup.HighestWeight.WeightsSimple

/-!
# Existence and uniqueness of the operator of `w_i`

On a finite-dimensional module over `U_q(𝔤)` at `q = s ^ 4`, the sum of its weight spaces and
with `s` not a root of unity, there is exactly one operator with the values of `w_i` on the
strings of the index `i`, and it is a string reversal of the quantum `sl₂` of `i` at
`r = s ^ d i`.

* `QuantumGroup.Uq.exists_isStringReversal`: existence, from Lusztig's sum.
* `QuantumGroup.Uq.isStringReversal_iff`: the values on the strings of weight vectors say the same.
* `QuantumGroup.Uq.existsUnique_isKirillovReshetikhinOperator`: the element `w_i` of the completion.
-/

namespace QuantumGroup

namespace Uq

open Crystal (IsSl2 IsStringReversal)

variable {I : Type*} {C : CartanDatum I} {K : Type*} [Field K] {s : Kˣ}
variable {M : Type*} [AddCommGroup M] [Module K M]
  [Module (Uq K (s ^ 4) (RootDatum.rootLattice C)) M]
  [IsScalarTower K (Uq K (s ^ 4) (RootDatum.rootLattice C)) M]

/-- A weight of the root lattice datum whose values at the simple roots are divisible by the
symmetrizers is given by integral coordinates. -/
theorem eq_weight_div_of_dvd {wt : (I →₀ ℤ) →+ ℤ}
    (h : ∀ j, (C.d j : ℤ) ∣ wt ((RootDatum.rootLattice C).root j)) :
    wt = C.weight fun j => wt ((RootDatum.rootLattice C).root j) / (C.d j : ℤ) := by
  refine Finsupp.addHom_ext fun j z => ?_
  rw [CartanDatum.weight, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply,
    Int.mul_ediv_cancel' (h j)]
  rw [← map_zsmul]
  exact congrArg wt (Finsupp.smul_single_one j z).symm

/-- The value of the weight with coordinates `x` at the `i`-th simple root. -/
theorem weight_rootLattice_root (x : I → ℤ) (i : I) :
    C.weight x ((RootDatum.rootLattice C).root i) = (C.d i : ℤ) * x i := by
  rw [CartanDatum.weight]
  show (Finsupp.liftAddHom _ : (I →₀ ℤ) →+ ℤ) (Finsupp.single i 1) = _
  rw [Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul]

/-- The parameter of the index `i`: `(s ^ d i) ^ 4 = (s ^ 4) ^ d i`. -/
theorem pow_symmetrizer_pow_four (s : Kˣ) (d : ℕ) : (s ^ d) ^ 4 = (s ^ 4) ^ d :=
  pow_right_comm s d 4

/-- `q_i^a (q_i^(1/4))^(n²) = r^(4 a + n²)` for `r = s^(d i)`: the scalar of `w_i` on a string. -/
theorem pow_string_scalar (s : Kˣ) (d a n : ℕ) :
    ((s ^ 4) ^ d) ^ a * (s ^ d) ^ n ^ 2 = (s ^ d) ^ (4 * a + n ^ 2) := by
  rw [← pow_symmetrizer_pow_four, ← pow_mul, ← pow_add]

/-- A divided power of an element of the quantum group acts as the divided power of its
endomorphism. -/
theorem dividedPowerInt_toEnd_apply (v : Kˣ) (a : ℕ) (u : Uq K (s ^ 4) (RootDatum.rootLattice C))
    (x : M) :
    Crystal.dividedPowerInt v (toEnd (s ^ 4) (RootDatum.rootLattice C) M u) a x =
      dividedPowerB v u a • x := by
  rw [dividedPower_smul_eq, dividedPower_eq_inv_smul, Crystal.dividedPowerInt_natCast]

variable [FiniteDimensional K M] (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1)
  (hsup : ⨆ wt, weightSpace (s ^ 4) (RootDatum.rootLattice C) M wt = ⊤) (i : I)

include hs

/-- The value of a nonzero weight at every simple root is divisible by its symmetrizer. -/
theorem dvd_weight_root_of_finiteDimensional {wt : (I →₀ ℤ) →+ ℤ} {x : M}
    (hx : x ∈ weightSpace (s ^ 4) (RootDatum.rootLattice C) M wt) (hx0 : x ≠ 0) (j : I) :
    (C.d j : ℤ) ∣ wt ((RootDatum.rootLattice C).root j) :=
  dvd_weight_root (zpow_ne_one_of_pow_ne_one hs) j
    (exists_E_pow_smul_eq_zero_of_finiteDimensional hs j)
    (exists_F_pow_smul_eq_zero_of_finiteDimensional hs j) hx hx0

include hsup

/-- The quantum `sl₂` of the index `i` at `(s ^ d i) ^ 4`. -/
theorem isSl2_pow_four :
    IsSl2 ((s ^ C.d i) ^ 4)
      (toEnd (s ^ 4) (RootDatum.rootLattice C) M (E K (s ^ 4) (RootDatum.rootLattice C) i))
      (toEnd (s ^ 4) (RootDatum.rootLattice C) M (F K (s ^ 4) (RootDatum.rootLattice C) i))
      (toEnd (s ^ 4) (RootDatum.rootLattice C) M
        (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i))) := by
  rw [pow_symmetrizer_pow_four]
  exact isSl2_of_iSup_weightSpace hs hsup i
    (exists_E_pow_smul_eq_zero_of_finiteDimensional hs i)
    (exists_F_pow_smul_eq_zero_of_finiteDimensional hs i)

/-- There is a string reversal for the quantum `sl₂` of the index `i`: Lusztig's sum at `q_i`,
corrected on the vectors of weight `m` by `(-1)^m s^(d i (m² - 4 m))`. -/
theorem exists_isStringReversal : ∃ W : Module.End K M,
    IsStringReversal (s ^ C.d i)
      (toEnd (s ^ 4) (RootDatum.rootLattice C) M (E K (s ^ 4) (RootDatum.rootLattice C) i))
      (toEnd (s ^ 4) (RootDatum.rootLattice C) M (F K (s ^ 4) (RootDatum.rootLattice C) i))
      (toEnd (s ^ 4) (RootDatum.rootLattice C) M
        (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i))) W := by
  set r := s ^ C.d i with hr
  have hE := exists_E_pow_smul_eq_zero_of_finiteDimensional (C := C) (M := M) hs i
  have hF := exists_F_pow_smul_eq_zero_of_finiteDimensional (C := C) (M := M) hs i
  let v : Kˣ := (s ^ 4) ^ C.d i
  let ψ : ℤ → M →ₗ[K] M := fun m => ((-1 : K) ^ m * ((r ^ (m ^ 2 - 4 * m) : Kˣ) : K)) •
    (isLinearMap_braidSum v v (exists_toEnd_pow_apply_eq_zero hE)
      (exists_toEnd_pow_apply_eq_zero hF) m).mk' _
  refine ⟨weightwise (s ^ 4) (RootDatum.rootLattice C) M fun wt => ψ (wt ((RootDatum.rootLattice C).root i) / (C.d i : ℤ)),
    fun n a u ha hu hTu => ?_⟩
  rw [pow_symmetrizer_pow_four] at hTu ⊢
  have hK : Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) • u = (((v ^ (n : ℤ)) : Kˣ) : K) • u := by
    rwa [toEnd_apply] at hTu
  have hEu : toEnd (s ^ 4) (RootDatum.rootLattice C) M (E K (s ^ 4) (RootDatum.rootLattice C) i) u = 0 := hu
  have hKu : toEnd (s ^ 4) (RootDatum.rootLattice C) M (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)) u = ((v : Kˣ) : K) ^ (n : ℤ) • u := by
    rw [toEnd_apply, hK, Units.val_zpow_eq_zpow_val]
  have hw := weightwise_apply_of_K_root_smul hs hsup i ψ
    (K_root_smul_dividedPower_F_smul (M := M) i hK a)
  have h1 := braidSum_apply_dividedPower_apply_primitive (u := v)
    (pow_ne_one_of_not_root (C := C) hs i)
    (isQuantumSl2Triple (s ^ 4) (RootDatum.rootLattice C) M i).K_mul_K' (isQuantumSl2Triple (s ^ 4) (RootDatum.rootLattice C) M i).K'_mul_K
    (toEnd_K_root_mul_E (s ^ 4) (RootDatum.rootLattice C) M i) (toEnd_K_root_mul_F (s ^ 4) (RootDatum.rootLattice C) M i)
    (toEnd_E_mul_F_sub (s ^ 4) (RootDatum.rootLattice C) M i) (fun _ _ => rfl) hKu hEu ha
  rw [dividedPowerInt_toEnd_apply, dividedPowerInt_toEnd_apply, hw]
  simp only [ψ, LinearMap.smul_apply, IsLinearMap.mk'_apply]
  rw [dividedPower_smul_eq, h1, ← dividedPower_smul_eq, smul_smul]
  congr 1
  have e : (r ^ (((n : ℤ) - 2 * a) ^ 2 - 4 * ((n : ℤ) - 2 * a)) : Kˣ) *
      v ^ ((n : ℤ) - 2 * a + a * ((n : ℤ) - a + 1)) = r ^ (4 * a + n ^ 2) := by
    simp only [v, hr, ← zpow_natCast s, ← zpow_mul, ← zpow_natCast, ← zpow_add]
    congr 1
    push_cast
    ring
  have e' := congrArg Units.val e
  rw [Units.val_mul] at e'
  have h2 : (-1 : K) ^ (2 * ((n : ℤ) - a)) = 1 := by
    rw [zpow_mul, zpow_ofNat, neg_one_sq, one_zpow]
  have hsgn : (-1 : K) ^ ((n : ℤ) - 2 * a) * (-1) ^ (n + a) = (-1) ^ a := by
    rw [← zpow_natCast (-1 : K) (n + a), ← zpow_natCast (-1 : K) a,
      ← zpow_add₀ (by norm_num : (-1 : K) ≠ 0),
      show (n : ℤ) - 2 * a + ((n + a : ℕ) : ℤ) = 2 * ((n : ℤ) - a) + (a : ℤ) by push_cast; ring,
      zpow_add₀ (by norm_num : (-1 : K) ≠ 0), h2, one_mul]
  rw [← e', ← hsgn]
  ring

/-- The values of `w_i` on the strings of weight vectors are those of a string reversal of the
quantum `sl₂` of `i`. -/
theorem isStringReversal_iff (W : Module.End K M) :
    (∀ x : I → ℤ, ∀ v ∈ weightSpace (s ^ 4) (RootDatum.rootLattice C) M (C.weight x),
      E K (s ^ 4) (RootDatum.rootLattice C) i • v = 0 →
        ∀ n : ℕ, x i = n → ∀ a : ℕ, a ≤ n →
          W (dividedPowerB ((s ^ 4) ^ C.d i) (F K (s ^ 4) (RootDatum.rootLattice C) i) a • v) =
            ((-1) ^ a * (((((s ^ 4) ^ C.d i) ^ a * (s ^ C.d i) ^ n ^ 2) : Kˣ) : K)) •
              dividedPowerB ((s ^ 4) ^ C.d i) (F K (s ^ 4) (RootDatum.rootLattice C) i) (n - a) •
                v) ↔
      IsStringReversal (s ^ C.d i)
        (toEnd (s ^ 4) (RootDatum.rootLattice C) M (E K (s ^ 4) (RootDatum.rootLattice C) i))
        (toEnd (s ^ 4) (RootDatum.rootLattice C) M (F K (s ^ 4) (RootDatum.rootLattice C) i))
        (toEnd (s ^ 4) (RootDatum.rootLattice C) M
          (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i))) W := by
  classical
  have hv := pow_ne_one_of_not_root (C := C) hs i
  constructor
  · intro hW n a u ha hu hTu
    rw [pow_symmetrizer_pow_four] at hTu ⊢
    rw [toEnd_apply] at hu hTu
    obtain ⟨f, hf, hfsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1
      (hsup ▸ Submodule.mem_top : u ∈ ⨆ wt, weightSpace (s ^ 4) (RootDatum.rootLattice C) M wt)
    have hind := iSupIndep_weightSpace (R := RootDatum.rootLattice C) (V := M) hs
    let π : ((I →₀ ℤ) →+ ℤ) → Module.End K M := fun μ =>
      weightwise (s ^ 4) (RootDatum.rootLattice C) M fun wt => if wt = μ then LinearMap.id else 0
    have hπ : ∀ μ {wt x}, x ∈ weightSpace (s ^ 4) (RootDatum.rootLattice C) M wt → π μ x = if wt = μ then x else 0 := by
      intro μ wt x hx
      rw [weightwise_apply_of_mem hind hsup _ hx]
      split_ifs <;> rfl
    have hπu : ∀ μ, π μ u = f μ := by
      intro μ
      rw [← hfsum, Finsupp.sum, map_sum, Finset.sum_eq_single μ (fun wt _ hne => by
        rw [hπ μ (hf wt), if_neg hne]) (fun hμ => by
        rw [Finsupp.notMem_support_iff.mp hμ, map_zero]), hπ μ (hf μ), if_pos rfl]
    have hEf : ∀ μ, E K (s ^ 4) (RootDatum.rootLattice C) i • f μ = 0 := by
      intro μ
      have h0 : π (μ + (RootDatum.rootLattice C).pairing i) (E K (s ^ 4) (RootDatum.rootLattice C) i • u) =
          E K (s ^ 4) (RootDatum.rootLattice C) i • π μ u := by
        refine Submodule.iSup_induction _
          (motive := fun x => π (μ + (RootDatum.rootLattice C).pairing i) (E K (s ^ 4) (RootDatum.rootLattice C) i • x) = E K (s ^ 4) (RootDatum.rootLattice C) i • π μ x)
          (hsup ▸ Submodule.mem_top : u ∈ _) (fun wt x hx => ?_) (by simp)
          (fun y z hy hz => by rw [smul_add, map_add, map_add, hy, hz, smul_add])
        rw [hπ _ (E_smul_mem_weightSpace hx i), hπ _ hx]
        simp only [add_left_inj]
        split_ifs
        · rfl
        · rw [smul_zero]
      rw [hu, map_zero, hπu] at h0
      exact h0.symm
    have hKf : ∀ μ, f μ ≠ 0 → μ ((RootDatum.rootLattice C).root i) = (C.d i : ℤ) * n := by
      intro μ hμ
      have h0 : π μ (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) • u) = Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) • π μ u := by
        refine Submodule.iSup_induction _
          (motive := fun x =>
            π μ (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) • x) = Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) • π μ x)
          (hsup ▸ Submodule.mem_top : u ∈ _) (fun wt x hx => ?_) (by simp)
          (fun y z hy hz => by rw [smul_add, map_add, map_add, hy, hz, smul_add])
        rw [hπ _ hx, hπ _ (K_smul_mem_weightSpace hx _)]
        split_ifs
        · rfl
        · rw [smul_zero]
      rw [hTu, map_smul, hπu, hf μ ((RootDatum.rootLattice C).root i)] at h0
      have h1 := smul_left_injective K hμ h0
      by_contra hne
      refine zpow_ne_one_of_pow_ne_one hs ((C.d i : ℤ) * n - μ ((RootDatum.rootLattice C).root i))
        (sub_ne_zero.mpr (Ne.symm hne)) ?_
      rw [zpow_sub, mul_inv_eq_one, zpow_mul, zpow_natCast (s ^ 4)]
      exact Units.ext h1
    rw [dividedPowerInt_toEnd_apply, dividedPowerInt_toEnd_apply, ← hfsum, Finsupp.sum,
      Finset.smul_sum, Finset.smul_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    have hμ0 : f μ ≠ 0 := Finsupp.mem_support_iff.mp hμ
    have hμx := eq_weight_div_of_dvd
      (fun j => dvd_weight_root_of_finiteDimensional hs (hf μ) hμ0 j)
    have hn : μ ((RootDatum.rootLattice C).root i) / (C.d i : ℤ) = n := by
      rw [hKf μ hμ0, Int.mul_ediv_cancel_left _ (by exact_mod_cast (C.d_pos i).ne')]
    rw [← pow_string_scalar s (C.d i) a n]
    refine hW (fun j => μ ((RootDatum.rootLattice C).root j) / (C.d j : ℤ)) (f μ) ?_ (hEf μ) n hn
      a ha
    rw [← hμx]
    exact hf μ
  · intro hW x v hv' hEv n hn a ha
    have hT : toEnd (s ^ 4) (RootDatum.rootLattice C) M (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)) v =
        ((((s ^ C.d i) ^ 4) ^ (n : ℤ) : Kˣ) : K) • v := by
      rw [toEnd_apply, hv' ((RootDatum.rootLattice C).root i), weight_rootLattice_root, hn, zpow_mul,
        pow_symmetrizer_pow_four, zpow_natCast (s ^ 4)]
    have h1 := hW n a v ha (by rw [toEnd_apply, hEv]) hT
    rw [pow_symmetrizer_pow_four, dividedPowerInt_toEnd_apply, dividedPowerInt_toEnd_apply,
      ← pow_string_scalar s (C.d i) a n] at h1
    exact h1

/-- Existence and uniqueness of a string reversal of the index `i`. -/
theorem existsUnique_isStringReversal : ∃! W : Module.End K M,
    IsStringReversal (s ^ C.d i)
      (toEnd (s ^ 4) (RootDatum.rootLattice C) M (E K (s ^ 4) (RootDatum.rootLattice C) i))
      (toEnd (s ^ 4) (RootDatum.rootLattice C) M (F K (s ^ 4) (RootDatum.rootLattice C) i))
      (toEnd (s ^ 4) (RootDatum.rootLattice C) M
        (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i))) W := by
  obtain ⟨W, hW⟩ := exists_isStringReversal hs hsup i
  exact ⟨W, hW, fun W' hW' => (isSl2_pow_four hs hsup i).ext_strings fun n a u ha hu hT => by
    rw [hW' n a u ha hu hT, hW n a u ha hu hT]⟩

omit [FiniteDimensional K M] hs hsup

/-- The element `w_i` of the completion exists and is unique: its components are the string
reversals of the index `i`. -/
theorem existsUnique_isKirillovReshetikhinOperator [Fintype I] (hC : C.IsFiniteType)
    (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1) :
    ∃! W : Completion K (s ^ 4) C, IsKirillovReshetikhinOperator s i W := by
  classical
  have hsup := fun z : {x : I → ℤ // C.IsDominant x} =>
    iSup_weightSpace_eq_top_of_isTypeOne (isTypeOne_simpleModule (k := K) (q := s ^ 4) (C := C) z.1)
  have := fun z : {x : I → ℤ // C.IsDominant x} =>
    finiteDimensional_simpleModule (k := K) (q := s ^ 4) hC hs z.2
  choose W hW hu using fun z => existsUnique_isStringReversal hs (hsup z) i
  exact ⟨W, fun z => (isStringReversal_iff hs (hsup z) i (W z)).2 (hW z), fun W' hW' =>
    funext fun z => hu z (W' z) ((isStringReversal_iff hs (hsup z) i (W' z)).1 (hW' z))⟩

end Uq

end QuantumGroup
