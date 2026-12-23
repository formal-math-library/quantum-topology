/-
The classical braid operators of a Kac–Moody algebra as products of exponentials.
-/
import Canon.Lemmas.ConformalBlock.Coordinates.LocallyNilpotentExp
import Canon.Lemmas.QuantumGroup.Classical.Sl2
import Canon.Lemmas.QuantumGroup.SymmetricPair.SerreGenerator

/-!
# The classical braid operators as products of exponentials

In the Lie algebra of a symmetrizable Cartan matrix the `ad e_i` and `ad f_i` are locally nilpotent,
so the element `m_i = exp e_i exp (-f_i) exp e_i` of the Kac–Moody group acts on it.  Its action is
the classical limit of Lusztig's braid operator.

## Main results

* `LieAlgebra.locExp_ad_lie`: the exponential of a locally nilpotent inner derivation.
* `QuantumGroup.CartanDatum.isClassicalBraidOperator_iff_exp`: the classical braid operators are
  the `Ad m_i`.
-/

noncomputable section

open Finset Module.End

namespace LieAlgebra

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L] {x a b : L} {M N : ℕ}

/-- The Leibniz rule for an inner derivation, as a rule for the bilinear bracket. -/
private theorem ad_bracket (x u v : L) : ad k L x ((ad k L : L →ₗ[k] Module.End k L) u v) =
    (ad k L : L →ₗ[k] Module.End k L) (ad k L x u) v +
      (ad k L : L →ₗ[k] Module.End k L) u (ad k L x v) :=
  leibniz_lie x u v

/-- The bracket of high powers of an inner derivation that is nilpotent on both arguments. -/
private theorem lie_ad_pow_eq_zero (hM : (ad k L x ^ M) a = 0) (hN : (ad k L x ^ N) b = 0)
    {i j : ℕ} (hij : M + N ≤ i + j) : ⁅(ad k L x ^ i) a, (ad k L x ^ j) b⁆ = 0 := by
  rcases le_or_gt M i with hi | hi
  · rw [pow_map_zero_of_le hi hM, zero_lie]
  · rw [pow_map_zero_of_le (by omega : N ≤ j) hN, lie_zero]

/-- An inner derivation that is nilpotent on two elements is nilpotent on their bracket. -/
theorem ad_pow_lie_eq_zero (hM : (ad k L x ^ M) a = 0) (hN : (ad k L x ^ N) b = 0) :
    (ad k L x ^ (M + N)) ⁅a, b⁆ = 0 := by
  refine (pow_bilin (ad k L : L →ₗ[k] Module.End k L) (ad_bracket x) a b (M + N)).trans
    (sum_eq_zero fun ij hij => ?_)
  rw [HasAntidiagonal.mem_antidiagonal] at hij
  exact (congrArg _ (lie_ad_pow_eq_zero hM hN hij.ge)).trans (nsmul_zero _)

/-- The exponential of a locally nilpotent inner derivation preserves the bracket. -/
theorem locExp_ad_lie [CharZero k] (h : ∀ y, ∃ n, (ad k L x ^ n) y = 0) (a b : L) :
    locExp (ad k L x) h ⁅a, b⁆ = ⁅locExp (ad k L x) h a, locExp (ad k L x) h b⁆ := by
  obtain ⟨M, hM⟩ := h a
  obtain ⟨N, hN⟩ := h b
  have h2 := truncExp_bilin_sub_mem (ad k L : L →ₗ[k] Module.End k L) (ad_bracket x) a b ⊥ (M + N)
    fun i j hij => (Submodule.mem_bot k).2 (lie_ad_pow_eq_zero hM hN hij)
  rw [locExp_apply_eq_truncExp h (ad_pow_lie_eq_zero hM hN) le_rfl,
    locExp_apply_eq_truncExp h hM (Nat.le_add_right M N),
    locExp_apply_eq_truncExp h hN (Nat.le_add_left N M)]
  exact (sub_eq_zero.1 ((Submodule.mem_bot k).1 h2)).symm

/-- The exponential of a locally nilpotent inner derivation as an endomorphism of the Lie
algebra. -/
def expAdHom [CharZero k] (h : ∀ y, ∃ n, (ad k L x ^ n) y = 0) : L →ₗ⁅k⁆ L :=
  { locExp (ad k L x) h with map_lie' := locExp_ad_lie h _ _ }

/-- The exponential series of `ad x`, which ends. -/
theorem expAdHom_apply [CharZero k] (h : ∀ y, ∃ n, (ad k L x ^ n) y = 0)
    (hN : (ad k L x ^ N) a = 0) :
    expAdHom h a = ∑ n ∈ range N, (n.factorial : k)⁻¹ • (ad k L x ^ n) a :=
  (locExp_apply_eq_truncExp h hN le_rfl).trans (truncExp_apply _ _ _)

/-- The exponential series of `-ad x`, which ends. -/
theorem expAdHom_neg_apply [CharZero k] (h : ∀ y, ∃ n, (ad k L (-x) ^ n) y = 0)
    (hN : (ad k L x ^ N) a = 0) :
    expAdHom h a = ∑ n ∈ range N, ((-1 : k) ^ n * (n.factorial : k)⁻¹) • (ad k L x ^ n) a := by
  have hpow : ∀ n, (ad k L (-x) ^ n) a = (-1 : k) ^ n • (ad k L x ^ n) a := fun n => by
    rw [map_neg, ← neg_one_smul k (ad k L x), smul_pow, LinearMap.smul_apply]
  rw [expAdHom_apply h (by rw [hpow, hN, smul_zero] : (ad k L (-x) ^ N) a = 0)]
  exact sum_congr rfl fun n _ => by rw [hpow, smul_smul, mul_comm]

/-- The commutator of two inner derivations. -/
private theorem ad_mul_ad_sub (x y : L) :
    ad k L x * ad k L y - ad k L y * ad k L x = ad k L ⁅x, y⁆ :=
  LinearMap.ext fun z => by simp [Module.End.mul_apply]

end LieAlgebra

namespace QuantumGroup.CartanDatum

open CartanMatrix LieAlgebra

variable {I : Type*} [DecidableEq I] (C : CartanDatum I)

/-- An inner derivation of `𝔤` that is nilpotent on the generators is locally nilpotent. -/
private theorem exists_ad_pow_eq_zero {y : Matrix.ToLieAlgebra ℂ C.cartan}
    (h : ∀ x, ∃ n, (ad ℂ _ y ^ n) (C.serreGenerator x) = 0)
    (x : Matrix.ToLieAlgebra ℂ C.cartan) : ∃ n, (ad ℂ _ y ^ n) x = 0 := by
  let W : Submodule ℂ (Matrix.ToLieAlgebra ℂ C.cartan) :=
    { carrier := {x | ∃ n, (ad ℂ _ y ^ n) x = 0}
      add_mem' := by
        rintro a b ⟨m, hm⟩ ⟨n, hn⟩
        exact ⟨m + n, by rw [map_add, pow_map_zero_of_le (Nat.le_add_right m n) hm,
          pow_map_zero_of_le (Nat.le_add_left n m) hn, add_zero]⟩
      zero_mem' := ⟨0, rfl⟩
      smul_mem' := by
        rintro c a ⟨n, hn⟩
        exact ⟨n, by rw [map_smul, hn, smul_zero]⟩ }
  suffices hW : W = ⊤ from (hW ▸ Submodule.mem_top : x ∈ W)
  refine serre_eq_top C.cartan W (fun i => h (.H i)) (fun i => h (.E i)) (fun i => h (.F i)) ?_
  rintro a ⟨m, hm⟩ b ⟨n, hn⟩
  exact ⟨m + n, ad_pow_lie_eq_zero hm hn⟩

/-- The bracket of the generators `e_i` and `f_j`. -/
private theorem lie_E_F (i j : I) : ⁅C.serreGenerator (.E i), C.serreGenerator (.F j)⁆ =
    if i = j then C.serreGenerator (.H i) else 0 :=
  serre_lie_E_F C.cartan i j

/-- The bracket of the generators `h_i` and `e_j`. -/
private theorem lie_H_E (i j : I) : ⁅C.serreGenerator (.H i), C.serreGenerator (.E j)⁆ =
    C.cartan i j • C.serreGenerator (.E j) :=
  serre_lie_H_E C.cartan i j

/-- The bracket of the generators `h_i` and `f_j`. -/
private theorem lie_H_F (i j : I) : ⁅C.serreGenerator (.H i), C.serreGenerator (.F j)⁆ =
    -(C.cartan i j • C.serreGenerator (.F j)) :=
  serre_lie_H_F C.cartan i j

/-- The derivation `ad e_i` of `𝔤` is locally nilpotent. -/
theorem exists_ad_serreGenerator_E_pow (i : I) (x : Matrix.ToLieAlgebra ℂ C.cartan) :
    ∃ n, (ad ℂ _ (C.serreGenerator (.E i)) ^ n) x = 0 := by
  refine C.exists_ad_pow_eq_zero (fun x => ?_) x
  rcases x with j | j | j
  · exact ⟨2, by simp [pow_two, ← lie_skew _ (C.serreGenerator (.H j)), lie_H_E]⟩
  · rcases eq_or_ne i j with rfl | hij
    · exact ⟨1, by simp⟩
    · exact ⟨_, C.ad_pow_serreGenerator_E hij⟩
  · refine ⟨3, ?_⟩
    simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply, ad_apply, lie_E_F]
    split_ifs
    · simp [← lie_skew _ (C.serreGenerator (.H i)), lie_H_E]
    · simp

/-- The derivation `ad f_i` of `𝔤` is locally nilpotent. -/
theorem exists_ad_serreGenerator_F_pow (i : I) (x : Matrix.ToLieAlgebra ℂ C.cartan) :
    ∃ n, (ad ℂ _ (C.serreGenerator (.F i)) ^ n) x = 0 := by
  refine C.exists_ad_pow_eq_zero (fun x => ?_) x
  rcases x with j | j | j
  · exact ⟨2, by simp [pow_two, ← lie_skew _ (C.serreGenerator (.H j)), lie_H_F]⟩
  · refine ⟨3, ?_⟩
    simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply, ad_apply,
      ← lie_skew _ (C.serreGenerator (.E j)), lie_E_F]
    split_ifs with h
    · subst h
      simp [← lie_skew _ (C.serreGenerator (.H _)), lie_H_F]
    · simp
  · rcases eq_or_ne i j with rfl | hij
    · exact ⟨1, by simp⟩
    · exact ⟨_, C.ad_pow_serreGenerator_F hij⟩

/-- The derivation `-ad f_i` of `𝔤` is locally nilpotent. -/
private theorem exists_ad_neg_F_pow (i : I) (x : Matrix.ToLieAlgebra ℂ C.cartan) :
    ∃ n, (ad ℂ _ (-C.serreGenerator (.F i)) ^ n) x = 0 := by
  rw [map_neg]
  exact exists_neg_pow_apply_eq_zero (C.exists_ad_serreGenerator_F_pow i) x

/-- The action `exp (ad e_i) exp (-ad f_i) exp (ad e_i)` of `m_i` on `𝔤`. -/
private def reflection (i : I) :
    Matrix.ToLieAlgebra ℂ C.cartan →ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan :=
  (expAdHom (C.exists_ad_serreGenerator_E_pow i)).comp
    ((expAdHom (C.exists_ad_neg_F_pow i)).comp (expAdHom (C.exists_ad_serreGenerator_E_pow i)))

/-- The action of `m_i` has the values of the classical braid operator. -/
private theorem isClassicalBraidOperator_reflection (i : I) :
    C.IsClassicalBraidOperator i (C.reflection i) := by
  have hr : ∀ j, i ≠ j → ((-C.cartan i j).toNat : ℂ) = -(C.cartan i j : ℂ) := fun j hij => by
    have h := congrArg (Int.cast : ℤ → ℂ)
      (Int.toNat_of_nonneg (neg_nonneg.2 (C.cartan_nonpos i j hij)))
    rwa [Int.cast_natCast, Int.cast_neg] at h
  have hr' : ∀ j, i ≠ j → (1 - C.cartan i j).toNat = (-C.cartan i j).toNat + 1 := fun j hij => by
    have := C.cartan_nonpos i j hij
    omega
  have hEF := ad_mul_ad_sub (k := ℂ) (C.serreGenerator (.E i)) (C.serreGenerator (.F i))
  have hHE := ad_mul_ad_sub (k := ℂ) (C.serreGenerator (.H i)) (C.serreGenerator (.E i))
  have hHF := ad_mul_ad_sub (k := ℂ) (C.serreGenerator (.H i)) (C.serreGenerator (.F i))
  rw [C.lie_E_F, if_pos rfl] at hEF
  rw [C.lie_H_E, C.cartan_diag, ← Int.cast_smul_eq_zsmul ℂ, map_smul, Int.cast_ofNat] at hHE
  rw [C.lie_H_F, C.cartan_diag, ← Int.cast_smul_eq_zsmul ℂ, map_neg, map_smul,
    Int.cast_ofNat] at hHF
  have low := Classical.sl2_exp_apply_lowest _ _ _ hEF hHE hHF
    (expAdHom (C.exists_ad_serreGenerator_E_pow i) : _ →ₗ[ℂ] _)
    (expAdHom (C.exists_ad_neg_F_pow i) : _ →ₗ[ℂ] _)
    (fun x N h => expAdHom_apply _ h) (fun x N h => expAdHom_neg_apply _ h)
  have high := Classical.sl2_exp_apply_highest _ _ _ hEF hHE hHF
    (expAdHom (C.exists_ad_serreGenerator_E_pow i) : _ →ₗ[ℂ] _)
    (expAdHom (C.exists_ad_neg_F_pow i) : _ →ₗ[ℂ] _)
    (fun x N h => expAdHom_apply _ h) (fun x N h => expAdHom_neg_apply _ h)
  have hfe : ⁅C.serreGenerator (.F i), C.serreGenerator (.E i)⁆ = -C.serreGenerator (.H i) := by
    rw [← lie_skew, C.lie_E_F, if_pos rfl]
  have hfh : ⁅C.serreGenerator (.F i), C.serreGenerator (.H i)⁆ =
      (2 : ℂ) • C.serreGenerator (.F i) := by
    rw [← lie_skew, C.lie_H_F, C.cartan_diag, neg_neg, ← Int.cast_smul_eq_zsmul ℂ, Int.cast_ofNat]
  have heh : ⁅C.serreGenerator (.E i), C.serreGenerator (.H i)⁆ =
      -((2 : ℂ) • C.serreGenerator (.E i)) := by
    rw [← lie_skew, C.lie_H_E, C.cartan_diag, ← Int.cast_smul_eq_zsmul ℂ, Int.cast_ofNat]
  refine ⟨?_, ?_, fun j hij => ⟨?_, ?_⟩⟩
  · refine (high 2 (C.serreGenerator (.E i)) (by rw [ad_apply, lie_self]) ?_ ?_).trans ?_
    · rw [ad_apply, C.lie_H_E, C.cartan_diag, ← Int.cast_smul_eq_zsmul ℂ]
      norm_num
    · simp [pow_succ, Module.End.mul_apply, hfe, hfh]
    · simp [pow_succ, Module.End.mul_apply, hfe, hfh, Nat.factorial]
  · refine (low 2 (C.serreGenerator (.F i)) (by rw [ad_apply, lie_self]) ?_ ?_).trans ?_
    · rw [ad_apply, C.lie_H_F, C.cartan_diag, ← Int.cast_smul_eq_zsmul ℂ, ← neg_smul]
      norm_num
    · simp [pow_succ, Module.End.mul_apply, C.lie_E_F, heh]
    · simp [pow_succ, Module.End.mul_apply, C.lie_E_F, heh, Nat.factorial]
  · refine (low (-C.cartan i j).toNat (C.serreGenerator (.E j)) ?_ ?_ ?_).trans ?_
    · rw [ad_apply, ← lie_skew, C.lie_E_F, if_neg (Ne.symm hij), neg_zero]
    · rw [ad_apply, C.lie_H_E, hr j hij, neg_neg, Int.cast_smul_eq_zsmul]
    · rw [← hr' j hij]
      exact C.ad_pow_serreGenerator_E hij
    · rw [Module.End.pow_apply]
      rfl
  · refine (high (-C.cartan i j).toNat (C.serreGenerator (.F j)) ?_ ?_ ?_).trans ?_
    · rw [ad_apply, C.lie_E_F, if_neg hij]
    · rw [ad_apply, C.lie_H_F, hr j hij, neg_smul, Int.cast_smul_eq_zsmul]
    · rw [← hr' j hij]
      exact C.ad_pow_serreGenerator_F hij
    · rw [Module.End.pow_apply]
      rfl

/-- An index has at most one classical braid operator. -/
private theorem IsClassicalBraidOperator.eq {C : CartanDatum I} {i : I}
    {S T : Matrix.ToLieAlgebra ℂ C.cartan →ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan}
    (hS : C.IsClassicalBraidOperator i S) (hT : C.IsClassicalBraidOperator i T) : S = T := by
  have hE : ∀ j, S (C.serreGenerator (.E j)) = T (C.serreGenerator (.E j)) := fun j => by
    rcases eq_or_ne i j with rfl | h
    exacts [hS.1.trans hT.1.symm, (hS.2.2 j h).1.trans (hT.2.2 j h).1.symm]
  have hF : ∀ j, S (C.serreGenerator (.F j)) = T (C.serreGenerator (.F j)) := fun j => by
    rcases eq_or_ne i j with rfl | h
    exacts [hS.2.1.trans hT.2.1.symm, (hS.2.2 j h).2.trans (hT.2.2 j h).2.symm]
  have hW : LinearMap.eqLocus S.toLinearMap T.toLinearMap = ⊤ := by
    refine serre_eq_top C.cartan _ (fun j => ?_) hE hF fun a ha b hb => ?_
    · have h := (C.lie_E_F j j).trans (if_pos rfl)
      change S (C.serreGenerator (.H j)) = T (C.serreGenerator (.H j))
      rw [← h, LieHom.map_lie, LieHom.map_lie, hE, hF]
    · change S ⁅a, b⁆ = T ⁅a, b⁆
      rw [LieHom.map_lie, LieHom.map_lie, show S a = T a from ha, show S b = T b from hb]
  exact LieHom.ext fun x => (hW ▸ Submodule.mem_top : x ∈ LinearMap.eqLocus S.toLinearMap _)

/-- **The classical braid operators are the `Ad m_i`.**  For the Lie algebra `𝔤` of a symmetrizable
Cartan matrix, `T` is the classical braid operator at `i` exactly when it is the action of
`m_i = exp e_i exp (-f_i) exp e_i`, where `exp y` acts by the series `∑ (ad y)^n / n!`, which ends
on every element. -/
theorem isClassicalBraidOperator_iff_exp (i : I)
    (T : Matrix.ToLieAlgebra ℂ C.cartan →ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan) :
    C.IsClassicalBraidOperator i T ↔
      let exp (y x : Matrix.ToLieAlgebra ℂ C.cartan) :=
        ∑ᶠ n : ℕ, (n.factorial : ℂ)⁻¹ • (ad ℂ _ y ^ n) x
      ∀ x, T x = exp (C.serreGenerator (.E i)) (exp (-C.serreGenerator (.F i))
        (exp (C.serreGenerator (.E i)) x)) :=
  ⟨fun h x => LieHom.congr_fun (h.eq (C.isClassicalBraidOperator_reflection i)) x, fun h =>
    (LieHom.ext h : T = C.reflection i) ▸ C.isClassicalBraidOperator_reflection i⟩

end QuantumGroup.CartanDatum
