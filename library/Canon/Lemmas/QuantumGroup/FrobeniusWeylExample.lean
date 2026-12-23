/-
The invariants of the small quantum group in a Weyl module of `SL₂`.
-/
import Canon.Lemmas.QuantumGroup.FrobeniusDividedPowers
import Canon.Lemmas.QuantumGroup.FrobeniusInvariants
import Canon.Lemmas.QuantumGroup.LusztigRep.Examples
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples

/-!
# The invariants of the small quantum group in a Weyl module of `SL₂`

Let `q` be a root of unity of odd order `ℓ > 1`.  In the Weyl module of highest weight `3 ℓ - 2` of
the quantum group of `SL₂`, with the basis `v_0, …, v_(3 ℓ - 2)`, the vectors invariant under the
small quantum group are the combinations of `v_(ℓ - 1)` and `v_(2 ℓ - 1)`.  There `E^(ℓ)` and
`F^(ℓ)` act as `e` and `f` on the defining module of `SL₂`.

## Main definitions

* `QuantumGroup.FrobeniusWeylExample.weyl`

## Main results

* `QuantumGroup.FrobeniusWeylExample.mem_smallInvariants_weyl_iff`
* `QuantumGroup.FrobeniusWeylExample.weyl_E_F_single`
-/

noncomputable section

namespace QuantumGroup.FrobeniusWeylExample

open ReductiveDatum

/-- The Weyl module of `SL₂` of highest weight `n`. -/
def weyl (p : ℂˣ) (n : ℕ) : LocallyFiniteLusztigRep sl2 ℂ p :=
  ⟨LusztigRep.weyl sl2 ℂ p n n rfl, fun _ => ⟨⊤, trivial, inferInstance, fun _ _ _ => trivial, by
    simp only [top_inf_eq, (LusztigRep.weyl sl2 ℂ p n n rfl).iSup_weight, le_refl]⟩⟩

variable {p : ℂˣ}

/-- At a root of unity of odd order the quantum integer `[m]` vanishes exactly when the order
divides `m`. -/
theorem qInt_eq_zero_iff_dvd (hp : sl2.IsFrobeniusOrder p) (m : ℕ) :
    qInt (p ^ sl2.cartan.d default) (m : ℤ) = 0 ↔ orderOf p ∣ m := by
  have h2 : p ^ 2 ≠ 1 := fun h => by
    rcases (Nat.dvd_prime Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one h) with h | h
    · exact hp.one_lt.ne' h
    · exact absurd (h ▸ hp.odd) (by decide)
  have hv : ((p : ℂˣ) : ℂ) - (p : ℂ)⁻¹ ≠ 0 := fun h => h2 (by
    rw [pow_two, mul_eq_one_iff_eq_inv]
    exact Units.ext (by rw [sub_eq_zero.1 h, Units.val_inv_eq_inv_val]))
  rw [show sl2.cartan.d default = 1 from rfl, pow_one, qInt_eq_zero_iff p hv, ← Nat.cast_two,
    ← Nat.cast_mul, zpow_natCast, ← orderOf_dvd_iff_pow_eq_one]
  exact ⟨fun h => Nat.Coprime.dvd_of_dvd_mul_left hp.odd.coprime_two_right h,
    fun h => h.mul_left 2⟩

/-- A vector of a Weyl module of `SL₂` is invariant under the small quantum group exactly when
`ℓ` divides `j + 1` and `n - j + 1` for every `j` with nonzero coordinate. -/
theorem mem_smallInvariants_iff (hp : sl2.IsFrobeniusOrder p) {n : ℕ} (hn : 0 < n)
    (v : Fin (n + 1) → ℂ) :
    v ∈ (LusztigRep.weyl sl2 ℂ p (n : ℤ) n rfl).smallInvariants ↔
      ∀ j : Fin (n + 1), v j ≠ 0 → orderOf p ∣ j + 1 ∧ orderOf p ∣ n - j + 1 := by
  have hlam : sl2.coroot default (n : ℤ) = (n : ℤ) := rfl
  have hE : ∀ a, sl2.weylRep ℂ p n n hlam (RestrictedUq.E sl2.latticeDatum ℂ p default 1) v a =
      ∑ b : Fin (n + 1), (if (a : ℕ) + 1 = (b : ℕ) then
        qInt (p ^ sl2.cartan.d default) ((n - a : ℕ) : ℤ) else 0) * v b := fun a => by
    rw [weylRep_apply, weylMatrixRep_E]
    simp only [← qBinomial_one_right]
    rfl
  have hF : ∀ a, sl2.weylRep ℂ p n n hlam (RestrictedUq.F sl2.latticeDatum ℂ p default 1) v a =
      ∑ b : Fin (n + 1), (if (a : ℕ) = (b : ℕ) + 1 then
        qInt (p ^ sl2.cartan.d default) ((a : ℕ) : ℤ) else 0) * v b := fun a => by
    rw [weylRep_apply, weylMatrixRep_F]
    simp only [← qBinomial_one_right]
    rfl
  have hK : ∀ μ a, sl2.weylRep ℂ p n n hlam (RestrictedUq.K sl2.latticeDatum ℂ p μ) v a =
      ((p ^ μ ((n : ℤ) - (a : ℕ) • 2) : ℂˣ) : ℂ) * v a := fun μ a => by
    rw [weylRep_apply, weylMatrixRep_K, Matrix.mulVec_diagonal]
    rfl
  have h1 : ¬ orderOf p ∣ 1 := fun h => hp.one_lt.ne' (Nat.dvd_one.1 h)
  rw [LusztigRep.mem_smallInvariants]
  refine ⟨fun ⟨hE0, hF0, _⟩ j hj => ?_, fun h => ⟨fun i => ?_, fun i => ?_, fun μ => ?_⟩⟩
  · have hE' : 0 < (j : ℕ) → orderOf p ∣ n - j + 1 := fun h0 => by
      have h := (hE ⟨j - 1, by omega⟩).symm.trans (congrFun (hE0 default) _)
      rw [Finset.sum_eq_single j (fun b _ hb => by
          rw [if_neg (fun e => hb (Fin.ext (by simp at e; omega))), zero_mul]) (by simp),
        if_pos (by simp; omega)] at h
      have h' := (qInt_eq_zero_iff_dvd hp _).1 ((mul_eq_zero.1 h).resolve_right hj)
      rwa [show n - (j - 1 : ℕ) = n - j + 1 by omega] at h'
    have hF' : (j : ℕ) < n → orderOf p ∣ j + 1 := fun h0 => by
      have h := (hF ⟨j + 1, by omega⟩).symm.trans (congrFun (hF0 default) _)
      rw [Finset.sum_eq_single j (fun b _ hb => by
          rw [if_neg (fun e => hb (Fin.ext (by simp at e; omega))), zero_mul]) (by simp),
        if_pos rfl] at h
      exact (qInt_eq_zero_iff_dvd hp _).1 ((mul_eq_zero.1 h).resolve_right hj)
    have hj0 : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun e => h1 (by simpa [e] using hF' (by omega))
    have hjn : (j : ℕ) < n := lt_of_le_of_ne (Nat.lt_succ_iff.1 j.2) fun e =>
      h1 (by simpa [e] using hE' hj0)
    exact ⟨hF' hjn, hE' hj0⟩
  · obtain rfl : i = default := Subsingleton.elim _ _
    refine funext fun a => (hE a).trans (Finset.sum_eq_zero fun b _ => ?_)
    split_ifs with e
    · by_cases hb : v b = 0
      · rw [hb, mul_zero]
      · rw [(qInt_eq_zero_iff_dvd hp _).2 (by
          rw [show n - a = n - b + 1 by omega]; exact (h b hb).2), zero_mul]
    · rw [zero_mul]
  · obtain rfl : i = default := Subsingleton.elim _ _
    refine funext fun a => (hF a).trans (Finset.sum_eq_zero fun b _ => ?_)
    split_ifs with e
    · by_cases hb : v b = 0
      · rw [hb, mul_zero]
      · rw [(qInt_eq_zero_iff_dvd hp _).2 (by rw [e]; exact (h b hb).1), zero_mul]
    · rw [zero_mul]
  · refine funext fun a => (hK μ a).trans ?_
    by_cases ha : v a = 0
    · rw [ha, mul_zero]
    · have hd : (orderOf p : ℤ) ∣ (n : ℤ) - (a : ℕ) • 2 := by
        have h2 := Int.dvd_sub (Int.natCast_dvd_natCast.2 (h a ha).2)
          (Int.natCast_dvd_natCast.2 (h a ha).1)
        have ha' : (a : ℕ) ≤ n := Nat.lt_succ_iff.1 a.2
        convert h2 using 1
        push_cast [ha']
        rw [nsmul_eq_mul]
        ring
      obtain ⟨m, hm⟩ := hd
      have hμ : μ ((orderOf p : ℤ) * m) = (orderOf p : ℤ) * μ m := map_zsmul μ _ m
      rw [hm, hμ, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, Units.val_one, one_mul]

/-- **The invariants of the Weyl module of highest weight `3 ℓ - 2`** are the combinations of
`v_(ℓ - 1)` and `v_(2 ℓ - 1)`. -/
theorem mem_smallInvariants_weyl_iff (hp : sl2.IsFrobeniusOrder p) {n : ℕ}
    (hn : n + 2 = 3 * orderOf p) (v : Fin (n + 1) → ℂ) :
    v ∈ (LusztigRep.weyl sl2 ℂ p (n : ℤ) n rfl).smallInvariants ↔
      ∀ j : Fin (n + 1), (j : ℕ) + 1 ≠ orderOf p → (j : ℕ) + 1 ≠ 2 * orderOf p → v j = 0 := by
  have hl := hp.one_lt
  rw [mem_smallInvariants_iff hp (by omega)]
  refine forall_congr' fun j => ⟨fun h h1 h2 => by_contra fun hj => ?_, fun h hj => ?_⟩
  · obtain ⟨⟨m, hm⟩, -⟩ := h hj
    have hj' := j.2
    have h3 : m < 3 := by
      by_contra h3
      have := Nat.mul_le_mul_left (orderOf p) (not_lt.1 h3)
      omega
    interval_cases m <;> omega
  · by_cases h1 : (j : ℕ) + 1 = orderOf p
    · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩⟩
    · by_cases h2 : (j : ℕ) + 1 = 2 * orderOf p
      · exact ⟨⟨2, by omega⟩, ⟨1, by omega⟩⟩
      · exact absurd (h h1 h2) hj

/-- **On these invariants `E^(ℓ)` and `F^(ℓ)` act as `e` and `f` on the defining module of `SL₂`**,
with `v_(ℓ - 1)` and `v_(2 ℓ - 1)` as first and second basis vector. -/
theorem weyl_E_F_single (hp : sl2.IsFrobeniusOrder p) {n : ℕ} (hn : n + 2 = 3 * orderOf p)
    {j k : Fin (n + 1)} (hj : (j : ℕ) + 1 = orderOf p) (hk : (k : ℕ) + 1 = 2 * orderOf p) :
    let V := LusztigRep.weyl sl2 ℂ p (n : ℤ) n rfl
    let E := V.ρ (RestrictedUq.E sl2.latticeDatum ℂ p default (orderOf p))
    let F := V.ρ (RestrictedUq.F sl2.latticeDatum ℂ p default (orderOf p))
    (E (Pi.single k (1 : ℂ)) = Pi.single j (1 : ℂ) ∧ E (Pi.single j (1 : ℂ)) = 0) ∧
      F (Pi.single j (1 : ℂ)) = Pi.single k (1 : ℂ) ∧ F (Pi.single k (1 : ℂ)) = 0 := by
  have hl := hp.one_lt
  have hv : IsPrimitiveRoot (p ^ sl2.cartan.d default) (orderOf p) := by
    rw [show sl2.cartan.d default = 1 from rfl, pow_one]
    exact IsPrimitiveRoot.orderOf p
  have hb : qBinomial (p ^ sl2.cartan.d default) (orderOf p * 1 + (orderOf p - 1)) (orderOf p) =
      (1 : ℂ) := by
    simpa using qBinomial_mul_order_add hv hl hp.odd 1 (r := orderOf p - 1) (by omega)
  have hlam : sl2.coroot default (n : ℤ) = (n : ℤ) := rfl
  refine ⟨⟨funext fun a => ?_, funext fun a => ?_⟩, funext fun a => ?_, funext fun a => ?_⟩
  · refine (weylRep_E_single sl2 ℂ p n n hlam default (orderOf p) a k).trans ?_
    by_cases h : a = j
    · rw [h, Pi.single_eq_same, if_pos (by omega), ← hb]
      congr 1
      omega
    · rw [Pi.single_eq_of_ne h, if_neg fun e => h (Fin.ext (by omega))]
  · refine (weylRep_E_single sl2 ℂ p n n hlam default (orderOf p) a j).trans (if_neg ?_)
    omega
  · refine (weylRep_F_single sl2 ℂ p n n hlam default (orderOf p) a j).trans ?_
    by_cases h : a = k
    · rw [h, Pi.single_eq_same, if_pos (by omega), ← hb]
      congr 1
      omega
    · rw [Pi.single_eq_of_ne h, if_neg fun e => h (Fin.ext (by omega))]
  · refine (weylRep_F_single sl2 ℂ p n n hlam default (orderOf p) a k).trans (if_neg ?_)
    omega

end QuantumGroup.FrobeniusWeylExample

end
