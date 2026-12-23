import Canon.Lemmas.Quantum.Support.Calculus
import Canon.Quantum.ErrorCorrection

/-!
# The Knill–Laflamme conditions and the distance of a code

An operator on at most `2 t` qubits is a linear combination of Pauli strings, and each of these is
the product of two Pauli strings on at most `t` qubits. A code therefore satisfies the
Knill–Laflamme conditions for the errors on at most `t` qubits exactly when it detects the errors
on `2 t` qubits, which is to say that its distance is more than `2 t`.

## Main results

* `Quantum.knillLaflamme_iff_detects_two_mul`: the conditions as the detection of errors.
* `Quantum.knillLaflamme_iff_two_mul_lt`: the conditions in terms of the distance.
-/

namespace Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A Pauli string is the product of its parts inside and outside a set of qubits. -/
theorem pauliString_eq_mul_of_finset (S : Finset ι) (e z : ι → ZMod 2) :
    pauliString e z = pauliString (fun i => if i ∈ S then e i else 0)
        (fun i => if i ∈ S then z i else 0) *
      pauliString (fun i => if i ∈ S then 0 else e i) fun i => if i ∈ S then 0 else z i := by
  have h : ∀ x : ι → ZMod 2,
      ((fun i => if i ∈ S then x i else 0) + fun i => if i ∈ S then 0 else x i) = x := fun x =>
    funext fun i => by by_cases hi : i ∈ S <;> simp [hi]
  have h0 : ((fun i => if i ∈ S then z i else 0) ⬝ᵥ fun i => if i ∈ S then 0 else e i) = 0 :=
    Finset.sum_eq_zero fun i _ => by by_cases hi : i ∈ S <;> simp [hi]
  rw [pauliString_mul, h, h, h0, bitSign_zero, one_smul]

/-- A code satisfies the Knill–Laflamme conditions for the errors on at most `t` qubits exactly
when `P O P` is a scalar multiple of the projection `P` onto the code for every operator `O` on at
most `2 t` qubits. -/
theorem knillLaflamme_iff_detects_two_mul (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    [C.HasOrthogonalProjection] (t : ℕ) : KnillLaflamme C t ↔ Detects C (2 * t) := by
  refine ⟨fun h O ⟨j, hj, S, hS, hO⟩ => ?_, fun h E₁ E₂ ⟨j₁, h₁, S₁, hS₁, hE₁⟩
    ⟨j₂, h₂, S₂, hS₂, hE₂⟩ => ?_⟩
  · obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (min_le_right t S.card)
    have hle : T.card ≤ t := hT ▸ min_le_left _ _
    have hle' : (S \ T).card ≤ t := by
      rw [Finset.card_sdiff_of_subset hTS]; omega
    refine Submodule.span_induction (p := fun O _ => ∃ c : ℂ,
      C.starProjection * O * C.starProjection = c • C.starProjection) ?_ ⟨0, by simp⟩ ?_ ?_
      hO.mem_span_pauliString
    · rintro _ ⟨e, z, hez, rfl⟩
      rw [pauliString_eq_mul_of_finset T]
      set A := pauliString (fun i => if i ∈ T then e i else 0) fun i => if i ∈ T then z i else 0
      set B := pauliString (fun i => if i ∈ T then 0 else e i) fun i => if i ∈ T then 0 else z i
      have hA : SupportedOn T A := (supportedOn_pauliString_iff _ _ _).2 fun i hi => by simp [hi]
      have hB : SupportedOn (S \ T) B := (supportedOn_pauliString_iff _ _ _).2 fun i hi => by
        by_cases hT : i ∈ T
        · simp [hT]
        · simpa [hT] using hez i fun hS => hi (Finset.mem_sdiff.2 ⟨hS, hT⟩)
      obtain ⟨c, hc⟩ := h (star A) B ⟨_, hle, T, rfl, hA.star⟩ ⟨_, hle', S \ T, rfl, hB⟩
      exact ⟨c, by rwa [star_star, mul_assoc C.starProjection] at hc⟩
    · rintro x y - - ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a + b, by rw [mul_add, add_mul, ha, hb, add_smul]⟩
    · rintro a x - ⟨b, hb⟩
      exact ⟨a * b, by rw [mul_smul_comm, smul_mul_assoc, hb, smul_smul]⟩
  · have hcard := Finset.card_union_le S₁ S₂
    rw [mul_assoc C.starProjection]
    exact h _ ⟨_, by omega, isLocal_star_mul hE₁ hE₂⟩

/-- A code satisfies the Knill–Laflamme conditions for the errors on at most `t` qubits exactly
when its distance is more than `2 t`. -/
theorem knillLaflamme_iff_two_mul_lt (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    [C.HasOrthogonalProjection] (t : ℕ) :
    KnillLaflamme C t ↔ ((2 * t : ℕ) : ℕ∞) < codeDistance C := by
  rw [knillLaflamme_iff_detects_two_mul]
  refine ⟨fun h => ?_, fun h => by_contra fun hn => h.not_ge ?_⟩
  · refine lt_of_lt_of_le (b := ((2 * t + 1 : ℕ) : ℕ∞)) (by exact_mod_cast Nat.lt_succ_self _)
      (le_iInf₂ fun k hk => ?_)
    have hlt : 2 * t < k := not_le.1 fun hle => hk fun O ⟨i, hi, hO⟩ => h O ⟨i, hi.trans hle, hO⟩
    exact_mod_cast hlt
  · exact iInf₂_le (f := fun (k : ℕ) (_ : ¬Detects C k) => (k : ℕ∞)) (2 * t) hn

end Quantum
