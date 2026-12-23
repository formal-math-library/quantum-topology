/-
Sorted products of the entries of a quantum matrix.
-/
import Canon.QuantumGroup.QuantumDeterminant
import Canon.Lemmas.QuantumMatrix.Basic

/-!
# Sorted products of the entries of a quantum matrix

Every product of entries of a quantum matrix is a combination of such products, with the same number
of factors, in which the factors are sorted by rows and within each row by columns.

## Main results

* `QuantumGroup.IsQMatrix.prod_mem_span_sorted`.
-/

namespace QuantumGroup

variable {k B : Type*} [CommRing k] [Ring B] [Algebra k B] {q : kˣ} {n : ℕ} {X : Fin n → Fin n → B}

/-- A word in pairs of indices is sorted by rows and within each row by columns. -/
def IsRowSorted (w : List (Fin n × Fin n)) : Prop :=
  w.Pairwise fun p p' => p.1 < p'.1 ∨ (p.1 = p'.1 ∧ p.2 ≤ p'.2)

/-- An entry whose row is not below the rows of a sorted product can be sorted into it. -/
theorem IsQMatrix.exists_insert (hX : IsQMatrix q X) (i l : Fin n) {w : List (Fin n × Fin n)}
    (hw : IsRowSorted w) (hi : ∀ p ∈ w, i ≤ p.1) :
    ∃ (c : k) (v : List (Fin n × Fin n)), IsRowSorted v ∧ v.Perm ((i, l) :: w) ∧
      X i l * (w.map fun p => X p.1 p.2).prod = c • (v.map fun p => X p.1 p.2).prod := by
  induction w with
  | nil => exact ⟨1, [(i, l)], List.pairwise_singleton _ _, List.Perm.refl _, by simp⟩
  | cons p w ih =>
    obtain ⟨a, b⟩ := p
    obtain ⟨hab, hw'⟩ := List.pairwise_cons.1 hw
    by_cases h : i < a ∨ (i = a ∧ l ≤ b)
    · refine ⟨1, (i, l) :: (a, b) :: w, List.pairwise_cons.2 ⟨fun p hp => ?_, hw⟩,
        List.Perm.refl _, by simp⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact h
      · have h1 := hab p hp
        simp only at h1 ⊢
        omega
    · obtain ⟨rfl, hbl⟩ : i = a ∧ b < l := by
        have := hi _ List.mem_cons_self
        simp only at this
        omega
      obtain ⟨c, v, hv, hp, hc⟩ := ih hw' fun p hp => hi p (List.mem_cons_of_mem _ hp)
      refine ⟨(q : k) * c, (i, b) :: v, List.pairwise_cons.2 ⟨fun p hp' => ?_, hv⟩,
        (hp.cons _).trans (List.Perm.swap _ _ _), ?_⟩
      · rcases List.mem_cons.1 (hp.subset hp') with rfl | hp'
        · exact Or.inr ⟨rfl, hbl.le⟩
        · exact hab p hp'
      · rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← mul_assoc,
          hX.row i hbl, smul_mul_assoc, mul_assoc, hc, mul_smul_comm, smul_smul]

/-- Two entries of different rows can be exchanged up to a correction. -/
theorem IsQMatrix.exists_mul_eq (hX : IsQMatrix q X) {i j : Fin n} (hij : i < j) (l a : Fin n) :
    ∃ α β : k, X j l * X i a = α • (X i a * X j l) + β • (X i l * X j a) := by
  rcases lt_trichotomy a l with h | rfl | h
  · exact ⟨1, -((↑q⁻¹ : k) - q), by rw [hX.diag hij h]; module⟩
  · exact ⟨q, 0, by rw [hX.col hij]; module⟩
  · exact ⟨1, 0, by rw [hX.anti hij h]; module⟩

/-- An entry can be sorted into a sorted product, up to a combination. -/
theorem IsQMatrix.mul_prod_mem_span_sorted (hX : IsQMatrix q X) {w : List (Fin n × Fin n)}
    (hw : IsRowSorted w) (i₀ : ℕ) (hi : ∀ p ∈ w, i₀ ≤ (p.1 : ℕ)) (j l : Fin n)
    (hj : i₀ ≤ (j : ℕ)) :
    X j l * (w.map fun p => X p.1 p.2).prod ∈ Submodule.span k
      {f | ∃ v, IsRowSorted v ∧ (∀ p ∈ v, i₀ ≤ (p.1 : ℕ)) ∧ v.length = w.length + 1 ∧
        (v.map fun p => X p.1 p.2).prod = f} := by
  induction w generalizing i₀ j l with
  | nil => exact Submodule.subset_span ⟨[(j, l)], List.pairwise_singleton _ _, by simpa using hj,
      rfl, by simp⟩
  | cons p w ih =>
    obtain ⟨i, a⟩ := p
    obtain ⟨hia, hw'⟩ := List.pairwise_cons.1 hw
    by_cases hji : j ≤ i
    · obtain ⟨c, v, hv, hp, hc⟩ := hX.exists_insert j l hw fun p hp => by
        rcases List.mem_cons.1 hp with rfl | hp
        · exact hji
        · have := hia p hp
          simp only at this
          omega
      rw [hc]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, hv, fun p hp' => ?_,
        hp.length_eq, rfl⟩)
      rcases List.mem_cons.1 (hp.subset hp') with rfl | hp'
      · exact hj
      · exact hi p hp'
    · obtain ⟨α, β, h⟩ := hX.exists_mul_eq (not_le.1 hji) l a
      have hi' : ∀ p ∈ w, (i : ℕ) ≤ (p.1 : ℕ) := fun p hp => by
        have := hia p hp
        simp only at this
        omega
      have key : ∀ b c, X i b * (X j c * (w.map fun p => X p.1 p.2).prod) ∈ Submodule.span k
          {f | ∃ v, IsRowSorted v ∧ (∀ p ∈ v, i₀ ≤ (p.1 : ℕ)) ∧ v.length = w.length + 1 + 1 ∧
            (v.map fun p => X p.1 p.2).prod = f} := by
        intro b c
        refine (Submodule.map_span_le (LinearMap.mulLeft k (X i b)) _ _).2 ?_
          ⟨_, ih hw' i hi' j c (by omega), rfl⟩
        rintro _ ⟨v, hv, hvi, hlen, rfl⟩
        obtain ⟨d, v', hv', hp, hd⟩ := hX.exists_insert i b hv fun p hp => hvi p hp
        rw [LinearMap.mulLeft_apply, hd]
        have h2 := hi _ List.mem_cons_self
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨v', hv', fun p hp' => ?_, ?_, rfl⟩)
        · rcases List.mem_cons.1 (hp.subset hp') with rfl | hp'
          · exact h2
          · exact h2.trans (hvi p hp')
        · rw [hp.length_eq, List.length_cons, hlen]
      rw [List.map_cons, List.prod_cons, ← mul_assoc, h, add_mul, smul_mul_assoc, smul_mul_assoc,
        mul_assoc, mul_assoc]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (key _ _))
        (Submodule.smul_mem _ _ (key _ _))

/-- Every product of entries of a quantum matrix is a combination of sorted products with the same
number of factors. -/
theorem IsQMatrix.prod_mem_span_sorted (hX : IsQMatrix q X) (w : List (Fin n × Fin n)) :
    (w.map fun p => X p.1 p.2).prod ∈ Submodule.span k
      {f | ∃ v, IsRowSorted v ∧ v.length = w.length ∧ (v.map fun p => X p.1 p.2).prod = f} := by
  induction w with
  | nil => exact Submodule.subset_span ⟨[], List.Pairwise.nil, rfl, rfl⟩
  | cons p w ih =>
    rw [List.map_cons, List.prod_cons]
    refine (Submodule.map_span_le (LinearMap.mulLeft k (X p.1 p.2)) _ _).2 ?_ ⟨_, ih, rfl⟩
    rintro _ ⟨v, hv, hlen, rfl⟩
    refine Submodule.span_mono ?_
      (hX.mul_prod_mem_span_sorted hv 0 (fun _ _ => Nat.zero_le _) p.1 p.2 (Nat.zero_le _))
    rintro _ ⟨v', hv', -, hlen', rfl⟩
    exact ⟨v', hv', by rw [hlen', hlen, List.length_cons], rfl⟩

end QuantumGroup
