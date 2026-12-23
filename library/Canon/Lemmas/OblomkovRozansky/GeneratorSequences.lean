/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.TriangularSequence
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The regular sequences of the generators of Oblomkov and Rozansky

A polynomial ring contains the entries `a` of a square matrix and further variables `x`, and `Δ`
is the determinant of `a`. In the localization at `Δ`, over any coefficient ring, we show that the
following sequences are weakly regular, each after any list `L` of distinct further variables.

* Variables translated by polynomials free of them, and the equation of a crossing of the strands
  `i < i'`, where `L` contains the entries of `a` below the diagonal but `(i', i)`:
  `isWeaklyRegular_crossing`.
* The equations of the two crossings on three strands, in either order:
  `isWeaklyRegular_twoCrossings` and `isWeaklyRegular_twoCrossings'`. In them the row of the
  inverse matrix is multiplied by `Δ`; `isWeaklyRegular_of_associated` undoes this.
-/

noncomputable section

open MvPolynomial RingTheory.Sequence

namespace OblomkovRozansky

/-- Multiplying the members of a weakly regular sequence by units keeps it weakly regular. -/
theorem isWeaklyRegular_of_associated {R : Type*} [CommRing R] {rs rs' : List R}
    (h : List.Forall₂ Associated rs rs') (H : IsWeaklyRegular R rs) : IsWeaklyRegular R rs' := by
  refine ⟨fun i hi => ?_⟩
  have hlen := h.length_eq
  have hi' : i < rs.length := hlen ▸ hi
  have hI : Ideal.ofList (rs'.take i) = Ideal.ofList (rs.take i) := by
    have ht := List.forall₂_take i h
    refine le_antisymm (Ideal.span_le.2 fun y hy => ?_) (Ideal.span_le.2 fun y hy => ?_)
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hy : y ∈ rs'.take i)
      obtain ⟨u, hu⟩ := ht.get (ht.length_eq ▸ hj) hj
      simp only [List.get_eq_getElem] at hu
      rw [← hu]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (List.getElem_mem _))
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hy : y ∈ rs.take i)
      obtain ⟨u, hu⟩ := (ht.get hj (ht.length_eq.symm ▸ hj)).symm
      simp only [List.get_eq_getElem] at hu
      rw [← hu]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (List.getElem_mem _))
  obtain ⟨u, hu⟩ := h.get hi' hi
  simp only [List.get_eq_getElem] at hu
  rw [hI, ← hu]
  exact (H.regular_mod_prev i hi').mul (u.isUnit.isSMulRegular _)

variable {B : Type*} [CommRing B] {σ : Type*}

/-- Distinct variables, translated by polynomials free of them, are regular up to powers of any
element, and so is a longer list if the further members are. -/
theorem exists_pow_mul_mem_of_translations {D : MvPolynomial σ B} {L : List σ} (hL : L.Nodup)
    {r : σ → MvPolynomial σ B} (hr : ∀ l ∈ L, ∀ j ∈ L, r l ∈ freeOf B j)
    {tail : List (MvPolynomial σ B)}
    (htail : ∀ (i : ℕ) (hi : i < tail.length) (h : MvPolynomial σ B),
      tail[i] * h ∈ Ideal.ofList (L.map (fun l => X l + r l) ++ tail.take i) →
        ∃ n, D ^ n * h ∈ Ideal.ofList (L.map (fun l => X l + r l) ++ tail.take i))
    (i : ℕ) (hi : i < (L.map (fun l => X l + r l) ++ tail).length) (h : MvPolynomial σ B)
    (hmem : (L.map (fun l => X l + r l) ++ tail)[i] * h ∈
      Ideal.ofList ((L.map (fun l => X l + r l) ++ tail).take i)) :
    ∃ n, D ^ n * h ∈ Ideal.ofList ((L.map (fun l => X l + r l) ++ tail).take i) := by
  rw [List.take_append] at hmem ⊢
  by_cases hiL : i < L.length
  · rw [List.getElem_append_left (by simpa using hiL), List.getElem_map] at hmem
    simp only [List.length_map, Nat.sub_eq_zero_of_le hiL.le, List.take_zero,
      List.append_nil] at hmem ⊢
    refine exists_pow_mul_mem_of_linear_family (κ := Unit) (fun _ => L[i]) (fun _ => 1)
      (fun _ p hp => ?_) (fun _ => one_mem _)
      (fun _ => by simpa using hr _ (List.getElem_mem hiL) _ (List.getElem_mem hiL))
      (Ideal.le_radical (Ideal.mem_sup_right (by simp))) hmem
    rw [← List.map_take] at hp
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (hp : p ∈ (L.take i).map fun l => X l + r l)
    refine add_mem (X_mem_freeOf fun hne => ?_)
      (hr _ (List.mem_of_mem_take hl) _ (List.getElem_mem hiL))
    obtain ⟨j, hj, hjl⟩ := List.getElem_of_mem hl
    rw [List.getElem_take, hne] at hjl
    rw [List.length_take] at hj
    have := hL.getElem_inj_iff.1 hjl
    omega
  · push Not at hiL
    rw [List.getElem_append_right (by simpa using hiL), List.take_of_length_le
      (by simpa using hiL)] at hmem
    rw [List.take_of_length_le (by simpa using hiL)]
    simp only [List.length_map] at hmem ⊢
    exact htail _ (by rw [List.length_append, List.length_map] at hi; omega) h hmem

/-- Distinct variables are regular up to powers of any element, and so is a longer list if the
further members are. -/
theorem exists_pow_mul_mem_of_variables {D : MvPolynomial σ B} {L : List σ} (hL : L.Nodup)
    {tail : List (MvPolynomial σ B)}
    (htail : ∀ (i : ℕ) (hi : i < tail.length) (h : MvPolynomial σ B),
      tail[i] * h ∈ Ideal.ofList (L.map X ++ tail.take i) →
        ∃ n, D ^ n * h ∈ Ideal.ofList (L.map X ++ tail.take i))
    (i : ℕ) (hi : i < (L.map X ++ tail).length) (h : MvPolynomial σ B)
    (hmem : (L.map X ++ tail)[i] * h ∈ Ideal.ofList ((L.map X ++ tail).take i)) :
    ∃ n, D ^ n * h ∈ Ideal.ofList ((L.map X ++ tail).take i) := by
  have key := exists_pow_mul_mem_of_translations (D := D) hL (r := fun _ => 0) (tail := tail)
    (fun _ _ _ _ => zero_mem _)
  simp only [add_zero] at key
  exact key htail i hi h hmem

/-- Distinct variables are free of the variables outside their list. -/
theorem mem_freeOf_of_mem_map_X {L : List σ} {j : σ} (hj : j ∉ L) {p : MvPolynomial σ B}
    (hp : p ∈ L.map X) : p ∈ freeOf B j := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hp
  exact X_mem_freeOf fun h => hj (h ▸ hl)

/-- An element of a subalgebra containing the entries of a matrix contains the entries of its
adjugate. -/
theorem adjugate_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    [Algebra B R] (S : Subalgebra B R) {M : Matrix ι ι R} (hM : ∀ i j, M i j ∈ S) (i j : ι) :
    M.adjugate i j ∈ S := by
  have h : S.val.toRingHom.mapMatrix (Matrix.of fun k l => (⟨M k l, hM k l⟩ : S)) = M := rfl
  rw [← h, ← RingHom.map_adjugate]
  exact Subtype.coe_prop _

section Crossing

variable {n : Type*} [Fintype n] [LinearOrder n] (a : n → n → σ)

/-- The matrix of the variables `a`. -/
abbrev varMatrix (B : Type*) [CommRing B] {n : Type*} (a : n → n → σ) :
    Matrix n n (MvPolynomial σ B) :=
  Matrix.of fun k l => X (a k l)

/-- The determinant vanishes where the entries below the diagonal but `(i', i)` and the entries
`(i, i)`, `(i', i)` do. -/
theorem det_varMatrix_mem {I : Ideal (MvPolynomial σ B)} {i i' : n}
    (hbelow : ∀ k l, l < k → (k, l) ≠ (i', i) → X (a k l) ∈ I)
    (hi : X (a i i) ∈ I) (hi' : X (a i' i) ∈ I) : (varMatrix B a).det ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_det, Matrix.det_of_isUpperTriangular]
  · exact Finset.prod_eq_zero (Finset.mem_univ i) (Ideal.Quotient.eq_zero_iff_mem.2 hi)
  · intro k l hkl
    refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
    by_cases h : (k, l) = (i', i)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact hi'
    · exact hbelow k l hkl h

/-- **The equation of a crossing**: where a multiple of the determinant is invertible, distinct
variables,
translated by polynomials free of them and of `u`, `w`, among them untranslated the entries below
the diagonal but `(i', i)`, followed by the equation of the crossing form a weakly regular
sequence. -/
theorem isWeaklyRegular_crossing (T : Type*) [CommRing T] [Algebra (MvPolynomial σ B) T]
    {D : MvPolynomial σ B} (hD : (varMatrix B a).det ∣ D) [IsLocalization.Away D T]
    {i i' : n} {u u' w : σ} {L : List σ}
    (hL : L.Nodup) (r : σ → MvPolynomial σ B)
    (hr : ∀ l ∈ L, ∀ j, (j ∈ L ∨ j = u ∨ j = w) → r l ∈ freeOf B j)
    (hbelow : ∀ k l, l < k → (k, l) ≠ (i', i) → a k l ∈ L ∧ r (a k l) = 0)
    (hu : u ∉ L) (hw : w ∉ L) (huu : u' ≠ u) (huw : w ≠ u) (hu'w : u' ≠ w)
    (hau : ∀ k l, a k l ≠ u) (haw : ∀ k l, a k l ≠ w) :
    IsWeaklyRegular T ((L.map (fun l => X l + r l) ++
      [X (a i i) * (X u - X u') + X (a i' i) * X w]).map (algebraMap (MvPolynomial σ B) T)) := by
  refine isWeaklyRegular_map_of_pow (D := D) T _
    (exists_pow_mul_mem_of_translations hL (fun l hl j hj => hr l hl j (Or.inl hj))
      fun k hk h hmem => ?_)
  obtain rfl : k = 0 := by simpa using hk
  simp only [List.take_zero, List.append_nil, List.getElem_cons_zero] at hmem ⊢
  have hS : ∀ j, j ∉ L → (j ∈ L ∨ j = u ∨ j = w) → {p | p ∈ L.map fun l => X l + r l} ⊆
      (freeOf B j : Set (MvPolynomial σ B)) := by
    intro j hj hj' p hp
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hp
    exact add_mem (X_mem_freeOf fun h => hj (h ▸ hl)) (hr l hl j hj')
  refine exists_pow_mul_mem_of_linear_family (κ := Fin 2) ![u, w] ![X (a i i), X (a i' i)]
    (Fin.forall_fin_two.2 ⟨hS u hu (Or.inr (Or.inl rfl)), hS w hw (Or.inr (Or.inr rfl))⟩)
    (Fin.forall_fin_two.2 ⟨X_mem_freeOf (hau _ _), X_mem_freeOf (haw _ _)⟩)
    (Fin.forall_fin_two.2 ⟨?_, ?_⟩) (Ideal.le_radical (Ideal.mem_of_dvd _ hD
      (det_varMatrix_mem a (fun k l hlk hne =>
      Ideal.mem_sup_left (Ideal.subset_span (List.mem_map.2
        ⟨_, (hbelow k l hlk hne).1, by rw [(hbelow k l hlk hne).2, add_zero]⟩)))
      (Ideal.mem_sup_right (Ideal.subset_span ⟨0, rfl⟩))
      (Ideal.mem_sup_right (Ideal.subset_span ⟨1, rfl⟩))))) hmem
  · show X (a i i) * (X u - X u') + X (a i' i) * X w - X (a i i) * X u ∈ freeOf B u
    rw [show (X (a i i) * (X u - X u') + X (a i' i) * X w : MvPolynomial σ B) -
      X (a i i) * X u = X (a i' i) * X w - X (a i i) * X u' by ring]
    exact sub_mem (mul_mem (X_mem_freeOf (hau _ _)) (X_mem_freeOf huw))
      (mul_mem (X_mem_freeOf (hau _ _)) (X_mem_freeOf huu))
  · show X (a i i) * (X u - X u') + X (a i' i) * X w - X (a i' i) * X w ∈ freeOf B w
    rw [add_sub_cancel_right]
    exact mul_mem (X_mem_freeOf (haw _ _))
      (sub_mem (X_mem_freeOf huw.symm) (X_mem_freeOf hu'w))

end Crossing

section ThreeStrands

variable (a : Fin 3 → Fin 3 → σ) (x : Fin 3 → Fin 3 → σ)

/-- The last row of the adjugate together with the last column gives the determinant. -/
theorem det_mem_span_adjugate_row {I : Ideal (MvPolynomial σ B)}
    (h : ∀ j, (varMatrix B a).adjugate 2 j ∈ I) : (varMatrix B a).det ∈ I := by
  have := congrFun (congrFun (Matrix.adjugate_mul (varMatrix B a)) 2) 2
  rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.mul_apply] at this
  rw [← this]
  exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (h j)

/-- The determinant lies in every ideal containing the first column. -/
theorem det_mem_of_column {I : Ideal (MvPolynomial σ B)} (h : ∀ k, X (a k 0) ∈ I) :
    (varMatrix B a).det ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_det]
  exact Matrix.det_eq_zero_of_column_eq_zero 0 fun k => Ideal.Quotient.eq_zero_iff_mem.2 (h k)

variable (hx : Function.Injective fun p : Fin 3 × Fin 3 => x p.1 p.2)
  (hax : ∀ i j k l, a i j ≠ x k l)

include hax in
/-- The entries of the adjugate do not involve `x`. -/
theorem adjugate_mem_freeOf (i j k l : Fin 3) :
    (varMatrix B a).adjugate i j ∈ freeOf B (x k l) :=
  adjugate_mem _ (fun _ _ => X_mem_freeOf (hax _ _ _ _)) i j

include hx hax in
/-- **Two crossings on three strands**: where the determinant is invertible, distinct variables
with `a₂₀` among them, followed by the two equations, form a weakly regular sequence. -/
theorem isWeaklyRegular_twoCrossings (T : Type*) [CommRing T] [Algebra (MvPolynomial σ B) T]
    [IsLocalization.Away (varMatrix B a).det T] {L : List σ} (hL : L.Nodup) (ha : a 2 0 ∈ L)
    (hxL : ∀ k l, x k l ∉ L) :
    IsWeaklyRegular T ((L.map X ++
      [(X (x 0 0) - X (x 1 1)) * X (a 0 0) + X (x 0 1) * X (a 1 0),
        (varMatrix B a).adjugate 2 2 * (X (x 0 0) - X (x 2 2)) -
          (varMatrix B a).adjugate 2 1 * X (x 1 2) -
          (varMatrix B a).adjugate 2 0 * X (x 0 2)]).map (algebraMap (MvPolynomial σ B) T)) := by
  set f : MvPolynomial σ B := (X (x 0 0) - X (x 1 1)) * X (a 0 0) + X (x 0 1) * X (a 1 0) with hf
  set m := (varMatrix B a).adjugate with hm
  have hA : ∀ i j k l, (X (a i j) : MvPolynomial σ B) ∈ freeOf B (x k l) :=
    fun i j k l => X_mem_freeOf (hax i j k l)
  have hX : ∀ k l k' l', (k, l) ≠ (k', l') → (X (x k l) : MvPolynomial σ B) ∈ freeOf B (x k' l') :=
    fun k l k' l' h => X_mem_freeOf fun e => h (hx e)
  have hM : ∀ i j k l, m i j ∈ freeOf B (x k l) := adjugate_mem_freeOf a x hax
  refine isWeaklyRegular_map_of_pow (D := (varMatrix B a).det) T _
    (exists_pow_mul_mem_of_variables hL fun i hi h hmem => ?_)
  obtain rfl | rfl : i = 0 ∨ i = 1 := by simp at hi; omega
  · simp only [List.take_zero, List.append_nil, List.getElem_cons_zero] at hmem ⊢
    refine exists_pow_mul_mem_of_linear_family (κ := Fin 2) ![x 0 0, x 0 1] ![X (a 0 0), X (a 1 0)]
      (Fin.forall_fin_two.2 ⟨fun p hp => mem_freeOf_of_mem_map_X (hxL _ _) hp,
        fun p hp => mem_freeOf_of_mem_map_X (hxL _ _) hp⟩)
      (Fin.forall_fin_two.2 ⟨hA _ _ _ _, hA _ _ _ _⟩) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      (Ideal.le_radical (det_mem_of_column a fun k => ?_)) hmem
    · show f - X (a 0 0) * X (x 0 0) ∈ freeOf B (x 0 0)
      rw [show f - X (a 0 0) * X (x 0 0) = X (x 0 1) * X (a 1 0) - X (x 1 1) * X (a 0 0) by
        rw [hf]; ring]
      exact sub_mem (mul_mem (hX 0 1 0 0 (by decide)) (hA _ _ _ _))
        (mul_mem (hX 1 1 0 0 (by decide)) (hA _ _ _ _))
    · show f - X (a 1 0) * X (x 0 1) ∈ freeOf B (x 0 1)
      rw [show f - X (a 1 0) * X (x 0 1) = (X (x 0 0) - X (x 1 1)) * X (a 0 0) by rw [hf]; ring]
      exact mul_mem (sub_mem (hX 0 0 0 1 (by decide)) (hX 1 1 0 1 (by decide))) (hA _ _ _ _)
    · match k with
      | 0 => exact Ideal.mem_sup_right (Ideal.subset_span ⟨0, rfl⟩)
      | 1 => exact Ideal.mem_sup_right (Ideal.subset_span ⟨1, rfl⟩)
      | 2 => exact Ideal.mem_sup_left (Ideal.subset_span (List.mem_map_of_mem ha))
  · simp only [List.take_succ_cons, List.take_zero, List.getElem_cons_succ,
      List.getElem_cons_zero] at hmem ⊢
    have hS : ∀ k l, (k, l) ≠ (0, 0) → (k, l) ≠ (1, 1) → (k, l) ≠ (0, 1) →
        {r | r ∈ L.map X ++ [f]} ⊆ (freeOf B (x k l) : Set (MvPolynomial σ B)) := by
      intro k l h₀ h₁ h₂ p hp
      rcases List.mem_append.1 (hp : p ∈ L.map X ++ [f]) with hp | hp
      · exact mem_freeOf_of_mem_map_X (hxL _ _) hp
      · rw [List.mem_singleton.1 hp, hf]
        exact add_mem (mul_mem (sub_mem (hX 0 0 k l h₀.symm) (hX 1 1 k l h₁.symm)) (hA _ _ _ _))
          (mul_mem (hX 0 1 k l h₂.symm) (hA _ _ _ _))
    refine exists_pow_mul_mem_of_linear_family (κ := Fin 3) ![x 2 2, x 1 2, x 0 2]
      ![-m 2 2, -m 2 1, -m 2 0]
      (fun k => match k with
        | 0 => hS 2 2 (by decide) (by decide) (by decide)
        | 1 => hS 1 2 (by decide) (by decide) (by decide)
        | 2 => hS 0 2 (by decide) (by decide) (by decide))
      (fun k => match k with
        | 0 => neg_mem (hM 2 2 2 2) | 1 => neg_mem (hM 2 1 1 2) | 2 => neg_mem (hM 2 0 0 2))
      (fun k => ?_)
      (Ideal.le_radical (det_mem_span_adjugate_row a fun j => ?_)) hmem
    · match k with
      | 0 =>
        show m 2 2 * (X (x 0 0) - X (x 2 2)) - m 2 1 * X (x 1 2) - m 2 0 * X (x 0 2) -
          -m 2 2 * X (x 2 2) ∈ freeOf B (x 2 2)
        rw [show m 2 2 * (X (x 0 0) - X (x 2 2)) - m 2 1 * X (x 1 2) - m 2 0 * X (x 0 2) -
          -m 2 2 * X (x 2 2) =
          m 2 2 * X (x 0 0) - m 2 1 * X (x 1 2) - m 2 0 * X (x 0 2) by ring]
        exact sub_mem (sub_mem (mul_mem (hM _ _ _ _) (hX 0 0 2 2 (by decide)))
          (mul_mem (hM _ _ _ _) (hX 1 2 2 2 (by decide))))
          (mul_mem (hM _ _ _ _) (hX 0 2 2 2 (by decide)))
      | 1 =>
        show m 2 2 * (X (x 0 0) - X (x 2 2)) - m 2 1 * X (x 1 2) - m 2 0 * X (x 0 2) -
          -m 2 1 * X (x 1 2) ∈ freeOf B (x 1 2)
        rw [show m 2 2 * (X (x 0 0) - X (x 2 2)) - m 2 1 * X (x 1 2) - m 2 0 * X (x 0 2) -
          -m 2 1 * X (x 1 2) = m 2 2 * (X (x 0 0) - X (x 2 2)) - m 2 0 * X (x 0 2) by ring]
        exact sub_mem (mul_mem (hM _ _ _ _) (sub_mem (hX 0 0 1 2 (by decide))
          (hX 2 2 1 2 (by decide)))) (mul_mem (hM _ _ _ _) (hX 0 2 1 2 (by decide)))
      | 2 =>
        show m 2 2 * (X (x 0 0) - X (x 2 2)) - m 2 1 * X (x 1 2) - m 2 0 * X (x 0 2) -
          -m 2 0 * X (x 0 2) ∈ freeOf B (x 0 2)
        rw [show m 2 2 * (X (x 0 0) - X (x 2 2)) - m 2 1 * X (x 1 2) - m 2 0 * X (x 0 2) -
          -m 2 0 * X (x 0 2) = m 2 2 * (X (x 0 0) - X (x 2 2)) - m 2 1 * X (x 1 2) by ring]
        exact sub_mem (mul_mem (hM _ _ _ _) (sub_mem (hX 0 0 0 2 (by decide))
          (hX 2 2 0 2 (by decide)))) (mul_mem (hM _ _ _ _) (hX 1 2 0 2 (by decide)))
    · match j with
      | 0 => exact Ideal.mem_sup_right (neg_mem_iff.1 (Ideal.subset_span ⟨2, rfl⟩))
      | 1 => exact Ideal.mem_sup_right (neg_mem_iff.1 (Ideal.subset_span ⟨1, rfl⟩))
      | 2 => exact Ideal.mem_sup_right (neg_mem_iff.1 (Ideal.subset_span ⟨0, rfl⟩))

include hx hax in
/-- **Two crossings on three strands, in the other order**: where the determinant is invertible,
distinct variables other than the entries of `a` and the `x`, followed by the three equations,
form a weakly regular sequence. -/
theorem isWeaklyRegular_twoCrossings' (T : Type*) [CommRing T] [Algebra (MvPolynomial σ B) T]
    [IsLocalization.Away (varMatrix B a).det T]
    (ha : Function.Injective fun p : Fin 3 × Fin 3 => a p.1 p.2) {L : List σ} (hL : L.Nodup)
    (haL : ∀ k l, a k l ∉ L) (hxL : ∀ k l, x k l ∉ L) :
    IsWeaklyRegular T ((L.map X ++
      [(varMatrix B a).adjugate 2 0,
        (varMatrix B a).adjugate 2 1 * X (x 1 2) +
          (varMatrix B a).adjugate 2 2 * (X (x 2 2) - X (x 1 1)),
        X (a 0 0) * (X (x 0 0) - X (x 2 2)) + X (a 1 0) * X (x 0 1) +
          X (a 2 0) * X (x 0 2)]).map (algebraMap (MvPolynomial σ B) T)) := by
  set m := (varMatrix B a).adjugate with hm
  set q : MvPolynomial σ B := m 2 1 * X (x 1 2) + m 2 2 * (X (x 2 2) - X (x 1 1)) with hq
  have hA : ∀ i j k l, (X (a i j) : MvPolynomial σ B) ∈ freeOf B (x k l) :=
    fun i j k l => X_mem_freeOf (hax i j k l)
  have hA' : ∀ i j k l, (i, j) ≠ (k, l) → (X (a i j) : MvPolynomial σ B) ∈ freeOf B (a k l) :=
    fun i j k l h => X_mem_freeOf fun e => h (ha e)
  have hX : ∀ k l k' l', (k, l) ≠ (k', l') → (X (x k l) : MvPolynomial σ B) ∈ freeOf B (x k' l') :=
    fun k l k' l' h => X_mem_freeOf fun e => h (hx e)
  have hM : ∀ i j k l, m i j ∈ freeOf B (x k l) := adjugate_mem_freeOf a x hax
  refine isWeaklyRegular_map_of_pow (D := (varMatrix B a).det) T _
    (exists_pow_mul_mem_of_variables hL fun i hi h hmem => ?_)
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
  · simp only [List.take_zero, List.append_nil, List.getElem_cons_zero] at hmem ⊢
    have h20 : m 2 0 = X (a 1 0) * X (a 2 1) - X (a 1 1) * X (a 2 0) := by
      simp [hm, Matrix.adjugate_fin_three]
    rw [h20] at hmem
    refine exists_pow_mul_mem_of_linear_family (κ := Fin 4) ![a 2 1, a 2 0, a 1 0, a 1 1]
      ![X (a 1 0), -X (a 1 1), X (a 2 1), -X (a 2 0)]
      (fun k => match k with
        | 0 => fun p hp => mem_freeOf_of_mem_map_X (haL _ _) hp
        | 1 => fun p hp => mem_freeOf_of_mem_map_X (haL _ _) hp
        | 2 => fun p hp => mem_freeOf_of_mem_map_X (haL _ _) hp
        | 3 => fun p hp => mem_freeOf_of_mem_map_X (haL _ _) hp)
      (fun k => match k with
        | 0 => hA' 1 0 2 1 (by decide) | 1 => neg_mem (hA' 1 1 2 0 (by decide))
        | 2 => hA' 2 1 1 0 (by decide) | 3 => neg_mem (hA' 2 0 1 1 (by decide)))
      (fun k => ?_) (Ideal.le_radical ?_) hmem
    · match k with
      | 0 =>
        show X (a 1 0) * X (a 2 1) - X (a 1 1) * X (a 2 0) - X (a 1 0) * X (a 2 1) ∈
          freeOf B (a 2 1)
        rw [sub_right_comm, sub_self, zero_sub]
        exact neg_mem (mul_mem (hA' 1 1 2 1 (by decide)) (hA' 2 0 2 1 (by decide)))
      | 1 =>
        show X (a 1 0) * X (a 2 1) - X (a 1 1) * X (a 2 0) - -X (a 1 1) * X (a 2 0) ∈
          freeOf B (a 2 0)
        rw [neg_mul, sub_neg_eq_add, sub_add_cancel]
        exact mul_mem (hA' 1 0 2 0 (by decide)) (hA' 2 1 2 0 (by decide))
      | 2 =>
        show X (a 1 0) * X (a 2 1) - X (a 1 1) * X (a 2 0) - X (a 2 1) * X (a 1 0) ∈
          freeOf B (a 1 0)
        rw [mul_comm (X (a 2 1)), sub_right_comm, sub_self, zero_sub]
        exact neg_mem (mul_mem (hA' 1 1 1 0 (by decide)) (hA' 2 0 1 0 (by decide)))
      | 3 =>
        show X (a 1 0) * X (a 2 1) - X (a 1 1) * X (a 2 0) - -X (a 2 0) * X (a 1 1) ∈
          freeOf B (a 1 1)
        rw [neg_mul, sub_neg_eq_add, mul_comm (X (a 2 0)), sub_add_cancel]
        exact mul_mem (hA' 1 0 1 1 (by decide)) (hA' 2 1 1 1 (by decide))
    · set C := Ideal.span {r | r ∈ L.map (X : σ → MvPolynomial σ B)} ⊔ Ideal.span (Set.range
        (![X (a 1 0), -X (a 1 1), X (a 2 1), -X (a 2 0)] : Fin 4 → MvPolynomial σ B))
      have h₀ : X (a 1 0) ∈ C := Ideal.mem_sup_right (Ideal.subset_span ⟨0, rfl⟩)
      have h₁ : X (a 1 1) ∈ C :=
        neg_mem_iff.1 (Ideal.mem_sup_right (Ideal.subset_span ⟨1, rfl⟩))
      have h₂ : X (a 2 1) ∈ C := Ideal.mem_sup_right (Ideal.subset_span ⟨2, rfl⟩)
      have h₃ : X (a 2 0) ∈ C :=
        neg_mem_iff.1 (Ideal.mem_sup_right (Ideal.subset_span ⟨3, rfl⟩))
      rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply]
      refine sub_mem (add_mem (add_mem (sub_mem (sub_mem ?_ ?_) ?_) ?_) ?_) ?_
      · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h₁)
      · exact Ideal.mul_mem_left _ _ h₂
      · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h₀)
      · exact Ideal.mul_mem_left _ _ h₃
      · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h₀)
      · exact Ideal.mul_mem_left _ _ h₃
  · simp only [List.take_succ_cons, List.take_zero, List.getElem_cons_succ,
      List.getElem_cons_zero] at hmem ⊢
    have hS : ∀ k l, {r | r ∈ L.map X ++ [m 2 0]} ⊆
        (freeOf B (x k l) : Set (MvPolynomial σ B)) := by
      intro k l p hp
      rcases List.mem_append.1 (hp : p ∈ L.map X ++ [m 2 0]) with hp | hp
      · exact mem_freeOf_of_mem_map_X (hxL _ _) hp
      · exact List.mem_singleton.1 hp ▸ hM _ _ _ _
    refine exists_pow_mul_mem_of_linear_family (κ := Fin 2) ![x 1 2, x 2 2] ![m 2 1, m 2 2]
      (Fin.forall_fin_two.2 ⟨hS _ _, hS _ _⟩) (Fin.forall_fin_two.2 ⟨hM _ _ _ _, hM _ _ _ _⟩)
      (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      (Ideal.le_radical (det_mem_span_adjugate_row a fun j => ?_)) hmem
    · show q - m 2 1 * X (x 1 2) ∈ freeOf B (x 1 2)
      rw [hq, add_sub_cancel_left]
      exact mul_mem (hM _ _ _ _) (sub_mem (hX 2 2 1 2 (by decide)) (hX 1 1 1 2 (by decide)))
    · show q - m 2 2 * X (x 2 2) ∈ freeOf B (x 2 2)
      rw [show q - m 2 2 * X (x 2 2) = m 2 1 * X (x 1 2) - m 2 2 * X (x 1 1) by rw [hq]; ring]
      exact sub_mem (mul_mem (hM _ _ _ _) (hX 1 2 2 2 (by decide)))
        (mul_mem (hM _ _ _ _) (hX 1 1 2 2 (by decide)))
    · match j with
      | 0 => exact Ideal.mem_sup_left (Ideal.subset_span
          (List.mem_append_right _ (List.mem_singleton_self _)))
      | 1 => exact Ideal.mem_sup_right (Ideal.subset_span ⟨0, rfl⟩)
      | 2 => exact Ideal.mem_sup_right (Ideal.subset_span ⟨1, rfl⟩)
  · simp only [List.take_succ_cons, List.take_zero, List.getElem_cons_succ,
      List.getElem_cons_zero] at hmem ⊢
    have hS : ∀ k l, (k, l) ≠ (1, 2) → (k, l) ≠ (2, 2) → (k, l) ≠ (1, 1) →
        {r | r ∈ L.map X ++ [m 2 0, q]} ⊆ (freeOf B (x k l) : Set (MvPolynomial σ B)) := by
      intro k l h₀ h₁ h₂ p hp
      rcases List.mem_append.1 (hp : p ∈ L.map X ++ [m 2 0, q]) with hp | hp
      · exact mem_freeOf_of_mem_map_X (hxL _ _) hp
      · rcases List.mem_pair.1 hp with rfl | rfl
        · exact hM _ _ _ _
        · rw [hq]
          exact add_mem (mul_mem (hM _ _ _ _) (hX 1 2 k l h₀.symm))
            (mul_mem (hM _ _ _ _) (sub_mem (hX 2 2 k l h₁.symm) (hX 1 1 k l h₂.symm)))
    refine exists_pow_mul_mem_of_linear_family (κ := Fin 3) ![x 0 0, x 0 1, x 0 2]
      ![X (a 0 0), X (a 1 0), X (a 2 0)]
      (fun k => match k with
        | 0 => hS 0 0 (by decide) (by decide) (by decide)
        | 1 => hS 0 1 (by decide) (by decide) (by decide)
        | 2 => hS 0 2 (by decide) (by decide) (by decide))
      (fun k => match k with
        | 0 => hA 0 0 0 0 | 1 => hA 1 0 0 1 | 2 => hA 2 0 0 2)
      (fun k => ?_) (Ideal.le_radical (det_mem_of_column a fun k => ?_)) hmem
    · match k with
      | 0 =>
        show X (a 0 0) * (X (x 0 0) - X (x 2 2)) + X (a 1 0) * X (x 0 1) +
          X (a 2 0) * X (x 0 2) - X (a 0 0) * X (x 0 0) ∈ freeOf B (x 0 0)
        rw [show X (a 0 0) * (X (x 0 0) - X (x 2 2)) + X (a 1 0) * X (x 0 1) +
          X (a 2 0) * X (x 0 2) - X (a 0 0) * X (x 0 0) =
          X (a 1 0) * X (x 0 1) + X (a 2 0) * X (x 0 2) -
            (X (a 0 0) * X (x 2 2) : MvPolynomial σ B) by ring]
        exact sub_mem (add_mem (mul_mem (hA _ _ _ _) (hX 0 1 0 0 (by decide)))
          (mul_mem (hA _ _ _ _) (hX 0 2 0 0 (by decide))))
          (mul_mem (hA _ _ _ _) (hX 2 2 0 0 (by decide)))
      | 1 =>
        show X (a 0 0) * (X (x 0 0) - X (x 2 2)) + X (a 1 0) * X (x 0 1) +
          X (a 2 0) * X (x 0 2) - X (a 1 0) * X (x 0 1) ∈ freeOf B (x 0 1)
        rw [show X (a 0 0) * (X (x 0 0) - X (x 2 2)) + X (a 1 0) * X (x 0 1) +
          X (a 2 0) * X (x 0 2) - X (a 1 0) * X (x 0 1) =
          X (a 0 0) * (X (x 0 0) - X (x 2 2)) +
            (X (a 2 0) * X (x 0 2) : MvPolynomial σ B) by ring]
        exact add_mem (mul_mem (hA _ _ _ _) (sub_mem (hX 0 0 0 1 (by decide))
          (hX 2 2 0 1 (by decide)))) (mul_mem (hA _ _ _ _) (hX 0 2 0 1 (by decide)))
      | 2 =>
        show X (a 0 0) * (X (x 0 0) - X (x 2 2)) + X (a 1 0) * X (x 0 1) +
          X (a 2 0) * X (x 0 2) - X (a 2 0) * X (x 0 2) ∈ freeOf B (x 0 2)
        rw [add_sub_cancel_right]
        exact add_mem (mul_mem (hA _ _ _ _) (sub_mem (hX 0 0 0 2 (by decide))
          (hX 2 2 0 2 (by decide)))) (mul_mem (hA _ _ _ _) (hX 0 1 0 2 (by decide)))
    · match k with
      | 0 => exact Ideal.mem_sup_right (Ideal.subset_span ⟨0, rfl⟩)
      | 1 => exact Ideal.mem_sup_right (Ideal.subset_span ⟨1, rfl⟩)
      | 2 => exact Ideal.mem_sup_right (Ideal.subset_span ⟨2, rfl⟩)

end ThreeStrands

end OblomkovRozansky

end
