/-
The entries of the pieces next to a wall against the coefficients of the relations at a wall.
-/
import Canon.Lemmas.Skein.SLnCounit.ValuesRow
import Canon.Skein.SLn.Relations

/-!
# Entries against the relations at a wall

A morphism `M` acts on the middle of a row of strands as `P` when its entries are those of `P`
on the middle states and keep the others.  Following a morphism by such an `M`, with `P` a
vertex, a turn or a crossing of parallel strands, gives on entries exactly the combinations of
`Skein.FramedWeb.wallRelators`, the first letter of a list being the state of the lowest end.

## Main definitions

* `Skein.SLnCounit.IsInsertion`: a morphism acts on the middle of a row as another one.

## Main results

* `Skein.SLnCounit.IsInsertion.whisker`: a morphism between two identities does.
* `Skein.SLnCounit.IsInsertion.entry_comp`: the entries of the composite.
* `Skein.SLnCounit.entry_comp_vertex`, `Skein.SLnCounit.entry_comp_cup`,
  `Skein.SLnCounit.entry_comp_cap`, `Skein.SLnCounit.entry_comp_crossing`: the four relations.
-/

open CategoryTheory MonoidalCategory
open Finset (univ)

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein
open FramedWeb (arcConstant)

variable {R : Type u} [CommRing R] {n : ℕ} {v : Rˣ} {A B C Y Y' : VectorCat R n v}

/-- The morphism `M` acts as `P` on the strands between `kl` strands on the left and `kr` strands
on the right, and keeps the states of these. -/
structure IsInsertion (M : B ⟶ C) (P : Y ⟶ Y') (kl kr : ℕ) : Prop where
  strandCount_source : strandCount B.word = kl + (strandCount Y.word + kr)
  entry_eq : ∀ {l y r l' y' r' : List (Fin n)}, l.length = kl → y.length = strandCount Y.word →
    r.length = kr → l'.length = kl → y'.length = strandCount Y'.word → r'.length = kr →
    entry M (l ++ (y ++ r)) (l' ++ (y' ++ r')) = if l = l' ∧ r = r' then entry P y y' else 0

/-- A morphism between two identities acts on the middle of the row. -/
theorem IsInsertion.whisker (L W : VectorCat R n v) (P : Y ⟶ Y') :
    IsInsertion (L ◁ (P ▷ W)) P (strandCount L.word) (strandCount W.word) := by
  refine ⟨rfl, fun {l y r l' y' r'} hl hy hr hl' hy' hr' => ?_⟩
  rw [← id_tensorHom, ← tensorHom_id, entry_tensorHom _ _ hl hl', entry_tensorHom _ _ hy hy',
    entry_id, entry_id]
  by_cases h1 : l = l' <;> by_cases h2 : r = r' <;> simp [h1, h2, hl', hr']

/-- Morphisms that keep the states do not change what a morphism does on the middle. -/
theorem IsInsertion.of_preserves {M : B ⟶ C} {P : Y ⟶ Y'} {kl kr : ℕ}
    (h : IsInsertion M P kl kr) {B' C' : VectorCat R n v} {e : B' ⟶ B} (he : Preserves e)
    {e' : C ⟶ C'} (he' : Preserves e') : IsInsertion (e ≫ M ≫ e') P kl kr :=
  ⟨he.1.trans h.strandCount_source, fun hl hy hr hl' hy' hr' => by
    rw [he.entry_comp_left, he'.entry_comp_right]
    exact h.entry_eq hl hy hr hl' hy' hr'⟩

/-- **The entries of a composite with an insertion**: a sum over the states in the middle. -/
theorem IsInsertion.entry_comp {M : B ⟶ C} {P : Y ⟶ Y'} {kl kr N : ℕ}
    (h : IsInsertion M P kl kr) (hY : strandCount Y.word = N) (G : A ⟶ B) (a : List (Fin n))
    {l y' r : List (Fin n)} (hl : l.length = kl) (hy' : y'.length = strandCount Y'.word)
    (hr : r.length = kr) :
    entry (G ≫ M) a (l ++ (y' ++ r)) =
      ∑ w : Fin N → Fin n, entry P (List.ofFn w) y' * entry G a (l ++ (List.ofFn w ++ r)) := by
  classical
  rw [← sum_stateList (v := v) (w := Y.word) hY
    fun y => entry P y y' * entry G a (l ++ (y ++ r)), SLnCounit.entry_comp]
  have hlen : ∀ y, (l ++ (stateList v Y.word y ++ r)).length = strandCount B.word := fun y => by
    simp [length_stateList, hl, hr, h.strandCount_source]
  choose f hf using fun y : ((vectorBraiding (R := R) n v).val Y.word).ι =>
    exists_stateList_eq (R := R) v B.word _ (hlen y)
  symm
  refine Finset.sum_of_injOn f ?_ (fun _ _ => Finset.mem_univ _) (fun p _ hp => ?_) fun y _ => ?_
  · refine fun y _ y₁ _ e => stateList_injective Y.word ?_
    have e' := (hf y).symm.trans ((congrArg _ e).trans (hf y₁))
    exact List.append_cancel_right (List.append_cancel_left e')
  · obtain ⟨l₁, y₁, r₁, e, h₁, h₂, h₃⟩ : ∃ l₁ y₁ r₁, stateList v B.word p = l₁ ++ (y₁ ++ r₁) ∧
        l₁.length = kl ∧ y₁.length = strandCount Y.word ∧ r₁.length = kr := by
      have hp' := (length_stateList B.word p).trans h.strandCount_source
      refine ⟨(stateList v B.word p).take kl,
        ((stateList v B.word p).drop kl).take (strandCount Y.word),
        ((stateList v B.word p).drop kl).drop (strandCount Y.word), ?_, ?_, ?_, ?_⟩
      · rw [List.take_append_drop, List.take_append_drop]
      all_goals simp only [List.length_take, List.length_drop, hp']
      all_goals omega
    rw [e, h.entry_eq h₁ h₂ h₃ hl hy' hr, if_neg, mul_zero]
    rintro ⟨rfl, rfl⟩
    obtain ⟨y, rfl⟩ := exists_stateList_eq (R := R) v Y.word y₁ h₂
    exact hp ⟨y, Finset.mem_coe.2 (Finset.mem_univ y),
      stateList_injective B.word ((hf y).trans e.symm)⟩
  · rw [hf y, h.entry_eq hl (length_stateList _ _) hr hl hy' hr, if_pos ⟨rfl, rfl⟩, mul_comm]

/-- A sum over the states of two strands. -/
theorem sum_ofFn_two (F : List (Fin n) → R) :
    ∑ w : Fin 2 → Fin n, F (List.ofFn w) = ∑ a, ∑ b, F [a, b] := by
  rw [← Fintype.sum_prod_type', ← (finTwoArrowEquiv (Fin n)).symm.sum_comp]
  simp [List.ofFn_succ]

/-- A permutation read backwards has the complementary number of inversions. -/
theorem invCount_add_inversions_comp_rev (σ : Equiv.Perm (Fin n)) :
    Garside.Perm.invCount σ + QuantumGroup.inversions (fun k => σ (Fin.rev k)) = n.choose 2 := by
  have h2 : QuantumGroup.inversions (fun k => σ (Fin.rev k)) =
      (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ ¬σ p.2 < σ p.1).card := by
    refine Finset.card_equiv ((Equiv.prodComm _ _).trans
      (Equiv.prodCongr Fin.revPerm Fin.revPerm)) fun p => ?_
    have hne : p.1 < p.2 → σ p.2.rev ≠ σ p.1.rev := fun h =>
      σ.injective.ne (Fin.rev_injective.ne h.ne')
    simpa using fun h => (Ne.le_iff_lt (hne h)).symm
  rw [h2, Nat.choose_two_right, ← SLnSkein.sum_rev_val]
  have h := Finset.card_filter_add_card_filter_not
    (s := univ.filter fun p : Fin n × Fin n => p.1 < p.2) fun p => σ p.2 < σ p.1
  rw [Finset.filter_filter, Finset.filter_filter] at h
  refine h.trans ?_
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← Finset.card_filter]
  rw [show (univ.filter fun j => i < j) = Finset.Ioi i by ext; simp, Fin.card_Ioi]

/-- The constant of a vertex is the inverse of a power of `v`. -/
theorem vertexConst_eq (v : Rˣ) :
    vertexConst n v = (v ^ (n.choose 2 * (2 * n + 1)))⁻¹ := by
  have h : (n : ℤ) * (1 - (n : ℤ)) / 2 = -((n.choose 2 : ℕ) : ℤ) := by
    obtain ⟨k, hk⟩ : 2 ∣ n * (n - 1) := Nat.two_dvd_mul_sub_one n
    rw [Nat.choose_two_right, hk, Nat.mul_div_cancel_left k two_pos]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain rfl : k = 0 := by simpa using hk
      simp
    have h2 : ((n * (n - 1) : ℕ) : ℤ) = ((2 * k : ℕ) : ℤ) := by rw [hk]
    push_cast [Nat.cast_sub hn] at h2
    rw [show (n : ℤ) * (1 - n) = -(k : ℤ) * 2 by linear_combination -h2,
      Int.mul_ediv_cancel _ two_ne_zero]
  rw [vertexConst, h, neg_mul, zpow_neg, ← zpow_natCast v (n.choose 2 * (2 * n + 1))]
  push_cast
  rfl

/-- **The weight of a vertex at the states of a permutation read backwards** is the coefficient
of the relation of a vertex at a wall. -/
theorem vertexOut_comp_rev (σ : Equiv.Perm (Fin n)) :
    vertexOut v (fun k => σ (Fin.rev k)) =
      (((v ^ (n.choose 2 * (2 * n + 1)))⁻¹ : Rˣ) : R) *
        (-((v ^ (2 * n) : Rˣ) : R)) ^ Garside.Perm.invCount σ := by
  have h := invCount_add_inversions_comp_rev σ
  have hone : (-(qParam n v : R)) * (-(↑(qParam n v)⁻¹ : R)) = 1 := by simp
  rw [vertexOut, QuantumGroup.FRT.signCoeff_of_injective _
      (show Function.Injective fun k => σ (Fin.rev k) from σ.injective.comp Fin.rev_injective),
    vertexConst_eq, ← Nat.choose_two_right, ← h, pow_add,
    mul_assoc, mul_assoc, ← mul_pow, hone, one_pow, mul_one]
  rfl

/-- A sum weighted by a vertex runs over the permutations. -/
theorem sum_vertexOut_smul {N : Type*} [AddCommMonoid N] [Module R N]
    (F : (Fin n → Fin n) → N) :
    ∑ w, vertexOut v w • F w = ∑ σ : Equiv.Perm (Fin n),
      ((((v ^ (n.choose 2 * (2 * n + 1)))⁻¹ : Rˣ) : R) *
        (-((v ^ (2 * n) : Rˣ) : R)) ^ Garside.Perm.invCount σ) • F fun k => σ (Fin.rev k) := by
  classical
  symm
  refine Finset.sum_of_injOn (fun σ k => σ (Fin.rev k)) ?_ (fun _ _ => Finset.mem_univ _)
    (fun w _ hw => ?_) fun σ _ => by rw [vertexOut_comp_rev]
  · exact fun σ _ τ _ h => Equiv.ext fun k => by simpa using congrFun h k.rev
  · rw [vertexOut, QuantumGroup.FRT.signCoeff_of_not_injective _ fun hi => hw ?_]
    · simp
    · exact ⟨Equiv.ofBijective (fun k => w k.rev)
        (Finite.injective_iff_bijective.1 (hi.comp Fin.rev_injective)),
        Finset.mem_coe.2 (Finset.mem_univ _), funext fun k => by simp⟩

/-- A sum against the weights of a vertex runs over the permutations. -/
theorem sum_vertexOut_mul (F : (Fin n → Fin n) → R) :
    ∑ w, vertexOut v w * F w = ∑ σ : Equiv.Perm (Fin n),
      ((((v ^ (n.choose 2 * (2 * n + 1)))⁻¹ : Rˣ) : R) *
        (-((v ^ (2 * n) : Rˣ) : R)) ^ Garside.Perm.invCount σ) * F fun k => σ (Fin.rev k) :=
  sum_vertexOut_smul (v := v) F

variable {M : B ⟶ C} {P : Y ⟶ Y'} {kl kr : ℕ} {l r : List (Fin n)}

/-- **A vertex next to the wall**: the coefficients and states of the relation. -/
theorem entry_comp_vertex (h : IsInsertion M P kl kr) (hY : strandCount Y.word = n)
    (hY' : strandCount Y'.word = 0)
    (hP : ∀ w : Fin n → Fin n, entry P (List.ofFn w) [] = vertexOut v w) (G : A ⟶ B)
    (a : List (Fin n)) (hl : l.length = kl) (hr : r.length = kr) :
    entry (G ≫ M) a (l ++ r) = ∑ σ : Equiv.Perm (Fin n),
      ((((v ^ (n.choose 2 * (2 * n + 1)))⁻¹ : Rˣ) : R) *
          (-((v ^ (2 * n) : Rˣ) : R)) ^ Garside.Perm.invCount σ) *
        entry G a (l ++ (List.ofFn (fun k => σ (Fin.rev k)) ++ r)) := by
  have e := h.entry_comp hY G a hl (y' := []) hY'.symm hr
  rw [List.nil_append] at e
  rw [e, ← sum_vertexOut_mul (v := v) fun w => entry G a (l ++ (List.ofFn w ++ r))]
  simp only [hP]

/-- **A trivial arc at the wall**: the arc constant of the lower end. -/
theorem entry_comp_cup (h : IsInsertion M P kl kr) (hY : strandCount Y.word = 0)
    (hY' : strandCount Y'.word = 2)
    (hP : ∀ i j, entry P [] [i, j] = cupMat v PUnit.unit (i, j)) (G : A ⟶ B) (a : List (Fin n))
    (hl : l.length = kl) (hr : r.length = kr) (i j : Fin n) :
    entry (G ≫ M) a (l ++ ([i, j] ++ r)) =
      (if i = Fin.rev j then (arcConstant n v i : R) else 0) * entry G a (l ++ r) := by
  rw [h.entry_comp hY G a hl (y' := [i, j]) hY'.symm hr, Fintype.sum_unique, List.ofFn_zero,
    List.nil_append, hP, cupMat,
    if_congr (show j = i.rev ↔ i = j.rev by rw [eq_comm, Fin.rev_eq_iff]) rfl rfl]
  rfl

/-- **An arc turning back in front of the wall**: the inverse constants and the states of the
relation. -/
theorem entry_comp_cap (h : IsInsertion M P kl kr) (hY : strandCount Y.word = 2)
    (hY' : strandCount Y'.word = 0)
    (hP : ∀ i j, entry P [i, j] [] = capMat v (i, j) PUnit.unit) (G : A ⟶ B) (a : List (Fin n))
    (hl : l.length = kl) (hr : r.length = kr) :
    entry (G ≫ M) a (l ++ r) = ∑ k : Fin n,
      (((arcConstant n v (Fin.rev k))⁻¹ : Rˣ) : R) *
        entry G a (l ++ ([k, Fin.rev k] ++ r)) := by
  have e := h.entry_comp hY G a hl (y' := []) hY'.symm hr
  rw [List.nil_append] at e
  rw [e, sum_ofFn_two fun y => entry P y [] * entry G a (l ++ (y ++ r))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k.rev (fun b _ hb => by
    rw [hP, capMat, if_neg fun e' => hb ((Fin.rev_eq_iff.1 e'.symm)), zero_mul]) (by simp)]
  rw [hP, capMat, if_pos (Fin.rev_rev k).symm]
  rfl

/-- **A crossing next to the wall**: the coefficients and states of the relation. -/
theorem entry_comp_crossing (h : IsInsertion M P kl kr) (hY : strandCount Y.word = 2)
    (hY' : strandCount Y'.word = 2)
    (hP : ∀ p q i j, entry P [p, q] [i, j] = rPos v p q i j) (G : A ⟶ B) (a : List (Fin n))
    (hl : l.length = kl) (hr : r.length = kr) (i j : Fin n) :
    entry (G ≫ M) a (l ++ ([i, j] ++ r)) =
      (if j < i then (((v ^ 2)⁻¹ : Rˣ) : R) *
        (((v ^ (2 * n) : Rˣ) : R) - (((v ^ (2 * n))⁻¹ : Rˣ) : R)) else 0) *
          entry G a (l ++ ([i, j] ++ r)) +
      (if i = j then (((v ^ 2)⁻¹ * v ^ (2 * n) : Rˣ) : R) else (((v ^ 2)⁻¹ : Rˣ) : R)) *
          entry G a (l ++ ([j, i] ++ r)) := by
  rw [h.entry_comp hY G a hl (y' := [i, j]) hY'.symm hr,
    sum_ofFn_two fun y => entry P y [i, j] * entry G a (l ++ (y ++ r))]
  simp only [hP, fun p q => rPos_comm v p q i j]
  rw [sum_rPos_mul, add_comm]
  congr 2 <;> simp only [posStay, posSwap, qParam, inv_pow, mul_ite, mul_zero, mul_one,
    Units.val_mul]

/-- The entries of the crossing of two strands of the same direction. -/
theorem entry_braiding_same (x : Bool) (p q i j : Fin n) :
    entry (β_ (⟨.gen x⟩ : VectorCat R n v) ⟨.gen x⟩).hom [p, q] [i, j] = rPos v p q i j := by
  refine (entry_stateList (β_ (⟨.gen x⟩ : VectorCat R n v) ⟨.gen x⟩).hom (p, q) (i, j)).trans ?_
  rw [VectorCat.braiding_gen]
  simp [pairMat, crossWeight]

end Skein.SLnCounit

end
