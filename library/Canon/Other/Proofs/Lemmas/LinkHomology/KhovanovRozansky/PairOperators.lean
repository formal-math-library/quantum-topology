import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.PairMap

/-!
# A map at a pair of rows from the operators of its two rows

A map at a pair of rows that keeps the parity is a combination of composites of two one-row Koszul
operators with constant entries. So whatever commutes with such composites commutes with the maps
at the pair.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

variable {R R' : Type*} [CommRing R] [CommRing R'] {m m' : ℕ}

/-- The composite of two one-row operators with constant entries. -/
def twoRowOperator (x y x' y' : R) (i j : Fin m) :
    (Finset (Fin m) → R) →ₗ[R] (Finset (Fin m) → R) :=
  (koszulTerm (fun _ => x) (fun _ => y) i).comp (koszulTerm (fun _ => x') (fun _ => y') j)

lemma twoRowOperator_apply (x y x' y' : R) (i j : Fin m) (f : Finset (Fin m) → R)
    (S : Finset (Fin m)) :
    twoRowOperator x y x' y' i j f S = koszulSign S i * (if i ∈ S then x else y) *
      (koszulSign (symmDiff S {i}) j * (if j ∈ symmDiff S {i} then x' else y') *
        f (symmDiff (symmDiff S {i}) {j})) :=
  rfl

lemma twoRowOperator_self (x y : R) (i : Fin m) (f : Finset (Fin m) → R) (S : Finset (Fin m)) :
    twoRowOperator x y 1 1 i i f S = (if i ∈ S then x else y) * f S := by
  rw [twoRowOperator_apply]
  have hs : symmDiff (symmDiff S {i}) {i} = S := by
    rw [symmDiff_assoc, symmDiff_self, symmDiff_bot]
  have hk : (koszulSign (symmDiff S {i}) i : R) = koszulSign S i := by
    rw [koszulSign_symmDiff, if_neg (lt_irrefl _), one_mul]
  rw [hs, hk, ite_self, mul_one]
  have h2 : (koszulSign S i : R) * koszulSign S i = 1 := by
    rw [koszulSign, ← mul_pow]; simp
  linear_combination ((if i ∈ S then x else y) * f S) * h2

namespace PairMap

variable {N K : ℕ}

/-- Membership of `u` in a set of the two rows, as a pair of constants. -/
def indicator (A : Finset (Fin 2)) (u : Fin 2) : R × R := if u ∈ A then (1, 0) else (0, 1)

lemma ite_indicator (A B : Finset (Fin 2)) (u : Fin 2) :
    (if u ∈ B then (indicator A u).1 else (indicator A u).2 : R) =
      if (u ∈ A ↔ u ∈ B) then 1 else 0 := by
  unfold indicator
  by_cases h : u ∈ A <;> by_cases h' : u ∈ B <;> simp [h, h']

/-- A map at a pair as a combination of composites of one-row operators. -/
lemma map_eq_sum (c : Fin N) (U : Fin 2 → Matrix (Fin 2) (Fin 2) R)
    (f : Finset (Fin (N * 2 + K)) → R) :
    map c U f = ∑ A : Finset (Fin 2),
      (localEntry U A A •
          twoRowOperator (indicator A 0).1 (indicator A 0).2 1 1 (row c 0) (row c 0)
            (twoRowOperator (indicator A 1).1 (indicator A 1).2 1 1 (row c 1) (row c 1) f) +
        (localEntry U A Aᶜ * (if 1 ∈ A then -1 else 1)) •
          twoRowOperator (indicator A 0).1 (indicator A 0).2 (indicator A 1).1 (indicator A 1).2
            (row c 0) (row c 1) f) := by
  funext S
  obtain ⟨L, hL⟩ : ∃ L, localSet c S = L := ⟨_, rfl⟩
  have hm : ∀ u, row c u ∈ S ↔ u ∈ L := fun u => by rw [← hL, mem_localSet]
  have hm1 : row c 1 ∈ symmDiff S {row c 0} ↔ (1 : Fin 2) ∈ L := by
    simp [Finset.mem_symmDiff, row_inj, hm]
  have hflip : symmDiff (symmDiff S {row c 0}) {row c 1} = replaceSet c S Lᶜ := by
    ext r
    by_cases h : ∃ u, row c u = r
    · obtain ⟨u, rfl⟩ := h
      fin_cases u <;>
        simp [Finset.mem_symmDiff, mem_replaceSet, row_inj, hm]
    · push Not at h
      simp [Finset.mem_symmDiff, mem_replaceSet, h, Ne.symm (h 0), Ne.symm (h 1)]
  have hsign : (koszulSign S (row c 0) : R) * koszulSign (symmDiff S {row c 0}) (row c 1) =
      if 1 ∈ L then -1 else 1 := by
    rw [koszulSign_symmDiff, if_neg (by simp [Fin.lt_def, row_val]), one_mul, koszulSign_row,
      koszulSign_row, hL]
    have h2 : (laterSign c S : R) * laterSign c S = 1 := by
      rw [laterSign, ← mul_pow]; simp
    have hl : (koszulSign L 0 : R) * koszulSign L 1 = if 1 ∈ L then -1 else 1 := by
      have key : ∀ L : Finset (Fin 2), (L.filter fun r => 1 < r).card = 0 ∧
          (L.filter fun r => 0 < r).card = if 1 ∈ L then 1 else 0 := by decide
      obtain ⟨h₁, h₀⟩ := key L
      rw [koszulSign, koszulSign, h₁, h₀]
      split <;> simp
    linear_combination ((koszulSign L 0 : R) * koszulSign L 1) * h2 + hl
  rw [Finset.sum_apply, map_apply, hL]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, twoRowOperator_self, hm, ite_indicator]
  simp only [twoRowOperator_apply, hm, hm1, ite_indicator]
  have hpair : ∀ g : Finset (Fin 2) → R, (∀ T, (localIndex L).1 ≠ (localIndex T).1 → g T = 0) →
      ∑ T, g T = g L + g Lᶜ := by
    intro g hg
    have key : ∀ L : Finset (Fin 2), L ≠ Lᶜ ∧
        ∀ T, T ≠ L ∧ T ≠ Lᶜ → (localIndex L).1 ≠ (localIndex T).1 := by decide
    exact Finset.sum_eq_add L Lᶜ (key L).1 (fun T _ hT => hg T ((key L).2 T hT))
      (by simp) (by simp)
  refine (hpair _ fun T hT => by simp [localEntry, hT]).trans
    ((Finset.sum_eq_single L (fun A _ hA => ?_) (by simp)).trans ?_).symm
  · have hne : ¬ ((0 ∈ A ↔ 0 ∈ L) ∧ (1 ∈ A ↔ 1 ∈ L)) := fun h => hA <| by
      ext u; fin_cases u
      exacts [h.1, h.2]
    rcases not_and_or.1 hne with h | h <;> simp [h]
  · rw [← hflip, show replaceSet c S L = S from hL ▸ replaceSet_localSet c S]
    simp only [iff_self, if_true, one_mul, mul_one]
    refine congrArg₂ (· + ·) rfl ?_
    have hs2 : ((if 1 ∈ L then -1 else 1) : R) * (if 1 ∈ L then -1 else 1) = 1 := by
      split <;> simp
    linear_combination (localEntry U L Lᶜ * f (symmDiff (symmDiff S {row c 0}) {row c 1})) * hs2 +
      (localEntry U L Lᶜ * (if 1 ∈ L then -1 else 1) *
        f (symmDiff (symmDiff S {row c 0}) {row c 1})) * hsign

/-- A semilinear map that commutes with the composites of two one-row operators at a pair commutes
with the maps at the pair. -/
lemma map_intertwine {c : Fin N} {N' K' : ℕ} {c' : Fin N'} (φ : R →+* R')
    (Φ : (Finset (Fin (N * 2 + K)) → R) →ₛₗ[φ] (Finset (Fin (N' * 2 + K')) → R'))
    (h : ∀ (x y x' y' : R) (u u' : Fin 2) (f : Finset (Fin (N * 2 + K)) → R),
      Φ (twoRowOperator x y x' y' (row c u) (row c u') f) =
        twoRowOperator (φ x) (φ y) (φ x') (φ y') (row c' u) (row c' u') (Φ f))
    (U : Fin 2 → Matrix (Fin 2) (Fin 2) R) {U' : Fin 2 → Matrix (Fin 2) (Fin 2) R'}
    (hU : ∀ p, U' p = (U p).map φ) (f : Finset (Fin (N * 2 + K)) → R) :
    Φ (map c U f) = map c' U' (Φ f) := by
  have he : ∀ A B, localEntry U' A B = φ (localEntry U A B) := fun A B => by
    unfold localEntry
    split <;> simp [hU]
  have hi₁ : ∀ A u, φ (indicator (R := R) A u).1 = (indicator (R := R') A u).1 := fun A u => by
    unfold indicator; split <;> simp
  have hi₂ : ∀ A u, φ (indicator (R := R) A u).2 = (indicator (R := R') A u).2 := fun A u => by
    unfold indicator; split <;> simp
  rw [map_eq_sum, map_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp only [map_add, map_smulₛₗ, h, map_one, hi₁, hi₂, he, map_mul,
    apply_ite φ, map_neg]

end PairMap

end Canon.LinkHomology.KhovanovRozansky

end
