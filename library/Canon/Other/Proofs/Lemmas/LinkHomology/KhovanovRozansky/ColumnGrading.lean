import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.PolynomialDegree
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The grading of a Koszul factorization by rows

The chains of a Koszul factorization over a polynomial ring whose rows have degrees are graded by
parity and degree, variables having degree two. A differential with homogeneous entries has one
degree, it commutes with the projections to the parts, and changing the variables commutes with
them.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open MvPolynomial

variable {σ τ : Type*} {m : ℕ} (deg : Fin m → ℤ) (offset : ℤ)

/-- The chains of parity `p` and degree `j`: a monomial of total degree `e` at the rows `S` has
parity `|S|` and degree `2 e + ∑_S deg + offset`. -/
def columnPart (p : ZMod 2) (j : ℤ) : Submodule ℚ (Finset (Fin m) → MvPolynomial σ ℚ) where
  carrier := {f | ∀ S e, (f S).coeff e ≠ 0 →
    (S.card : ZMod 2) = p ∧ 2 * (e.degree : ℤ) + ((∑ r ∈ S, deg r) + offset) = j}
  zero_mem' S e h := absurd (coeff_zero e) h
  add_mem' {f g} hf hg S e h := by
    by_cases h' : (f S).coeff e = 0
    · exact hg S e (by simpa [h'] using h)
    · exact hf S e h'
  smul_mem' c f hf S e h := hf S e fun h' => h (by simp [h'])

variable {deg offset}

lemma mem_columnPart {p : ZMod 2} {j : ℤ} {f : Finset (Fin m) → MvPolynomial σ ℚ} :
    f ∈ columnPart deg offset p j ↔
      ∀ S, ((S.card : ZMod 2) ≠ p → f S = 0) ∧
        HasDegree (f S) (j - ((∑ r ∈ S, deg r) + offset)) := by
  constructor
  · intro h S
    refine ⟨fun hp => MvPolynomial.ext _ _ fun e => ?_, fun e he => ?_⟩
    · rw [coeff_zero]
      by_contra he
      exact hp (h S e he).1
    · have := (h S e he).2
      omega
  · intro h S e he
    refine ⟨by_contra fun hp => he (by rw [(h S).1 hp, coeff_zero]), ?_⟩
    have := (h S).2 e he
    omega

/-- Homogeneous entries give the differential one degree, changing the parity. -/
theorem koszulDifferential_mem_columnPart {a b : Fin m → MvPolynomial σ ℚ} {e : ℤ}
    (ha : ∀ i, HasDegree (a i) (e - deg i)) (hb : ∀ i, HasDegree (b i) (e + deg i))
    {p : ZMod 2} {j : ℤ} {f : Finset (Fin m) → MvPolynomial σ ℚ}
    (hf : f ∈ columnPart deg offset p j) :
    koszulDifferential a b f ∈ columnPart deg offset (p + 1) (j + e) := by
  rw [mem_columnPart] at hf ⊢
  intro S
  have hval : koszulDifferential a b f S =
      (∑ i ∈ S, koszulSign (S.erase i) i * a i * f (S.erase i)) +
        ∑ i ∈ Sᶜ, koszulSign S i * b i * f (insert i S) := rfl
  rw [hval]
  constructor
  · intro hS
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · intro i hi
      rw [(hf (insert i S)).1 fun h => hS ?_, mul_zero]
      rw [← h, Finset.card_insert_of_notMem (Finset.mem_compl.1 hi), Nat.cast_add, Nat.cast_one,
        add_assoc, show (1 : ZMod 2) + 1 = 0 from by decide, add_zero]
    · intro i hi
      rw [(hf (S.erase i)).1 fun h => hS ?_, mul_zero]
      rw [← h, ← Finset.card_erase_add_one hi, Nat.cast_add, Nat.cast_one]
  · refine (HasDegree.sum _ fun i hi => ?_).add (HasDegree.sum _ fun i hi => ?_)
    · refine (((hasDegree_koszulSign _ i).mul (ha i)).mul (hf (S.erase i)).2).congr ?_
      rw [← Finset.sum_erase_add S deg hi]
      ring
    · refine (((hasDegree_koszulSign S i).mul (hb i)).mul (hf (insert i S)).2).congr ?_
      rw [Finset.sum_insert (Finset.mem_compl.1 hi)]
      ring

variable (deg offset) in
/-- The component of a chain of parity `p` and degree `j`. -/
def columnProjection (p : ZMod 2) (j : ℤ) :
    (Finset (Fin m) → MvPolynomial σ ℚ) →ₗ[ℚ] Finset (Fin m) → MvPolynomial σ ℚ :=
  LinearMap.pi fun S =>
    if (S.card : ZMod 2) = p ∧ 2 ∣ j - ((∑ r ∈ S, deg r) + offset) ∧
        (∑ r ∈ S, deg r) + offset ≤ j then
      (homogeneousComponent ((j - ((∑ r ∈ S, deg r) + offset)) / 2).toNat).comp (LinearMap.proj S)
    else 0

lemma coeff_columnProjection (p : ZMod 2) (j : ℤ) (f : Finset (Fin m) → MvPolynomial σ ℚ)
    (S : Finset (Fin m)) (e : σ →₀ ℕ) :
    (columnProjection deg offset p j f S).coeff e =
      if (S.card : ZMod 2) = p ∧ 2 * (e.degree : ℤ) + ((∑ r ∈ S, deg r) + offset) = j then
        (f S).coeff e
      else 0 := by
  rw [columnProjection, LinearMap.pi_apply]
  by_cases h : (S.card : ZMod 2) = p ∧ 2 ∣ j - ((∑ r ∈ S, deg r) + offset) ∧
      (∑ r ∈ S, deg r) + offset ≤ j
  · rw [if_pos h, LinearMap.comp_apply, LinearMap.proj_apply, coeff_homogeneousComponent]
    obtain ⟨h1, h2, h3⟩ := h
    refine if_congr ?_ rfl rfl
    constructor
    · intro h; exact ⟨h1, by omega⟩
    · rintro ⟨-, h⟩; omega
  · rw [if_neg h, LinearMap.zero_apply, coeff_zero, if_neg]
    rintro ⟨h1, h2⟩
    exact h ⟨h1, by omega, by omega⟩

lemma columnProjection_mem (p : ZMod 2) (j : ℤ) (f : Finset (Fin m) → MvPolynomial σ ℚ) :
    columnProjection deg offset p j f ∈ columnPart deg offset p j := fun S e h => by
  rw [coeff_columnProjection] at h
  by_contra h'
  exact h (if_neg h')

lemma columnProjection_of_mem {p q : ZMod 2} {i j : ℤ}
    {f : Finset (Fin m) → MvPolynomial σ ℚ} (hf : f ∈ columnPart deg offset q i) :
    columnProjection deg offset p j f = if q = p ∧ i = j then f else 0 := by
  funext S
  ext e
  rw [coeff_columnProjection]
  by_cases hne : (f S).coeff e = 0
  · split <;> split <;> simp [hne]
  · obtain ⟨hq, hi⟩ := hf S e hne
    rw [← hq, ← hi]
    split <;> simp

/-- The differential commutes with the projections. -/
theorem koszulDifferential_columnProjection {a b : Fin m → MvPolynomial σ ℚ} {e : ℤ}
    (ha : ∀ i, HasDegree (a i) (e - deg i)) (hb : ∀ i, HasDegree (b i) (e + deg i))
    (p : ZMod 2) (j : ℤ) (f : Finset (Fin m) → MvPolynomial σ ℚ) :
    koszulDifferential a b (columnProjection deg offset p j f) =
      columnProjection deg offset (p + 1) (j + e) (koszulDifferential a b f) := by
  classical
  suffices h : ((koszulDifferential a b).restrictScalars ℚ).comp
      (columnProjection deg offset p j) = (columnProjection deg offset (p + 1) (j + e)).comp
        ((koszulDifferential a b).restrictScalars ℚ) from congrArg (fun g => g f) h
  refine LinearMap.pi_ext fun S g => ?_
  induction g using MvPolynomial.induction_on' with
  | add g g' hg hg' => simp only [Pi.single_add, map_add, hg, hg']
  | monomial k r =>
    have hmem : (Pi.single S (monomial k r) : Finset (Fin m) → MvPolynomial σ ℚ) ∈
        columnPart deg offset S.card (2 * (k.degree : ℤ) + ((∑ r ∈ S, deg r) + offset)) := by
      intro T l hl
      by_cases hT : T = S
      · subst hT
        rw [Pi.single_eq_same, coeff_monomial] at hl
        split at hl
        · next h => exact ⟨rfl, by rw [← h]⟩
        · exact absurd rfl hl
      · rw [Pi.single_eq_of_ne hT, coeff_zero] at hl
        exact absurd rfl hl
    rw [LinearMap.comp_apply, LinearMap.comp_apply, columnProjection_of_mem hmem,
      columnProjection_of_mem (f := (koszulDifferential a b).restrictScalars ℚ _)
        (koszulDifferential_mem_columnPart ha hb hmem)]
    simp only [add_left_inj]
    split <;> simp

/-- Renaming the variables and pulling back along an embedding of rows commutes with the
projections, the rows keeping their degrees. -/
theorem rename_columnProjection (g : σ → τ) {m' : ℕ} (ι : Fin m' ↪ Fin m) {deg' : Fin m' → ℤ}
    (hdeg : ∀ r, deg (ι r) = deg' r) (p : ZMod 2) (j : ℤ)
    (f : Finset (Fin m) → MvPolynomial σ ℚ) (S : Finset (Fin m')) :
    rename g (columnProjection deg offset p j f (S.map ι)) =
      columnProjection deg' offset p j (fun T => rename g (f (T.map ι))) S := by
  have hsum : ∑ r ∈ S.map ι, deg r = ∑ r ∈ S, deg' r := by simp [Finset.sum_map, hdeg]
  simp only [columnProjection, LinearMap.pi_apply, Finset.card_map, hsum]
  split
  · simp only [LinearMap.comp_apply, LinearMap.proj_apply]
    generalize f (S.map ι) = q
    generalize ((j - ((∑ r ∈ S, deg' r) + offset)) / 2).toNat = d
    induction q using MvPolynomial.induction_on' with
    | add q q' hq hq' => simp only [map_add, hq, hq']
    | monomial e c =>
      rw [rename_monomial, homogeneousComponent_of_mem
        (isHomogeneous_monomial c (rfl : e.degree = e.degree)),
        homogeneousComponent_of_mem (isHomogeneous_monomial c (Finsupp.degree_mapDomain g e))]
      split_ifs <;> simp_all [rename_monomial]
  · simp

end Canon.LinkHomology.KhovanovRozansky
