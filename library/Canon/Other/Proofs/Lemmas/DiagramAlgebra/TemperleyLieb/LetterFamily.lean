import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ClassicalSymmetric
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.MoveCoefficients
import Canon.Other.Proofs.Lemmas.LinearAlgebra.QuantumTerm.Limit

/-!
# The banded family of a letter

Carrying the handle round a hole on the upper sheet, times a power of `A`, has one banded family.
Its denominator does not vanish at points well inside the colours over any field in which the
quantum integers below the bound do not vanish, and its coefficients expand the moved comb in
every petal model. At `A = -1` they tend to the action of the matrix of the letter in the
classical model. Conjugating by twists of the petals gives the other letters, see
`Canon.BandedFamily.twistConj`.

## Main results

* `Canon.StrandShift.exists_letterFamily`
-/

noncomputable section

namespace Canon.StrandShift

open MvPolynomial

variable {g : ℕ}

omit g in
/-- A strand shift on the zero ring. -/
def zeroStrandShift {K : Type*} [CommRing K] (δ : K) (R : Type*) [Ring R] [Algebra K R]
    [Subsingleton R] : StrandShift δ R where
  shift := AlgHom.id K R
  cup := 0
  cap := 0
  cap_mul_cup := Subsingleton.elim _ _
  cap_mul_shift_cup := Subsingleton.elim _ _
  shift_cap_mul_cup := Subsingleton.elim _ _
  shift_shift_mul_cup _ := Subsingleton.elim _ _
  cap_mul_shift_shift _ := Subsingleton.elim _ _

/-- The banded family of the handle carried round hole `i`, times `A ^ e`. -/
theorem exists_letterFamily {j : ℕ} (hj : Even j) (hg : 2 ≤ g) (i : Fin g) (pos : Bool) (e : ℤ) :
    ∃ (T : BandedFamily (Fin g ⊕ Fin (2 * g - 3)) (Fin (j + 1)))
      (c : (Fin g ⊕ Fin (2 * g - 3) → ℤ) → Fin (j + 1) → Fin (j + 1) →
        List (QuantumTerm (Fin g ⊕ Fin (2 * g - 3)))) (w : ℕ),
      (∀ (K : Type) [Field K] [Algebra ℂ K] (A : Kˣ) (r : ℕ) (σ : Fin g ⊕ Fin (2 * g - 3) → ℤ),
        (A : K) ^ 4 ≠ 1 → (∀ d : ℕ, 0 < d → d < r → qInt (A ^ 2) d ≠ 0) → IsInterior j r w σ →
          aeval (BandedFamily.point (A : K) σ) T.den ≠ 0 ∧ ∀ s ∈ T.shifts, ∀ l l',
            T.coeff (A : K) σ s l l' = QuantumTerm.evalList A σ (c s l l')) ∧
      (∀ (K : Type) [Field K] (A : Kˣ) (δ : K) (R : Type) [Ring R] [Algebra K R]
        (S : StrandShift δ R) (r : ℕ), δ = -qInt (A ^ 2) 2 →
        (∀ d : ℕ, 0 < d → d < r → qInt (A ^ 2) d ≠ 0) →
        ∀ (V : Type) [AddCommGroup V] [Module K V] (P : S.PetalModel j g V)
          (σ : Fin g ⊕ Fin (2 * g - 3) → ℤ), IsInterior j r w σ →
          (∀ s ∈ T.shifts, ∀ l l', ∀ u ∈ c s l l', u.IsRegularAt r σ) ∧
          ∀ l, ((A ^ e : Kˣ) : K) • P.v ((HandleLetter.upper i pos).colours j (petalColours σ))
              (S.projection (A ^ 2) j * (S.letterMove A j (petalColours σ) (.upper i pos) *
                S.comb (A ^ 2) j σ l (2 * g))) =
            ∑ s ∈ T.shifts, ∑ l', QuantumTerm.evalList A σ (c s l l') •
              P.v (petalColours (σ + s)) (S.comb (A ^ 2) j (σ + s) l' (2 * g))) ∧
      (Even e → ∀ (K : Type) [CommRing K] [Algebra ℂ K]
        (ρ : Fin g → Matrix.SpecialLinearGroup (Fin 2) K) (r : ℕ)
        (σ : Fin g ⊕ Fin (2 * g - 3) → ℤ), IsInterior j r w σ →
          T.ActsInLimit (-1) (classicalCombVector ρ j) (letterAction ρ j (.upper i pos)) σ) := by
  classical
  obtain ⟨shifts, c₀, w, h⟩ := exists_moveCoefficients hj hg i pos
  set t : QuantumTerm (Fin g ⊕ Fin (2 * g - 3)) := ⟨1, AffineForm.ofInt e, [], []⟩ with ht
  set c := fun s l l' => (c₀ s l l').map (t * ·) with hc
  obtain ⟨T, rfl, hT⟩ := QuantumTerm.exists_bandedFamily shifts c
  have hlist : ∀ (K : Type) [Field K] (A : Kˣ) (σ : Fin g ⊕ Fin (2 * g - 3) → ℤ) s l l',
      QuantumTerm.evalList A σ (c s l l') =
        ((A ^ e : Kˣ) : K) * QuantumTerm.evalList A σ (c₀ s l l') := by
    intro K _ A σ s l l'
    have ht' : QuantumTerm.eval A σ t = ((A ^ e : Kˣ) : K) := by
      simp [ht, QuantumTerm.eval, QuantumTerm.qProduct]
    rw [hc, QuantumTerm.evalList, QuantumTerm.evalList, List.map_map, ← List.sum_map_mul_left]
    simp [Function.comp_def, QuantumTerm.eval_mul, ht']
  have hreg : ∀ r σ, IsInterior j r w σ → ∀ s ∈ T.shifts, ∀ l l', ∀ u ∈ c s l l',
      u.IsRegularAt r σ := by
    intro r σ hσ s hs l l' u hu
    obtain ⟨u₀, hu₀, rfl⟩ := List.mem_map.1 hu
    refine .mul (fun f hf => absurd hf (by simp [ht])) ?_
    let S := zeroStrandShift (-qInt ((1 : ℂˣ) ^ 2) 2) (Fin 0 → ℂ)
    exact (h ℂ 1 _ (Fin 0 → ℂ) S r rfl
      (fun d hd _ => by simp [qInt, qNat]; omega) (Fin 0 → ℂ)
      { v := fun _ => 0
        slideLeft := fun _ _ _ _ _ _ _ _ => Subsingleton.elim _ _
        slideRight := fun _ _ _ _ _ _ _ _ => Subsingleton.elim _ _ } σ hσ).1 s hs l l' u₀ hu₀
  refine ⟨T, c, w, fun K _ _ A r σ hA hq hσ => ?_, fun K _ A δ R _ _ S r hδ hq V _ _ P σ hσ => ?_,
    fun he K _ _ ρ r σ hσ => ?_⟩
  · refine hT K A σ hA fun s hs l l' u hu f hf => ?_
    obtain ⟨h₁, h₂⟩ := hreg r σ hσ s hs l l' u hu f hf
    obtain ⟨d, hd⟩ : ∃ d : ℕ, AffineForm.eval σ f = d :=
      ⟨_, (Int.toNat_of_nonneg h₁.le).symm⟩
    rw [hd] at h₁ h₂ ⊢
    exact hq d (by omega) (by omega)
  · refine ⟨hreg r σ hσ, fun l => ?_⟩
    rw [(h K A δ R S r hδ hq V P σ hσ).2 l, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [Finset.smul_sum, hlist, mul_smul]
  · refine QuantumTerm.actsInLimit (fun A hA hq => hT ℂ A σ hA hq)
      (fun s hs l l' u hu f hf => (hreg r σ hσ s hs l l' u hu f hf).1.ne') fun l => ?_
    have h2 := (h ℂ (-1) (-2) (StrandOperator K) (classicalStrands K) r (by simp [qInt, qNat])
      (fun d hd _ => by simp [qInt, qNat]; omega) ((Fin j → Fin 2) → K) (classicalPetalModel ρ j) σ
      hσ).2 l
    rw [letterAction_classicalCombVector, h2]
    simp [classicalCombVector, hlist, he.neg_one_zpow]

/-- A map that carries the combs as the handle round hole `i`, up to `A ^ e`, acts as a family
whose coefficients expand the moved combs, when the vectors absorb the idempotent of the handle. -/
theorem actsAt_of_letterMove {j : ℕ} {i : Fin g} {pos : Bool} {e : ℤ} {δ : ℂ} {A : ℂˣ} {R : Type}
    [Ring R] [Algebra ℂ R] {S : StrandShift δ R} {V : Type} [AddCommGroup V] [Module ℂ V]
    {P : S.PetalModel j g V} {σ : Fin g ⊕ Fin (2 * g - 3) → ℤ}
    {T : BandedFamily (Fin g ⊕ Fin (2 * g - 3)) (Fin (j + 1))} {U : Module.End ℂ V}
    (hP : ∀ a x, P.v a (S.projection (A ^ 2) j * x) = P.v a x)
    (hU : ∀ l, U (P.v (petalColours σ) (S.comb (A ^ 2) j σ l (2 * g))) =
      ((A ^ e : ℂˣ) : ℂ) • P.v ((HandleLetter.upper i pos).colours j (petalColours σ))
        (S.letterMove A j (petalColours σ) (.upper i pos) * S.comb (A ^ 2) j σ l (2 * g)))
    (hT : ∀ l, ((A ^ e : ℂˣ) : ℂ) • P.v ((HandleLetter.upper i pos).colours j (petalColours σ))
        (S.projection (A ^ 2) j * (S.letterMove A j (petalColours σ) (.upper i pos) *
          S.comb (A ^ 2) j σ l (2 * g))) =
      ∑ s ∈ T.shifts, ∑ l', T.coeff (A : ℂ) σ s l l' •
        P.v (petalColours (σ + s)) (S.comb (A ^ 2) j (σ + s) l' (2 * g))) :
    T.ActsAt (fun τ l => P.v (petalColours τ) (S.comb (A ^ 2) j τ l (2 * g))) U (A : ℂ) σ :=
  fun _ l => by rw [hU l, ← hT l, hP]

end Canon.StrandShift

end
