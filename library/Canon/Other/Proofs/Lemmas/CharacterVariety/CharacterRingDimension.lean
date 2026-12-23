import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterRingDomain
import Canon.Other.Proofs.Lemmas.CharacterVariety.ConjugationFibre

/-!
# The dimensions of the character rings of free and surface groups

A free group on `n ≥ 2` generators has representations with `3 n` parameters and a closed
orientable surface group of genus `g ≥ 2` with `6 g - 3`. Both have an irreducible pair, so their
character rings have transcendence degrees `3 n - 3` and `6 g - 6`.

## Main results

* `trdeg_characterRing_freeGroup`: the dimension of the characters of a free group.
* `trdeg_characterRing_orientableWord`: that of the characters of a surface group.
* `trdeg_characterRing_of_mulEquiv`: the dimension depends only on the group.
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace Canon.CharacterVariety

open Canon.SurfaceWord (orientableWord)

/-- A complex representation with an irreducible pair makes the universal pair irreducible. -/
theorem det_commutator_universalMatrix_ne_zero {G : Type*} [Group G] {g h : G}
    (ρ : G →* SL(2, ℂ))
    (hρ : ((ρ g : Matrix (Fin 2) (Fin 2) ℂ) * ρ h - ρ h * ρ g).det ≠ 0) :
    (universalMatrix G g * universalMatrix G h -
      universalMatrix G h * universalMatrix G g).det ≠ 0 := fun h0 => hρ <| by
  have hmap : ∀ x, (evalRepresentation ρ : representationRing G →+* ℂ).mapMatrix
      (universalMatrix G x) = (ρ x : Matrix (Fin 2) (Fin 2) ℂ) := fun x => by
    ext i j
    exact evalRepresentation_universalMatrix ρ x i j
  rw [← hmap g, ← hmap h, ← map_mul, ← map_mul, ← map_sub, ← RingHom.map_det, h0, map_zero]

/-- An upper and a lower triangular matrix with an invertible commutator determinant. -/
private lemma exists_det_commutator_ne_zero :
    ∃ A B : SL(2, ℂ), ((A : Matrix (Fin 2) (Fin 2) ℂ) * B - B * A).det ≠ 0 :=
  ⟨⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩, ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩,
    by simp [Matrix.det_fin_two]⟩

/-- The character ring of a free group on at least two generators has three parameters fewer than
three at each generator. -/
theorem trdeg_characterRing_freeGroup {n : ℕ} (hn : 2 ≤ n) :
    Algebra.trdeg ℂ (characterRing (FreeGroup (Fin n))) = (3 * n - 3 : ℕ) := by
  have := isDomain_representationRing_freeGroup (Fin n)
  obtain ⟨A, B, hAB⟩ := exists_det_commutator_ne_zero
  have h := trdeg_characterRing_add_three
    (det_commutator_universalMatrix_ne_zero (g := FreeGroup.of (⟨0, by omega⟩ : Fin n))
      (h := FreeGroup.of ⟨1, by omega⟩) (FreeGroup.lift fun i => if i.val = 0 then A else B)
      (by simpa using hAB))
  rw [trdeg_representationRing_freeGroup, Cardinal.mk_fintype, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, show n * 3 = (3 * n - 3) + 3 by omega, Nat.cast_add] at h
  exact Cardinal.eq_of_add_eq_add_right h Cardinal.natCast_lt_aleph0

/-- The character ring of a closed orientable surface group of genus at least two has
transcendence degree `6 g - 6`. -/
theorem trdeg_characterRing_orientableWord {g : ℕ} (hg : 2 ≤ g) :
    Algebra.trdeg ℂ (characterRing (PresentedGroup {orientableWord g})) = (6 * g - 6 : ℕ) := by
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 + 1 := ⟨g - 2, by omega⟩
  have hdom := Relator.isDomain_representationRing_orientableWord (g := k + 1 + 1) (by omega)
  have hR : Algebra.trdeg ℂ (representationRing (PresentedGroup {orientableWord (k + 1 + 1)})) =
      (6 * k + 9 : ℕ) := by
    rw [← Relator.map_firstHandleEquiv] at hdom ⊢
    set s := orientableWord (k + 1)
    let e : PresentedGroup {Relator.handleWord s} ≃* PresentedGroup
        {FreeGroup.map (Relator.firstHandleEquiv (k + 1)) (Relator.handleWord s)} :=
      (PresentedGroup.equivPresentedGroup {Relator.handleWord s}
        (Relator.firstHandleEquiv (k + 1))).trans
          (QuotientGroup.quotientMulEquivOfEq (by rw [Set.image_singleton]; rfl))
    let ε := (representationRingCongr e).symm.trans
      (Relator.representationRingEquiv (Relator.handleWord s))
    have : IsDomain (Relator.EntryRing ℂ (Fin 2 ⊕ (Fin (k + 1) × Fin 2)) ⧸
        Relator.relatorIdeal ℂ (Relator.handleWord s)) := ε.symm.toMulEquiv.isDomain _
    have hprime := (Ideal.Quotient.isDomain_iff_prime _).1 this
    rw [ε.trdeg_eq, Relator.trdeg_quotient_minimalPrime
      (Relator.hasParameterBound_orientableWord (k + 1))
      (by simp only [Fintype.card_prod, Fintype.card_fin]; omega)
      (by rw [Ideal.minimalPrimes_eq_subsingleton_self]; rfl)]
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact congrArg _ (by omega)
  obtain ⟨A, B, hAB⟩ := exists_det_commutator_ne_zero
  let f : Fin (k + 1 + 1) × Fin 2 → SL(2, ℂ) := fun x =>
    Fin.cases (motive := fun _ => SL(2, ℂ)) (if x.2 = 0 then A else B)
      (Fin.cases (if x.2 = 0 then B else A) fun _ => 1) x.1
  have hf : ∀ r ∈ ({orientableWord (k + 1 + 1)} : Set _), FreeGroup.lift f r = 1 := by
    rintro _ rfl
    simp [orientableWord, List.ofFn_succ, commutatorElement_def, f, map_list_prod, List.map_ofFn,
      Function.comp_def, List.prod_eq_one]
    simp only [← Fin.succ_zero_eq_one, Fin.cases_succ, Fin.cases_zero]
    group
  have h := trdeg_characterRing_add_three
    (det_commutator_universalMatrix_ne_zero (g := PresentedGroup.of (0, 0))
      (h := PresentedGroup.of (0, 1)) (PresentedGroup.toGroup hf) (by simpa [f] using hAB))
  rw [hR, show 6 * k + 9 = (6 * (k + 1 + 1) - 6) + 3 by omega, Nat.cast_add] at h
  exact Cardinal.eq_of_add_eq_add_right h Cardinal.natCast_lt_aleph0

universe u v

/-- The transcendence degree of the character ring depends only on the group. -/
theorem trdeg_characterRing_of_mulEquiv {G : Type u} {H : Type v} [Group G] [Group H] {n : ℕ}
    (e : G ≃* H) (h : Algebra.trdeg ℂ (characterRing G) = n) :
    Algebra.trdeg ℂ (characterRing H) = n := by
  obtain ⟨φ, hφ⟩ := exists_injective_characterRing_of_mulEquiv e
  obtain ⟨ψ, hψ⟩ := exists_injective_characterRing_of_mulEquiv e.symm
  have h1 := lift_trdeg_le_of_injective φ hφ
  have h2 := lift_trdeg_le_of_injective ψ hψ
  rw [h, Cardinal.lift_natCast] at h1 h2
  exact Cardinal.lift_injective ((le_antisymm h1 h2).trans (Cardinal.lift_natCast n).symm)

end Canon.CharacterVariety

end
