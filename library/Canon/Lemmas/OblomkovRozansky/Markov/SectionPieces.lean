/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.Markov.CrossingPieces
import Canon.Lemmas.OblomkovRozansky.Markov.SectionPiece

/-!
# The pieces beside the crossing

What stands beside the crossing on the row space is filtered by the closure beside the two
exterior powers of one rank less: below the one with the first coordinate, above the one without.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.sectionPiece`, `OblomkovRozansky.Markov.sectionPieceSplit`,
  `OblomkovRozansky.Markov.sectionPieceCharacter`: the pieces, the splitting and the characters;
  `OblomkovRozansky.Markov.sectionPieceZero`, `OblomkovRozansky.Markov.sectionPieceSplitZero` in
  the power `0`.

## Main results

* `OblomkovRozansky.Markov.isRowPieces_sectionSplit`,
  `OblomkovRozansky.Markov.isRowPieces_sectionSplitZero`.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace

namespace OblomkovRozansky.Markov

variable {m b k : ℕ}

/-! ### Conjugated operators -/

/-- The hypotheses on a factor from the parity and the operators before conjugation. -/
theorem isRowPieces_of_field {M : Type} [AddCommGroup M] [Module ℂ M]
    {ρ : Representation ℂ (EquivGroup Unit (m + 2) 1) M} {σ : Module.End ℂ M}
    {F : Finset (Root (m + 2) 1) → RowPoint m → M →ₗ[ℂ] M}
    {P : Fin b → MixedFactorization (restrictedSpace (m + 1)) fun _ => 0}
    {Ψ : M ≃ₗ[ℂ] (∀ j, (P j).carrier)} {χ : Fin b → ScaledTorus (m + 2) 1 → ℂˣ}
    {a : Fin b → ℕ} (r : ℕ)
    (hlow : ∀ h j j' x, j' < j → Ψ (ρ h (Ψ.symm (Pi.single j x))) j' = 0)
    (htorus : ∀ s j x, Ψ (ρ (torusIncl Unit (m + 2) 1 s) (Ψ.symm (Pi.single j x))) =
      Pi.single j ((χ j s : ℂ) • (rowPullback (P j)).rep (torusIncl Unit (m + 2) 1 s) x))
    (hroot : ∀ q t j x, Ψ (ρ (rootSubgroup q t) (Ψ.symm (Pi.single j x))) j =
      (rowPullback (P j)).rep (rootSubgroup q t) x)
    (hsign : ∀ j x, Ψ (σ (Ψ.symm (Pi.single j x))) =
      Pi.single j ((-1 : ℂ) ^ a j • (P j).sign x))
    (hfield : ∀ T z j x, Ψ (F T z (Ψ.symm (Pi.single j x))) =
      Pi.single j ((rowPullback (P j)).diff T z x)) :
    IsRowPieces ρ σ (fun T z => (σ ^ r) ∘ₗ F T z ∘ₗ (σ ^ r)) P Ψ χ a r := by
  have hpow : ∀ (k : ℕ) j x, (σ ^ k) (Ψ.symm (Pi.single j x)) =
      Ψ.symm (Pi.single j (((-1 : ℂ) ^ a j) ^ k • ((P j).sign ^ k) x)) := by
    intro k j x
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, ← Ψ.symm_apply_apply (σ _), hsign, map_smul,
        smul_smul, pow_succ' ((P j).sign), Module.End.mul_apply, pow_succ, mul_comm]
  refine ⟨hlow, htorus, hroot, hsign, fun T z j x => ?_⟩
  show Ψ ((σ ^ r) (F T z ((σ ^ r) (Ψ.symm (Pi.single j x))))) = _
  rw [hpow, ← Ψ.symm_apply_apply (F T z _), hfield, hpow, Ψ.apply_symm_apply, map_smul, map_smul,
    smul_smul, ← mul_pow, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_pow, one_smul]

/-! ### The characters on the roots -/

theorem borelEntry_rootSubgroup {n : ℕ} (k : Fin n) (a : Root n 1) (t : ℂ) :
    borelEntry k ((rootSubgroup (G := Unit) a t).2.1 0) = 1 := by
  refine Units.ext ?_
  have hne : ¬(a.row = k ∧ a.col = k) := fun e => a.row_lt_col.ne (e.1.trans e.2.symm)
  have hc : a.copy = 0 := Subsingleton.elim _ _
  simp [borelEntry, rootSubgroup, hc, transvection, Matrix.single, hne]

theorem cornerCharacter_rootSubgroup {n : ℕ} (r : Root (n + 1) 1) (t : ℂ) :
    cornerCharacter n (rootSubgroup r t) = 1 := by
  show ((rootSubgroup (G := Unit) r t).2.2.1 * borelEntry 0 ((rootSubgroup r t).2.1 0))⁻¹ = 1
  rw [borelEntry_rootSubgroup, show (rootSubgroup (G := Unit) r t).2.2.1 = 1 from rfl, one_mul,
    inv_one]

theorem sectionTwist_rootSubgroup {n : ℕ} (r : Root (n + 1) 1) (t : ℂ) :
    sectionTwist n (rootSubgroup r t) = 1 := by
  have h₁ : strongProj (GL (Fin (n + 1)) ℂ) (n + 1) 2 (closureHom (n + 1) (rootSubgroup r t)) =
      ((borelTransvection r.row r.col r.row_lt_col t : GL (Fin (n + 1)) ℂ), 1, 1) := by
    rw [closureHom_rootSubgroup, map_mul, map_mul, strongProj_rootSubgroup,
      strongProj_rootSubgroup, mul_one, mul_one]
    refine Prod.ext rfl (Prod.ext (funext fun k => funext fun i => ?_) rfl)
    simp [strongProj, copyEntry, BorelSpace.groupIncl]
  have h₂ : closureCharacter n (dropHom Unit n 1 (rootSubgroup r t)) = 1 := by
    by_cases hr : r.row = 0
    · rw [dropHom_rootSubgroup_zero hr, map_one]
    · obtain ⟨c, row, col, h⟩ := r
      obtain ⟨row, rfl⟩ := Fin.exists_succ_eq.2 hr
      obtain ⟨col, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt h)
      rw [show (⟨c, row.succ, col.succ, h⟩ : Root (n + 1) 1) =
        (⟨c, row, col, Fin.succ_lt_succ_iff.1 h⟩ : Root n 1).succ from rfl,
        dropHom_rootSubgroup_succ, closureCharacter_rootSubgroup]
  simp only [sectionTwist, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.comp_apply, h₁, h₂]
  simp [bottomRatio, torusEntry, copyEntry_strongIncl, scaleCharacter, muCharacter]

/-! ### The pieces -/

variable (X : MixedFactorization (configurationSpace (m + 1) 2) (potential (m + 1)))

/-- The pieces: below with the first coordinate, above without. -/
abbrev sectionPiece (k : ℕ) :
    Fin 2 → MixedFactorization (restrictedSpace (m + 1)) fun _ => 0 :=
  ![closurePiece X k, closurePiece X (k + 1)]

/-- The splitting along the pieces. -/
def sectionPieceSplit (k : ℕ) :
    TraceCoefficient X (k + 1) ≃ₗ[ℂ] (∀ j, (sectionPiece X k j).carrier) :=
  sectionSplit X k ≪≫ₗ LinearEquiv.prodComm ℂ (closurePiece X (k + 1)).carrier
      (closurePiece X k).carrier ≪≫ₗ
    (LinearEquiv.piFinTwo ℂ fun j => (sectionPiece X k j).carrier).symm

variable (m) in
/-- The characters of the pieces. -/
def sectionPieceCharacter (j : Fin 2) (s : ScaledTorus (m + 2) 1) : ℂˣ :=
  sectionTwist (m + 1) (torusIncl Unit (m + 2) 1 s) *
    ![cornerCharacter (m + 1) (torusIncl Unit (m + 2) 1 s), 1] j

/-- The piece of the power `0`. -/
abbrev sectionPieceZero : Fin 1 → MixedFactorization (restrictedSpace (m + 1)) fun _ => 0 :=
  fun _ => closurePiece X 0

/-- The splitting in the power `0`. -/
def sectionPieceSplitZero :
    TraceCoefficient X 0 ≃ₗ[ℂ] (∀ j, (sectionPieceZero X j).carrier) :=
  sectionSplitZero X ≪≫ₗ (LinearEquiv.funUnique (Fin 1) ℂ (closurePiece X 0).carrier).symm

theorem sectionPieceSplit_apply_zero (w : TraceCoefficient X (k + 1)) :
    sectionPieceSplit X k w 0 = (sectionSplit X k w).2 :=
  rfl

theorem sectionPieceSplit_apply_one (w : TraceCoefficient X (k + 1)) :
    sectionPieceSplit X k w 1 = (sectionSplit X k w).1 :=
  rfl

theorem sectionPieceSplit_ext {f g : ∀ j, (sectionPiece X k j).carrier} (h₀ : f 0 = g 0)
    (h₁ : f 1 = g 1) : f = g :=
  funext (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)

theorem sectionSplit_symm_single_zero (x : (sectionPiece X k 0).carrier) :
    sectionSplit X k ((sectionPieceSplit X k).symm (Pi.single 0 x)) =
      ((0 : (closurePiece X (k + 1)).carrier), (x : (closurePiece X k).carrier)) :=
  Prod.ext
    ((sectionPieceSplit_apply_one X _).symm.trans (by
      rw [LinearEquiv.apply_symm_apply, Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
      rfl))
    ((sectionPieceSplit_apply_zero X _).symm.trans (by
      rw [LinearEquiv.apply_symm_apply, Pi.single_eq_same]))

theorem sectionSplit_symm_single_one (x : (sectionPiece X k 1).carrier) :
    sectionSplit X k ((sectionPieceSplit X k).symm (Pi.single 1 x)) =
      ((x : (closurePiece X (k + 1)).carrier), (0 : (closurePiece X k).carrier)) :=
  Prod.ext
    ((sectionPieceSplit_apply_one X _).symm.trans (by
      rw [LinearEquiv.apply_symm_apply, Pi.single_eq_same]))
    ((sectionPieceSplit_apply_zero X _).symm.trans (by
      rw [LinearEquiv.apply_symm_apply, Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
      rfl))

/-- An operator with no component between the pieces on an element in the lower one. -/
theorem sectionPieceSplit_eq_single_zero {w : TraceCoefficient X (k + 1)}
    {y : (closurePiece X k).carrier} (h : sectionSplit X k w = (0, y)) :
    sectionPieceSplit X k w = Pi.single 0 y :=
  sectionPieceSplit_ext X
    ((sectionPieceSplit_apply_zero X w).trans ((congrArg Prod.snd h).trans
      (Pi.single_eq_same (M := fun j => (sectionPiece X k j).carrier) 0 y).symm))
    ((sectionPieceSplit_apply_one X w).trans ((congrArg Prod.fst h).trans
      (Pi.single_eq_of_ne (M := fun j => (sectionPiece X k j).carrier)
        (show (1 : Fin 2) ≠ 0 by decide) y).symm))

theorem sectionPieceSplit_eq_single_one {w : TraceCoefficient X (k + 1)}
    {y : (closurePiece X (k + 1)).carrier} (h : sectionSplit X k w = (y, 0)) :
    sectionPieceSplit X k w = Pi.single 1 y :=
  sectionPieceSplit_ext X
    ((sectionPieceSplit_apply_zero X w).trans ((congrArg Prod.snd h).trans
      (Pi.single_eq_of_ne (M := fun j => (sectionPiece X k j).carrier)
        (show (0 : Fin 2) ≠ 1 by decide) y).symm))
    ((sectionPieceSplit_apply_one X w).trans ((congrArg Prod.fst h).trans
      (Pi.single_eq_same (M := fun j => (sectionPiece X k j).carrier) 1 y).symm))

theorem sectionShift_torusIncl (s : ScaledTorus (m + 2) 1) :
    sectionShift X k (torusIncl Unit (m + 2) 1 s) = 0 := by
  rw [sectionShift, show torusIncl Unit (m + 2) 1 s = strongIncl Unit (m + 2) 1 ((1 : Unit), s) from
    rfl, cornerShift_strongIncl, map_zero]
  exact TensorProduct.map_zero_right _

/-- **The pieces beside the crossing.** -/
theorem isRowPieces_sectionSplit (k : ℕ) :
    IsRowPieces (sectionRep X (k + 1)) (sectionSign X (k + 1))
      (fun T z => (sectionSign X (k + 1) ^ (m + 1)) ∘ₗ sectionField X (k + 1) T (rowThin z) ∘ₗ
        (sectionSign X (k + 1) ^ (m + 1)))
      (sectionPiece X k) (sectionPieceSplit X k) (sectionPieceCharacter m)
      (fun _ => lowerCount (m + 1)) (m + 1) := by
  refine isRowPieces_of_field (m + 1) ?_ ?_ ?_ ?_ ?_
  · intro h j j' x hlt
    obtain ⟨rfl, rfl⟩ : j = 1 ∧ j' = 0 := by omega
    rw [sectionPieceSplit_apply_zero, sectionSplit_rep, sectionSplit_symm_single_one]
    simp
    rfl
  · intro s
    refine Fin.forall_fin_two.2 ⟨fun x => ?_, fun x => ?_⟩
    · refine sectionPieceSplit_eq_single_zero X ?_
      rw [sectionSplit_rep, sectionSplit_symm_single_zero, sectionShift_torusIncl]
      simp [sectionPieceCharacter, smul_smul]
      rfl
    · refine sectionPieceSplit_eq_single_one X ?_
      rw [sectionSplit_rep, sectionSplit_symm_single_one, sectionShift_torusIncl]
      simp [sectionPieceCharacter]
      rfl
  · intro q t
    refine Fin.forall_fin_two.2 ⟨fun x => ?_, fun x => ?_⟩
    · rw [sectionPieceSplit_apply_zero, sectionSplit_rep, sectionSplit_symm_single_zero]
      simp [sectionTwist_rootSubgroup, cornerCharacter_rootSubgroup]
      rfl
    · rw [sectionPieceSplit_apply_one, sectionSplit_rep, sectionSplit_symm_single_one]
      simp [sectionTwist_rootSubgroup]
      rfl
  · refine Fin.forall_fin_two.2 ⟨fun x => ?_, fun x => ?_⟩
    · refine sectionPieceSplit_eq_single_zero X ?_
      rw [sectionSplit_sign, sectionSplit_symm_single_zero]
      simp
      rfl
    · refine sectionPieceSplit_eq_single_one X ?_
      rw [sectionSplit_sign, sectionSplit_symm_single_one]
      simp
      rfl
  · intro T z
    refine Fin.forall_fin_two.2 ⟨fun x => ?_, fun x => ?_⟩
    · refine sectionPieceSplit_eq_single_zero X ?_
      rw [sectionSplit_field, sectionSplit_symm_single_zero, map_zero]
      rfl
    · refine sectionPieceSplit_eq_single_one X ?_
      rw [sectionSplit_field, sectionSplit_symm_single_one, map_zero]
      rfl

theorem sectionSplitZero_symm_single (x : (closurePiece X 0).carrier) :
    sectionSplitZero X ((sectionPieceSplitZero X).symm (Pi.single 0 x)) = x := by
  show sectionSplitZero X ((sectionSplitZero X).symm ((Pi.single 0 x : Fin 1 → _) default)) = x
  rw [LinearEquiv.apply_symm_apply]
  exact Pi.single_eq_same _ _

/-- **The piece beside the crossing, in the power `0`.** -/
theorem isRowPieces_sectionSplitZero :
    IsRowPieces (sectionRep X 0) (sectionSign X 0)
      (fun T z => (sectionSign X 0 ^ (m + 1)) ∘ₗ sectionField X 0 T (rowThin z) ∘ₗ
        (sectionSign X 0 ^ (m + 1)))
      (sectionPieceZero X) (sectionPieceSplitZero X)
      (fun _ s => sectionTwist (m + 1) (torusIncl Unit (m + 2) 1 s))
      (fun _ => lowerCount (m + 1)) (m + 1) := by
  have hsingle : ∀ {w y}, sectionSplitZero X w = y →
      sectionPieceSplitZero X w = Pi.single 0 y := fun {w y} h =>
    funext fun j => by
      obtain rfl := Subsingleton.elim j 0
      exact h.trans (Pi.single_eq_same (M := fun j => (sectionPieceZero X j).carrier) 0 y).symm
  refine isRowPieces_of_field (m + 1) (fun h j j' x hlt => by omega) ?_ ?_ ?_ ?_
  · intro s j x
    obtain rfl := Subsingleton.elim j 0
    refine hsingle ?_
    rw [sectionSplitZero_rep, sectionSplitZero_symm_single]
    rfl
  · intro q t j x
    obtain rfl := Subsingleton.elim j 0
    show sectionSplitZero X _ = _
    rw [sectionSplitZero_rep, sectionSplitZero_symm_single, sectionTwist_rootSubgroup]
    simp
    rfl
  · intro j x
    obtain rfl := Subsingleton.elim j 0
    refine hsingle ?_
    rw [sectionSplitZero_sign, sectionSplitZero_symm_single]
  · intro T z j x
    obtain rfl := Subsingleton.elim j 0
    refine hsingle ?_
    rw [sectionSplitZero_field, sectionSplitZero_symm_single]

end OblomkovRozansky.Markov
