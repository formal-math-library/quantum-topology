/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.WeightedCechExact
import Canon.Lemmas.OblomkovRozansky.Markov.TorsorContraction

/-!
# Clearing the roots of a first row in a weight

Where a factorisation of zero has no roots of a first row in its differential and these roots act
as translations, a fixed cochain of some weight whose total has none of these roots differs by the
total of one of the next weight from one without them: from the top down a translation primitive
is projected to that weight.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `MatrixFactorization.EquivariantFactorization.rowTruncation`: the part with many such roots.

## Main results

* `MatrixFactorization.EquivariantFactorization.exists_clearing`.
-/

noncomputable section

open LocalizedCech

namespace MatrixFactorization.EquivariantFactorization

open BorelSpace Root

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
  {S : BorelSpace G R₀ (n + 1) ℓ} {F : S.Point → ℂ} (Q : MixedFactorization S F) (k : Fin ℓ)

/-- The part of a fixed cochain with at least `d` roots of the first row of a copy. -/
def rowTruncation (d : ℕ) : Module.End ℂ (S.fixedCochains Q.rep) where
  toFun m := ⟨fun T => if d ≤ (firstRowPart k T).card then m.1 T else 0,
    Q.mem_fixedCochains_of_fixedMaps fun T => by
      split_ifs
      · exact Q.mem_fixedMaps_of_mem_fixedCochains m.2 T
      · exact zero_mem _⟩
  map_add' m m' := Subtype.ext (funext fun T => by
    show (if _ then (m.1 + m'.1) T else _) = (if _ then m.1 T else _) + if _ then m'.1 T else _
    split_ifs <;> simp)
  map_smul' a m := Subtype.ext (funext fun T => by
    show (if _ then (a • m.1) T else _) = a • if _ then m.1 T else _
    split_ifs <;> simp)

theorem rowTruncation_apply (d : ℕ) (m : S.fixedCochains Q.rep) (T : Finset (Root (n + 1) ℓ)) :
    (Q.rowTruncation k d m).1 T = if d ≤ (firstRowPart k T).card then m.1 T else 0 :=
  rfl

/-- The truncation commutes with the torus and the parity. -/
theorem rowTruncation_fixedAction (d : ℕ) (x : ScaledTorus (n + 1) ℓ × ℤˣ)
    (m : S.fixedCochains Q.rep) :
    Q.rowTruncation k d (Q.fixedAction x m) = Q.fixedAction x (Q.rowTruncation k d m) := by
  obtain ⟨s, v⟩ := x
  refine Subtype.ext (funext fun T => ?_)
  rcases Int.units_eq_one_or v with rfl | rfl
  · rw [rowTruncation_apply, Q.fixedAction_one_right, Q.fixedAction_one_right, formsAction_apply,
      formsAction_apply, rowTruncation_apply]
    split_ifs
    · rfl
    · rw [map_zero, smul_zero]
  · rw [rowTruncation_apply, Q.fixedAction_neg_one, Q.fixedAction_neg_one, formsAction_apply,
      formsAction_apply]
    funext z
    simp only [Pi.smul_apply, mapRep_apply, Forms.totalSign, rowTruncation_apply]
    split_ifs <;> simp [Forms.totalSign]

/-- A form without roots of a first row whose total has none is killed by them. -/
theorem lie_firstRow_eq_zero (hdiff : ∀ A, (firstRowPart k A).Nonempty → Q.diff A = 0)
    {r : Finset (Root (n + 1) ℓ) → S.Point → Q.carrier}
    (hr0 : ∀ T, (firstRowPart k T).Nonempty → r T = 0)
    (hcl : ∀ T, (firstRowPart k T).Nonempty → Q.total r T = 0) {T : Finset (Root (n + 1) ℓ)}
    (hT : ¬(firstRowPart k T).Nonempty) (j : Fin n) : S.lie Q.rep (firstRow k j) (r T) = 0 := by
  have hjT : firstRow k j ∉ T := fun h => hT ⟨_, mem_firstRowPart.2 ⟨h, rfl, rfl⟩⟩
  have hne : (firstRowPart k (insert (firstRow k j) T)).Nonempty :=
    ⟨_, mem_firstRowPart.2 ⟨Finset.mem_insert_self _ _, rfl, rfl⟩⟩
  have h := hcl _ hne
  rw [Q.total_apply_of_firstRowPart hdiff (d := 0)
    (fun T' hT' => hr0 T' (Finset.card_pos.1 hT')) (Finset.card_pos.2 hne)] at h
  funext y
  have h' := congrFun h y
  rw [rowDifferential_apply, Finset.sum_eq_single j, Finset.erase_insert hjT,
    Pi.zero_apply] at h'
  · exact (smul_eq_zero.1 h').resolve_left fun h0 => by
      simpa [h0] using Forms.shuffle_mul_self {firstRow k j} T
  · intro i hi hij
    have := Finset.mem_filter.1 hi
    exact absurd ((Finset.mem_insert.1 this.2).resolve_right fun h =>
      hT ⟨_, mem_firstRowPart.2 ⟨h, rfl, rfl⟩⟩) ((firstRow k).injective.ne hij)
  · refine fun h => (h ?_).elim
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩

variable {ι : Type} (c : S.CoverFamily ι) {u : Fin n → S.Point → ℂ}

/-- **Clearing the roots of a first row.** -/
theorem exists_clearing (hu : ∀ j, u j ∈ S.leftInvariants)
    (hshift : ∀ i j t z,
      u i ((rootSubgroup (firstRow k j) t : EquivGroup G (n + 1) ℓ)⁻¹ • z) =
        u i z + if i = j then t else 0)
    (hdiff : ∀ A, (firstRowPart k A).Nonempty → Q.diff A = 0)
    (hsq : (Q.cechModule c).differential * (Q.cechModule c).differential = 0)
    {v : ScaledTorus (n + 1) ℓ × ℤˣ →* ℂˣ} {b : (Q.cechModule c).carrier}
    (hb : b ∈ (Q.cechModule c).weightSpace v)
    (hcl : ∀ T, (firstRowPart k T).Nonempty → Q.total b.1 T = 0) :
    ∃ h ∈ (Q.cechModule c).weightSpace (v * degreeCharacter (n + 1) ℓ (-1)),
      ∀ T, (firstRowPart k T).Nonempty → (b - (Q.cechModule c).differential h).1 T = 0 := by
  suffices key : ∀ d : ℕ, ∀ b ∈ (Q.cechModule c).weightSpace v,
      (∀ T, d < (firstRowPart k T).card → b.1 T = 0) →
      (∀ T, (firstRowPart k T).Nonempty → Q.total b.1 T = 0) →
      ∃ h ∈ (Q.cechModule c).weightSpace (v * degreeCharacter (n + 1) ℓ (-1)),
        ∀ T, (firstRowPart k T).Nonempty → (b - (Q.cechModule c).differential h).1 T = 0 from
    key n b hb (fun T hT => absurd (card_firstRowPart_le k T) (not_le.2 hT)) hcl
  intro d
  induction d with
  | zero => exact fun b _ hb _ => ⟨0, Submodule.zero_mem _, fun T hT => by
      rw [map_zero, sub_zero]
      exact hb T (Finset.card_pos.2 hT)⟩
  | succ d ih =>
    intro b hb hbd hcl
    obtain ⟨h₀, hh₀, hh₀d, hh₀e⟩ := Q.exists_rowDifferential_eq k hu hshift (d := d) b.2
      fun T hT => by
        rw [← Q.total_apply_of_firstRowPart hdiff hbd (by omega)]
        exact hcl T (Finset.card_pos.1 (by omega))
    let h₁ : (Q.cechModule c).carrier := ⟨h₀, hh₀⟩
    let trunc : Module.End ℂ (Q.cechModule c).carrier := Q.rowTruncation k (d + 1)
    have hact : ∀ x m, trunc ((Q.cechModule c).action x m) =
        (Q.cechModule c).action x (trunc m) := fun x m => Q.rowTruncation_fixedAction k (d + 1) x m
    have happ : ∀ (m : (Q.cechModule c).carrier) T, d < (firstRowPart k T).card →
        (trunc m).1 T = m.1 T := fun m T hT => if_pos (Nat.succ_le_of_lt hT)
    set v' := v * degreeCharacter (n + 1) ℓ (-1) with hv'
    let p := weightProjection (Q.cechModule c).iSup_weightVectors (toCharacter v') h₁
    have hpmem : p ∈ (Q.cechModule c).weightSpace v' := weightProjection_mem _ _ _
    have htop : trunc ((Q.cechModule c).differential p) = trunc b := by
      have e₁ : trunc ((Q.cechModule c).differential h₁) = trunc b :=
        Subtype.ext (funext fun T => by
          show (if d + 1 ≤ (firstRowPart k T).card then Q.total h₀ T else 0) =
            if d + 1 ≤ (firstRowPart k T).card then b.1 T else 0
          split_ifs with hT
          swap; · rfl
          rw [Q.total_apply_of_firstRowPart hdiff
            (fun T' hT' => hh₀d T' (Nat.ne_of_gt hT')) (Nat.lt_of_succ_le hT)]
          rcases Nat.lt_or_eq_of_le hT with hlt | heq
          · rw [hbd T hlt]
            funext z
            rw [rowDifferential_apply]
            refine Finset.sum_eq_zero fun j hj => ?_
            rw [hh₀d _ ?_, lie_zero, Pi.zero_apply, smul_zero]
            rw [show firstRowPart k (T.erase (firstRow k j)) =
                (firstRowPart k T).erase (firstRow k j) from Finset.filter_erase _ _ _,
              Finset.card_erase_of_mem
                (mem_firstRowPart (k := k).2 ⟨(Finset.mem_filter.1 hj).2, rfl, rfl⟩)]
            omega
          · exact hh₀e T heq.symm)
      have hint := (WeightedModule.intertwinesUpTo_differential
        (Q.cechModule c)).map_weightProjection (Q.cechModule c).iSup_weightVectors
        (Q.cechModule c).iSup_weightVectors (toCharacter v') h₁
      rw [LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply,
        show toCharacter (degreeCharacter (n + 1) ℓ (-1))⁻¹ * toCharacter v' = toCharacter v from
          MonoidHom.ext fun x => by simp [hv', mul_comm]] at hint
      rw [show (Q.cechModule c).differential p = _ from hint,
        map_weightProjection (Q.cechModule c).iSup_weightVectors
          (Q.cechModule c).iSup_weightVectors trunc hact, e₁,
        ← map_weightProjection (Q.cechModule c).iSup_weightVectors
          (Q.cechModule c).iSup_weightVectors trunc hact,
        weightProjection_of_mem _ hb]
    obtain ⟨h, hh, hhe⟩ := ih (b - (Q.cechModule c).differential p)
      (sub_mem hb ((Q.cechModule c).differential_mem_weightSpace hpmem))
      (fun T hT => by
        show b.1 T - ((Q.cechModule c).differential p).1 T = 0
        exact sub_eq_zero.2 ((happ b T hT).symm.trans
          ((congrFun (congrArg Subtype.val htop) T).symm.trans (happ _ T hT))))
      (fun T hT => by
        have e : (Q.cechModule c).differential (b - (Q.cechModule c).differential p) =
            (Q.cechModule c).differential b := by
          rw [map_sub, ← Module.End.mul_apply, hsq, LinearMap.zero_apply, sub_zero]
        exact (congrFun (congrArg Subtype.val e) T).trans (hcl T hT))
    refine ⟨p + h, add_mem hpmem hh, fun T hT => ?_⟩
    rw [map_add, ← sub_sub]
    exact hhe T hT

end MatrixFactorization.EquivariantFactorization
