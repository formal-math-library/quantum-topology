/-
Compressing a surface until every disc beside it has a null rim.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.LakeCount
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.RimNull
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.Segments
import Canon.Lemmas.LowDimensionalTopology.Tower.TrackedNormal

/-!
# Compressions of a surface

A surface is normalised, compressed along a disc with a rim that is not null, normalised again,
and so on. The complexity falls at each compression, so there are no more compressions than twice
the points, and the last surface is tracked by the first within one explicit bound.

## Main results

* `NormalSurfaces.Knottedness.flagComplexity_le_two_mul_card`: a bound on the complexity.
* `PatternedComplex.Pattern.exists_tracked_of_producer`: the compressions.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles FlagSurface FlagMove

/-- The complexity is at most twice the flags. -/
theorem flagComplexity_le_two_mul_card {Φ : Type*} [Finite Φ] (r₀ r₁ r₂ : Perm Φ) :
    flagComplexity r₀ r₁ r₂ ≤ 2 * Nat.card Φ := by
  classical
  have := Fintype.ofFinite Φ
  have := Fintype.ofFinite (Quotient (flagSetoid r₀ r₁ r₂))
  have hone : ∀ q : Quotient (flagSetoid r₀ r₁ r₂), (1 - classEuler r₀ r₁ r₂ q.out).toNat ≤
      2 * (Finset.univ.filter fun x => Quotient.mk _ x = q).card := fun q => by
    have e : (Finset.univ.filter fun x => Quotient.mk (flagSetoid r₀ r₁ r₂) x = q).card =
        Nat.card (Component r₀ r₁ r₂ q.out) := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
      refine congrArg Finset.card (Finset.ext fun x => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun h => Quotient.exact (q.out_eq.trans h.symm),
        fun h => (Quotient.sound h).symm.trans q.out_eq⟩
    have hpos : 0 < Nat.card (Component r₀ r₁ r₂ q.out) :=
      Nat.card_pos_iff.2 ⟨⟨⟨q.out, Setoid.refl' (flagSetoid r₀ r₁ r₂) q.out⟩⟩, inferInstance⟩
    have hle : numCircles (componentPerm₀ r₀ r₁ r₂ q.out) (componentPerm₂ r₀ r₁ r₂ q.out) ≤
        Nat.card (Component r₀ r₁ r₂ q.out) :=
      Nat.card_le_card_of_surjective _ Quotient.mk_surjective
    rw [e, classEuler, FlagSurface.eulerChar]
    omega
  rw [flagComplexity, finsum_eq_sum_of_fintype]
  refine (Finset.sum_le_sum fun q _ => hone q).trans ?_
  rw [← Finset.mul_sum, Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← Finset.card_eq_sum_card_fiberwise fun x _ => Finset.mem_univ _]

namespace PatternedComplex.Pattern

open LowDimensionalTopology.Tower

variable {C : PatternedComplex}

/-- **Compressions, tracked.** Let every two-sided surface of complexity at most that of `P`
whose curves cross every edge once have either a property or a disc of boundedly many points
beside it whose rim is not null. Then `P` tracks such a surface with the property, within a bound
read off the iterates of the bound on the discs. -/
theorem exists_tracked_of_producer (hC : C.IsSpherical) (hmark : ∀ d, C.mark d = false)
    {F : ℕ → ℕ} (hF : Monotone F) (Good : ∀ Q : C.Pattern, (Point Q.count → Bool) → Prop)
    (P : C.Pattern) {s : Point P.count → Bool} (hs : P.IsCoorientation s) {W : ℕ}
    (hW : (fun n => n + 2 * F n)^[P.complexity] (Fintype.card (Point P.count)) ≤ W)
    (hprod : ∀ (Q : C.Pattern) (t : Point Q.count → Bool), Q.IsCoorientation t →
      Q.complexity ≤ P.complexity →
      (∀ d (i j : Fin (Q.count d)), Q.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j) →
      Good Q t ∨ ∃ (D : (C.cut Q).Pattern) (b : Bool), IsCompressor D t b ∧ D.IsDisc ∧
        ¬ IsRimNull D ∧ Fintype.card (Point D.count) ≤ F (Fintype.card (Point Q.count))) :
    ∃ (Q : C.Pattern) (t : Point Q.count → Bool), Q.IsCoorientation t ∧ Good Q t ∧
      (∀ d (i j : Fin (Q.count d)), Q.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j) ∧
      (∀ d, C.kind d ≠ .glued → Q.count d ≤ P.count d) ∧
      Q.complexity ≤ P.complexity ∧ Fintype.card (Point Q.count) ≤ W ∧
      IsTrackedWithin Q ((64 * (W + C.size + 1)) ^
        ((P.complexity + 1) * ((2 * C.size + 7) * (W + 5)))) s t := by
  set a := 64 * (W + C.size + 1) with ha
  set e := (2 * C.size + 7) * (W + 5) with he
  let G : ℕ → ℕ := fun n => n + 2 * F n
  have hG : Monotone G := fun m n hmn => Nat.add_le_add hmn (Nat.mul_le_mul_left 2 (hF hmn))
  have hid : id ≤ G := fun n => Nat.le_add_right n (2 * F n)
  suffices ∀ k (R : C.Pattern) (u : Point R.count → Bool), R.IsCoorientation u →
      R.complexity ≤ k → k ≤ P.complexity → G^[k] (Fintype.card (Point R.count)) ≤ W →
      ∃ (Q : C.Pattern) (t : Point Q.count → Bool), Q.IsCoorientation t ∧ Good Q t ∧
        (∀ d (i j : Fin (Q.count d)), Q.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j) ∧
        (∀ d, C.kind d ≠ .glued → Q.count d ≤ R.count d) ∧
        Q.complexity ≤ k ∧ Fintype.card (Point Q.count) ≤ W ∧
        IsTrackedWithin Q (a ^ ((k + 1) * e)) u t from
    this _ P s hs le_rfl le_rfl hW
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro R u hu hk hkP hkW
    have hRW : Fintype.card (Point R.count) ≤ W :=
      le_trans (Function.id_le_iterate_of_id_le hid k _) hkW
    obtain ⟨Q, t, ht, -, hQR, hcount, honce, htr⟩ := exists_tracked_edgeOnce hC R hu
    have hQcard : Fintype.card (Point Q.count) ≤ Fintype.card (Point R.count) := by
      simp only [Fintype.card_sigma, Fintype.card_fin]
      exact Finset.sum_le_sum fun d _ => hcount d
    have h₁ : IsTrackedWithin Q (a ^ ((2 * C.size + 4) * (W + 1))) u t :=
      htr.mono ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by omega))))
    rcases hprod Q t ht (by omega) honce with hgood | ⟨D, b, hD, hdisc, hess, hbound⟩
    · refine ⟨Q, t, ht, hgood, honce, fun d _ => hcount d, by omega, hQcard.trans hRW, h₁.mono ?_⟩
      refine Nat.pow_le_pow_right (by omega) ?_
      refine le_trans ?_ (Nat.le_mul_of_pos_left e k.succ_pos)
      exact Nat.mul_le_mul (by omega) (by omega)
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 :=
      ⟨k - 1, by have := hD.complexity_compressed_lt hdisc hmark hess; omega⟩
    have hcompl := hD.complexity_compressed_lt hdisc hmark hess
    have hnext : Fintype.card (Point hD.compressed.count) ≤ G (Fintype.card (Point R.count)) :=
      hD.card_compressed_le.trans (Nat.add_le_add hQcard
        (Nat.mul_le_mul_left 2 (hbound.trans (hF hQcard))))
    rw [Function.iterate_succ_apply] at hkW
    obtain ⟨S, v, hv, hgood, hSonce, hSlake, hSk, hSW, htr'⟩ := ih j (by omega) hD.compressed
      hD.compressedSide hD.isCoorientation_compressedSide (by omega) (by omega)
      ((hG.iterate j hnext).trans hkW)
    have hG' : G (Fintype.card (Point R.count)) ≤ W :=
      le_trans (Function.id_le_iterate_of_id_le hid j _) hkW
    have hDW : 2 * Fintype.card (Point D.count) ≤ W :=
      le_trans (Nat.mul_le_mul_left 2 (hbound.trans (hF hQcard)))
        ((Nat.le_add_left _ _).trans hG')
    have hcut : Fintype.card Q.CutDart = C.size + 3 * Fintype.card (Point Q.count) := by
      rw [Fintype.card_congr Q.cutDartEquiv, Fintype.card_sum, Fintype.card_sum,
        Fintype.card_sigma, Fintype.card_sigma]
      simp only [Fintype.card_fin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, mul_one]
      omega
    have h₂ : IsTrackedWithin hD.compressed (a ^ (W + 8)) t hD.compressedSide :=
      (hD.isTrackedWithin_compressed_of_isDisc hdisc).mono
        ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    refine ⟨S, v, hv, hgood, hSonce,
      fun d hd => (hSlake d hd).trans ((hD.count_compressed_le hd).trans (hcount d)), by omega, hSW,
      ((h₁.trans_pow (by omega) h₂).trans_pow (by omega) htr').mono
        (Nat.pow_le_pow_right (by omega) ?_)⟩
    simp only [he]
    ring_nf
    omega

end PatternedComplex.Pattern

end NormalSurfaces.Knottedness
