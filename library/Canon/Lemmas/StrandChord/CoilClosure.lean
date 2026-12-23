/-
The closure of the image of the coil braid, with framing.
-/
import Canon.Lemmas.StrandChord.AllChords
import Canon.Lemmas.StrandChord.ClosureExpChord
import Canon.Lemmas.StrandChord.MarkovCabling
import Canon.Lemmas.StrandChord.ZigzagGlue

/-!
# The closure of the coil, with framing

The coil `σ_0 σ_1 ⋯ σ_{m-1}` on `m + 1` strands closes to an unknot with `m` kinks: each of its
crossings is a stabilisation.  In the braid representation of an associator `Φ`, whose zigzag
has the inverse `ν`, a stabilisation of the braid costs a factor `R_ii = exp (t_ii / 2)` under
the closure, where `t_ii` is the chord with both end points on the strand `i`
(`StrandChord.BraidRep.closurePerm_component_braidRep_inclSucc_mul` and
`StrandChord.BraidRep.glue_braidRep_σ_mul_pull_inverse_zigzag`).  In the space of chord diagrams on a
circle in which isolated chords are kept this factor comes out of the closure as `exp (Θ / 2)`,
and one gets, term by term,

`closure (image of the coil * ν cabled on m + 1 strands) = closure (ν * exp (m t / 2))`,

where `t` is the isolated chord on one strand.

* `StrandChord.BraidRep.toPerm_coil`: the permutation of the coil is the rotation of the
  strands.
* `StrandChord.BraidRep.closurePerm_component_braidRep_coil`: the closure of the image of the
  coil.
-/

noncomputable section

namespace StrandChord

open CompletedChordAlgebra ChordDiagram Braid BraidGroup

namespace BraidRep

/-- The permutation of the coil on `m + 1` strands moves every strand one place up, and the
last strand to the first place. -/
theorem val_toPerm_coil (m : ℕ) (x : Fin (m + 1)) :
    (toPerm (m + 1) (coil m) x).val = if x.val = m then 0 else x.val + 1 := by
  induction m with
  | zero =>
    have hx : x.val = 0 := by omega
    rw [if_pos hx]
    omega
  | succ m ih =>
    have key := toPerm_inclSucc_mul_adjSwap (coil m) (Fin.last m) rfl
    have e : toPerm (m + 2) (coil (m + 1)) =
        toPerm (m + 1 + 1) (inclSucc (m + 1) (coil m)) * adjSwap (m + 1 + 1) (Fin.last m) := by
      rw [coil_succ, map_mul, toPerm_σ]
    rw [e]
    obtain ⟨h1, h2, h3⟩ := key
    rcases Fin.eq_castSucc_or_eq_last x with ⟨y, rfl⟩ | rfl
    · by_cases hy : y = Fin.last m
      · subst hy
        rw [h2]
        simp
      · rw [h1 y hy, Fin.val_castSucc, ih y, Fin.val_castSucc]
        have hy' : y.val ≠ m := fun hh => hy (Fin.ext hh)
        have hy'' : y.val ≠ m + 1 := by omega
        rw [if_neg hy', if_neg hy'']
    · rw [h3, Fin.val_castSucc, ih, if_pos (Fin.val_last m), if_pos (Fin.val_last (m + 1))]

/-- The permutation of the coil on `m + 1` strands is the rotation of the strands. -/
theorem toPerm_coil (m : ℕ) : toPerm (m + 1) (coil m) = finRotate (m + 1) := by
  ext x
  rw [val_toPerm_coil, coe_finRotate]
  by_cases hx : x = Fin.last m
  · rw [if_pos hx, if_pos (by rw [hx]; rfl)]
  · rw [if_neg hx, if_neg (fun hh : x.val = m => hx (Fin.ext hh))]

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- **The closure of the image of the coil.**  Let `ν` be the inverse of the zigzag of an
associator and `t` the isolated chord on one strand.  The closure along the permutation of the
coil `σ_0 ⋯ σ_{m-1}` of its image under the braid representation of the associator times `ν`
cabled along all of the `m + 1` strands is the closure of `ν * exp (m t / 2)`, term by term: each
crossing of the coil is a stabilisation and gives a factor `exp (t / 2)`. -/
theorem closurePerm_component_braidRep_coil (h : IsAssociator R Φ) (m k : ℕ) (x₀ : Fin (m + 1)) :
    ChordAlgebra.closurePerm R (toPerm (m + 1) (coil m)) x₀
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin (m + 1))) k
          ((braidRep h (m + 1) (coil m)).left.val *
            pull R (fun _ => some 0) (Ring.inverse (zigzag R Φ)))) =
      ChordAlgebra.closure R [0]
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 1)) k
          (Ring.inverse (zigzag R Φ) * GradedCompletion.exp
            (algebraMap ℚ R ((m : ℚ) / 2) • ofDiagram R (Diagram.chord (0 : Fin 1) 0)))) := by
  induction m generalizing k with
  | zero =>
    have e1 : (fun _ : Fin 1 => some (0 : Fin 1)) = some :=
      funext fun c => by rw [Fin.fin_one_eq_zero c]
    have e2 : toPerm (0 + 1) (coil 0) = 1 := by rw [coil_zero, map_one]
    have e3 : x₀ = 0 := Fin.fin_one_eq_zero x₀
    rw [e2, e3, ChordAlgebra.closurePerm_one_fin_one, coil_zero, map_one,
      SemidirectProduct.one_left, Units.val_one, one_mul, e1, pull_some, Nat.cast_zero, zero_div,
      map_zero, zero_smul, GradedCompletion.exp_zero, mul_one]
  | succ m ih =>
    set ν := Ring.inverse (zigzag R Φ) with hν
    -- the last crossing is a stabilisation
    have hstab := closurePerm_component_braidRep_inclSucc_mul h (coil m) (Fin.last m) rfl
      (σ (n := m + 2) (Fin.last m)) (toPerm_σ _)
      (C := pull R (fun _ => some 0) ν) (fun s => permute_pull_const R 0 s ν) x₀ 0 k
    rw [← coil_succ] at hstab
    -- the factor `R_ii` of the stabilisation, moved to the first strand by the coil
    have hperm : permute R (toPerm (m + 1) (coil m))
        ((rMatrix R (Fin.last m) (Fin.last m)).val * pull R (fun _ => some 0) ν) =
          pull R (fun _ => some 0) ν * GradedCompletion.exp
            (algebraMap ℚ R 2⁻¹ • ofDiagram R (Diagram.chord (0 : Fin (m + 1)) 0)) := by
      have e1 : permute R (toPerm (m + 1) (coil m)) (rMatrix R (Fin.last m) (Fin.last m)).val =
          GradedCompletion.exp (halfChord R (0 : Fin (m + 1)) 0) := by
        have e2 : toPerm (m + 1) (coil m) (Fin.last m) = 0 := by
          rw [toPerm_coil, finRotate_last]
        rw [← e2, ← permute_halfChord_self]
        exact pull_rMatrix R _ _ _
      rw [map_mul, permute_pull_const, e1]
      exact ((commute_pull_const R 0 ν _).eq).symm
    rw [hstab, glue_glueLast_braidRep_σ_mul h (glue_braidRep_σ_mul_pull_inverse_zigzag h) (m + 1)
      (Fin.last m) rfl, hperm, ← mul_assoc, closurePerm_component_mul_exp_smul_chord]
    have hc : algebraMap ℚ R (((m + 1 : ℕ) : ℚ) / 2) =
        algebraMap ℚ R ((m : ℚ) / 2) + algebraMap ℚ R 2⁻¹ := by
      rw [← map_add]
      congr 1
      push_cast
      ring
    rw [hc, closure_component_mul_exp_add_smul_chord]
    exact Finset.sum_congr rfl fun p _ => by rw [ih p.1 0]

end BraidRep

end StrandChord
