/-
The cabling identity for the inverse of the zigzag of an associator.
-/
import Canon.Lemmas.StrandChord.ClosureHilbert90
import Canon.Lemmas.StrandChord.CoilClosure

/-!
# The cabling identity for the inverse of the zigzag of an associator

Let `ν` be the inverse of the zigzag of an associator `Φ`, an element of the completed algebra of
chord diagrams on one strand, and `t` the chord with both end points on this strand.  For every
`n ≥ 1`, the closure of `ν * exp (t / 2n)`, cabled so that `n` strands lie over the one strand
and closed along the rotation of the `n` strands, is the closure of `ν * exp (n t / 2)`, term by
term:

`closure (Δ⁽ⁿ⁾ (ν * exp (t / 2n))) = closure (ν * exp (n t / 2))`.

This is the identity (14) of Bar-Natan, Le and Thurston for the Kontsevich integral of the
unknot: the `n`-th cable of the unknot with framing `1 / n` is the unknot with framing `n`.

The cable of `exp (t / 2n)` is `exp (∑ t_ii / 2n) * exp (∑_{i<j} t_ij / n)`.  The first factor
comes out of the closure as `exp (Θ / 2)`.  The second factor `r` is central, fixed by the
permutations, and its power `n` is the image of the full twist, that is of the power `n` of the
coil `σ_0 ⋯ σ_{n-2}`; by the twisted conjugacy of `StrandChord.closurePerm_component_mul_eq_of_prod_eq`
it can be replaced under the closure by the image of the coil, whose closure is
`StrandChord.BraidRep.closurePerm_component_braidRep_coil`.

* `StrandChord.closurePerm_pull_inverse_zigzag_mul_exp`: the cabling identity.
-/

noncomputable section

namespace StrandChord

open CompletedChordAlgebra ChordDiagram Braid BraidGroup SemidirectProduct

namespace BraidRep

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- The term of degree `0` of the image of a braid under the braid representation of an
associator is the unit. -/
theorem component_zero_val_left_braidRep (h : IsAssociator R Φ) (n : ℕ) (β : BraidGroup n) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) 0
      ((braidRep h n β).left.val) = 1 := by
  obtain ⟨w, rfl⟩ := BraidGroup.mk_surjective n β
  rw [← FreeGroup.mk_toWord (x := w)]
  generalize w.toWord = u
  induction u with
  | nil =>
    have e : (FreeGroup.mk [] : FreeGroup (Fin (n - 1))) = 1 := FreeGroup.one_eq_mk.symm
    rw [e, map_one, map_one, SemidirectProduct.one_left, Units.val_one]
    exact GradedCompletion.component_zero_one
  | cons a u ih =>
    obtain ⟨i, b⟩ := a
    rw [val_left_braidRep_mk_cons, GradedCompletion.component_zero_mul,
      component_zero_letter n h, one_mul]
    unfold permute
    rw [component_pull, ih, map_one]

omit [Algebra ℚ R] in
/-- The part in the completed algebra of a power of an element of the semidirect product of the
units of the completed algebra with the permutations of the strands: the product of the images
of the part of the element under the powers of its permutation. -/
theorem val_left_pow {ι : Type*} [DecidableEq ι] [Fintype ι]
    (g : (CompletedChordAlgebra R ι)ˣ ⋊[permAut R ι] Equiv.Perm ι) (k : ℕ) :
    ((g ^ k).left).val =
      ((List.range k).map fun i => permute R (g.right ^ i) g.left.val).prod := by
  induction k with
  | zero => rw [pow_zero, SemidirectProduct.one_left, Units.val_one, List.range_zero,
      List.map_nil, List.prod_nil]
  | succ k ih =>
    rw [pow_succ', SemidirectProduct.mul_left, Units.val_mul, prod_map_permute_pow_succ, ← ih]
    rfl

end BraidRep

open BraidRep

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- **The cabling identity for the inverse of the zigzag of an associator.**  Let `ν` be the
inverse of the zigzag of an associator and `t` the isolated chord on one strand.  The closure
along the rotation of `m + 1` strands of the element `ν * exp (t / (2 (m + 1)))`, cabled along
all of the `m + 1` strands, is the closure of `ν * exp ((m + 1) t / 2)`, term by term. -/
theorem closurePerm_pull_inverse_zigzag_mul_exp (h : IsAssociator R Φ) (m k : ℕ) :
    ChordAlgebra.closurePerm R (finRotate (m + 1)) 0
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin (m + 1))) k
          (pull R (fun _ : Fin (m + 1) => some (0 : Fin 1))
            (Ring.inverse (zigzag R Φ) * GradedCompletion.exp
              (algebraMap ℚ R (2 * (m + 1 : ℚ))⁻¹ • ofDiagram R (Diagram.chord (0 : Fin 1) 0))))) =
      ChordAlgebra.closure R [0]
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 1)) k
          (Ring.inverse (zigzag R Φ) * GradedCompletion.exp
            (algebraMap ℚ R ((m + 1 : ℚ) / 2) • ofDiagram R (Diagram.chord (0 : Fin 1) 0)))) := by
  have hm : (m + 1 : ℚ) ≠ 0 := by positivity
  set ν := Ring.inverse (zigzag R Φ) with hν
  set q : R := algebraMap ℚ R (2 * (2 * (m + 1 : ℚ))⁻¹) with hq
  set A : CompletedChordAlgebra R (Fin (m + 1)) := q • allChords R (m + 1) with hA
  set Δν : CompletedChordAlgebra R (Fin (m + 1)) :=
    pull R (fun _ : Fin (m + 1) => some (0 : Fin 1)) ν with hΔν
  have hA0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin (m + 1))) 0 A = 0 := by
    rw [hA, map_smul, component_zero_allChords, smul_zero]
  have hAc : ∀ x, Commute A x := fun x => (commute_allChords R x).smul_left q
  -- the full twist and the twisted conjugacy
  set r : CompletedChordAlgebra R (Fin (m + 1)) := GradedCompletion.exp A with hr
  have hr0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin (m + 1))) 0 r = 1 :=
    GradedCompletion.component_zero_exp A
  have hrc : ∀ x, Commute r x := fun x => GradedCompletion.commute_exp_left hA0 (hAc x)
  have hrτ : permute R (finRotate (m + 1)) r = r := by
    have e : permute R (finRotate (m + 1)) r =
        GradedCompletion.exp (permute R (finRotate (m + 1)) A) :=
      GradedCompletion.map_exp (ChordAlgebra.pull R _) (ChordAlgebra.pull_mem_degreePart R _) _
    rw [e, hA, map_smul, permute_allChords]
  have hrpow : r ^ (m + 1) = GradedCompletion.exp (allChords R (m + 1)) := by
    rw [hr, ← GradedCompletion.exp_nsmul hA0, hA, ← smul_assoc]
    have e : (m + 1) • q = (1 : R) := by
      rw [hq, nsmul_eq_mul, ← map_natCast (algebraMap ℚ R), ← map_mul, ← map_one (algebraMap ℚ R)]
      congr 1
      push_cast
      field_simp
    rw [e, one_smul]
  have hN : ((List.range (m + 1)).map fun i =>
      permute R (finRotate (m + 1) ^ i) (braidRep h (m + 1) (coil m)).left.val).prod =
        r ^ (m + 1) := by
    have h1 := val_left_pow (braidRep h (m + 1) (coil m)) (m + 1)
    have h2 : (braidRep h (m + 1) (coil m)).right = finRotate (m + 1) := by
      rw [← toPerm_coil]
      exact right_braidRepOfPair h.isBraidingPair (m + 1) _
    rw [h2, ← map_pow, left_braidRep_coil_pow] at h1
    rw [hrpow, h1]
  have hcore : ∀ i, ChordAlgebra.closurePerm R (finRotate (m + 1)) 0
      (GradedCompletion.component (ChordAlgebra.degreePart R (Fin (m + 1))) i (Δν * r)) =
        ChordAlgebra.closure R [0]
          (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 1)) i
            (ν * GradedCompletion.exp
              (algebraMap ℚ R ((m : ℚ) / 2) • ofDiagram R (Diagram.chord (0 : Fin 1) 0)))) := by
    intro i
    rw [(commute_pull_const R 0 ν r).eq,
      ← closurePerm_component_mul_eq_of_prod_eq (finRotate (m + 1))
        (braidRep h (m + 1) (coil m)).left.val r Δν
        (component_zero_val_left_braidRep h (m + 1) (coil m)) hr0 hrc hrτ
        (fun x => commute_pull_const R 0 ν x) (permute_pull_const R 0 _ ν) hN 0 i,
      ← toPerm_coil]
    exact closurePerm_component_braidRep_coil h m i 0
  -- the two sides
  have hc₂ : algebraMap ℚ R ((m + 1 : ℚ) / 2) =
      algebraMap ℚ R ((m : ℚ) / 2) + algebraMap ℚ R 2⁻¹ := by
    rw [← map_add]
    congr 1
    ring
  have hsplit : pull R (fun _ : Fin (m + 1) => some (0 : Fin 1))
      (ν * GradedCompletion.exp
        (algebraMap ℚ R (2 * (m + 1 : ℚ))⁻¹ • ofDiagram R (Diagram.chord (0 : Fin 1) 0))) =
      Δν * r * GradedCompletion.exp (algebraMap ℚ R (2 * (m + 1 : ℚ))⁻¹ •
        ∑ a : Fin (m + 1), ofDiagram R (Diagram.chord a a)) := by
    rw [map_mul, pull_const_exp_smul_chord_self, mul_assoc, (hrc _).eq]
  rw [hsplit, closurePerm_component_mul_exp_smul_sum_chord, hc₂,
    closure_component_mul_exp_add_smul_chord]
  have hθ : algebraMap ℚ R (2 * (m + 1 : ℚ))⁻¹ •
      ((Finset.univ : Finset (Fin (m + 1))).card • Space.of R theta) =
        algebraMap ℚ R 2⁻¹ • Space.of R theta := by
    rw [Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul R (m + 1), smul_smul]
    congr 1
    rw [← map_natCast (algebraMap ℚ R), ← map_mul]
    congr 1
    push_cast
    field_simp
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hcore p.1, hθ]

end StrandChord
