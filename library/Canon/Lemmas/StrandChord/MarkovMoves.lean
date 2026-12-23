/-
The Markov moves for the closure of the braid representation of an associator.
-/
import Canon.Lemmas.StrandChord.ClosureIsolatedFactor
import Canon.Lemmas.StrandChord.ClosureStabilise
import Canon.Lemmas.StrandChord.MarkovValue

/-!
# The Markov moves for the closure of the braid representation

For the braid representation of an associator, the closure along the permutation of a braid of
the terms of the image of the braid, times a central element that the permutations fix, does not
change under conjugation of the braid (`BraidRep.closurePerm_component_braidRep_conj`).  Under
the addition of a strand and a crossing `γ` of the two last strands it does not change either, in
the space of unframed chord diagrams, as soon as the image of `γ` times the central element,
with the last strand glued below the strand before it, is the central element on one strand less
times a factor whose higher terms are multiples of the chord with both end points on the last
strand (`BraidRep.toReduced_closurePerm_component_braidRep_inclSucc_mul`).
-/

namespace StrandChord

open ChordDiagram

namespace ChordAlgebra

variable (R : Type*) [CommRing R] {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The closure along a permutation that is not one cycle through all the strands is zero. -/
theorem closurePerm_eq_zero {s : Equiv.Perm ι} (hs : ¬ ∀ x y, s.SameCycle x y) (x₀ : ι) :
    closurePerm R s x₀ = 0 := by
  unfold closurePerm
  refine closure_eq_zero R fun h => hs fun x y => ?_
  have hx := Equiv.Perm.sameCycle_inv.mp (Equiv.Perm.sameCycle_of_mem_iterate h x)
  have hy := Equiv.Perm.sameCycle_inv.mp (Equiv.Perm.sameCycle_of_mem_iterate h y)
  exact hx.symm.trans hy

end ChordAlgebra

namespace BraidRep

open CompletedChordAlgebra SemidirectProduct Braid BraidGroup Diagram

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)} {n : ℕ}

/-- **The first Markov move.**  For the braid representation of an associator, the closure along
the permutation of a braid of the term of degree `k` of the image of the braid times a central
element that the permutations fix does not change when the braid is conjugated. -/
theorem closurePerm_component_braidRep_conj (h : IsAssociator R Φ)
    {c : CompletedChordAlgebra R (Fin n)} (hc : ∀ x, Commute c x)
    (hc' : ∀ s : Equiv.Perm (Fin n), permute R s c = c) (α γ : BraidGroup n) (x₀ x₁ : Fin n)
    (k : ℕ) :
    ChordAlgebra.closurePerm R (toPerm n (α⁻¹ * γ * α)) x₀
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) k
          ((braidRep h n (α⁻¹ * γ * α)).left.val * c)) =
      ChordAlgebra.closurePerm R (toPerm n γ) x₁
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) k
          ((braidRep h n γ).left.val * c)) := by
  by_cases hγ : ∀ x y, (toPerm n γ).SameCycle x y
  · rw [ChordAlgebra.closurePerm_basePoint R (toPerm n γ) x₁ x₀]
    exact trace_braidRep_conj h (fun s => ChordAlgebra.closurePerm R s x₀)
      (fun s t _ a b => ChordAlgebra.closurePerm_mul_comm R s t x₀ x₀ a b) hc hc' α γ hγ k
  · rw [ChordAlgebra.closurePerm_eq_zero R hγ,
      ChordAlgebra.closurePerm_eq_zero R (fun h' => hγ ((forall_sameCycle_toPerm_conj α γ).mp h')),
      LinearMap.zero_apply, LinearMap.zero_apply]

/-- **The second Markov move, from the local identity.**  Let `β` be a braid on `n` strands and
`γ` a braid on `n + 1` strands whose permutation exchanges the two last strands, let `C` and
`C'` be elements on `n + 1` and on `n` strands that the permutations fix, and let `F` be an
element on `n` strands whose term of degree `0` is the unit and whose higher terms are multiples
of the chord with both end points on the last strand.  If the image of `γ` times `C`, with the
last strand glued below the strand before it, is `F * C'`, then, in the space of unframed chord
diagrams, the closure of the terms of the image of `β γ` times `C` is the closure of the terms
of the image of `β` times `C'`. -/
theorem toReduced_closurePerm_component_braidRep_inclSucc_mul (h : IsAssociator R Φ)
    (β : BraidGroup n) (i : Fin n) (hi : i.val + 1 = n) (γ : BraidGroup (n + 1))
    (hγ : toPerm (n + 1) γ = adjSwap (n + 1) i) {C : CompletedChordAlgebra R (Fin (n + 1))}
    (hC : ∀ s : Equiv.Perm (Fin (n + 1)), permute R s C = C)
    {C' : CompletedChordAlgebra R (Fin n)} (hC' : ∀ s : Equiv.Perm (Fin n), permute R s C' = C')
    {F : CompletedChordAlgebra R (Fin n)}
    (hF0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) 0 F = 1)
    (hF : ∀ d, d ≠ 0 → ∃ y : ChordAlgebra R (Fin n),
      GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) d F =
        ChordAlgebra.of R (Fin n) (chord i i) * y)
    (hK : glue R (glueLast i) (fun _ => false) ((braidRep h (n + 1) γ).left.val * C) = F * C')
    (x₀ : Fin (n + 1)) (x₁ : Fin n) (k : ℕ) :
    Space.toReduced R 1 (ChordAlgebra.closurePerm R (toPerm (n + 1) (inclSucc n β * γ)) x₀
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin (n + 1))) k
          ((braidRep h (n + 1) (inclSucc n β * γ)).left.val * C))) =
      Space.toReduced R 1 (ChordAlgebra.closurePerm R (toPerm n β) x₁
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) k
          ((braidRep h n β).left.val * C'))) := by
  rw [closurePerm_component_braidRep_inclSucc_mul h β i hi γ hγ hC x₀ x₁ k, hK,
    map_mul (permute R (toPerm n β)), hC', ← mul_assoc]
  refine toReduced_closurePerm_component_mul_mul R _ x₁ ?_ ?_ _ _ k
  · show GradedCompletion.component _ 0 (pull R (fun a => some ((toPerm n β).symm a)) F) = 1
    rw [component_pull, hF0, map_one]
  · intro d hd
    obtain ⟨y, hy⟩ := hF d hd
    refine ⟨toPerm n β i, ChordAlgebra.pull R (fun a => some ((toPerm n β).symm a)) y, ?_⟩
    show GradedCompletion.component _ d (pull R (fun a => some ((toPerm n β).symm a)) F) = _
    rw [component_pull, hy, map_mul, ChordAlgebra.pull_perm_of, permute_chord_diag]

/-- **The second Markov move for a positive crossing, from the local identity.**  If the image
of the last generator `σ i` of the braid group on `n + 1` strands times the element `ν` cabled
on all strands, with the last strand glued below the strand before it, is `R_ii` times `ν`
cabled on the `n` strands, then adding a strand and a positive crossing of the two last strands
to a braid on `n` strands does not change the closure of the terms of its image times the
cabled `ν`, in the space of unframed chord diagrams. -/
theorem toReduced_closurePerm_component_braidRep_stabilise (h : IsAssociator R Φ)
    (β : BraidGroup n) (i : Fin n) (hi : i.val + 1 = n) {ν : CompletedChordAlgebra R (Fin 1)}
    (hK : glue R (glueLast i) (fun _ => false)
        ((braidRep h (n + 1) (σ (n := n + 1) i)).left.val * pull R (fun _ => some 0) ν) =
      (rMatrix R i i).val * pull R (fun _ => some 0) ν)
    (x₀ : Fin (n + 1)) (x₁ : Fin n) (k : ℕ) :
    Space.toReduced R 1
        (ChordAlgebra.closurePerm R (toPerm (n + 1) (inclSucc n β * σ (n := n + 1) i)) x₀
          (GradedCompletion.component (ChordAlgebra.degreePart R (Fin (n + 1))) k
            ((braidRep h (n + 1) (inclSucc n β * σ (n := n + 1) i)).left.val *
              pull R (fun _ => some 0) ν))) =
      Space.toReduced R 1 (ChordAlgebra.closurePerm R (toPerm n β) x₁
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) k
          ((braidRep h n β).left.val * pull R (fun _ => some 0) ν))) :=
  toReduced_closurePerm_component_braidRep_inclSucc_mul h β i hi _ (toPerm_σ (n := n + 1) i)
    (fun s => permute_pull_const R 0 s ν) (fun s => permute_pull_const R 0 s ν)
    (component_zero_rMatrix R i i) (fun _ hd => exists_component_rMatrix_diag R i hd) hK x₀ x₁ k

/-- **The second Markov move for a negative crossing, from the local identity.**  If the image
of the inverse of the last generator `σ i` of the braid group on `n + 1` strands times the
element `ν` cabled on all strands, with the last strand glued below the strand before it, is the
inverse of `R_ii` times `ν` cabled on the `n` strands, then adding a strand and a negative
crossing of the two last strands to a braid on `n` strands does not change the closure of the
terms of its image times the cabled `ν`, in the space of unframed chord diagrams. -/
theorem toReduced_closurePerm_component_braidRep_stabilise_inv (h : IsAssociator R Φ)
    (β : BraidGroup n) (i : Fin n) (hi : i.val + 1 = n) {ν : CompletedChordAlgebra R (Fin 1)}
    (hK : glue R (glueLast i) (fun _ => false)
        ((braidRep h (n + 1) (σ (n := n + 1) i)⁻¹).left.val * pull R (fun _ => some 0) ν) =
      ((rMatrix R i i)⁻¹).val * pull R (fun _ => some 0) ν)
    (x₀ : Fin (n + 1)) (x₁ : Fin n) (k : ℕ) :
    Space.toReduced R 1
        (ChordAlgebra.closurePerm R (toPerm (n + 1) (inclSucc n β * (σ (n := n + 1) i)⁻¹)) x₀
          (GradedCompletion.component (ChordAlgebra.degreePart R (Fin (n + 1))) k
            ((braidRep h (n + 1) (inclSucc n β * (σ (n := n + 1) i)⁻¹)).left.val *
              pull R (fun _ => some 0) ν))) =
      Space.toReduced R 1 (ChordAlgebra.closurePerm R (toPerm n β) x₁
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) k
          ((braidRep h n β).left.val * pull R (fun _ => some 0) ν))) :=
  toReduced_closurePerm_component_braidRep_inclSucc_mul h β i hi _ (toPerm_σ_inv (n := n + 1) i)
    (fun s => permute_pull_const R 0 s ν) (fun s => permute_pull_const R 0 s ν)
    (component_zero_rMatrix_inv R i i) (fun _ hd => exists_component_rMatrix_diag_inv R i hd) hK
    x₀ x₁ k

end BraidRep

end StrandChord
