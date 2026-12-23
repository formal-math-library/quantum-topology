import Canon.Lemmas.Soergel.Singular.PieceBound
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.ColouredHomology

/-!
# The coloured homology in all degrees

For all degrees, the coloured triply graded homology of a closable word is the homology of the
complex of the parts of one weight of the `ℓ`-adic cohomology of its closed webs. For some degrees
both sides vanish: the Hochschild degree is not negative, and the weights are even.

## Main definitions

* `WebsterWilliamson.colourTwist μ w`: the sum of the products of the colours of the letters.

## Main results

* `WebsterWilliamson.LevelWebs.nonempty_colouredHomology_equiv_closed`
-/

universe w

open CategoryTheory StatementNotions.EtaleCohomology Soergel Soergel.Singular

noncomputable section

namespace WebsterWilliamson

open QuotientStack

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)}

variable (μ w) in
/-- The sum of the products of the colours of the two strands, over all letters of a word. -/
def colourTwist : ℕ :=
  ∑ t : Fin w.length, endColours (w.take t) μ (lo n w[t].1) * endColours (w.take t) μ (hi n w[t].1)

theorem Levels.shift_add_colourTwist (I : Levels μ w) : I.shift + colourTwist μ w =
    ∑ t, ((I t : ℤ) ^ 2 - if w[t].2 then -(I t : ℤ) else I t) := by
  rw [shift, degree, Finset.sum_sub_distrib, Finset.sum_sub_distrib, colourTwist]
  push_cast
  ring

/-- The internal degrees of the units have the same parity. -/
theorem Levels.even_shift_add_colourTwist (I : Levels μ w) : Even (I.shift + colourTwist μ w) := by
  rw [I.shift_add_colourTwist]
  refine Finset.even_sum _ fun t _ ↦ ?_
  split_ifs
  · rw [sub_neg_eq_add, sq, ← mul_add_one]
    exact Int.even_mul_succ_self _
  · rw [sq, ← mul_sub_one]
    exact Int.even_mul_pred_self _

theorem QuotientStack.FlagTheory.subsingleton_closed {k R : Type} [Field k] [CommRing R]
    (T : FlagTheory.{w} k R) (I : Levels μ w)
    (h : Subsingleton (T.H (((LevelWebs.closed.flagsAt LevelWebs.closingEdge).web I).stack k))) :
    Subsingleton (T.H ((LevelWebs.closed.web I).stack k)) :=
  @Function.Injective.subsingleton _ _ _ (T.injective_pull_fromFlagsAt
    (W := LevelWebs.closed.web I) (LevelWebs.closingEdge.set I)) h

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {K : Type} [Field K] [CharZero K] [Algebra ℤ_[ℓ] K] {b a v p : ℤ}
  {ε : ℕ} (hε : ε ≤ 1)

theorem weightGrading_piece_eq_bot (h : Odd (p - a)) (S : QuotientStack k) :
    (c.weightGrading b hε K v a).piece S p = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hy ↦ eq_zero_of_weightComponent c hε fun m ↦
    (mem_weightGrading_iff c hε).1 hy m fun h' ↦ by
      rw [← h', add_sub_cancel_right] at h
      exact Int.not_odd_iff_even.2 (even_two_mul _) h

/-- The weights of the cohomology of the closed webs are even, and not less than the one of the
lowest degree. -/
theorem subsingleton_weightTheory_closed (hv : Even v → v < ε - 2 * b) (I : Levels μ w) :
    Subsingleton ((c.weightTheory b hε K v).H ((LevelWebs.closed.web I).stack k)) :=
  (c.weightTheory b hε K v).subsingleton_closed I
    (((LevelWebs.isClosing_closing I).map k).subsingleton_weightTheory c
      ((LevelWebs.isOpen_flagsAt_outerEdges I).isOverOpenWeb k) hε hv)

variable (K)

include c in
/-- The internal degrees of the coloured homology have the same parity. -/
theorem subsingleton_colouredHomology_of_odd (h : endColours w μ = μ) (i l : ℤ)
    (hp : Odd (p + colourTwist μ w)) : Subsingleton (colouredHomology K μ w h i p l) := by
  obtain hl | hl := lt_or_ge l 0
  · exact GradedBimoduleComplex.subsingleton_termwiseHomology_of_lt _ _ _ (.inl hl) _ _
  · obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hl
    obtain ⟨e⟩ := LevelWebs.nonempty_colouredHomology_equiv_cohomology c K h i p l
    have := subsingleton_levelHomology (P := fun I ↦ (c.cohomologyGrading K l).piece
      ((LevelWebs.closed.web I).stack k)) (f := (LevelWebs.closed : LevelWebs μ w).letterMap
        (c.pivotImage K l)) (p := p) (b := i) fun I ↦ weightGrading_piece_eq_bot c _ ?_ _
    · exact e.toEquiv.subsingleton
    · have := I.even_shift_add_colourTwist
      grind

/-- **The coloured homology in all degrees** is the homology of the parts of one weight of the
cohomology of the closed webs. -/
theorem LevelWebs.nonempty_colouredHomology_equiv_closed (h : endColours w μ = μ) (i : ℤ) {l : ℤ}
    (ha : a = l + ε) (hb : 2 * b + v = a) (hp : p + colourTwist μ w = v) :
    Nonempty (colouredHomology K μ w h i p l ≃ₗ[K] (closed : LevelWebs μ w).homology
      (c.weightPivotImage b K hε v) (c.weightGrading b hε K v a) p i) := by
  by_cases hv : Even v ∧ 0 ≤ l
  · obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hv.2
    exact nonempty_colouredHomology_equiv_weight c K h i p hε ha hb hv.1
  · have h₁ : Subsingleton (colouredHomology K μ w h i p l) := by
      obtain hl | hl := lt_or_ge l 0
      · exact GradedBimoduleComplex.subsingleton_termwiseHomology_of_lt _ _ _ (.inl hl) _ _
      · exact subsingleton_colouredHomology_of_odd c K h i l
          (hp ▸ Int.not_even_iff_odd.1 (hv ⟨·, hl⟩))
    have h₂ (I : Levels μ w) := subsingleton_weightTheory_closed c (K := K) (b := b) (v := v) hε
      (fun h ↦ by have := mt (And.intro h) hv; omega) I
    have := subsingleton_levelHomology (P := fun I ↦ (c.weightGrading b hε K v a).piece
      ((closed.web I).stack k)) (f := (closed : LevelWebs μ w).letterMap
        (c.weightPivotImage b K hε v)) (p := p) (b := i) fun I ↦ Subsingleton.elim _ _
    exact ⟨.ofSubsingleton _ _⟩

end WebsterWilliamson
