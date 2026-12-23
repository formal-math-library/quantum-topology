import Canon.Lemmas.StatementNotions.Supercohomology.EvenCells.CompleteInvariants

/-!
# The value of even cells

The cocycle of Gu and Wen is a complete invariant of even cells: it determines their even cells of
words, and each cocycle belongs to even cells of words.

## Main definitions

* `StatementNotions.evenValue`: the cocycles of even cells, as an invariant of contexts with cells.
* `StatementNotions.WordCells.ofCocycle`: the even cells of words of a cocycle.

## Main results

* `StatementNotions.isWeakEquivalence_evenValue`: contexts with even cells are equivalent to cocycles.
-/

open CategoryTheory HigherFusion HigherCat TensorCat

noncomputable section

namespace StatementNotions

variable {ι : Type}

namespace WordCells

variable (y : GuWenCocycle ι) (t : ι)

/-- The even cells of words that have a given cocycle, as seen from a vertex. -/
def ofCocycle : WordCells ι :=
  (existsUnique_phase (fun a b d => y.line a b d t) fun a b d e => y.phase a b d e t).choose

theorem isLine_ofCocycle : (ofCocycle y t).IsLine fun a b d => y.line a b d t :=
  (existsUnique_phase _ _).choose_spec.1.choose

theorem phase_ofCocycle :
    (isLine_ofCocycle y t).phase = fun a b d e => y.phase a b d e t :=
  (existsUnique_phase _ _).choose_spec.1.choose_spec

theorem parity_ofCocycle : (ofCocycle y t).parity = y.line := by
  funext a b d e
  refine ((isLine_ofCocycle y t).parity_eq a b d e).trans (CharTwo.add_eq_zero.1 ?_)
  exact y.line_coboundary a b d e t

theorem cocycle_ofCocycle :
    (ofCocycle y t).cocycle (fun _ => isEquivalence_superWords ℂ) = y := by
  refine GuWenCocycle.ext (parity_ofCocycle y t) ?_
  funext a b c d f
  have h := (ofCocycle y t).isLine_words (fun _ => isEquivalence_superWords ℂ) f
  have e := ((ofCocycle y t).words_eq (.values _ f) (isEquivalence_superWords ℂ)
    (lettersAt f)).trans (EvenCells.words_words _)
  have h' : IsLine ((ofCocycle y t).atVertex (lineNames f))
      fun a b d => (ofCocycle y t).parity a b d f := e ▸ h
  refine (congrFun₂ (congrFun₂ (h.phase_congr h' e rfl) a b) c d).trans
    (((isLine_ofCocycle y t).phase_atVertex h' a b c d).trans ?_)
  have e₁ : Supercocycle.cupOneSelf y.line a b c d f t = y.line a b c d * y.line a d f t +
      y.line b c d f * y.line a b f t + y.line a b c t * y.line c d f t := by
    rw [Supercocycle.cupOneSelf]
    ring
  rw [phase_ofCocycle, parity_ofCocycle, ← e₁]
  exact div_right_inj.1 ((cancel_phases (by rw [← mul_pow, neg_one_mul, neg_neg, one_pow])).trans
    (y.phase_coboundary a b c d f t).symm)

end WordCells

/-- The even cells of words belong to the cocycle. -/
theorem EvenCells.words_eq_ofCocycle {X : CentralCat.{0, 0} ℂ ι (SuperVec ℂ).1}
    (c : EvenCells X superLines.line) (hX : ∀ t, (X.central.fn t).IsEquivalence) {t : ι}
    (N : VertexNames X t (smallObj ℂ)) :
    c.words N (hX t) = WordCells.ofCocycle (c.cocycle hX) t :=
  (c.words_eq N (hX t) (.values X t)).trans ((WordCells.existsUnique_phase _ _).unique
    ⟨c.isLine_words hX t, rfl⟩
      ⟨WordCells.isLine_ofCocycle _ t, WordCells.phase_ofCocycle (c.cocycle hX) t⟩)

/-- The cocycles of even cells do not change along morphisms. -/
def evenValue : (evenCells superLines.line).Invariant guWen where
  app {_ X} c := ⟨c.down.cocycle X.2.1⟩
  push {_ X Y} f c := congrArg ULift.up (c.down.cocycle_map X.2.1 f.1.1 Y.2.1)
  pull {_ _} φ {X} c := congrArg ULift.up (c.down.cocycle_restrict X.2.1 φ.unop.toOrderHom)

/-- **Contexts with even cells are equivalent to cocycles of Gu and Wen.** -/
theorem isWeakEquivalence_evenValue : IsWeakEquivalence evenValue.map :=
  isWeakEquivalence_map_of_words evenValue (fun _ y => .ofCocycle y.down 0)
    (fun _ y => congrArg ULift.up (WordCells.cocycle_ofCocycle y.down 0))
    fun _ X => X.even.words_eq_ofCocycle X.isSuper (X.names 0)

end StatementNotions
