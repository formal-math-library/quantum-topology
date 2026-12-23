import Canon.Lemmas.StatementNotions.Supercohomology.EvenCells.Phases
import Canon.Lemmas.StatementNotions.Supercohomology.TrivialisedCocycles

/-!
# The cocycles of even cells

Even cells of a context of super vector spaces have a cocycle of Gu and Wen: the parities of their
associators, and the phases of the even cells of words at each vertex.

## Main definitions

* `StatementNotions.EvenCells.cocycle`: the cocycle.

## Main results

* `StatementNotions.EvenCells.cocycle_map`: morphisms do not change the cocycle.
* `StatementNotions.EvenCells.cocycle_restrict`: it restricts to subsets of the vertices.
-/

open CategoryTheory HigherFusion TensorCat

noncomputable section

namespace StatementNotions

open FurtherProofs

variable {ι κ : Type}

/-- The values of the central functor as names. -/
def VertexNames.values (X : CentralCat.{0, 0} ℂ ι (SuperVec ℂ).1) (t : ι) :
    VertexNames X t (smallObj ℂ) :=
  ⟨fun a => (X.central.fn t).obj (smallObj ℂ a), fun _ => Iso.refl _⟩

theorem cancel_phases {G : Type*} [CommGroup G] {p q r s t u : G} (h : u * u = 1) :
    p / q * r / s * t / (t * r * p / (s * q) * u) = u := by
  rw [div_eq_iff_eq_mul, mul_comm u, mul_assoc, h]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_one]
  simp only [mul_comm, mul_left_comm, mul_assoc]

namespace EvenCells

variable {X Y : CentralCat.{0, 0} ℂ ι (SuperVec ℂ).1} (c : EvenCells X superLines.line)
  (hX : ∀ t, (X.central.fn t).IsEquivalence)

theorem isLine_words (t : ι) :
    WordCells.IsLine (c.words (.values X t) (hX t)) fun a b d => c.parity a b d t :=
  c.word_mul_words _ (hX t)

/-- The phases at a vertex. -/
def phaseAt (t : ι) : ι → ι → ι → ι → ℂˣ := (c.isLine_words hX t).phase

/-- The phases at two vertices. -/
theorem phaseAt_eq (t f a b d e : ι) : c.phaseAt hX f a b d e =
    c.phaseAt hX t a b d e * c.phaseAt hX t a b e f * c.phaseAt hX t b d e f /
      (c.phaseAt hX t a b d f * c.phaseAt hX t a d e f) *
        (-1) ^ (c.parity a b d e * c.parity a e f t + c.parity b d e f * c.parity a b f t +
          c.parity a b d t * c.parity d e f t).val := by
  have hp : (c.words (.values X t) (hX t)).parity = c.parity := c.parity_words _ _
  have h := c.words_eq_atVertex (.values X t) (hX t) (.values X f) (hX f)
  have h' : WordCells.IsLine ((c.words (.values X t) (hX t)).atVertex (WordCells.lineNames f))
      fun a b d => (c.words (.values X t) (hX t)).parity a b d f := by
    rw [← h, hp]
    exact c.isLine_words hX f
  have e₁ := (c.isLine_words hX f).phase_congr h' h (by rw [hp])
  refine (congrFun₂ (congrFun₂ e₁ a b) d e).trans
    (((c.isLine_words hX t).phase_atVertex h' a b d e).trans ?_)
  rw [hp]
  rfl

/-- The cocycle of Gu and Wen of even cells. -/
def cocycle : GuWenCocycle ι where
  line := c.parity
  phase a b d e t := c.phaseAt hX t a b d e
  line_coboundary a b d e t := by
    have h := (c.isLine_words hX t).parity_eq a b d e
    rw [parity_words] at h
    rw [h]
    exact CharTwo.add_self_eq_zero _
  phase_coboundary a b d e f t := by
    rw [c.phaseAt_eq hX t f]
    refine (cancel_phases (by rw [← mul_pow, neg_one_mul, neg_neg, one_pow])).trans ?_
    refine congrArg (fun x : ZMod 2 => (-1 : ℂˣ) ^ x.val) ?_
    rw [Supercocycle.cupOneSelf]
    ring

/-- Morphisms do not change the cocycle. -/
theorem cocycle_map (Φ : X ⟶ Y) (hY : ∀ t, (Y.central.fn t).IsEquivalence) :
    (c.map Φ).cocycle hY = c.cocycle hX := by
  refine GuWenCocycle.ext rfl ?_
  funext a b d e t
  exact congrFun₂ (congrFun₂ (((c.map Φ).isLine_words hY t).phase_congr (c.isLine_words hX t)
    ((words_eq _ _ _ _).trans (c.words_map (.values X t) (hX t) Φ (hY t))) rfl) a b) d e

/-- The cocycle of a restriction. -/
theorem cocycle_restrict (f : κ → ι) :
    (c.restrict f).cocycle (fun t => hX (f t)) = (c.cocycle hX).pullback f := by
  refine GuWenCocycle.ext rfl ?_
  funext a b d e t
  have h : WordCells.IsLine ((c.words (.values X (f t)) (hX (f t))).restrict f)
      fun a b d => c.parity (f a) (f b) (f d) (f t) :=
    fun a b d => c.isLine_words hX (f t) (f a) (f b) (f d)
  exact (congrFun₂ (congrFun₂ (((c.restrict f).isLine_words (fun t => hX (f t)) t).phase_congr h
    (c.words_restrict f (.values X (f t)) (hX (f t))).symm rfl) a b) d e).trans
      ((c.isLine_words hX (f t)).phase_restrict f h a b d e)

end EvenCells

end StatementNotions
