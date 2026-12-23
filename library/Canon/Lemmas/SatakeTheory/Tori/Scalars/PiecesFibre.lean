import Canon.Lemmas.SatakeTheory.Tori.Scalars.ConstantColours
import Canon.Lemmas.SatakeTheory.Unique.Linear.DoubledFibre

/-!
# The fibre over the colours of an operator and its scalars

In a family over the factorisation operad whose fibres over tuples are the products of those over
the colours, the fibre over the colours of an operator whose scalars are base colours is the product
of those over the colours and over the scalars.

## Main results

* `SatakeTheory.splitsFibre_keepPiece`
-/

universe w

open CategoryTheory SSet InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
  FactorisationOperad

noncomputable section

namespace SatakeTheory

/-- The colours of an operator, and its scalars as base colours. -/
def piece : Fin 2 → (HeckeActionOperad.{w} ⥤ FactorisationOperad.{w})
  | 0 => algebraPart
  | 1 => scalarPart ⋙ constantColours

/-- One of the two is kept. -/
def keepPiece : ∀ i, scalarsAsColours.{w} ⋙ PlainOperator.colours ⟶ piece i
  | 0 => forgetBase
  | 1 => dropColours

namespace WithBase

variable {P Q : FactorisationOperad.{w}}

/-- A position of the colours that are kept is one of all colours. -/
lemma positionMap_partialMap {f : Fin P.index.card → Option (Fin Q.index.card)} {hc hf hs}
    {a : Fin P.index.card} {b : Fin Q.index.card} (h : f a = some b) :
    positionMap P a ≫ eqToHom (congrArg single (hc a b h)) =
      partialMap f hc hf hs ≫ positionMap Q b := by
  refine BesideBase.positionMap_comp_eqToHom (hc a b h) (funext fun a' => ?_)
    (fun a' c h' i => ?_) fun c j a' a'' h' => ?_
  · change (f a').bind (positionIndex b) = positionIndex a a'
    rcases h' : f a' with _ | b'
    · exact (if_neg fun e => nomatch h'.symm.trans ((congrArg f e).trans h)).symm
    · by_cases e : a' = a
      · obtain rfl : b' = b := Option.some_injective _ (h'.symm.trans ((congrArg f e).trans h))
        exact (if_pos rfl).trans (if_pos e).symm
      · exact (if_neg fun e' => e (hf _ _ _ (h'.trans (congrArg some e')) h)).trans (if_neg e).symm
  · obtain ⟨b', hb, hc'⟩ := exists_of_comp_eq_some h'
    exact congrArg Fin.val (compLabel_eq (partialMap f hc hf hs) (positionMap Q b) hb hc' i)
  · obtain ⟨-, -, ⟨_, _, _, _, _, _, h'⟩ | ⟨_, _, _, _, h'⟩⟩ := h' <;> exact h'

lemma positionMap_forget (P : FactorisationOperad.{w}) (s : ℕ) (a : Fin P.index.card) :
    positionMap (withBase P s) (Fin.castAdd s a) ≫ eqToHom (congrArg single (colour_left a)) =
      forget P s ≫ positionMap P a :=
  positionMap_partialMap (kept_left a)

lemma positionMap_drop (P : FactorisationOperad.{w}) {s : ℕ} (i : Fin s) :
    positionMap (withBase P s) (Fin.natAdd _ i) ≫ eqToHom (congrArg single (colour_right i)) =
      drop P s ≫ positionMap (constantColours.obj (FinPtd.of s)) i := by
  rw [drop]
  exact positionMap_partialMap (Q := constantColours.obj (FinPtd.of s)) (b := i) (dropped_right i)

end WithBase

open WithBase

variable {M : SSet.{w}} {q : M ⟶ nerve FactorisationOperad.{w}} (X : HeckeActionOperad.{w})

/-- A position of a piece among all positions. -/
def piecePosition : (Σ i, Fin ((piece i).obj X).index.card) →
    Fin (X.points.index.card + X.scalars.card)
  | ⟨0, a⟩ => Fin.castAdd X.scalars.card (show Fin X.points.index.card from a)
  | ⟨1, i⟩ => Fin.natAdd X.points.index.card (show Fin X.scalars.card from i)

lemma bijective_piecePosition : Function.Bijective (piecePosition X) := by
  refine ⟨?_, fun p => ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    match i, j, a, b, h with
    | 0, 0, a, b, h => exact congrArg (Sigma.mk 0) (Fin.castAdd_injective _ _ h)
    | 0, 1, a, b, h => exact absurd h (castAdd_ne_natAdd _ _)
    | 1, 0, a, b, h => exact absurd h.symm (castAdd_ne_natAdd _ _)
    | 1, 1, a, b, h => exact congrArg (Sigma.mk 1) (Fin.natAdd_injective _ _ h)
  · induction p using Fin.addCases with
    | left a => exact ⟨⟨0, a⟩, rfl⟩
    | right i => exact ⟨⟨1, i⟩, rfl⟩

lemma colour_piecePosition : ∀ x : Σ i, Fin ((piece i).obj X).index.card,
    (withBase X.points X.scalars.card).colour (piecePosition X x) = ((piece x.1).obj X).colour x.2
  | ⟨0, a⟩ => colour_left (P := X.points) a
  | ⟨1, i⟩ => colour_right (P := X.points) (s := X.scalars.card) i

/-- **The fibre over the colours of an operator and its scalars as base colours** is the product of
those over the colours and over the scalars. -/
theorem splitsFibre_keepPiece (hq : IsCoCartesianFibration q)
    (h : ∀ Y : FactorisationOperad.{w}, SplitsFibre q (positionMap Y)) :
    SplitsFibre q fun i => (keepPiece i).app X :=
  SplitsFibre.of_comp hq (fun i => h ((piece i).obj X)) (h (withBase X.points X.scalars.card))
    (Equiv.ofBijective _ (bijective_piecePosition X))
    (fun x => eqToIso (congrArg single (colour_piecePosition X x)))
    fun
      | ⟨0, a⟩ => positionMap_forget X.points X.scalars.card a
      | ⟨1, i⟩ => positionMap_drop X.points i

end SatakeTheory
