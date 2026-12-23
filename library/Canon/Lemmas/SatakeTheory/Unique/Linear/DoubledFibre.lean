import Canon.Lemmas.SatakeTheory.Existence.Joins.Positions
import Canon.Lemmas.SatakeTheory.Existence.SplitFibre
import Canon.Lemmas.SatakeTheory.Unique.Linear.DoubledTuple

/-!
# The fibre over a tuple beside its base colours

In a family over the factorisation operad whose fibres over tuples are the products of those over
the colours, the fibre over a tuple beside its base colours is the product of those over the base
colours and over the tuple.

## Main results

* `SatakeTheory.BesideBase.splitsFibre_keep`
-/

universe w

open CategoryTheory SSet InfinityCat LanglandsStatement FactorisationOperad

noncomputable section

namespace SatakeTheory.BesideBase

variable {X : FactorisationOperad.{w}}

/-- Maps to the colour at one position are determined by their positions and labels. -/
theorem positionMap_comp_eqToHom {p : Fin X.index.card} {c : FactorisationColour}
    (hc : X.colour p = c) {f : X ⟶ single c}
    (hi : Hom.index (X := X) (Y := single c) f = positionIndex p)
    (hl : ∀ a b h i, (Hom.label (X := X) (Y := single c) f a b h i : ℕ) = i)
    (hb : ∀ b j a a', ¬ Hom.before (X := X) (Y := single c) f b j a a') :
    positionMap X p ≫ eqToHom (congrArg single hc) = f := by
  subst hc
  rw [eqToHom_refl, Category.comp_id]
  exact (hom_ext_of_before hi (fun a b h _ i => Fin.ext (hl a b h i)) fun _ _ _ _ h =>
    (hb _ _ _ _ h).elim).symm

/-- The colour at a position of one copy. -/
theorem colour_block {i : Fin 2} {k : Fin X.index.card → Bool}
    (hk : ∀ b, (decide (i = 1) && (X.colour b).isHecke) = k b) (b : Fin X.index.card) :
    (doubledTuple X).colour (FinPtd.block i b) =
      ⟨(X.colour b).size, (X.colour b).cluster, k b⟩ := by
  rw [← hk]
  exact congrArg₂ (fun s a => (⟨(X.colour a).size, (X.colour a).cluster,
    decide (s = 1) && (X.colour a).isHecke⟩ : FactorisationColour)) (copyOf_block i b)
      (placeOf_block i b)

theorem collapseIndex_bind (i : Fin 2) {n : FinPtd.{w}} (b : Fin n.card) (p : Fin (2 * n.card)) :
    (collapseIndex (fun s => decide (s = i)) p).bind (positionIndex b) =
      positionIndex (FinPtd.block i b) p := by
  obtain ⟨s, a, rfl⟩ := FinPtd.exists_block_eq p
  rw [collapseIndex_block]
  by_cases hs : s = i <;> simp [hs, positionIndex, FinPtd.block_injective]

/-- A position of one copy, as a position of both. -/
theorem positionMap_block (i : Fin 2) {k : Fin X.index.card → Bool} (h₀) (h₁)
    (hk : ∀ b, (decide (i = 1) && (X.colour b).isHecke) = k b) (b : Fin X.index.card) :
    positionMap (doubledTuple X) (FinPtd.block i b) ≫
        eqToHom (congrArg single (colour_block hk b)) =
      Hom.comp (collapse (fun s => decide (s = i)) X k h₀ h₁) (positionMap
        ⟨X.index, fun a => ⟨(X.colour a).size, (X.colour a).cluster, k a⟩⟩ b) := by
  refine positionMap_comp_eqToHom (colour_block hk b) (funext (collapseIndex_bind i b))
    (fun p c h j => ?_) fun c j p p' h => ?_
  · obtain ⟨q, hq, hc⟩ := exists_of_comp_eq_some h
    rw [Hom.comp_label _ _ hq hc]
    rfl
  · obtain ⟨-, -, ⟨b, hb, i, h, h', hi, hlt⟩ | ⟨b, b', h, h', hlt⟩⟩ := h
    · exact not_before_collapse hlt
    · exact hlt

/-- The parts of a tuple beside its base colours. -/
def part : Fin 2 → (FactorisationOperad.{w} ⥤ FactorisationOperad.{w})
  | 0 => forgetKinds
  | 1 => 𝟭 _

/-- One part is kept. -/
def keep : ∀ i, withBase.{w} ⟶ part i
  | 0 => keepBase
  | 1 => keepSelf

variable {M : SSet.{w}} {q : M ⟶ nerve FactorisationOperad.{w}}

/-- **The fibre over a tuple beside its base colours** is the product of those over the base colours
and over the tuple. -/
theorem splitsFibre_keep (hq : IsCoCartesianFibration q)
    (h : ∀ Y : FactorisationOperad.{w}, SplitsFibre q (positionMap Y))
    (X : FactorisationOperad.{w}) : SplitsFibre q fun i => (keep i).app X := by
  let n : ∀ i, Fin ((part i).obj X).index.card ≃ Fin X.index.card := fun
    | 0 => Equiv.refl _
    | 1 => Equiv.refl _
  have hk : ∀ b, (decide ((0 : Fin 2) = 1) && (X.colour b).isHecke) = false := fun _ => rfl
  have hk' : ∀ b, (decide ((1 : Fin 2) = 1) && (X.colour b).isHecke) = (X.colour b).isHecke :=
    fun _ => rfl
  exact SplitsFibre.of_comp hq (fun i => h ((part i).obj X)) (h (doubledTuple X))
    ((Equiv.sigmaCongrRight n).trans ((Equiv.sigmaEquivProd _ _).trans finProdFinEquiv))
    (fun
      | ⟨0, b⟩ => eqToIso (congrArg single (colour_block hk b))
      | ⟨1, b⟩ => eqToIso (congrArg single (colour_block hk' b)))
    fun
      | ⟨0, b⟩ => positionMap_block (X := X) (k := fun _ => false) 0 (fun _ _ h => nomatch h)
        (fun _ h => nomatch h) hk b
      | ⟨1, b⟩ => positionMap_block (X := X) 1 (fun _ h _ => h) (fun _ h => ⟨rfl, h⟩) hk' b

end SatakeTheory.BesideBase

end
