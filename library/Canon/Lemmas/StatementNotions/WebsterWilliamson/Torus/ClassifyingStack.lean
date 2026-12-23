import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.LinearCoordinates
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torus.Frames

/-!
# The classifying stack of a split torus

The classifying stack of a split torus is the linear stack without coordinates. The characters of
the torus are its line bundles.

## Main definitions

* `WebsterWilliamson.multiplicativeStack`: the classifying stack of the multiplicative group.
* `WebsterWilliamson.multiplicativeStack.character`: its universal character.

## Main results

* `WebsterWilliamson.linearStack.isFrame`: the coordinates of the torus.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson

open QuotientStack

namespace linearStack

variable {ι κ : Type} [Fintype κ] (χ : ι → κ → ℤ) (k : Type) [CommRing k]

/-- The origin of the affine space. -/
def origin : (linearStack χ ∅ k).Points k := (⟨0, fun _ h ↦ h.elim⟩ : openPoints ∅ k)

variable [DecidableEq κ]

theorem exponentCharacter_single (s : κ) {A : Type} [CommRing A] [Algebra k A]
    (t : (linearStack χ ∅ k).Group A) :
    (exponentCharacter χ k ∅ (Pi.single s 1)).value A t = (t : κ → Aˣ) s := by
  refine (torusCharacter_apply (fun _ : Unit ↦ (Pi.single s 1 : κ → ℤ)) () (t : κ → Aˣ)).trans ?_
  rw [Finset.prod_eq_single s (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, zpow_zero]) (by simp),
    Pi.single_eq_same, zpow_one]

/-- The characters of the coordinates of the torus, if the affine space is a point. -/
theorem isFrame [IsEmpty ι] : IsFrame (fun s ↦ exponentCharacter χ k ∅ (Pi.single s 1)) ∅ where
  bijective A _ _ := by
    let f : (κ → Aˣ) → κ → Aˣ :=
      MonoidHom.pi fun s ↦ (exponentCharacter χ k ∅ (Pi.single s 1)).value A
    have hf : f = id := funext fun t ↦ funext fun s ↦ exponentCharacter_single χ k s (A := A) t
    have hf' : Function.Bijective f := hf ▸ Function.bijective_id
    exact hf'
  exists_smul_eq_iff {A} _ _ _ _ := ⟨1, fun _ ↦ ⟨fun _ _ h ↦ absurd h (Finset.notMem_empty _),
    fun _ ↦ Subtype.ext (funext fun i ↦ isEmptyElim i)⟩⟩

end linearStack

variable (k : Type) [CommRing k]

/-- The classifying stack of the multiplicative group. -/
def multiplicativeStack : QuotientStack k := linearStack (κ := Unit) (ι := Empty) nofun ∅ k

namespace multiplicativeStack

/-- The universal character. -/
def character : Character (multiplicativeStack k) :=
  linearStack.exponentCharacter _ k _ (Pi.single () 1)

theorem isFrame : IsFrame (fun _ : Unit ↦ character k) ∅ := linearStack.isFrame _ k

/-- The line bundle of the universal character without its zero section is a point. -/
theorem isPoint_puncture : (character k).puncture.IsPoint :=
  ((isFrame k).puncture (Finset.notMem_empty ())).isPoint (fun _ ↦ Finset.mem_insert_self _ _)
    ((character k).point (linearStack.origin _ k) 1)

theorem formallySmooth {A : Type} [CommRing A] [Algebra k A]
    {x : (multiplicativeStack k).Points A} (hx : IsSmooth x) : Algebra.FormallySmooth k A :=
  (isFrame k).formallySmooth (linearStack.origin _ k) hx

end multiplicativeStack

end WebsterWilliamson
