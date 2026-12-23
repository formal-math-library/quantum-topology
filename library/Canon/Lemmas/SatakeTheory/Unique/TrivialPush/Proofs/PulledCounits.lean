import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.StepTransport
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.CounitTuples

/-!
# Counits pulled back to the points over an output

A commutative square of prestacks pulls back arrows out of pulled-back sheaves.

## Main definitions

* `SatakeTheory.pulledArrow`: the arrow pulled back along a square.
* `SatakeTheory.LiftedMaps.PullsCounits`: counits at the inputs of an operator pull back to a tuple of
  counits, and those at the output to counits.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.Operators DerivedGeometry
  InfinityCat.SymmetricMonoidalInfinityCategory LanglandsStatement LanglandsSpectral
open SatakeTheory.LocalHecke (colourIdentity)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k]

section

variable {T T' V V' : Prestack k} {s : T ⟶ V} {v : V ⟶ V'} {t : T ⟶ T'} {s' : T' ⟶ V'}

/-- An arrow out of a pulled-back sheaf, pulled back along a commutative square. -/
def pulledArrow (w : t ≫ s' = s ≫ v) {x : sheafColours V'} {y : sheafColours T'}
    (θ : (colourPullback s').obj x ⟶ y) :
    (colourPullback s).obj ((colourPullback v).obj x) ⟶ (colourPullback t).obj y :=
  eqToHom (colourPullback_obj_eq w x).symm ≫ (colourPullback t).map θ

end

variable {V V' : SSet.{u + 1}}
  {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {a : V ⟶ animatedAlgebras k}
  {ω' : V' ⟶ nerve FactorisationOperation.{u + 1}} {a' : V' ⟶ animatedAlgebras k}
  {hV : SSet.leftFibrations (CartesianMonoidalCategory.lift ω a)}
  {hV' : SSet.leftFibrations (CartesianMonoidalCategory.lift ω' a')} {g : V' ⟶ V}
  {hω : g ≫ ω = ω'} {ha : g ≫ a = a'} {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z}
  {c : Fin Z.index.card} {M : OutputMaps (π := FactorisationOperad.toFinPtd.{u + 1}) hV f c}

/-- Counits at the inputs pull back to a tuple of counits on the points over the output, and counits
at the output to counits. -/
structure LiftedMaps.PullsCounits (N : LiftedMaps hV hV' hω ha M) : Prop where
  /-- At the inputs. -/
  input : ∀ ⦃x : ∀ i, sheafColours (colourPrestack hV Y (M.input i))⦄
    ⦃y : ∀ i, sheafColours (colourPrestack hV' Y (M.input i))⦄
    (θ : ∀ i, (colourPullback (operationPrestackMap hω ha hV hV'
      (colourIdentity Y (M.input i)))).obj (x i) ⟶ y i), (∀ i, IsCounit (colourPullback _) (θ i)) →
      AreCounits (ofSymMon (isSymmetricMonoidalFunctor_pullback
        (operationPrestackMap hω ha hV hV' ⟨Y, Z, f, c⟩))) (isOperatorCategory_homotopyIndex _)
          (isOperatorCategory_homotopyIndex _) fun i => pulledArrow (N.toInput_comp i) (θ i)
  /-- At the output. -/
  output : ∀ ⦃x y⦄ (θ : (colourPullback (operationPrestackMap hω ha hV hV'
    (colourIdentity Z c))).obj x ⟶ y), IsCounit (colourPullback _) θ →
      IsCounit (colourPullback (operationPrestackMap hω ha hV hV' ⟨Y, Z, f, c⟩))
        (pulledArrow N.toOutput_comp θ)

end SatakeTheory

end
