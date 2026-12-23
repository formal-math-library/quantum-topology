import Canon.Lemmas.LanglandsTheory.Family.KeepColoursCoCartesian
import Canon.Lemmas.LanglandsTheory.Family.LocalFromGlobal
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.IdentifiesFibre
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.ColourPairs
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.ForgetColours

/-!
# Objects of the automorphic family as pairs of colours and a module part

A family of objects of the automorphic family over some colours beside the module with labels is
the same as a family of objects over the colours and a family over the module alone.  A map of
tuples in which no colour acts carries both parts, the first along the map of colours and the second
along the map of labels.

## Main definitions and results

* `SatakeTheory.ModuleFibre.IsColoured`: the family with given colours and given module part.
* `SatakeTheory.ModuleFibre.exists_isColoured`, `SatakeTheory.ModuleFibre.IsColoured.unique`,
  `SatakeTheory.ModuleFibre.IsColoured.carries`.
-/

universe u w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.HeckeActionOperad
  LanglandsTheory

namespace SatakeTheory.ModuleFibre

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  {K : SSet.{u + 1}} {P Q : FactorisationOperad.{u + 1}} {s t : ℕ}

/-- The family `g` of objects over the colours `P` beside the module with `s` labels has the
colours `c` and the module part `m`. -/
abbrev IsColoured (c : K ⟶ (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm P) : SSet))
    (m : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (moduleObject s)) : SSet))
    (g : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (withModule P s)) :
      SSet)) : Prop :=
  IsPair (globalAutomorphicFamily.keepColours_proj χ hχ) (forgetColours P s) c m g

variable {χ hχ} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {c : K ⟶ (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm P) : SSet)}
  {m : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (moduleObject s)) : SSet)}
  {g g' : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (withModule P s)) :
    SSet)}

include hG hL hA

/-- Colours and module part identify the fibre with a product. -/
theorem identifiesFibre_forgetColours (P : FactorisationOperad.{u + 1}) (s : ℕ) :
    IdentifiesFibre (globalAutomorphicFamily.keepColours_proj χ hχ) (forgetColours P s) :=
  identifiesFibre_forgetting hχ hG hL hA _ rfl (fun _ => rfl) Function.bijective_id

/-- **Every pair of colours and a module part comes from a family.** -/
theorem exists_isColoured
    (c : K ⟶ (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm P) : SSet))
    (m : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (moduleObject s)) :
      SSet)) : ∃ g, IsColoured χ hχ c m g :=
  exists_isPair _ hA (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA).1
    (identifiesFibre_forgetColours hG hL hA P s) c m

/-- **A family is determined by its colours and module part.** -/
theorem IsColoured.unique (h : IsColoured χ hχ c m g) (h' : IsColoured χ hχ c m g') :
    AreNaturallyEquivalent g g' :=
  IsPair.unique hA (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA).1
    (identifiesFibre_forgetColours hG hL hA P s) h h'

omit hG in
/-- Colours of transports are transports of colours. -/
theorem isCoCartesianEdge_keepColours (e : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) _⦋1⦌)
    (he : IsCoCartesianEdge (globalAutomorphicFamily.proj χ hχ) e) :
    IsCoCartesianEdge (automorphicFamily.proj k H X)
      ((globalAutomorphicFamily.keepColours χ hχ).app _ e) :=
  (isCoCartesianEdge_iff_isLocallyCoCartesianEdge
    (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA) _).2
      (isLocallyCoCartesianEdge_keepColours χ hχ e he)

/-- **Along a map in which no colour acts both parts are carried.** -/
theorem IsColoured.carries {f : P ⟶ Q} {l : Fin s → Fin t}
    {c' : K ⟶ (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm Q) : SSet)}
    {n : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (moduleObject t)) :
      SSet)}
    {b : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (withModule Q t)) :
      SSet)}
    (h : IsColoured χ hχ c m g) (h' : IsColoured χ hχ c' n b)
    (hc : Carries (automorphicFamily.proj k H X) f c c')
    (hm : Carries (globalAutomorphicFamily.proj χ hχ)
      (relabelModule (⟨FinPtd.of 0, Fin.elim0⟩ : FactorisationOperad.{u + 1}) l) m n) :
    Carries (globalAutomorphicFamily.proj χ hχ) (ofPoints f l) g b :=
  IsPair.carries hA (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA)
    (isCoCartesianEdge_keepColours hL hA) (identifiesFibre_forgetColours hG hL hA Q t)
    (ofPoints_comp_forgetColours f l) h h' hc hm

end SatakeTheory.ModuleFibre
