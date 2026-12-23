import Canon.Lemmas.SatakeTheory.GivenTransport.Inputs
import Canon.Lemmas.SatakeTheory.GivenTransport.Proofs.FamilyCarries
import Canon.Lemmas.SatakeTheory.GivenTransport.Proofs.OneSpace

/-!
# Transports along operators with one input and one output

Let the values at the only input and at the only output of an operator be sections along spaces, and
let the second space map to the first so that the operations of the operator give the second.  Then
transport along the operator is pullback of sections along this map.

## Main results

* `SatakeTheory.carries_of_pullback`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  DerivedGeometry InfinityCat LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W K : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k}
  (hW : leftFibrations (lift ω β))
  {A : (correspondenceFamily ω β (moduleFamilyProj k)).Subcomplex}
  {P : Set ((correspondenceFamily ω β (moduleFamilyProj k)) _⦋0⦌)}
  (hP : A = InfinityCat.fullSubcomplex _ P)
  (hA : IsCoCartesianFibration (A.ι ≫ correspondenceFamily.proj ω β (moduleFamilyProj k)))
  {Y Z : O} {f : Y ⟶ Z}
  {a : K ⟶ (fibre (A.ι ≫ correspondenceFamily.proj ω β (moduleFamilyProj k)) (nerveEquiv.symm Y) :
    SSet.{u + 1})}
  {b : K ⟶ (fibre (A.ι ≫ correspondenceFamily.proj ω β (moduleFamilyProj k)) (nerveEquiv.symm Z) :
    SSet.{u + 1})}

include hW hP hA

/-- **Transport along an operator with one input and one output is pullback** when its operations
give the space of the output. -/
theorem carries_of_pullback {c : Fin (π.obj Z).card} (hc : ∀ c', c' = c) {i : Fin (π.obj Y).card}
    (hi : ∀ i', positionMap π f i' = some c ↔ i' = i)
    {a' : K ⟶ (vertexSections ω β (moduleFamilyProj k) (ComposableArrows.mk₀ Y) : SSet.{u + 1})}
    (ha : a ≫ (fibre _ _).ι ≫ A.ι = a' ≫ toFamily _ _ _ _) (v : PositionValue a' i)
    {b' : K ⟶ (vertexSections ω β (moduleFamilyProj k) (ComposableArrows.mk₀ Z) : SSet.{u + 1})}
    (hb : b ≫ (fibre _ _).ι ≫ A.ι = b' ≫ toFamily _ _ _ _) (n : PositionValue b' c)
    (hn : MarkedPair.Descends (moduleFamilyProj k) (lift n.base (SSet.const (NFin.pt 1))) n.map)
    {J : partSpace ω (startPart (σ := ComposableArrows.mk₁ f) c) ⟶ n.space}
    (hJ : J ≫ n.base = partSpace.base ω β _)
    (hJd : MarkedPair.Descends (moduleFamilyProj k) (lift n.base (SSet.const (NFin.pt 1))) J)
    {g : n.space ⟶ v.space} (hg : g ≫ v.base = n.base)
    (hgv : IsTransportedMap β (toInput ((hi i).2 rfl)) v.base (J ≫ g) v.map)
    (hgn : IsTransportedMap β (pushHom (σ := ComposableArrows.mk₁ f) c) n.base J n.map)
    {V : K ⟶ (underlying (coCartesianSectionsProj (moduleFamilyProj k) (n.base ▷ NFin.{u + 1})) :
      SSet.{u + 1})}
    (hV : V ≫ (underlying _).ι =
      (v.sections ≫ (underlying _).ι) ≫ sectionsPullback (moduleFamilyProj k) g hg)
    (h : AreNaturallyEquivalent V n.sections) :
    Carries (A.ι ≫ correspondenceFamily.proj ω β (moduleFamilyProj k)) f a b := by
  have := quasicategory_moduleBase k
  obtain ⟨x, pr, u, hu⟩ :=
    exists_isUniversalTransformation (isCoCartesianFibration_moduleFamilyProj k) h
  rw [hV] at hu
  have hm : StrictMono fun _ : Fin 1 => i := Subsingleton.strictMono _
  exact carries_of_spaces hW hP hA hc (card_leaves_startPart hm fun i' => (hi i').trans (by simp))
    hm (fun _ => toInput ((hi i).2 rfl)) ha (fun _ => v) hb n hn hJ hJd (fun _ => hg)
    (fun _ => hgv) (g' := 𝟙 _) (Category.id_comp _) (by rwa [Category.comp_id]) hu

end SatakeTheory

end
