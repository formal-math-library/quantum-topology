import Canon.Lemmas.SatakeTheory.GivenTransport.Proofs.FamilyCarries
import Canon.Lemmas.SatakeTheory.GivenTransport.TensorTransformation

/-!
# Transports along operators whose operations give the space of the output

Let the values at the inputs and at the only output of an operator be sections along spaces, and let
the space of the output map to those of the inputs so that the operations of the operator give the
space of the output.  Then transport along the operator is the tensor product of the pullbacks of
the values at the inputs.

See more: Lurie, *Higher algebra*, 2.1.3.

## Main results

* `SatakeTheory.carries_of_tensor`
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

/-- **Transport along an operator whose operations give the space of its output** is the tensor
product of the pullbacks of the values at its inputs. -/
theorem carries_of_tensor {c : Fin (π.obj Z).card} (hc : ∀ c', c' = c) {r : ℕ}
    {i₀ : Fin r → Fin (π.obj Y).card} (hi₀ : StrictMono i₀)
    (hi : ∀ i', positionMap π f i' = some c ↔ i' ∈ Set.range i₀)
    {a' : K ⟶ (vertexSections ω β (moduleFamilyProj k) (ComposableArrows.mk₀ Y) : SSet.{u + 1})}
    (ha : a ≫ (fibre _ _).ι ≫ A.ι = a' ≫ toFamily _ _ _ _) (v : ∀ j, PositionValue a' (i₀ j))
    {b' : K ⟶ (vertexSections ω β (moduleFamilyProj k) (ComposableArrows.mk₀ Z) : SSet.{u + 1})}
    (hb : b ≫ (fibre _ _).ι ≫ A.ι = b' ≫ toFamily _ _ _ _) (n : PositionValue b' c)
    (hn : MarkedPair.Descends (moduleFamilyProj k) (lift n.base (SSet.const (NFin.pt 1))) n.map)
    {J : partSpace ω (startPart (σ := ComposableArrows.mk₁ f) c) ⟶ n.space}
    (hJ : J ≫ n.base = partSpace.base ω β _)
    (hJd : MarkedPair.Descends (moduleFamilyProj k) (lift n.base (SSet.const (NFin.pt 1))) J)
    {g : ∀ j, n.space ⟶ (v j).space} (hg : ∀ j, g j ≫ (v j).base = n.base)
    (hgv : ∀ j, IsTransportedMap β (toInput ((hi (i₀ j)).2 ⟨j, rfl⟩)) (v j).base (J ≫ g j)
      (v j).map)
    (hgn : IsTransportedMap β (pushHom (σ := ComposableArrows.mk₁ f) c) n.base J n.map)
    {V : Fin r → (K ⟶ (underlying (coCartesianSectionsProj (moduleFamilyProj k)
      (n.base ▷ NFin.{u + 1})) : SSet.{u + 1}))}
    (hV : ∀ j, V j ≫ (underlying _).ι = ((v j).sections ≫ (underlying _).ι) ≫
      sectionsPullback (moduleFamilyProj k) (g j) (hg j))
    {x : K ⟶ sectionsOn (moduleFamilyProj k) n.base}
    {pr : Fin r → (K ⊗ Δ[1] ⟶ sectionsOn (moduleFamilyProj k) n.base)}
    {u : K ⊗ Δ[1] ⟶ sectionsOn (moduleFamilyProj k) n.base}
    (h : IsPointwiseTensorOf (coCartesianSectionsProj (moduleFamilyProj k) (n.base ▷ NFin.{u + 1}))
      V x pr n.sections u) :
    Carries (A.ι ≫ correspondenceFamily.proj ω β (moduleFamilyProj k)) f a b := by
  have := quasicategory_moduleBase k
  have hu := isUniversalTransformation_of_isPointwiseTensorOf
    (isCoCartesianFibration_moduleFamilyProj k) h
  simp only [hV] at hu
  exact carries_of_spaces hW hP hA hc (card_leaves_startPart hi₀ hi) hi₀
    (fun j => toInput ((hi (i₀ j)).2 ⟨j, rfl⟩)) ha v hb n hn hJ hJd hg hgv (g' := 𝟙 _)
    (Category.id_comp _) (by rwa [Category.comp_id]) hu

end SatakeTheory

end
