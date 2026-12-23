/-
Transformations of cocontinuous functors on the category of the annulus.
-/
import Canon.Lemmas.Supplements.AnnulusCategory.Basic

/-!
# Transformations of functors on the category of the annulus

A transformation between cocontinuous functors on the category of the annulus is a natural family of
morphisms at the discs that commutes with a loop of one disc beside another one.

* `Supplements.besideLoop I ν X Y`: the loop of the disc `Y` beside `X`.
* `Supplements.IsAnnulusCategory.natTrans_ext`: the discs determine a transformation.
* `Supplements.IsAnnulusCategory.exists_natTrans`,
  `Supplements.IsAnnulusCategory.exists_natIso`: transformations and isomorphisms from their
  components at the discs.
-/

universe u

open CategoryTheory MonoidalCategory PrTensor
open Functor.LaxMonoidal (μ)
open Functor.OplaxMonoidal (δ)

noncomputable section

namespace Supplements

/-- The disc `Y` beside `X` goes once round the annulus. -/
def besideLoop {A D : Type*} [Category* A] [MonoidalCategory A] [Category* D] [MonoidalCategory D]
    (I : A ⥤ D) [I.Monoidal] (ν : I ≅ I) (X Y : A) : I.obj (X ⊗ Y) ⟶ I.obj (X ⊗ Y) :=
  δ I X Y ≫ I.obj X ◁ ν.hom.app Y ≫ μ I X Y

namespace IsAnnulusCategory

variable {k : Type u} [Field k] {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [BraidedCategory A]
  {D : Type (u + 1)} [Category.{u} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {I : A ⥤ D} [I.Monoidal] {ν : I ≅ I} (h : IsAnnulusCategory k I ν)
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L] [IsLocallyPresentable.{u} L]
  {G H : D ⥤ L} (hG : IsCocontinuousLinear k G) (hH : IsCocontinuousLinear k H)

include h hG hH

/-- Morphisms at the discs that are natural and commute with the loops come from a transformation of
cocontinuous functors. -/
theorem exists_natTrans (θ : ∀ X, G.obj (I.obj X) ⟶ H.obj (I.obj X))
    (hθ : ∀ {X Y : A} (f : X ⟶ Y), G.map (I.map f) ≫ θ Y = θ X ≫ H.map (I.map f))
    (hν : ∀ X Y, G.map (besideLoop I ν X Y) ≫ θ (X ⊗ Y) =
      θ (X ⊗ Y) ≫ H.map (besideLoop I ν X Y)) :
    ∃ γ : G ⟶ H, ∀ X, γ.app (I.obj X) = θ X := by
  refine (h.existsUnique_natTrans L hG hH ⟨θ, fun _ _ f => hθ f⟩ fun X Y => ?_).exists
  have e : (goRound I ν X Y).hom = besideLoop I ν X Y ≫ I.map (β_ X Y).hom := by
    simp [goRound, besideLoop]
  change G.map (goRound I ν X Y).hom ≫ θ (Y ⊗ X) = θ (X ⊗ Y) ≫ H.map (goRound I ν X Y).hom
  rw [e, Functor.map_comp, Functor.map_comp, Category.assoc, hθ, reassoc_of% hν]

/-- Two transformations of cocontinuous functors agree if they do at the discs. -/
theorem natTrans_ext {γ γ' : G ⟶ H} (hγ : ∀ X, γ.app (I.obj X) = γ'.app (I.obj X)) : γ = γ' :=
  (h.existsUnique_natTrans L hG hH (Functor.whiskerLeft I γ') fun X Y =>
    γ'.naturality (goRound I ν X Y).hom).unique hγ fun _ => rfl

/-- Two natural families of morphisms between cocontinuous functors agree if they do at the
discs. -/
theorem eq_of_forall_disc {γ γ' : ∀ d, G.obj d ⟶ H.obj d}
    (hγ : ∀ {d d' : D} (f : d ⟶ d'), G.map f ≫ γ d' = γ d ≫ H.map f)
    (hγ' : ∀ {d d' : D} (f : d ⟶ d'), G.map f ≫ γ' d' = γ' d ≫ H.map f)
    (he : ∀ X, γ (I.obj X) = γ' (I.obj X)) (d : D) : γ d = γ' d :=
  congrArg (fun t : G ⟶ H => t.app d) (h.natTrans_ext hG hH (γ := ⟨γ, fun _ _ f => hγ f⟩)
    (γ' := ⟨γ', fun _ _ f => hγ' f⟩) he)

/-- Isomorphisms at the discs that are natural and commute with the loops come from an isomorphism
of cocontinuous functors. -/
theorem exists_natIso (θ : ∀ X, G.obj (I.obj X) ≅ H.obj (I.obj X))
    (hθ : ∀ {X Y : A} (f : X ⟶ Y), G.map (I.map f) ≫ (θ Y).hom = (θ X).hom ≫ H.map (I.map f))
    (hν : ∀ X Y, G.map (besideLoop I ν X Y) ≫ (θ (X ⊗ Y)).hom =
      (θ (X ⊗ Y)).hom ≫ H.map (besideLoop I ν X Y)) :
    ∃ γ : G ≅ H, ∀ X, γ.app (I.obj X) = θ X := by
  obtain ⟨γ, hγ⟩ := h.exists_natTrans hG hH (fun X => (θ X).hom) hθ hν
  obtain ⟨γ', hγ'⟩ := h.exists_natTrans hH hG (fun X => (θ X).inv)
    (fun f => by rw [Iso.comp_inv_eq, Category.assoc, hθ, Iso.inv_hom_id_assoc])
    (fun X Y => by rw [Iso.comp_inv_eq, Category.assoc, hν, Iso.inv_hom_id_assoc])
  exact ⟨⟨γ, γ', h.natTrans_ext hG hG fun X => by simp [hγ, hγ'],
    h.natTrans_ext hH hH fun X => by simp [hγ, hγ']⟩, fun X => Iso.ext (hγ X)⟩

end IsAnnulusCategory

end Supplements

end
