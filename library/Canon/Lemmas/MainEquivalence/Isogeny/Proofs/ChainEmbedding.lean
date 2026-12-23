import Canon.Lemmas.MainEquivalence.Isogeny.GrassmannianMap
import Canon.Lemmas.MainEquivalence.Isogeny.OuterMaps
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.OuterLifts

/-!
# Chains embed along an isogeny

An isogeny maps the chains of modifications of its source to those of its target with a lift of
their image.  Into reduced points this map is fully faithful: a map of the induced chains that
comes from the given ones where all points are removed comes from them everywhere.

## Main results

* `MainEquivalence.bijective_toOuterLifts_map`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral FactorisationOperation DerivedGeometry SSet
open DerivedGeometry.ClassicalPrestack (FiberProductPoint)
open LanglandsTheory LanglandsTheory.Hecke
open SatakeTheory.LocalHecke (localFibre localTransport)
open SatakeTheory.MainEquivalence (isogenyHom)

namespace MainEquivalence

/-- The part at the output has all labels and the same colour. -/
theorem surjective_labelMap_of_eq {ρ ρ' σ : FactorisationOperation.{u + 1}} {o : ρ' ⟶ σ}
    (e : ρ' = ρ) (e' : outputPart ρ = σ) (h : o = eqToHom e ≫ toOutputPart ρ ≫ eqToHom e') :
    Function.Surjective (labelMap o) ∧
      ((colour ρ').isHecke = true → (colour σ).isHecke = true) := by
  subst e e'
  obtain rfl : o = toOutputPart ρ' := by simpa using h
  exact ⟨fun i => ⟨i, labelMap_toOutputPart ρ' i⟩, id⟩

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  (hφ : DetTransfer.{u, u + 1} φ) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL₁ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₁ X)))
  (hL₂ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₂ X)))
  {ρ : FactorisationOperation.{u + 1}}

section Transport

variable (a : (localFibre hL₁ ρ).obj) {σ : FactorisationOperation.{u + 1}} (o : ρ ⟶ σ)

/-- The map to a part of a chain does not change the algebra. -/
theorem isIso_map_transportHom : IsIso (RootedChainPoint.Hom.chain (transportHom
    (RootedChainPoint.toBase k H₁ X) (exists_isHomLift_of_leftFibrations hL₁) o a)).map := by
  have hs := transportObj_snd (RootedChainPoint.toBase k H₁ X)
    (exists_isHomLift_of_leftFibrations hL₁) o a
  rw [show (RootedChainPoint.Hom.chain _).map = eqToHom hs from congrArg Prod.snd
    (map_transportHom (RootedChainPoint.toBase k H₁ X) _ o a)]
  exact (eqToIso hs).isIso_hom

/-- The image of the map to a part of a chain is the map to the part of its image. -/
theorem rootedFunctor_map_transportHom :
    (rootedFunctor hφ X).map (transportHom (RootedChainPoint.toBase k H₁ X)
        (exists_isHomLift_of_leftFibrations hL₁) o a) =
      transportHom (RootedChainPoint.toBase k H₂ X) (exists_isHomLift_of_leftFibrations hL₂) o
        ((localFibreMap hφ hL₁ hL₂ ρ).obj a) ≫
          ((localTransportAlong hφ hL₁ hL₂ o).inv.app a).1 := by
  have h := (fibreTransportApp_spec (rootedFunctor hφ X) (𝟭 _) rfl
    (exists_isHomLift_of_leftFibrations hL₁) (exists_isHomLift_of_leftFibrations hL₂)
    (existsUnique_factor_of_leftFibrations hL₂) o a).2
  have h' := congrArg Subtype.val (fibreTransportApp (rootedFunctor hφ X) (𝟭 _) rfl
    (exists_isHomLift_of_leftFibrations hL₁) (exists_isHomLift_of_leftFibrations hL₂)
    (existsUnique_factor_of_leftFibrations hL₂) o a).hom_inv_id
  refine Eq.trans ?_ (congrArg (· ≫ _) h)
  exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) h'.symm).trans
    (Category.assoc _ _ _).symm)

end Transport

/-- **Chains along an integral map of groups, with their outer part, are fully faithful into reduced
points.** -/
theorem bijective_toOuterLifts_map [IsAlgClosed k] (hi' : IsIntegralHom (isogenyHom φ).left)
    (hH₁ : IsReductive k H₁) (a b : (localFibre hL₁ ρ).obj)
    (hb : _root_.IsReduced ((localFibre hL₁ ρ).p.obj b)) :
    Function.Bijective ((toOuterLifts hφ hL₁ hL₂ (toOutputPart ρ)).map : (a ⟶ b) → _) := by
  have := hH₁.1
  have : _root_.IsReduced b.1.chain.algebra := hb
  have hlift := exists_isHomLift_of_leftFibrations hL₁
  have hi (a : (localFibre hL₁ ρ).obj) := isIso_map_transportHom hL₁ a (toOutputPart ρ)
  have := hi b
  let s := transportHom (RootedChainPoint.toBase k H₁ X) hlift (toOutputPart ρ) a
  let t := transportHom (RootedChainPoint.toBase k H₁ X) hlift (toOutputPart ρ) b
  obtain ⟨hl, hk⟩ := surjective_labelMap_of_eq (o := (RootedChainPoint.Hom.chain t).operation) b.2
    (transportObj _ _ _ b).2.symm (congrArg Prod.fst
      (map_transportHom (RootedChainPoint.toBase k H₁ X) hlift (toOutputPart ρ) b))
  have nat (m : a ⟶ b) : m.1 ≫ t = s ≫ ((localTransport hL₁ (toOutputPart ρ)).map m).1 :=
    (transportTransformation (RootedChainPoint.toBase k H₁ X) hlift
      (existsUnique_factor_of_leftFibrations hL₁) (toOutputPart ρ)).naturality m
  refine ⟨fun m m' hm => Subtype.ext ?_, fun g => ?_⟩
  · have h₁ := congrArg Subtype.val (congrArg FiberProductPoint.Hom.fst hm)
    have h₂ := congrArg Subtype.val (congrArg FiberProductPoint.Hom.snd hm)
    exact eq_of_rootedFunctor_map_eq hφ hl hk h₁
      ((nat m).trans ((congrArg (_ ≫ ·) h₂).trans (nat m').symm))
  · have hc : (rootedFunctor hφ X).map (s ≫ g.snd.1) = g.fst.1 ≫ (rootedFunctor hφ X).map t := by
      have w := congrArg Subtype.val g.w
      have nat' := (transportTransformation (RootedChainPoint.toBase k H₂ X)
        (exists_isHomLift_of_leftFibrations hL₂) (existsUnique_factor_of_leftFibrations hL₂)
          (toOutputPart ρ)).naturality g.fst
      exact ((rootedFunctor hφ X).map_comp _ _).trans ((congrArg (· ≫ _)
        (rootedFunctor_map_transportHom hφ hL₁ hL₂ a (toOutputPart ρ))).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) w.symm).trans
            ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) nat'.symm).trans
              ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
                (rootedFunctor_map_transportHom hφ hL₁ hL₂ b (toOutputPart ρ)).symm)))))))
    obtain ⟨m, hm, hm'⟩ := exists_rootedFunctor_map_eq hφ hl hk
      hi' hc
    have := g.fst.2
    let m' : a ⟶ b := ⟨m, IsHomLift.of_fac' _ _ _ a.2 b.2
      ((congrArg (fun z : (rootedFunctor hφ X).obj a.1 ⟶ (rootedFunctor hφ X).obj b.1 =>
        (RootedChainPoint.Hom.chain z).operation) hm).trans (IsHomLift.fac'
          (RootedChainPoint.toBase k H₂ X ⋙ CategoryTheory.Prod.fst _ _) (𝟙 ρ) g.fst.1))⟩
    have e : s ≫ ((localTransport hL₁ (toOutputPart ρ)).map m').1 = s ≫ g.snd.1 :=
      (nat m').symm.trans hm'
    have := hi a
    exact ⟨m', FiberProductPoint.Hom.ext (Subtype.ext hm) (Subtype.ext (hom_ext_of_comp
      (existsUnique_factor_of_leftFibrations hL₁) s (Prod.ext
        ((fiber_map_fst _ ((localTransport hL₁ (toOutputPart ρ)).map m')).trans
          (fiber_map_fst _ g.snd).symm) ((cancel_epi (RootedChainPoint.Hom.chain s).map).1
            (congrArg (fun z => (RootedChainPoint.Hom.chain z).map) e))) e))⟩

end MainEquivalence
