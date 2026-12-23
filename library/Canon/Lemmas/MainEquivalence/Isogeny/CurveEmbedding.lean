import Canon.Lemmas.MainEquivalence.Isogeny.CurveLifts
import Canon.Lemmas.MainEquivalence.Isogeny.GlobalPartMaps
import Canon.Lemmas.MainEquivalence.Isogeny.LastParts

/-!
# Chains on the curve embed along an isogeny

An isogeny maps the chains of modifications on the curve of its source to those of its target with a
lift of their last part.  Into reduced points this map is fully faithful: a map of the induced
chains that comes from the given ones off all labels comes from them everywhere.

## Main results

* `MainEquivalence.bijective_toCurveLifts_map_of_surjective`,
  `MainEquivalence.bijective_toCurveLifts_map`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry
open DerivedGeometry.ClassicalPrestack (FiberProductPoint)
open LanglandsTheory LanglandsTheory.Hecke
open LanglandsStatement.ModuleOperation (labelMap)
open SatakeTheory.MainEquivalence (isogenyHom isIntegralHom_isogenyHom)
open SatakeTheory.Tori (bunHopfMap)

namespace MainEquivalence

/-- A part has all labels if an equal one does. -/
theorem surjective_labelMap_eqToHom_comp {ρ ρ' σ σ' : ModuleOperation.{u + 1}} {o' : ρ' ⟶ σ'}
    {o : ρ ⟶ σ} (e : ρ' = ρ) (e' : σ = σ') (h : o' = eqToHom e ≫ o ≫ eqToHom e')
    (ho : Function.Surjective (labelMap o)) : Function.Surjective (labelMap o') := by
  subst e e'
  obtain rfl : o' = o := by simpa using h
  exact ho

/-- The last part has all labels. -/
theorem surjective_labelMap_of_lastPart {ρ ρ' σ : ModuleOperation.{u + 1}} {o : ρ' ⟶ σ}
    (e : ρ' = ρ) (e' : lastPart ρ = σ) (h : o = eqToHom e ≫ toLastPart ρ ≫ eqToHom e') :
    Function.Surjective (labelMap o) :=
  surjective_labelMap_eqToHom_comp e e' h Function.surjective_id

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))}

section Transport

variable [IsProper X.hom] {L₁ : StackLine (bunStack X (hopfGroup k H₁))}
  {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ))) {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ)
  (a : (rootedCurveFibre L₁ ρ).obj)

/-- The map to a part of a chain on the curve does not change the algebra. -/
theorem isIso_map_curveTransportHom : IsIso (RootedGlobalChain.Hom.chain
    (transportHom (rootedCurveBase L₁) (rootedCurveBase_exists_lift L₁) o a)).map := by
  have hs := transportObj_snd (rootedCurveBase L₁) (rootedCurveBase_exists_lift L₁) o a
  rw [show (RootedGlobalChain.Hom.chain _).map = eqToHom hs from congrArg Prod.snd
    (map_transportHom (rootedCurveBase L₁) _ o a)]
  exact (eqToIso hs).isIso_hom

/-- The image of the map to a part of a chain is the map to the part of its image. -/
theorem rootedGlobalFunctor_map_transportHom :
    (rootedGlobalFunctor X i).map (transportHom (rootedCurveBase L₁)
        (rootedCurveBase_exists_lift L₁) o a) =
      transportHom (rootedCurveBase L₂) (rootedCurveBase_exists_lift L₂) o
        ((curveFibreMap i ρ).obj a) ≫ ((curveTransportAlong i o).inv.app a).1 := by
  have h := (fibreTransportApp_spec (rootedGlobalFunctor X i) (𝟭 _) rfl
    (rootedCurveBase_exists_lift L₁) (rootedCurveBase_exists_lift L₂)
    (rootedCurveBase_existsUnique_factor L₂) o a).2
  have h' := congrArg Subtype.val (fibreTransportApp (rootedGlobalFunctor X i) (𝟭 _) rfl
    (rootedCurveBase_exists_lift L₁) (rootedCurveBase_exists_lift L₂)
    (rootedCurveBase_existsUnique_factor L₂) o a).hom_inv_id
  refine Eq.trans ?_ (congrArg (· ≫ _) h)
  exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) h'.symm).trans
    (Category.assoc _ _ _).symm)

end Transport

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ))) {ρ σ : ModuleOperation.{u + 1}}

/-- **Chains on the curve along an integral map of groups, with a part that has all labels, are
fully faithful into reduced points.** -/
theorem bijective_toCurveLifts_map_of_surjective [Algebra.Smooth k H₁]
    (hφ : IsIntegralHom (isogenyHom φ).left) {o : ρ ⟶ σ} (ho : Function.Surjective (labelMap o))
    (a b : (rootedCurveFibre L₁ ρ).obj)
    (hb : _root_.IsReduced ((rootedCurveFibre L₁ ρ).p.obj b)) :
    Function.Bijective ((toCurveLifts i o).map : (a ⟶ b) → _) := by
  have : _root_.IsReduced b.1.chain.algebra := hb
  have hlift := rootedCurveBase_exists_lift L₁
  have hi (a : (rootedCurveFibre L₁ ρ).obj) := isIso_map_curveTransportHom o a
  have := hi b
  let s := transportHom (rootedCurveBase L₁) hlift o a
  let t := transportHom (rootedCurveBase L₁) hlift o b
  have hl := surjective_labelMap_eqToHom_comp (o' := (RootedGlobalChain.Hom.chain t).operation) b.2
    (transportObj _ _ _ b).2.symm (congrArg Prod.fst
      (map_transportHom (rootedCurveBase L₁) hlift o b)) ho
  have nat (m : a ⟶ b) : m.1 ≫ t = s ≫ ((rootedCurveTransport L₁ o).map m).1 :=
    (transportTransformation (rootedCurveBase L₁) hlift
      (rootedCurveBase_existsUnique_factor L₁) o).naturality m
  refine ⟨fun m m' hm => Subtype.ext ?_, fun g => ?_⟩
  · have h₁ := congrArg Subtype.val (congrArg FiberProductPoint.Hom.fst hm)
    have h₂ := congrArg Subtype.val (congrArg FiberProductPoint.Hom.snd hm)
    exact eq_of_rootedGlobalFunctor_map_eq i hl h₁
      ((nat m).trans ((congrArg (_ ≫ ·) h₂).trans (nat m').symm))
  · have hc : (rootedGlobalFunctor X i).map (s ≫ g.snd.1) =
        g.fst.1 ≫ (rootedGlobalFunctor X i).map t := by
      have w := congrArg Subtype.val g.w
      have nat' := (transportTransformation (rootedCurveBase L₂)
        (rootedCurveBase_exists_lift L₂) (rootedCurveBase_existsUnique_factor L₂)
          o).naturality g.fst
      exact ((rootedGlobalFunctor X i).map_comp _ _).trans ((congrArg (· ≫ _)
        (rootedGlobalFunctor_map_transportHom i o a)).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) w.symm).trans
            ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) nat'.symm).trans
              ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
                (rootedGlobalFunctor_map_transportHom i o b).symm)))))))
    obtain ⟨m, hm, hm'⟩ := exists_rootedGlobalFunctor_map_eq i hl hφ hc
    have := g.fst.2
    let m' : a ⟶ b := ⟨m, IsHomLift.of_fac' _ _ _ a.2 b.2
      ((congrArg (fun z : (rootedGlobalFunctor X i).obj a.1 ⟶ (rootedGlobalFunctor X i).obj b.1 =>
        (RootedGlobalChain.Hom.chain z).operation) hm).trans (IsHomLift.fac'
          (rootedCurveBase L₂ ⋙ CategoryTheory.Prod.fst _ _) (𝟙 ρ) g.fst.1))⟩
    have e : s ≫ ((rootedCurveTransport L₁ o).map m').1 = s ≫ g.snd.1 :=
      (nat m').symm.trans hm'
    have := hi a
    exact ⟨m', FiberProductPoint.Hom.ext (Subtype.ext hm) (Subtype.ext (hom_ext_of_comp
      (rootedCurveBase_existsUnique_factor L₁) s (Prod.ext
        ((fiber_map_fst _ ((rootedCurveTransport L₁ o).map m')).trans
          (fiber_map_fst _ g.snd).symm) ((cancel_epi (RootedGlobalChain.Hom.chain s).map).1
            (congrArg (fun z => (RootedGlobalChain.Hom.chain z).map) e))) e))⟩

/-- **Chains on the curve along an integral map of groups, with their last part, are fully faithful
into reduced points.** -/
theorem bijective_toCurveLifts_map_of_isIntegralHom [Algebra.Smooth k H₁]
    (hφ : IsIntegralHom (isogenyHom φ).left) (a b : (rootedCurveFibre L₁ ρ).obj)
    (hb : _root_.IsReduced ((rootedCurveFibre L₁ ρ).p.obj b)) :
    Function.Bijective ((toCurveLifts i (toLastPart ρ)).map : (a ⟶ b) → _) :=
  bijective_toCurveLifts_map_of_surjective i hφ (o := toLastPart ρ) Function.surjective_id a b hb

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum H₂)]
  {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂]
  [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂}
  {f : Λ₂ →+ Λ₁}

/-- **Chains on the curve along an isogeny, with their last part, are fully faithful into reduced
points.** -/
theorem bijective_toCurveLifts_map (h : IsIsogeny P₁ P₂ φ f) (hH₁ : IsReductive k H₁)
    (hH₂ : IsReductive k H₂) (a b : (rootedCurveFibre L₁ ρ).obj)
    (hb : _root_.IsReduced ((rootedCurveFibre L₁ ρ).p.obj b)) :
    Function.Bijective ((toCurveLifts i (toLastPart ρ)).map : (a ⟶ b) → _) :=
  have := hH₁.1
  bijective_toCurveLifts_map_of_isIntegralHom i (isIntegralHom_isogenyHom hH₁ hH₂ h) a b hb

end MainEquivalence
