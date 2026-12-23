import Canon.Lemmas.MainEquivalence.Isogeny.InducedRoots
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ChainTransports
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.CutOutParts
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.FactoringLoci

/-!
# Crystals on chains along an isogeny

An isogeny maps the chains of modifications of its source to those of its target with a lift of
their image.  Crystals have images along this map.

## Main results

* `MainEquivalence.isUniversallyLeftAdjointable_toOuterLifts`
-/

noncomputable section

universe u

open CategoryTheory SSet AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry InfinityCat
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProduct fiberProductFst fiberProductSnd
  FiberProductPoint)
open LanglandsTheory LanglandsTheory.Hecke
open LanglandsTheory.Kashiwara (CutOut avoiding)
open SatakeTheory.LocalHecke (localFibre localTransport)
open SatakeTheory.HeckeKernel (pairLift)
open SatakeTheory.MainEquivalence (isogenyHom)

namespace MainEquivalence

section Forget

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

variable (k H X) in
/-- The chains over an operation, without roots. -/
abbrev plainFibre (ρ : FactorisationOperation.{u + 1}) : ClassicalPrestack k :=
  operationFibre (chainBase k H X) chainBase_exists_lift chainBase_existsUnique_factor ρ

/-- The chain of a chain with roots. -/
abbrev toPlainFibre (ρ : FactorisationOperation.{u + 1}) :
    (localFibre hL ρ).toBasedCategory ⥤ᵇ (plainFibre k H X ρ).toBasedCategory :=
  fibreFunctor (RootedChainPoint.toChain k H X) (𝟭 _) rfl _
    (existsUnique_factor_of_leftFibrations hL) _ chainBase_existsUnique_factor ρ

variable {ρ σ : FactorisationOperation.{u + 1}} (o : ρ ⟶ σ)

/-- Images of chains without roots. -/
abbrev plainTransport :
    (plainFibre k H X ρ).toBasedCategory ⥤ᵇ (plainFibre k H X σ).toBasedCategory :=
  operationTransport (chainBase k H X) chainBase_exists_lift chainBase_existsUnique_factor o

/-- **The chain of an image is the image of the chain.** -/
def plainTransportAlong : (localTransport hL o).comp (toPlainFibre hL σ) ≅
    (toPlainFibre hL ρ).comp (plainTransport o) :=
  BasedNatIso.mkNatIso (fibreTransportIso (RootedChainPoint.toChain k H X) (𝟭 _) rfl _
      (existsUnique_factor_of_leftFibrations hL) _ chainBase_existsUnique_factor o) fun a =>
    IsHomLift.of_fac' _ _ _ (BasedFunctor.w_obj ((localTransport hL o).comp
      (toPlainFibre hL σ)) a) (BasedFunctor.w_obj ((toPlainFibre hL ρ).comp
        (plainTransport o)) a) ((map_fibreTransportIso_hom (RootedChainPoint.toChain k H X) (𝟭 _)
          rfl _ (existsUnique_factor_of_leftFibrations hL) _ chainBase_existsUnique_factor
            o a).trans (by simp))

/-- The comparison is under the chain. -/
theorem toChain_map_transportHom (a : (localFibre hL ρ).obj) :
    (RootedChainPoint.toChain k H X).map (transportHom (RootedChainPoint.toBase k H X)
        (exists_isHomLift_of_leftFibrations hL) o a) =
      transportHom (chainBase k H X) chainBase_exists_lift o ((toPlainFibre hL ρ).obj a) ≫
        ((plainTransportAlong hL o).inv.app a).1 := by
  have h := (fibreTransportApp_spec (RootedChainPoint.toChain k H X) (𝟭 _) rfl
    (exists_isHomLift_of_leftFibrations hL) chainBase_exists_lift chainBase_existsUnique_factor
      o a).2
  have h' := congrArg Subtype.val (fibreTransportApp (RootedChainPoint.toChain k H X) (𝟭 _) rfl
    (exists_isHomLift_of_leftFibrations hL) chainBase_exists_lift chainBase_existsUnique_factor
      o a).hom_inv_id
  refine Eq.trans ?_ (congrArg (· ≫ _) h)
  exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) h'.symm).trans
    (Category.assoc _ _ _).symm)

end Forget

section Isogeny

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  (hφ : DetTransfer.{u, u + 1} φ) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL₁ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₁ X)))
  (hL₂ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₂ X)))
  {ρ σ : FactorisationOperation.{u + 1}} (o : ρ ⟶ σ)

variable (φ X) in
/-- The chains over an operation along an isogeny, without roots. -/
abbrev plainFibreAlong (ρ : FactorisationOperation.{u + 1}) :
    (plainFibre k H₁ X ρ).toBasedCategory ⥤ᵇ (plainFibre k H₂ X ρ).toBasedCategory :=
  fibreFunctor (chainFunctor φ X) (𝟭 _) rfl _ chainBase_existsUnique_factor _
    chainBase_existsUnique_factor ρ

/-- The chains of the second group with a lift of their image and a chain of the first without roots
over the lift. -/
abbrev plainOuterLifts : ClassicalPrestack k :=
  fiberProduct (plainTransport o) ((fiberProductSnd (localTransport hL₂ o)
    (localFibreMap hφ hL₁ hL₂ σ)).comp (toPlainFibre hL₁ σ))

/-- The map of the chains with roots to them. -/
def toPlainOuterLifts :
    (localFibre hL₁ ρ).toBasedCategory ⥤ᵇ (plainOuterLifts hφ hL₁ hL₂ o).toBasedCategory :=
  pairLift (toPlainFibre hL₁ ρ) (toOuterLifts hφ hL₁ hL₂ o) (plainTransportAlong hL₁ o).inv

variable {o} (q : (plainOuterLifts hφ hL₁ hL₂ o).obj)

/-- The map of the chain of the first group to its image. -/
def plainImageMap : (chainFunctor φ X).obj q.fst.1 ⟶ (chainFunctor φ X).obj q.snd.snd.1.chain :=
  (chainFunctor φ X).map (transportHom (chainBase k H₁ X) chainBase_exists_lift o q.fst ≫
    q.iso.hom.1)

/-- The map of the chain of the second group to the image. -/
def rootedImageMap : q.snd.fst.1.chain ⟶ (chainFunctor φ X).obj q.snd.snd.1.chain :=
  (RootedChainPoint.toChain k H₂ X).map (transportHom (RootedChainPoint.toBase k H₂ X)
    (exists_isHomLift_of_leftFibrations hL₂) o q.snd.fst ≫ q.snd.iso.hom.1)

variable (o) in
/-- The points whose chain of the second group is induced from that of the first. -/
def inducedPoints : Set (plainOuterLifts hφ hL₁ hL₂ o).obj :=
  {q | ∃ w : (plainFibreAlong φ X ρ).obj q.fst ⟶ (toPlainFibre hL₂ ρ).obj q.snd.fst,
    w.1 ≫ rootedImageMap hφ hL₁ hL₂ q = plainImageMap hφ hL₁ hL₂ q}

end Isogeny

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁] [HopfAlgebra k H₁]
  [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]
  [ConnectedSpace (PrimeSpectrum H₂)] {φ : H₂ →ₐc[k] H₁}
  (hφ : DetTransfer.{u, u + 1} φ) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL₁ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₁ X)))
  (hL₂ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₂ X)))
  {ρ : FactorisationOperation.{u + 1}}

/-- **The induced points are cut out.** -/
theorem cutOut_inducedPoints (hH₂ : IsReductive k H₂) :
    CutOut _ (inducedPoints hφ hL₁ hL₂ (toOutputPart ρ))
      (avoiding _ (inducedPoints hφ hL₁ hL₂ (toOutputPart ρ))) := by
  refine (hasClosedLifts_chainTransport hH₂ ρ).cutOut_of_maps
    (Q := plainOuterLifts hφ hL₁ hL₂ (toOutputPart ρ))
    ((fiberProductFst _ _).comp (plainFibreAlong φ X ρ))
    ((fiberProductSnd _ _).comp ((fiberProductFst _ _).comp (toPlainFibre hL₂ ρ)))
    (fun q => (plainFibreAlong φ X _).obj ((toPlainFibre hL₁ _).obj q.snd.snd))
    (n := fun q => plainImageMap hφ hL₁ hL₂ q) (m := fun q => rootedImageMap hφ hL₁ hL₂ q)
    (fun q => fst_map_transportHom_comp chainBase_exists_lift (a := q.fst) q.iso.hom)
    (fun q => fst_map_transportHom_comp (exists_isHomLift_of_leftFibrations hL₂) (a := q.snd.fst)
      q.snd.iso.hom)
    (fun q => isIso_snd_map_transportHom_comp (exists_isHomLift_of_leftFibrations hL₂)
      (a := q.snd.fst) q.snd.iso)
    fun l => ⟨(plainFibreAlong φ X _).map ((toPlainFibre hL₁ _).map l.snd.snd), ?_, ?_⟩
  · exact ((chainFunctor φ X).map_comp _ _).symm.trans ((congrArg (chainFunctor φ X).map
      (comp_transportHom_comp_eq (p := chainBase k H₁ X) rfl l.w)).trans
        ((chainFunctor φ X).map_comp _ _))
  · exact congrArg (RootedChainPoint.toChain k H₂ X).map
      (comp_transportHom_comp_eq (hfac := existsUnique_factor_of_leftFibrations hL₂) rfl l.snd.w)

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H₂)] in
/-- The image of a chain with roots is induced. -/
theorem toPlainOuterLifts_obj_mem (a : (localFibre hL₁ ρ).obj) :
    (toPlainOuterLifts hφ hL₁ hL₂ (toOutputPart ρ)).obj a ∈
      inducedPoints hφ hL₁ hL₂ (toOutputPart ρ) :=
  ⟨𝟙 ((plainFibreAlong φ X ρ).obj ((toPlainFibre hL₁ ρ).obj a)), (Category.id_comp _).trans
    ((congrArg (RootedChainPoint.toChain k H₂ X).map
      (rootedFunctor_map_transportHom hφ hL₁ hL₂ a (toOutputPart ρ))).symm.trans
        (congrArg (chainFunctor φ X).map (toChain_map_transportHom hL₁ (toOutputPart ρ) a)))⟩

/-- **Every induced point receives a map from a chain with roots.** -/
theorem exists_hom_of_mem_inducedPoints (hH₂ : IsReductive k H₂)
    {q : (plainOuterLifts hφ hL₁ hL₂ (toOutputPart ρ)).obj}
    (hq : q ∈ inducedPoints hφ hL₁ hL₂ (toOutputPart ρ)) :
    ∃ a, Nonempty ((toPlainOuterLifts hφ hL₁ hL₂ (toOutputPart ρ)).obj a ⟶ q) := by
  obtain ⟨w, hw⟩ := hq
  have hi : IsIso w.1 := isIso_of_comp_eq (p := chainBase k H₂ X) w hw
    (isIso_snd_map_transportHom_comp (exists_isHomLift_of_leftFibrations hL₂) (a := q.snd.fst)
      q.snd.iso)
    (isIso_snd_map_transportHom_comp (p := chainBase k H₁ X) chainBase_exists_lift (a := q.fst)
      q.iso)
  obtain ⟨⟨c, hc⟩, ⟨a₂, b, χ, hχ⟩, ξ, hξ⟩ := q
  let v : (chainFunctor φ X).obj c ⟶ a₂.1.chain := w.1
  have : IsIso v := hi
  obtain ⟨C, e, g, hg⟩ := exists_rootedFunctor_hom hφ hH₂ v
  subst e
  have hg' : (RootedChainPoint.toChain k H₂ X).map g = v :=
    hg.trans ((congrArg (· ≫ v) ((chainFunctor φ X).map_id _)).trans (Category.id_comp v))
  let a : (localFibre hL₁ ρ).obj := ⟨C, hc⟩
  let o := toOutputPart ρ
  let n₁ : C.chain ⟶ b.1.chain :=
    transportHom (chainBase k H₁ X) chainBase_exists_lift o ⟨C.chain, hc⟩ ≫ ξ.hom.1
  let n₂ : (rootedFunctor hφ X).obj C ⟶ (rootedFunctor hφ X).obj b.1 :=
    g ≫ transportHom (RootedChainPoint.toBase k H₂ X) (exists_isHomLift_of_leftFibrations hL₂)
      o a₂ ≫ χ.hom.1
  obtain ⟨n, hn, hn'⟩ := exists_rootedMap_eq hφ (T := induced φ C.chain) (S := induced φ b.1.chain)
    (f := n₁) (g := n₂) (hw.symm.trans (congrArg (· ≫ _) hg'.symm))
  obtain ⟨m, hm⟩ := exists_transportHom_comp_eq (exists_isHomLift_of_leftFibrations hL₁)
    (existsUnique_factor_of_leftFibrations hL₁) (f := o) (a := a) (b := b) n
    ((congrArg (fun x : C.chain ⟶ b.1.chain => ((chainBase k H₁ X).map x).1) hn).trans
      (fst_map_transportHom_comp chainBase_exists_lift (a := ⟨C.chain, hc⟩) ξ.hom))
  have := w.2
  let g' : (localFibreMap hφ hL₁ hL₂ ρ).obj a ⟶ a₂ := ⟨g, IsHomLift.of_fac' _ _ _ _ a₂.2
    ((congrArg (fun x : (chainFunctor φ X).obj C.chain ⟶ a₂.1.chain =>
      ((chainBase k H₂ X).map x).1) hg').trans (IsHomLift.fac'
        (chainBase k H₂ X ⋙ CategoryTheory.Prod.fst _ _) (𝟙 ρ) w.1))⟩
  let l : (toOuterLifts hφ hL₁ hL₂ o).obj a ⟶ ⟨a₂, b, χ, hχ⟩ := ⟨g', m,
    operationTransport_map_comp_eq (p := RootedChainPoint.toBase k H₂ X)
      (hfac := existsUnique_factor_of_leftFibrations hL₂)
      (rootedFunctor_map_transportHom hφ hL₁ hL₂ a o).symm rfl
      (hn'.symm.trans ((congrArg (rootedFunctor hφ X).map hm.symm).trans
        ((rootedFunctor hφ X).map_comp _ _)))⟩
  exact ⟨a, ⟨𝟙 _, l, operationTransport_map_comp_eq (p := chainBase k H₁ X)
    (hfac := chainBase_existsUnique_factor) (toChain_map_transportHom hL₁ o a).symm rfl
    ((Category.id_comp _).trans (hn.symm.trans
      (congrArg (RootedChainPoint.toChain k H₁ X).map hm.symm)))⟩⟩

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H₂)] in
/-- Maps into reduced points are those of the chains with roots. -/
theorem bijective_toPlainOuterLifts_map (hi : IsIntegralHom (isogenyHom φ).left)
    (hH₁ : IsReductive k H₁) (a b : (localFibre hL₁ ρ).obj)
    (hb : _root_.IsReduced ((localFibre hL₁ ρ).p.obj b)) :
    Function.Bijective ((toPlainOuterLifts hφ hL₁ hL₂ (toOutputPart ρ)).map : (a ⟶ b) → _) := by
  obtain ⟨h, hs⟩ := bijective_toOuterLifts_map hφ hL₁ hL₂ hi hH₁ a b hb
  refine ⟨fun m m' e => h (congrArg FiberProductPoint.Hom.snd e), fun g => ?_⟩
  obtain ⟨m, hm⟩ := hs g.snd
  let Γ := toPlainOuterLifts hφ hL₁ hL₂ (toOutputPart ρ)
  let E := (fiberProductSnd (localTransport hL₂ (toOutputPart ρ)) (localFibreMap hφ hL₁ hL₂ _)).comp
    (toPlainFibre hL₁ _)
  refine ⟨m, FiberProductPoint.Hom.ext (chainTransport_map_injective ρ ?_) hm⟩
  exact (cancel_mono (Γ.obj b).iso.hom).1 ((Γ.map m).w.trans
    ((congrArg (fun x => (Γ.obj a).iso.hom ≫ E.map x) hm).trans g.w.symm))

/-- **Crystals on chains have images along an integral map of groups**: the map to the chains of its
target with a lift of their image is universally left adjointable. -/
theorem isUniversallyLeftAdjointable_toOuterLifts [ConnectedSpace (PrimeSpectrum H₁)]
    (hi : IsIntegralHom (isogenyHom φ).left) (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂) :
    Prestack.IsUniversallyLeftAdjointable
      (deRhamMap (toOuterLifts hφ hL₁ hL₂ (toOutputPart ρ))) :=
  isUniversallyLeftAdjointable_of_cutOut (isUniversallyLeftAdjointable_chainTransport hH₁ ρ)
    (cutOut_inducedPoints hφ hL₁ hL₂ hH₂) (toPlainOuterLifts hφ hL₁ hL₂ _)
    (fun a _ => toPlainOuterLifts_obj_mem hφ hL₁ hL₂ a)
    (bijective_toPlainOuterLifts_map hφ hL₁ hL₂ hi hH₁)
    fun _ hq _ => exists_hom_of_mem_inducedPoints hφ hL₁ hL₂ hH₂ hq

end MainEquivalence
