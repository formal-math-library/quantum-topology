import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.InsertedFrames
import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.ToElements
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.CrystalTransport
import Canon.Lemmas.SatakeTheory.HeckeAssembly.Proofs.TargetBaseChange
import Canon.Lemmas.SatakeTheory.HeckeKernel.FibreProducts

/-!
# Pushing crystals on chains with elements to the outputs

Let a map of operations keep the elements of a functor of sets: those of a chain are those of its
image.  Then the chains with an element over its source are the base change of those over its target
along transport of chains.  So transport of chains with an element is universally left adjointable
with transport of chains; for frames this is so for the maps to the outputs of operations.

## Main definitions and results

* `SatakeTheory.imageElements`: chains with an element as chains with an element of their images.
* `SatakeTheory.isUniversallyLeftAdjointable_elementTransport`,
  `SatakeTheory.isUniversallyLeftAdjointable_framedTransport`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory.LocalHecke
open DerivedGeometry.ClassicalPrestack (deRhamMap)

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {F : RootedChainPoint.{u, u + 1} k H X ⥤ Type (u + 1)} {ρ σ : FactorisationOperation.{u + 1}}
  {o : ρ ⟶ σ}

/-- The image of a chain with an element is that of the chain, with the image of the element. -/
theorem map_elementForgetTransport_hom (b : (elementFibre hL F ρ).obj) :
    F.map ((elementForgetTransport hL F o).hom.app b).1 ((elementTransport hL F o).obj b).1.2 =
      elementImage hL o b := by
  let t := transportHom (elementBase F) (exists_isHomLift_of_leftFibrations
    (leftFibrations_elementBase hL F)) o b
  have h := (fibreTransportApp_spec (CategoryOfElements.π F) (𝟭 _) rfl
    (exists_isHomLift_of_leftFibrations (leftFibrations_elementBase hL F))
    (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL) o b).2
  refine (congrArg _ t.2.symm).trans ((Functor.map_comp_apply F _ _ _).symm.trans ?_)
  exact congrArg (fun m => F.map m b.1.2) h

variable (F o) in
/-- Chains with an element as chains with an element of their images. -/
def imageElements : (elementFibre hL F ρ).toBasedCategory ⥤ᵇ
    (ClassicalPrestack.fiberProduct (localTransport hL o)
      ((elementForget hL F σ).comp (BasedFunctor.id _))).toBasedCategory :=
  HeckeKernel.pairLift (elementForget hL F ρ) (elementTransport hL F o)
    (q := (elementForget hL F σ).comp (BasedFunctor.id _)) (elementForgetTransport hL F o).inv

/-- Maps of chains that keep the elements are maps of chains with elements. -/
theorem exists_map_elementForget_eq {a b : (elementFibre hL F ρ).obj}
    (m : (elementForget hL F ρ).obj a ⟶ (elementForget hL F ρ).obj b)
    (h : F.map m.1 a.1.2 = b.1.2) : ∃ φ : a ⟶ b, (elementForget hL F ρ).map φ = m :=
  ⟨⟨CategoryOfElements.homMk _ _ m.1 h, IsHomLift.of_fac'
    (elementBase F ⋙ CategoryTheory.Prod.fst _ _) _ _ a.2 b.2
      (@IsHomLift.fac' _ _ _ _ (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _) _ _ _ _
        (𝟙 ρ) m.1 m.2)⟩, rfl⟩

instance : (elementForget hL F ρ).toFunctor.Faithful where
  map_injective {a b _ _} h := Subtype.ext (CategoryOfElements.ext _ _ _
    (congrArg (fun m : (elementForget hL F ρ).obj a ⟶ (elementForget hL F ρ).obj b => m.1) h))

instance : (imageElements hL F o).toFunctor.Faithful where
  map_injective h := (elementForget hL F ρ).toFunctor.map_injective
    (congrArg ClassicalPrestack.FiberProductPoint.Hom.fst h)

variable (hF : ∀ b : (localFibre hL ρ).obj, Function.Bijective (F.map (transportHom
  (RootedChainPoint.toBase k H X) (exists_isHomLift_of_leftFibrations hL) o b)))

include hF

theorem full_imageElements : (imageElements hL F o).toFunctor.Full where
  map_surjective {a b} m := by
    let e (b : (elementFibre hL F ρ).obj) :=
      ((BasedNatTrans.forgetful _ _).mapIso (elementForgetTransport hL F o)).app b
    have hw : (e a).hom ≫ (localTransport hL o).map m.fst =
        (elementForget hL F σ).map m.snd ≫ (e b).hom :=
      (Iso.comp_inv_eq (e b)).1 ((Category.assoc _ _ _).trans ((Iso.eq_inv_comp (e a)).1 m.w))
    have h := (existsUnique_transportMap (RootedChainPoint.toBase k H X)
      (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL) o
        m.fst).choose_spec.1.2
    obtain ⟨φ, hφ⟩ := exists_map_elementForget_eq hL (a := a) (b := b) m.fst ((hF _).1 (by
      refine (Functor.map_comp_apply F _ _ _).symm.trans ((congrArg (fun g => F.map g a.1.2)
        h).symm.trans ((Functor.map_comp_apply F _ _ _).trans ?_))
      refine (congrArg (F.map ((localTransport hL o).map m.fst).1)
        (map_elementForgetTransport_hom hL a).symm).trans ?_
      refine (Functor.map_comp_apply F _ _ _).symm.trans
        ((congrArg (fun g => F.map g.1 ((elementTransport hL F o).obj a).1.2) hw).trans ?_)
      refine (Functor.map_comp_apply F _ _ _).trans ((congrArg _ m.snd.1.2).trans ?_)
      exact map_elementForgetTransport_hom hL b))
    refine ⟨φ, ClassicalPrestack.FiberProductPoint.Hom.ext hφ
      ((elementForget hL F σ).toFunctor.map_injective ((cancel_mono (e b).hom).1 ?_))⟩
    exact ((elementForgetTransport hL F o).hom.naturality φ).trans
      ((congrArg (fun n => (e a).hom ≫ (localTransport hL o).map n) hφ).trans hw)

theorem reachesPoints_imageElements : BunPicard.ReachesPoints (imageElements hL F o) := fun y => by
  let e (b : (elementFibre hL F ρ).obj) :=
    ((BasedNatTrans.forgetful _ _).mapIso (elementForgetTransport hL F o)).app b
  obtain ⟨s, hs⟩ := (hF y.fst).2 (F.map y.iso.inv.1 y.snd.1.2)
  let b : (elementFibre hL F ρ).obj := ⟨⟨y.fst.1, s⟩, y.fst.2⟩
  obtain ⟨φ, hφ⟩ := exists_map_elementForget_eq hL (a := (elementTransport hL F o).obj b)
    (b := y.snd) ((e b).hom ≫ y.iso.hom) (by
      refine (Functor.map_comp_apply F _ _ _).trans
        ((congrArg _ ((map_elementForgetTransport_hom hL b).trans hs)).trans ?_)
      refine (Functor.map_comp_apply F _ _ _).symm.trans ?_
      exact (congrArg (fun g => F.map g.1 y.snd.1.2) y.iso.inv_hom_id).trans
        (Functor.map_id_apply F _ _))
  refine ⟨b, ⟨𝟙 y.fst, φ, ?_⟩, ?_⟩
  · exact (congrArg (· ≫ y.iso.hom) ((localTransport hL o).toFunctor.map_id _)).trans
      ((Category.id_comp _).trans ((Iso.eq_inv_comp (e b)).2 hφ.symm))
  · exact IsHomLift.of_fac' (ClassicalPrestack.fiberProduct _ _).p _ _ rfl rfl
      (((localFibre hL ρ).p.map_id _).trans (by simp; rfl))

/-- **Transport of chains with an element is universally left adjointable** with transport of
chains, when the elements of a chain are those of its image. -/
theorem isUniversallyLeftAdjointable_elementTransport [CharZero k]
    (hU : Prestack.IsUniversallyLeftAdjointable (deRhamMap (localTransport hL o))) :
    Prestack.IsUniversallyLeftAdjointable (deRhamMap (elementTransport hL F o)) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFibration_moduleFamilyProj k).1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have := full_imageElements hL hF
  have h := reachesPoints_imageElements hL hF
  exact isUniversallyLeftAdjointable_deRhamMap_of_square hU (imageElements hL F o) rfl
    fun R _ => BunPicard.isEquivalence_fibre_of_fullyFaithful _ h R

omit hF

/-- Maps of chains that keep the steps and the labels keep the frames. -/
theorem bijective_startFrames_map (ho : KeepsFrames o) {A B : RootedChainPoint.{u, u + 1} k H X}
    {m : A ⟶ B} (hm : IsMapOver (RootedChainPoint.toBase k H X) o m) :
    Function.Bijective ((startFrames k H X).map m) := by
  have : IsIso (ChainPoint.Hom.map (RootedChainPoint.Hom.chain m)) := isIso_map_of_isMapOver hm
  have h := bijective_pushFrame (RootedChainPoint.Hom.chain m) (keepsFrames_of_isMapOver ho hm)
  refine ⟨fun v v' e => ULift.ext _ _ (h.1 (congrArg ULift.down e)), fun v => ?_⟩
  obtain ⟨v', hv⟩ := h.2 v.down
  exact ⟨⟨v'⟩, ULift.ext _ _ hv⟩

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  {V : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve V.hom]
  (hV : leftFibrations (nerveMap (RootedChainPoint.toBase k H V)))
  (hH : HopfAlgebra.IsReductive k H)

include hH in
/-- **Pullback of crystals from the framed chains over the output** of an operation has a left
adjoint after all base changes. -/
theorem isUniversallyLeftAdjointable_framedTransport {Y Z : FactorisationOperad.{u + 1}}
    (f : Y ⟶ Z) (c : Fin Z.index.card) : Prestack.IsUniversallyLeftAdjointable
      (deRhamMap (elementTransport hV (startFrames k H V) (toOutputIdentity c f))) :=
  isUniversallyLeftAdjointable_elementTransport hV (fun b => bijective_startFrames_map
    (keepsFrames_of_post_eq_id _ rfl) (isMapOver_transportHom _ _ b))
      (isUniversallyLeftAdjointable_toOutputIdentity hV hH f c)

end SatakeTheory

end
