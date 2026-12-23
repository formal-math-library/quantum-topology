import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.InsertedFrames
import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.ToElements
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.ReadLocus
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.CoverElements

/-!
# Framed chains with a step inserted

The chains with a frame are the chains together with elements of a functor of sets.  So inserting a
step into chains with two roots does so for framed chains, and the framed chains with a root taken
twice are a double cover.

## Main definitions and results

* `SatakeTheory.fromFrames`: framed chains as chains with elements.
* `SatakeTheory.StepInsertion.framedInsertion`: framed chains with a step inserted.
* `SatakeTheory.StepInsertion.framedTwice`: framed chains with their root taken twice, a double cover
  by `SatakeTheory.StepInsertion.isSignCover_framedTwice`.
* `SatakeTheory.StepInsertion.elementsOver_union`, `SatakeTheory.StepInsertion.elementsOver_kept`: the
  maps to the images.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  DerivedGeometry LanglandsTheory LanglandsTheory.Hecke SatakeTheory.LocalHecke SSet
  LanglandsStatement.FactorisationOperation
open DerivedGeometry.ClassicalPrestack (elementsPrestack elementsProj)

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- The optional frames of the chains with roots over an operation. -/
def optionalFrames (ρ : FactorisationOperation.{u + 1}) : (localFibre hL ρ).obj ⥤ Type u where
  obj a := Option (StartFrame a.1.chain)
  map φ := ↾(pushFrame (RootedChainPoint.Hom.chain φ.1))
  map_id _ := ConcreteCategory.hom_ext _ _ fun s => pushFrame_id s
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun s =>
    pushFrame_comp (RootedChainPoint.Hom.chain φ.1) (RootedChainPoint.Hom.chain ψ.1) s

/-- **Chains with optional frames** are framed chains. -/
def fromFrames (ρ : FactorisationOperation.{u + 1}) :
    (elementsPrestack (localFibre hL ρ) (optionalFrames hL ρ)).toBasedCategory ⥤ᵇ
      (framedFibre hL ρ).toBasedCategory :=
  toElementFibre (elementsProj _ _) (fun z => ⟨z.2⟩) fun _ _ m => congrArg ULift.up m.2

theorem bijective_map_fromFrames {ρ : FactorisationOperation.{u + 1}}
    (y z : (elementsPrestack (localFibre hL ρ) (optionalFrames hL ρ)).obj) :
    Function.Bijective ((fromFrames hL ρ).map : (y ⟶ z) → _) :=
  ⟨fun _ _ h => CategoryOfElements.ext _ _ _ (congrArg (elementForget hL _ ρ).map h), fun φ =>
    ⟨CategoryOfElements.homMk _ _ ((elementForget hL _ ρ).map φ) (congrArg ULift.down φ.1.2), rfl⟩⟩

theorem fromFrames_obj {ρ : FactorisationOperation.{u + 1}} (b : (framedFibre hL ρ).obj) :
    (fromFrames hL ρ).obj ⟨(elementForget hL _ ρ).obj b, b.1.2.down⟩ = b :=
  rfl

namespace StepInsertion

variable {hL} {ρ σ σ' : FactorisationOperation.{u + 1}} {Y : FactorisationOperad.{u + 1}}
  {h : Y ⟶ ρ.tgt} {r : NodeReading ρ h} {f : otherOperation ρ h ⟶ σ} {o : ρ ⟶ σ}
  {f' : otherOperation ρ h ⟶ σ'} {o' : ρ ⟶ σ'} {hf : r.Follows (.self σ) f o}
  {hf' : r.Follows (.self σ') f' o'} (J : StepInsertion hL hf hf')

/-- The optional frames of the chains read. -/
@[reducible] def frames : (rootPairs hL ρ).obj ⥤ Type u :=
  J.functor.toFunctor ⋙ optionalFrames hL (otherOperation ρ h)

/-- **Framed chains with a step inserted.** -/
def framedInsertion : (elementsPrestack (rootPairs hL ρ) J.frames).toBasedCategory ⥤ᵇ
    (framedFibre hL (otherOperation ρ h)).toBasedCategory :=
  (Hecke.elementsPullback J.functor (optionalFrames hL (otherOperation ρ h))).comp (fromFrames hL _)

/-- This is fully faithful when inserting a step into chains is. -/
theorem bijective_map_framedInsertion
    (h : ∀ y z, Function.Bijective (J.functor.map : (y ⟶ z) → _))
    (y z : (elementsPrestack (rootPairs hL ρ) J.frames).obj) :
    Function.Bijective (J.framedInsertion.map : (y ⟶ z) → _) :=
  (bijective_map_fromFrames hL _ _).comp (bijective_map_elementsPullback J.functor _ (h y.1 z.1))

/-- It reaches the framed chains that are chains with a step inserted. -/
theorem exists_framedInsertion_hom {w : (framedFibre hL (otherOperation ρ h)).obj}
    (hw : ∃ z, Nonempty (J.functor.obj z ⟶ (elementForget hL _ _).obj w)) :
    ∃ z, Nonempty (J.framedInsertion.obj z ⟶ w) := by
  obtain ⟨z, ⟨m⟩⟩ := hw
  obtain ⟨b, -, n, -⟩ := exists_elementsPullback_hom J.functor
    (optionalFrames hL (otherOperation ρ h)) (c := z)
    (y := ⟨(elementForget hL _ _).obj w, w.1.2.down⟩) m
  exact ⟨b, ⟨(fromFrames hL _).map n⟩⟩

variable (hr : r.KeepsStarts) (hρ : (colour ρ).isHecke = true)

/-- Framed chains, with the frame of the chain with a step inserted. -/
def insertFrames : (framedFibre hL ρ).toBasedCategory ⥤ᵇ (elementsPrestack (localFibre hL ρ)
    ((twice (localForget hL ρ)).toFunctor ⋙ J.frames)).toBasedCategory where
  obj b := ⟨(elementForget hL _ ρ).obj b, J.insertFrame hr _ b.1.2.down⟩
  map {b _} φ := CategoryOfElements.homMk _ _ ((elementForget hL _ ρ).map φ)
    ((J.pushFrame_map hr hρ ((twice (localForget hL ρ)).map ((elementForget hL _ ρ).map φ))
      b.1.2.down).trans (congrArg (J.insertFrame hr _) (congrArg ULift.down φ.1.2)))
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

variable (hJ : ∀ z, Function.Bijective (J.insertFrame hr z))

include hJ in
theorem bijective_map_insertFrames (b c : (framedFibre hL ρ).obj) :
    Function.Bijective ((J.insertFrames hr hρ).map : (b ⟶ c) → _) := by
  refine ⟨fun φ ψ h => Subtype.ext (CategoryOfElements.ext _ _ _ (congrArg
    (fun m : (J.insertFrames hr hρ).obj b ⟶ (J.insertFrames hr hρ).obj c => m.1.1) h)), fun m => ?_⟩
  let x (b : (framedFibre hL ρ).obj) :
      (elementsPrestack (localFibre hL ρ) (optionalFrames hL ρ)).obj :=
    ⟨(elementForget hL _ ρ).obj b, b.1.2.down⟩
  let m' : x b ⟶ x c := CategoryOfElements.homMk (x b) (x c) m.1 ((hJ _).1
    ((J.pushFrame_map hr hρ ((twice (localForget hL ρ)).map m.1) b.1.2.down).symm.trans m.2))
  exact ⟨(fromFrames hL ρ).map m', rfl⟩

include hJ in
theorem exists_insertFrames_eq (y : (elementsPrestack (localFibre hL ρ)
    ((twice (localForget hL ρ)).toFunctor ⋙ J.frames)).obj) :
    ∃ b, (J.insertFrames hr hρ).obj b = y := by
  obtain ⟨s, hs⟩ := (hJ ((twice (localForget hL ρ)).obj y.1)).2 y.2
  exact ⟨(fromFrames hL ρ).obj ⟨y.1, s⟩, Sigma.ext rfl (heq_of_eq hs)⟩

/-- **Framed chains with their root taken twice.** -/
def framedTwice : (framedFibre hL ρ).toBasedCategory ⥤ᵇ
    (elementsPrestack (rootPairs hL ρ) J.frames).toBasedCategory :=
  (J.insertFrames hr hρ).comp (Hecke.elementsPullback (twice (localForget hL ρ)) J.frames)

/-- **The map that joins the steps**, for framed chains. -/
theorem elementsOver_union (h₁ : KeepsStart f) (h₂ : KeepsStart o) :
    ElementsOver f ((J.framedTwice hr hρ).comp J.framedInsertion)
      (elementTransport hL (startFrames k H X) o) :=
  natOver_elementTransport (BasedFunctor.id (framedFibre hL ρ).toBasedCategory)
    (K := (elementForget hL _ ρ).comp ((twice (localForget hL ρ)).comp J.functor))
    (fun b => J.union.app ((twice (localForget hL ρ)).obj ((elementForget hL _ ρ).obj b)))
    (fun _ => J.isMapOver_union _)
    (fun _ _ φ =>
      J.union.naturality ((twice (localForget hL ρ)).map ((elementForget hL _ ρ).map φ)))
    fun b => congrArg ULift.up (J.pushFrame_union hr ((twice (localForget hL ρ)).obj
      ((elementForget hL (startFrames k H X) ρ).obj b)) h₁ h₂ b.1.2.down)

/-- **The map that keeps a step**, for framed chains. -/
theorem elementsOver_kept (h₁ : KeepsStart f') (h₂ : KeepsStart o') :
    ElementsOver f' ((J.framedTwice hr hρ).comp J.framedInsertion)
      (elementTransport hL (startFrames k H X) o') :=
  natOver_elementTransport (BasedFunctor.id (framedFibre hL ρ).toBasedCategory)
    (K := (elementForget hL _ ρ).comp ((twice (localForget hL ρ)).comp J.functor))
    (fun b => J.kept.app ((twice (localForget hL ρ)).obj ((elementForget hL _ ρ).obj b)))
    (fun _ => J.isMapOver_kept _)
    (fun _ _ φ => J.kept.naturality ((twice (localForget hL ρ)).map ((elementForget hL _ ρ).map φ)))
    fun b => congrArg ULift.up ((J.pushFrame_kept hr ((twice (localForget hL ρ)).obj
      ((elementForget hL (startFrames k H X) ρ).obj b)) hρ h₁ h₂ b.1.2.down).trans
        (congrArg (pushFrame _) (pushFrame_id _)))

end StepInsertion

section Signs

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {ρ σ σ' : FactorisationOperation.{u + 1}} {Y : FactorisationOperad.{u + 1}}
  {h : Y ⟶ ρ.tgt} {r : NodeReading ρ h} {f : otherOperation ρ h ⟶ σ} {o : ρ ⟶ σ}
  {f' : otherOperation ρ h ⟶ σ'} {o' : ρ ⟶ σ'} {hf : r.Follows (.self σ) f o}
  {hf' : r.Follows (.self σ') f' o'} (J : StepInsertion hL hf hf') (hr : r.KeepsStarts)
  (hρ : (colour ρ).isHecke = true) {a : Fin ρ.src.index.card} (ha : (ρ.src.colour a).isHecke = true)
  {c : Fin Y.index.card} (hc : (Y.colour c).isHecke = true)
  (hs : ∀ z, J.functor.map ((firstSign hL ha).1.app z) =
    (inputCentre (ρ := otherOperation ρ h) hL hc).1.app (J.functor.obj z))

namespace StepInsertion

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
include hs in
/-- The sign of the first root keeps the frames. -/
theorem frames_map_firstSign (z : (rootPairs hL ρ).obj) (t : J.frames.obj z) :
    J.frames.map ((firstSign hL ha).1.app z) t = t :=
  (congrArg (fun m : J.functor.obj z ⟶ J.functor.obj z =>
    pushFrame (RootedChainPoint.Hom.chain m.1) t) (hs z)).trans (pushFrame_id t)

/-- **Framed chains with their root taken twice are a double cover.** -/
theorem isSignCover_framedTwice [Subsingleton (RootSet ρ)] (h : ρ.hom.index a = some ρ.root)
    (hJ : ∀ z, Function.Bijective (J.insertFrame hr z)) :
    IsSignCover (fun _ : Unit => elementsCentre (firstSign hL ha) J.frames
        (J.frames_map_firstSign ha hc hs))
      (fun _ => CategoryOfElements.π J.frames ⋙ rootMaps hH (rootPairsIso hL ρ).symm)
      (J.framedTwice hr hρ) fun _ b => ⟨𝟙 b.1.1, rfl⟩ :=
  ((isSignCover_twice hH hL ha h).elementsPullback J.frames
    fun _ => J.frames_map_firstSign ha hc hs).precomp (J.insertFrames hr hρ)
      (J.bijective_map_insertFrames hr hρ hJ) (J.exists_insertFrames_eq hr hρ hJ)

end StepInsertion

end Signs

end SatakeTheory

end
