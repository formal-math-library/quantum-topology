import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.FramedFibre
import Canon.Lemmas.SatakeTheory.Existence.Framed.ReadFrames
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.StepInsertion
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.FramedChains

/-!
# Frames of chains with a step inserted

A chain with two roots, read over two steps, has the frames of the chain.  They have the same images
under the map that joins the steps, and under the map that keeps the first of them.

## Main definitions and results

* `SatakeTheory.StepInsertion.insertFrame`: the frames of the chain read.
* `SatakeTheory.StepInsertion.pushFrame_union`, `SatakeTheory.StepInsertion.pushFrame_kept`: their
  images.
* `SatakeTheory.StepInsertion.bijective_insertFrame`: these are all frames.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  DerivedGeometry LanglandsTheory LanglandsTheory.Hecke SatakeTheory.LocalHecke SSet
  LanglandsStatement.FactorisationOperation

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {ρ σ σ' : FactorisationOperation.{u + 1}} {Y : FactorisationOperad.{u + 1}} {h : Y ⟶ ρ.tgt}
  {r : NodeReading ρ h} {f : otherOperation ρ h ⟶ σ} {o : ρ ⟶ σ} {f' : otherOperation ρ h ⟶ σ'}
  {o' : ρ ⟶ σ'} {hf : r.Follows (.self σ) f o} {hf' : r.Follows (.self σ') f' o'}

omit [Algebra.FiniteType k H] in
/-- Maps of chains over one operation keep the start. -/
theorem keepsStart_of_fibre (hρ : (colour ρ).isHecke = true) {A B : ChainFibre k H X ρ}
    (φ : A ⟶ B) : KeepsStart (ChainPoint.Hom.operation φ.1) :=
  chainFibre_hom_operation φ ▸ keepsStart_eqToHom _ ((congrArg (fun ρ => (colour ρ).isHecke)
    A.2).trans hρ)

omit [Algebra.FiniteType k H] in
theorem keepsStart_readFibre (hρ : (colour ρ).isHecke = true) (A B : ChainFibre k H X ρ)
    (h : Y ⟶ ρ.tgt) : KeepsStart (eqToHom (otherOperation_fibre A B h)) := by
  obtain ⟨A, rfl⟩ := A
  exact keepsStart_eqToHom _ hρ

omit [Algebra.FiniteType k H] in
/-- Maps of chains over a map of operations that keeps the frames do so. -/
theorem keepsFrames_of_isMapOver {g : ρ ⟶ σ} (hg : KeepsFrames g)
    {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} {m : A ⟶ B}
    (hm : IsMapOver (chainBase k H X) g m) : KeepsFrames (ChainPoint.Hom.operation m) := by
  obtain ⟨ha, hb, _, e⟩ := hm
  have e' : ChainPoint.Hom.operation m = _ := congrArg Prod.fst e
  subst ha hb
  exact (congrArg KeepsFrames (e'.trans ((Category.id_comp _).trans (Category.comp_id g)))).mpr hg

/-- The image of the frame of a chain read. -/
theorem pushFrame_readImage (h₁ : KeepsStart f) (h₂ : KeepsStart o) (hr : r.KeepsStarts)
    (hf : r.Follows (.self σ) f o) (a : RootedFibre k H X ρ) (s : Option (StartFrame a.1.chain)) :
    pushFrame (readImage (hR := exists_isHomLift_of_leftFibrations hL) hf a)
        (s.map fun s => readFrame s (hr.cast a.2.symm)) =
      pushFrame (rootedTransportChain (exists_isHomLift_of_leftFibrations hL) o a) s := by
  refine (pushFrame_readMap (follows_transport hf a) _ NodeReading.keepsStarts_self
    (iff_of_true (h₁.conj _ _) (LocalHecke.keepsStart_of_isMapOver h₂
      (isMapOver_transportHom (exists_isHomLift_of_leftFibrations hL) o a))) s).trans ?_
  exact (congrArg (Option.map · _) (funext readFrame_self)).trans Option.map_id'

namespace StepInsertion

variable (J : StepInsertion hL hf hf') (hr : r.KeepsStarts) (z : (rootPairs hL ρ).obj)

/-- The chain read is that of the chain with roots. -/
@[reducible] def fromReadPairs : (readPairs hL r).obj z ⟶ forgetObj (J.functor.obj z) :=
  eqToHom (CategoryTheory.Functor.congr_obj (congrArg BasedFunctor.toFunctor J.forget_eq) z).symm

/-- **The frame of a chain with a step inserted.** -/
def insertFrame (s : Option (StartFrame z.fst.1.chain)) :
    Option (StartFrame (J.functor.obj z).1.chain) :=
  pushFrame (J.fromReadPairs z).1 (s.map fun s => readFrame s (hr.cast z.fst.2.symm))

theorem pushFrame_toReadPairs (s : Option (StartFrame z.fst.1.chain)) :
    pushFrame (toReadPairs J.forget_eq z).1 (J.insertFrame hr z s) =
      s.map fun s => readFrame s (hr.cast z.fst.2.symm) := by
  have e : J.fromReadPairs z ≫ toReadPairs J.forget_eq z = 𝟙 _ := eqToHom_trans _ _
  refine (pushFrame_comp _ _ _).symm.trans ?_
  exact (congrArg (fun m : (readPairs hL r).obj z ⟶ _ => pushFrame m.1 _) e).trans (pushFrame_id _)

theorem insertFrame_eq_iff {s : Option (StartFrame z.fst.1.chain)}
    {t : Option (StartFrame (J.functor.obj z).1.chain)} :
    t = J.insertFrame hr z s ↔ pushFrame (toReadPairs J.forget_eq z).1 t =
      s.map fun s => readFrame s (hr.cast z.fst.2.symm) := by
  refine ⟨fun e => e ▸ J.pushFrame_toReadPairs hr z s, fun e => ?_⟩
  have h : toReadPairs J.forget_eq z ≫ J.fromReadPairs z = 𝟙 _ := eqToHom_trans _ _
  refine ((pushFrame_id t).symm.trans ((congrArg (fun m : forgetObj (J.functor.obj z) ⟶ _ =>
    pushFrame m.1 t) h).symm.trans ((pushFrame_comp _ _ _).trans ?_)))
  exact congrArg (pushFrame (J.fromReadPairs z).1) e

variable {z}

/-- Maps of chains keep these frames. -/
theorem pushFrame_map {z' : (rootPairs hL ρ).obj} (hρ : (colour ρ).isHecke = true) (m : z ⟶ z')
    (s : Option (StartFrame z.fst.1.chain)) :
    pushFrame (RootedChainPoint.Hom.chain (J.functor.map m).1) (J.insertFrame hr z s) =
      J.insertFrame hr z' (pushFrame (RootedChainPoint.Hom.chain m.fst.1) s) := by
  refine (J.insertFrame_eq_iff hr z').2 ?_
  have e := congrArg (fun n : forgetObj (J.functor.obj z) ⟶ (readPairs hL r).obj z' =>
    pushFrame n.1 (J.insertFrame hr z s)) (J.toReadPairs_naturality m)
  refine (pushFrame_comp _ _ _).symm.trans (e.trans ((pushFrame_comp _ _ _).trans ?_))
  refine (congrArg _ (J.pushFrame_toReadPairs hr z s)).trans ?_
  exact pushFrame_readMap (follows_fibre r ((localForget hL ρ).map m.fst)) _ _
    (iff_of_true (keepsStart_readFibre hρ _ _ _) (keepsStart_of_fibre hρ _)) s

variable (z)

/-- **The image under the map that joins the steps** is that of the frame of the chain. -/
theorem pushFrame_union (h₁ : KeepsStart f) (h₂ : KeepsStart o)
    (s : Option (StartFrame z.fst.1.chain)) :
    pushFrame (RootedChainPoint.Hom.chain (J.union.app z)) (J.insertFrame hr z s) =
      pushFrame (rootedTransportChain (exists_isHomLift_of_leftFibrations hL) o z.fst) s := by
  refine (congrArg (fun m : (J.functor.obj z).1.chain ⟶ _ => pushFrame m _)
    (J.union_chain z)).trans ((pushFrame_comp _ _ _).trans ?_)
  refine (congrArg _ (J.pushFrame_toReadPairs hr z s)).trans ?_
  exact pushFrame_readImage (hL := hL) h₁ h₂ hr hf z.fst s

/-- **The image under the map that keeps a step** is that of the frame of the chain. -/
theorem pushFrame_kept (hρ : (colour ρ).isHecke = true) (h₁ : KeepsStart f') (h₂ : KeepsStart o')
    (s : Option (StartFrame z.fst.1.chain)) :
    pushFrame (RootedChainPoint.Hom.chain (J.kept.app z)) (J.insertFrame hr z s) =
      pushFrame (rootedTransportChain (exists_isHomLift_of_leftFibrations hL) o' z.snd)
        (pushFrame z.iso.hom.1 s) := by
  refine (congrArg (fun m : (J.functor.obj z).1.chain ⟶ _ => pushFrame m _)
    (J.kept_chain z)).trans ((pushFrame_comp _ _ _).trans ?_)
  refine (congrArg _ (J.pushFrame_toReadPairs hr z s)).trans ((pushFrame_comp _ _ _).trans ?_)
  refine (congrArg _ (pushFrame_readMap (follows_fibre r z.iso.hom) _ (hr.cast z.snd.2.symm)
    (iff_of_true (keepsStart_readFibre hρ _ _ _) (keepsStart_of_fibre hρ _)) s)).trans ?_
  exact pushFrame_readImage (hL := hL) h₁ h₂ hr hf' z.snd _

/-- **All frames of the chain read are frames of the chain**, when the steps are joined to all
steps. -/
theorem bijective_insertFrame (h₁ : KeepsFrames f) (h₂ : KeepsFrames o)
    (hσ : (colour σ).isHecke = true) : Function.Bijective (J.insertFrame hr z) := by
  have hu := J.isMapOver_union z
  have ht := isMapOver_transportHom (exists_isHomLift_of_leftFibrations hL) o z.fst
  have : IsIso (ChainPoint.Hom.map (RootedChainPoint.Hom.chain (J.union.app z))) :=
    isIso_map_of_isMapOver hu
  have : IsIso (ChainPoint.Hom.map
      (rootedTransportChain (exists_isHomLift_of_leftFibrations hL) o z.fst)) :=
    isIso_map_of_isMapOver ht
  refine (Function.Bijective.of_comp_iff' (bijective_pushFrame (RootedChainPoint.Hom.chain
    (J.union.app z)) (keepsFrames_of_isMapOver h₁ hu)) _).1 ?_
  refine (congrArg Function.Bijective (funext (J.pushFrame_union hr z (h₁.keepsStart hσ)
    (h₂.keepsStart hσ)))).mpr (bijective_pushFrame _ (keepsFrames_of_isMapOver h₂ ht))

end StepInsertion

end SatakeTheory

end
