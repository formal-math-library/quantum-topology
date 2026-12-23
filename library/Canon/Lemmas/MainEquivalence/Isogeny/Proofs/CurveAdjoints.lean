import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CurveTransports
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.LiftedCurveChains
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.CutOutParts
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.FactoringLoci

/-!
# Crystals on chains on the curve along an isogeny

An isogeny maps the chains of modifications on the curve of its source to those of its target with a
lift of their last part.  Crystals have images along this map.

## Main results

* `MainEquivalence.isUniversallyLeftAdjointable_toCurveLifts_of_isIntegralHom`,
  `MainEquivalence.isUniversallyLeftAdjointable_toCurveLifts`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry ModuleOperation
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProduct fiberProductFst fiberProductSnd
  FiberProductPoint)
open LanglandsTheory LanglandsTheory.Hecke
open LanglandsTheory.Kashiwara (CutOut avoiding)
open SatakeTheory.HeckeKernel (pairLift)
open SatakeTheory.MainEquivalence (isogenyHom isIntegralHom_isogenyHom)
open SatakeTheory.Tori (bunHopfMap)

namespace MainEquivalence

section Forget

variable {k : Type u} [CommRing k] {X G : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [GrpObj G] (L : StackLine (bunStack X G)) {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ)

/-- **The chain of a part of a chain with roots is the part of its chain.** -/
def curveRootsAlong : (rootedCurveTransport L o).comp (forgetCurveRoots L σ) ≅
    (forgetCurveRoots L ρ).comp (curveTransport X G o) :=
  BasedNatIso.mkNatIso (forgetCurveTransportIso L o) fun a =>
    IsHomLift.of_fac' _ _ _ (BasedFunctor.w_obj ((rootedCurveTransport L o).comp
      (forgetCurveRoots L σ)) a) (BasedFunctor.w_obj ((forgetCurveRoots L ρ).comp
        (curveTransport X G o)) a) ((map_fibreTransportIso_hom (RootedGlobalChain.toChain L) (𝟭 _)
          rfl (rootedCurveBase_exists_lift L) (rootedCurveBase_existsUnique_factor L)
          curveBase_exists_lift curveBase_existsUnique_factor o a).trans (by simp))

/-- The comparison is under the chain. -/
theorem toChain_map_curveTransportHom (a : (rootedCurveFibre L ρ).obj) :
    (RootedGlobalChain.toChain L).map (transportHom (rootedCurveBase L)
        (rootedCurveBase_exists_lift L) o a) =
      transportHom (curveBase X G) curveBase_exists_lift o ((forgetCurveRoots L ρ).obj a) ≫
        ((curveRootsAlong L o).inv.app a).1 := by
  have h := (fibreTransportApp_spec (RootedGlobalChain.toChain L) (𝟭 _) rfl
    (rootedCurveBase_exists_lift L) curveBase_exists_lift curveBase_existsUnique_factor o a).2
  have h' := congrArg Subtype.val (fibreTransportApp (RootedGlobalChain.toChain L) (𝟭 _) rfl
    (rootedCurveBase_exists_lift L) curveBase_exists_lift curveBase_existsUnique_factor
      o a).hom_inv_id
  refine Eq.trans ?_ (congrArg (· ≫ _) h)
  exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) h'.symm).trans
    (Category.assoc _ _ _).symm)

end Forget

section Isogeny

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ))) {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ)

variable (φ X) in
/-- The chains on the curve over an operation along an isogeny, without roots. -/
abbrev plainCurveAlong (ρ : ModuleOperation.{u + 1}) :
    (curveFibre X (hopfGroup k H₁) ρ).toBasedCategory ⥤ᵇ
      (curveFibre X (hopfGroup k H₂) ρ).toBasedCategory :=
  fibreFunctor (globalChainFunctor φ X) (𝟭 _) rfl _ curveBase_existsUnique_factor _
    curveBase_existsUnique_factor ρ

/-- The chains of the second group with a lift of a part and a chain of the first without roots
over the lift. -/
abbrev plainCurveLifts : ClassicalPrestack k :=
  fiberProduct (curveTransport X (hopfGroup k H₁) o) ((fiberProductSnd (rootedCurveTransport L₂ o)
    (curveFibreMap i σ)).comp (forgetCurveRoots L₁ σ))

/-- The map of the chains with roots to them. -/
def toPlainCurveLifts :
    (rootedCurveFibre L₁ ρ).toBasedCategory ⥤ᵇ (plainCurveLifts i o).toBasedCategory :=
  pairLift (forgetCurveRoots L₁ ρ) (toCurveLifts i o) (curveRootsAlong L₁ o).inv

variable {o} (q : (plainCurveLifts i o).obj)

/-- The map of the chain of the first group to its part. -/
def plainPartMap :
    (globalChainFunctor φ X).obj q.fst.1 ⟶ (globalChainFunctor φ X).obj q.snd.snd.1.chain :=
  (globalChainFunctor φ X).map (transportHom (curveBase X (hopfGroup k H₁)) curveBase_exists_lift o
    q.fst ≫ q.iso.hom.1)

/-- The map of the chain of the second group to the part. -/
def rootedPartMap : q.snd.fst.1.chain ⟶ (globalChainFunctor φ X).obj q.snd.snd.1.chain :=
  (RootedGlobalChain.toChain L₂).map (transportHom (rootedCurveBase L₂)
    (rootedCurveBase_exists_lift L₂) o q.snd.fst ≫ q.snd.iso.hom.1)

variable (o) in
/-- The points whose chain of the second group is induced from that of the first. -/
def inducedCurvePoints : Set (plainCurveLifts i o).obj :=
  {q | ∃ w : (plainCurveAlong φ X ρ).obj q.fst ⟶ (forgetCurveRoots L₂ ρ).obj q.snd.fst,
    w.1 ≫ rootedPartMap i q = plainPartMap i q}

end Isogeny

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ))) {ρ : ModuleOperation.{u + 1}}

/-- The image of a chain with roots is induced. -/
theorem toPlainCurveLifts_obj_mem (a : (rootedCurveFibre L₁ ρ).obj) :
    (toPlainCurveLifts i (toLastPart ρ)).obj a ∈ inducedCurvePoints i (toLastPart ρ) :=
  ⟨𝟙 ((plainCurveAlong φ X ρ).obj ((forgetCurveRoots L₁ ρ).obj a)), (Category.id_comp _).trans
    ((congrArg (RootedGlobalChain.toChain L₂).map
      (rootedGlobalFunctor_map_transportHom i (toLastPart ρ) a)).symm.trans
        (congrArg (globalChainFunctor φ X).map
          (toChain_map_curveTransportHom L₁ (toLastPart ρ) a)))⟩

/-- **Every induced point receives a map from a chain with roots.** -/
theorem exists_hom_of_mem_inducedCurvePoints {q : (plainCurveLifts i (toLastPart ρ)).obj}
    (hq : q ∈ inducedCurvePoints i (toLastPart ρ)) :
    ∃ a, Nonempty ((toPlainCurveLifts i (toLastPart ρ)).obj a ⟶ q) := by
  obtain ⟨w, hw⟩ := hq
  have hi : IsIso w.1 := isIso_of_comp_eq (p := curveBase X (hopfGroup k H₂)) w hw
    (isIso_snd_map_transportHom_comp (rootedCurveBase_exists_lift L₂) (a := q.snd.fst)
      q.snd.iso)
    (isIso_snd_map_transportHom_comp (p := curveBase X (hopfGroup k H₁)) curveBase_exists_lift
      (a := q.fst) q.iso)
  have : IsIso w := isIso_of_isIso_map w (inferInstanceAs (IsIso
    ((curveBase X (hopfGroup k H₂) ⋙ CategoryTheory.Prod.snd _ _).map w.1)))
  obtain ⟨⟨c, hc⟩, ⟨a₂, b, χ, hχ⟩, ξ, hξ⟩ := q
  let v : (plainCurveAlong φ X ρ).obj ⟨c, hc⟩ ⟶ (forgetCurveRoots L₂ ρ).obj a₂ := w
  have : IsIso v := ‹_›
  obtain ⟨C, e, n₀, hn₀⟩ := exists_rootedGlobalChain_over i (E := a₂.1) (P := c) (inv v).1
  subst e
  have hn₀' : (RootedGlobalChain.toChain L₂).map n₀ = (inv v).1 :=
    (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·)
      ((globalChainFunctor φ X).map_id C.chain)).symm.trans hn₀)
  let a : (rootedCurveFibre L₁ ρ).obj := ⟨C, hc⟩
  have := (inv v).2
  let m₀ : a₂ ⟶ (curveFibreMap i ρ).obj a := ⟨n₀, IsHomLift.of_fac' _ _ _ a₂.2 hc
    ((congrArg (fun x : a₂.1.chain ⟶ (globalChainFunctor φ X).obj C.chain =>
      ((curveBase X (hopfGroup k H₂)).map x).1) hn₀').trans (IsHomLift.fac'
        (curveBase X (hopfGroup k H₂) ⋙ CategoryTheory.Prod.fst _ _) (𝟙 ρ) (inv v).1))⟩
  have hm₀ : (forgetCurveRoots L₂ ρ).map m₀ = inv v := Subtype.ext hn₀'
  have : IsIso m₀ := isIso_of_isIso_map m₀ (by
    change IsIso ((curveFibre X (hopfGroup k H₂) ρ).p.map ((forgetCurveRoots L₂ ρ).map m₀))
    rw [hm₀]
    exact @Functor.map_isIso _ _ _ _ _ _ (curveFibre X (hopfGroup k H₂) ρ).p (inv v)
      IsIso.inv_isIso)
  let g := inv m₀
  have hg : (RootedGlobalChain.toChain L₂).map g.1 = w.1 := by
    refine congrArg Subtype.val (show (forgetCurveRoots L₂ ρ).map g = v from ?_)
    refine ((cancel_epi (inv v)).1 (Eq.trans ?_ (IsIso.inv_hom_id v).symm))
    exact (congrArg (· ≫ _) hm₀.symm).trans (((forgetCurveRoots L₂ ρ).map_comp m₀ g).symm.trans
      ((congrArg (forgetCurveRoots L₂ ρ).map (IsIso.hom_inv_id m₀)).trans
        ((forgetCurveRoots L₂ ρ).map_id a₂)))
  let o := toLastPart ρ
  let n₁ : C.chain ⟶ b.1.chain := transportHom (curveBase X (hopfGroup k H₁)) curveBase_exists_lift
    o ⟨C.chain, hc⟩ ≫ ξ.hom.1
  let n₂ : (rootedGlobalFunctor X i).obj C ⟶ (rootedGlobalFunctor X i).obj b.1 :=
    g.1 ≫ transportHom (rootedCurveBase L₂) (rootedCurveBase_exists_lift L₂) o a₂ ≫ χ.hom.1
  obtain ⟨n, hn, hn'⟩ := exists_rootedGlobalHom_eq i (T := inducedGlobal φ C.chain)
    (S := inducedGlobal φ b.1.chain) (f := n₁) (g := n₂)
    (hw.symm.trans (congrArg (· ≫ _) hg.symm))
  obtain ⟨m, hm⟩ := exists_transportHom_comp_eq (rootedCurveBase_exists_lift L₁)
    (rootedCurveBase_existsUnique_factor L₁) (f := o) (a := a) (b := b) n
    ((congrArg (fun x : C.chain ⟶ b.1.chain => ((curveBase X (hopfGroup k H₁)).map x).1) hn).trans
      (fst_map_transportHom_comp curveBase_exists_lift (a := ⟨C.chain, hc⟩) ξ.hom))
  let l : (toCurveLifts i o).obj a ⟶ ⟨a₂, b, χ, hχ⟩ := ⟨g, m,
    operationTransport_map_comp_eq (p := rootedCurveBase L₂)
      (hfac := rootedCurveBase_existsUnique_factor L₂)
      (rootedGlobalFunctor_map_transportHom i o a).symm rfl
      (hn'.symm.trans ((congrArg (rootedGlobalFunctor X i).map hm.symm).trans
        ((rootedGlobalFunctor X i).map_comp _ _)))⟩
  exact ⟨a, ⟨𝟙 _, l, operationTransport_map_comp_eq (p := curveBase X (hopfGroup k H₁))
    (hfac := curveBase_existsUnique_factor) (toChain_map_curveTransportHom L₁ o a).symm rfl
    ((Category.id_comp _).trans (hn.symm.trans
      (congrArg (RootedGlobalChain.toChain L₁).map hm.symm)))⟩⟩

variable [IsAlgClosed k]

/-- Maps into reduced points are those of the chains with roots, along an integral map of groups. -/
theorem bijective_toPlainCurveLifts_map [Algebra.Smooth k H₁]
    (hφ : IsIntegralHom (isogenyHom φ).left) (a b : (rootedCurveFibre L₁ ρ).obj)
    (hb : _root_.IsReduced ((rootedCurveFibre L₁ ρ).p.obj b)) :
    Function.Bijective ((toPlainCurveLifts i (toLastPart ρ)).map : (a ⟶ b) → _) := by
  obtain ⟨hi, hs⟩ := bijective_toCurveLifts_map_of_isIntegralHom i hφ a b hb
  refine ⟨fun m m' e => hi (congrArg FiberProductPoint.Hom.snd e), fun g => ?_⟩
  obtain ⟨m, hm⟩ := hs g.snd
  let Γ := toPlainCurveLifts i (toLastPart ρ)
  let E := (fiberProductSnd (rootedCurveTransport L₂ (toLastPart ρ)) (curveFibreMap i _)).comp
    (forgetCurveRoots L₁ _)
  refine ⟨m, FiberProductPoint.Hom.ext (curveTransport_map_injective ?_) hm⟩
  exact (cancel_mono (Γ.obj b).iso.hom).1 ((Γ.map m).w.trans
    ((congrArg (fun x => (Γ.obj a).iso.hom ≫ E.map x) hm).trans g.w.symm))

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H₂)]

/-- **The induced points are cut out.** -/
theorem cutOut_inducedCurvePoints (hH₂ : IsReductive k H₂) :
    CutOut _ (inducedCurvePoints i (toLastPart ρ))
      (avoiding _ (inducedCurvePoints i (toLastPart ρ))) := by
  refine (hasClosedLifts_toLastPart hH₂ ρ).cutOut_of_maps
    (Q := plainCurveLifts i (toLastPart ρ))
    ((fiberProductFst _ _).comp (plainCurveAlong φ X ρ))
    ((fiberProductSnd _ _).comp ((fiberProductFst _ _).comp (forgetCurveRoots L₂ ρ)))
    (fun q => (plainCurveAlong φ X _).obj ((forgetCurveRoots L₁ _).obj q.snd.snd))
    (n := fun q => plainPartMap i q) (m := fun q => rootedPartMap i q)
    (fun q => fst_map_transportHom_comp curveBase_exists_lift (a := q.fst) q.iso.hom)
    (fun q => fst_map_transportHom_comp (rootedCurveBase_exists_lift L₂) (a := q.snd.fst)
      q.snd.iso.hom)
    (fun q => isIso_snd_map_transportHom_comp (rootedCurveBase_exists_lift L₂)
      (a := q.snd.fst) q.snd.iso)
    fun l => ⟨(plainCurveAlong φ X _).map ((forgetCurveRoots L₁ _).map l.snd.snd), ?_, ?_⟩
  · exact ((globalChainFunctor φ X).map_comp _ _).symm.trans ((congrArg (globalChainFunctor φ X).map
      (comp_transportHom_comp_eq (p := curveBase X (hopfGroup k H₁)) rfl l.w)).trans
        ((globalChainFunctor φ X).map_comp _ _))
  · exact congrArg (RootedGlobalChain.toChain L₂).map
      (comp_transportHom_comp_eq (hfac := rootedCurveBase_existsUnique_factor L₂) rfl l.snd.w)

variable [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)]

/-- **Crystals on chains on the curve have images along an integral map of groups**: the map to the
chains of its target with a lift of their last part is universally left adjointable. -/
theorem isUniversallyLeftAdjointable_toCurveLifts_of_isIntegralHom
    (hφ : IsIntegralHom (isogenyHom φ).left) (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂) :
    Prestack.IsUniversallyLeftAdjointable (deRhamMap (toCurveLifts i (toLastPart ρ))) :=
  have := hH₁.1
  isUniversallyLeftAdjointable_of_cutOut
    (isUniversallyLeftAdjointable_curveTransport_toLastPart hH₁ ρ)
    (cutOut_inducedCurvePoints i hH₂) (toPlainCurveLifts i _)
    (fun a _ => toPlainCurveLifts_obj_mem i a) (bijective_toPlainCurveLifts_map i hφ)
    fun _ hq _ => exists_hom_of_mem_inducedCurvePoints i hq

variable {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁]
  [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] {P₁ : Pinning k H₁ Λ₁}
  {P₂ : Pinning k H₂ Λ₂} {f : Λ₂ →+ Λ₁}

/-- **Crystals on chains on the curve have images along an isogeny.** -/
theorem isUniversallyLeftAdjointable_toCurveLifts (h : IsIsogeny P₁ P₂ φ f) (hH₁ : IsReductive k H₁)
    (hH₂ : IsReductive k H₂) :
    Prestack.IsUniversallyLeftAdjointable (deRhamMap (toCurveLifts i (toLastPart ρ))) :=
  isUniversallyLeftAdjointable_toCurveLifts_of_isIntegralHom i
    (isIntegralHom_isogenyHom hH₁ hH₂ h) hH₁ hH₂

end MainEquivalence
