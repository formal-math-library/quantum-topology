import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.Proofs.ActionHoms
import Canon.Lemmas.SatakeTheory.HeckeSlices.LastRoots
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.SliceValue
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ColourLabels

/-!
# Maps of chains with a given last bundle

Let one Hecke colour act, and let two chains with roots have the same last bundle.  A map of their
modifications without roots gives one of their discs without roots, and the maps of chains over the
one are the maps of discs with roots over the other.

## Main results

* `SatakeTheory.HeckeSlices.exists_discChainHom`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite SSet
open ClassicalLanglands LanglandsStatement DerivedGeometry LanglandsSpectral LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (FiberProductPoint)
open LanglandsStatement.HeckeActionOperad
open SatakeTheory.CoarseFunctor SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre SatakeTheory.Tori

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {e : (squareRootGerbe L).obj}

section Step

variable {ρ : ModuleOperation.{u + 1}} {ι : Type u} [Fintype ι] {l : ι → Fin ρ.tgt.size}
  {h : IsStep l} {x : ULift.{u} (Fin ρ.tgt.size) →
    ((algSpec (CommRingCat.of k)).obj (op (bundleAt e).algebra) ⟶ X)}
  {z z' : (sliceTotal (cutTuple L (finish ρ)) (tupleAt e x)).obj}

omit [IsAlgClosed k] in
/-- A map of the last bundles with a root from the given one is that of the maps of chains over the
same map without roots. -/
theorem rootFunctor_map_eq {φ : z ⟶ z'}
    {t : (cutTuple L (finish ρ)).obj z.1 ⟶ (cutTuple L (finish ρ)).obj z'.1} (hz : z.2 ≫ t = z'.2)
    (ht : SquareRootPoint.Hom.point (FiberProductPoint.Hom.fst t) =
      (cutFunctor (finish ρ)).map ((forgetCurveRoots L ρ).map φ.1)) :
    (rootFunctor L (finish ρ)).map φ.1 = FiberProductPoint.Hom.fst t :=
  congrArg FiberProductPoint.Hom.fst ((((squareRootGerbe L).prod (pointsStack X
    (ULift.{u} (Fin ρ.tgt.size)))).existsUnique_factor z.2 z'.2 _ ((((squareRootGerbe L).prod
      (pointsStack X (ULift.{u} (Fin ρ.tgt.size)))).p.map_comp z.2 t).symm.trans
        (congrArg _ hz))).unique ⟨congrArg BunPoint.Hom.map ((rootHom_point φ.1 _).trans ht.symm),
          φ.2⟩ ⟨rfl, hz⟩)

/-- A map of modifications is one of chains without roots, with one of the last bundles. -/
theorem exists_lastHom (μ : (chainSlice e x h).obj z ⟶ (chainSlice e x h).obj z') :
    ∃ (f : (forgetCurveRoots L ρ).obj z.1 ⟶ (forgetCurveRoots L ρ).obj z'.1)
      (t : (cutTuple L (finish ρ)).obj z.1 ⟶ (cutTuple L (finish ρ)).obj z'.1),
      (stepFunctor X H h).map f = μ.1 ∧ z.2 ≫ t = z'.2 ∧
        SquareRootPoint.Hom.point (FiberProductPoint.Hom.fst t) =
          GlobalChain.cutMap f.1 (congrArg Subtype.val (cutAt_lift f (finish ρ))).le ∧
        FiberProductPoint.Hom.snd t = (tupleFunctor X (hopfGroup k H) ρ).map f := by
  let m : (chainStep L h).obj z.1 ⟶ (chainStep L h).obj z'.1 := μ.1
  have hm : (squareRootGerbeProj L).map (FiberProductPoint.Hom.fst z.2) ≫
      (heckeModified X (hopfGroup k H) ι).map m =
        (squareRootGerbeProj L).map (FiberProductPoint.Hom.fst z'.2) :=
    congrArg Subtype.val μ.2
  obtain ⟨t, ⟨ht, hz⟩, -⟩ := ((squareRootGerbe L).prod
    (pointsStack X (ULift.{u} (Fin ρ.tgt.size)))).existsUnique_factor z.2 z'.2
      ((heckeStack X (hopfGroup k H) ι).p.map m)
      (congrArg (fun q => (bunStack X (hopfGroup k H)).p.map q) hm)
  have ht₁ : (squareRootGerbeProj L).map (FiberProductPoint.Hom.fst t) =
      (heckeModified X (hopfGroup k H) ι).map m :=
    ((bunStack X (hopfGroup k H)).existsUnique_factor
      ((squareRootGerbeProj L).map (FiberProductPoint.Hom.fst z.2))
      ((squareRootGerbeProj L).map (FiberProductPoint.Hom.fst z'.2))
      ((heckeStack X (hopfGroup k H) ι).p.map m)
      (congrArg (fun q => (bunStack X (hopfGroup k H)).p.map q) hm)).unique
        ⟨ht, congrArg (fun q => (squareRootGerbeProj L).map (FiberProductPoint.Hom.fst q)) hz⟩
        ⟨rfl, hm⟩
  have hτ : HeckePoint.Hom.map m = (FiberProductPoint.Hom.snd t).val := ht.symm.trans
    ((Category.comp_id _).symm.trans ((FiberProductPoint.Hom.w t).trans (Category.id_comp _)))
  obtain ⟨f, hf⟩ := exists_map_stepFunctor h m (FiberProductPoint.Hom.snd t) hτ
  refine ⟨f, t, hf, hz, ht₁.trans ?_, CategoryOfElements.ext _ _ _ (hτ.symm.trans ?_)⟩
  · exact congrArg (fun q => (heckeModified X (hopfGroup k H) ι).map q) hf.symm
  · exact congrArg (fun q => HeckePoint.Hom.map q) hf.symm

end Step

variable [Algebra.FiniteType k H] {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

section Disc

variable {a a' : (actionFibre L (id : Fin (0 + 1) → Fin (0 + 1))).obj}

omit [IsAlgClosed k] in
/-- The cut before the modification on the disc. -/
theorem cutBefore_crossDisc (D : RootSet (colourDisc hG a).colourChain.chain.operation) :
    (crossDisc hG a).chain.cutBefore D =
      cutAt ((forgetCurveRoots L _).obj a) (GlobalCut.start _) :=
  Subtype.ext ((congrArg (fun n => (crossDisc hG a).chain.operation.lift
    ((colourDisc hG a).colourChain.node n)) (before_eq_startNode (heckeInputs_colourDisc hG a) D
      (colourDisc_isHecke hG a))).trans (lift_discStart hG a))

omit [IsAlgClosed k] in
/-- The cut after the modification on the disc. -/
theorem cutAfter_crossDisc (D : RootSet (colourDisc hG a).colourChain.chain.operation) :
    (crossDisc hG a).chain.cutAfter D = cutAt ((forgetCurveRoots L _).obj a) (finish _) :=
  Subtype.ext ((congrArg (fun n => (crossDisc hG a).chain.operation.lift
    ((colourDisc hG a).colourChain.node n)) (after_eq_endNode (heckeInputs_colourDisc hG a) D
      (colourDisc_isHecke hG a))).trans (lift_discEnd hG a))

omit [IsAlgClosed k] in
/-- **A map of chains without roots** has one lift to the roots for a map of the last roots and one
of the roots on the discs. -/
theorem existsUnique_hom_of_colourDisc
    (f : (forgetCurveRoots L _).obj a ⟶ (forgetCurveRoots L _).obj a')
    (ψ : colourDisc hG a ⟶ colourDisc hG a')
    (ho : RootedColourChain.Hom.operation ψ = eqToHom ((discPoint_obj_operation hG _ _).trans
      (discPoint_obj_operation hG _ _).symm))
    (hψ : (crossDisc hG a').chain.precomp f.1 =
      (crossDisc hG a).chain.postcomp (RootedColourChain.Hom.colourChain ψ))
    (r : (rootFunctor L (finish _)).obj a ⟶ (rootFunctor L (finish _)).obj a')
    (hr : SquareRootPoint.Hom.point r =
      GlobalChain.cutMap f.1 (congrArg Subtype.val (cutAt_lift f (finish _))).le) :
    ∃! φ : a ⟶ a', (forgetCurveRoots L _).map φ = f ∧ (rootFunctor L (finish _)).map φ = r ∧
      (discPoint hG _).map ((chainColour hG _).map φ) = ψ := by
  obtain ⟨D⟩ := nonempty_rootSet_colourDisc hG a'
  obtain ⟨g, ⟨hg, hgr, hx⟩, hu⟩ := existsUnique_rootedHom_of_last hχ (crossDisc hG a')
    ((crossDisc hG a).postcomp hχ ψ) f.1 hψ
    (fun E => (LocalHecke.subsingleton_rootSet (heckeInputs_colourDisc hG a')).elim E D)
    (cutBefore_crossDisc hG D) (cutAfter_crossDisc hG D) (eq_start_or_eq_finish_cutAt a')
    (fun h => (isStep_colourAction _).finish_ne_start (cutAt_injective _ h.symm))
    (cutAt_lift f _) r hr
  refine ⟨⟨g, IsHomLift.of_fac' _ _ _ a.2 a'.2 ((congrArg GlobalChain.Hom.operation hg).trans
    ((hom_operation f).trans (by simp; rfl)))⟩, ⟨Subtype.ext hg, hgr _, ?_⟩, fun φ hφ =>
      Subtype.ext (hu φ.1 ⟨congrArg Subtype.val hφ.1, fun _ => hφ.2.1,
        (crossDisc_naturality hG φ).trans (congrArg _ hφ.2.2)⟩)⟩
  exact eq_of_postcomp_crossDisc hG ((discPoint_map_operation hG _ _).trans ho.symm)
    ((crossDisc_naturality hG _).symm.trans hx)

end Disc

variable {x : specOver (BunPoint.algebra ((squareRootGerbeProj L).obj e)) ⟶ X}
  {z z' : (chainsTo e x).obj}

/-- **Maps of chains with a given last bundle** over one of their modifications are the maps of
their discs over one without roots. -/
theorem exists_discChainHom (μ : (chainsToSlice e x).obj z ⟶ (chainsToSlice e x).obj z') :
    ∃ c : (colourDisc hG z.1).point.chain ⟶ (colourDisc hG z'.1).point.chain,
      (∀ ψ : (colourDisc hG z.1).point ⟶ (colourDisc hG z'.1).point,
        (RootedChainPoint.toChain k H X).map ψ = c → ∃! φ : z ⟶ z', discHom hG φ.1 = ψ) ∧
      ∀ φ : z ⟶ z', (chainsToSlice e x).map φ = μ ↔
        (RootedChainPoint.toChain k H X).map (discHom hG φ.1) = c := by
  obtain ⟨f, t, hf, hz, ht, ht'⟩ := exists_lastHom μ
  obtain ⟨⟨o, c, hoc⟩, ⟨ho, hc, hm⟩, hu⟩ := CrossChain.existsUnique_factor
    (eqToHom ((operation_crossDisc hG z.1).1.trans (operation_crossDisc hG z'.1).1.symm))
    (crossDisc hG z.1).chain ((crossDisc hG z'.1).chain.precomp f.1)
    (inv (crossDisc hG z.1).chain.map ≫ GlobalChain.Hom.map f.1 ≫ (crossDisc hG z'.1).chain.map)
    ((postcomp_eq_precomp (operation_eq ((forgetCurveRoots L _).obj z.1))
      (operation_eq ((forgetCurveRoots L _).obj z'.1)) (operation_crossDisc hG z.1).1
      (operation_crossDisc hG z'.1).1 (operation_crossDisc hG z.1).2
      (operation_crossDisc hG z'.1).2).trans (congrArg
        (fun q => (crossDisc hG z'.1).chain.operation.precomp q) (hom_operation f).symm))
    (IsIso.hom_inv_id_assoc _ _)
  have h₁ (φ : z ⟶ z') : (chainsToSlice e x).map φ = μ ↔ (forgetCurveRoots L _).map φ.1 = f :=
    ⟨fun h => stepFunctor_map_injective isStep_id ((congrArg Subtype.val h).trans hf.symm),
      fun h => CategoryOfElements.ext _ _ _
        ((congrArg (stepFunctor X H isStep_id).map h).trans hf)⟩
  have h₂ (φ : z ⟶ z') : (forgetCurveRoots L _).map φ.1 = f ↔
      (RootedChainPoint.toChain k H X).map (discHom hG φ.1) = c := by
    have hn := crossDisc_chain_naturality hG φ.1
    refine ⟨fun h => ?_, fun h => (h₁ φ).1 ?_⟩
    · have hn' := hn.symm.trans (congrArg (fun q => (crossDisc hG z'.1).chain.precomp q)
        (congrArg Subtype.val h))
      exact congrArg ColourChain.Hom.chain (hu _ ⟨discPoint_map_operation hG _ _,
        (IsIso.eq_inv_comp _).2 (congrArg CrossChain.map hn'), hn'⟩)
    · have hn' : GlobalChain.Hom.map (RootedGlobalChain.Hom.chain φ.1.1) ≫
          (crossDisc hG z'.1).chain.map = GlobalChain.Hom.map f.1 ≫ (crossDisc hG z'.1).chain.map :=
        (congrArg CrossChain.map hn).trans ((congrArg (fun q => (crossDisc hG z.1).chain.map ≫
          ChainPoint.Hom.map q) h).trans ((IsIso.eq_inv_comp _).1 hc))
      exact (Hecke.existsUnique_hom_of_isPush _ (Hecke.isPush_modification μ)).unique
        (((cancel_mono _).1 hn').trans (congrArg (fun q => HeckePoint.Hom.map q) hf)) rfl
  refine ⟨c, fun ψ hψ => ?_, fun φ => (h₁ φ).trans (h₂ φ)⟩
  subst hψ
  obtain ⟨φ₁, ⟨hφ₁, hr, hx⟩, hu'⟩ := existsUnique_hom_of_colourDisc hG f ⟨o, ψ, hoc⟩ ho hm.symm
    (FiberProductPoint.Hom.fst t) ht
  have e₁ : (cutTuple L (finish _)).map φ₁ = t := FiberProductPoint.Hom.ext hr
    ((congrArg (tupleFunctor X (hopfGroup k H) _).map hφ₁).trans ht'.symm)
  refine ⟨CategoryOfElements.homMk _ _ φ₁ ((congrArg (z.2 ≫ ·) e₁).trans hz),
    congrArg RootedColourChain.Hom.point hx, fun θ hθ => ?_⟩
  have hθ' : (forgetCurveRoots L _).map θ.1 = f := (h₂ θ).2 (congrArg _ hθ)
  subst hθ'
  exact CategoryOfElements.ext _ _ _ (hu' θ.1 ⟨rfl, rootFunctor_map_eq hz ht,
    RootedColourChain.Hom.ext' ((discPoint_map_operation hG _ _).trans ho.symm) hθ⟩)

end SatakeTheory.HeckeSlices

end
