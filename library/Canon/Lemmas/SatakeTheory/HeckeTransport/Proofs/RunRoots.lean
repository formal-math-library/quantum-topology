import Canon.Lemmas.SatakeTheory.HeckeTransport.Proofs.DiscGerbe
import Canon.Lemmas.SatakeTheory.HeckeTransport.Proofs.EndRatios
import Canon.Lemmas.SatakeTheory.HeckeTransport.Proofs.RatioIso

/-!
# Roots of relative determinants and roots of runs

A pair of square roots on the Hecke stack maps to the roots at the ends of a chain on the curve,
which maps to a chain on discs.  Then the second root of the pair, one of the relative determinant,
maps to the root of the run on discs under the ends of the chain.

## Main definitions

* `SatakeTheory.HeckeTransport.IsRunRoot`: a map is this one.

## Main results

* `SatakeTheory.HeckeTransport.exists_isRunRoot`
* `SatakeTheory.HeckeTransport.IsRunRoot.comp_eq`: the map is natural.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory
open DerivedGeometry LanglandsTheory.Hecke LanglandsSpectral
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
open LanglandsStatement.FactorisationOperation (Label labelMap)
open LanglandsStatement.rootPairs (fstRoot sndRoot pointIso homFst homSnd)

namespace SatakeTheory.HeckeTransport

set_option backward.isDefEq.lazyProjDelta false

section Categories

theorem comp_comp_eq {C : Type*} [Category C] {a b c d e z : C} {p : a ⟶ b} {q : b ⟶ c} {r : c ⟶ d}
    {s : a ⟶ e} {t : e ⟶ c} {v : e ⟶ z} {w : z ⟶ d} (h : p ≫ q = s ≫ t) (h' : t ≫ r = v ≫ w) :
    p ≫ q ≫ r = (s ≫ v) ≫ w := by
  rw [reassoc_of% h, h', Category.assoc]

end Categories

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}

section Square

variable {ι : Type} [Fintype ι] {A : RootedGlobalChain.{u, u + 1} L}
  {B : RootedColourChain.{u, u + 1} k H X} {d c : GlobalCut A.chain.operation}
  {N : GlobalNode A.chain.operation} {l : ULift.{u} ι → Fin A.chain.operation.tgt.size}
  {hd : d.1 ≤ N} {hc : c.1 ≤ N} {hl : N.punctured ⊆ Set.range l}
  {D : RootSet B.colourChain.chain.operation} {f : RootedCrossChain χ A B}
  {j : ι → Label (ColourOperation.toFactorisation.obj B.operation)}
  {hb : Set.range (fun i => B.colourChain.label (j i)) = D.labels}

/-- The relative determinant of the product of two maps of roots is the product of their roots. -/
theorem detMap_eq_pairRoots (hf : IsIso f.chain.map)
    (hu : IsUnder f.chain.operation D j d c N l)
    {μ : LocalHeckePoint.Hom (HeckePoint.toLocal (chainPoint hd hc hl))
      (B.colourChain.chain.runPoint D (fun i => B.colourChain.label (j i)) hb)}
    (hμ : IsStepRun hd hc hl f.chain hb μ)
    {t : (HeckePoint.toLocal (chainPoint hd hc hl)).relativeDet}
    {u u' : A.rootModule d →ₗ[A.chain.algebra] A.rootModule c}
    (h : ∀ v, IsStepRatio hd hc hl hH χ f.chain hb (Subtype.ext hu.before) (Subtype.ext hu.after) v
      t → ∀ x x' : A.rootModule d, v (A.square d x x') = A.square c (u x) (u' x')) :
    LocalHeckePoint.detMap hH μ t = pairRoots hH B.point D hb
      (cutRoot f (Subtype.ext hu.before) (Subtype.ext hu.after) u)
      (cutRoot f (Subtype.ext hu.before) (Subtype.ext hu.after) u') := by
  obtain ⟨θ, hθ, hθ'⟩ := exists_stepRatio (L := L) (χ := χ) (hd := hd) (hc := hc) (hl := hl)
    (hj := hb) hH hu
  obtain ⟨v, rfl⟩ := surjective_of_span_range Function.surjective_id θ hθ t
  have hv := (hθ' v _).2 rfl
  obtain ⟨μ', hμ', h'⟩ := hv.exists_run
  obtain rfl := hμ'.eq hμ hu.before.ge
  exact h'.trans (congrArg (pointDet hH B.colourChain.chain D hb)
    (square_cutRoot f _ _ (h v hv)).symm)

end Square

section Root

variable {n : ℕ} {ρ : ModuleOperation.{u + 1}} {l : ULift.{u} (Fin (n + 1)) → Fin ρ.tgt.size}
  {h : IsStep l} {φ : HeckeLineIso hH L n}
  {P : (heckeRoots L (localHeckeLine hH X (Fin (n + 1))) heckeRestriction).obj}
  {c : (rootedCurveFibre L ρ).obj} (m : (toEndRoots φ).obj P ⟶ (chainEnds L h).obj c)
  {B : RootedColourChain.{u, u + 1} k H X} (f : RootedCrossChain χ c.1 B)
  {D : RootSet B.colourChain.chain.operation}
  {b : Fin (n + 1) → Label B.colourChain.chain.operation} (hb : Set.range b = D.labels)

/-- A map from the second root of a pair to that of a run on discs is that of a map of chains. -/
structure IsRunRoot (N : SquareRootPoint.image heckeRestriction (StackLine.Iso.refl _) (sndRoot P) ⟶
    (runRoot hH B.point D hb).point) : Prop where
  point : ∃ μ, IsStepRun (cutAt_le_nodeAt ((forgetCurveRoots L ρ).obj c) (start_le_offNode l))
      (cutAt_le_nodeAt ((forgetCurveRoots L ρ).obj c) h.finish_le_offNode)
      (nodeAt_punctured_subset ((forgetCurveRoots L ρ).obj c) subset_rfl) f.chain hb μ ∧
    N.point = LocalHeckePoint.Hom.comp (heckeRestriction.map ((pointIso P).inv ≫ endsPoint m)) μ
  root (h₀ : f.chain.cutBefore D = cutAt ((forgetCurveRoots L ρ).obj c) (GlobalCut.start ρ))
    (h₁ : f.chain.cutAfter D = cutAt ((forgetCurveRoots L ρ).obj c) (finish ρ))
    (y : transportModule (rootPairs.base_eq P) (sndRoot P).root) :
    N.root y = cutRoot f h₀ h₁ (endsRatio m y)

variable {m f}

/-- The map of algebras of the morphism of the local Hecke stack. -/
theorem IsStepRun.map_comp_eq {μ} (hμ : IsStepRun
      (cutAt_le_nodeAt ((forgetCurveRoots L ρ).obj c) (start_le_offNode l))
      (cutAt_le_nodeAt ((forgetCurveRoots L ρ).obj c) h.finish_le_offNode)
      (nodeAt_punctured_subset ((forgetCurveRoots L ρ).obj c) subset_rfl) f.chain hb μ) :
    LocalHeckePoint.Hom.map
        (LocalHeckePoint.Hom.comp (heckeRestriction.map ((pointIso P).inv ≫ endsPoint m)) μ) =
      eqToHom (rootPairs.base_eq P).symm ≫ endsMap m ≫ f.chain.map :=
  (congrArg₂ (fun a b => (a ≫ endsMap m) ≫ b) (rootPairs.map_inv P) hμ.map).trans
    (Category.assoc _ _ _)

variable {τ : ColourOperation.{u + 1}} {o : CrossMap ρ τ}
  {j₀ : Fin (n + 1) → Label (ColourOperation.toFactorisation.obj τ)}

/-- **Roots of the relative determinant map to roots of runs.** -/
theorem exists_isRunRoot (hφ : IsRatioIso hH χ φ h o j₀) (hB : B.operation = τ)
    (hf : IsIso f.chain.map) (ho : HEq f.chain.operation o)
    {j : Fin (n + 1) → Label (ColourOperation.toFactorisation.obj B.operation)} (hj : HEq j j₀)
    (eb : b = fun i => B.colourChain.label (j i))
    (hu : IsUnder f.chain.operation D j (cutAt ((forgetCurveRoots L ρ).obj c) (GlobalCut.start ρ))
      (cutAt ((forgetCurveRoots L ρ).obj c) (finish ρ))
      (nodeAt ((forgetCurveRoots L ρ).obj c) (HeckeKernel.offNode l))
      fun i => labelAt ((forgetCurveRoots L ρ).obj c) (l i)) :
    ∃ N, IsRunRoot hH m f hb N := by
  subst eb
  obtain ⟨μ, hμ⟩ := exists_isStepRun
    (hd := cutAt_le_nodeAt ((forgetCurveRoots L ρ).obj c) (start_le_offNode l))
    (hc := cutAt_le_nodeAt ((forgetCurveRoots L ρ).obj c) h.finish_le_offNode)
    (hl := nodeAt_punctured_subset ((forgetCurveRoots L ρ).obj c) subset_rfl) f.chain hb hu
  have h₀ : f.chain.cutBefore D = cutAt ((forgetCurveRoots L ρ).obj c) (GlobalCut.start ρ) :=
    Subtype.ext hu.before
  have h₁ : f.chain.cutAfter D = cutAt ((forgetCurveRoots L ρ).obj c) (finish ρ) :=
    Subtype.ext hu.after
  let I : SquareRootPoint (localHeckeLine hH X (Fin (n + 1))) :=
    SquareRootPoint.image heckeRestriction (StackLine.Iso.refl _) (sndRoot P)
  let Q : SquareRootPoint (localHeckeLine hH X (Fin (n + 1))) := (runRoot hH B.point D hb).point
  let ν : I.point ⟶ Q.point :=
    LocalHeckePoint.Hom.comp (heckeRestriction.map ((pointIso P).inv ≫ endsPoint m)) μ
  let g : I.root →+ Q.root := (cutRoot f h₀ h₁).toAddMonoidHom.comp (endsRatio m).toAddMonoidHom
  have hg (r : (localHeckeStack X (hopfGroup k H) (Fin (n + 1))).p.obj I.point) (y : I.root) :
      g (r • y) = ((localHeckeStack X (hopfGroup k H) (Fin (n + 1))).p.map ν).hom r • g y := by
    have e₁ := transportModule_symm_smul (rootPairs.base_eq P).symm (sndRoot P).root r y
    have e₂ : (localHeckeStack X (hopfGroup k H) (Fin (n + 1))).p.map ν =
        eqToHom (rootPairs.base_eq P).symm ≫ endsMap m ≫ f.chain.map := hμ.map_comp_eq hH hb
    refine (congrArg (fun z => cutRoot f h₀ h₁ (endsRatio m z)) e₁).trans ?_
    rw [(endsRatio m).map_smulₛₗ, (cutRoot f h₀ h₁).map_smulₛₗ, e₂]
    rfl
  have hq (y y' : I.root) : (localHeckeLine hH X (Fin (n + 1))).map ν (I.square y y') =
      Q.square (g y) (g y') := by
    let M : StackLine (heckeStack X (hopfGroup k H) (ULift.{u} (Fin (n + 1)))) :=
      (localHeckeLine hH X (Fin (n + 1))).pullback heckeRestriction
    let t : M.module ((stepFunctor X H h).obj ((forgetCurveRoots L ρ).obj c)) :=
      M.map (endsPoint m) (rootPairs.sndSquare P y y')
    have e : (localHeckeLine hH X (Fin (n + 1))).map ν (I.square y y') =
        LocalHeckePoint.detMap hH μ t :=
      (LocalHeckePoint.detMap_comp hH _ μ _).trans (congrArg (LocalHeckePoint.detMap hH μ)
        (M.map_comp (pointIso P).inv (endsPoint m) ((sndRoot P).square y y')))
    exact e.trans (detMap_eq_pairRoots hH hf hu hμ fun v hv => square_endsRatio m y y'
      (hφ ((forgetCurveRoots L ρ).obj c) B.colourChain hB f.chain hf ho D j hj hb hu v t hv))
  obtain ⟨N, hN, hN'⟩ := exists_squareRootPoint_hom ν g hg hq
  exact ⟨N, ⟨μ, hμ, hN⟩, fun _ _ y => DFunLike.congr_fun hN' y⟩

variable {hH hb}

/-- Over one algebra they are maps over its identity. -/
theorem IsRunRoot.exists_map_eq {N} (hN : IsRunRoot hH m f hb N)
    (hm : ∃ h, endsMap m = eqToHom h) (hf : ∃ h, f.chain.map = eqToHom h) :
    ∃ h, (squareRootGerbe (localHeckeLine hH X (Fin (n + 1)))).p.map N = eqToHom h := by
  obtain ⟨μ, hμ, hN⟩ := hN.point
  obtain ⟨h, hm⟩ := hm
  obtain ⟨h', hf⟩ := hf
  refine ⟨(rootPairs.base_eq P).symm.trans (h.trans h'),
    (congrArg LocalHeckePoint.Hom.map hN).trans ((hμ.map_comp_eq hH hb).trans ?_)⟩
  rw [hm, hf]
  exact (congrArg _ (eqToHom_trans _ _)).trans (eqToHom_trans _ _)

variable {P' : (heckeRoots L (localHeckeLine hH X (Fin (n + 1))) heckeRestriction).obj}
  {c' : (rootedCurveFibre L ρ).obj} {m' : (toEndRoots φ).obj P' ⟶ (chainEnds L h).obj c'}
  {ψ : P ⟶ P'} {g : c ⟶ c'} {B' : RootedColourChain.{u, u + 1} k H X}
  {f' : RootedCrossChain χ c'.1 B'} {D' : RootSet B'.colourChain.chain.operation}
  {b' : Fin (n + 1) → Label B'.colourChain.chain.operation} {hb' : Set.range b' = D'.labels}
  {q : B ⟶ B'}

/-- **They commute with maps** of pairs of roots and of chains on the curve and on discs. -/
theorem IsRunRoot.comp_eq (hχ : IsDetRatio χ) {N N'} (hN : IsRunRoot hH m f hb N)
    (hN' : IsRunRoot hH m' f' hb' N')
    (e : (toEndRoots φ).map ψ ≫ m' = m ≫ (chainEnds L h).map g)
    (E : f.postcomp hχ q = f'.precomp g.1 hχ)
    (hD : RootSet.IsComap
      (ChainPoint.Hom.operation (RootedColourChain.Hom.colourChain q).chain) D D')
    (eb : ∀ i, b i = labelMap
      (ChainPoint.Hom.operation (RootedColourChain.Hom.colourChain q).chain) (b' i))
    (h₀ : f.chain.cutBefore D = cutAt ((forgetCurveRoots L ρ).obj c) (GlobalCut.start ρ))
    (h₁ : f.chain.cutAfter D = cutAt ((forgetCurveRoots L ρ).obj c) (finish ρ))
    (h₀' : f'.chain.cutBefore D' = cutAt ((forgetCurveRoots L ρ).obj c') (GlobalCut.start ρ))
    (h₁' : f'.chain.cutAfter D' = cutAt ((forgetCurveRoots L ρ).obj c') (finish ρ))
    {T : (runRoot hH B.point D hb).point ⟶ (runRoot hH B'.point D' hb').point}
    (hT : T.point = ChainPoint.runMap (RootedColourChain.Hom.colourChain q).chain hb hb' hD eb)
    (hT' : ∀ x, T.root x = RootedChainPoint.Hom.root (RootedColourChain.Hom.point q) hD x) :
    SquareRootPoint.imageMap heckeRestriction (StackLine.Iso.refl _) (homSnd ψ) ≫ N' = N ≫ T := by
  refine SquareRootPoint.Hom.ext ?_ (AddMonoidHom.ext fun y => ?_)
  · obtain ⟨μ, hμ, hμN⟩ := hN.point
    obtain ⟨μ', hμ', hμN'⟩ := hN'.point
    let a := (forgetCurveRoots L ρ).map g
    have e₁ : (pointIso P).inv ≫ (homFst ψ).point = (homSnd ψ).point ≫ (pointIso P').inv :=
      (Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv _).2 (rootPairs.comp_pointIso ψ)).trans
        (Category.assoc _ _ _))
    have e₂ : (homFst ψ).point ≫ endsPoint m' = endsPoint m ≫ (stepFunctor X H h).map a :=
      congrArg ClassicalPrestack.FiberProductPoint.Hom.fst
        (congrArg ClassicalPrestack.FiberProductPoint.Hom.fst e)
    have e₃ : (homSnd ψ).point ≫ (pointIso P').inv ≫ endsPoint m' =
        ((pointIso P).inv ≫ endsPoint m) ≫ (stepFunctor X H h).map a := by
      rw [← Category.assoc, ← e₁, Category.assoc, e₂, Category.assoc]
    have e₄ : heckeRestriction.map (homSnd ψ).point ≫
        heckeRestriction.map ((pointIso P').inv ≫ endsPoint m') =
          heckeRestriction.map ((pointIso P).inv ≫ endsPoint m) ≫
            heckeRestriction.map ((stepFunctor X H h).map a) := by
      rw [← heckeRestriction.map_comp, e₃, heckeRestriction.map_comp]
    have E' : f.chain.postcomp (RootedColourChain.Hom.colourChain q) =
        f'.chain.precomp (RootedGlobalChain.Hom.chain g.1) := congrArg RootedCrossChain.chain E
    have r₁ := (congrArg Subtype.val (cutAt_lift a (GlobalCut.start ρ))).le
    have r₂ := (congrArg Subtype.val (cutAt_lift a (finish ρ))).le
    have r₃ := (nodeAt_lift a (HeckeKernel.offNode l)).le
    have r₄ := fun i => labelAt_eq a (l i)
    have r₅ := (congrArg Subtype.val h₀).ge
    have r₆ := (congrArg Subtype.val h₀').ge
    have e₅ := comp_comp_eq e₄ (hμ.comp_eq hμ' E' hD eb r₁ r₂ r₃ r₄ r₅ r₆)
    refine Eq.trans (b := LocalHeckePoint.Hom.comp
      (heckeRestriction.map (homSnd ψ).point) N'.point) rfl
        (Eq.trans ?_ (Eq.refl (LocalHeckePoint.Hom.comp N.point T.point)))
    rw [hT, hμN, hμN']
    exact e₅
  · have e₁ := root_cutRoot hχ E hD h₀ h₁ h₀' h₁' (cutAt_lift ((forgetCurveRoots L ρ).map g) _)
      (cutAt_lift ((forgetCurveRoots L ρ).map g) _) (rootMap_endsRatio e y)
    exact (hN'.root h₀' h₁' ((homSnd ψ).root y)).trans (e₁.symm.trans
      ((congrArg T.root (hN.root h₀ h₁ y)).trans (hT' _)).symm)

end Root

end SatakeTheory.HeckeTransport

end
