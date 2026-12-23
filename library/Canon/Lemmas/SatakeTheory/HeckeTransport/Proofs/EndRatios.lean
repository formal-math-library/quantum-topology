import Canon.Lemmas.SatakeTheory.HeckeKernel.Proofs.ChainGerbe
import Canon.Lemmas.SatakeTheory.HeckeTransport.Proofs.CutRoots

/-!
# Ratios of the roots at the ends of a chain

The product of the two square roots of a pair on the Hecke stack is a root at the modified bundle.
So where a pair maps to the roots at the ends of a chain on the curve, each element of its second
root gives a map from the first root of the chain to the last.

## Main definitions

* `SatakeTheory.HeckeTransport.endsRatio`: the map from the first root of the chain to the last.

## Main results

* `SatakeTheory.HeckeTransport.square_endsRatio`: the product of two such maps.
* `SatakeTheory.HeckeTransport.rootMap_endsRatio`: they commute with maps of pairs and of chains.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke DerivedGeometry
  SatakeTheory.ModuleFibre LanglandsTheory.BunPicard SatakeTheory.HeckeKernel
open LanglandsStatement.rootPairs (fstRoot sndRoot pointIso homFst homSnd)
open scoped TensorProduct

namespace SatakeTheory.HeckeTransport

section Algebra

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S} {M N M' P : Type u}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module S M']
  [AddCommGroup P] [Module S P] [Module.Invertible R M] [Module.Invertible S M'] {a : M →ₛₗ[σ] M'}

/-- The maps out of a base change of an invertible module given by its products with elements. -/
def productRatio (ha : Submodule.span S (Set.range a) = ⊤) (b : M ⊗[R] N →ₛₗ[σ] P) :
    N →ₛₗ[σ] (M' →ₗ[S] P) :=
  compSemilinear (fun _ => rfl) (transfer ha b) (TensorProduct.mk R M N).flip

/-- Its value at the given elements. -/
theorem productRatio_apply (ha : Submodule.span S (Set.range a) = ⊤) (b : M ⊗[R] N →ₛₗ[σ] P)
    (x : M) (y : N) : productRatio ha b y (a x) = b (x ⊗ₜ y) :=
  transfer_apply ha b _ x

end Algebra

section Ends

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type u}
  [Fintype ι] {ρ : ModuleOperation.{u + 1}} {l : ι → Fin ρ.tgt.size} {h : IsStep l}
  {L : StackLine (bunStack X (hopfGroup k H))} {M : StackLine (heckeStack X (hopfGroup k H) ι)}
  {φ : StackLine.Iso ((L.pullback (heckeSource X (hopfGroup k H) ι)).tensor M)
    (L.pullback (heckeModified X (hopfGroup k H) ι))}
  {P : (rootPairs (L.pullback (heckeSource X (hopfGroup k H) ι)) M).obj}
  {c : (rootedCurveFibre L ρ).obj} (m : (toEndRoots φ).obj P ⟶ (chainEnds L h).obj c)

/-- The map of the modifications of a map from a pair of roots to those at the ends of a chain. -/
abbrev endsPoint : (fstRoot P).point ⟶ (stepFunctor X H h).obj ((forgetCurveRoots L ρ).obj c) :=
  m.fst.fst

/-- Its map of algebras. -/
abbrev endsMap : (heckeStack X (hopfGroup k H) ι).p.obj (fstRoot P).point ⟶ c.1.chain.algebra :=
  HeckePoint.Hom.map (endsPoint m)

/-- The root at the first bundle of a chain. -/
abbrev startRoot (c : (rootedCurveFibre L ρ).obj) : ModuleCat.{u} c.1.chain.algebra :=
  c.1.rootModule (cutAt ((forgetCurveRoots L ρ).obj c) (GlobalCut.start ρ))

instance (c : (rootedCurveFibre L ρ).obj) : Module.Invertible c.1.chain.algebra (startRoot c) :=
  c.1.invertible _

/-- The root at the last bundle of a chain. -/
abbrev finishRoot (c : (rootedCurveFibre L ρ).obj) : ModuleCat.{u} c.1.chain.algebra :=
  c.1.rootModule (cutAt ((forgetCurveRoots L ρ).obj c) (finish ρ))

/-- Its map of the first bundles with their roots. -/
abbrev endsStart : SquareRootPoint.image (heckeSource X (hopfGroup k H) ι) (StackLine.Iso.refl _)
      (fstRoot P) ⟶ c.1.rootPoint (cutAt ((forgetCurveRoots L ρ).obj c) (GlobalCut.start ρ)) :=
  m.snd

/-- Its map of the modified bundles, from the product of the roots to the last root. -/
abbrev endsFinish : productPoint (heckeModified X (hopfGroup k H) ι) φ P ⟶
    c.1.rootPoint (cutAt ((forgetCurveRoots L ρ).obj c) (finish ρ)) :=
  m.fst.snd

theorem endsStart_point :
    (endsStart m).point = (heckeSource X (hopfGroup k H) ι).map (endsPoint m) :=
  ((Category.comp_id _).symm.trans (m.w.trans (Category.id_comp _))).symm

theorem endsFinish_point :
    (endsFinish m).point = (heckeModified X (hopfGroup k H) ι).map (endsPoint m) :=
  ((Category.comp_id _).symm.trans (m.fst.w.trans (Category.id_comp _))).symm

/-- Its map of the first roots. -/
def endsFirst : (fstRoot P).root →ₛₗ[(endsMap m).hom.toRingHom] startRoot c where
  toFun := (endsStart m).root
  map_add' := map_add _
  map_smul' r x := by
    refine ((endsStart m).root_smul r x).trans ?_
    rw [endsStart_point]
    rfl

/-- Its map from the products of the two roots to the last root. -/
def endsLast : (fstRoot P).root ⊗[(heckeStack X (hopfGroup k H) ι).p.obj (fstRoot P).point]
      transportModule (rootPairs.base_eq P) (sndRoot P).root →ₛₗ[(endsMap m).hom.toRingHom]
    finishRoot c where
  toFun := (endsFinish m).root
  map_add' := map_add _
  map_smul' r x := by
    refine ((endsFinish m).root_smul r x).trans ?_
    rw [endsFinish_point]
    rfl

/-- The first root of a chain is that of the pair over its algebra. -/
theorem span_endsFirst : Submodule.span c.1.chain.algebra (Set.range (endsFirst m)) = ⊤ :=
  (endsStart m).span_range_root

theorem square_endsFirst (x y : (fstRoot P).root) :
    c.1.square _ (endsFirst m x) (endsFirst m y) =
      L.map ((heckeSource X (hopfGroup k H) ι).map (endsPoint m)) ((fstRoot P).square x y) :=
  ((endsStart m).map_square x y).symm.trans (congrArg (fun z => L.map z _) (endsStart_point m))

theorem square_endsLast (x y : (fstRoot P).root ⊗[(heckeStack X (hopfGroup k H) ι).p.obj
      (fstRoot P).point] transportModule (rootPairs.base_eq P) (sndRoot P).root) :
    c.1.square _ (endsLast m x) (endsLast m y) =
      L.map ((heckeModified X (hopfGroup k H) ι).map (endsPoint m))
        (φ.app (fstRoot P).point (rootPairs.squareMap P (x ⊗ₜ y))) :=
  ((endsFinish m).map_square x y).symm.trans (congrArg (fun z => L.map z _) (endsFinish_point m))

/-- **The maps from the first root of a chain to the last** given by elements of the second root
of a pair. -/
def endsRatio : transportModule (rootPairs.base_eq P) (sndRoot P).root
      →ₛₗ[(endsMap m).hom.toRingHom] (startRoot c →ₗ[c.1.chain.algebra] finishRoot c) :=
  productRatio (span_endsFirst m) (endsLast m)

theorem endsRatio_apply (x : (fstRoot P).root)
    (y : transportModule (rootPairs.base_eq P) (sndRoot P).root) :
    endsRatio m y (endsFirst m x) = endsLast m (x ⊗ₜ y) :=
  productRatio_apply _ _ x y

/-- The product of two of them is the map of the lines given by the square in the pair. -/
theorem square_endsRatio (y y' : transportModule (rootPairs.base_eq P) (sndRoot P).root)
    {v : cutValue c.1.chain L (cutAt ((forgetCurveRoots L ρ).obj c) (GlobalCut.start ρ))
      →ₗ[c.1.chain.algebra] cutValue c.1.chain L (cutAt ((forgetCurveRoots L ρ).obj c) (finish ρ))}
    (hv : ∀ x : L.module ((heckeSource X (hopfGroup k H) _).obj
      ((stepFunctor X H h).obj ((forgetCurveRoots L ρ).obj c))),
        φ.app ((stepFunctor X H h).obj ((forgetCurveRoots L ρ).obj c))
          (x ⊗ₜ M.map (endsPoint m) (rootPairs.sndSquare P y y')) = v x) (x x' : startRoot c) :
    v (c.1.square _ x x') = c.1.square _ (endsRatio m y x) (endsRatio m y' x') := by
  let sb : startRoot c →ₗ[c.1.chain.algebra] startRoot c →ₗ[c.1.chain.algebra]
    cutValue c.1.chain L (cutAt ((forgetCurveRoots L ρ).obj c) (GlobalCut.start ρ)) := c.1.square _
  let sa : finishRoot c →ₗ[c.1.chain.algebra] finishRoot c →ₗ[c.1.chain.algebra]
    cutValue c.1.chain L (cutAt ((forgetCurveRoots L ρ).obj c) (finish ρ)) := c.1.square _
  suffices sb.compr₂ v = sa.compl₁₂ (endsRatio m y) (endsRatio m y') from
    LinearMap.congr_fun₂ this x x'
  refine LinearMap.ext_on (span_endsFirst m) ?_
  rintro _ ⟨p, rfl⟩
  refine LinearMap.ext_on (span_endsFirst m) ?_
  rintro _ ⟨p', rfl⟩
  refine (congrArg v (square_endsFirst m p p')).trans ((hv _).symm.trans ?_)
  refine (φ.naturality (endsPoint m) ((fstRoot P).square p p' ⊗ₜ
    rootPairs.sndSquare P y y')).trans ((square_endsLast m (p ⊗ₜ y) (p' ⊗ₜ y')).symm.trans ?_)
  exact congrArg₂ (fun z w => sa z w) (endsRatio_apply m p y).symm (endsRatio_apply m p' y').symm

variable {m} {P' : (rootPairs (L.pullback (heckeSource X (hopfGroup k H) ι)) M).obj}
  {c' : (rootedCurveFibre L ρ).obj} {m' : (toEndRoots φ).obj P' ⟶ (chainEnds L h).obj c'}
  {ψ : P ⟶ P'} {f : c ⟶ c'} (e : (toEndRoots φ).map ψ ≫ m' = m ≫ (chainEnds L h).map f)

include e

theorem rootMap_endsFirst (x : (fstRoot P).root) :
    RootedGlobalChain.Hom.rootMap f.1
        (cutAt_lift ((forgetCurveRoots L ρ).map f) (GlobalCut.start ρ)) (endsFirst m x) =
      endsFirst m' ((homFst ψ).root x) :=
  DFunLike.congr_fun (congrArg SquareRootPoint.Hom.root
    (congrArg ClassicalPrestack.FiberProductPoint.Hom.snd e)).symm x

theorem rootMap_endsLast (x : (fstRoot P).root ⊗[(heckeStack X (hopfGroup k H) ι).p.obj
      (fstRoot P).point] transportModule (rootPairs.base_eq P) (sndRoot P).root) :
    RootedGlobalChain.Hom.rootMap f.1
        (cutAt_lift ((forgetCurveRoots L ρ).map f) (finish ρ)) (endsLast m x) =
      endsLast m' (rootPairs.productRoot ψ x) := by
  have e₁ := congrArg ClassicalPrestack.FiberProductPoint.Hom.snd
    (congrArg ClassicalPrestack.FiberProductPoint.Hom.fst e)
  exact (DFunLike.congr_fun (congrArg SquareRootPoint.Hom.root e₁) x).symm

/-- **They commute with maps of pairs and of chains.** -/
theorem rootMap_endsRatio (y : transportModule (rootPairs.base_eq P) (sndRoot P).root)
    (x : startRoot c) :
    endsRatio m' ((homSnd ψ).root y) (RootedGlobalChain.Hom.rootMap f.1
        (cutAt_lift ((forgetCurveRoots L ρ).map f) (GlobalCut.start ρ)) x) =
      RootedGlobalChain.Hom.rootMap f.1
        (cutAt_lift ((forgetCurveRoots L ρ).map f) (finish ρ)) (endsRatio m y x) := by
  let g₀ := RootedGlobalChain.Hom.rootMap f.1
    (cutAt_lift ((forgetCurveRoots L ρ).map f) (GlobalCut.start ρ))
  let g₁ := RootedGlobalChain.Hom.rootMap f.1
    (cutAt_lift ((forgetCurveRoots L ρ).map f) (finish ρ))
  suffices compSemilinear (fun _ => rfl) (endsRatio m' ((homSnd ψ).root y)) g₀ =
    compSemilinear (fun _ => rfl) g₁ (endsRatio m y) from LinearMap.congr_fun this x
  refine LinearMap.ext_on (span_endsFirst m) ?_
  rintro _ ⟨p, rfl⟩
  refine (congrArg (endsRatio m' ((homSnd ψ).root y)) (rootMap_endsFirst e p)).trans
    ((endsRatio_apply m' _ _).trans (Eq.trans ?_ (congrArg g₁ (endsRatio_apply m p y)).symm))
  exact (rootMap_endsLast e (p ⊗ₜ y)).symm

end Ends

end SatakeTheory.HeckeTransport

end
