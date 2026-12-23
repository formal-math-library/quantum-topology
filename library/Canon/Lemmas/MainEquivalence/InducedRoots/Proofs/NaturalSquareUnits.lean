import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RunDetLine
import Canon.Lemmas.MainEquivalence.InducedRoots.CarriedRatios
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.RootProducts

/-!
# The unit that compares squares of products of canonical roots is natural

## Main results

* `MainEquivalence.isRunPushed_square`: the squares of roots along a map of chains with roots.
* `MainEquivalence.IsSquareUnit.map_eq`: the unit between the squares of products of canonical roots
  and the ratios of lines is natural in the chains.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement SatakeTheory
open SatakeTheory.Tori (bunHopfMap)
open scoped TensorProduct

namespace MainEquivalence

/-- Scalars that agree on the values of a map into an invertible module at generators. -/
theorem eq_of_smul_eq_on_span {R S M M' N : Type*} [CommRing R] [CommRing S] {σ : R →+* S}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module S N]
    [Module.Invertible S N] {φ : M →ₛₗ[σ] N} (hφ : Submodule.span S (Set.range φ) = ⊤)
    (e : M' ≃ₗ[R] M) {U : Set M'} (hU : Submodule.span R U = ⊤) {a b : S}
    (h : ∀ u ∈ U, a • φ (e u) = b • φ (e u)) : a = b := by
  have h' : a • φ.comp e.toLinearMap = b • φ.comp e.toLinearMap := LinearMap.ext_on hU h
  refine (Module.Invertible.toModuleEnd_bijective S N).1 (LinearMap.ext_on hφ ?_)
  rintro _ ⟨u, rfl⟩
  obtain ⟨u, rfl⟩ := e.surjective u
  exact DFunLike.congr_fun h' u

section Push

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

include hH in
/-- The squares of roots along a map of chains with roots. -/
theorem isRunPushed_square {C C' : RootedChainPoint.{u, w} k H X}
    (g : RootedChainPoint.Hom C C') {D : RootSet C.chain.operation}
    {D' : RootSet C'.chain.operation} (hD : RootSet.IsComap g.chain.operation D D')
    (t : C.root D ⊗[C.chain.algebra] C.root D) :
    ChainPoint.IsRunPushed g.chain hD (C.square D t)
      (C'.square D' (TensorProduct.map (g.root hD) (g.root hD) t)) := by
  obtain ⟨p, -, hp⟩ := LanglandsTheory.exists_runPushMap hH g.chain hD
  refine (hp _ _).2 ?_
  induction t using TensorProduct.induction_on with
  | zero => exact ((congrArg _ (map_zero _)).trans (map_zero _)).trans ((congrArg p
      (map_zero _)).trans (map_zero p)).symm
  | tmul x y => exact (hp _ _).1 (g.root_square hD x y)
  | add x y hx hy => exact ((congrArg _ (map_add _ _ _)).trans (map_add _ _ _)).trans (
      (congrArg₂ (· + ·) hx hy).trans ((congrArg p (map_add _ _ _)).trans (map_add p _ _)).symm)

include hH in
/-- The scalars of multiples of relative determinants that are pushed to each other. -/
theorem smul_eq_of_isRunPushed {C C' : ChainPoint.{u, w} X (hopfGroup k H)}
    (g : ChainPoint.Hom C C') {D : RootSet C.operation} {D' : RootSet C'.operation}
    (hD : RootSet.IsComap g.operation D D') {v : C.algebra} {v' : C'.algebra} {x x' : C.RunDet D}
    {y y' : C'.RunDet D'} (hx : x = v • x') (hy : y = v' • y')
    (h : ChainPoint.IsRunPushed g hD x y) (h' : ChainPoint.IsRunPushed g hD x' y') :
    v' • y' = g.map.hom v • y' := by
  obtain ⟨p, -, hp⟩ := LanglandsTheory.exists_runPushMap hH g hD
  subst hx hy
  exact ((hp _ _).1 h).trans ((map_smulₛₗ p _ _).trans (congrArg _ ((hp _ _).1 h').symm))

end Push

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H'] [HopfAlgebra k H']
  [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')] {hH : IsReductive k H}
  {hH' : IsReductive k H'} {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X} {F : AdjointForm k H}
  {F' : AdjointForm k H'} {R L' : StackLine (bunStack X (hopfGroup k H'))}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {P : ObjectProperty (ChainPoint.{u, w} X (hopfGroup k H'))}
  {hP : ∀ B, P B → hasSpinorCharts π 𝒜 F F' B} (M : RootProduct hH hH' R hP)
  {A A' : GlobalChain.{u, w} X (hopfGroup k H')} {B B' : ColourChain.{u, w} X (hopfGroup k H')}

/-- Products of canonical roots are natural on tensor products. -/
theorem RootProduct.map_mul_natural {f : CrossChain A B} {f' : CrossChain A' B'} {a : A ⟶ A'}
    {h : B ⟶ B'} (e : f.postcomp h = f'.precomp a) (hB : P B.chain) (hB' : P B'.chain)
    {D : RootSet B.chain.operation} {D' : RootSet B'.chain.operation}
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D')
    {h₀ : (f.cut D.before rfl).1 ≤ (f'.cut D'.before rfl).1.lift (GlobalChain.Hom.operation a)}
    {h₁ : (f.cut D.after rfl).1 ≤ (f'.cut D'.after rfl).1.lift (GlobalChain.Hom.operation a)}
    {r s : f.LineRatio R D.before D.after rfl rfl}
    {r' s' : f'.LineRatio R D'.before D'.after rfl rfl}
    (hr : R.Carries (GlobalChain.cutMap a h₀) (GlobalChain.cutMap a h₁) r r')
    (hs : R.Carries (GlobalChain.cutMap a h₀) (GlobalChain.cutMap a h₁) s s')
    (t : chartedLine hH' (hP _ hB) D ⊗[B.chain.algebra] chartedLine hH' (hP _ hB) D) :
    TensorProduct.map
        (RootedChainPoint.Hom.root (inducedRootColourMap hH (hP _ hB) (hP _ hB') h).point hD)
        (RootedChainPoint.Hom.root (inducedRootColourMap hH (hP _ hB) (hP _ hB') h).point hD)
        (TensorProduct.map (M.mul f hB D r) (M.mul f hB D s) t) =
      TensorProduct.map (M.mul f' hB' D' r') (M.mul f' hB' D' s')
        (TensorProduct.map
          (RootedChainPoint.Hom.root (chartedColourMap hH' (hP _ hB) (hP _ hB') h).point hD)
          (RootedChainPoint.Hom.root (chartedColourMap hH' (hP _ hB) (hP _ hB') h).point hD)
          t) := by
  induction t using TensorProduct.induction_on with
  | zero => exact (congrArg _ (map_zero _)).trans ((map_zero _).trans
      ((congrArg _ (map_zero _)).trans (map_zero _)).symm)
  | tmul x y =>
    exact congrArg₂ (TensorProduct.tmul _)
      (M.mul_natural e hB hB' hD h₀ h₁ hr x) (M.mul_natural e hB hB' hD h₀ h₁ hs y)
  | add x y hx hy => exact (congrArg _ (map_add _ _ _)).trans ((map_add _ _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans
        ((congrArg _ (map_add _ _ _)).trans (map_add _ _ _)).symm))

variable {M} (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))
  {χ : RatioFamily.{u, w} L} {χ' : RatioFamily.{u, w} L'} (hχ : IsDetRatio χ)
  (hχ' : IsDetRatio χ')

include hχ hχ' in
/-- The units at a square of chains agree on each product of ratios. -/
theorem IsSquareUnit.smul_eq {f : CrossChain A B} {f' : CrossChain A' B'} {a : A ⟶ A'}
    {h : B ⟶ B'} (e : f.postcomp h = f'.precomp a) {hB : P B.chain} {hB' : P B'.chain}
    {v : (B.chain.algebra)ˣ} {v' : (B'.chain.algebra)ˣ} (hv : IsSquareUnit i M χ χ' f hB v)
    (hv' : IsSquareUnit i M χ χ' f' hB' v') {D : RootSet B.chain.operation}
    {D' : RootSet B'.chain.operation}
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D')
    {h₀ : (f.cut D.before rfl).1 ≤ (f'.cut D'.before rfl).1.lift (GlobalChain.Hom.operation a)}
    {h₁ : (f.cut D.after rfl).1 ≤ (f'.cut D'.after rfl).1.lift (GlobalChain.Hom.operation a)}
    {c : f.LineRatio L' D.before D.after rfl rfl} {c' : f'.LineRatio L' D'.before D'.after rfl rfl}
    (hc : L'.Carries (GlobalChain.cutMap a h₀) (GlobalChain.cutMap a h₁) c c')
    {r s : f.LineRatio R D.before D.after rfl rfl}
    {r' s' : f'.LineRatio R D'.before D'.after rfl rfl}
    (hr : R.Carries (GlobalChain.cutMap a h₀) (GlobalChain.cutMap a h₁) r r')
    (hs : R.Carries (GlobalChain.cutMap a h₀) (GlobalChain.cutMap a h₁) s s') :
    (v' : B'.chain.algebra) •
        χ (crossMap (inducedGlobal π A') (induced π B'.chain) f') D'
          (lineRatio i (inducedGlobal π A') (induced π B'.chain) f' D'.before D'.after rfl rfl
            (tensorRatio f' c' (tensorRatio f' r' s'))) =
      (ChainPoint.Hom.map (ColourChain.Hom.chain h)).hom (v : B.chain.algebra) •
        χ (crossMap (inducedGlobal π A') (induced π B'.chain) f') D'
          (lineRatio i (inducedGlobal π A') (induced π B'.chain) f' D'.before D'.after rfl rfl
            (tensorRatio f' c' (tensorRatio f' r' s'))) := by
  have e' : (crossMap (inducedGlobal π A) (induced π B.chain) f).postcomp
        (inducedColourMap (induced π B.chain) (induced π B'.chain) h) =
      (crossMap (inducedGlobal π A') (induced π B'.chain) f').precomp
        ((inducedGlobal π A).map (inducedGlobal π A') a) :=
    (crossMap_postcomp _ _ _ f h).symm.trans ((congrArg (crossMap _ _) e).trans
      (crossMap_precomp _ _ _ f' a))
  obtain ⟨t, ht⟩ := ((chartedColour hH' (hP _ hB)).point.square_bijective D).2 (χ' f D c)
  have h₂ := isRunPushed_square hH' (chartedColourMap hH' (hP _ hB) (hP _ hB') h).point hD t
  rw [ht] at h₂
  have h₃ : (chartedColour hH' (hP _ hB')).square D' (TensorProduct.map
      (RootedChainPoint.Hom.root (chartedColourMap hH' (hP _ hB) (hP _ hB') h).point hD)
      (RootedChainPoint.Hom.root (chartedColourMap hH' (hP _ hB) (hP _ hB') h).point hD) t) =
        χ' f' D' c' :=
    (HeckeAssembly.isRunPushed_ratio_iff hχ' e hD hc _).1 h₂
  have h₅ := isRunPushed_square hH (inducedRootColourMap hH (hP _ hB) (hP _ hB') h).point hD
    (TensorProduct.map (M.mul f hB D r) (M.mul f hB D s) t)
  rw [M.map_mul_natural e hB hB' hD hr hs t] at h₅
  have h₇ := (HeckeAssembly.isRunPushed_ratio_iff hχ e' hD (h₀ := h₀) (h₁ := h₁)
    (carries_cutLine i _ _ rfl (carries_tensorRatio hc (carries_tensorRatio hr hs))) _).2 rfl
  exact smul_eq_of_isRunPushed hH
    (ColourChain.Hom.chain (inducedColourMap (induced π B.chain) (induced π B'.chain) h)) hD
    (hv.square_eq D c r s t ht) (hv'.square_eq D' c' r' s' _ h₃) h₅ h₇

include hχ hχ' in
/-- **The unit that compares squares is natural.** -/
theorem IsSquareUnit.map_eq [Nonempty (RootSet B'.chain.operation)] {f : CrossChain A B}
    {f' : CrossChain A' B'} {a : A ⟶ A'} {h : B ⟶ B'} (e : f.postcomp h = f'.precomp a)
    {hB : P B.chain} {hB' : P B'.chain} {v : (B.chain.algebra)ˣ} {v' : (B'.chain.algebra)ˣ}
    (hv : IsSquareUnit i M χ χ' f hB v) (hv' : IsSquareUnit i M χ χ' f' hB' v') :
    (ChainPoint.Hom.map (ColourChain.Hom.chain h)).hom (v : B.chain.algebra) = v' := by
  obtain ⟨D'⟩ := ‹Nonempty (RootSet B'.chain.operation)›
  have hD := RootSet.isComap_comap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D'
  have h₀ := cut_le_of_square e hD.before_le_lift D'.labels_nonempty rfl rfl
  have h₁ := cut_le_of_square e hD.after_le_lift D'.labels_nonempty rfl rfl
  obtain ⟨l, hl, hl'⟩ := exists_carriedRatio L' f f' a h₀ h₁
  obtain ⟨m, hm, hm'⟩ := exists_carriedRatio R f f' a h₀ h₁
  have key := fun c r s => hv.smul_eq i hχ hχ' e hv' hD (hl' c) (hm' r) (hm' s)
  have := LanglandsSpectral.invertible_runDet_chainPoint hH
    (inducedColour (induced π B'.chain)).chain D'
  refine (eq_of_smul_eq_on_span
    (hχ.span_range (crossMap (inducedGlobal π A') (induced π B'.chain) f') D')
    (lineRatio i (inducedGlobal π A') (induced π B'.chain) f' D'.before D'.after rfl rfl)
    (span_image2_tensorRatio f' hl (span_image2_tensorRatio f' hm hm)) ?_).symm
  rintro _ ⟨_, ⟨c, rfl⟩, _, ⟨_, ⟨r, rfl⟩, _, ⟨s, rfl⟩, rfl⟩, rfl⟩
  exact key c r s

end MainEquivalence
