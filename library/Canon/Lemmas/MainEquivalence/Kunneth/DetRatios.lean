import Canon.LanglandsStatement.SemilinearTransfer
import Canon.Lemmas.MainEquivalence.Kunneth.LineRatios

/-!
# Ratios of determinant lines for bundles of a second group

Let bundles of a second group that belong to those of a first have the same relative determinants,
and let a line on the stack of bundles of the first group have the same values as a second line at
them.  Then an identification of the ratios of the second line with relative determinants gives one
for the first line at each restriction of a chain from the curve to discs.

## Main definitions

* `MainEquivalence.DetExtension.ratioMap`: the identification for the first line.

## Main results

* `MainEquivalence.DetExtension.span_range_ratioMap`: it is onto.
* `MainEquivalence.DetExtension.ratioMap_precomp`,
  `MainEquivalence.DetExtension.isRunPushed_ratioMap_iff`,
  `MainEquivalence.DetExtension.isRunComposite_ratioMap`: it is compatible with maps of chains and
  with composites of runs.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral SatakeTheory.Tori

namespace MainEquivalence.DetExtension

variable {k : Type u} [Field k] [IsAlgClosed k] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
  [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {R : CommAlgCat.{u} k}
  {𝓔 : TorsorTransfer (hopfGroup k H₁) (hopfGroup k H₂) (X ⊗ testScheme R)}
  (d : DetExtension.{u, w} 𝓔) {L₁ : StackLine (bunStack X (hopfGroup k H₁))}
  {L₂ : StackLine (bunStack X (hopfGroup k H₂))} (i : LineExtension.{u, w} 𝓔 L₁ L₂)
  {A A' : GlobalChain.{u, w} X (hopfGroup k H₁)} {B B' : ColourChain.{u, w} X (hopfGroup k H₁)}
  {a : R ⟶ A.algebra} {a' : R ⟶ A'.algebra} {b : R ⟶ B.chain.algebra} {b' : R ⟶ B'.chain.algebra}
  (T : CurveBundles 𝓔 A a) (T' : CurveBundles 𝓔 A' a') (S : ChainBundles 𝓔 B.chain b)
  (S' : ChainBundles 𝓔 B'.chain b') (f : CrossChain A B)

/-- The relative determinant of a run on discs, as that of the bundles of the second group. -/
def colourDet (D : RootSet B.chain.operation) :
    B.chain.RunDet D ≃ₗ[B.chain.algebra] (colourBundles S).chain.RunDet D := by
  with_reducible exact d.runDet S D

theorem isRunPushed_colourDet_iff (l : B ⟶ B')
    (hl : b ≫ ChainPoint.Hom.map (ColourChain.Hom.chain l) = b') {D : RootSet B.chain.operation}
    {D' : RootSet B'.chain.operation}
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain l)) D D')
    {ω : B.chain.RunDet D} {ω' : B'.chain.RunDet D'} :
    ChainPoint.IsRunPushed (ColourChain.Hom.chain (colourBundlesMap S S' l hl)) hD
      (d.colourDet S D ω) (d.colourDet S' D' ω') ↔
        ChainPoint.IsRunPushed (ColourChain.Hom.chain l) hD ω ω' := by
  delta colourDet
  with_reducible exact d.isRunPushed_iff S S' (ColourChain.Hom.chain l) hl hD

theorem isRunComposite_colourDet_iff {D₁ D₂ D₃ : RootSet B.chain.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) {ω₁ : B.chain.RunDet D₁} {ω₂ : B.chain.RunDet D₂}
    {ω₃ : B.chain.RunDet D₃} :
    (colourBundles S).chain.IsRunComposite h (d.colourDet S D₁ ω₁) (d.colourDet S D₂ ω₂)
      (d.colourDet S D₃ ω₃) ↔ B.chain.IsRunComposite h ω₁ ω₂ ω₃ := by
  delta colourDet
  with_reducible exact d.isRunComposite_iff S h

/-- **The map from the quotients of the first line to the relative determinant of a run.** -/
def ratioMap (hf : a ≫ f.map = b) (D : RootSet B.chain.operation)
    (r : (crossExtension T S f hf).RatioMap L₂ D) : f.RatioMap L₁ D :=
  compSemilinear (fun _ => rfl) (d.colourDet S D).symm.toLinearMap
    (compSemilinear (fun _ => rfl) r (i.ratio T S f hf D.before D.after rfl rfl).toLinearMap)

theorem ratioMap_apply (hf : a ≫ f.map = b) {D : RootSet B.chain.operation}
    (r : (crossExtension T S f hf).RatioMap L₂ D) (x : f.LineRatio L₁ D.before D.after rfl rfl) :
    d.ratioMap i T S f hf D r x =
      (d.colourDet S D).symm (r (i.ratio T S f hf D.before D.after rfl rfl x)) :=
  rfl

/-- Its image generates the relative determinant if that for the second line does. -/
theorem span_range_ratioMap (hf : a ≫ f.map = b) {D : RootSet B.chain.operation}
    {r : (crossExtension T S f hf).RatioMap L₂ D}
    (hr : Submodule.span B.chain.algebra (Set.range r) = ⊤) :
    Submodule.span B.chain.algebra (Set.range (d.ratioMap i T S f hf D r)) = ⊤ := by
  have h₁ : Submodule.span B.chain.algebra (Set.range (d.colourDet S D).symm.toLinearMap) = ⊤ :=
    (congrArg _ (Set.range_eq_univ.2 (d.colourDet S D).symm.surjective)).trans Submodule.span_univ
  have h₂ : Submodule.span A.algebra
      (Set.range (i.ratio T S f hf D.before D.after rfl rfl).toLinearMap) = ⊤ :=
    (congrArg _ (Set.range_eq_univ.2 (LinearEquiv.surjective _))).trans Submodule.span_univ
  have h₃ := span_range_compSemilinear (fun _ => rfl) _ _ hr h₂
  delta ratioMap
  with_reducible exact span_range_compSemilinear (fun _ => rfl) _ _ h₁ h₃

variable {χ : RatioFamily.{u, w} L₂}

/-- It is compatible with maps of chains on the curve. -/
theorem ratioMap_precomp (g : A' ⟶ A) (hf : a ≫ f.map = b) (hg : a' ≫ GlobalChain.Hom.map g = a)
    (h : a' ≫ (f.precomp g).map = b) {D : RootSet B.chain.operation}
    {x : (f.precomp g).LineRatio L₁ D.before D.after rfl rfl}
    {y : f.LineRatio L₁ D.before D.after rfl rfl}
    (hxy : L₁.Carries (f.precompCutMap g D.before rfl) (f.precompCutMap g D.after rfl) x y) :
    d.ratioMap i T' S (f.precomp g) h D (χ (crossExtension T' S (f.precomp g) h) D) x =
      d.ratioMap i T S f hf D (χ (crossExtension T S f hf) D) y := by
  rw [ratioMap_apply, ratioMap_apply]
  exact congrArg (d.colourDet S D).symm (i.apply_precomp T T' S f g hf hg h hxy)

/-- It is compatible with maps of chains on discs. -/
theorem isRunPushed_ratioMap_iff (l : B ⟶ B') (hf : a ≫ f.map = b)
    (hl : b ≫ ChainPoint.Hom.map (ColourChain.Hom.chain l) = b')
    (h : a ≫ (f.postcomp l).map = b') {D : RootSet B.chain.operation}
    {D' : RootSet B'.chain.operation}
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain l)) D D')
    {x : f.LineRatio L₁ D.before D.after rfl rfl}
    {y : (f.postcomp l).LineRatio L₁ D'.before D'.after rfl rfl}
    (hxy : L₁.Carries (f.postcompCutMap l hD.before_le_lift D'.labels_nonempty rfl rfl)
      (f.postcompCutMap l hD.after_le_lift D'.labels_nonempty rfl rfl) x y)
    (z : B'.chain.RunDet D') :
    ChainPoint.IsRunPushed (ColourChain.Hom.chain l) hD
        (d.ratioMap i T S f hf D (χ (crossExtension T S f hf) D) x) z ↔
      z = d.ratioMap i T S' (f.postcomp l) h D' (χ (crossExtension T S' (f.postcomp l) h) D')
        y := by
  have h₁ := d.isRunPushed_colourDet_iff S S' l hl hD
    (ω := d.ratioMap i T S f hf D (χ (crossExtension T S f hf) D) x) (ω' := z)
  have h₂ := (d.colourDet S D).apply_symm_apply
    (χ (crossExtension T S f hf) D (i.ratio T S f hf D.before D.after rfl rfl x))
  rw [ratioMap_apply, h₂] at h₁
  exact h₁.symm.trans ((i.isRunPushed_postcomp_iff T S S' f l hf hl h hD hxy _).trans
    (d.colourDet S' D').eq_symm_apply.symm)

/-- It is compatible with composites of runs. -/
theorem isRunComposite_ratioMap (hf : a ≫ f.map = b) {D₁ D₂ D₃ : RootSet B.chain.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) {x₀ : f.LineRatio L₁ D₃.before h.middle rfl rfl}
    {y₀ : f.LineRatio L₁ h.middle D₃.after rfl rfl} {x : f.LineRatio L₁ D₁.before D₁.after rfl rfl}
    {y : f.LineRatio L₁ D₂.before D₂.after rfl rfl}
    (hx : L₁.Carries (f.restrictCutMap h.before_le_left D₁.labels_nonempty rfl rfl)
      (f.restrictCutMap h.middle_le_left D₁.labels_nonempty rfl rfl) x₀ x)
    (hy : L₁.Carries (f.restrictCutMap h.middle_le_right D₂.labels_nonempty rfl rfl)
      (f.restrictCutMap h.after_le_right D₂.labels_nonempty rfl rfl) y₀ y) :
    B.chain.IsRunComposite h (d.ratioMap i T S f hf D₁ (χ (crossExtension T S f hf) D₁) x)
      (d.ratioMap i T S f hf D₂ (χ (crossExtension T S f hf) D₂) y)
      (d.ratioMap i T S f hf D₃ (χ (crossExtension T S f hf) D₃) (y₀ ∘ₗ x₀)) := by
  refine (d.isRunComposite_colourDet_iff S h).1 ?_
  rw [ratioMap_apply, ratioMap_apply, ratioMap_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact i.isRunComposite_split T S f hf h hx hy

end MainEquivalence.DetExtension
