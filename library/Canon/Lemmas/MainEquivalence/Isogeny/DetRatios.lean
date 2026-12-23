import Canon.LanglandsStatement.SemilinearTransfer
import Canon.Lemmas.MainEquivalence.Isogeny.DetLinePullback
import Canon.Lemmas.MainEquivalence.Isogeny.DetTransfer
import Canon.Lemmas.MainEquivalence.Isogeny.LineRatios

/-!
# Ratios of determinant lines along an isogeny

Let a line on the stack of bundles of a group be the inverse image of one for a second group, along
an isogeny.  Then an identification of the ratios of the second line with relative determinants
gives one for the first.

## Main definitions

* `MainEquivalence.ratioAlong`: the identification for the first line.

## Main results

* `MainEquivalence.isDetRatio_ratioAlong`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral SatakeTheory.Tori

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  (hφ : DetTransfer.{u, w} φ) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L₁ : StackLine (bunStack X (hopfGroup k H₁))}
  {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ)))

section Ratio

variable {χ : RatioFamily.{u, w} L₂} {A A' : GlobalChain.{u, w} X (hopfGroup k H₁)}
  {B B' : ColourChain.{u, w} X (hopfGroup k H₁)} (T : InducedGlobalBundles φ A)
  (T' : InducedGlobalBundles φ A') (S : InducedBundles φ B.chain) (S' : InducedBundles φ B'.chain)
  (f : CrossChain A B)

/-- The relative determinant of a run on discs, as that of the induced chain. -/
def colourDet (D : RootSet B.chain.operation) :
    B.chain.RunDet D ≃ₗ[B.chain.algebra] (inducedColour S).chain.RunDet D := by
  with_reducible exact hφ.runDet S D

theorem isRunPushed_colourDet_iff (l : B ⟶ B') {D : RootSet B.chain.operation}
    {D' : RootSet B'.chain.operation}
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain l)) D D')
    {ω : B.chain.RunDet D} {ω' : B'.chain.RunDet D'} :
    ChainPoint.IsRunPushed (ColourChain.Hom.chain (inducedColourMap S S' l)) hD (colourDet hφ S D ω)
      (colourDet hφ S' D' ω') ↔ ChainPoint.IsRunPushed (ColourChain.Hom.chain l) hD ω ω' := by
  delta colourDet
  with_reducible exact hφ.isRunPushed_iff S S' (ColourChain.Hom.chain l) hD

theorem isRunComposite_colourDet_iff {D₁ D₂ D₃ : RootSet B.chain.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) {ω₁ : B.chain.RunDet D₁} {ω₂ : B.chain.RunDet D₂}
    {ω₃ : B.chain.RunDet D₃} :
    (inducedColour S).chain.IsRunComposite h (colourDet hφ S D₁ ω₁) (colourDet hφ S D₂ ω₂)
      (colourDet hφ S D₃ ω₃) ↔ B.chain.IsRunComposite h ω₁ ω₂ ω₃ := by
  delta colourDet
  with_reducible exact hφ.isRunComposite_iff S h

/-- The map from the quotients of the first line to the relative determinant of a run. -/
def ratioMapAlong (D : RootSet B.chain.operation) (r : (crossMap T S f).RatioMap L₂ D) :
    f.RatioMap L₁ D :=
  compSemilinear (fun _ => rfl) (colourDet hφ S D).symm.toLinearMap
    (compSemilinear (fun _ => rfl) r (lineRatio i T S f D.before D.after rfl rfl).toLinearMap)

theorem span_range_ratioMapAlong {D : RootSet B.chain.operation}
    {r : (crossMap T S f).RatioMap L₂ D} (hr : Submodule.span B.chain.algebra (Set.range r) = ⊤) :
    Submodule.span B.chain.algebra (Set.range (ratioMapAlong hφ i T S f D r)) = ⊤ := by
  have h₁ : Submodule.span B.chain.algebra (Set.range (colourDet hφ S D).symm.toLinearMap) = ⊤ :=
    (congrArg _ (Set.range_eq_univ.2 (colourDet hφ S D).symm.surjective)).trans Submodule.span_univ
  have h₂ : Submodule.span A.algebra
      (Set.range (lineRatio i T S f D.before D.after rfl rfl).toLinearMap) = ⊤ :=
    (congrArg _ (Set.range_eq_univ.2 (LinearEquiv.surjective _))).trans Submodule.span_univ
  have h₃ := span_range_compSemilinear (fun _ => rfl) _ _ hr h₂
  delta ratioMapAlong
  with_reducible exact span_range_compSemilinear (fun _ => rfl) _ _ h₁ h₃

theorem ratioMapAlong_apply {D : RootSet B.chain.operation} (r : (crossMap T S f).RatioMap L₂ D)
    (a : f.LineRatio L₁ D.before D.after rfl rfl) : ratioMapAlong hφ i T S f D r a =
      (colourDet hφ S D).symm (r (lineRatio i T S f D.before D.after rfl rfl a)) :=
  rfl

theorem ratioMapAlong_precomp (g : A' ⟶ A) {D : RootSet B.chain.operation}
    {a : (f.precomp g).LineRatio L₁ D.before D.after rfl rfl}
    {b : f.LineRatio L₁ D.before D.after rfl rfl}
    (hab : L₁.Carries (f.precompCutMap g D.before rfl) (f.precompCutMap g D.after rfl) a b) :
    ratioMapAlong hφ i T' S (f.precomp g) D (χ (crossMap T' S (f.precomp g)) D) a =
      ratioMapAlong hφ i T S f D (χ (crossMap T S f) D) b := by
  rw [ratioMapAlong_apply, ratioMapAlong_apply]
  exact congrArg (colourDet hφ S D).symm (apply_precomp i T T' S f g hab)

theorem isRunPushed_ratioMapAlong_iff (l : B ⟶ B') {D : RootSet B.chain.operation}
    {D' : RootSet B'.chain.operation}
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain l)) D D')
    {a : f.LineRatio L₁ D.before D.after rfl rfl}
    {b : (f.postcomp l).LineRatio L₁ D'.before D'.after rfl rfl}
    (hab : L₁.Carries (f.postcompCutMap l hD.before_le_lift D'.labels_nonempty rfl rfl)
      (f.postcompCutMap l hD.after_le_lift D'.labels_nonempty rfl rfl) a b)
    (z : B'.chain.RunDet D') :
    ChainPoint.IsRunPushed (ColourChain.Hom.chain l) hD
        (ratioMapAlong hφ i T S f D (χ (crossMap T S f) D) a) z ↔
      z = ratioMapAlong hφ i T S' (f.postcomp l) D' (χ (crossMap T S' (f.postcomp l)) D') b := by
  have h₁ := isRunPushed_colourDet_iff hφ S S' l hD
    (ω := ratioMapAlong hφ i T S f D (χ (crossMap T S f) D) a) (ω' := z)
  have h₂ := (colourDet hφ S D).apply_symm_apply
    (χ (crossMap T S f) D (lineRatio i T S f D.before D.after rfl rfl a))
  rw [ratioMapAlong_apply, h₂] at h₁
  exact h₁.symm.trans ((isRunPushed_postcomp_iff i T S S' f l hD hab _).trans
    (colourDet hφ S' D').eq_symm_apply.symm)

theorem isRunComposite_ratioMapAlong {D₁ D₂ D₃ : RootSet B.chain.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) {a₀ : f.LineRatio L₁ D₃.before h.middle rfl rfl}
    {b₀ : f.LineRatio L₁ h.middle D₃.after rfl rfl} {a : f.LineRatio L₁ D₁.before D₁.after rfl rfl}
    {b : f.LineRatio L₁ D₂.before D₂.after rfl rfl}
    (ha : L₁.Carries (f.restrictCutMap h.before_le_left D₁.labels_nonempty rfl rfl)
      (f.restrictCutMap h.middle_le_left D₁.labels_nonempty rfl rfl) a₀ a)
    (hb : L₁.Carries (f.restrictCutMap h.middle_le_right D₂.labels_nonempty rfl rfl)
      (f.restrictCutMap h.after_le_right D₂.labels_nonempty rfl rfl) b₀ b) :
    B.chain.IsRunComposite h (ratioMapAlong hφ i T S f D₁ (χ (crossMap T S f) D₁) a)
      (ratioMapAlong hφ i T S f D₂ (χ (crossMap T S f) D₂) b)
      (ratioMapAlong hφ i T S f D₃ (χ (crossMap T S f) D₃) (b₀ ∘ₗ a₀)) := by
  refine (isRunComposite_colourDet_iff hφ S h).1 ?_
  rw [ratioMapAlong_apply, ratioMapAlong_apply, ratioMapAlong_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact isRunComposite_split i T S f h ha hb

end Ratio

/-- **The identification of the ratios of the first line with relative determinants.** -/
@[reducible] def ratioAlong (χ : RatioFamily.{u, w} L₂) : RatioFamily.{u, w} L₁ where
  ratio {A B} f D := ratioMapAlong hφ i (inducedGlobal φ A) (induced φ B.chain) f D
    (χ (crossMap (inducedGlobal φ A) (induced φ B.chain) f) D)
  span_range {A B} f D := by
    have h := span_range_ratioMapAlong hφ i (inducedGlobal φ A) (induced φ B.chain) f
      (χ.span_range (crossMap (inducedGlobal φ A) (induced φ B.chain) f) D)
    with_reducible exact h
  precomp {A A' B} f g D a b hab := by
    have h := ratioMapAlong_precomp hφ i (χ := χ) (inducedGlobal φ A) (inducedGlobal φ A')
      (induced φ B.chain) f g hab
    with_reducible exact h
  postcomp {A B B'} f l D D' hD a b hab z := by
    have h := isRunPushed_ratioMapAlong_iff hφ i (χ := χ) (inducedGlobal φ A)
      (induced φ B.chain) (induced φ B'.chain) f l hD hab z
    with_reducible exact h
  split {A B} f _ _ _ h _ _ _ _ ha hb := by
    have h := isRunComposite_ratioMapAlong hφ i (χ := χ) (inducedGlobal φ A) (induced φ B.chain) f
      h ha hb
    with_reducible exact h

/-- **Its line is the determinant line** if the second one is. -/
theorem isDetRatio_ratioAlong {χ : RatioFamily.{u, w} L₂} (hχ : IsDetRatio χ) :
    IsDetRatio (ratioAlong hφ i χ) :=
  ⟨isDetLine_of_iso i (hφ.isDetLine_pullback hχ.isDetLine)⟩

end MainEquivalence
