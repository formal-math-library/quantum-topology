import Canon.Lemmas.LanglandsTheory.Spherical.RootMaps
import Canon.Lemmas.MainEquivalence.Isogeny.RootedCrossChains
import Canon.Lemmas.MainEquivalence.Kunneth.DetRatios
import Canon.Lemmas.MainEquivalence.Kunneth.RootedBundles
import Canon.Lemmas.MainEquivalence.Kunneth.RootedCurveBundles

/-!
# Restriction of chains with roots from the curve to discs, for a second group

Let bundles of a second group that belong to those of a chain have the same relative determinants
and values of a line, and let the identifications of ratios of the lines with relative determinants
agree up to squares of units.  Then a map from a chain with roots on the curve to one on discs
extends to the chains of these bundles, compatibly with maps of chains with roots on both sides.

## Main definitions

* `MainEquivalence.RatioRoot`: the units.
* `MainEquivalence.rootedExtension`: the map of the chains of bundles with roots.

## Main results

* `MainEquivalence.rootedExtension_precomp`, `MainEquivalence.rootedExtension_postcomp`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsSpectral SatakeTheory.Tori
open scoped TensorProduct

namespace MainEquivalence

variable {k : Type u} [Field k] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {R : CommAlgCat.{u} k} {𝓔 : TorsorTransfer (hopfGroup k H₁) (hopfGroup k H₂) (X ⊗ testScheme R)}
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (ℓ : LineExtension.{u, w} 𝓔 L₁ L₂)

section Cuts

variable {A A' : RootedGlobalChain.{u, w} L₁} {a : R ⟶ A.chain.algebra} {a' : R ⟶ A'.chain.algebra}
  (T : CurveBundles 𝓔 A.chain a) (T' : CurveBundles 𝓔 A'.chain a')

/-- Maps of ratios of roots along a morphism are the same for the bundles of the second group. -/
theorem transfer_rootedMap (g : A' ⟶ A) (hg : a' ≫ g.chain.map = a)
    {b a : GlobalCut A.chain.operation} {b₁ a₁ b₂ a₂ : GlobalCut A'.chain.operation}
    (eb : b₁ = b.lift g.chain.operation) (ea : a₁ = a.lift g.chain.operation)
    (eb' : b₂ = b.lift g.chain.operation) (ea' : a₂ = a.lift g.chain.operation)
    {u : A'.rootModule b₁ →ₗ[A'.chain.algebra] A'.rootModule a₁}
    {v : A'.rootModule b₂ →ₗ[A'.chain.algebra] A'.rootModule a₂}
    (h : ∀ (e : b₁ = b₂) (e' : a₁ = a₂) x, v ((T'.rootedChain ℓ).rootCast e x) =
      (T'.rootedChain ℓ).rootCast e' (u x)) :
    transfer (g.span_range_rootMap eb) (g.rootMap ea) u =
      transfer ((T'.rootedMap ℓ T g hg).span_range_rootMap eb')
        ((T'.rootedMap ℓ T g hg).rootMap ea') v := by
  subst eb ea eb' ea'
  obtain rfl : v = u := LinearMap.ext (h rfl rfl)
  rfl

/-- Identifications of cuts are the same for the bundles of the second group. -/
theorem rootCast_comp_rootedChain {b a b₁ a₁ b₂ a₂ : GlobalCut A.chain.operation} (eb : b = b₁)
    (ea : a₁ = a) (eb' : b = b₂) (ea' : a₂ = a)
    {u : A.rootModule b₁ →ₗ[A.chain.algebra] A.rootModule a₁}
    {v : A.rootModule b₂ →ₗ[A.chain.algebra] A.rootModule a₂}
    (h : ∀ (e : b₁ = b₂) (e' : a₁ = a₂) x, v ((T.rootedChain ℓ).rootCast e x) =
      (T.rootedChain ℓ).rootCast e' (u x)) :
    A.rootCast ea ∘ₗ u ∘ₗ A.rootCast eb = (T.rootedChain ℓ).rootCast ea' ∘ₗ v ∘ₗ
      (T.rootedChain ℓ).rootCast eb' := by
  subst eb ea eb' ea'
  obtain rfl : v = u := LinearMap.ext (h rfl rfl)
  rfl

/-- Ratios of roots whose product is a map of the second line have as product the corresponding map
of the first. -/
theorem isRatioProduct_ratio_symm [IsAlgClosed k] {B : ColourChain.{u, w} X (hopfGroup k H₁)}
    {b : R ⟶ B.chain.algebra} (S : ChainBundles 𝓔 B.chain b) (f : CrossChain A.chain B)
    (hf : a ≫ f.map = b) {D : RootSet B.chain.operation} {u v : f.RootRatio D}
    {w : (crossExtension T S f hf).LineRatio L₂ D.before D.after rfl rfl}
    (h : (crossExtension T S f hf).IsRatioProduct (A := T.rootedChain ℓ) D u v w) :
    f.IsRatioProduct D u v ((ℓ.ratio T S f hf D.before D.after rfl rfl).symm w) := fun x y =>
  (congrArg (ℓ.cutLine T (f.cutAfter D)).symm (h x y)).trans
    ((ℓ.cutLine T (f.cutAfter D)).symm_apply_apply (A.square (f.cutAfter D) (u x) (v y)))

end Cuts

variable [IsAlgClosed k] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]
  (d : DetExtension.{u, w} 𝓔)

/-- **Units whose squares compare the identifications of ratios with relative determinants** for
bundles and for those of the second group that belong to them. -/
structure RatioRoot (χ₁ : RatioFamily.{u, w} L₁) (χ₂ : RatioFamily.{u, w} L₂) where
  /-- The unit at a run. -/
  unit {A : GlobalChain.{u, w} X (hopfGroup k H₁)} {B : ColourChain.{u, w} X (hopfGroup k H₁)}
    (f : CrossChain A B) (a : R ⟶ A.algebra) (D : RootSet B.chain.operation) : B.chain.algebraˣ
  ratioMap_eq {A : GlobalChain.{u, w} X (hopfGroup k H₁)}
    {B : ColourChain.{u, w} X (hopfGroup k H₁)} {a : R ⟶ A.algebra} {b : R ⟶ B.chain.algebra}
    (T : CurveBundles 𝓔 A a) (S : ChainBundles 𝓔 B.chain b) (f : CrossChain A B)
    (hf : a ≫ f.map = b) (D : RootSet B.chain.operation)
    (x : f.LineRatio L₁ D.before D.after rfl rfl) :
    d.ratioMap ℓ T S f hf D (χ₂ (crossExtension T S f hf) D) x =
      (unit f a D : B.chain.algebra) ^ 2 • χ₁ f D x
  unit_mul {A : GlobalChain.{u, w} X (hopfGroup k H₁)} {B : ColourChain.{u, w} X (hopfGroup k H₁)}
    (f : CrossChain A B) (a : R ⟶ A.algebra) {D₁ D₂ D₃ : RootSet B.chain.operation} :
    RootSet.IsSplit D₁ D₂ D₃ → unit f a D₃ = unit f a D₁ * unit f a D₂
  unit_precomp {A A' : GlobalChain.{u, w} X (hopfGroup k H₁)}
    {B : ColourChain.{u, w} X (hopfGroup k H₁)} (f : CrossChain A B) (g : A' ⟶ A)
    (a : R ⟶ A'.algebra) (D : RootSet B.chain.operation) :
    unit (f.precomp g) a D = unit f (a ≫ GlobalChain.Hom.map g) D
  unit_postcomp {A : GlobalChain.{u, w} X (hopfGroup k H₁)}
    {B B' : ColourChain.{u, w} X (hopfGroup k H₁)} (f : CrossChain A B) (l : B ⟶ B')
    (a : R ⟶ A.algebra) {D : RootSet B.chain.operation} {D' : RootSet B'.chain.operation} :
    RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain l)) D D' →
      (unit (f.postcomp l) a D' : B'.chain.algebra) =
        (ChainPoint.Hom.map (ColourChain.Hom.chain l)).hom (unit f a D : B.chain.algebra)

/-- A map of ratios of roots that squares to the ratios of the first line squares to those of the
second, after multiplication with a unit. -/
theorem rootSquaresTo_crossExtension {A : RootedGlobalChain.{u, w} L₁} {a : R ⟶ A.chain.algebra}
    (T : CurveBundles 𝓔 A.chain a) {B : ColourChain.{u, w} X (hopfGroup k H₁)}
    {b : R ⟶ B.chain.algebra} (S : ChainBundles 𝓔 B.chain b) (f : CrossChain A.chain B)
    (hf : a ≫ f.map = b) {D : RootSet B.chain.operation} {M : ModuleCat.{u} B.chain.algebra}
    {sq : B.chain.SquareMap D M} {r r' : f.RootRatio D →ₛₗ[f.map.hom.toRingHom] M}
    {s : B.chain.algebra} (hr : ∀ u, r' u = s • r u) {χ₁ : f.RatioMap L₁ D}
    {χ₂ : (crossExtension T S f hf).RatioMap L₂ D}
    (hs : ∀ x, d.ratioMap ℓ T S f hf D χ₂ x = s ^ 2 • χ₁ x)
    (h : ∀ (u v : f.RootRatio D) (w : f.LineRatio L₁ D.before D.after rfl rfl),
      f.IsRatioProduct D u v w → sq (r u ⊗ₜ r v) = χ₁ w)
    (u v : f.RootRatio D) (w : (crossExtension T S f hf).LineRatio L₂ D.before D.after rfl rfl)
    (hw : (crossExtension T S f hf).IsRatioProduct (A := T.rootedChain ℓ) D u v w) :
    d.colourDet S D (sq (r' u ⊗ₜ r' v)) = χ₂ w := by
  have h₁ := h u v _ (isRatioProduct_ratio_symm ℓ T S f hf hw)
  have h₂ := hs ((ℓ.ratio T S f hf D.before D.after rfl rfl).symm w)
  rw [d.ratioMap_apply, LinearEquiv.apply_symm_apply, ← h₁] at h₂
  rw [← (d.colourDet S D).apply_symm_apply (χ₂ w), h₂, hr, hr, TensorProduct.smul_tmul_smul,
    ← pow_two, map_smul]

variable {ℓ} {χ₁ : RatioFamily.{u, w} L₁} {χ₂ : RatioFamily.{u, w} L₂}
  {A A' : RootedGlobalChain.{u, w} L₁} {a : R ⟶ A.chain.algebra} {a' : R ⟶ A'.chain.algebra}
  {B B' : RootedColourChain.{u, w} k H₁ X} {b : R ⟶ B.point.chain.algebra}
  {b' : R ⟶ B'.point.chain.algebra} (T : CurveBundles 𝓔 A.chain a) (T' : CurveBundles 𝓔 A'.chain a')
  (S : ChainBundles 𝓔 B.point.chain b) (S' : ChainBundles 𝓔 B'.point.chain b')

/-- The squares of the roots of the bundles of the second group. -/
theorem square_rootedColourBundles (D : RootSet B.colourChain.chain.operation)
    (x : B.rootModule D ⊗[B.colourChain.chain.algebra] B.rootModule D) :
    (rootedColourBundles d S).square D x = d.colourDet (B := B.colourChain) S D (B.square D x) := by
  have h : ∀ (sq : B.point.chain.SquareMap D (B.point.root D)) x,
      S.square d sq x = d.runDet S D (sq x) := fun _ _ => rfl
  delta DetExtension.colourDet
  with_reducible exact h _ x

namespace RatioRoot

variable {d} (s : RatioRoot ℓ d χ₁ χ₂)

/-- The map of roots of a run, times the unit. -/
def scaledRoot (f : RootedCrossChain χ₁ A B) (a : R ⟶ A.chain.algebra)
    (D : RootSet B.colourChain.chain.operation) :
    f.chain.RootRatio D →ₛₗ[f.chain.map.hom.toRingHom] B.rootModule D :=
  (s.unit f.chain a D : B.colourChain.chain.algebra) • f.root D

theorem scaledRoot_apply (f : RootedCrossChain χ₁ A B) (a : R ⟶ A.chain.algebra)
    (D : RootSet B.colourChain.chain.operation) (u : f.chain.RootRatio D) :
    s.scaledRoot f a D u = (s.unit f.chain a D : B.colourChain.chain.algebra) • f.root D u :=
  rfl

theorem span_range_scaledRoot (f : RootedCrossChain χ₁ A B) (a : R ⟶ A.chain.algebra)
    (D : RootSet B.colourChain.chain.operation) :
    Submodule.span B.colourChain.chain.algebra (Set.range (s.scaledRoot f a D)) = ⊤ :=
  LanglandsTheory.span_range_smul (f.span_root D) (s.unit f.chain a D).isUnit

theorem scaledRoot_composeRatio (f : RootedCrossChain χ₁ A B) (a : R ⟶ A.chain.algebra)
    {D₁ D₂ D₃ : RootSet B.colourChain.chain.operation} (h : RootSet.IsSplit D₁ D₂ D₃)
    (u₁ : f.chain.RootRatio D₁) (u₂ : f.chain.RootRatio D₂) :
    s.scaledRoot f a D₃ (f.chain.composeRatio h u₁ u₂) =
      B.point.mul h (s.scaledRoot f a D₁ u₁ ⊗ₜ s.scaledRoot f a D₂ u₂) := by
  rw [scaledRoot_apply, scaledRoot_apply, scaledRoot_apply, f.root_mul h, s.unit_mul f.chain a h,
    TensorProduct.smul_tmul_smul, map_smul, Units.val_mul]

/-- The scaled roots of a map after a morphism. -/
theorem scaledRoot_eq_of_eq_precomp (hχ : IsDetRatio χ₁) {g : A' ⟶ A} (hg : a' ≫ g.chain.map = a)
    {f : RootedCrossChain χ₁ A B} {f₁ : RootedCrossChain χ₁ A' B} (h : f₁ = f.precomp g hχ)
    {D : RootSet B.colourChain.chain.operation}
    (eb : f₁.chain.cutBefore D = (f.chain.cutBefore D).lift g.chain.operation)
    (ea : f₁.chain.cutAfter D = (f.chain.cutAfter D).lift g.chain.operation)
    (u : f₁.chain.RootRatio D) : s.scaledRoot f₁ a' D u =
      s.scaledRoot f a D (transfer (g.span_range_rootMap eb) (g.rootMap ea) u) := by
  have h₀ : s.unit f₁.chain a' D = s.unit f.chain a D := by
    subst h hg
    exact s.unit_precomp f.chain g.chain a' D
  rw [scaledRoot_apply, scaledRoot_apply, h₀, root_eq_of_eq_precomp hχ h eb ea u]

/-- The scaled roots of a map followed by a morphism. -/
theorem scaledRoot_eq_of_eq_postcomp (hχ : IsDetRatio χ₁) {l : B ⟶ B'}
    {f : RootedCrossChain χ₁ A B} {f₁ : RootedCrossChain χ₁ A B'} (h : f₁ = f.postcomp hχ l)
    {D : RootSet B.colourChain.chain.operation} {D' : RootSet B'.colourChain.chain.operation}
    (hD : RootSet.IsComap
      (ChainPoint.Hom.operation (RootedColourChain.Hom.colourChain l).chain) D D')
    (eb : f.chain.cutBefore D = f₁.chain.cutBefore D')
    (ea : f₁.chain.cutAfter D' = f.chain.cutAfter D) (u : f₁.chain.RootRatio D') :
    s.scaledRoot f₁ a D' u = RootedChainPoint.Hom.root (RootedColourChain.Hom.point l) hD
      (s.scaledRoot f a D (A.rootCast ea ∘ₗ u ∘ₗ A.rootCast eb)) := by
  have h₀ : (s.unit f₁.chain a D' : B'.colourChain.chain.algebra) =
      (ChainPoint.Hom.map (RootedColourChain.Hom.colourChain l).chain).hom
        (s.unit f.chain a D : B.colourChain.chain.algebra) := by
    subst h
    exact s.unit_postcomp f.chain (RootedColourChain.Hom.colourChain l) a hD
  rw [scaledRoot_apply, scaledRoot_apply, h₀, root_eq_of_eq_postcomp hχ h hD eb ea u]
  exact ((RootedChainPoint.Hom.root (RootedColourChain.Hom.point l) hD).map_smulₛₗ _ _).symm

end RatioRoot

variable {d} (s : RatioRoot ℓ d χ₁ χ₂)

/-- **The map of the chains of bundles with roots.** -/
@[reducible] def rootedExtension (hχ₂ : IsDetRatio χ₂) (f : RootedCrossChain χ₁ A B)
    (hf : a ≫ f.chain.map = b) :
    RootedCrossChain χ₂ (T.rootedChain ℓ) (rootedColourBundles d S) where
  chain := crossExtension (B := B.colourChain) T S f.chain hf
  root D := s.scaledRoot f a D
  span_root D := s.span_range_scaledRoot f a D
  root_square D u v w h := by
    have h₁ := s.ratioMap_eq (B := B.colourChain) T S f.chain hf D
    have h₂ := rootSquaresTo_crossExtension (B := B.colourChain) ℓ d T S f.chain hf (D := D)
      (sq := B.square D) (r := f.root D) (r' := s.scaledRoot f a D) (s.scaledRoot_apply f a D)
      h₁ (by with_reducible exact f.root_square D) u v w h
    exact (square_rootedColourBundles d S D _).trans h₂
  root_mul h u₁ u₂ := s.scaledRoot_composeRatio f a h u₁ u₂

variable (hχ₁ : IsDetRatio χ₁) (hχ₂ : IsDetRatio χ₂)

theorem rootedExtension_eq_of_eq_precomp {g : A' ⟶ A} (hg : a' ≫ g.chain.map = a)
    {f : RootedCrossChain χ₁ A B} (hf : a ≫ f.chain.map = b) {f₁ : RootedCrossChain χ₁ A' B}
    (h : f₁ = f.precomp g hχ₁) (hf₁ : a' ≫ f₁.chain.map = b)
    {f₂ : RootedCrossChain χ₂ (T'.rootedChain ℓ) (rootedColourBundles d S)}
    (h' : f₂ = (rootedExtension T S s hχ₂ f hf).precomp (T'.rootedMap ℓ T g hg) hχ₂)
    (hc : (rootedExtension T' S s hχ₂ f₁ hf₁).chain = f₂.chain) :
    rootedExtension T' S s hχ₂ f₁ hf₁ = f₂ := by
  refine RootedCrossChain.ext' hc fun D u u' hu => ?_
  have eb : f₁.chain.cutBefore D = (f.chain.cutBefore D).lift g.chain.operation := by
    subst h; exact f.chain.cutBefore_precomp g D
  have ea : f₁.chain.cutAfter D = (f.chain.cutAfter D).lift g.chain.operation := by
    subst h; exact f.chain.cutAfter_precomp g D
  have eb' := congrArg (fun c => CrossChain.cutBefore c D) hc
  have ea' := congrArg (fun c => CrossChain.cutAfter c D) hc
  have h₁ := s.scaledRoot_eq_of_eq_precomp hχ₁ hg h eb ea u
  have h₂ := root_eq_of_eq_precomp hχ₂ h' (eb'.symm.trans eb) (ea'.symm.trans ea) u'
  have h₃ := transfer_rootedMap ℓ T T' g hg eb ea (eb'.symm.trans eb) (ea'.symm.trans ea)
    (u := u) (v := u') hu
  exact h₁.trans ((congrArg (s.scaledRoot f a D) h₃).trans h₂.symm)

/-- Maps of chains on the curve are kept. -/
theorem rootedExtension_precomp (g : A' ⟶ A) (f : RootedCrossChain χ₁ A B)
    (hg : a' ≫ g.chain.map = a) (hf : a ≫ f.chain.map = b)
    (h : a' ≫ (f.precomp g hχ₁).chain.map = b) :
    rootedExtension T' S s hχ₂ (f.precomp g hχ₁) h =
      (rootedExtension T S s hχ₂ f hf).precomp (T'.rootedMap ℓ T g hg) hχ₂ := by
  have hc := crossExtension_precomp (B := B.colourChain) T T' S f.chain g.chain hf hg h
  exact rootedExtension_eq_of_eq_precomp T T' S s hχ₁ hχ₂ hg hf rfl h rfl
    (by with_reducible exact hc)

theorem rootedExtension_eq_of_eq_postcomp {l : B ⟶ B'}
    (hl : b ≫ (RootedColourChain.Hom.point l).chain.map = b') {f : RootedCrossChain χ₁ A B}
    (hf : a ≫ f.chain.map = b) {f₁ : RootedCrossChain χ₁ A B'} (h : f₁ = f.postcomp hχ₁ l)
    (hf₁ : a ≫ f₁.chain.map = b')
    {f₂ : RootedCrossChain χ₂ (T.rootedChain ℓ) (rootedColourBundles d S')}
    (h' : f₂ = (rootedExtension T S s hχ₂ f hf).postcomp hχ₂ (rootedColourBundlesMap d S S' l hl))
    (hc : (rootedExtension T S' s hχ₂ f₁ hf₁).chain = f₂.chain) :
    rootedExtension T S' s hχ₂ f₁ hf₁ = f₂ := by
  refine RootedCrossChain.ext' hc fun D' u u' hu => ?_
  obtain ⟨D, hD⟩ : ∃ D, RootSet.IsComap
      (ChainPoint.Hom.operation (RootedColourChain.Hom.colourChain l).chain) D D' :=
    ⟨_, RootSet.isComap_comap _ D'⟩
  have eb : f.chain.cutBefore D = f₁.chain.cutBefore D' := by
    subst h; exact f.chain.cutBefore_postcomp (RootedColourChain.Hom.colourChain l) hD
  have ea : f₁.chain.cutAfter D' = f.chain.cutAfter D := by
    subst h; exact (f.chain.cutAfter_postcomp (RootedColourChain.Hom.colourChain l) hD).symm
  have eb' := congrArg (fun c => CrossChain.cutBefore c D') hc
  have ea' := congrArg (fun c => CrossChain.cutAfter c D') hc
  have h₁ := s.scaledRoot_eq_of_eq_postcomp (a := a) hχ₁ h hD eb ea u
  have h₂ := root_eq_of_eq_postcomp hχ₂ h' hD (eb.trans eb') (ea'.symm.trans ea) u'
  have h₃ := rootCast_comp_rootedChain ℓ T eb ea (eb.trans eb') (ea'.symm.trans ea) (u := u)
    (v := u') hu
  exact h₁.trans ((congrArg (fun z => RootedChainPoint.Hom.root (RootedColourChain.Hom.point l) hD
    (s.scaledRoot f a D z)) h₃).trans h₂.symm)

/-- Maps of chains on discs are kept. -/
theorem rootedExtension_postcomp (f : RootedCrossChain χ₁ A B) (l : B ⟶ B')
    (hf : a ≫ f.chain.map = b) (hl : b ≫ (RootedColourChain.Hom.point l).chain.map = b')
    (h : a ≫ (f.postcomp hχ₁ l).chain.map = b') :
    rootedExtension T S' s hχ₂ (f.postcomp hχ₁ l) h =
      (rootedExtension T S s hχ₂ f hf).postcomp hχ₂ (rootedColourBundlesMap d S S' l hl) := by
  have hc := crossExtension_postcomp (B := B.colourChain) (B' := B'.colourChain) T S S' f.chain
    (RootedColourChain.Hom.colourChain l) hf hl h
  exact rootedExtension_eq_of_eq_postcomp T S S' s hχ₁ hχ₂ hl hf rfl h rfl
    (by with_reducible exact hc)

end MainEquivalence
