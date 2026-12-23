import Canon.Lemmas.MainEquivalence.Isogeny.DetRatios
import Canon.Lemmas.MainEquivalence.Isogeny.RootedColours
import Canon.Lemmas.MainEquivalence.Isogeny.RootedGlobalChains

/-!
# Restriction of chains with roots from the curve to discs along an isogeny

A map from a chain with roots on the curve to one on discs gives a map of the induced chains with
the same roots, compatibly with maps of chains with roots on both sides.

## Main definitions

* `MainEquivalence.rootedCrossMap`: the map of induced chains with roots.

## Main results

* `MainEquivalence.rootedCrossMap_precomp`, `MainEquivalence.rootedCrossMap_postcomp`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral SatakeTheory.Tori
open scoped TensorProduct

namespace MainEquivalence

section Roots

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, w} L} (hχ : IsDetRatio χ)
  {A A' : RootedGlobalChain.{u, w} L} {B B' : RootedColourChain.{u, w} k H X}

/-- The roots of a map after a morphism, with any identifications of the cuts. -/
theorem root_eq_of_eq_precomp {f : RootedCrossChain χ A B} {g : A' ⟶ A}
    {f₁ : RootedCrossChain χ A' B} (h : f₁ = f.precomp g hχ)
    {D : RootSet B.colourChain.chain.operation}
    (eb : f₁.chain.cutBefore D = (f.chain.cutBefore D).lift g.chain.operation)
    (ea : f₁.chain.cutAfter D = (f.chain.cutAfter D).lift g.chain.operation)
    (u : f₁.chain.RootRatio D) : f₁.root D u =
      f.root D (transfer (g.span_range_rootMap eb) (g.rootMap ea) u) := by
  subst h
  rfl

/-- The roots of a map followed by a morphism, with any identifications of the cuts. -/
theorem root_eq_of_eq_postcomp {f : RootedCrossChain χ A B} {l : B ⟶ B'}
    {f₁ : RootedCrossChain χ A B'} (h : f₁ = f.postcomp hχ l)
    {D : RootSet B.colourChain.chain.operation}
    {D' : RootSet B'.colourChain.chain.operation}
    (hD : RootSet.IsComap
      (ChainPoint.Hom.operation (RootedColourChain.Hom.colourChain l).chain) D D')
    (eb : f.chain.cutBefore D = f₁.chain.cutBefore D')
    (ea : f₁.chain.cutAfter D' = f.chain.cutAfter D) (u : f₁.chain.RootRatio D') :
    f₁.root D' u = RootedChainPoint.Hom.root (RootedColourChain.Hom.point l) hD
      (f.root D (A.rootCast ea ∘ₗ u ∘ₗ A.rootCast eb)) := by
  subst h
  exact f.postcomp_root hχ l hD u

end Roots

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))}

section Ratios

variable [IsProper X.hom] {L₁ : StackLine (bunStack X (hopfGroup k H₁))}
  {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ))) {A A' : RootedGlobalChain.{u, w} L₁}
  (T : InducedGlobalBundles φ A.chain) (T' : InducedGlobalBundles φ A'.chain)

/-- Ratios of roots whose product is a map of the second line at the induced bundles have as product
the corresponding map of the first. -/
theorem isRatioProduct_symm {B : ColourChain.{u, w} X (hopfGroup k H₁)}
    (S : InducedBundles φ B.chain) (f : CrossChain A.chain B) {D : RootSet B.chain.operation}
    {u v : f.RootRatio D} {w : (crossMap T S f).LineRatio L₂ D.before D.after rfl rfl}
    (h : (crossMap T S f).IsRatioProduct (A := rootedGlobalChain i T) D u v w) :
    f.IsRatioProduct D u v ((lineRatio i T S f D.before D.after rfl rfl).symm w) := fun x y =>
  (congrArg (T.cutLine i (f.cutAfter D)).symm (h x y)).trans
    ((T.cutLine i (f.cutAfter D)).symm_apply_apply (A.square (f.cutAfter D) (u x) (v y)))

/-- Maps of ratios of roots along a morphism are the same for the induced chains. -/
theorem transfer_rootedGlobalMap (g : A' ⟶ A) {b a : GlobalCut A.chain.operation}
    {b₁ a₁ b₂ a₂ : GlobalCut A'.chain.operation} (eb : b₁ = b.lift g.chain.operation)
    (ea : a₁ = a.lift g.chain.operation) (eb' : b₂ = b.lift g.chain.operation)
    (ea' : a₂ = a.lift g.chain.operation)
    {u : A'.rootModule b₁ →ₗ[A'.chain.algebra] A'.rootModule a₁}
    {v : A'.rootModule b₂ →ₗ[A'.chain.algebra] A'.rootModule a₂}
    (h : ∀ (e : b₁ = b₂) (e' : a₁ = a₂) x, v ((rootedGlobalChain i T').rootCast e x) =
      (rootedGlobalChain i T').rootCast e' (u x)) :
    transfer (g.span_range_rootMap eb) (g.rootMap ea) u =
      transfer ((rootedGlobalMap i T' T g).span_range_rootMap eb')
        ((rootedGlobalMap i T' T g).rootMap ea') v := by
  subst eb ea eb' ea'
  obtain rfl : v = u := LinearMap.ext (h rfl rfl)
  rfl

/-- Identifications of cuts are the same for the induced chains. -/
theorem rootCast_comp_rootCast {b a b₁ a₁ b₂ a₂ : GlobalCut A.chain.operation} (eb : b = b₁)
    (ea : a₁ = a) (eb' : b = b₂) (ea' : a₂ = a)
    {u : A.rootModule b₁ →ₗ[A.chain.algebra] A.rootModule a₁}
    {v : A.rootModule b₂ →ₗ[A.chain.algebra] A.rootModule a₂}
    (h : ∀ (e : b₁ = b₂) (e' : a₁ = a₂) x, v ((rootedGlobalChain i T).rootCast e x) =
      (rootedGlobalChain i T).rootCast e' (u x)) :
    A.rootCast ea ∘ₗ u ∘ₗ A.rootCast eb = (rootedGlobalChain i T).rootCast ea' ∘ₗ v ∘ₗ
      (rootedGlobalChain i T).rootCast eb' := by
  subst eb ea eb' ea'
  obtain rfl : v = u := LinearMap.ext (h rfl rfl)
  rfl

end Ratios

variable [Algebra.FiniteType k H₁] (hφ : DetTransfer.{u, w} φ) [IsSmoothProjectiveCurve X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ))) {A A' : RootedGlobalChain.{u, w} L₁}
  (T : InducedGlobalBundles φ A.chain)

/-- A map of ratios of roots that squares to the ratios of the first line squares to those of the
second for the induced chains. -/
theorem rootSquaresTo_crossMap {B : ColourChain.{u, w} X (hopfGroup k H₁)}
    (S : InducedBundles φ B.chain) (f : CrossChain A.chain B) {D : RootSet B.chain.operation}
    {M : ModuleCat.{u} B.chain.algebra} {sq : B.chain.SquareMap D M}
    {r : f.RootRatio D →ₛₗ[f.map.hom.toRingHom] M} {χ : (crossMap T S f).RatioMap L₂ D}
    (h : ∀ (u v : f.RootRatio D) (w : f.LineRatio L₁ D.before D.after rfl rfl),
      f.IsRatioProduct D u v w → sq (r u ⊗ₜ r v) = ratioMapAlong hφ i T S f D χ w)
    (u v : f.RootRatio D) (w : (crossMap T S f).LineRatio L₂ D.before D.after rfl rfl)
    (hw : (crossMap T S f).IsRatioProduct (A := rootedGlobalChain i T) D u v w) :
    colourDet hφ S D (sq (r u ⊗ₜ r v)) = χ w := by
  have h₁ := h u v _ (isRatioProduct_symm i T S f hw)
  rw [ratioMapAlong_apply, LinearEquiv.apply_symm_apply] at h₁
  exact (congrArg (colourDet hφ S D) h₁).trans ((colourDet hφ S D).apply_symm_apply _)

variable {χ : RatioFamily.{u, w} L₂} {B B' : RootedColourChain.{u, w} k H₁ X}

/-- The squares of the roots of the induced chain. -/
theorem square_rootedColour (S : InducedBundles φ B.point.chain)
    (D : RootSet B.colourChain.chain.operation)
    (x : B.rootModule D ⊗[B.colourChain.chain.algebra] B.rootModule D) :
    (rootedColour hφ S).square D x = colourDet (B := B.colourChain) hφ S D (B.square D x) := by
  have h : ∀ (sq : B.point.chain.SquareMap D (B.point.root D)) x,
      InducedBundles.square hφ S sq x = hφ.runDet S D (sq x) := fun _ _ => rfl
  delta colourDet
  with_reducible exact h _ x

/-- The map of induced chains with roots. -/
@[reducible] def rootedCrossMap (hχ : IsDetRatio χ)
    (f : RootedCrossChain (ratioAlong hφ i χ) A B) :
    RootedCrossChain χ (rootedGlobalChain i (inducedGlobal φ A.chain))
      (rootedColour hφ (induced φ B.point.chain)) where
  chain := crossMap (B := B.colourChain) (inducedGlobal φ A.chain) (induced φ B.point.chain) f.chain
  root D := f.root D
  span_root D := f.span_root D
  root_square D u v w h := by
    have h₁ := rootSquaresTo_crossMap (B := B.colourChain) hφ i (inducedGlobal φ A.chain)
      (induced φ B.point.chain) f.chain (D := D) (sq := B.square D) (r := f.root D)
      (by with_reducible exact f.root_square D) u v w h
    exact (square_rootedColour hφ (induced φ B.point.chain) D _).trans h₁
  root_mul h u₁ u₂ := f.root_mul h u₁ u₂

theorem rootedCrossMap_eq_of_eq_precomp (hχ : IsDetRatio χ) {g : A' ⟶ A}
    {f : RootedCrossChain (ratioAlong hφ i χ) A B} {f₁ : RootedCrossChain (ratioAlong hφ i χ) A' B}
    (h : f₁ = f.precomp g (isDetRatio_ratioAlong hφ i hχ))
    {f₂ : RootedCrossChain χ (rootedGlobalChain i (inducedGlobal φ A'.chain))
      (rootedColour hφ (induced φ B.point.chain))}
    (h' : f₂ = (rootedCrossMap hφ i hχ f).precomp
      (rootedGlobalMap i (inducedGlobal φ A'.chain) (inducedGlobal φ A.chain) g) hχ)
    (hc : (rootedCrossMap hφ i hχ f₁).chain = f₂.chain) : rootedCrossMap hφ i hχ f₁ = f₂ := by
  refine RootedCrossChain.ext' hc fun D u u' hu => ?_
  have eb : f₁.chain.cutBefore D = (f.chain.cutBefore D).lift g.chain.operation := by
    subst h; exact f.chain.cutBefore_precomp g D
  have ea : f₁.chain.cutAfter D = (f.chain.cutAfter D).lift g.chain.operation := by
    subst h; exact f.chain.cutAfter_precomp g D
  have eb' := congrArg (fun c => CrossChain.cutBefore c D) hc
  have ea' := congrArg (fun c => CrossChain.cutAfter c D) hc
  have h₁ := root_eq_of_eq_precomp _ h eb ea u
  have h₂ := root_eq_of_eq_precomp hχ h' (eb'.symm.trans eb) (ea'.symm.trans ea) u'
  have h₃ := transfer_rootedGlobalMap i (inducedGlobal φ A.chain) (inducedGlobal φ A'.chain) g
    eb ea (eb'.symm.trans eb) (ea'.symm.trans ea) (u := u) (v := u') hu
  exact h₁.trans ((congrArg (f.root D) h₃).trans h₂.symm)

/-- Maps of chains on the curve are kept. -/
theorem rootedCrossMap_precomp (hχ : IsDetRatio χ) (g : A' ⟶ A)
    (f : RootedCrossChain (ratioAlong hφ i χ) A B) :
    rootedCrossMap hφ i hχ (f.precomp g (isDetRatio_ratioAlong hφ i hχ)) =
      (rootedCrossMap hφ i hχ f).precomp
        (rootedGlobalMap i (inducedGlobal φ A'.chain) (inducedGlobal φ A.chain) g) hχ := by
  have h := crossMap_precomp (B := B.colourChain) (inducedGlobal φ A.chain)
    (inducedGlobal φ A'.chain) (induced φ B.point.chain) f.chain g.chain
  exact rootedCrossMap_eq_of_eq_precomp hφ i hχ rfl rfl (by with_reducible exact h)

theorem rootedCrossMap_eq_of_eq_postcomp (hχ : IsDetRatio χ) {l : B ⟶ B'}
    {f : RootedCrossChain (ratioAlong hφ i χ) A B} {f₁ : RootedCrossChain (ratioAlong hφ i χ) A B'}
    (h : f₁ = f.postcomp (isDetRatio_ratioAlong hφ i hχ) l)
    {f₂ : RootedCrossChain χ (rootedGlobalChain i (inducedGlobal φ A.chain))
      (rootedColour hφ (induced φ B'.point.chain))}
    (h' : f₂ = (rootedCrossMap hφ i hχ f).postcomp hχ
      (rootedColourMap hφ (induced φ B.point.chain) (induced φ B'.point.chain) l))
    (hc : (rootedCrossMap hφ i hχ f₁).chain = f₂.chain) : rootedCrossMap hφ i hχ f₁ = f₂ := by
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
  have h₁ := root_eq_of_eq_postcomp _ h hD eb ea u
  have h₂ := root_eq_of_eq_postcomp hχ h' hD (eb.trans eb') (ea'.symm.trans ea) u'
  have h₃ := rootCast_comp_rootCast i (inducedGlobal φ A.chain) eb ea (eb.trans eb')
    (ea'.symm.trans ea) (u := u) (v := u') hu
  exact h₁.trans ((congrArg (fun z => RootedChainPoint.Hom.root (RootedColourChain.Hom.point l) hD
    (f.root _ z)) h₃).trans h₂.symm)

/-- Maps of chains on discs are kept. -/
theorem rootedCrossMap_postcomp (hχ : IsDetRatio χ) (f : RootedCrossChain (ratioAlong hφ i χ) A B)
    (l : B ⟶ B') : rootedCrossMap hφ i hχ (f.postcomp (isDetRatio_ratioAlong hφ i hχ) l) =
      (rootedCrossMap hφ i hχ f).postcomp hχ
        (rootedColourMap hφ (induced φ B.point.chain) (induced φ B'.point.chain) l) := by
  have h := crossMap_postcomp (B := B.colourChain) (B' := B'.colourChain) (inducedGlobal φ A.chain)
    (induced φ B.point.chain) (induced φ B'.point.chain) f.chain
    (RootedColourChain.Hom.colourChain l)
  exact rootedCrossMap_eq_of_eq_postcomp hφ i hχ rfl rfl (by with_reducible exact h)

end MainEquivalence
