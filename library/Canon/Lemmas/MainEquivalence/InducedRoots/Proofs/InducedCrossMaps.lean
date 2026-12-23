import Canon.Lemmas.MainEquivalence.InducedRoots.ProductRoots
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.RootProducts
import Canon.Lemmas.SatakeTheory.Existence.Signs.RootMaps

/-!
# Maps to the canonical roots of induced chains

A map from a chain with roots on the curve to a chain on discs with its canonical root gives one of
the induced chain with products of roots to the induced chain with its canonical root, if the unit
that compares the squares is a square.

## Main definitions

* `MainEquivalence.inducedCross`: the map of induced chains with roots.

## Main results

* `MainEquivalence.inducedCross_natural`: it is natural.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement SatakeTheory
open SatakeTheory.Tori (bunHopfMap)
open scoped TensorProduct

namespace MainEquivalence

section Run

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- A multiple of an element of the relative determinant of a run. -/
def runSmul (A : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet A.operation) (a : A.algebra)
    (z : A.RunDet D) : A.RunDet D :=
  a • z

/-- Squares of multiples by the inverse of a unit. -/
theorem square_inv_runSmul {A : ChainPoint.{u, w} X (hopfGroup k H)} {D : RootSet A.operation}
    {M : ModuleCat.{u} A.algebra} {sq : A.SquareMap D M} {x y : M} {w : (A.algebra)ˣ}
    {z : A.RunDet D} (h : sq (x ⊗ₜ y) = runSmul A D ((w * w : (A.algebra)ˣ) : A.algebra) z) :
    sq (((↑w⁻¹ : A.algebra) • x) ⊗ₜ ((↑w⁻¹ : A.algebra) • y)) = z := by
  rw [TensorProduct.smul_tmul_smul, map_smul, h, runSmul, smul_smul, Units.val_mul,
    mul_mul_mul_comm, Units.inv_mul, one_mul, one_smul]

end Run

section Canonical

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H'] [HopfAlgebra k H']
  [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')] {hH : IsReductive k H}
  {hH' : IsReductive k H'} {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X} {F : AdjointForm k H}
  {F' : AdjointForm k H'} {R L' : StackLine (bunStack X (hopfGroup k H'))}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π))}
  {P : ObjectProperty (ChainPoint.{u, w} X (hopfGroup k H'))}
  {hP : ∀ B, P B → hasSpinorCharts π 𝒜 F F' B} (M : RootProduct hH hH' R hP)
  {χ : RatioFamily.{u, w} L} {χ' : RatioFamily.{u, w} L'} {A : RootedGlobalChain.{u, w} L'}
  (G : ProductRoots i A) {B : ColourChain.{u, w} X (hopfGroup k H')} (hB : P B.chain)
  (y : RootedCrossChain χ' A (chartedColour hH' (hP _ hB))) (w : (B.chain.algebra)ˣ)

/-- The map of chains under a map to a chain with its canonical root. -/
def baseCross : CrossChain A.chain B := y.chain

/-- Its map to the canonical root. -/
def baseRoot (D : RootSet B.chain.operation) : (baseCross hB y).RootRatio D →ₛₗ[
    (baseCross hB y).map.hom.toRingHom] chartedLine hH' (hP _ hB) D :=
  y.root D

/-- The map from the ratios of products to the canonical root of the induced chain: the product of
the roots of the two factors, divided by a unit. -/
def crossRootMap (D : RootSet B.chain.operation) : G.Ratio (baseCross hB y) D →ₛₗ[
    (baseCross hB y).map.hom.toRingHom] inducedLine hH (hP _ hB) D :=
  (exists_crossRootMap G (baseCross hB y) w (baseRoot hB y D) (M.mul (baseCross hB y) hB D)).choose

/-- Its value at a product. -/
theorem crossRootMap_apply {D : RootSet B.chain.operation} {u r θ}
    (h : G.IsProduct (baseCross hB y) θ u r) : crossRootMap M G hB y w D θ =
      (↑w⁻¹ : B.chain.algebra) • M.mul (baseCross hB y) hB D r (baseRoot hB y D u) :=
  (exists_crossRootMap G (baseCross hB y) w (baseRoot hB y D)
    (M.mul (baseCross hB y) hB D)).choose_spec u r θ h

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- The image in the canonical root spans. -/
theorem span_range_baseRoot (D : RootSet B.chain.operation) :
    Submodule.span B.chain.algebra (Set.range (baseRoot hB y D)) = ⊤ :=
  y.span_root D

/-- The squares of products, over the algebra of the induced chain with its canonical root. -/
theorem IsSquareUnit.square_tmul {A : GlobalChain.{u, w} X (hopfGroup k H')} {f : CrossChain A B}
    {M : RootProduct hH hH' R hP} {v : (B.chain.algebra)ˣ}
    (hv : IsSquareUnit i M χ χ' f hB v) {D : RootSet B.chain.operation}
    {c r r'} {x x' : chartedLine hH' (hP _ hB) D}
    (h : (chartedColour hH' (hP _ hB)).square D (x ⊗ₜ x') = χ' f D c) :
    (inducedRootColour hH (hP _ hB)).square D (M.mul f hB D r x ⊗ₜ M.mul f hB D r' x') =
      runSmul (inducedRootColour hH (hP _ hB)).colourChain.chain D (v : B.chain.algebra)
        (χ (crossMap (inducedGlobal π A) (induced π B.chain) f) D
          (lineRatio i (inducedGlobal π A) (induced π B.chain) f D.before D.after rfl rfl
            (tensorRatio f c (tensorRatio f r r')))) := by
  have e := hv.square_eq D c r r' (x ⊗ₜ x') h
  generalize χ (crossMap (inducedGlobal π A) (induced π B.chain) f) D
    (lineRatio i (inducedGlobal π A) (induced π B.chain) f D.before D.after rfl rfl
      (tensorRatio f c (tensorRatio f r r'))) = z at e ⊢
  have h₁ : (v : B.chain.algebra) • z =
    runSmul (inducedColour (induced π B.chain)).chain D (v : B.chain.algebra) z := rfl
  have h₂ : runSmul (inducedColour (induced π B.chain)).chain D (v : B.chain.algebra) z =
    runSmul (inducedRootColour hH (hP _ hB)).colourChain.chain D (v : B.chain.algebra) z := rfl
  rw [TensorProduct.map_tmul] at e
  exact e.trans (h₁.trans h₂)

/-- The squares of the images of ratios of products. -/
theorem square_crossRootMap (hw : IsSquareUnit i M χ χ' (baseCross hB y) hB (w * w))
    (D : RootSet B.chain.operation) (θ θ' : G.Ratio (baseCross hB y) D)
    (c : (crossMap (inducedGlobal π A.chain) (induced π B.chain) (baseCross hB y)).LineRatio L
      D.before D.after rfl rfl)
    (hc : (crossMap (inducedGlobal π A.chain) (induced π B.chain) (baseCross hB y)).IsRatioProduct
      (A := G.rootedChain) D θ θ' c) :
    (inducedRootColour hH (hP _ hB)).square D
      (crossRootMap M G hB y w D θ ⊗ₜ crossRootMap M G hB y w D θ') =
        χ (crossMap (inducedGlobal π A.chain) (induced π B.chain) (baseCross hB y)) D c := by
  let E := inducedRootColour hH (hP _ hB)
  let f := baseCross hB y
  let f₂ : CrossChain G.rootedChain.chain E.colourChain :=
    crossMap (inducedGlobal π A.chain) (induced π B.chain) f
  let r : f₂.RootRatio D →ₛₗ[f₂.map.hom.toRingHom] E.rootModule D := crossRootMap M G hB y w D
  have hp : AddSubmonoid.closure {θ : f₂.RootRatio D | ∃ u r, G.IsProduct f θ u r} = ⊤ :=
    closure_homTensor_eq_top (G.isTensorProduct_mul (f.cutBefore D))
      (G.isTensorProduct_mul (f.cutAfter D))
  have h : f₂.RootSquaresTo r (E.square D) (χ f₂ D) := by
    refine rootSquaresTo_of_closure hp ?_
    rintro θ ⟨u, s, hθ⟩ θ' ⟨u', s', hθ'⟩
    obtain ⟨c, hc⟩ := exists_isRatioProduct f u u'
    refine ⟨_, G.isRatioProduct f hθ hθ' hc, ?_⟩
    have e : r θ = (↑w⁻¹ : B.chain.algebra) • M.mul f hB D s (baseRoot hB y D u) :=
      crossRootMap_apply M G hB y w hθ
    have e' : r θ' = (↑w⁻¹ : B.chain.algebra) • M.mul f hB D s' (baseRoot hB y D u') :=
      crossRootMap_apply M G hB y w hθ'
    rw [e, e']
    have h₁ : (chartedColour hH' (hP _ hB)).square D (baseRoot hB y D u ⊗ₜ baseRoot hB y D u') =
      χ' f D c := y.root_square D u u' c hc
    have h₂ := hw.square_tmul hB (r := s) (r' := s') h₁
    exact square_inv_runSmul h₂
  exact h θ θ' c hc

/-- The images of ratios of products span. -/
theorem span_range_crossRootMap (D : RootSet B.chain.operation) :
    Submodule.span B.chain.algebra (Set.range (crossRootMap M G hB y w D)) = ⊤ :=
  span_range_of_isProduct (fun _ _ _ h ↦ crossRootMap_apply M G hB y w h)
    (span_range_baseRoot hB y D) (M.span_mul _ hB D)

/-- **Canonical roots of an induced chain**: a map to a chain on discs with its canonical root gives
one of induced chains. -/
def inducedCross [Subsingleton (RootSet B.chain.operation)] (hχ : IsDetRatio χ)
    (hw : IsSquareUnit i M χ χ' (baseCross hB y) hB (w * w)) :
    RootedCrossChain χ G.rootedChain (inducedRootColour hH (hP _ hB)) where
  chain := crossMap (inducedGlobal π A.chain) (induced π B.chain) (baseCross hB y)
  root D := crossRootMap M G hB y w D
  span_root D := span_range_crossRootMap M G hB y w D
  root_square D := square_crossRootMap M G hB y w hw D
  root_mul h := absurd h (SatakeTheory.not_isSplit_of_subsingleton (ρ := B.chain.operation))

end Canonical

section Natural

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H'] [HopfAlgebra k H']
  [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')] {hH : IsReductive k H}
  {hH' : IsReductive k H'} {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X} {F : AdjointForm k H}
  {F' : AdjointForm k H'} {R L' : StackLine (bunStack X (hopfGroup k H'))}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π))}
  {P : ObjectProperty (ChainPoint.{u, w} X (hopfGroup k H'))}
  {hP : ∀ B, P B → hasSpinorCharts π 𝒜 F F' B} {M : RootProduct hH hH' R hP}
  {χ : RatioFamily.{u, w} L} (hχ : IsDetRatio χ) {χ' : RatioFamily.{u, w} L'}
  (hχ' : IsDetRatio χ') {A A' : RootedGlobalChain.{u, w} L'}
  {G : ProductRoots i A} {G' : ProductRoots i A'}
  {B B' : ColourChain.{u, w} X (hopfGroup k H')} {hB : P B.chain} {hB' : P B'.chain}
  {y : RootedCrossChain χ' A (chartedColour hH' (hP _ hB))}
  {y' : RootedCrossChain χ' A' (chartedColour hH' (hP _ hB'))} {a : A ⟶ A'} {h : B ⟶ B'}
  (hy : y.postcomp hχ' (chartedColourMap hH' (hP _ hB) (hP _ hB') h) = y'.precomp a hχ')

omit [ConnectedSpace (PrimeSpectrum H)] in
include hy in
/-- The maps of chains commute. -/
theorem baseCross_postcomp : (baseCross hB y).postcomp h = (baseCross hB' y').precomp a.chain := by
  have h₁ : y.chain.postcomp (RootedColourChain.Hom.colourChain
    (chartedColourMap hH' (hP _ hB) (hP _ hB') h)) = y'.chain.precomp a.chain :=
      congrArg RootedCrossChain.chain hy
  exact h₁

omit [ConnectedSpace (PrimeSpectrum H)] in
include hy in
/-- The maps to the canonical roots are natural. -/
theorem baseRoot_natural {D : RootSet B.chain.operation} {D' : RootSet B'.chain.operation}
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D')
    (eb : (baseCross hB y).cutBefore D =
      ((baseCross hB' y').cutBefore D').lift a.chain.operation)
    (ea : (baseCross hB y).cutAfter D = ((baseCross hB' y').cutAfter D').lift a.chain.operation)
    {u : (baseCross hB y).RootRatio D} {u' : (baseCross hB' y').RootRatio D'}
    (hu : ∀ x, u' (a.rootMap eb x) = a.rootMap ea (u x)) :
    RootedChainPoint.Hom.root (chartedColourMap hH' (hP _ hB) (hP _ hB') h).point hD
      (baseRoot hB y D u) = baseRoot hB' y' D' u' :=
  root_eq_of_postcomp_eq hχ' hy hD eb ea hu

variable {w : (B.chain.algebra)ˣ} {w' : (B'.chain.algebra)ˣ}
  (hw : (ChainPoint.Hom.map (ColourChain.Hom.chain h)).hom (w : B.chain.algebra) = w')

include hy hw in
/-- The images of corresponding products correspond. -/
theorem crossRootMap_natural {D : RootSet B.chain.operation} {D' : RootSet B'.chain.operation}
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D')
    (eb : (baseCross hB y).cutBefore D =
      ((baseCross hB' y').cutBefore D').lift a.chain.operation)
    (ea : (baseCross hB y).cutAfter D = ((baseCross hB' y').cutAfter D').lift a.chain.operation)
    {u : (baseCross hB y).RootRatio D} {u' : (baseCross hB' y').RootRatio D'}
    (hu : ∀ x, u' (a.rootMap eb x) = a.rootMap ea (u x))
    {r : (baseCross hB y).LineRatio R D.before D.after rfl rfl}
    {r' : (baseCross hB' y').LineRatio R D'.before D'.after rfl rfl}
    (hr : R.Carries (GlobalChain.cutMap a.chain (congrArg Subtype.val eb).le)
      (GlobalChain.cutMap a.chain (congrArg Subtype.val ea).le) r r')
    {θ : G.Ratio (baseCross hB y) D} {θ' : G'.Ratio (baseCross hB' y') D'}
    (hθ : G.IsProduct (baseCross hB y) θ u r) (hθ' : G'.IsProduct (baseCross hB' y') θ' u' r') :
    RootedChainPoint.Hom.root (inducedRootColourMap hH (hP _ hB) (hP _ hB') h).point hD
      (crossRootMap M G hB y w D θ) = crossRootMap M G' hB' y' w' D' θ' := by
  have e := M.mul_natural (baseCross_postcomp hχ' hy) hB hB' hD (congrArg Subtype.val eb).le
    (congrArg Subtype.val ea).le hr (baseRoot hB y D u)
  rw [baseRoot_natural hχ' hy hD eb ea hu] at e
  rw [crossRootMap_apply M G hB y w hθ, crossRootMap_apply M G' hB' y' w' hθ', ← e]
  have h₁ : (ChainPoint.Hom.map (ColourChain.Hom.chain h)).hom (↑w⁻¹ : B.chain.algebra) =
      (↑w'⁻¹ : B'.chain.algebra) :=
    Units.eq_inv_of_mul_eq_one_left (by rw [← hw, ← map_mul, Units.mul_inv, map_one])
  rw [← h₁]
  exact (RootedChainPoint.Hom.root
    (inducedRootColourMap hH (hP _ hB) (hP _ hB') h).point hD).map_smulₛₗ _ _

variable [Subsingleton (RootSet B.chain.operation)] [Subsingleton (RootSet B'.chain.operation)]
  (hwB : IsSquareUnit i M χ χ' (baseCross hB y) hB (w * w))
  (hwB' : IsSquareUnit i M χ χ' (baseCross hB' y') hB' (w' * w'))
  {g : G.rootedChain ⟶ G'.rootedChain} (hg : G.IsProductMap G' a g)

include hy hg in
/-- The maps of induced chains commute. -/
theorem inducedCross_chain :
    (inducedCross M G hB y w hχ hwB).chain.postcomp (RootedColourChain.Hom.colourChain
      (inducedRootColourMap hH (hP _ hB) (hP _ hB') h)) =
        (inducedCross M G' hB' y' w' hχ hwB').chain.precomp g.chain := by
  have e := baseCross_postcomp (hB := hB) (hB' := hB') hχ' hy
  have h₁ := crossMap_postcomp (inducedGlobal π A.chain) (induced π B.chain) (induced π B'.chain)
    (baseCross hB y) h
  have h₂ := crossMap_precomp (inducedGlobal π A'.chain) (inducedGlobal π A.chain)
    (induced π B'.chain) (baseCross hB' y') a.chain
  have h₃ := h₁.symm.trans ((congrArg (crossMap _ _) e).trans h₂)
  rw [hg.chain_eq]
  exact h₃

include hy hw hg in
/-- **The maps to the canonical roots of induced chains are natural.** -/
theorem inducedCross_natural : (inducedCross M G hB y w hχ hwB).postcomp hχ
    (inducedRootColourMap hH (hP _ hB) (hP _ hB') h) =
      (inducedCross M G' hB' y' w' hχ hwB').precomp g hχ := by
  refine postcomp_eq_precomp_of_root hχ (inducedCross_chain hχ hχ' hy hwB hwB' hg)
    fun {D D'} hD eb' ea' θ θ' hθ ↦ ?_
  have hg' := congrArg GlobalChain.Hom.operation hg.chain_eq
  have eb : (baseCross hB y).cutBefore D =
      ((baseCross hB' y').cutBefore D').lift a.chain.operation :=
    eb'.trans (congrArg (fun o ↦ GlobalCut.lift o _) hg')
  have ea : (baseCross hB y).cutAfter D =
      ((baseCross hB' y').cutAfter D').lift a.chain.operation :=
    ea'.trans (congrArg (fun o ↦ GlobalCut.lift o _) hg')
  let κ := (RootedChainPoint.Hom.root
    (inducedRootColourMap hH (hP _ hB) (hP _ hB') h).point hD).toAddMonoidHom
  have key := hg.map_eq_map (f := baseCross hB y) (f' := baseCross hB' y') eb ea
    (T := crossRootMap M G hB y w D) (T' := crossRootMap M G' hB' y' w' D') (κ := κ)
    (fun u r u' r' θ θ' h₁ h₂ hu hr ↦ crossRootMap_natural hχ' hy hw hD eb ea hu hr h₁ h₂)
    eb' ea' hθ
  exact key


end Natural

end MainEquivalence
