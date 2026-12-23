import Canon.Lemmas.MainEquivalence.Kernels.Proofs.DiscClasses

/-!
# The classes of the bundles of families of chains

Families of chains on a curve with families of discs: a map of families over a map of colours maps
the discs.  With the discs of one family those of the other are at a given rational point, and have
charts; and the bundles at corresponding nodes have the same classes.

## Main definitions

* `SatakeTheory.MainEquivalence.discClass`: the class of a bundle on a disc of a family.

## Main results

* `SatakeTheory.MainEquivalence.discClass_eq`: maps of families keep the classes.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke InfinityCat
open LanglandsTheory.LoopFamilies (nodeAt lift_transport nodeAt_endNodes)
open LanglandsStatement.HeckeActionOperad SatakeTheory.HeckeKernel SatakeTheory.Tori
open SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.OneLabel SatakeTheory.OpenWindow
open SatakeTheory.PointFibre (ratPoint)
open SatakeTheory.LocalHecke (localFibre)

namespace SatakeTheory.MainEquivalence

/-- Equal operations have as many labels. -/
theorem subsingleton_label_of_eq {ρ σ : FactorisationOperation.{u}} (e : ρ = σ)
    (h : Subsingleton (FactorisationOperation.Label σ)) :
    Subsingleton (FactorisationOperation.Label ρ) :=
  e ▸ h

section Families

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))} {Z : ClassicalPrestack k}
  {x : testScheme (CommAlgCat.of k k) ⟶ X}
  {ρ ρ' : ModuleOperation.{u + 1}} {κ κ' : ColourOperation.{u + 1}}
  {W : Z.toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ).toBasedCategory}
  {W' : Z.toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ').toBasedCategory}
  {K : Z.toBasedCategory ⥤ᵇ
    (localFibre hL (ColourOperation.toFactorisation.obj κ)).toBasedCategory}
  {K' : Z.toBasedCategory ⥤ᵇ
    (localFibre hL (ColourOperation.toFactorisation.obj κ')).toBasedCategory}
  {w : DiscMaps χ hχ (chainFamily W) (K.toFunctor ⋙ overColour hL κ)}
  {w' : DiscMaps χ hχ (chainFamily W') (K'.toFunctor ⋙ overColour hL κ')}
  {t : ModuleOperation.toOperation.obj ρ ⟶ κ.whole}
  {t' : ModuleOperation.toOperation.obj ρ' ⟶ κ'.whole}
  (hw : ∀ z, IsMapOver (HeckeChain.toBase χ hχ) t (w.app z))
  (hw' : ∀ z, IsMapOver (HeckeChain.toBase χ hχ) t' (w'.app z)) {o : ρ ⟶ ρ'} {g : κ ⟶ κ'}
  (ht : t ≫ (KeptOperation.toWhole algebraEmbedding).map g = ModuleOperation.toOperation.map o ≫ t')
  {m : chainFamily W ⟶ chainFamily W'} (hm : ∀ z, IsMapOver (rootedCurveBase L) o (m.app z))

omit [Algebra.FiniteType k H] in
/-- Images of chains at a rational point are at this point. -/
theorem constPoint_of_hom {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : A ⟶ B)
    (hA : ∀ i, A.points i = constPoint x A.algebra) (i) : B.points i = constPoint x B.algebra :=
  (ChainPoint.Hom.points_eq f i).trans ((congrArg (_ ≫ ·) (hA _)).trans (testHom_constPoint _ _))

include hG hw hw' ht hm

/-- The discs of a family are at a rational point when those of a family that maps to it are. -/
theorem constPoint_of_familyMaps
    (hx : ∀ z i, (K.obj z).1.chain.points i = constPoint x (K.obj z).1.chain.algebra) (z i) :
    (K'.obj z).1.chain.points i = constPoint x (K'.obj z).1.chain.algebra := by
  obtain ⟨n, -, -⟩ := exists_familyMaps hG hw hw' ht hm
  exact constPoint_of_hom (RootedChainPoint.Hom.chain (n.app z).point) (hx z) i

/-- They are so when those of a family to which it maps are. -/
theorem constPoint_of_familyMaps' (hκ : HasOneLabel (ColourOperation.toFactorisation.obj κ))
    (hx : ∀ z i, (K'.obj z).1.chain.points i = constPoint x (K'.obj z).1.chain.algebra) (z i) :
    (K.obj z).1.chain.points i = constPoint x (K.obj z).1.chain.algebra := by
  obtain ⟨n, hn, -⟩ := exists_familyMaps hG hw hw' ht hm
  obtain ⟨_, _, h, h'⟩ := hn z
  have : Subsingleton (FactorisationOperation.Label
      ((K.toFunctor ⋙ overColour hL κ).obj z).point.chain.operation) :=
    subsingleton_label_of_eq (K.obj z).2 hκ.subsingleton
  exact eq_constPoint_of_hom (h := h) (RootedChainPoint.Hom.chain (n.app z).point)
    (congrArg Prod.snd h') (hx z) i

end Families

section Charts

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {𝒜 : HalfFormAtlas X} {F : AdjointForm k H} {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))} {Z : ClassicalPrestack k}
  {ρ ρ' : ModuleOperation.{u + 1}} {κ κ' : ColourOperation.{u + 1}}
  {W : Z.toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ).toBasedCategory}
  {W' : Z.toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ').toBasedCategory}
  {K : Z.toBasedCategory ⥤ᵇ
    (localFibre hL (ColourOperation.toFactorisation.obj κ)).toBasedCategory}
  {K' : Z.toBasedCategory ⥤ᵇ
    (localFibre hL (ColourOperation.toFactorisation.obj κ')).toBasedCategory}
  {w : DiscMaps χ hχ (chainFamily W) (K.toFunctor ⋙ overColour hL κ)}
  {w' : DiscMaps χ hχ (chainFamily W') (K'.toFunctor ⋙ overColour hL κ')}
  {t : ModuleOperation.toOperation.obj ρ ⟶ κ.whole}
  {t' : ModuleOperation.toOperation.obj ρ' ⟶ κ'.whole}
  (hw : ∀ z, IsMapOver (HeckeChain.toBase χ hχ) t (w.app z))
  (hw' : ∀ z, IsMapOver (HeckeChain.toBase χ hχ) t' (w'.app z)) {o : ρ ⟶ ρ'} {g : κ ⟶ κ'}
  (ht : t ≫ (KeptOperation.toWhole algebraEmbedding).map g = ModuleOperation.toOperation.map o ≫ t')
  {m : chainFamily W ⟶ chainFamily W'} (hm : ∀ z, IsMapOver (rootedCurveBase L) o (m.app z))

include hH hG hw hw' ht hm in
/-- The discs of a family have charts when those of a family that maps to it do. -/
theorem hasSpinorChart_of_familyMaps (hκ' : HasOneLabel (ColourOperation.toFactorisation.obj κ'))
    (hK : ∀ z, hasSpinorChart 𝒜 F (K.obj z).1.chain) (z : Z.obj) :
    hasSpinorChart 𝒜 F (K'.obj z).1.chain := by
  obtain ⟨n, -, -⟩ := exists_familyMaps hG hw hw' ht hm
  let f : (K.obj z).1.chain ⟶ (K'.obj z).1.chain := RootedChainPoint.Hom.chain (n.app z).point
  exact hasSpinorChart_of_hom hH hκ' f (.inl (K'.obj z).2) (hK z)

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Chains with a chart have frames at all nodes. -/
theorem hasFrame_of_hasSpinorChart {C : ChainPoint.{u, u + 1} X (hopfGroup k H)}
    (h : hasSpinorChart 𝒜 F C) (n : ChainNode C.operation) : HasFrame C (aroundAll n ∅) := by
  obtain ⟨i, hi⟩ := h
  exact hi.exists_frame _

end Charts

section Classes

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))} {Z : ClassicalPrestack k}
  {b : (squareRootGerbe L).obj} {x : testScheme (CommAlgCat.of k k) ⟶ X}
  (σ : DiscSection x ((squareRootGerbeProj L).obj b))
  {r : X.left.presheaf.stalk (ratPointImage (ratPoint x))} (hr : IsUniformizerAt (ratPoint x) r)
  {ρ ρ' : ModuleOperation.{u + 1}} {κ κ' : ColourOperation.{u + 1}}
  {W : Z.toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ).toBasedCategory}
  {W' : Z.toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ').toBasedCategory}
  {K : Z.toBasedCategory ⥤ᵇ
    (localFibre hL (ColourOperation.toFactorisation.obj κ)).toBasedCategory}
  {K' : Z.toBasedCategory ⥤ᵇ
    (localFibre hL (ColourOperation.toFactorisation.obj κ')).toBasedCategory}
  (w : DiscMaps χ hχ (chainFamily W) (K.toFunctor ⋙ overColour hL κ))
  (w' : DiscMaps χ hχ (chainFamily W') (K'.toFunctor ⋙ overColour hL κ'))
  (q : ∀ z, b ⟶ (rootFunctor L (GlobalCut.start ρ)).obj (W.obj z))
  (q' : ∀ z, b ⟶ (rootFunctor L (GlobalCut.start ρ')).obj (W'.obj z))
  (hκ : HasOneLabel (ColourOperation.toFactorisation.obj κ))
  (hκ' : HasOneLabel (ColourOperation.toFactorisation.obj κ')) {l : Fin ρ.tgt.size}
  {l' : Fin ρ'.tgt.size} (hl : ActsAt ρ l) (hl' : ActsAt ρ' l')
  (hx : ∀ z i, (K.obj z).1.chain.points i = constPoint x (K.obj z).1.chain.algebra)
  (hx' : ∀ z i, (K'.obj z).1.chain.points i = constPoint x (K'.obj z).1.chain.algebra)

/-- **The class of a bundle on the disc of a chain** of a family. -/
def discClass (z : Z.obj) (c : ChainNode (ColourOperation.toFactorisation.obj κ))
    (hn : HasFrame (K.obj z).1.chain (aroundAll (nodeAt (K.obj z).2.symm c) ∅)) :
    (torsorGrassmannian (hopfGroup k H)).obj (Z.p.obj z) :=
  (torsorGrassmannian (hopfGroup k H)).map (eqToHom (K.w_obj z))
    ((curveOuter σ (q z) (familyDisc w z) hl (LoopFamilies.isHecke_of_eq (K.obj z).2 hκ.isHecke)
      (hx z)).loopClass hr (nodeAt (K.obj z).2.symm c) hn)

variable {w w' q q'} {t : ModuleOperation.toOperation.obj ρ ⟶ κ.whole}
  {t' : ModuleOperation.toOperation.obj ρ' ⟶ κ'.whole}
  (hw : ∀ z, IsMapOver (HeckeChain.toBase χ hχ) t (w.app z))
  (hw' : ∀ z, IsMapOver (HeckeChain.toBase χ hχ) t' (w'.app z)) {o : ρ ⟶ ρ'} {g : κ ⟶ κ'}
  (ht : t ≫ (KeptOperation.toWhole algebraEmbedding).map g = ModuleOperation.toOperation.map o ≫ t')
  {m : chainFamily W ⟶ chainFamily W'} (hm : ∀ z, IsMapOver (rootedCurveBase L) o (m.app z))
  (hf : ∀ z, StartsTo (m.app z) (q z) (q' z))

include hG hw hw' ht hm hf in
/-- **Maps of families keep the classes** of the bundles. -/
theorem discClass_eq {c : ChainNode (ColourOperation.toFactorisation.obj κ)}
    {c' : ChainNode (ColourOperation.toFactorisation.obj κ')}
    (hc : (aroundAll c' ∅).lift (ColourOperation.toFactorisation.map g) = aroundAll c ∅)
    (z : Z.obj) (hn hn') : discClass σ hr w q hκ hl hx z c hn =
      discClass σ hr w' q' hκ' hl' hx' z c' hn' := by
  obtain ⟨n, hn₁, hs⟩ := exists_familyMaps hG hw hw' ht hm
  have : Subsingleton (FactorisationOperation.Label
      ((K.toFunctor ⋙ overColour hL κ).obj z).point.chain.operation) :=
    subsingleton_label_of_eq (K.obj z).2 hκ.subsingleton
  exact loopClass_curveOuter_eq σ hr (hf z) (hs z) (hn₁ z) hc (K.w_obj z) (K'.w_obj z) (K.obj z).2
    (K'.obj z).2 hn hn'

end Classes

end SatakeTheory.MainEquivalence
