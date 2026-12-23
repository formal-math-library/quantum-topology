import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SecondStepClasses
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SecondStepRoots
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.GrassmannianLoops

/-!
# The frames of the bundles of a second step

In a family of chains of two steps let the first step, and the step from the first to the last
bundle, be the changes of one bundle by two families of points of the affine Grassmannian.  The
section of the first bundle over the disc at the point frames the bundles of the second step off the
point, and with these frames they have the classes of the loops of the two points.

## Main definitions

* `SatakeTheory.MainEquivalence.partDisc`: the disc of the colour of a part of a chain.

## Main results

* `SatakeTheory.MainEquivalence.exists_frames_secondStep`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke InfinityCat
open LanglandsTheory.ChainMoves (Disc)
open LanglandsTheory.LoopFamilies (nodeAt lift_transport nodeAt_endNodes)
open LanglandsStatement.FactorisationOperation (heckeInputs inputsBelow labelMap)
open LanglandsStatement.HeckeActionOperad SatakeTheory.HeckeKernel SatakeTheory.Tori
open SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.OneLabel SatakeTheory.OpenWindow
open SatakeTheory.PointFibre (ratPoint)
open SatakeTheory.LocalHecke (localFibre)

namespace SatakeTheory.MainEquivalence

section Disc

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {e : Fin 1 → Fin s}
  {ρ : ModuleOperation.{u + 1}} (o : ρ ⟶ mapOperation (colourAction.{u + 1} 0 e))

/-- The disc of the colour of a part of a chain. -/
def partDisc (a : (rootedCurveFibre L ρ).obj) :
    RootedCrossChain χ a.1 (colourDisc hG ((rootedCurveTransport L o).obj a)) :=
  (crossDisc hG ((rootedCurveTransport L o).obj a)).precomp (toTransport L o a) hχ

/-- It is natural. -/
theorem partDisc_naturality {a a' : (rootedCurveFibre L ρ).obj} (φ : a ⟶ a') :
    (partDisc hG o a').precomp φ.1 hχ = (partDisc hG o a).postcomp hχ
      ((discPoint hG s).map ((chainColour hG e).map ((rootedCurveTransport L o).map φ))) := by
  have key {C : Type (u + 1)} [Category.{u} C] {A A' B B' D D' : C} {f : A ⟶ A'} {t : A ⟶ B}
      {t' : A' ⟶ B'} {g : B ⟶ B'} {c : B ⟶ D} {c' : B' ⟶ D'} {d : D ⟶ D'} (h : f ≫ t' = t ≫ g)
      (h' : g ≫ c' = c ≫ d) : f ≫ t' ≫ c' = (t ≫ c) ≫ d := by
    rw [← Category.assoc, h, Category.assoc, h', Category.assoc]
  let J := Collage.inclLeft (P := partMaps χ hχ)
  exact key ((J.map_comp _ _).symm.trans ((congrArg J.map
    (toTransport_naturality L (o := o) φ)).trans (J.map_comp _ _)))
      (toColourDisc_naturality hG ((rootedCurveTransport L o).map φ))

variable {hG o} in
/-- Maps to the disc of a part through the identity. -/
theorem partDisc_precomp_id {a : (rootedCurveFibre L ρ).obj}
    {B : RootedColourChain.{u, u + 1} k H X} {y : RootedCrossChain χ a.1 B}
    {n : B ⟶ colourDisc hG ((rootedCurveTransport L o).obj a)}
    (h : (crossDisc hG ((rootedCurveTransport L o).obj a)).precomp (toTransport L o a ≫ 𝟙 _) hχ =
      y.postcomp hχ n) : (partDisc hG o a).precomp (𝟙 _) hχ = y.postcomp hχ n := by
  rw [Category.comp_id] at h
  exact (RootedCrossChain.precomp_id hχ (partDisc hG o a)).trans h

end Disc

section Maps

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  {s : ℕ} {e : Fin 1 → Fin s} {Z : ClassicalPrestack k}
  {ρ : ModuleOperation.{u + 1}} {o : ρ ⟶ mapOperation (colourAction.{u + 1} 0 e)}
  {W : Z.toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ).toBasedCategory}
  {b : (squareRootGerbe L).obj} {x : testScheme (CommAlgCat.of k k) ⟶ X}
  (σ : DiscSection x ((squareRootGerbeProj L).obj b))
  {q : ∀ z, b ⟶ (rootFunctor L (GlobalCut.start ρ)).obj (W.obj z)}
  {l : Fin ρ.tgt.size} (hl : ActsAt ρ l)

/-- Maps of chains give maps of the discs of their parts, with frames. -/
theorem isOuterHom_actedDiscs {z z' : Z.obj} {f : z ⟶ z'}
    (hf : StartsTo (W.map f).1 (q z) (q z')) (hx hx') :
    OuterChain.IsOuterHom
      (curveOuter σ (q z) (partDisc hG o (W.obj z)) hl (colourDisc_isHecke hG _) hx)
      (curveOuter σ (q z') (partDisc hG o (W.obj z')) hl (colourDisc_isHecke hG _) hx')
      (RootedChainPoint.Hom.chain ((actedDiscs hG hL (W.comp (rootedCurveTransport L o))).map
        f).1) := by
  have : Subsingleton (FactorisationOperation.Label
      (colourDisc hG ((rootedCurveTransport L o).obj (W.obj z))).point.chain.operation) :=
    subsingleton_label_of_eq (colourDisc_operation hG _) hasOneLabel_identity.subsingleton
  exact isOuterHom_of_precomp σ hf (partDisc_naturality hG o (W.map f))

end Maps

section Second

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  {Z : ClassicalPrestack k} {m : ℕ} {e : Fin 1 → Fin (m + 1)}
  {W : Z.toBasedCategory ⥤ᵇ (rootedCurveFibre L (twoSteps.{u} e)).toBasedCategory}
  (A₀ : HasChartedDiscs 𝒜 F hL χ hχ W (actedDrop.{u} e 0))
  (A₁ : HasChartedDiscs 𝒜 F hL χ hχ W (actedDrop.{u} e 1))
  (A₂ : HasChartedDiscs 𝒜 F hL χ hχ (W.comp (firstPart e L)) (actedDrop.{u} e 2))
  {x : ULift.{u} (Fin (mapOperation (colourAction.{u + 1} 0 e)).tgt.size) →
    (testScheme (CommAlgCat.of k k) ⟶ X)}
  {b : (squareRootGerbe L).obj} (σ : DiscSection (x ⟨e 0⟩) ((squareRootGerbeProj L).obj b))
  {p₀ p₁ : Z.toBasedCategory ⥤ᵇ
    ((canonicalFibre hH 𝒜 F (x ⟨e 0⟩)).prod (sliceBase b)).toBasedCategory}
  (i₀ : W.comp (firstChain e L) ⟶
    p₀.comp ((modifiedChain hH 𝒜 F hG σ hL).comp (sliceChains L e x b)))
  (i₁ : W.comp (rootedCurveTransport L (joinedStep e)) ⟶
    p₁.comp ((modifiedChain hH 𝒜 F hG σ hL).comp (sliceChains L e x b)))
  {q : ∀ z, b ⟶ (rootFunctor L (GlobalCut.start _)).obj (W.obj z)}
  (h₀ : ∀ z, (q z ≫ (firstStart L e).toNatTrans.app (W.obj z)) ≫
    (rootFunctor L (GlobalCut.start _)).map (i₀.toNatTrans.app z) =
      ((modifiedChain hH 𝒜 F hG σ hL).obj (p₀.obj z)).2)
  (h₁ : ∀ z, (q z ≫ (joinedStart L e).toNatTrans.app (W.obj z)) ≫
    (rootFunctor L (GlobalCut.start _)).map (i₁.toNatTrans.app z) =
      ((modifiedChain hH 𝒜 F hG σ hL).obj (p₁.obj z)).2)
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint (x ⟨e 0⟩)))}
  (ht : IsUniformizerAt (ratPoint (x ⟨e 0⟩)) t)

include A₀ A₁ A₂ h₀ h₁ in
/-- The two bundles of the second step on the discs of the colour. -/
theorem exists_partClasses :
    ∃ hx : ∀ z i, (colourDisc hG ((rootedCurveTransport L (secondStep e)).obj
        (W.obj z))).point.chain.points i = constPoint (x ⟨e 0⟩) (colourDisc hG
          ((rootedCurveTransport L (secondStep e)).obj (W.obj z))).point.chain.algebra,
      ∀ z j hz hn, (torsorGrassmannian (hopfGroup k H)).map (eqToHom hz)
          ((curveOuter σ (q z) (partDisc hG (secondStep e) (W.obj z)) (actsAt_actUpTo e 2)
            (colourDisc_isHecke hG _) (hx z)).loopClass ht
              (nodeAt (colourDisc_operation hG _).symm (startEnd j)) hn) =
        pointLoopClass hH 𝒜 F ht (![p₀, p₁] j) z := by
  obtain ⟨K₀, w₀, hw₀, c₀⟩ := A₀
  obtain ⟨K₁, w₁, hw₁, c₁⟩ := A₁
  obtain ⟨K₂, w₂, hw₂, c₂⟩ := A₂
  obtain ⟨hx₀, hc⟩ := exists_secondClasses hH 𝒜 F hG σ i₀ i₁ h₀ h₁ ht hw₀ hw₁ hw₂ c₁ c₂
  obtain ⟨n, hn, hs⟩ := exists_partDiscs hG hw₀ (secondStep_comp e)
    (𝟙 (W.comp (rootedCurveTransport L (secondStep e))))
  have hx := fun z => constPoint_of_hom (RootedChainPoint.Hom.chain (n.app z).point) (hx₀ z)
  refine ⟨hx, fun z j hz hn' => ?_⟩
  have : Subsingleton (FactorisationOperation.Label
      ((K₀.toFunctor ⋙ overColour hL (dropColour e 0)).obj z).point.chain.operation) :=
    subsingleton_label_of_eq (K₀.obj z).2 (hasOneLabel_dropColour e 0).subsingleton
  have hj : Function.Surjective (labelMap (ColourOperation.toFactorisation.map
      (dropToActing.{u} e 0))) := fun j => ⟨(0 : Fin 1), Subsingleton.elim (α := Fin 1) _ j⟩
  have key {c c'} (hc : (aroundAll c' ∅).lift (ColourOperation.toFactorisation.map
      (dropToActing.{u} e 0)) = aroundAll c ∅) := fun hn₀ => loopClass_curveOuter_eq σ ht
    (hl := actsAt_actUpTo e 2) (hl' := actsAt_actUpTo e 2)
    (h := LoopFamilies.isHecke_of_eq (K₀.obj z).2 rfl) (h' := colourDisc_isHecke hG _)
    (hx := hx₀ z) (hx' := hx z) (StartsTo.id (q z)) (partDisc_precomp_id (hs z)) (hn z) hc
    (K₀.w_obj z) hz (K₀.obj z).2 (colourDisc_operation hG _) hn₀
  fin_cases j
  · exact (key (c := ChainPoint.startNode rfl) (c' := ChainPoint.startNode rfl)
      (lift_startNode (inputsBelow_dropActing e 0) hj rfl) (hasFrame_of_hasSpinorChart (c₀ z) _)
        hn').symm.trans ((hc z).1 _)
  · exact (key (c := ChainPoint.endNode rfl) (c' := ChainPoint.endNode rfl)
      (lift_endNode (inputsBelow_dropActing e 0) hj rfl) (hasFrame_of_hasSpinorChart (c₀ z) _)
        hn').symm.trans ((hc z).2 _)

include A₀ A₁ A₂ h₀ h₁ in
/-- **The two bundles of the second step** have the classes of the two points, with the frame that
the section of the first bundle gives. -/
theorem exists_frames_secondStep
    {K : Z.toBasedCategory ⥤ᵇ (localFibre hL (FactorisationOperation.identity
      (heckeColour.{u} 0))).toBasedCategory}
    (hK : K = actedDiscs hG hL (W.comp (rootedCurveTransport L (secondStep e)))) :
    ∃ (hx : ∀ z i, (K.obj z).1.chain.points i = constPoint (x ⟨e 0⟩) (K.obj z).1.chain.algebra)
      (o : ∀ z, Disc (K.obj z).1.chain (topNode (LoopFamilies.isHecke_of_eq (K.obj z).2 rfl)) ⟶
        ((K.obj z).1.chain.torsor (topNode (LoopFamilies.isHecke_of_eq (K.obj z).2 rfl))).tot)
      (ho : ∀ z, o z ≫ ((K.obj z).1.chain.torsor
        (topNode (LoopFamilies.isHecke_of_eq (K.obj z).2 rfl))).proj = 𝟙 _),
      (∀ {z z' : Z.obj} (f : z ⟶ z'), OuterChain.IsOuterHom
        (familyChain hasOneLabel_identity hx ho z) (familyChain hasOneLabel_identity hx ho z')
          (RootedChainPoint.Hom.chain (K.map f).1)) ∧
        ∀ z j hn, ∃ h, (torsorGrassmannian (hopfGroup k H)).map (eqToHom (K.w_obj z))
            ((familyChain hasOneLabel_identity hx ho z).loopClass ht
              (nodeAt (K.obj z).2.symm (startEnd j)) hn) =
          (torsorGrassmannian (hopfGroup k H)).map (eqToHom h) (loopTorsorClass k H _
            (FramedChain.loop ((canonicalLoops hH 𝒜 F ht).obj (![p₀, p₁] j |>.obj z).fst) 0)) := by
  obtain ⟨hx, hc⟩ := exists_partClasses hH 𝒜 F hG hL A₀ A₁ A₂ σ i₀ i₁ h₀ h₁ ht
  subst hK
  let P (z : Z.obj) := curveOuter σ (q z) (partDisc hG (secondStep e) (W.obj z))
    (actsAt_actUpTo e 2) (colourDisc_isHecke hG _) (hx z)
  have hf {z z' : Z.obj} (f : z ⟶ z') : OuterChain.IsOuterHom (P z) (P z')
      (RootedChainPoint.Hom.chain ((actedDiscs hG hL (W.comp (rootedCurveTransport L
        (secondStep e)))).map f).1) :=
    isOuterHom_actedDiscs hG hL σ _ (startsTo_map hH 𝒜 F hG σ i₁ h₁ f) _ _
  exact ⟨hx, fun z => (P z).outer, fun z => (P z).outer_proj, fun f => hf f,
    fun z j hn => ⟨_, hc z j _ hn⟩⟩

end Second

end SatakeTheory.MainEquivalence
