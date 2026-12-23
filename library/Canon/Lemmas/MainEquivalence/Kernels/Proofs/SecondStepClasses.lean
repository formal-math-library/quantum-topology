import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FamilyClasses
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SecondStepStarts

/-!
# The classes of the bundles of a second step

In a family of chains of two steps let the first step, and the step from the first to the last
bundle, be the changes of one bundle by two families of points of the affine Grassmannian.  Then the
two bundles of the second step have the classes of the loops of these points.

## Main results

* `SatakeTheory.MainEquivalence.exists_secondClasses`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke InfinityCat
open DerivedGeometry.ClassicalPrestack (fiberProductFst)
open LanglandsTheory.LoopFamilies (nodeAt lift_transport nodeAt_endNodes)
open LanglandsStatement.FactorisationOperation (heckeInputs inputsBelow labelMap)
open SatakeTheory.LabelledOperator (interval interval_eq_some)
open LanglandsStatement.HeckeActionOperad SatakeTheory.HeckeKernel SatakeTheory.Tori
open SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.OneLabel SatakeTheory.OpenWindow
open SatakeTheory.PointFibre (ratPoint)
open SatakeTheory.LocalHecke (localFibre)

namespace SatakeTheory.MainEquivalence

/-- Without the first bundle the second step stays. -/
theorem interval_zero :
    interval (Fin.succAboveOrderEmb (0 : Fin 3)) (1 : Fin 2) = some (0 : Fin 1) := by
  rw [interval_eq_some]
  decide

/-- Only the second one. -/
theorem eq_of_interval_zero (a : Fin 2)
    (h : interval (Fin.succAboveOrderEmb (0 : Fin 3)) a = some (0 : Fin 1)) : a = 1 := by
  rw [interval_eq_some] at h
  revert h
  fin_cases a <;> decide

/-- Without the last bundle the first step stays. -/
theorem interval_two :
    interval (Fin.succAboveOrderEmb (2 : Fin 3)) (0 : Fin 2) = some (0 : Fin 1) := by
  rw [interval_eq_some]
  decide

/-- Only the first one. -/
theorem eq_of_interval_two (a : Fin 2)
    (h : interval (Fin.succAboveOrderEmb (2 : Fin 3)) a = some (0 : Fin 1)) : a = 0 := by
  rw [interval_eq_some] at h
  revert h
  fin_cases a <;> decide

section Second

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X)))}
  {Z : ClassicalPrestack k} {m : ℕ} {e : Fin 1 → Fin (m + 1)}
  {W : Z.toBasedCategory ⥤ᵇ (rootedCurveFibre L (twoSteps.{u} e)).toBasedCategory}
  {x : ULift.{u} (Fin (mapOperation (colourAction.{u + 1} 0 e)).tgt.size) →
    (testScheme (CommAlgCat.of k k) ⟶ X)}
  {b : (squareRootGerbe L).obj} (σ : DiscSection (x ⟨e 0⟩) ((squareRootGerbeProj L).obj b))
  {p₀ p₁ : Z.toBasedCategory ⥤ᵇ
    ((canonicalFibre hH 𝒜 F (x ⟨e 0⟩)).prod (sliceBase b)).toBasedCategory}
  (i₀ : W.comp (firstChain e L) ⟶ modifiedChains hH 𝒜 F hG σ hL p₀)
  (i₁ : W.comp (rootedCurveTransport L (joinedStep e)) ⟶ modifiedChains hH 𝒜 F hG σ hL p₁)
  {q : ∀ z, b ⟶ (rootFunctor L (GlobalCut.start _)).obj (W.obj z)}
  (h₀ : ∀ z, (q z ≫ (firstStart L e).toNatTrans.app (W.obj z)) ≫
    (rootFunctor L (GlobalCut.start _)).map (i₀.toNatTrans.app z) =
      ((modifiedChain hH 𝒜 F hG σ hL).obj (p₀.obj z)).2)
  (h₁ : ∀ z, (q z ≫ (joinedStart L e).toNatTrans.app (W.obj z)) ≫
    (rootFunctor L (GlobalCut.start _)).map (i₁.toNatTrans.app z) =
      ((modifiedChain hH 𝒜 F hG σ hL).obj (p₁.obj z)).2)
  {r : X.left.presheaf.stalk (ratPointImage (ratPoint (x ⟨e 0⟩)))}
  (hr : IsUniformizerAt (ratPoint (x ⟨e 0⟩)) r)

/-- The class of the loop of a point of a family. -/
abbrev pointLoopClass {s : ℕ} {e : Fin 1 → Fin s}
    {x : ULift.{u} (Fin (mapOperation (colourAction.{u + 1} 0 e)).tgt.size) →
      (testScheme (CommAlgCat.of k k) ⟶ X)}
    {r : X.left.presheaf.stalk (ratPointImage (ratPoint (x ⟨e 0⟩)))}
    (hr : IsUniformizerAt (ratPoint (x ⟨e 0⟩)) r)
    (p : Z.toBasedCategory ⥤ᵇ
      ((canonicalFibre hH 𝒜 F (x ⟨e 0⟩)).prod (sliceBase b)).toBasedCategory) (z : Z.obj) :
    (torsorGrassmannian (hopfGroup k H)).obj (Z.p.obj z) :=
  (torsorGrassmannian (hopfGroup k H)).map
    (eqToHom (((p.comp (fiberProductFst _ _)).comp (canonicalLoops hH 𝒜 F hr)).w_obj z))
    (loopTorsorClass k H _ (FramedChain.loop ((canonicalLoops hH 𝒜 F hr).obj (p.obj z).fst) 0))

variable {K₀ : Z.toBasedCategory ⥤ᵇ
    (localFibre hL (ColourOperation.toFactorisation.obj (dropColour.{u} e 0))).toBasedCategory}
  {w₀ : DiscMaps χ hχ (chainFamily W) (K₀.toFunctor ⋙ overColour hL (dropColour.{u} e 0))}
  (hw₀ : ∀ z, IsMapOver (HeckeChain.toBase χ hχ) (actedDrop.{u} e 0) (w₀.app z))
  {K₁ : Z.toBasedCategory ⥤ᵇ
    (localFibre hL (ColourOperation.toFactorisation.obj (dropColour.{u} e 1))).toBasedCategory}
  {w₁ : DiscMaps χ hχ (chainFamily W) (K₁.toFunctor ⋙ overColour hL (dropColour.{u} e 1))}
  (hw₁ : ∀ z, IsMapOver (HeckeChain.toBase χ hχ) (actedDrop.{u} e 1) (w₁.app z))
  {K₂ : Z.toBasedCategory ⥤ᵇ
    (localFibre hL (ColourOperation.toFactorisation.obj (dropColour.{u} e 2))).toBasedCategory}
  {w₂ : DiscMaps χ hχ (chainFamily (W.comp (firstPart e L)))
    (K₂.toFunctor ⋙ overColour hL (dropColour.{u} e 2))}
  (hw₂ : ∀ z, IsMapOver (HeckeChain.toBase χ hχ) (actedDrop.{u} e 2) (w₂.app z))
  (c₁ : ∀ z, hasSpinorChart 𝒜 F (K₁.obj z).1.chain)
  (c₂ : ∀ z, hasSpinorChart 𝒜 F (K₂.obj z).1.chain)

include hw₀ hw₁ hw₂ c₁ c₂ h₀ h₁

/-- **The classes of the bundles of the second step.** -/
theorem exists_secondClasses :
    ∃ hx : ∀ z i, (K₀.obj z).1.chain.points i = constPoint (x ⟨e 0⟩) (K₀.obj z).1.chain.algebra,
      ∀ z, (∀ hn, discClass σ hr w₀ q (hasOneLabel_dropColour e 0) (actsAt_actUpTo e 2) hx z
          (ChainPoint.startNode rfl) hn = pointLoopClass hH 𝒜 F hr p₀ z) ∧
        ∀ hn, discClass σ hr w₀ q (hasOneLabel_dropColour e 0) (actsAt_actUpTo e 2) hx z
          (ChainPoint.endNode rfl) hn = pointLoopClass hH 𝒜 F hr p₁ z := by
  obtain ⟨hx₁, hc₁⟩ := exists_loopClass_eq hH 𝒜 F hG σ hw₁ (joinedStep_comp e) i₁
    (startsTo_joinedStep hH 𝒜 F hG σ i₁ h₁) (hasOneLabel_dropColour e 1) (actsAt_actUpTo e 2)
    (inputsBelow_dropActing e 1) hr
  obtain ⟨hx₂, hc₂⟩ := exists_loopClass_eq hH 𝒜 F hG σ hw₂ (toFirstStep_comp e) i₀
    (startsTo_toFirstStep hH 𝒜 F hG σ i₀ h₀) (hasOneLabel_dropColour e 2) (actsAt_actUpTo e 1)
    (inputsBelow_dropActing e 2) hr
  obtain ⟨B₀, y₀, hy₀⟩ := exists_discMaps hG hL (W.comp (rootedCurveTransport L (firstStep e)))
    (actedFirst e)
  obtain ⟨B₁, y₁, hy₁⟩ := exists_discMaps hG hL W
    (actedDrop e 1 ≫ (KeptOperation.toWhole algebraEmbedding).map (dropToOne e (interval_one 1)))
  obtain ⟨m₁, hm₁, hm₁'⟩ := exists_partMaps (𝟙 (W.comp (rootedCurveTransport L (firstStep e))))
  obtain ⟨m₂, hm₂, hm₂'⟩ := exists_partMaps (W := W.comp (firstPart e L)) (o := toKeptStep e)
    (V := W.comp (rootedCurveTransport L (firstStep e)))
    (BasedCategory.whiskerLeft W (firstPartHom e L))
  have hid (z : Z.obj) : IsMapOver (rootedCurveBase L) (𝟙 (twoSteps.{u} e))
    ((𝟙 (chainFamily W) : chainFamily W ⟶ chainFamily W).app z) := isMapOver_app (𝟙 W) z
  have hone {κ : ColourOperation.{u + 1}} (t : ModuleOperation.toOperation.obj (twoSteps.{u} e) ⟶
      κ.whole) : t = ModuleOperation.toOperation.map (𝟙 (twoSteps.{u} e)) ≫ t := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  have e₀ := (second_comp e interval_zero (interval_one 1)).trans (hone _)
  have hB₁ := constPoint_of_familyMaps hG hw₁ hy₁ (hone _) hid hx₁
  have hB₀ := constPoint_of_familyMaps hG hw₁ hy₀ (firstStep_comp e (interval_one 0)) hm₁' hx₁
  have hx₀ := constPoint_of_familyMaps' hG hw₀ hy₁ e₀ hid (hasOneLabel_dropColour e 0) hB₁
  have c₃ := hasSpinorChart_of_familyMaps hH hG hw₁ hy₁ (hone _) hid (hasOneLabel_oneColour 1) c₁
  have c₄ := hasSpinorChart_of_familyMaps hH hG hw₁ hy₀ (firstStep_comp e (interval_one 0)) hm₁'
    (hasOneLabel_oneColour 0) c₁
  have k₀ := fun c c' hc => discClass_eq hG σ hr (hasOneLabel_dropColour e 0)
    (hasOneLabel_oneColour 1) (actsAt_actUpTo e 2) (actsAt_actUpTo e 2) hx₀ hB₁ hw₀ hy₁ e₀ hid
    (fun z => StartsTo.id (q z)) (c := c) (c' := c') hc
  have k₁ := fun c c' hc => discClass_eq hG σ hr (hasOneLabel_dropColour e 1)
    (hasOneLabel_oneColour 1) (actsAt_actUpTo e 2) (actsAt_actUpTo e 2) hx₁ hB₁ hw₁ hy₁ (hone _) hid
    (fun z => StartsTo.id (q z)) (c := c) (c' := c') hc
  have s₁ (z : Z.obj) : StartsTo (m₁.app z) (q z)
      (q z ≫ (startTransport L (start_firstStep (e := e))).toNatTrans.app (W.obj z)) := by
    rw [hm₁]
    exact (StartsTo.of_transport (start_firstStep (e := e)) (W.obj z) (q z)).comp (StartsTo.id _)
  have k₂ := fun c c' hc => discClass_eq hG σ hr (hasOneLabel_dropColour e 1)
    (hasOneLabel_oneColour 0) (actsAt_actUpTo e 2) (actsAt_keptStep e) hx₁ hB₀ hw₁ hy₀
    (firstStep_comp e (interval_one 0)) hm₁' s₁ (c := c) (c' := c') hc
  have s₂ (z : Z.obj) : StartsTo (m₂.app z) (q z ≫ (partStart L e).toNatTrans.app (W.obj z))
      (q z ≫ (startTransport L (start_firstStep (e := e))).toNatTrans.app (W.obj z)) := by
    rw [hm₂]
    exact startsTo_toKeptStep (W.obj z) (q z)
  have k₃ := fun c c' hc => discClass_eq hG σ hr (hasOneLabel_dropColour e 2)
    (hasOneLabel_oneColour 0) (actsAt_actUpTo e 1) (actsAt_keptStep e) hx₂ hB₀ hw₂ hy₀
    (toKeptStep_comp e interval_two) hm₂' s₂ (c := c) (c' := c') hc
  have hs : Function.Surjective (labelMap (dropOne.{u} e interval_zero)) := fun j =>
    ⟨(0 : Fin 1), Subsingleton.elim (α := Fin 1) _ j⟩
  have hs₁ : Function.Surjective (labelMap (dropOne.{u} e (interval_one 1))) := fun j =>
    ⟨(0 : Fin 1), Subsingleton.elim (α := Fin 1) _ j⟩
  have hs₂ : Function.Surjective (labelMap (dropOne.{u} e interval_two)) := fun j =>
    ⟨(0 : Fin 1), Subsingleton.elim (α := Fin 1) _ j⟩
  let n := (ChainPoint.startNode rfl).lift (dropOne.{u} e (interval_one 1))
  have hmid : n = aroundAll n ∅ :=
    ChainNode.ext (Set.image_univ.trans hs₁.range_eq) (Set.image_empty _) rfl
  refine ⟨hx₀, fun z => ⟨fun hn => ?_, fun hn => ?_⟩⟩
  · exact (k₀ (ChainPoint.startNode rfl) (ChainPoint.startNode rfl) (lift_startNode
      (inputsBelow_dropOne e interval_zero eq_of_interval_zero) hs rfl) z hn
        (hasFrame_of_hasSpinorChart (c₃ z) _)).trans
      ((k₁ n (ChainPoint.startNode rfl) hmid z (hasFrame_of_hasSpinorChart (c₁ z) _) _).symm.trans
        ((k₂ n (ChainPoint.endNode rfl) ((lift_middle e).trans hmid) z _
          (hasFrame_of_hasSpinorChart (c₄ z) _)).trans
            ((k₃ (ChainPoint.endNode rfl) (ChainPoint.endNode rfl) (lift_endNode
              (inputsBelow_dropOne e interval_two eq_of_interval_two) hs₂ rfl) z
                (hasFrame_of_hasSpinorChart (c₂ z) _) _).symm.trans (hc₂ z _))))
  · exact (k₀ (ChainPoint.endNode rfl) (ChainPoint.endNode rfl) (lift_endNode
      (inputsBelow_dropOne e interval_zero eq_of_interval_zero) hs rfl) z hn
        (hasFrame_of_hasSpinorChart (c₃ z) _)).trans
      ((k₁ (ChainPoint.endNode rfl) (ChainPoint.endNode rfl) (lift_last e) z
        (hasFrame_of_hasSpinorChart (c₁ z) _) _).symm.trans (hc₁ z _))

end Second

end SatakeTheory.MainEquivalence
