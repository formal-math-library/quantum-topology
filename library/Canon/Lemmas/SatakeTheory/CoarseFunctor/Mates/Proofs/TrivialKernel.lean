import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.ActedBijective
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.SupportedProducts
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.UniversalElements
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ProductArrow
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.StartCentre

/-!
# Colours with a trivial kernel

Let the D-module of a colour on the chains of its action vanish off the trivial modifications and be
the structure sheaf there.  Then the colour acts trivially on crystals on bundles with a root and
points.

## Main results

* `SatakeTheory.CoarseFunctor.isIso_map_of_isUniversalArrowTo`: universal arrows become isomorphisms.
* `SatakeTheory.CoarseFunctor.sheafClass_eq_of_hasProductArrow`: the colour acts trivially.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite MonoidalCategory ClassicalLanglands SSet
  InfinityCat LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke DerivedGeometry
  SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (sheafPullback sheafPullback_comp qcohHo pullbackClass sheafClass)

namespace SatakeTheory.CoarseFunctor

section Arrows

variable {C D B : Type*} [Category* C] [Category* D] [Category* B] {G : D ⥤ C} {M : C} {N : D}
  {η : M ⟶ G.obj N}

/-- A universal arrow to an equivalence is an isomorphism. -/
theorem isIso_of_isUniversalArrowTo_of_isEquivalence [G.IsEquivalence]
    (hη : G.IsUniversalArrowTo η) : IsIso η := by
  let i := G.objObjPreimageIso M
  let a := G.preimage (i.hom ≫ η)
  obtain ⟨b, hb : η ≫ G.map b = i.inv⟩ := (hη _).2 i.inv
  have ha : G.map a = i.hom ≫ η := G.map_preimage _
  have h₁ : a ≫ b = 𝟙 _ := G.map_injective (by simp [ha, hb])
  have h₂ : b ≫ a = 𝟙 _ := (hη N).1 (by simp [ha, reassoc_of% hb])
  have : IsIso a := ⟨b, h₁, h₂⟩
  have e : η = i.inv ≫ G.map a := by simp [ha]
  rw [e]
  infer_instance

/-- A functor that is bijective on the maps out of the source of a universal arrow carries it to an
isomorphism, if its composite with the other functor is an equivalence. -/
theorem isIso_map_of_isUniversalArrowTo (F : C ⥤ B) [(G ⋙ F).IsEquivalence]
    (hη : G.IsUniversalArrowTo η)
    (hF : ∀ W, Function.Bijective (F.map : (M ⟶ G.obj W) → (F.obj M ⟶ F.obj (G.obj W)))) :
    IsIso (F.map η) := by
  refine isIso_of_isUniversalArrowTo_of_isEquivalence (G := G ⋙ F) (N := N) fun W => ?_
  have e : (fun φ : N ⟶ W => F.map η ≫ (G ⋙ F).map φ) = F.map ∘ fun φ => η ≫ G.map φ :=
    funext fun φ => (F.map_comp _ _).symm
  exact e ▸ (hF W).comp (hη W)

end Arrows

section Roots

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {ρ : ModuleOperation.{u + 1}}

/-- The change of sign at the start keeps the root at a later cut and the points. -/
theorem cutTuple_map_startCentre (a : (rootedCurveFibre L ρ).obj) {D : GlobalCut ρ}
    (hD : D.1.inputs ≠ ∅) : (cutTuple L D).map ((startCentre L ρ).1.app a) = 𝟙 _ :=
  ClassicalPrestack.FiberProductPoint.Hom.ext (rootHom_startCentre_of_nonempty a hD)
    (((forgetCurveRoots L ρ).comp (tupleFunctor X (hopfGroup k H) ρ)).map_id a)

end Roots

section Kernel

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) (n : ℕ) {s : ℕ}
  (e : Fin (n + 1) → Fin s)

/-- **A colour with a trivial kernel acts trivially**: if its D-module vanishes off the trivial
modifications and is the structure sheaf there, then the value of its action on a crystal is that
crystal. -/
theorem sheafClass_eq_of_hasProductArrow (hH : HopfAlgebra.IsReductive k H)
    {K : (Prestack.QCoh (rootedCurveFibre L (mapOperation
      (colourAction.{u + 1} n e))).deRham : SSet.{u + 1}) _⦋0⦌}
    {M N : (Prestack.QCoh (rootedTuples L s).deRham : SSet.{u + 1}) _⦋0⦌}
    (h₁ : pullbackClass (deRhamMap (colouredSection L n e)) (sheafClass K) = 1)
    (h₀ : OneLabel.ZeroOver {c | (heckeInclusion χ hχ hG n e).obj c ∈
      Kashiwara.avoiding _ (trivialLocus χ hχ n hG)}
        (hoObj ((Prestack.underlyingPullback (deRhamMap
          (rootedCurveTransport L (toColourAction n e)))).app _ K)))
    (h : HasProductArrow (startCentre L _) (cutTuple L (GlobalCut.start _)) (cutTuple L (finish _))
      K M N) : sheafClass M = sheafClass N := by
  have := Prestack.quasicategory_qcoh (rootedCurveFibre L (actedModule.{u} n e)).deRham
  have := Prestack.quasicategory_qcoh
    (rootedCurveFibre L (mapOperation (colourAction.{u + 1} n e))).deRham
  have := Prestack.quasicategory_qcoh (rootedTuples L s).deRham
  have := Prestack.quasicategory_qcoh (rootedTuples L
    (mapOperation (colourAction.{u + 1} n e)).tgt.size).deRham
  have := Prestack.quasicategory_qcoh (droppedPairs L n e).deRham
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  obtain ⟨P, η, hη, hP, hc⟩ := h
  let q := rootedCurveTransport L (toColourAction n e)
  let T := cutTuple L (finish (mapOperation (colourAction.{u + 1} n e)))
  have hq : (sheafPullback (deRhamMap q)).IsEquivalence :=
    isEquivalence_hoFunctor_map (ClassicalPrestack.isEquivalence_pullback_deRhamMap q fun R _ =>
      (isPointEquivalence_toColourAction L n e).isEquivalence_fibre R)
  have hE : (sheafPullback (deRhamMap (pairEnds L n e))).IsEquivalence :=
    isEquivalence_hoFunctor_map (ClassicalPrestack.isEquivalence_pullback_deRhamMap _ fun R _ =>
      (isPointEquivalence_pairEnds L n e).isEquivalence_fibre R)
  obtain ⟨α⟩ := nonempty_colouredSection_ends L n e (D := finish _)
    ((finish_eq_lift (toColourAction n e) fun _ => rfl).symm.trans
      (finish_eq_lift (toHeckeMap n e) fun _ => rfl))
  obtain ⟨β⟩ := nonempty_colouredSection_ends L n e (D := GlobalCut.start _)
    ((start_eq_lift (toColourAction n e) fun _ => rfl).symm.trans
      (start_eq_lift (toHeckeMap n e) fun _ => rfl))
  have hf : (finish (mapOperation (colourAction.{u + 1} n e))).1.inputs ≠ ∅ := by
    obtain ⟨a, ha, -⟩ := (isStep_colourAction.{u} e).exists_actingInputs
    exact ha.trans_ne (Set.singleton_ne_empty a)
  -- the arrow is an isomorphism on the trivial modifications
  have hi : IsIso ((sheafPullback (deRhamMap (colouredSection L n e))).map η) := by
    have hE' : (sheafPullback (deRhamMap T) ⋙
        sheafPullback (deRhamMap (colouredSection L n e))).IsEquivalence := by
      obtain ⟨i⟩ := (areNaturallyEquivalent_underlyingPullback_deRhamMap α).nonempty_iso_hoFunctor
      have i' : sheafPullback (deRhamMap T) ⋙ sheafPullback (deRhamMap (colouredSection L n e)) ≅
          sheafPullback (deRhamMap (pairEnds L n e)) :=
        eqToIso ((sheafPullback_comp _ _).symm.trans (congrArg sheafPullback
          (Hecke.deRhamMap_comp (colouredSection L n e) T).symm)) ≪≫ i
      exact @Functor.isEquivalence_of_iso _ _ _ _ _ _ i'.symm hE
    refine isIso_map_of_isUniversalArrowTo (sheafPullback (deRhamMap (colouredSection L n e))) hη
      fun W => bijective_map_of_eq (F' := sheafPullback (deRhamMap q) ⋙
        sheafPullback (deRhamMap (actedSection L n e))) ((congrArg sheafPullback
          (Hecke.deRhamMap_comp (actedSection L n e) q)).trans (sheafPullback_comp _ _)) ?_
    refine Function.Bijective.comp (g := (sheafPullback (deRhamMap (actedSection L n e))).map)
      (f := (sheafPullback (deRhamMap q)).map) ?_ ((Functor.FullyFaithful.ofFullyFaithful
        (sheafPullback (deRhamMap q))).map_bijective _ _)
    refine bijective_map_sheafPullback_actedSection χ hχ hG n e hH ?_ ?_ ?_
    · have hc' : sheafClass ((Prestack.underlyingPullback (deRhamMap q)).app _ P) =
          sheafClass ((Prestack.underlyingPullback (deRhamMap q)).app _ K) *
            pullbackClass (deRhamMap q) (pullbackClass (deRhamMap (cutTuple L
              (GlobalCut.start _))) (sheafClass M)) := by
        rw [← Prestack.pullbackClass_sheafClass, hc, map_mul, Prestack.pullbackClass_sheafClass]
      exact zeroOver_of_sheafClass_eq_mul (O := {c | (heckeInclusion χ hχ hG n e).obj c ∈
        Kashiwara.avoiding _ (trivialLocus χ hχ n hG)}) (fun g ha =>
          OneLabel.mem_avoiding_of_hom ((heckeInclusion χ hχ hG n e).map g) ha) hc' h₀
    · refine (sheafPullback_map_hoCentre_app q _ _ (rootedCurveTransport_map_startCentre L
        (toColourAction n e) (lift_toColourAction n e)) _).symm.trans ?_
      rw [hP]
      exact (sheafPullback (deRhamMap q)).map_id _
    · refine (sheafPullback_map_hoCentre_app q _ _ (rootedCurveTransport_map_startCentre L
        (toColourAction n e) (lift_toColourAction n e)) _).symm.trans ?_
      have hT := sheafPullback_map_hoCentre_app T (startCentre L _) 1
        (fun a => cutTuple_map_startCentre a hf) W
      rw [← hT, map_one]
      exact (congrArg (sheafPullback (deRhamMap q)).map
        ((sheafPullback (deRhamMap T)).map_id W)).trans ((sheafPullback (deRhamMap q)).map_id _)
  -- so the classes agree there
  have key : pullbackClass (deRhamMap (pairEnds L n e)) (sheafClass M) =
      pullbackClass (deRhamMap (pairEnds L n e)) (sheafClass N) := by
    have h := pullbackClass_eq_of_isIso hi
    rw [hc, map_mul, h₁, one_mul, ← pullbackClass_deRhamMap_comp,
      ← pullbackClass_deRhamMap_comp] at h
    exact (DFunLike.congr_fun (pullbackClass_eq_of_natTrans β) _).symm.trans
      (h.trans (DFunLike.congr_fun (pullbackClass_eq_of_natTrans α) _))
  obtain ⟨i⟩ := pullbackClass_eq_iff_nonempty_iso.1 key
  exact Prestack.sheafClass_eq_iff.2 ⟨(sheafPullback (deRhamMap (pairEnds L n e))).preimageIso i⟩

end Kernel

end SatakeTheory.CoarseFunctor

end
