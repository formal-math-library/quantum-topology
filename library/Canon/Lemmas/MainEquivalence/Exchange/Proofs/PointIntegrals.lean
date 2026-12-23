import Canon.Lemmas.MainEquivalence.Exchange.Proofs.ColourIntegrals
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.ActionLaws
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ExchangedIntegrals
import Canon.Lemmas.SatakeTheory.HeckeUnit.Proofs.UnitColourProved

/-!
# Hecke functors at a point commute with integrals over the curve

The action of a sheaf at a point of the curve is the integral over the curve of the action along the
curve, multiplied with the skyscraper crystal at the point.  Two integrals of colours commute.  So
the action at a point takes the integrals of a half-twisted crystal to those of its value.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4 and 1.6.

## Main results

* `SatakeTheory.MainEquivalence.exists_skyscraperIntegral`: integrals with a skyscraper crystal.
* `SatakeTheory.MainEquivalence.IsColourIntegral.pointAction`: values at a point.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory CartesianMonoidalCategory
  ClassicalLanglands DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators
  LanglandsTheory LanglandsSpectral LanglandsSpectral.RankOne LanglandsStatement
  SatakeTheory.CoarseFunctor SSet
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

/-- **Universal arrows on full subcategories**: let a functor `τ` on `E` factor through the right
adjoint `j` of a full embedding `l`, up to full subcategories.  If `j` is a retraction of `w`, then
the values of `τ` have universal arrows to the restriction of `w`. -/
theorem CategoryTheory.Functor.exists_isUniversalArrowTo_of_factor {D E D₁ E₁ : Type*}
    [Category* D] [Category* E] [Category* D₁] [Category* E₁] {J : D ⥤ D₁} {J' : E ⥤ E₁} [J.Full]
    [J.Faithful] [J'.Full] [J'.Faithful] {p : D ⥤ E} {i : E ⥤ D} {τ : E ⥤ E} {w l : D₁ ⥤ E₁}
    {j : E₁ ⥤ D₁} {T : E₁ ⥤ E₁} (adj : l ⊣ j) (hp : p ⋙ J' ≅ J ⋙ w) (hi : i ⋙ J ≅ J' ⋙ j)
    (hτ : τ ⋙ J' ≅ J' ⋙ T) (hw : w ⋙ j ≅ 𝟭 _) (hj : j ⋙ l ≅ T) (K : E) :
    ∃ ζ : τ.obj K ⟶ p.obj (i.obj K), p.IsUniversalArrowTo ζ := by
  let e (Z : D) : (i.obj K ⟶ Z) ≃ (τ.obj K ⟶ p.obj Z) :=
    (Functor.FullyFaithful.ofFullyFaithful J).homEquiv.trans <|
      (((hi.app K).homCongr (hw.symm.app (J.obj Z))).trans (adj.homEquiv _ _).symm).trans <|
        ((hj.app (J'.obj K) ≪≫ hτ.symm.app K).homCongr (hp.symm.app Z)).trans
          (Functor.FullyFaithful.ofFullyFaithful J').homEquiv.symm
  refine ⟨e _ (𝟙 _), fun Z => (congrArg Function.Bijective (funext fun f => ?_)).mpr
    (e Z).bijective⟩
  refine J'.map_injective ?_
  have h₁ : J'.map (p.map f) ≫ hp.hom.app Z = hp.hom.app _ ≫ w.map (J.map f) := hp.hom.naturality f
  have h₂ : J.map f ≫ hw.inv.app (J.obj Z) = hw.inv.app _ ≫ j.map (w.map (J.map f)) :=
    hw.inv.naturality (J.map f)
  have h₃ : l.map (J.map f) ≫ l.map (hw.inv.app (J.obj Z)) ≫ adj.counit.app _ =
      l.map (hw.inv.app _) ≫ adj.counit.app _ ≫ w.map (J.map f) := by
    rw [← l.map_comp_assoc, h₂, l.map_comp_assoc]
    exact congrArg _ (adj.counit_naturality _)
  refine (cancel_mono (hp.hom.app Z)).1 ?_
  simp [e, Iso.homCongr, Adjunction.homEquiv_counit, h₁, h₃]

namespace SatakeTheory.MainEquivalence

section Skyscraper

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] {ι : Type u} [Finite ι] {B : ClassicalPrestack k} (L : StackLine B)
  {x : ι → (testScheme (CommAlgCat.of k k) ⟶ X)} {z : point k ⟶ tuplesDeRham X ι}
  (hz : deRhamMap (withConstant x (squareRootGerbe L)) ≫ Tori.tuplePart (squareRootGerbe L) ι =
    toPoint _ ≫ z) {T₀} (hT₀ : (qcohMonoidal hm
      ((squareRootGerbe L).prod (pointsStack X ι)).deRham).IsTensorProduct T₀)

include hz hT₀ in
/-- **Integrals with the skyscraper crystal** `N` at a tuple of points are restrictions to the
tuple. -/
theorem exists_skyscraperIntegral : ∃ N : (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) _⦋0⦌,
    ∀ e : (halfTwistedProd L (pointsStack X ι) : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X ι),
      e ≫ (halfTwistedProd L _).ι = lift (halfTwistedProd L _).ι (SSet.const
        ((underlyingPullback (Tori.tuplePart (squareRootGerbe L) ι)).app _ N)) ≫ T₀ →
      ∀ K, ∃ ζ : (StableHomotopy.map (isStableCategory_halfTwistedProd L _)
          (isStableCategory_halfTwistedProd L _) e).obj K ⟶
        (hoHalfTwistedFst L _).obj ((StableHomotopy.map (isStableCategory_halfTwistedProd L _)
          (isStableCategory_halfTwisted L) (atConstant L x)).obj K),
        (hoHalfTwistedFst L _).IsUniversalArrowTo ζ := by
  have : InnerFibration (moduleFamilyProj k) := hm.1.1
  have := quasicategory_moduleFamily k
  obtain ⟨N, θ, hθ⟩ := exists_universalSheaf (hm := hm)
    (isUniversallyLeftAdjointable_toTuples X z) (𝟙_ _)
  refine ⟨N, fun e he K => ?_⟩
  let G := squareRootGerbe L
  let j := deRhamMap (withConstant x G)
  let w := Tori.bundlePart X G ι
  have hj : j ≫ w = 𝟙 _ :=
    LanglandsTheory.deRhamMap_comp_eq (withConstant x _) (ClassicalPrestack.fiberProductFst _ _)
  obtain ⟨l, adj, _, _, ⟨c⟩⟩ := exists_pointImages (Tori.isIso_lift_bundlePart X G ι) hj hz
    (isUniversallyLeftAdjointable_toTuples X z) (leftFibrations_toTuples X z) hθ
  obtain ⟨i₀, -, -⟩ := exists_colourPullback_id hj
  obtain ⟨i⟩ := nonempty_tensorCrystal_iso hT₀ he
  have hU (Y : Prestack k) : (hoToColours hm Y).IsEquivalence :=
    isEquivalence_underlyingToColours (qcohMonoidal hm Y)
  have := quasicategory_qcoh G.deRham
  have := quasicategory_qcoh (G.prod (pointsStack X ι)).deRham
  let J : HoHalfTwisted L ⥤ hoFunctor.obj (QCoh G.deRham : SSet.{u + 1}) :=
    (hoFunctor.map (halfTwisted L).ι).toFunctor
  let J' : HoHalfTwistedProd L (pointsStack X ι) ⥤
      hoFunctor.obj (QCoh (G.prod (pointsStack X ι)).deRham : SSet.{u + 1}) :=
    (hoFunctor.map (halfTwistedProd L (pointsStack X ι)).ι).toFunctor
  obtain ⟨_, _⟩ : J.Full ∧ J.Faithful := OneLabel.full_faithful_fullSubcomplex_ι _
  obtain ⟨_, _⟩ : J'.Full ∧ J'.Faithful := OneLabel.full_faithful_fullSubcomplex_ι _
  let s : hoHalfTwistedFst L _ ⋙ J' ≅ J ⋙ LanglandsSpectral.hoPullback w :=
    eqToIso (congrArg Cat.Hom.toFunctor ((hoFunctor.map_comp _ _).symm.trans
      ((congrArg hoFunctor.map (halfTwistedFst_ι L _)).trans (hoFunctor.map_comp _ _))))
  let s' : StableHomotopy.map (isStableCategory_halfTwistedProd L _)
      (isStableCategory_halfTwisted L) (atConstant L x) ⋙ J ≅ J' ⋙ LanglandsSpectral.hoPullback j :=
    eqToIso (congrArg Cat.Hom.toFunctor ((hoFunctor.map_comp _ _).symm.trans
      ((congrArg hoFunctor.map (negatedPullback_ι _ _)).trans (hoFunctor.map_comp _ _))))
  exact Functor.exists_isUniversalArrowTo_of_factor (J := J ⋙ hoToColours hm _)
    (J' := J' ⋙ hoToColours hm _) adj
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight s (hoToColours hm _) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft J (Tori.hoToColoursSquare hm w) ≪≫
        (Functor.associator _ _ _).symm)
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight s' (hoToColours hm _) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft J' (Tori.hoToColoursSquare hm j) ≪≫
        (Functor.associator _ _ _).symm)
    i i₀ (c ≪≫ BraidedCategory.tensorLeftIsoTensorRight _) K

end Skyscraper

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] (hHd : HopfAlgebra.IsReductive k Hd)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : IsSatakeMap P Pd η S} {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {a : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  (ha : IsColourValue hS.1 hG a) (x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X))
  (O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌)

include hH ha in
/-- **The action at a point is an integral over the curve**, of the action along the curve times a
skyscraper crystal. -/
theorem exists_pointIntegral :
    ∃ O' : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌, ∀ F,
      ∃ ζ : ((StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
          (isStableCategory_halfTwistedProd L _) a).obj (hoObj O')).obj F ⟶
        (hoHalfTwistedFst L _).obj ((hoActionAtPoint a x O).obj F),
        (hoHalfTwistedFst L _).IsUniversalArrowTo ζ := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  obtain ⟨T₀, hT₀⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hm ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).deRham)
  obtain ⟨z, hz⟩ := exists_point_withConstant x
  obtain ⟨N, hN⟩ := exists_skyscraperIntegral L (hz _) hT₀
  obtain ⟨e, he⟩ := exists_tensorCrystal L hT₀ N
  obtain ⟨O', h⟩ := exists_sheafClass_eq
    (pullbackClass (spreadProj X BG _) (sheafClass N) * sheafClass O)
  obtain ⟨b, hb⟩ := exists_isSheafAction hS.1 hG hL hA O
  obtain ⟨i₁⟩ := ha.nonempty_iso_action_tensor hH hS.2.1 hT₀ he h hb
  obtain ⟨i₂⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} 0)))
    (ha.areNaturallyEquivalent_action hL hA hb)
  refine ⟨O', fun F => ?_⟩
  obtain ⟨ζ, hζ⟩ := hN e he ((hoHalfTwistedFst L _ ⋙
    StableHomotopy.map _ (isStableCategory_halfTwistedProd L _) b).obj F)
  let j : (StableHomotopy.map (isStableCategory_halfTwistedProd L _)
      (isStableCategory_halfTwisted L) (atConstant L x)).obj ((hoHalfTwistedFst L _ ⋙
        StableHomotopy.map _ (isStableCategory_halfTwistedProd L _) b).obj F) ≅
      (hoActionAtPoint a x O).obj F := (StableHomotopy.map (isStableCategory_halfTwistedProd L _)
      (isStableCategory_halfTwisted L) (atConstant L x)).mapIso
    ((i₂ ≪≫ eqToIso (StableHomotopy.map_comp (hD := isStableCategory_halfTwistedProd L _) _
      b)).symm.app F) ≪≫ (eqToIso (StableHomotopy.map_comp
        (hD := isStableCategory_halfTwistedProd L _) (lift (SSet.const O) (𝟙 _) ≫ a)
          (atConstant L x))).symm.app F
  exact ⟨i₁.hom.app F ≫ ζ ≫ (hoHalfTwistedFst L _).map j.hom,
    (Functor.IsUniversalArrowTo.precomp_iff _ _).2
      ((Functor.IsUniversalArrowTo.postcomp_iff _ _).2 hζ)⟩

include hH hHd hη ha in
/-- **Hecke functors at a point commute with integrals over the curve.** -/
theorem IsColourIntegral.pointAction {T T' : HoHalfTwisted L} (h : IsColourIntegral η a T T') :
    IsColourIntegral η a ((hoActionAtPoint a x O).obj T) ((hoActionAtPoint a x O).obj T') := by
  have : Algebra.Smooth k Hd := hHd.1
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hU := isUnitalAt_satakeFamily_of_actsAsProjection hχ hG hL hA hS.1
    (fun n v hv => exists_equiv_unitColour_of_trivial hη n v hv)
    (HeckeUnit.actsAsProjection_satakeFamily_unitColour_of_isSatakeMap hH hS hχ hG hL hA)
  obtain ⟨V, N, C, ζ, hC, hζ⟩ := h
  obtain ⟨I, ε, -, hε⟩ := exists_colourIntegral hH ha
  obtain ⟨O', hO'⟩ := exists_pointIntegral (hS := hS) hH ha x O
  let J := (StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
    (isStableCategory_halfTwisted L) I).obj
  obtain ⟨w⟩ := ha.nonempty_iso_integral_comp hH hS.2.1 hU hε ha (hε (hoObj O'))
  have u {M} {N N' : HoHalfTwisted L} {θ : M ⟶ (hoHalfTwistedFst L _).obj N}
      {θ' : M ⟶ (hoHalfTwistedFst L (pointsStack X (Labels.{u} 0))).obj N'}
      (hθ : (hoHalfTwistedFst L _).IsUniversalArrowTo θ)
      (hθ' : (hoHalfTwistedFst L _).IsUniversalArrowTo θ') : Nonempty (N ≅ N') :=
    LanglandsTheory.nonempty_iso_of_universalArrows hθ hθ'
  obtain ⟨i₁⟩ := u (hε (hoObj C) T) hζ
  obtain ⟨i₂⟩ := u (hε (hoObj O') T) (hO' T).choose_spec
  obtain ⟨i₃⟩ := u (hε (hoObj O') T') (hO' T').choose_spec
  obtain ⟨i₄⟩ : Nonempty ((J (hoObj O')).obj ((J (hoObj C)).obj T) ≅
      (J (hoObj C)).obj ((J (hoObj O')).obj T)) := ⟨(w.app (hoObj C)).app T⟩
  obtain ⟨i⟩ : Nonempty ((J (hoObj C)).obj ((hoActionAtPoint a x O).obj T) ≅
      (hoActionAtPoint a x O).obj T') :=
    ⟨(J (hoObj C)).mapIso i₂.symm ≪≫ i₄.symm ≪≫ (J (hoObj O')).mapIso i₁ ≪≫ i₃⟩
  exact ⟨V, N, C, _, hC, (Functor.IsUniversalArrowTo.postcomp_iff i.hom _).2
    (hε (hoObj C) ((hoActionAtPoint a x O).obj T))⟩

end SatakeTheory.MainEquivalence

end
