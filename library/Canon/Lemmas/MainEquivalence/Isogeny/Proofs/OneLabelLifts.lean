import Canon.Lemmas.MainEquivalence.Groups.KeptWeights
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ConstantKernel
import Canon.Lemmas.MainEquivalence.Isogeny.FieldLabels
import Canon.Lemmas.MainEquivalence.Isogeny.KeptPositions
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.WindowSupport
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.FieldSupport

/-!
# Satake crystals of representations that come from another dual group

Let `G₁ → G₂` be an isogeny of connected reductive groups, or the inclusion of a factor of a
product.  The dual groups have a map in the other direction, so a representation of the dual of `G₁`
gives one of the dual of `G₂`.  The Satake crystal of the latter on the Beilinson–Drinfeld
Grassmannian of `G₂` with one label vanishes at the points over fields that do not lift to `G₁`: an
irreducible representation has a highest weight that lifts, the crystal is supported at the
positions below it, and these lift, too.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.2.

## Main results

* `MainEquivalence.vanishesAt_of_mem_pointsOff`: crystals with the windows of a weight that lifts.
* `MainEquivalence.vanishesAt_of_simple`: irreducible representations are enough.
* `MainEquivalence.isZeroAtFields_satake`: the crystals of all representations of the dual of `G₁`.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra LanglandsStatement DerivedGeometry
  InfinityCat SSet Simplicial LanglandsSpectral SatakeTheory SatakeTheory.OpenWindow
  SatakeTheory.LocalHecke
open ClassicalLanglands hiding schemePrestack
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.CrystalPoint (smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  schemePrestack)
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.FactorisationOperation (identity)
open SSet.Truncated (HomotopyCategory)

namespace MainEquivalence

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  zariskiTopologyPoints

section Lifts

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)]
  {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂]
  [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂}
  {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁} (h : KeepsPositions P₁ P₂ φ f) (hH₁ : IsReductive k H₁)
  (hH₂ : IsReductive k H₂)

include h hH₁ hH₂

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hφ : DetTransfer.{u, u + 1} φ) [Algebra.FinitePresentation k H₁]
  [Algebra.FinitePresentation k H₂] {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s} {𝒜 : HalfFormAtlas X} {F : AdjointForm k H₂}
  {σ : MatrixRealisation k H₂} {hσ : IsSelfDual σ}
  {hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H₂ X))}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    HoCrystals (schemePrestack Y.obj)} (hE : ∀ Y, IsCrystalComparison Y (E Y))
  {J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))} {μ : Λ₁ →+ ℤ}
  {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]

include hE in
/-- **Crystals with the windows of a weight that lifts** vanish at the points over algebraically
closed fields that do not. -/
theorem vanishesAt_of_mem_pointsOff (hμ : P₂.IsDominant (μ.comp f))
    (hJ : HasWeightWindows hV hs hH₂ 𝒜 F hL P₂.toBorelTorus hσ E J (μ.comp f))
    {a : (grassmannianGerbe k H₂ X 0).obj} (ha : IsLabelIn V a.obj)
    (e : a.obj.point.chain.algebra ≅ CommAlgCat.of k K)
    (ha' : a ∈ pointsOff (grassmannianMap hφ 0 hH₂)) :
    Tori.VanishesAt J ((LocalHecke.grassmannianChains hL 0).obj a) := by
  obtain ⟨t, ht⟩ := exists_lastSection_of_isAlgClosed e
  obtain ⟨g, hg, -⟩ := exists_openClass_movedBy hV hs ha ht
  have hg' : (torsorGrassmannian (hopfGroup k H₂)).map e.hom (openClass hV hs ha) = _ :=
    (congrArg _ hg).trans (OneLabel.map_loopTorsorClass e.hom g)
  obtain ⟨l, hl, c, d, hcd⟩ := LanglandsTheory.exists_cartan_extension P₂.toBorelTorus K hH₂
    (pointsMap k H₂ (LaurentSeries.mapCoeffAlgHom e.hom.hom) g)
  rw [hcd] at hg'
  by_cases h' : P₂.toBorelTorus.grassmannianPoint l ∈ closure (P₂.toBorelTorus.arcOrbit (μ.comp f))
  · obtain ⟨m, rfl⟩ := h.exists_comp_eq_of_dominanceLE hl
      (P₂.toBorelTorus.dominanceLE_of_grassmannianPoint_mem hH₂ hμ h')
    obtain ⟨g', r, hg''⟩ := h.exists_imagePoint_eq K m c
    obtain ⟨b, hb, ⟨i⟩⟩ := exists_hom_grassmannianMap hφ hH₁ hH₂ hV hs ha e g' (hg'.trans
      ((loopTorsorClass_mul k H₂ (CommAlgCat.of k K) _ d).trans
        ((loopTorsorClass_mul k H₂ (CommAlgCat.of k K) _ r).symm.trans (congrArg _ hg''.symm))))
    exact ((ha' b hb).false i).elim
  · exact vanishesAt_of_position hE hμ hJ ha e h' hg'

end Lifts

section Values

/-- A functor that keeps finite sums is zero on a semisimple object if it is zero on all simple
ones. -/
theorem isZero_obj_of_simple {C D : Type*} [Category* C] [Preadditive C] [Category* D]
    [Preadditive D] (F : C ⥤ D) [PreservesFiniteCoproducts F] {X : C}
    (h : TensorCat.IsSemisimpleObject X) (hF : ∀ S, Simple S → IsZero (F.obj S)) :
    IsZero (F.obj X) := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := h
  have hc := isColimitCofanMkObjOfIsColimit F _ _ hb.isColimit
  refine IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 (hc.hom_ext fun j => ?_)) (F.mapIso e)
  exact (hF _ (hS j.as)).eq_of_src _ _

attribute [local instance] preadditiveCrystals

variable {k H B : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing B] [HopfAlgebra k B]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [InnerFibration (automorphicFamily.proj k H X)] {W : Prestack k}
  {η : classifyingPoints k B ⟶ W.obj}
  {S : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {x : (localFibre hL (identity (heckeColour.{u} 0))).obj}

/-- The value of a Satake functor at a representation vanishes where its kernel does. -/
theorem vanishesAt_of_isKernelUpToLine {V : FDComod.{u, u} k B}
    {J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))}
    (hJ : SatakeTheory.MainEquivalence.IsKernelUpToLine hL η S V J) (hx : Tori.VanishesAt J x)
    {v} (hv : IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v)
    {y : (twistedIndex k H X).Fiber (steps 1)} (hy : y.1 = HomotopyCategory.mk (S.app _ v)) :
    Tori.VanishesAt ((stepCrystals hL).obj y) x := by
  obtain ⟨_, h⟩ := y
  subst hy
  obtain ⟨l, -, hl⟩ := hJ
  rcases hM : (S.app _ v).1 with ⟨c, v₀, hv₀⟩
  obtain rfl : c = LanglandsTheory.colourChain.{u} 0 :=
    ComposableArrows.ext₀ ((congrArg (fun M => M.1.obj 0) hM).symm.trans h)
  exact Tori.VanishesAt.of_sheafClass_eq_mul (K := J.as.as)
    ((SatakeTheory.MainEquivalence.sheafClass_discSheaf hL hv₀ hM h).symm.trans
      ((hl v hv v₀ hv₀ hM).trans (mul_comm _ _))) hx

variable {A : Type u} [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] [CommRing A]
  [HopfAlgebra k A] [ConnectedSpace (PrimeSpectrum A)] [Algebra.FiniteType k B] (φ : A →ₐc[k] B)

/-- **The values of a Satake functor** at the representations that come from a reductive group
vanish at a point when those at the irreducible ones do. -/
theorem vanishesAt_of_simple (hH : IsReductive k H) (hA : IsReductive k A)
    (hη : IsClassifyingStack k B η)
    (hq : IsCoCartesianFibration (automorphicFamily.proj k H X))
    (hS : PreservesValuesAndColimits (representationFamily.proj X W)
      (automorphicFamily.proj k H X) S)
    (hx : ∀ V : FDComod.{u, u} k A, Simple V → ∀ v, IsGivenByRepresentation X η 0
      (PowerRepresentation.ofComodule ((FDComod.corestrict φ.toCoalgHom).obj V)) v →
        ∀ y : (twistedIndex k H X).Fiber (steps 1), y.1 = HomotopyCategory.mk (S.app _ v) →
          Tori.VanishesAt ((stepCrystals hL).obj y) x)
    {V : FDComod.{u, u} k A} {v} (hv : IsGivenByRepresentation X η 0
      (PowerRepresentation.ofComodule ((FDComod.corestrict φ.toCoalgHom).obj V)) v)
    {y : (twistedIndex k H X).Fiber (steps 1)} (hy : y.1 = HomotopyCategory.mk (S.app _ v)) :
    Tori.VanishesAt ((stepCrystals hL).obj y) x := by
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  have hQ := hasTuples_automorphicFamily hH hq
  obtain ⟨R, -, _, -, hR⟩ := SatakeTheory.MainEquivalence.exists_representationLabels X hη
  let G := imageFunctor hq hQ R hS
  have := preservesFiniteCoproducts_imageFunctor hq hQ hS (F := R)
  have : (FDComod.corestrict.{u, u} φ.toCoalgHom).Additive := ⟨rfl⟩
  let hF : (stepCrystals hL).FullyFaithful := .ofFullyFaithful _
  let := Preadditive.ofFullyFaithful hF
  have := hF.additive_ofFullyFaithful
  let P := localFibre hL (identity (heckeColour.{u} 0))
  have := Prestack.quasicategory_qcoh P.deRham
  have := Prestack.quasicategory_qcoh
    (ClassicalPrestack.elementsPrestack P (coyoneda.obj (.op x))).deRham
  let D := LanglandsTheory.hoPullback (ClassicalPrestack.elementsProj P (coyoneda.obj (.op x)))
  have : PreservesFiniteCoproducts (stepCrystals hL ⋙ D) := ⟨fun n => inferInstance⟩
  have : PreservesFiniteCoproducts (FDComod.corestrict.{u, u} φ.toCoalgHom) :=
    ⟨fun n => inferInstance⟩
  have : PreservesFiniteCoproducts (FDComod.corestrict.{u, u} φ.toCoalgHom ⋙ G.toFiber ⋙
    stepCrystals hL ⋙ D) := ⟨fun n => inferInstance⟩
  have key : Tori.VanishesAt ((stepCrystals hL).obj
      (G.toFiber.obj ((FDComod.corestrict φ.toCoalgHom).obj V))) x := by
    refine isZero_obj_of_simple (FDComod.corestrict.{u, u} φ.toCoalgHom ⋙ G.toFiber ⋙
      stepCrystals hL ⋙ D) (hA.isSemisimple_comod.isSemisimpleObject V) fun U hU => ?_
    obtain ⟨w, hw, hw'⟩ := hR ((FDComod.corestrict φ.toCoalgHom).obj U)
    exact hx U hU w hw' _ (congrArg (mapHo S).obj hw)
  obtain ⟨w, hw, hw'⟩ := hR ((FDComod.corestrict φ.toCoalgHom).obj V)
  obtain ⟨a, ha⟩ := exists_iso_of_isGivenByRepresentation hη hv hw'
  let b := (mapHo S).mapIso a
  have hb : (twistedIndex k H X).IsHomLift (𝟙 (steps 1)) b.hom :=
    LanglandsTheory.Hecke.isHomLift_map ((mapHomotopyCategory_comp_indexFunctor _ _).trans
      (congrArg indexFunctor hS.choose)) ha
  have hb' := IsHomLift.lift_id_inv (twistedIndex k H X) (steps 1) b
  have hz := IsHomLift.codomain_eq (twistedIndex k H X) (𝟙 (steps 1)) b.hom
  obtain ⟨_, h⟩ := y
  subst hy
  let y : (twistedIndex k H X).Fiber (steps 1) := ⟨HomotopyCategory.mk (S.app _ v), h⟩
  let z : (twistedIndex k H X).Fiber (steps 1) := ⟨HomotopyCategory.mk (S.app _ w), hz⟩
  let c : y ≅ z :=
    ⟨⟨b.hom, hb⟩, ⟨b.inv, hb'⟩, Subtype.ext b.hom_inv_id, Subtype.ext b.inv_hom_id⟩
  have e : G.toFiber.obj ((FDComod.corestrict φ.toCoalgHom).obj V) = z :=
    Subtype.ext (congrArg (mapHo S).obj hw)
  rw [e] at key
  exact key.of_iso (D.mapIso ((stepCrystals hL).mapIso c))

end Values

section Satake

variable {k H₁ H₂ Hd₁ Hd₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)] [CommRing Hd₁]
  [HopfAlgebra k Hd₁] [ConnectedSpace (PrimeSpectrum Hd₁)] [CommRing Hd₂] [HopfAlgebra k Hd₂]
  [Algebra.FiniteType k Hd₂] [ConnectedSpace (PrimeSpectrum Hd₂)] {Λ₁ Λ₂ : Type u}
  [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂] [Module.Free ℤ Λ₂]
  [Module.Finite ℤ Λ₂] {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂}
  {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}
  {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁} {φd : Hd₁ →ₐc[k] Hd₂} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {BG₂ : Prestack k} {η₂ : classifyingPoints k Hd₂ ⟶ BG₂.obj}
  (hφ : DetTransfer.{u, u + 1} φ)

/-- **The Satake crystals of the representations that come from the dual** of the first group vanish
at the points of the Grassmannian that do not lift. -/
theorem isZeroAtFields_satake {S : representationFamily X BG₂ ⟶
      (automorphicFamily k H₂ X : SSet.{u + 1})} (h : KeepsPositions P₁ P₂ φ f)
    (hd : KeepsHighestWeights Pd₂ Pd₁ φd f.toIntLinearMap.dualMap.toAddMonoidHom)
    (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂) (hHd₁ : IsReductive k Hd₁)
    (hHd₂ : IsReductive k Hd₂) (hdual₂ : P₂.IsDual Pd₂) (hη₂ : IsClassifyingStack k Hd₂ η₂)
    (hS : IsSatakeMap P₂.toBorelTorus Pd₂.toBorelTorus η₂ S) {V : FDComod.{u, u} k Hd₁}
    {F : (representationFamily X BG₂ : SSet.{u + 1}) _⦋0⦌}
    (hF : IsGivenByRepresentation X η₂ 0 (PowerRepresentation.ofComodule
      ((FDComod.corestrict φd.toCoalgHom).obj V)) F) (hM) :
    IsZeroAtFields (pointsOff (grassmannianMap hφ 0 hH₂)) (grassmannianRestriction (n := 0)
      ((S ≫ (automorphicFamily k H₂ X).ι).app _ F) hM) := by
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH₂
  have := hq.1
  have hA : IsCoCartesianFibration (automorphicFamily.proj k H₂ X) :=
    isCoCartesianFibration_fullSubfamily hq (isPushforwardClosed_isHalfTwisted hH₂)
  have := hA.1
  have hL := (LanglandsTheory.leftFibrations_chains (X := X) hH₂).1
  have : Algebra.Smooth k H₁ := hH₁.1
  have : Algebra.Smooth k H₂ := hH₂.1
  have (Y : (smoothSeparatedFiniteType k).FullSubcategory) :
    HasDerivedCategory.{u + 1} (DModule Y.obj) := HasDerivedCategory.standard _
  obtain ⟨θ⟩ := nonempty_canonicalSquareRoot X
  obtain ⟨𝒜⟩ := nonempty_halfFormAtlas θ
  obtain ⟨F₀⟩ := nonempty_adjointForm hH₂
  obtain ⟨E, hE, hloc, hpull, hEc, hE₀, hext, -⟩ := exists_monoidal_isCrystalComparison.{u + 1} k
  obtain ⟨σ, hσ, J, hJ, hJS⟩ := SatakeTheory.MainEquivalence.exists_constantKernel hH₂ 𝒜 F₀ hL hHd₂
    hE hloc hpull hEc hE₀ hext hdual₂ hη₂
  intro a ha hK₀
  obtain ⟨K, _, _, _, b, ⟨m⟩, ⟨e⟩⟩ := exists_extension_isAlgClosed hK₀
  have hb : IsField ((grassmannianGerbe k H₂ X 0).p.obj b) :=
    (CommAlgCat.algEquivOfIso e).toMulEquiv.isField (Field.toIsField K)
  refine ⟨b, hb, ⟨m⟩, (OneLabel.mem_zeroCrystals_iff (M := hoObj _)).2
    (vanishesAt_iff_zeroOver.1 ?_)⟩
  obtain ⟨U, s, hU, hs, hbU⟩ := exists_isLabelIn (A := b.obj) hb
  have hb' : b ∈ pointsOff (grassmannianMap hφ 0 hH₂) :=
    fun c hc => ⟨fun g => (ha c hc).false (m ≫ g)⟩
  have hy : (twistedIndex k H₂ X).obj (HomotopyCategory.mk (S.app _ F)) = steps 1 :=
    congrArg (fun c => c.obj 0) hM
  obtain ⟨i⟩ := nonempty_grassmannianRestriction_iso_stepCrystals hL (M := S.app _ F) hM hy
  refine IsZero.of_iso ?_ ((Prestack.sheafPullback _).mapIso i)
  refine (Tori.vanishesAt_obj_iff (grassmannianChains hL 0) b).2 ?_
  refine vanishesAt_of_simple hL φd hH₂ hHd₁ hη₂ hA hS.1 (fun V' hV' v hv y hy => ?_) hF
    (y := ⟨_, hy⟩) rfl
  obtain ⟨μ, hμ, -⟩ :=
    ((representationsOfReductiveGroups_proved k Hd₁ _ hHd₁ Pd₁.toBorelTorus).2.1 V' hV').2.1
  obtain ⟨hV₂, hμ₂⟩ := hd hV' hμ
  refine vanishesAt_of_isKernelUpToLine hL (hJS S hS _ hV₂) ?_ hv hy
  exact vanishesAt_of_mem_pointsOff h hH₁ hH₂ hφ hE (μ := μ.toAddMonoidHom)
    (isDominant_of_isHighestWeight hH₂ hHd₂ hdual₂ hμ₂) (hJ hV₂ hμ₂ hU hs) hbU e hb'

end Satake

end MainEquivalence

end
