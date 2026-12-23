import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.FaithfulRepresentation
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.DeRhamPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PoleVectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Bounds.Proofs.CrystalBounds
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.GapCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.BoundedSystems
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CoordinateLifts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.KilledSystems
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.MonoidalComparison

/-!
# Half-twisted crystals and the stack of local systems

Let `x` be a point of a smooth projective curve.  A compact half-twisted crystal on the stack of
bundles makes a sheaf over the Ran space of every half-twisted crystal.  The restriction of this
sheaf to bundles with a frame at `x` has bounds for the coefficients of a representation at `x`, and
there are no maps to it from the crystal of the gaps of the curve.  So its sections over frames come
from a sheaf on the stack of local systems of the dual group.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.exists_moduleBounds`: the bounds, for the crystals of D-modules.
* `SatakeTheory.CoarseFunctor.exists_systems`: the sheaves on the stack of local systems.
-/

universe w u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory BraidRep
  InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory
  HopfAlgebra DerivedGeometry.Prestack SatakeTheory.Tori SatakeTheory.ModuleFibre
  LanglandsSpectral.RankOne
open LanglandsTheory.RanTuples (Labels)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open DerivedCategory (singleFunctor)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours linearColours quasicategory_dgAlgebra uniqueLabels

/-- What follows from isomorphisms of the values of a composite functor along an arrow follows from
isomorphisms of the values of its parts. -/
theorem of_comp_isos {J A B C D : Type*} [Category* J] [Category* A] [Category* B] [Category* C]
    [Category* D] {N : J ⥤ A} {S : A ⥤ B} {E : B ⥤ C} {F : C ⥤ D} {Z : J ⥤ D} {m n : J} {h : m ⟶ n}
    {x y : D} {r : x ⟶ y} {p : Prop}
    (H : ∀ (a : Z.obj m ≅ x) (b : Z.obj n ≅ y), Z.map h ≫ b.hom = a.hom ≫ r → p)
    (hZ : Z = N ⋙ S ⋙ E ⋙ F) (a : F.obj ((S ⋙ E).obj (N.obj m)) ≅ x)
    (b : F.obj ((S ⋙ E).obj (N.obj n)) ≅ y)
    (hab : F.map ((S ⋙ E).map (N.map h)) ≫ b.hom = a.hom ≫ r) : p := by
  subst hZ
  exact H a b hab

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {G : Type u} [CommRing G]
  [HopfAlgebra k G] [Algebra.FiniteType k G] [ConnectedSpace (PrimeSpectrum G)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (x : (Prestack.algebraPoints X).sections) {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k G Λ}
  {Pd : HopfAlgebra.BorelTorus k H (Module.Dual ℤ Λ)} {B : Prestack k}
  {η : classifyingPoints k H ⟶ B.obj}
  {S : representationFamily X B ⟶ (automorphicFamily k G X : SSet.{u + 1})}
  {L : StackLine (bunStack X (hopfGroup k G))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {t : newColours (representationFamily.proj X B) ⟶ representationFamily X B}
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌} (hG : HopfAlgebra.IsReductive k G)
  (hH : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k H η) (hLd : IsDetLine L)
  (hS : IsSatakeMap P Pd η S)
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
  (hA : SSet.IsCardinalCompact.{u} Cardinal.aleph0 A)
  (ht : t ≫ representationFamily.proj X B =
    pullback.snd _ _ ≫ nerveMap LabelledOperator.coloursLast)
  (ht' : IsTransportOf (representationFamily.proj X B) LabelledOperator.coloursIso.hom
    (pullback.snd _ _) (pullback.fst _ _) t)
  (Y : OrbitEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X B)
    (pullback.fst _ _ ≫ pullback.snd _ S) (i.app _ A))
  {μ : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (ranSpread X B)} (hμ : Y.HasColourSections ht i μ)

include hG hH hη hLd hS hi hA ht' hμ

/-- **Bounds for the sheaves of half-twisted crystals**, for the crystals of D-modules. -/
theorem exists_moduleBounds [X.left.IsSeparated] [AlgebraicGeometry.IsIntegral X.left]
    [Smooth X.hom] {W₀ W₁ : X.left.Opens} (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁)
    (hW : W₀ ⊔ W₁ = ⊤) (hne : (W₀ ⊓ W₁ : X.left.Opens) ≠ ⊥) {s : Γ(X.left, W₁)}
    (hs : X.left.basicOpen s = W₀ ⊓ W₁) {r : Γ(X.left, W₀)} {m : ℕ} (hm : m ≠ 0)
    {v : Γ(X.left, W₁)} (hv : IsUnit v) (hr : restrictSections X inf_le_left r *
      restrictSections X (inf_le_right : W₀ ⊓ W₁ ≤ W₁) (s ^ m) = restrictSections X inf_le_right v)
    {T : Prestack k} (q : tuplesDeRham X (Labels.{u} 0) ⟶ T) [IsIso q]
    {M : DModule X ⥤ StableHomotopy (isStableCategory_qcoh T)}
    (hM : ∃ (_ : HasDerivedCategory.{w} (DModule X))
      (E : DerivedCategory (DModule X) ⥤ StableHomotopy (isStableCategory_qcoh T)),
        E.IsEquivalence ∧ singleFunctor _ 0 ⋙ E = M)
    {c : SheafClasses B} (hc : c ∈ dualisableClasses B)
    [MonoidalClosed (StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (.all x))))] :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ h : (-n : ℤ) ≤ n, ∀ {ι : Type} [DecidableEq ι] [Fintype ι]
      (C : CoordinateFamily
        (StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (.all x)))) ι)
      (_ : ∀ a b, NoNegativeMaps (tensorPow (C.obj Finset.univ) a) (tensorPow (C.obj ∅) b))
      (_ : ∀ I, C.res (Finset.Subset.refl I) = 𝟙 _ ∧ ∀ J K (h : I ⊆ J) (h' : J ⊆ K),
        C.res h' ≫ C.res h = C.res (h.trans h'))
      (_ : ∀ I, FramedConvolution.tuplePushes x _ _ (C.obj I))
      (a : (framedProducts x _ (leftFibrations_frame η) q c).obj
        (M.obj ((poleModules hs.ge h₀ h₁).obj (-n))) ≅ C.obj Finset.univ)
      (a' : (framedProducts x _ (leftFibrations_frame η) q c).obj
        (M.obj ((poleModules hs.ge h₀ h₁).obj n)) ≅ C.obj ∅)
      (_ : (framedProducts x _ (leftFibrations_frame η) q c).map
        (M.map ((poleModules hs.ge h₀ h₁).map (homOfLE h))) ≫ a'.hom =
          a.hom ≫ C.res (Finset.empty_subset _)),
      ∃ r s, ∀ F : HoHalfTwisted L,
        IsZero ((ihom (altPow (C.obj Finset.univ) (r + 1))).obj
          ((StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) μ ⋙
            hoPull (framedToRan x η)).obj F)) ∧
        IsZero ((ihom (symPow (C.obj ∅) (s + 1))).obj
          ((StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) μ ⋙
            hoPull (framedToRan x η)).obj F)) := by
  obtain ⟨_, E, _, rfl⟩ := hM
  obtain ⟨n₀, hn₀⟩ := exists_crystalBounds x hG hH hη hLd hS hi hA ht ht' Y hμ h₀ h₁ hW hne hs hm hv
    hr q E hc
  exact ⟨n₀, fun n hn h _ _ _ C hN hres hC => of_comp_isos (hn₀ n hn h C hN hres hC) rfl⟩

/-- **Sections over frames of the sheaves of half-twisted crystals** come from local systems. -/
theorem exists_systems (F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌) :
    ∃ Q : (QCoh (ranSpread X B) : SSet.{u + 1}) _⦋0⦌,
      IsSectionsOverFrames x η ((sheafPullback (framedToRan x η)).obj (hoObj (μ.app _ F)))
        (hoObj Q) ∧
      ∃ (M : (QCoh (localSystems X B) : SSet.{u + 1}) _⦋0⦌)
        (θ : Edge ((underlyingPullback (ranEvaluation X B)).app _ Q)
          ((underlyingPullback (prod.fst (localSystems X B) (ranSpace X))).app _ M)),
        ∀ Z, Function.Bijective (pullbackThen (ranEvaluation X B) (edgeHo θ) Z) := by
  have hL := isPerfectArtinStack_localSystems (X := X) hH hη
  have he := (isAffineMorphism_trivialTorsor hη).1
  let := FramedConvolution.monoidalClosed (FramedConvolution.hasCompactGenerators (x := x)
    (he := pointSlice.leftFibrations_points B _) hη hH hL he)
  -- the point
  have := SmoothOfRelativeDimension.smooth 1 X.hom
  have : AlgebraicGeometry.IsIntegral X.left := CurveBridge.isIntegral X.hom
  have : X.left.IsSeparated := ⟨by
    rw [terminal.hom_ext (terminal.from X.left) (X.hom ≫ terminal.from _)]
    infer_instance⟩
  obtain ⟨x₀, hx⟩ := exists_toPoint_comp_eq (curvePoint x)
  have : IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage x₀)) :=
    CurveBridge.isDiscreteValuationRing_stalk X.hom (isClosed_singleton_ratPointImage x₀)
  have hX : smoothSeparatedFiniteType k X := ⟨inferInstance, inferInstance, inferInstance⟩
  let (X : (smoothSeparatedFiniteType k).FullSubcategory) :=
    HasDerivedCategory.standard (DModule X.obj)
  obtain ⟨E, hE, -, -, hL', -, hE', hR⟩ := exists_monoidal_isCrystalComparison (k := k)
  -- the crystals of operators with poles
  obtain ⟨C, y₀, y₁, W₀, W₁, h₀, h₁, hx₁, s, hb', hs, D, m, v, h⟩ :=
    exists_poleVectors (isCoCartesianFamily_moduleFamilyProj k) hR hE hL' hX hx
  obtain ⟨hC₀, hC₁, hy₀, hy₁, hm', hv, hv', hW, hne, h⟩ := h
  obtain ⟨⟨f, w, hw, hf⟩, h⟩ := h
  obtain ⟨hD, h⟩ := h
  obtain ⟨hD₀, h⟩ := h
  obtain ⟨hsteps, h⟩ := h
  obtain ⟨hfun, hfield, h⟩ := h
  obtain ⟨hD₁, hD₂, h⟩ := h
  obtain ⟨hZ, h⟩ := h
  obtain ⟨hZ', h⟩ := h
  obtain ⟨n₁, J₁, I₁, hI₁, hgap, hdual, hK₁⟩ := h
  have : (pullbackColourMap (isCoCartesianFamily_moduleFamilyProj k)
      (curvePoint x)).IsRightAdjoint := isRightAdjoint_colourPullback _
    (FramedFamily.isUniversallyLeftAdjointable_curvePoint (x := x) rfl).1
  have hu := (Adjunction.ofIsRightAdjoint (pullbackColourMap
    (isCoCartesianFamily_moduleFamilyProj k) (curvePoint x))).isUniversalArrowTo_unit (𝟙_ _)
  obtain ⟨g, K, q, ε, hg, hT, hK, hK'⟩ := hK₁ hu
  -- the representations
  obtain ⟨V, hb, hV, hVc⟩ :=
    exists_representationVectors (isCoCartesianFamily_moduleFamilyProj k) hη
  obtain ⟨V₀, d, β, hdet, hgen⟩ := exists_representation_det_eq_one k H
  have : Nontrivial V₀ := β.repr.toEquiv.nontrivial
  have hc : (toSkeleton (V.obj V₀) : SheafClasses B) ∈ bundleClasses B := by
    obtain ⟨V₁, -, h⟩ := hV V₀
    exact mem_bundleClasses_of_isRepresentationClass hη h
  -- the coordinates and their bounds
  obtain ⟨n, hn⟩ := exists_moduleBounds x hG hH hη hLd hS hi hA ht ht' Y hμ h₀ h₁ hW hne hb' hm'.ne'
    hw hf (tupleEntry (0 : Fin 1)) (M := crystalOf E ⟨X, hX⟩)
    ⟨_, E ⟨X, hX⟩, (hE _).isEquivalence, rfl⟩ (bundleClasses_le _ hc)
  obtain ⟨F', hneg, hres, hF', hj⟩ := exists_framedCoordinates (x := x)
    (r := tupleEntry (0 : Fin 1)) (R := V) (D := D) (default : Labels.{u} 0) rfl hu hη hH hL
    (hsteps hu) hD₁ hD₂ β (hb V₀ β) hc n
  have hone (I) := exists_iso_tuplePush _ (leftFibrations_frame η) default rfl β (hF' I)
  obtain ⟨a, a', ha⟩ := hZ' n (neg_le_self n.cast_nonneg)
  obtain ⟨j, j', hjj⟩ := hj a a' ha
  obtain ⟨r, q', hrq⟩ := hn n le_rfl (neg_le_self n.cast_nonneg) F' hneg hres
    (fun I => ⟨0, hone I⟩) j j' hjj
  have hF₁ := (factorsFiniteSums.{u} _).prop_of_iso j (factorsFiniteSums_framedProducts
    (r := tupleEntry (X := X) (0 : Fin 1)) (x := x) hη hH hL (bundleClasses_le _ hc) (hZ (-n)))
  -- the gaps
  have hK₁ := isCofibre_framedColours (x := x) (r := tupleEntry (0 : Fin 1)) (R := V) (D := D)
    (default : Labels.{u} 0) rfl hu hη hb hV hI₁ hg hT (Iso.refl _)
  have hK₀ := factorsFiniteSums_hoPull_of_isIso (tupleEntry (X := X) (0 : Fin 1)) hK
  have hK₀' := subsingleton_hoPull_hom_toPoint (tupleEntry (X := X) (0 : Fin 1)) hK'
  -- the lifts
  obtain ⟨κ, G', R, hG₁, hG₂, hR₁, hR₂, hR₃⟩ := exists_homLift x hG hH hη hLd hS hi hA ht ht' Y hμ
    F' hone (bundleClasses_le _ hc) (hZ _) j.symm
  -- the sheaves of half-twisted crystals are exact
  obtain ⟨hL₁, hχ'⟩ := leftFibrations_chains (X := X) hG
  have hF := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hμ' := preservesSmallColimits_of_colourSections hG hH hη hL hS.1 hS.2.1 hi hA Y
    (fun e _ hO N => isAction_of_sheafClass_eq_one (hχ' L χ hχ) hL₁ hG hS hF e N hO) ht ht' hμ
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_halfTwisted L) (isCocomplete_halfTwisted L)
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh (ranSpread X B)) (isCocomplete_qcoh _)
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh ((framedBundles x η).obj (.all x))) (isCocomplete_qcoh _)
  obtain ⟨_, _⟩ := FurtherTheory.StableHomotopy.exists_isTriangulated_map.{u, u + 1}
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh (ranSpread X B)) hμ'
  have hp := preservesSmallColimits_underlyingPullback_field (framedToRan x η)
  obtain ⟨_, _⟩ := FurtherTheory.StableHomotopy.exists_isTriangulated_map.{u, u + 1}
    (hC := isStableCategory_qcoh (ranSpread X B))
    (hD := isStableCategory_qcoh ((framedBundles x η).obj (.all x))) hp
  have := FurtherTheory.StableHomotopy.preservesCoproducts.{u, u + 1}
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh (ranSpread X B))
      (isCocomplete_halfTwisted L) hμ' (ULift.{u} ℕ)
  have := FurtherTheory.StableHomotopy.preservesCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh (ranSpread X B))
    (hD := isStableCategory_qcoh ((framedBundles x η).obj (.all x))) (isCocomplete_qcoh _) hp
      (ULift.{u} ℕ)
  have h := exists_system_of_bounds hH hη hF₁ hneg
    (FramedConvolution.factorsFiniteSums_framedColours (x := x) hη hH hL
      (he := pointSlice.leftFibrations_points B _) he _
        (HasCocontinuousPush.factorsFiniteSums_hoPull (hm := isCoCartesianFamily_moduleFamilyProj k)
          (exists_pushforward_spread (X := X) (J := Labels.{u} 0) hη hH hL) hK₀))
    (fun hN₁ hN _ hQ => exists_system_of_isZero hR hL' hE'.takesExternalProducts hx hD hD₀ hsteps
      hfun hfield hC₀ hC₁ hy₀ hy₁ hm' hv hv' hgap hdual hH hη hb hV hVc hdet hgen rfl hK₁ (hF' _)
      hN₁ hN hQ)
    (isZero_ihom_framedColours x hG hH hη hS hi hA ht' Y hμ hLd hK₀' hK₀)
    hG₁ hG₂ hR₁ hR₂ hR₃ (hrq (hoObj F)).1 (hrq (hoObj F)).2
  exact h

end SatakeTheory.CoarseFunctor

end
