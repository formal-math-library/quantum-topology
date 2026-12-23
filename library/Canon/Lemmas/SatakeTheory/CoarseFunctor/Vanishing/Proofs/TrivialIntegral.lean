import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.TrivialActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.TensoredArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ColourIntegral
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.BaseTensorAction
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.HalfTwistedProducts

/-!
# Integrals of crystals as colours

A crystal on the tuples of points of a curve is a colour, with the trivial representation.  Its
value on a half-twisted crystal is the exterior product.  If the integral of the crystal over the
tuples vanishes, then so does the integral of this value.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.CoarseFunctor.subsingleton_hom_exterior`: exterior products of sheaves.
* `SatakeTheory.CoarseFunctor.IsColourValue.sheafClass_crystal`: the values of crystals.
* `SatakeTheory.CoarseFunctor.subsingleton_hom_value_crystal`: their integrals.
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Simplicial SSet
  DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators LanglandsStatement
  ClassicalLanglands LanglandsTheory LanglandsSpectral SatakeTheory.ModuleFibre SatakeTheory.Tori
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Exterior

variable {k : Type u} [Field k] [CharZero k] {W T Z : Prestack k} {w : Z ⟶ W} {p : Z ⟶ T}

/-- **Sheaves without maps to constant ones**: their exterior products have no maps to sheaves from
the other factor. -/
theorem subsingleton_hom_exterior (hT : IsUniversallyLeftAdjointable (toPoint T))
    (hZ : IsIso (prod.lift w p)) {K : sheafColours T}
    (hK : ∀ V, Subsingleton (K ⟶ (colourPullback (toPoint T)).obj V)) (A B : sheafColours W) :
    Subsingleton ((colourPullback p).obj K ⊗ (colourPullback w).obj A ⟶
      (colourPullback w).obj B) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨e, -, he⟩ := exists_colourPullback_square
    (toPoint_ext (p ≫ toPoint T) (w ≫ toPoint W))
  have := (isStableCategory_qcoh (point k)).quasicategory
  obtain ⟨o, ho⟩ := (isStableCategory_qcoh (point k)).exists_zero
  have hO := isZero_objColour (C := sheafTensor (point k)) ho
  have h := isUniversalArrowTo_pullback_tensor (q := p) (b := w) (r := toPoint W) hT T.property
    (isPullback_points_of_isIso hZ)
    (fun A => ⟨_, he A⟩) (η := (isZero_colourPullback (toPoint T) hO).from_ K)
    (fun V => ⟨fun _ _ _ => hO.eq_of_src _ _, fun g => ⟨hO.to_ V, (hK V).elim _ _⟩⟩) A
  refine ⟨fun f g => ?_⟩
  obtain ⟨f, rfl⟩ := (h B).surjective f
  obtain ⟨g, rfl⟩ := (h B).surjective g
  have hz := isZero_tensor_qcoh (isCoCartesianFamily_moduleFamilyProj k) A
    (isZero_colourPullback (toPoint W) hO)
  rw [(hz.of_iso (β_ _ _)).eq_of_src f g]

end Exterior

/-- Sheaves without maps to pullbacks have none in the monoidal homotopy category. -/
theorem subsingleton_hom_toSheafColours {k : Type u} [Field k] [CharZero k] {T Y : Prestack k}
    {f : T ⟶ Y} {K : (QCoh T : SSet.{u + 1}) _⦋0⦌} (hK : ∀ V : (QCoh Y : SSet.{u + 1}) _⦋0⦌,
      Subsingleton (hoObj K ⟶ (sheafPullback f).obj (hoObj V))) (V : sheafColours Y) :
    Subsingleton ((toSheafColours T).obj (hoObj K) ⟶
      (LanglandsSpectral.colourPullback f).obj V) := by
  have : (toSheafColours T).IsEquivalence := isEquivalence_underlyingToColours _
  obtain ⟨v, ⟨j⟩⟩ := exists_iso_colourAt (C := sheafTensor Y) V
  have e : (toSheafColours T).obj ((sheafPullback f).obj (hoObj v)) =
    (LanglandsSpectral.colourPullback f).obj (objColour (C := sheafTensor Y) v) := Subtype.ext rfl
  let i := eqToIso e ≪≫ (LanglandsSpectral.colourPullback f).mapIso j
  refine ⟨fun a b => (cancel_mono i.inv).1 ?_⟩
  obtain ⟨a', ha⟩ := (toSheafColours T).map_surjective (a ≫ i.inv)
  obtain ⟨b', hb⟩ := (toSheafColours T).map_surjective (b ≫ i.inv)
  rw [← ha, ← hb, (hK v).elim a' b']

/-- **Half-twisted crystals without integral**: exterior products with a crystal that has no maps to
constant ones. -/
theorem subsingleton_hom_halfTwisted {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {ι : Type u} [Finite ι]
    {B : ClassicalPrestack k} {L : StackLine B}
    {K : (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) _⦋0⦌}
    (hK : ∀ V : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌,
      Subsingleton (hoObj K ⟶ (sheafPullback (toPoint (tuplesDeRham X _))).obj (hoObj V)))
    {F F' : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}
    {N : (halfTwistedProd L (pointsStack X ι) : SSet.{u + 1}) _⦋0⦌}
    (hN : sheafClass N.1 = pullbackClass (Tori.tuplePart (squareRootGerbe L) ι) (sheafClass K) *
      pullbackClass (bundlePart X (squareRootGerbe L) ι) (sheafClass F.1)) :
    Subsingleton (hoObj N ⟶ hoObj ((halfTwistedFst L _).app _ F')) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  let w := bundlePart X (squareRootGerbe L) ι
  let p := Tori.tuplePart (X := X) (squareRootGerbe L) ι
  have hE (Y : Prestack k) : (toSheafColours Y).IsEquivalence := isEquivalence_underlyingToColours _
  obtain ⟨i⟩ : Nonempty ((toSheafColours _).obj (hoObj N.1) ≅
      (colourPullback p).obj ((toSheafColours _).obj (hoObj K)) ⊗
        (colourPullback w).obj ((toSheafColours _).obj (hoObj F.1))) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (hN.trans ((congrArg₂ (· * ·)
      (toSkeleton_pullbackColourMap hm p _).symm (toSkeleton_pullbackColourMap hm w _).symm).trans
        (Skeleton.toSkeleton_tensorObj _ _).symm))
  have h := subsingleton_hom_exterior (isUniversallyLeftAdjointable_toPoint_tuplesDeRham X
    isUniversallyLeftAdjointable_projectiveLine ι) (isIso_lift_bundlePart X (squareRootGerbe L) ι)
    (subsingleton_hom_toSheafColours hK) ((toSheafColours _).obj (hoObj F.1))
      ((toSheafColours _).obj (hoObj F'.1))
  have := quasicategory_qcoh ((squareRootGerbe L).prod (pointsStack X ι)).deRham
  let Φ := (hoFunctor.map (halfTwistedProd L (pointsStack X ι)).ι).toFunctor
  obtain ⟨_, _⟩ : Φ.Full ∧ Φ.Faithful := OneLabel.full_faithful_fullSubcomplex_ι _
  let e : (LanglandsSpectral.colourPullback w).obj ((toSheafColours _).obj (hoObj F'.1)) ≅
      (toSheafColours _).obj (Φ.obj (hoObj ((halfTwistedFst L _).app _ F'))) :=
    eqToIso (Subtype.ext rfl)
  have h' := @Function.Surjective.subsingleton _ _ _ h (i.symm.homCongr e).surjective
  have h'' := @Function.Injective.subsingleton _ _ _ (toSheafColours _).map_injective h'
  exact @Function.Injective.subsingleton _ _ _ Φ.map_injective h''

/-- An object which an equivalence takes to the same value as a value of `b` is this value. -/
theorem nonempty_hoObj_iso_of_const_comp {A B D : SSet.{u}} {b : A ⟶ B} {F : B ⟶ D}
    (hF : InfinityCat.IsEquivalence F) {x : B _⦋0⦌} {y : A _⦋0⦌}
    (h : AreNaturallyEquivalent ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ B) ≫ F)
      (SSet.const y ≫ b ≫ F)) : Nonempty (hoObj x ≅ hoObj (b.app _ y)) := by
  obtain ⟨_, _, G, hG, -⟩ := hF
  have e (x : B _⦋0⦌) := hG.comp_left (SSet.const x : (Δ[0] : SSet.{u}) ⟶ B)
  have e₁ : (SSet.const y : (Δ[0] : SSet.{u}) ⟶ A) ≫ b ≫ F = SSet.const (b.app _ y) ≫ F := by
    rw [← Category.assoc, SSet.const_comp]
  have h' := (e₁ ▸ h).comp_right G
  simp only [Category.comp_id, Category.assoc] at e h'
  have h := nonempty_hoObj_iso_of_areNaturallyEquivalent ((e x).trans (h'.trans (e _).symm))
    (stdSimplex.obj₀Equiv.symm 0)
  rwa [SSet.const_app_vertex, SSet.const_app_vertex] at h

/-- Equivalent objects of a full subcategory of sheaves have the same class. -/
theorem sheafClass_eq_of_iso {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
    {A : (QCoh Y : SSet.{u + 1}).Subcomplex} {x y : (A : SSet.{u + 1}) _⦋0⦌}
    (i : hoObj x ≅ hoObj y) : sheafClass x.1 = sheafClass y.1 :=
  sheafClass_eq_iff.2 ⟨(hoFunctor.map A.ι).toFunctor.mapIso i⟩

/-- Families of pullbacks, tensored with a sheaf. -/
theorem comp_twistedPullback_hom {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k)) {Y D : Prestack k} (f : Y ⟶ D)
    (T : (QCoh Y : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1}))
    (O : (QCoh Y : SSet.{u + 1}) _⦋0⦌) {J : SSet.{u + 1}} (V : J ⟶ (QCoh D : SSet.{u + 1})) :
    V ≫ (twistedPullback hq f T O).hom =
      lift (V ≫ underlyingPullback f) (SSet.const O) ≫ T := by
  change V ≫ underlyingPullback f ≫ lift (𝟙 _) (SSet.const O) ≫ T = _
  rw [← Category.assoc, comp_lift_assoc, SSet.comp_const, Category.comp_id]

section Values

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  (hI : IsIdentityOnTuples S)
  (hone : ∀ {s : ℕ} (e : Fin (0 + 1) → Fin s)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}, sheafClass O = 1 →
      ∀ N : Δ[0] ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
        (nerveEquiv.symm (HeckeActionOperad.moduleObject s)) : SSet.{u + 1}), IsAction χ hχ e
          (SSet.const O ≫ fromSpreadSheaves X BG 0 ≫ fibreMap S hS.choose _) N N)

omit [Algebra.FiniteType k H] [IsProper X.hom] in
/-- The class of a half-twisted crystal, pulled back to the bundles with a tuple of points. -/
theorem sheafClass_halfTwistedFst (F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌) (ι : Type u) :
    sheafClass ((halfTwistedFst L (pointsStack X ι)).app _ F).1 =
      pullbackClass (bundlePart X (squareRootGerbe L) ι) (sheafClass F.1) :=
  (congrArg (fun f : (halfTwisted L : SSet.{u + 1}) ⟶ _ => sheafClass (f.app _ F))
    (halfTwistedFst_ι L (pointsStack X ι))).trans (pullbackClass_sheafClass _ _).symm

include hL hA hI hone in
/-- **Crystals act by exterior products** on half-twisted crystals. -/
theorem exists_isAction_crystal {m : ℕ}
    (K : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌)
    (F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌) :
    ∃ N : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌,
      sheafClass N.1 = pullbackClass (Tori.tuplePart (squareRootGerbe L) _) (sheafClass K) *
        pullbackClass (bundlePart X (squareRootGerbe L) _) (sheafClass F.1) ∧
      IsAction χ hχ id ((SSet.const K ≫ underlyingPullback (spreadProj X BG (Labels.{u} m))) ≫
        fromSpreadSheaves X BG m ≫ fibreMap S hS.choose _)
          ((SSet.const F ≫ halfTwistedFst L _) ≫ crystalsToFibre hG (m + 1))
            ((SSet.const N : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ crystalsToFibre hG (m + 1)) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨O, hO⟩ := exists_sheafClass_eq (1 : SheafClasses (spreadPrestack X BG (Labels.{u} m)))
  obtain ⟨T', hT'⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hq (spreadPrestack X BG (Labels.{u} m)))
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct (qcohMonoidal hq (rootedTuples L (m + 1)).deRham)
  obtain ⟨E, hE⟩ := exists_exteriorProducts F m hT
  let Y := pointsStack X (Labels.{u} m)
  let V : (Δ[0] : SSet.{u + 1}) ⟶ QCoh (tuplesDeRham X (Labels.{u} m)) := SSet.const K
  let P : (Δ[0] : SSet.{u + 1}) ⟶ halfTwistedProd L Y := SSet.const F ≫ halfTwistedFst L Y
  have hV := (LanglandsSpectral.RK1.areNaturallyEquivalent_tensor_of_eq_one hq hO hT').comp_left
    (V ≫ underlyingPullback (spreadProj X BG (Labels.{u} m)))
  rw [comp_lift_assoc, SSet.comp_const, Category.comp_id] at hV
  obtain ⟨_, _, _, ht⟩ := exists_isPointwiseTensorOf_pair hT' hV
  refine ⟨E.app _ K, ?_, ?_⟩
  · refine (congrArg (fun f : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) ⟶ _ =>
      sheafClass (f.app _ K)) hE).trans ((sheafClass_twistedPullback _ hT _ _).trans ?_)
    rw [sheafClass_halfTwistedFst, actingTuple_eq_tuplePart]
  · have hE' : (V ≫ E) ≫ (halfTwistedProd L _).ι =
        lift (V ≫ underlyingPullback (actingTuple L id)) (P ≫ (halfTwistedProd L _).ι) ≫ T := by
      have e : P ≫ (halfTwistedProd L Y).ι = SSet.const ((halfTwistedFst L Y).app _ F).1 :=
        (congrArg (· ≫ (halfTwistedProd L Y).ι) (SSet.const_comp F (halfTwistedFst L Y))).trans
          (SSet.const_comp _ _)
      rw [Category.assoc, hE, e]
      exact comp_twistedPullback_hom hq _ T _ V
    obtain ⟨_, _, _, hu⟩ := exists_isPointwiseTensorOf_pair hT
      ((congrArg (AreNaturallyEquivalent _) hE').mpr (areNaturallyEquivalent_refl _))
    have h := (isAction_trivial hS hG hL hA hone id hO (P ≫ crystalsToFibre hG (m + 1))).tensor_base
      hS hI hG hL hA ht.isTensorOfSheaves ((congrArg (Carries _ _ _) (Category.assoc _ _ _)).mpr
        ((carries_halfTwistedFst hG hA (m := 0) (relabelModule _ Fin.elim0)).precomp
          (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ _))) hu
    exact (congrArg (fun N => IsAction χ hχ id _ _ (N ≫ crystalsToFibre hG (m + 1)))
      (SSet.const_comp K E)).mp h

include hL hA hI hone in
/-- **The values of crystals**, as colours, are exterior products. -/
theorem IsColourValue.sheafClass_crystal {m : ℕ}
    {b : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
    (hb : IsColourValue hS hG b) (K : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌)
    (F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌) :
    sheafClass (b.app _ ((underlyingPullback (spreadProj X BG _)).app _ K, F)).1 =
      pullbackClass (Tori.tuplePart (squareRootGerbe L) _) (sheafClass K) *
        pullbackClass (bundlePart X (squareRootGerbe L) _) (sheafClass F.1) := by
  obtain ⟨N, hN, h⟩ := exists_isAction_crystal (hS := hS) hG hL hA hI hone K F
  let y := ((underlyingPullback (spreadProj X BG (Labels.{u} m))).app _ K, F)
  have h₂ := hb.precomp (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ _)
  have e₁ : (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ fst _ _ =
    SSet.const K ≫ underlyingPullback (spreadProj X BG (Labels.{u} m)) :=
      (SSet.const_comp _ _).trans (SSet.const_comp _ _).symm
  have e₂ : (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ snd _ _ = SSet.const F :=
    SSet.const_comp _ _
  rw [← Category.assoc, e₁, ← Category.assoc (SSet.const y) (snd _ _), e₂] at h₂
  have h₃ := h.unique hG hL hA ((congrArg (IsAction χ hχ id _ · _) (Category.assoc _ _ _)).mpr h₂)
  obtain ⟨i⟩ := nonempty_hoObj_iso_of_const_comp (isEquivalence_crystalsToFibre hG (m + 1)) h₃
  exact (sheafClass_eq_of_iso i).symm.trans hN

end Values

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {m : ℕ}

/-- **Crystals without integral.** If a crystal on the tuples has no maps to constant sheaves, then
its value, as a colour, on a half-twisted crystal has no maps to half-twisted crystals from the
stack of bundles. -/
theorem subsingleton_hom_value_crystal (hH : HopfAlgebra.IsReductive k H)
    (hI : IsIdentityOnTuples S)
    (hone : ∀ {s : ℕ} (e : Fin (0 + 1) → Fin s)
      {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}, sheafClass O = 1 →
        ∀ N : Δ[0] ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
          (nerveEquiv.symm (HeckeActionOperad.moduleObject s)) : SSet.{u + 1}), IsAction χ hχ e
            (SSet.const O ≫ fromSpreadSheaves X BG 0 ≫ fibreMap S hS.choose _) N N)
    {b : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
    (hb : IsColourValue hS hG b) {K : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    (hK : ∀ V : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌,
      Subsingleton (hoObj K ⟶ (sheafPullback (toPoint (tuplesDeRham X _))).obj (hoObj V)))
    (F F' : (halfTwisted L : SSet.{u + 1}) _⦋0⦌) :
    Subsingleton (hoObj (b.app _ ((underlyingPullback (spreadProj X BG _)).app _ K, F)) ⟶
      hoObj ((halfTwistedFst L _).app _ F')) :=
  subsingleton_hom_halfTwisted hK (hb.sheafClass_crystal hG (leftFibrations_chains (X := X) hH).1
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ) hI hone K F)

end SatakeTheory.CoarseFunctor
