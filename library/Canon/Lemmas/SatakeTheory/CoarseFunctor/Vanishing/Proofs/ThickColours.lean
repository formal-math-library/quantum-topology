import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ChartCover
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.CriterionClass
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.CrystalClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.TuplesCover
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ColourAdjoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.DualFamilies
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.DualGenerators
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.DiagonalParts
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.ExteriorDetection

/-!
# Thick classes of half-twisted crystals and colours

Let a class of half-twisted crystals be closed under triangles and summands.  Consider the colours
that are products of a compact crystal on the tuples of points with dualisable sheaves at the
points.  If the right adjoints of their integrals keep the class, then so do the integrals: such
colours have the same summands and triangles as the duals of such colours.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.StableHomotopy.prop_map_of_isCardinalCompact`: images of compact objects.
* `SatakeTheory.CoarseFunctor.isCardinalCompact_inducedSheaf`: induced sheaves.
* `SatakeTheory.CoarseFunctor.exists_dualityCover_tuplesDeRham`: the tuples of points.
* `SatakeTheory.CoarseFunctor.IsColourValue.prop_of_rightAdjoints`: the statement.
-/

universe w v u

open CategoryTheory AlgebraicGeometry Opposite Simplicial MonoidalCategory SSet InfinityCat
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral LanglandsSpectral.RankOne ClassicalLanglands LanglandsTheory
  SatakeTheory.ModuleFibre
  SatakeTheory.CoarseFunctor.Vanishing
open AlgebraicGeometry.BeilinsonDrinfeld (power property_power_hom isProper_power)
open Limits (IsZero HasCoproducts)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.StableHomotopy

open Triangulated.CompactThick (factorsFiniteSums prop_of_factorsFiniteSums)

/-- **Thick classes and compact objects**: a thick class that contains the images of compact
generators contains the images of all compact objects. -/
theorem prop_map_of_isCardinalCompact [UnivLE.{w, v}] [Small.{w} (ULift.{v} ℕ)] {A C : SSet.{v}}
    {hA : IsStableCategory A} {hC : IsStableCategory C} (hA' : SSet.IsCocomplete.{w} A)
    [LocallySmall.{w} (StableHomotopy hA)] {Φ : A ⟶ C} (hΦ : SSet.PreservesSmallColimits.{w} Φ)
    (P : ObjectProperty (StableHomotopy hC)) [P.IsTriangulated] [P.IsStableUnderRetracts]
    {L : Type w} {N : L → A _⦋0⦌} (hN : ∀ l, SSet.IsCardinalCompact.{w} Cardinal.aleph0 (N l))
    (hdet : ∀ M : StableHomotopy hA, (∀ l (n : ℤ)
      (f : (shiftFunctor (StableHomotopy hA) n).obj (hoObj (N l)) ⟶ M), f = 0) → IsZero M)
    (h : ∀ l, P (hoObj (Φ.app _ (N l)))) {K : A _⦋0⦌}
    (hK : SSet.IsCardinalCompact.{w} Cardinal.aleph0 K) : P (hoObj (Φ.app _ K)) := by
  obtain ⟨_, _⟩ := exists_isTriangulated_map (hC := hA) (hD := hC) hΦ
  have : HasCoproducts.{w} (StableHomotopy hA) :=
    FurtherTheory.StableHomotopy.hasCoproducts (hC := hA) hA'
  let Q := P.inverseImage (map hA hC Φ)
  have : Q.IsStableUnderRetracts := ⟨fun r hY => P.prop_of_retract (r.map (map hA hC Φ)) hY⟩
  exact prop_of_factorsFiniteSums (C := StableHomotopy hA) (fun l => hoObj (N l)) Q
    (fun l => (isCardinalCompact_iff hA' _).1 (hN l)) h hdet ((isCardinalCompact_iff hA' K).1 hK)

end SatakeTheory.StableHomotopy

namespace SatakeTheory.CoarseFunctor

section Induced

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours hasCoproductsColours commShiftPullback
  isTriangulated_pullbackColourMap Tori.preservesCoproducts_pullbackColourMap

/-- The sheaves induced from dualisable sheaves on a perfect cover are compact. -/
theorem isCardinalCompact_inducedSheaf {k : Type u} [Field k] [CharZero k]
    [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y T : Prestack k}
    {q : Y ⟶ T} (hq : IsPerfectCover q) (P P' : ColoursQCoh hm Y) [ExactPairing P P']
    {N : (QCoh T : SSet.{u + 1}) _⦋0⦌}
    {θ : P ⟶ (pullbackColourMap hm q).obj ((hoToColours hm T).obj (hoObj N))}
    (hθ : (pullbackColourMap hm q).IsUniversalArrowTo θ) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0 N :=
  isCardinalCompact_of_factorsFiniteSums (hm := hm)
    (hθ.factorsFiniteSums (factorsFiniteSums_of_exactPairing hq.isPerfectArtinStack P P'))

end Induced

section Tuples

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))

/-- **The tuples of points** of a smooth proper scheme have a perfect cover with an inverse
dualising sheaf that has a dual. -/
theorem exists_dualityCover_tuplesDeRham [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k)) [Smooth X.hom] [IsProper X.hom] (ι : Type u)
    [Finite ι] : ∃ (Y : Prestack k) (q : Y ⟶ tuplesDeRham X ι), IsPerfectCover q ∧
      ∃ Q E : ColoursQCoh hm Y, Nonempty (ExactPairing Q E) ∧ IsInverseDualising Q := by
  have : MorphismProperty.IsMultiplicative @Smooth := { id_mem := fun _ => inferInstance }
  have : Smooth (power X ι).hom := property_power_hom @Smooth inferInstance ι
  have : IsProper (power X ι).hom := isProper_power ι
  have := isIso_of_isIso_points (isIso_points_tuplesToPower X ι)
  obtain ⟨Y, q, hq, h⟩ : ∃ (Y : Prestack k) (q : Y ⟶ (schemeDeRham k).obj (power X ι)),
    IsPerfectCover q ∧ _ := exists_dualityCover_schemeDeRham hm (power X ι)
  exact ⟨Y, _, hq.comp_isIso (inv (tuplesToPower X ι)), h⟩

variable [LocallyOfFiniteType X.hom] [IsSeparated X.hom] {B : Prestack k} {J : Type u} [Finite J]
  {C : SSet.{u + 1}} {hC : IsStableCategory C}
  {T : (QCoh (spreadPrestack X B J) : SSet.{u + 1}) ⊗ C ⟶ C}

/-- A thick class contains the values of `T` at the products of a class with all compact crystals on
the tuples of points if it does for compact generators. -/
theorem prop_of_spreadProj (hT : PreservesColimitsInEachVariable.{u} T)
    (P : ObjectProperty (StableHomotopy hC)) [P.IsTriangulated] [P.IsStableUnderRetracts]
    {L : Type u} {N : L → (QCoh (tuplesDeRham X J) : SSet.{u + 1}) _⦋0⦌}
    (hN : ∀ l, SSet.IsCardinalCompact.{u} Cardinal.aleph0 (N l))
    (hdet : ∀ M : qcohHo.obj (op (tuplesDeRham X J)),
      (∀ l, Subsingleton (hoObj (N l) ⟶ M)) → IsZero M) (c : SheafClasses (spreadPrestack X B J))
    {F : C _⦋0⦌} (h : ∀ l O,
      sheafClass O = pullbackClass (spreadProj X B J) (sheafClass (N l)) * c →
        P (hoObj (T.app _ (O, F)))) {K : (QCoh (tuplesDeRham X J) : SSet.{u + 1}) _⦋0⦌}
    (hK : SSet.IsCardinalCompact.{u} Cardinal.aleph0 K)
    {O} (hO : sheafClass O = pullbackClass (spreadProj X B J) (sheafClass K) * c) :
    P (hoObj (T.app _ (O, F))) := by
  obtain ⟨_, hp⟩ := exists_isPresentable_qcoh_tuplesDeRham X J
  have : LocallySmall.{u} (StableHomotopy (isStableCategory_qcoh (tuplesDeRham X J))) :=
    locallySmall_hoFunctor hp.2.1
  obtain ⟨U, hU, hc⟩ := exists_tensorClass_eq_map c
  let V := underlyingPullback (spreadProj X B J) ≫ U
  let E := lift (𝟙 (QCoh (spreadPrestack X B J) : SSet.{u + 1})) (SSet.const F) ≫ T
  have hV : SSet.PreservesSmallColimits.{u} (V ≫ E) := PresentableObj.preservesSmallColimits_comp
    (PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_underlyingPullback_field _)
      hU) (hT.1 F)
  have hV' (M) : sheafClass (V.app _ M) = pullbackClass (spreadProj X B J) (sheafClass M) * c := by
    obtain ⟨x, hx⟩ := exists_sheafClass_eq (pullbackClass (spreadProj X B J) (sheafClass M) * c)
    obtain ⟨i⟩ := Tori.nonempty_tensorClass_obj_iso
      (hx.trans (congrArg (· * c) (pullbackClass_sheafClass (spreadProj X B J) M)))
    rw [hc] at i
    exact (sheafClass_eq_iff.2 ⟨i⟩).trans hx
  have hE (M) : E.app _ M = T.app _ (M, F) :=
    congrArg (fun z => T.app _ (M, z)) (const_app_zero F M)
  let G (l : L) : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X J)) := hoObj (N l)
  have hG (M) (hM : ∀ l (n : ℤ) (f : (G l)⟦n⟧ ⟶ M), f = 0) : IsZero M :=
    hdet M fun l => ⟨fun f g => by
      let e := (shiftFunctorZero _ ℤ).app (G l)
      exact (cancel_epi e.hom).1 ((hM l 0 (e.hom ≫ f)).trans (hM l 0 (e.hom ≫ g)).symm)⟩
  have h₁ := StableHomotopy.prop_map_of_isCardinalCompact (isCocomplete_qcoh _) hV P hN hG
    (fun l => by
      have := h l _ (hV' (N l))
      rwa [← hE] at this) hK
  obtain ⟨i⟩ := sheafClass_eq_iff.1 ((hV' K).trans hO.symm)
  have h₂ := P.prop_of_iso ((StableHomotopy.map (isStableCategory_qcoh _) hC E).mapIso i) h₁
  rwa [← hE]

end Tuples

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {m : ℕ}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
  {T : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwisted L}
  {η : StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
      (isStableCategory_halfTwistedProd L _) b ⟶
    StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
      (isStableCategory_halfTwisted L) T ⋙ (Functor.whiskeringRight _ _ _).obj
        (hoHalfTwistedFst L _)}

/-- **Colours of compact crystals keep the thick classes** of half-twisted crystals that the right
adjoints of such colours keep. -/
theorem IsColourValue.prop_of_rightAdjoints (hb : IsColourValue hS hG b)
    (hH : HopfAlgebra.IsReductive k H) (hI : IsIdentityOnTuples S)
    (hone : ∀ {s : ℕ} (e : Fin (0 + 1) → Fin s)
      {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}, sheafClass O = 1 →
        ∀ N : Δ[0] ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
          (nerveEquiv.symm (HeckeActionOperad.moduleObject s)) : SSet.{u + 1}), IsAction χ hχ e
            (SSet.const O ≫ fromSpreadSheaves X BG 0 ≫ fibreMap S hS.choose _) N N)
    (hT : PreservesColimitsInEachVariable.{u} T)
    (hη : ∀ A F, (hoHalfTwistedFst L _).IsUniversalArrowTo ((η.app A).app F))
    (P : ObjectProperty (HoHalfTwisted L)) [P.IsTriangulated] [P.IsStableUnderRetracts]
    (hP : ∀ O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌,
      sheafClass O ∈ crystalClasses X BG (Labels.{u} m) → ∃ R,
        Nonempty ((StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
          (isStableCategory_halfTwisted L) T).obj (hoObj O) ⊣ R) ∧ ∀ F, P F → P (R.obj F))
    {O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O ∈ crystalClasses X BG (Labels.{u} m))
    {F : HoHalfTwisted L} (hF : P F) :
    P (((StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
      (isStableCategory_halfTwisted L) T).obj (hoObj O)).obj F) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨Y, q, hq, Q, E, ⟨_⟩, hQ⟩ := exists_dualityCover_tuplesDeRham X hm (Labels.{u} m)
  obtain ⟨K, N', hN', hdet, hgen⟩ := hQ.exists_generators (E := E) hq
  obtain ⟨N, v, hN, hv, hO⟩ := hO
  choose V A hVA hV using hv
  obtain rfl : (fun j => toSkeleton (V j)) = v := funext hV
  obtain ⟨F, rfl⟩ : ∃ G, hoObj G = F := ⟨F.as.as, rfl⟩
  refine prop_of_spreadProj X hT P hN' hdet _ (fun l O' hO' => ?_) hN hO
  obtain ⟨P₀, P₀', θ', ⟨_⟩, hθ'⟩ := hgen l
  obtain ⟨N₁, θ, hθ⟩ := exists_inducedSheaf hq P₀
  obtain ⟨O₁, hO₁⟩ := exists_sheafClass_eq (pullbackClass (spreadProj X BG (Labels.{u} m))
    (sheafClass N₁) * spreadClass X fun j => toSkeleton (A j))
  let _ := BraidedCategory.exactPairing_swap P₀' P₀
  have hN₁ := isCardinalCompact_inducedSheaf hq P₀ P₀' hθ
  obtain ⟨R, ⟨adj⟩, hR⟩ := hP O₁ ⟨N₁, _, hN₁, fun j => by
    obtain ⟨_⟩ := hVA j
    exact ⟨A j, V j, ⟨BraidedCategory.exactPairing_swap _ _⟩, rfl⟩, hO₁⟩
  obtain ⟨i⟩ := hb.nonempty_rightAdjoint_iso_of_adjunction hH hI hone hη hq hQ hθ hθ'
    (nonempty_dualAdjunction_spreadClass hH hone (V := A) (A := V) fun j => by
      obtain ⟨_⟩ := hVA j
      exact ⟨BraidedCategory.exactPairing_swap _ _⟩) hO₁ hO' adj (hoObj F)
  exact P.prop_of_iso i (hR _ hF)

end SatakeTheory.CoarseFunctor

end
