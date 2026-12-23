import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.FramedBounds
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.Main
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.BunHomology
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.PoleActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ThickColours

/-!
# Colours with zeros and with poles act alike on half-twisted crystals

Let a dualisable sheaf on a classifying stack and a crystal on a curve give a colour at one point.
For the crystals of operators with zeros and with poles at the ends of an affine open of the curve
the integrals of these colours act alike on each compact half-twisted crystal, up to nilpotent maps.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.exists_inducedGenerators`: compact generators from a perfect cover.
* `SatakeTheory.CoarseFunctor.exists_spreadFunctor_eq_map`: products with sheaves are functors that
  preserve small colimits.
* `SatakeTheory.CoarseFunctor.exists_toIterate_colour_eq_zero`: zeros and poles.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated Simplicial MonoidalCategory
  Opposite SSet InfinityCat InfinityCat.Operators InfinityFoundations DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne LanglandsTheory
  CategoryTheory.Triangulated.CompactThick AlgebraicGeometry LanglandsStatement ClassicalLanglands
open InfinityCat.SymmetricMonoidalInfinityCategory SatakeTheory.ModuleFibre LanglandsTheory.Hecke
open LanglandsTheory.RanTuples (Labels)
open DerivedCategory (singleFunctor)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Cover

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))

attribute [local instance] quasicategory_underlyingSSet_qcohMonoidal preadditive_hoQCoh
  hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh pretriangulated_hoQCoh
  preadditiveColours hasShiftColours hasZeroObjectColours additiveShiftColours
  pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap hasCoproductsColours
  Tori.preservesCoproducts_pullbackColourMap

/-- **Compact generators from a perfect cover**: the sheaves induced from sheaves with duals. -/
theorem exists_inducedGenerators {Y T : Prestack k} {q : Y ⟶ T} (hq : IsPerfectCover q) :
    ∃ (ι : Type u) (G : ι → StableHomotopy (isStableCategory_qcoh T)),
      (∀ i (n : ℤ), ∃ (P P' : ColoursQCoh hm Y) (_ : ExactPairing P' P)
        (θ : P ⟶ (pullbackColourMap hm q).obj ((hoToColours hm T).obj ((G i)⟦n⟧))),
          (pullbackColourMap hm q).IsUniversalArrowTo θ) ∧
      (∀ i, factorsFiniteSums.{u} _ (G i)) ∧
      ∀ Z, (∀ i (n : ℤ) (f : (G i)⟦n⟧ ⟶ Z), f = 0) → IsZero Z := by
  obtain ⟨L, z, hz, hdet⟩ := exists_dualisable_generators hm hq.isPerfectArtinStack
  let Q := pullbackColourMap hm q
  let K : StableHomotopy (isStableCategory_qcoh T) ⥤ ColoursQCoh hm T := hoToColours hm T
  have : K.IsEquivalence := isEquivalence_underlyingToColours _
  let : K.CommShift ℤ := (chosenColours hm T).commShift
  choose N θ hθ using fun i => exists_inducedSheaf hq (z i)
  let G (i : L) : StableHomotopy (isStableCategory_qcoh T) := hoObj (N i)
  refine ⟨L, G, fun i n => ?_, fun i => ?_, fun Z hZ => ?_⟩
  · obtain ⟨P', ⟨_⟩⟩ := hz i n
    exact ⟨_, P', BraidedCategory.exactPairing_swap _ _, _,
      (Functor.IsUniversalArrowTo.postcomp_iff ((K.commShiftIso n).inv.app (G i)) _).2
        ((hθ i).shift n)⟩
  · obtain ⟨P', ⟨_⟩⟩ := hz i 0
    have h : factorsFiniteSums.{u} (ColoursQCoh hm T) (K.obj (G i)) :=
      (hθ i).factorsFiniteSums ((factorsFiniteSums.{u} _).prop_of_iso ((shiftFunctorZero _ ℤ).app _)
        (factorsFiniteSums_of_exactPairing hq.isPerfectArtinStack _ P'))
    exact (StableHomotopy.isCardinalCompact_iff (isCocomplete_qcoh T) (N i)).1
      (isCardinalCompact_of_factorsFiniteSums h)
  · refine IsZero.of_full_of_faithful_of_isZero K _ (hq.isZero hm (hdet _ fun i n f => ?_))
    obtain ⟨g, rfl⟩ := ((hθ i).shift n (K.obj Z)).2 f
    obtain ⟨f, hf⟩ := K.map_surjective ((K.commShiftIso n).hom.app (G i) ≫ g)
    have hg : g = 0 := (cancel_epi ((K.commShiftIso n).hom.app (G i))).1
      (hf.symm.trans ((congrArg K.map (hZ i n f)).trans ((K.map_zero _ _).trans comp_zero.symm)))
    rw [hg]
    exact (congrArg (_ ≫ ·) (Q.map_zero _ _)).trans comp_zero

end Cover

section Spread

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) {B : Prestack k}
  {ι : Type u} [Fintype ι] (v : ι → SheafClasses B)

/-- The class of a family with one entry. -/
theorem spreadClass_of_subsingleton [Subsingleton ι] (i : ι) :
    spreadClass X v = pullbackClass (Tori.entryValue X B i) (v i) :=
  Fintype.prod_subsingleton _ i

/-- The class of the product of a crystal on the tuples of points with a family of sheaves. -/
theorem sheafClass_spreadFunctor (N : qcohHo.obj (op (tuplesDeRham X ι))) :
    sheafClass ((spreadFunctor X v).obj N).as.as =
      pullbackClass (spreadProj X B ι) (sheafClass N.as.as) * spreadClass X v := by
  obtain ⟨x, hx⟩ := exists_sheafClass_eq (pullbackClass (spreadProj X B ι) (sheafClass N.as.as) *
    spreadClass X v)
  obtain ⟨i⟩ := Tori.nonempty_tensorClass_obj_iso
    (hx.trans (congrArg (· * _) (pullbackClass_sheafClass _ _)))
  exact (sheafClass_eq_iff.2 ⟨i⟩).trans hx

/-- Products of crystals on the tuples of points with a family of sheaves come from a functor that
preserves small colimits. -/
theorem exists_spreadFunctor_eq_map :
    ∃ T : (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) ⟶ QCoh (spreadPrestack X B ι),
      SSet.PreservesSmallColimits.{u} T ∧ spreadFunctor X v =
        StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _) T := by
  obtain ⟨T, hT, e⟩ := exists_tensorClass_eq_map (spreadClass X v)
  exact ⟨_, PresentableObj.preservesSmallColimits_comp
    (preservesSmallColimits_underlyingPullback_field (spreadProj X B ι)) hT,
      (congrArg (sheafPullback (spreadProj X B ι) ⋙ ·) e).trans
        (StableHomotopy.map_comp (hD := isStableCategory_qcoh _) _ _).symm⟩

end Spread

/-- If the iterates for the action after a functor `J` vanish, then so do those for the action on
the values of `J`. -/
theorem toIterate_poleMap_comp {C D D' A B : Type*} [Category* C] [HasZeroMorphisms C]
    [Category* D] [Category* D'] [Category* A] [Category* B] {T : D' ⥤ C ⥤ C} {R : D' → C ⥤ C}
    (adj : ∀ X, T.obj X ⊣ R X) {J : D ⥤ D'} {N : ℤ ⥤ A} {F : A ⥤ B} {E : B ⥤ D} {n : ℕ} {y : C}
    (h : toIterate (poleMap (T := J ⋙ T) (R := fun X => R (J.obj X)) (fun X => adj (J.obj X))
      (N ⋙ F ⋙ E) n) y n = 0) :
    toIterate (poleMap adj (N ⋙ F ⋙ E ⋙ J) n) y n = 0 :=
  h

-- sheafification as in the files on operators with poles
attribute [local instance high] CategoryTheory.instHasWeakSheafifyOfHasSheafify
  containsZero_isQuasicoherentDModule
attribute [local instance low] ConditionallyCompletePartialOrderSup.toPartialOrder

/-- **Colours with zeros and with poles act alike on half-twisted crystals** up to nilpotent maps:
the colours are products of a dualisable sheaf `V` with operators on the curve with zeros or poles
of order at most `n` along the zeros of a function `s`. -/
theorem exists_toIterate_colour_eq_zero {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] [Smooth X.hom]
    [X.left.IsSeparated] [AlgebraicGeometry.IsIntegral X.left]
    {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] (hHd : HopfAlgebra.IsReductive k Hd)
    {L : StackLine (bunStack X (hopfGroup k H))} (hL : IsDetLine L)
    {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {BG : Prestack k}
    {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S} (hI : IsIdentityOnTuples S)
    {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
    {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
    (hb : IsColourValue hS hG b)
    (hone : ∀ {s : ℕ} (e : Fin (0 + 1) → Fin s)
      {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}, sheafClass O = 1 →
        ∀ N : Δ[0] ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
          (nerveEquiv.symm (HeckeActionOperad.moduleObject s)) : SSet.{u + 1}),
            IsAction χ hχ e (SSet.const O ≫ fromSpreadSheaves X BG 0 ≫ fibreMap S hS.choose _) N N)
    {T : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwisted L} (hT : PreservesColimitsInEachVariable.{u} T)
    {θ : StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
        (isStableCategory_halfTwistedProd L _) b ⟶
      StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
          (isStableCategory_halfTwisted L) T ⋙
        (Functor.whiskeringRight _ _ _).obj (hoHalfTwistedFst L _)}
    (hθ : ∀ A F, (hoHalfTwistedFst L _).IsUniversalArrowTo ((θ.app A).app F))
    {R : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 0))) →
      HoHalfTwisted L ⥤ HoHalfTwisted L}
    (adj : ∀ A, (StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
      (isStableCategory_halfTwisted L) T).obj A ⊣ R A)
    (V V' : sheafColours BG) [ExactPairing V V'] {W₀ W₁ : X.left.Opens} (h₀ : IsAffineOpen W₀)
    (h₁ : IsAffineOpen W₁) (hW : W₀ ⊔ W₁ = ⊤) (hne : (W₀ ⊓ W₁ : X.left.Opens) ≠ ⊥)
    {s : Γ(X.left, W₁)} (hs : X.left.basicOpen s = W₀ ⊓ W₁)
    {t : Γ(X.left, W₀)} {m : ℕ} (hm : m ≠ 0) {v : Γ(X.left, W₁)} (hv : IsUnit v)
    (ht : restrictSections X inf_le_left t *
      restrictSections X (inf_le_right : W₀ ⊓ W₁ ≤ W₁) (s ^ m) = restrictSections X inf_le_right v)
    [HasDerivedCategory.{w} (DModule X)]
    (E : DerivedCategory (DModule X) ⥤
      StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} 0)))) [E.IsEquivalence]
    {y : HoHalfTwisted L} (hy : factorsFiniteSums.{u} (HoHalfTwisted L) y) :
    ∃ n₀, ∀ n ≥ n₀, toIterate (poleMap adj
      (poleModules hs.ge h₀ h₁ ⋙ singleFunctor _ 0 ⋙ E ⋙ spreadFunctor X fun _ => toSkeleton V)
        n) y n = 0 := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  let C := HoHalfTwisted L
  let D := StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} 0)))
  let T₁ := StableHomotopy.map₂ (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 0)))
    (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L) T
  have : HasCoproducts.{u} C :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_halfTwisted L)
  have : HasCoproducts.{u} D :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_qcoh _)
  have : LocallySmall.{u} D := by
    obtain ⟨_, h⟩ := exists_isPresentable_qcoh_tuplesDeRham X (Labels.{u} 0)
    exact locallySmall_hoFunctor h.2.1
  -- the colours of crystals on the curve
  have : Subsingleton (Labels.{u} 0) := (Equiv.ulift.{u} : ULift.{u} (Fin 1) ≃ Fin 1).subsingleton
  let c : Labels.{u} 0 → SheafClasses BG := fun _ => toSkeleton V
  let J : D ⥤ StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 0))) :=
    spreadFunctor X c
  obtain ⟨K, hK, e⟩ : ∃ K, SSet.PreservesSmallColimits.{u} K ∧ J = StableHomotopy.map _ _ K :=
    exists_spreadFunctor_eq_map X c
  obtain ⟨_, _⟩ : ∃ _ : J.CommShift ℤ, J.IsTriangulated :=
    e ▸ FurtherTheory.StableHomotopy.exists_isTriangulated_map.{u, u + 1} hK
  have : PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) J :=
    e ▸ FurtherTheory.StableHomotopy.preservesCoproducts.{u, u + 1} (isCocomplete_qcoh _) hK _
  have hJ (N : D) : sheafClass (J.obj N).as.as = pullbackClass (spreadProj X BG _)
      (sheafClass N.as.as) * pullbackClass (Tori.entryValue X BG ⟨0⟩) (toSkeleton V) := by
    have h := sheafClass_spreadFunctor X c N
    rw [spreadClass_of_subsingleton X c ⟨0⟩] at h
    exact h
  -- the action is exact and keeps coproducts in each variable
  have e₁ (M : C) := StableHomotopy.exists_isTriangulated_map₂_flip_obj
    (hA := isStableCategory_qcoh _) (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_halfTwisted L) hT M
  have e₂ (A) := StableHomotopy.exists_isTriangulated_map₂_obj
    (hA := isStableCategory_qcoh _) (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_halfTwisted L) hT A
  let (M : C) : (T₁.flip.obj M).CommShift ℤ := (e₁ M).choose
  have (M : C) : (T₁.flip.obj M).IsTriangulated := (e₁ M).choose_spec
  let (N : D) : ((J ⋙ T₁).obj N).CommShift ℤ := (e₂ (J.obj N)).choose
  have (N : D) : ((J ⋙ T₁).obj N).IsTriangulated := (e₂ (J.obj N)).choose_spec
  let (M : C) : ((J ⋙ T₁).flip.obj M).CommShift ℤ :=
    inferInstanceAs ((J ⋙ T₁.flip.obj M).CommShift ℤ)
  have (M : C) : ((J ⋙ T₁).flip.obj M).IsTriangulated :=
    inferInstanceAs (J ⋙ T₁.flip.obj M).IsTriangulated
  have (M : C) : PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) ((J ⋙ T₁).flip.obj M) :=
    have := StableHomotopy.preservesCoproducts_map₂_flip_obj
      (hA := isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 0)))
      (hC := isStableCategory_halfTwisted L)
      (hD := isStableCategory_halfTwisted L) hT (isCocomplete_qcoh _) M (ULift.{u} ℕ)
    inferInstanceAs (Limits.PreservesColimitsOfShape _ (J ⋙ T₁.flip.obj M))
  -- compact generators
  obtain ⟨ι', G', hc', hgen'⟩ := exists_compact_generators (isStableCategory_halfTwisted L)
    (Joint.isCompactlyGenerated_halfTwisted hH L hL)
  obtain ⟨Y, q, hY, Q, Q', ⟨_⟩, hQ⟩ := exists_dualityCover_tuplesDeRham X hq (Labels.{u} 0)
  obtain ⟨ι, G, hG, hc, hgen⟩ := exists_inducedGenerators hq hY
  have hact (i : ι) (n : ℤ) (M : C) (hM : factorsFiniteSums.{u} C M) :
      factorsFiniteSums.{u} C ((T₁.obj (J.obj ((G i)⟦n⟧))).obj M) := by
    obtain ⟨P, P', _, ψ, hψ⟩ := hG i n
    exact hb.factorsFiniteSums_obj hH hI hone hθ hY (P' := P') hψ ⟨0⟩ V V' (hJ _) hHd hη hM
  have hadj (i : ι) (n : ℤ) (M : C) (hM : factorsFiniteSums.{u} C M) :
      factorsFiniteSums.{u} C ((R (J.obj ((G i)⟦n⟧))).obj M) := by
    obtain ⟨P, P', _, ψ, hψ⟩ := hG i n
    exact hb.factorsFiniteSums_rightAdjoint hH hI hone hθ hY hQ (P' := P') (Q' := Q') hψ ⟨0⟩ V V'
      (hJ _) hHd hη (adj _) hM
  have := ClassicalLanglands.isNoetherian_left_of_smooth (X := X)
  refine (exists_toIterate_single_eq_zero (T := J ⋙ T₁) (R := fun N => R (J.obj N))
    (Vanishing.hasNoetherianHomology_halfTwisted hH L)
    (fun Z hZ => hgen' Z fun i n => hZ _ (ObjectProperty.le_shift _ n _ (hc' i))) hc hgen
    (fun N => adj (J.obj N)) (fun i M hM => (factorsFiniteSums.{u} C).prop_of_iso
      (((J ⋙ T₁).mapIso ((shiftFunctorZero D ℤ).app (G i))).app M) (hact i 0 M hM))
    hadj h₀ h₁ hW hne hs hm hv ht E hy).imp fun _ h n hn => toIterate_poleMap_comp adj (h n hn)

end SatakeTheory.CoarseFunctor

end
