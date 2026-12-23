import Canon.Lemmas.LanglandsTheory.Tori.Proofs.RankInputs
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.SpreadPresentable
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.SplitStrata
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.ColocalArrows
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SpreadGeneration
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.CocontinuousAdjoint
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.SpreadProjection
import Canon.Lemmas.SatakeTheory.Tori.Mates.ProjectionSums
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.SectionCoproducts

/-!
# Pushforward from the spread prestack of a reductive group

Let `p` be the projection of the spread prestack `B_{X^J}` to the tuples of points, for the
classifying stack `B` of a connected reductive group.  Pushforward along `p` preserves small
colimits and satisfies the projection formula.  For there is a map `σ` to `B_{X^J}`, the restriction
of local systems, such that pushforwards along `σ` and `σ ≫ p` satisfy it.  So it holds for
pushforwards along `σ`, and for their retracts.  On every stratum the sheaves are such retracts.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.CoarseFunctor.exists_pushforward_spreadProj`: pushforward.
* `SatakeTheory.CoarseFunctor.isIso_projectionMapRight_reductive`: the projection formula for colours.
* `SatakeTheory.CoarseFunctor.exists_cocontinuous_pushforward_reductive`: the adjoint of
  infinity-categories.
* `SatakeTheory.CoarseFunctor.isColocal_whiskerRight_reductive`: arrows that the adjoint inverts.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory DerivedGeometry InfinityCat
  InfinityCat.Operators LanglandsStatement LanglandsSpectral DerivedGeometry.Prestack
  SymmetricMonoidalInfinityCategory SatakeTheory.Tori LanglandsTheory.Kashiwara
  LanglandsSpectral.RankOne DerivedGeometry.ClassicalPrestack

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {B : Prestack k} {J : Type u} [Finite J]

section

variable (hB : IsDerivedStack B.obj) (hI : SplitsInvariants B)
  [(sheafPullback (spreadProj X B J)).IsLeftAdjoint] {T : Prestack k}
  {σ : T ⟶ spreadPrestack X B J} (hσ : HasPerfectFibres σ)
  (hq : HasPerfectFibres (σ ≫ spreadProj X B J)) {s : tuplesDeRham X J ⟶ T}
  (hs : s ≫ σ ≫ spreadProj X B J = 𝟙 _)

include hB hI hσ hq hs

/-- A morphism from the unit to a pushforward that splits on the strata. -/
theorem exists_isSplitMono_of_strata {G : sheafColours T ⥤ sheafColours (spreadPrestack X B J)}
    (adj : LanglandsSpectral.colourPullback σ ⊣ G) :
    ∃ (A : sheafColours (spreadPrestack X B J)) (_ : 𝟙_ _ ≅ A) (Y : sheafColours T)
      (u : A ⟶ G.obj Y), ∀ (r : Setoid J) (V : qcohHo.obj (op (spreadPrestack X B J))),
        AcyclicOver (spreadProj X B J ≫ tuplesToPower X J) (avoidingOn X J r) V →
        (∀ s : Setoid J, r < s → Limits.IsZero ((restrictTo (spreadProj X B J ≫ tuplesToPower X J)
          (cutOut_constantOn s)).obj V)) → IsSplitMono (u ▷ (toSheafColours _).obj V) := by
  have := quasicategory_dgAlgebra k
  let K := toSheafColours (tuplesDeRham X J)
  let K' := toSheafColours (spreadPrestack X B J)
  have : K.IsEquivalence := isEquivalence_underlyingToColours _
  have : K'.IsEquivalence := isEquivalence_underlyingToColours _
  have : (toSheafColours T).IsEquivalence := isEquivalence_underlyingToColours _
  let A := (sheafPullback (spreadProj X B J)).obj (K.objPreimage (𝟙_ _))
  let κ : K ⋙ LanglandsSpectral.colourPullback (spreadProj X B J) ≅
      sheafPullback (spreadProj X B J) ⋙ K' :=
    underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback _)
  let κ' : K' ⋙ LanglandsSpectral.colourPullback σ ≅ sheafPullback σ ⋙ toSheafColours T :=
    underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback _)
  obtain ⟨R, ⟨a₀⟩, -⟩ := exists_cocontinuous_pushforward_of_perfect_fibres σ hσ
    (quasicategory_qcoh _) (quasicategory_qcoh _)
  let a : sheafPullback σ ⊣ (SSet.hoFunctor.map R.hom).toFunctor := a₀.homotopyCategoryAdjunction
  let M := (sheafPullback σ).obj A
  obtain ⟨φ, -⟩ := exists_iso_of_universal_counit adj _ (bijective_transport_counit a κ' M)
  have : IsSplitMono ((sheafPullback σ).map (a.unit.app A)) :=
    ⟨⟨a.counit.app M, a.left_triangle_components A⟩⟩
  refine ⟨K'.obj A, Functor.Monoidal.εIso _ ≪≫
    (LanglandsSpectral.colourPullback (spreadProj X B J)).mapIso (K.objObjPreimageIso _).symm ≪≫
      κ.app _, (toSheafColours T).obj M, K'.map (a.unit.app A) ≫ φ.hom, fun r V hV hV' => ?_⟩
  have := isSplitMono_map_stratum X hB hI hσ hq hs (a.counit.app M)
    (fun Z => (a.homEquiv Z M).symm.bijective) (a.unit.app A) r
  have := Fintype.ofFinite J
  have := isSplitMono_whiskerRight_of_stratum hV hV' (a.unit.app A)
  rw [comp_whiskerRight]
  infer_instance

/-- **The projection formula for the spread prestack.** -/
theorem isIso_projectionMapRight_spreadProj
    {G : sheafColours (spreadPrestack X B J) ⥤ sheafColours (tuplesDeRham X J)}
    (adj : LanglandsSpectral.colourPullback (spreadProj X B J) ⊣ G)
    (V : sheafColours (spreadPrestack X B J)) (N : sheafColours (tuplesDeRham X J)) :
    IsIso (adj.projectionMapRight V N) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let p := spreadProj X B J
  obtain ⟨G', adj', h'⟩ := exists_colourPullback_adjunction σ hσ
  obtain ⟨H, adjH, hH⟩ := exists_colourPullback_adjunction (σ ≫ p) hq
  obtain ⟨A, i, Y, u, hu⟩ := exists_isSplitMono_of_strata hB hI hσ hq hs adj'
  let e : LanglandsSpectral.colourPullback p ⋙ LanglandsSpectral.colourPullback σ ≅
    LanglandsSpectral.colourPullback (σ ≫ p) := pullbackColourMapComp hm σ p
  have : NatTrans.IsMonoidal e.hom :=
    inferInstanceAs (NatTrans.IsMonoidal (pullbackColourMapComp hm σ p).hom)
  refine isIso_projectionMapRight_of_strata hm (p ≫ tuplesToPower X J) p adj N u (fun V _ => ?_)
    hu V
  have := h' Y V
  have := hH (Y ⊗ (LanglandsSpectral.colourPullback σ).obj V) N
  have := h' (Y ⊗ (LanglandsSpectral.colourPullback σ).obj V)
    ((LanglandsSpectral.colourPullback p).obj N)
  exact isIso_projectionMapRight_of_isSplitMono adj adj' adjH e i u V N

end

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {η : classifyingPoints k H ⟶ B.obj}
  (hη : IsClassifyingStack k H η) (hH : HopfAlgebra.IsReductive k H) [Nonempty J]
include hη hH

omit [SmoothOfRelativeDimension 1 X.hom] in
/-- **Pushforward along the projection of the spread prestack** exists. -/
theorem exists_pushforward_spreadProj [SSet.Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k)) :
    ∃ G, Nonempty (InfinityCat.Adjunction (qcatPullback hq (spreadProj X B J)) G) := by
  obtain ⟨hX₀, hX⟩ := exists_isPresentable_qcoh_tuplesDeRham X J
  have := Fintype.ofFinite J
  have : SSet.Quasicategory ((spreadSheaves X B).obj (ULift.up ⟨J⟩)) := quasicategory_qcoh _
  have hY := isPresentable_spreadSheaves X hη hH (ULift.up ⟨J⟩)
  exact exists_adjunction_of_overObjects _ (exists_isStronglyFinal_overObjects hX
    (hasSmallFillers_of_locallySmall hY.2.1) _ ((preservesSmallColimits_iff _).1
      (preservesSmallColimits_underlyingPullback_field (spreadProj X B J))))

variable [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
  (hL : IsPerfectArtinStack (localSystems X B))
include hL

/-- **The projection formula for the spread prestack of a reductive group.** -/
theorem isIso_projectionMapRight_reductive
    {G : sheafColours (spreadPrestack X B J) ⥤ sheafColours (tuplesDeRham X J)}
    (adj : LanglandsSpectral.colourPullback (spreadProj X B J) ⊣ G)
    (V : sheafColours (spreadPrestack X B J)) (N : sheafColours (tuplesDeRham X J)) :
    IsIso (adj.projectionMapRight V N) := by
  have : Algebra.Smooth k H := hH.1
  have : Algebra.FiniteType k H := inferInstance
  have := quasicategory_dgAlgebra k
  obtain ⟨-, w, -⟩ := LanglandsTheory.exists_trivialLocalSystem X η
  obtain ⟨_, ⟨a⟩⟩ := exists_pushforward_spreadProj (X := X) (J := J) hη hH
    (isCoCartesianFamily_moduleFamilyProj k)
  have : (sheafPullback (spreadProj X B J)).IsLeftAdjoint :=
    a.homotopyCategoryAdjunction.isLeftAdjoint
  refine isIso_projectionMapRight_spreadProj hη.2.1 (splitsInvariants_classifyingStack hH hη)
    (hasPerfectFibres_restrictToTuple X hη hL J)
    (hasPerfectFibres_restrictToTuple_spreadProj X hL J) (s := prod.lift (toPoint _ ≫ w) (𝟙 _)) ?_
    adj V N
  rw [restrictToTuple_comp_spreadProj]
  exact prod.lift_snd _ _

/-- **Colocal arrows of sheaves on the spread prestack** may be multiplied by crystals on the tuples
of points. -/
theorem isColocal_whiskerRight_reductive {V V' : sheafColours (spreadPrestack X B J)} {e : V ⟶ V'}
    (he : IsColocal (LanglandsSpectral.colourPullback (spreadProj X B J)) e)
    (N : sheafColours (tuplesDeRham X J)) :
    IsColocal (LanglandsSpectral.colourPullback (spreadProj X B J))
      (e ▷ (LanglandsSpectral.colourPullback (spreadProj X B J)).obj N) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨_, ⟨a⟩⟩ := exists_pushforward_spreadProj (X := X) (J := J) hη hH hq
  have := isLeftAdjoint_colourFunctor
    (Prestack.isSymmetricMonoidalFunctor_pullback hq (spreadProj X B J)) a
  have h := isIso_projectionMapRight_reductive (J := J) hη hH hL (Adjunction.ofIsLeftAdjoint _)
  have := h V N
  have := h V' N
  exact he.whiskerRight (Adjunction.ofIsLeftAdjoint _) N

/-- **Pushforward from the spread prestack of a reductive group** preserves small colimits and
satisfies the projection formula. -/
theorem exists_cocontinuous_pushforward_reductive [SSet.Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k)) :
    ∃ (G : underlyingQCat (qcohMonoidal hq (spreadPrestack X B J)) ⟶
        underlyingQCat (qcohMonoidal hq (tuplesDeRham X J)))
      (adj : InfinityCat.Adjunction (qcatPullback hq (spreadProj X B J)) G),
      SSet.PreservesSmallColimits.{u} G.hom ∧ SatisfiesProjectionFormula
        (Prestack.isSymmetricMonoidalFunctor_pullback hq (spreadProj X B J)) adj := by
  obtain ⟨G, ⟨a⟩⟩ := exists_pushforward_spreadProj (X := X) (J := J) hη hH hq
  have := isLeftAdjoint_colourFunctor
    (Prestack.isSymmetricMonoidalFunctor_pullback hq (spreadProj X B J)) a
  let adj := CategoryTheory.Adjunction.ofIsLeftAdjoint
    (LanglandsSpectral.colourPullback (spreadProj X B J))
  have h := isIso_projectionMapRight_reductive hη hH hL adj
  refine ⟨G, a, preservesSmallColimits_of_hoFunctor a (isStableCategory_qcoh _)
    (isStableCategory_qcoh _) (isCocomplete_qcoh _) (isCocomplete_qcoh _) fun I => ?_,
    satisfiesProjectionFormula_of_isIso_projectionMap _ a adj fun N V => ?_⟩
  · have : ∀ Y : Prestack k, (toSheafColours Y).IsEquivalence := fun Y =>
      isEquivalence_underlyingToColours _
    have : ∀ Y : Prestack k, Limits.HasColimitsOfShape (Discrete I) (qcohHo.obj (op Y)) :=
      fun Y => hasCoproducts_hoFunctor_qcoh Y I
    have : ∀ Y : Prestack k, Limits.HasColimitsOfShape (Discrete I) (sheafColours Y) := fun Y =>
      Adjunction.hasColimitsOfShape_of_equivalence (toSheafColours Y).inv
    have : ∀ (Y : Prestack k) (V : sheafColours Y),
      Limits.PreservesColimitsOfShape (Discrete I) (tensorLeft V) := fun Y V =>
        preservesCoproducts_tensorLeft (hq := hq) V I
    let := RankOne.preadditiveColours hq (spreadPrestack X B J)
    have : Limits.HasZeroMorphisms (sheafColours (spreadPrestack X B J)) :=
      inferInstanceAs (Limits.HasZeroMorphisms (RankOne.ColoursQCoh hq (spreadPrestack X B J)))
    have := preservesColimitsOfShape_of_projectionMapRight adj I
    let g : qcohHo.obj (op (spreadPrestack X B J)) ⥤ qcohHo.obj (op (tuplesDeRham X J)) :=
      (SSet.hoFunctor.map G.hom).toFunctor
    let a' : sheafPullback (spreadProj X B J) ⊣ g := a.homotopyCategoryAdjunction
    let κ : toSheafColours (tuplesDeRham X J) ⋙
        LanglandsSpectral.colourPullback (spreadProj X B J) ≅
          sheafPullback (spreadProj X B J) ⋙ toSheafColours (spreadPrestack X B J) :=
      underlyingToColoursIso (Prestack.isSymmetricMonoidalFunctor_pullback hq _)
    have h' := preservesColimitsOfShape_of_equivalences (J := Discrete I) a' adj κ
    exact h'
  · have := h V N
    rwa [adj.projectionMapRight_eq, isIso_comp_left_iff, isIso_comp_right_iff] at this

end SatakeTheory.CoarseFunctor
