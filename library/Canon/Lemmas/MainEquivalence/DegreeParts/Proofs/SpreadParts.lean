import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.DegreePart

/-!
# Parts of the functions near tuples of points

Let `f : W' ⟶ V × T` be a map to a product of classifying stacks such that `W'_{X^ι}` is affine over
`(V × T)_{X^ι}`.  The functions on `W'_{X^ι}` have a part for every line bundle on `(V × T)_{X^ι}`,
and over the tuples of distinct points indexed by a quotient of `ι` it restricts to the part for the
restriction of the line bundle.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `MainEquivalence.exists_isDegreePart_spreadMap`: the parts exist.
* `MainEquivalence.IsDegreePart.stratum`: they restrict to the strata.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

open MonoidalCategory in
/-- Invertible classes are those of dualisable sheaves. -/
theorem unit_mem_dualisableClasses {Y : Prestack k} (ℓ : (SheafClasses Y)ˣ) :
    (ℓ : SheafClasses Y) ∈ dualisableClasses Y := by
  obtain ⟨o, ho⟩ := exists_toSkeleton_eq fun _ : Unit => (ℓ : SheafClasses Y)
  obtain ⟨o', ho'⟩ := exists_toSkeleton_eq fun _ : Unit =>
    ((ℓ⁻¹ : (SheafClasses Y)ˣ) : SheafClasses Y)
  obtain ⟨i⟩ : Nonempty (𝟙_ (sheafColours Y) ≅ o () ⊗ o' ()) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1
      (by rw [Skeleton.toSkeleton_tensorObj, ho, ho', ℓ.mul_inv]; rfl)
  obtain ⟨j⟩ : Nonempty (o' () ⊗ o () ≅ 𝟙_ (sheafColours Y)) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1
      (by rw [Skeleton.toSkeleton_tensorObj, ho, ho', ℓ.inv_mul]; rfl)
  exact ⟨o (), o' (), ⟨(ExactPairing.exists_of_tensorIso i j).choose⟩, ho ()⟩

/-- Maps with perfect fibres have a pushforward of sheaves. -/
theorem isLeftAdjoint_of_hasPerfectFibres {Y W : Prestack k} {f : Y ⟶ W} (hf : HasPerfectFibres f) :
    (sheafPullback f).IsLeftAdjoint := by
  have := quasicategory_dgAlgebra k
  obtain ⟨_, ⟨a⟩, -⟩ := exists_cocontinuous_pushforward_of_perfect_fibres f hf
    (isStableCategory_qcoh Y).quasicategory (isStableCategory_qcoh W).quasicategory
  exact a.homotopyCategoryAdjunction.isLeftAdjoint

/-- Pushforwards along two maps give parts of the functions. -/
theorem exists_isDegreePart {Y' Y D : Prestack k} {f : Y' ⟶ Y} {p : Y ⟶ D}
    [(sheafPullback f).IsLeftAdjoint] [(sheafPullback p).IsLeftAdjoint] {ℓ : SheafClasses Y}
    (hℓ : ℓ ∈ dualisableClasses Y) :
    ∃ (c : qcohHo.obj (op Y)) (w : (sheafPullback f).obj c ⟶ Tori.unitSheaf Y'),
      IsDegreePart f p ℓ w := by
  obtain ⟨_, ⟨a⟩⟩ := exists_adjunction_tensorClass hℓ
  have := a.isLeftAdjoint
  let adj := Adjunction.ofIsLeftAdjoint (sheafPullback f)
  let adj' := Adjunction.ofIsLeftAdjoint (sheafPullback p ⋙ tensorClass ℓ)
  let b := (sheafPullback f).rightAdjoint.obj (Tori.unitSheaf Y')
  refine ⟨_, (sheafPullback f).map (adj'.counit.app b) ≫ adj.counit.app (Tori.unitSheaf Y'), _,
    Iso.refl _, fun N => ?_⟩
  refine Eq.mp (congrArg Function.Bijective (funext fun x => ?_))
    ((adj.homEquiv _ (Tori.unitSheaf Y')).symm.bijective.comp (adj'.homEquiv N b).symm.bijective)
  refine (congrArg _ (adj'.homEquiv_counit ..)).trans ((adj.homEquiv_counit ..).trans ?_)
  rw [Functor.map_comp, Category.assoc, Iso.refl_hom, Category.comp_id]

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {W' V T : Prestack k} {G H : Type u}
  [CommRing G] [HopfAlgebra k G] [ConnectedSpace (PrimeSpectrum G)] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {η : classifyingPoints k G ⟶ (prod V T).obj}
  (hη : IsClassifyingStack k G η) (hG : HopfAlgebra.IsReductive k G)
  (hW : IsPerfectArtinStack (localSystems X (prod V T))) {η' : classifyingPoints k H ⟶ V.obj}
  (hη' : IsClassifyingStack k H η') (hH : HopfAlgebra.IsReductive k H)
  (hV : IsPerfectArtinStack (localSystems X V)) {f : W' ⟶ prod V T} {ι κ : Type u} [Finite ι]
  [Nonempty ι] (hf : IsAffineMorphism (Hom.points (spreadMap X f ι)))

include hη hG hW hη' hH hV hf

/-- **The part of the functions near tuples of points** of the degree of a line bundle. -/
theorem exists_isDegreePart_spreadMap {ℓ : SheafClasses (spreadPrestack X (prod V T) ι)}
    (hℓ : ℓ ∈ dualisableClasses _) :
    ∃ (c : _) (w : (sheafPullback (spreadMap X f ι)).obj c ⟶ _),
      IsDegreePart (spreadMap X f ι) (spreadMap X (prod.fst V T) ι) ℓ w := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hp := hasCocontinuousPush_spreadMap hη hG hW hη' hH hV (prod.fst V T) (ι := ι) hm
  obtain ⟨_, ⟨a⟩, -⟩ := hp.exists_rightAdjoint
  have := a.isLeftAdjoint
  have := isLeftAdjoint_of_hasPerfectFibres (hasPerfectFibres_of_isAffineMorphism hf)
  exact exists_isDegreePart hℓ

/-- **Parts of the functions near tuples restrict to parts over the strata.** -/
theorem IsDegreePart.stratum (hT : IsDerivedStack T.obj) (hT' : IsPerfectArtinStack T) {φ : ι → κ}
    (hφ : Function.Surjective φ) {ℓ : SheafClasses (spreadPrestack X (prod V T) ι)}
    (hℓ : ℓ ∈ dualisableClasses _) {c : _}
    {w : (sheafPullback (spreadMap X f ι)).obj c ⟶ Tori.unitSheaf (spreadPrestack X W' ι)}
    (hw : IsDegreePart (spreadMap X f ι) (spreadMap X (prod.fst V T) ι) ℓ w) :
    IsDegreePart (distinctSpreadMap X f κ) (distinctSpreadMap X (prod.fst V T) κ)
      (pullbackClass (distinctSpreadInclusion X (prod V T) κ ≫ spreadDiagonal X (prod V T) φ) ℓ)
      (pullFunctions (stratum_spreadMap X f φ) w) := by
  have := hasFiniteProducts_prestack k
  have : Finite κ := .of_surjective φ hφ
  have := Fintype.ofFinite κ
  have hP := Limits.productIsProduct fun _ : κ => T
  obtain ⟨_, ⟨a⟩, -⟩ := exists_pushforward_of_perfect (isPerfectArtinStack_power hT' κ hP)
    (isPointwiseEquivalence_distinctSpread_prod X hη'.2.1 hT hP)
  have := a.isLeftAdjoint
  have hp := hasPerfectFibres_of_isAffineMorphism hf
  have := isLeftAdjoint_of_hasPerfectFibres hp
  let adj := Adjunction.ofIsLeftAdjoint (sheafPullback (spreadMap X f ι))
  have hY := isPullback_stratum_spreadMap X f hφ
  exact hw.pull (stratum_spreadMap X f φ) (stratum_spreadMap X (prod.fst V T) φ)
    hℓ (b := (sheafPullback (spreadMap X f ι)).rightAdjoint.obj
      (Tori.unitSheaf (spreadPrestack X W' ι))) (β := adj.counit.app _)
    (fun N => (adj.homEquiv N _).symm.bijective)
    (keepsCouniversal_eqToIso _ fun M η hη => couniversal_of_isPullback hp
      (leftFibrations_stratum X (prod V T) hφ) hY
        (ObjectProperty.hom_ext _ (Over.OverMorphism.ext hY.w)) rfl rfl
          (sheafPullback_square (stratum_spreadMap X f φ)) η hη)
    fun V => keepsCounits_spreadMap_stratum hη hG hW hη' hH hV (prod.fst _ T) hφ V

end MainEquivalence
