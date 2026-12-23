import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.CoverCoefficient
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.LocalRightAdjoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.CoverProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.EventuallyOrthogonal
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.GeneratingOpens

/-!
# Systems of sheaves on products

Let `P` be a system of compact sheaves on a prestack `T`, indexed by the integers, and `U ⟶ T` an
affine inclusion.  The system shrinks off `U` if every map from a term to a sheaf that vanishes on
`U` is zero on a lower term.  Exterior products of such systems are such systems: a sheaf on a
product that vanishes where both factors are in the given opens is an extension of sheaves that
vanish where one factor is, and maps from an exterior product to such a sheaf are maps from one
factor to a sheaf of coefficients.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.IsAffineInclusion`: affine inclusions of prestacks.
* `SatakeTheory.CoarseFunctor.ShrinksOff`: systems that shrink off an affine inclusion.
* `SatakeTheory.CoarseFunctor.exists_coefficient`: the sheaves of coefficients.
* `SatakeTheory.CoarseFunctor.ShrinksOff.exterior`: exterior products of two systems.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat InfinityCat.Operators
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
  CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick
open CategoryTheory.Limits (IsZero)
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- A map of prestacks that on points is an affine left fibration and a monomorphism, for example
the inclusion of the de Rham prestack of an affine open. -/
structure IsAffineInclusion {k : Type u} [CommRing k] {U T : Prestack k} (j : U ⟶ T) : Prop where
  leftFibrations : SSet.leftFibrations (Hom.points j)
  isAffineMorphism : IsAffineMorphism (Hom.points j)
  mono : Mono (Hom.points j)

variable {k : Type u} [Field k] {U V S T : Prestack k} {j : U ⟶ T}

/-- Affine inclusions are kept by base change. -/
theorem IsAffineInclusion.of_isPullback (hj : IsAffineInclusion j) {f : S ⟶ T} {a : V ⟶ U}
    {i : V ⟶ S} (sq : IsPullback (Hom.points a) (Hom.points i) (Hom.points j) (Hom.points f)) :
    IsAffineInclusion i := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base T
  exact ⟨MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) sq
      hj.leftFibrations,
    hj.isAffineMorphism.of_isPullback_over hj.leftFibrations T.property
      (by rw [Hom.points_proj f]; exact S.property) sq,
    MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms SSet.{u + 1}) sq hj.mono⟩

/-- Composites of affine inclusions are affine inclusions. -/
theorem IsAffineInclusion.comp (hj : IsAffineInclusion j) {f : T ⟶ S} (hf : IsAffineInclusion f) :
    IsAffineInclusion (j ≫ f) := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base T
  have := pointSlice.quasicategory_base S
  have := hj.mono
  have := hf.mono
  exact ⟨(SSet.leftHornInclusions.{u + 1}.rlp).comp_mem _ _ hj.leftFibrations hf.leftFibrations,
    hj.isAffineMorphism.comp hf.isAffineMorphism, mono_comp (Hom.points j) (Hom.points f)⟩

variable [CharZero k] [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

variable (hm) in
/-- **Pushforward along an affine inclusion** is fully faithful and satisfies the projection
formula. -/
theorem IsAffineInclusion.exists_pushforward (hj : IsAffineInclusion j) :
    ∃ (R : ColoursQCoh hm U ⥤ ColoursQCoh hm T) (adj : pullbackColourMap hm j ⊣ R),
      R.Full ∧ R.Faithful ∧ ∀ B A, IsIso (adj.projectionMap B A) := by
  obtain ⟨R, adj, h⟩ := exists_affineProjection hm j hj.leftFibrations hj.isAffineMorphism
  have := hj.mono
  obtain ⟨hR⟩ := nonempty_fullyFaithful_of_mono j hj.leftFibrations hj.isAffineMorphism adj
  exact ⟨R, adj, hR.full, hR.faithful, h⟩

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftRightColours
  isTriangulatedRightColours commShiftPullback isTriangulated_pullbackColourMap
  isTriangulatedColours hasCoproductsColours preservesCoproducts_tensorRight
  Tori.preservesCoproducts_pullbackColourMap

/-- Prestacks with a perfect cover have compact generators. -/
theorem IsPerfectCover.hasCompactGenerators {q : V ⟶ T} (hq : IsPerfectCover q) :
    HasCompactGenerators.{u} (ColoursQCoh hm T) := by
  have : (pullbackColourMap hm q).IsRightAdjoint :=
    isRightAdjoint_colourPullback hm hq.isUniversallyLeftAdjointable
  obtain ⟨L, x, hx, hdet⟩ := exists_dualisable_generators hm hq.isPerfectArtinStack
  refine HasCompactGenerators.of_conservative (A := PUnit.{u + 1})
    (fun _ => Adjunction.ofIsRightAdjoint (pullbackColourMap hm q))
    (fun M hM => hq.isZero hm (hM PUnit.unit)) fun _ =>
      ⟨locallySmallColours hm hq.isPerfectArtinStack, L, x, fun l => ?_, hdet⟩
  obtain ⟨P, ⟨_⟩⟩ := hx l 0
  exact (factorsFiniteSums _).prop_of_iso ((shiftFunctorZero _ ℤ).app _)
    (factorsFiniteSums_of_exactPairing hq.isPerfectArtinStack ((x l)⟦(0 : ℤ)⟧) P)

section Product

variable {W Y Y' Z : Prestack k} {w : Z ⟶ W} {p : Z ⟶ T} {q : Y ⟶ T} {a : V ⟶ U} {i : V ⟶ Z}

/-- **Coefficients of a sheaf that vanishes over an open** vanish on this open. Here `K` is a sheaf
on the product of `T` and `W`, and its coefficients `E` on `T` represent the maps to `K` from
exterior products with a compact sheaf on `W`. -/
theorem IsAffineInclusion.isZero_of_couniversal (hj : IsAffineInclusion j)
    (sq : IsPullback (Hom.points a) (Hom.points i) (Hom.points j) (Hom.points p))
    (hq : IsPerfectCover q) (hZ : IsIso (prod.lift w p)) {L : ColoursQCoh hm W}
    (hL : factorsFiniteSums.{u} (ColoursQCoh hm W) L) {E : ColoursQCoh hm T} {K : ColoursQCoh hm Z}
    {θ : (pullbackColourMap hm p).obj E ⊗ (pullbackColourMap hm w).obj L ⟶ K}
    (hθ : ∀ U, Function.Bijective fun φ : U ⟶ E => (pullbackColourMap hm p).map φ ▷ _ ≫ θ)
    (hK : IsZero ((pullbackColourMap hm i).obj K)) : IsZero ((pullbackColourMap hm j).obj E) := by
  obtain ⟨R, adj, _, _, hR⟩ := hj.exists_pushforward hm
  obtain ⟨R', adj', _, _, hR'⟩ := (hj.of_isPullback sq).exists_pushforward hm
  obtain ⟨e, -, -, he⟩ := exists_baseChangeSquare hm j hj.leftFibrations hj.isAffineMorphism p
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)) sq
  have := he adj adj' (𝟙_ _)
  let N := R.obj (𝟙_ _)
  have h₀ : IsZero ((pullbackColourMap hm p).obj N ⊗ K) := by
    have := hR' K ((pullbackColourMap hm a).obj (𝟙_ _))
    have : R'.Additive := adj'.right_adjoint_additive
    exact (R'.map_isZero ((MonoidalCategory.tensorRight _).map_isZero hK)).of_iso (whiskerRightIso
      (asIso (adj.exchangeMap adj' e.hom (𝟙_ _))) K ≪≫ β_ _ _ ≪≫ asIso (adj'.projectionMap K _))
  have h₁ : IsZero (N ⊗ E) := by
    have h₂ := bijective_tensorArrow_of_isPerfectCover hq hZ hL hθ N (N ⊗ E)
    exact (IsZero.iff_id_eq_zero _).2 (h₂.1 (h₀.eq_of_tgt _ _))
  have := hR E (𝟙_ _)
  have h₂ : IsZero (R.obj ((pullbackColourMap hm j).obj E)) :=
    h₁.of_iso (R.mapIso (ρ_ _).symm ≪≫ (asIso (adj.projectionMap E (𝟙_ _))).symm ≪≫ β_ _ _)
  exact (IsZero.iff_id_eq_zero _).2 (R.map_injective (h₂.eq_of_src _ _))

variable (hq : IsPerfectCover q) {q' : Y' ⟶ W} (hq' : IsPerfectCover q')
  (hZ : IsIso (prod.lift w p)) {L : ColoursQCoh hm W}
  (hL : factorsFiniteSums.{u} (ColoursQCoh hm W) L)

include hq hq' hZ hL in
/-- **Coefficients exist**: exterior products with a compact sheaf have a right adjoint that
preserves coproducts. -/
theorem exists_coefficient :
    ∃ (R : ColoursQCoh hm Z ⥤ ColoursQCoh hm T)
      (_ : pullbackColourMap hm p ⋙
        MonoidalCategory.tensorRight ((pullbackColourMap hm w).obj L) ⊣ R),
      ∀ J : Type u, Limits.PreservesColimitsOfShape (Discrete J) R := by
  obtain ⟨_, ι, G, hG, hdet⟩ := hq.hasCompactGenerators (hm := hm)
  have h := ((hq'.prodMap hq).comp_isIso (inv (prod.lift w p))).hasCompactGenerators (hm := hm)
  have := h.1
  have := isLeftAdjoint_of_compact_generators (F := pullbackColourMap hm p ⋙
    MonoidalCategory.tensorRight ((pullbackColourMap hm w).obj L)) G hG hdet
  exact ⟨_, Adjunction.ofIsLeftAdjoint _,
    preservesCoproducts_of_isPerfectCover hq hZ hL (Adjunction.ofIsLeftAdjoint _)⟩

omit hL in
include hq hq' hZ in
/-- **Exterior products with compact sheaves**: if the sheaves that vanish on an open are eventually
orthogonal to a system, then the sheaves on a product that vanish over this open are eventually
orthogonal to its exterior products. -/
theorem IsAffineInclusion.eventuallyOrthogonal_exterior (hj : IsAffineInclusion j)
    (sq : IsPullback (Hom.points a) (Hom.points i) (Hom.points j) (Hom.points p))
    {P : ℤ ⥤ ColoursQCoh hm T} (hP : ∀ K, IsZero ((pullbackColourMap hm j).obj K) →
      eventuallyOrthogonal P K) {L : ℤ ⥤ ColoursQCoh hm W}
    (hL : ∀ n, factorsFiniteSums.{u} (ColoursQCoh hm W) (L.obj n)) {K : ColoursQCoh hm Z}
    (hK : IsZero ((pullbackColourMap hm i).obj K)) :
    eventuallyOrthogonal (P ⋙ pullbackColourMap hm p ⊗ L ⋙ pullbackColourMap hm w) K := by
  refine eventuallyOrthogonal_tensor fun n => ?_
  obtain ⟨R, adj, -⟩ := exists_coefficient hq hq' hZ (hL n)
  have hθ : ∀ U, Function.Bijective fun φ : U ⟶ R.obj K => (pullbackColourMap hm p).map φ ▷ _ ≫
      adj.counit.app K := fun U => (adj.homEquiv U K).symm.bijective
  exact ⟨R.obj K, adj.counit.app K, hP _ (hj.isZero_of_couniversal sq hq hZ (hL n) hθ hK),
    fun U => (hθ U).2⟩

end Product

section Intersection

variable {V₁ V₂ : Prestack k} {i₁ : V₁ ⟶ T} {i₂ : V₂ ⟶ T} {b₁ : V ⟶ V₁} {b₂ : V ⟶ V₂}

/-- **Intersections**: if the sheaves that vanish on one of two opens are eventually orthogonal to a
system, so are the sheaves that vanish on their intersection. -/
theorem IsAffineInclusion.eventuallyOrthogonal_of_isPullback (h₁ : IsAffineInclusion i₁)
    (sq : IsPullback (Hom.points b₁) (Hom.points b₂) (Hom.points i₁) (Hom.points i₂))
    {P : ℤ ⥤ ColoursQCoh hm T}
    (hP₁ : ∀ K, IsZero ((pullbackColourMap hm i₁).obj K) → eventuallyOrthogonal P K)
    (hP₂ : ∀ K, IsZero ((pullbackColourMap hm i₂).obj K) → eventuallyOrthogonal P K)
    {K : ColoursQCoh hm T} (hK : IsZero ((pullbackColourMap hm (b₁ ≫ i₁)).obj K)) :
    eventuallyOrthogonal P K := by
  obtain ⟨R, adj, _, _, -⟩ := h₁.exists_pushforward hm
  obtain ⟨R', adj', _, _, -⟩ := (h₁.of_isPullback sq).exists_pushforward hm
  obtain ⟨e, -, -, he⟩ := exists_baseChangeSquare hm i₁ h₁.leftFibrations h₁.isAffineMorphism i₂
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)) sq
  let F := pullbackColourMap hm i₁
  have he' := he adj adj' (F.obj K)
  have : R'.Additive := adj'.right_adjoint_additive
  have hK' : IsZero ((pullbackColourMap hm b₁).obj (F.obj K)) :=
    hK.of_iso ((pullbackColourMapComp hm b₁ i₁).app K)
  have hi : IsIso (F.map (adj.unit.app K)) :=
    IsIso.of_isIso_fac_right (hh := IsIso.id _) (adj.left_triangle_components K)
  obtain ⟨C, f, g, hT⟩ := Pretriangulated.distinguished_cocone_triangle₁ (adj.unit.app K)
  have hC : IsZero (F.obj C) :=
    (Pretriangulated.Triangle.isZero₁_iff_isIso₂ _ (F.map_distinguished _ hT)).2 hi
  exact eventuallyOrthogonal_obj₂ hT (hP₁ _ hC) (hP₂ _ ((R'.map_isZero hK').of_iso
    (@asIso _ _ _ _ _ he')))

end Intersection

/-- Let `T` have a perfect cover. A system of compact sheaves on `T` *shrinks off* the source of an
affine inclusion if every map from a term to a sheaf that vanishes there is zero on a lower term. -/
structure ShrinksOff (j : U ⟶ T) (P : ℤ ⥤ ColoursQCoh hm T) : Prop where
  exists_isPerfectCover : ∃ (Y : Prestack k) (q : Y ⟶ T), IsPerfectCover q
  isAffineInclusion : IsAffineInclusion j
  factorsFiniteSums (n : ℤ) : factorsFiniteSums.{u} (ColoursQCoh hm T) (P.obj n)
  eventuallyOrthogonal (K : ColoursQCoh hm T) (hK : IsZero ((pullbackColourMap hm j).obj K)) :
    eventuallyOrthogonal P K

/-- Systems that shrink off are invariant under isomorphisms. -/
theorem ShrinksOff.of_iso {P P' : ℤ ⥤ ColoursQCoh hm T} (hP : ShrinksOff j P) (e : P ≅ P') :
    ShrinksOff j P' :=
  ⟨hP.exists_isPerfectCover, hP.isAffineInclusion,
    fun n => (CompactThick.factorsFiniteSums _).prop_of_iso (e.app n) (hP.factorsFiniteSums n),
    fun K hK => eventuallyOrthogonal_of_iso e (hP.eventuallyOrthogonal K hK)⟩

section Exterior

variable {W Z U' V₁ V₂ : Prestack k} {w : Z ⟶ W} {p : Z ⟶ T} {j' : U' ⟶ W} {i₁ : V₁ ⟶ Z}
  {a₁ : V₁ ⟶ U} {i₂ : V₂ ⟶ Z} {a₂ : V₂ ⟶ U'} {i : V ⟶ Z} {b₁ : V ⟶ V₁} {b₂ : V ⟶ V₂}

/-- **Exterior products** of systems that shrink off affine inclusions shrink off the product. -/
theorem ShrinksOff.exterior {P : ℤ ⥤ ColoursQCoh hm T} {L : ℤ ⥤ ColoursQCoh hm W}
    (hP : ShrinksOff j P) (hL : ShrinksOff j' L) (hZ : IsIso (prod.lift w p))
    (sq₁ : IsPullback (Hom.points a₁) (Hom.points i₁) (Hom.points j) (Hom.points p))
    (sq₂ : IsPullback (Hom.points a₂) (Hom.points i₂) (Hom.points j') (Hom.points w))
    (sq : IsPullback (Hom.points b₁) (Hom.points b₂) (Hom.points i₁) (Hom.points i₂))
    (hi : b₁ ≫ i₁ = i) :
    ShrinksOff i (P ⋙ pullbackColourMap hm p ⊗ L ⋙ pullbackColourMap hm w) := by
  subst hi
  obtain ⟨Y, q, hq⟩ := hP.exists_isPerfectCover
  obtain ⟨Y', q', hq'⟩ := hL.exists_isPerfectCover
  have hi₁ := hP.isAffineInclusion.of_isPullback sq₁
  have hi₂ := hL.isAffineInclusion.of_isPullback sq₂
  have hZ' : IsIso (prod.lift p w) := by
    rw [show prod.lift p w = prod.lift w p ≫ (prodSwap W T).hom from prod.hom_ext
      (by simp only [prodSwap, Category.assoc, prod.lift_fst, prod.lift_snd])
      (by simp only [prodSwap, Category.assoc, prod.lift_fst, prod.lift_snd])]
    infer_instance
  refine ⟨⟨_, _, (hq'.prodMap hq).comp_isIso (inv (prod.lift w p))⟩,
    (hi₂.of_isPullback sq.flip).comp hi₁, fun n => ?_, fun K hK =>
      hi₁.eventuallyOrthogonal_of_isPullback sq
        (fun K hK => hP.isAffineInclusion.eventuallyOrthogonal_exterior hq hq' hZ sq₁
          hP.eventuallyOrthogonal hL.factorsFiniteSums hK)
        (fun K hK => eventuallyOrthogonal_of_iso (β_ _ _)
          (hL.isAffineInclusion.eventuallyOrthogonal_exterior hq' hq hZ' sq₂
            hL.eventuallyOrthogonal hP.factorsFiniteSums hK)) hK⟩
  obtain ⟨R, adj, hR⟩ := exists_coefficient hq hq' hZ (hL.factorsFiniteSums n)
  have : R.Additive := adj.right_adjoint_additive
  exact factorsFiniteSums_obj adj (hP.factorsFiniteSums n)

end Exterior

end SatakeTheory.CoarseFunctor
