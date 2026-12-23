import Canon.Lemmas.MainEquivalence.Action.FiniteMaps
import Canon.Lemmas.MainEquivalence.Action.UniversalBases
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ProductForms

/-!
# Sections of families of bundles with connection

Let `S` be an affine prestack and let `d : Y ⟶ V` be an affine chart of a prestack, for example of
the de Rham prestack of a smooth affine scheme.  Let the sheaf `M` on `V` be induced from the chart,
as the differential operators are.  The tensor product of `M` with a family of bundles on `V` over
`S` is a direct summand of a sum of copies of `M`, and the maps from `M` to the family are finite
over the functions on `S` and on the chart.

## Main results

* `SatakeTheory.MainEquivalence.mem_closure_pulledFunction`: functions on products.
* `SatakeTheory.MainEquivalence.exists_dualBasis_tensor`: tensor products with induced sheaves.
* `SatakeTheory.MainEquivalence.exists_span_family`: maps from induced sheaves.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor
open SatakeTheory.Tori
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftLeftColours
  isTriangulatedLeftColours commShiftPullback isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k]

/-- The map from an affine prestack to the point is affine. -/
theorem isAffineMorphism_points_toPoint {U : Prestack k} {y : (dgPoints U : SSet.{u + 1}) _⦋0⦌}
    (hy : IsStronglyInitial y) : IsAffineMorphism (Hom.points (toPoint U)) := by
  have hT := isEquivalence_toAnimated k
  have := quasicategory_dgPoints (point k)
  exact isAffineMorphism_points_of_dgPointsMap _ (isAffineMorphism_dgPointsMap_of_isStronglyInitial
    hT (isPerfectArtinStack_pointPrestack k).1.2.1 (toPoint U)
    (leftFibrations_dgPointsMap _ U.property)
    ⟨_, (isEquivalence_dgPoints_fst hT U).isStronglyInitial_app hy⟩)

variable [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))
  {S V Y : Prestack k} {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w)
  {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)

include hw hy in
/-- **Functions on a product of affine prestacks** are sums of products of functions. -/
theorem mem_closure_pulledFunction (f : End (𝟙_ (ColoursQCoh hm (prod S Y)))) :
    f ∈ AddSubgroup.closure {z | ∃ (b : End (𝟙_ (ColoursQCoh hm Y)))
      (c : End (𝟙_ (ColoursQCoh hm S))),
        z = pulledFunction (pullbackColourMap hm (prod.fst S Y)) c ≫
          pulledFunction (pullbackColourMap hm (prod.snd S Y)) b} := by
  obtain ⟨z, hz⟩ := exists_isStronglyInitial_point (k := k)
  have hr : leftFibrations (Hom.points (toPoint Y)) := Y.property
  have hr' := isAffineMorphism_points_toPoint hy
  obtain ⟨R₀, adj₀, -⟩ := exists_affineProjection hm (toPoint Y) hr hr'
  obtain ⟨R, adj, -⟩ := exists_affineProjection hm (prod.fst S Y)
    (leftFibrations_points_prodFst S Y) (isAffineMorphism_points_prodFst hy S)
  obtain ⟨e, _, -, he⟩ := exists_baseChangeSquare hm (toPoint Y) hr hr' (toPoint S)
    (a := prod.snd S Y) (p' := prod.fst S Y) (toPoint_ext _ _)
    (DerivedPoint.isPullback_points_prod S Y).flip
  have := he adj₀ adj (𝟙_ _)
  have h := mem_formProducts_of_exchange adj₀ adj e.hom
    (f := fun c : End (𝟙_ (ColoursQCoh hm S)) => c) (K := 𝟙_ _) (fun t => ?_)
    (η (pullbackColourMap hm (prod.fst S Y)) ≫ f ≫ ε (pullbackColourMap hm (prod.snd S Y)))
  · obtain ⟨n, c, b, h⟩ := exists_sum_of_mem_formProducts h
    have h₁ : f = ε (pullbackColourMap hm (prod.fst S Y)) ≫
        (η (pullbackColourMap hm (prod.fst S Y)) ≫ f ≫ ε (pullbackColourMap hm (prod.snd S Y))) ≫
          η (pullbackColourMap hm (prod.snd S Y)) := by
      simp
    rw [h₁, h, Preadditive.sum_comp, Preadditive.comp_sum]
    exact sum_mem fun i _ => AddSubgroup.subset_closure ⟨b i, c i, by simp [pulledFunction]⟩
  · obtain ⟨n, c, a, rfl⟩ := exists_sum_pulledSection hz hw (toPoint S)
      (toSkeleton_pushforward_mem_connectiveClasses hr hr' adj₀) t
    exact sum_mem fun i _ => AddSubmonoid.subset_closure ⟨(c i, a i), rfl⟩

variable {hm} {d : Y ⟶ V} (hd : IsUniversallyLeftAdjointable d)
  (hd' : leftFibrations (Hom.points d))
  {M : ColoursQCoh hm V} {a : 𝟙_ _ ⟶ (pullbackColourMap hm d).obj M}
  (ha : (pullbackColourMap hm d).IsUniversalArrowTo a)

variable (S) in
include hd hd' ha in
/-- The generator of an induced sheaf, on a product with parameters. -/
theorem exists_universal_prod :
    ∃ e : pullbackColourMap hm d ⋙ pullbackColourMap hm (prod.snd S Y) ≅
        pullbackColourMap hm (prod.snd S V) ⋙ pullbackColourMap hm (prod.map (𝟙 S) d),
      (∀ A, ∃ h, e.hom.app A = eqToHom h) ∧
      (pullbackColourMap hm (prod.map (𝟙 S) d)).IsUniversalArrowTo
        (ε (pullbackColourMap hm (prod.snd S Y)) ≫
          (pullbackColourMap hm (prod.snd S Y)).map a ≫ e.hom.app M) := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have w₁ : prod.snd S Y ≫ d = prod.map (𝟙 S) d ≫ prod.snd S V := (prod.map_snd (𝟙 S) d).symm
  obtain ⟨e, -, he⟩ := exists_colourPullback_square w₁
  refine ⟨e, fun A => ⟨_, he A⟩, (Functor.IsUniversalArrowTo.precomp_iff _ _).2 ?_⟩
  exact isUniversalArrowTo_colourPullback_push w₁ (fun ζ hζ =>
    (hd.isLeftAdjointableAt_field (𝟙 V)).isKeptUniversal_of_isPullback hd'
      (isPullback_prodMap_id S d).flip w₁ hζ) ha he

variable {E E' : ColoursQCoh hm (prod S V)} [ExactPairing E E']
  (hE : toSkeleton E ∈ connectiveClasses _) (hE' : toSkeleton E' ∈ connectiveClasses _)

include hw hy hE hE' in
/-- A family of bundles has a dual basis on an affine chart. -/
theorem exists_dualBasis_chart (d : Y ⟶ V) :
    ∃ (n : ℕ) (ψ : Fin n → ((pullbackColourMap hm (prod.map (𝟙 S) d)).obj E ⟶ 𝟙_ _))
      (s : Fin n → (𝟙_ _ ⟶ (pullbackColourMap hm (prod.map (𝟙 S) d)).obj E)),
      𝟙 _ = ∑ j, ψ j ≫ s j := by
  let c := prod.map (𝟙 S) d
  let _ := Functor.Monoidal.mapExactPairing (pullbackColourMap hm c) E E'
  obtain ⟨z, hz⟩ := exists_isStronglyInitial_prod hw hy
  have hc {K : ColoursQCoh hm (prod S V)} (hK : toSkeleton K ∈ connectiveClasses _) :
      toSkeleton ((pullbackColourMap hm c).obj K) ∈ connectiveClasses _ :=
    toSkeleton_pullbackColourMap hm c K ▸ pullbackClass_mem_connectiveClasses c hK
  exact exists_affineDualBasis hz (hc hE) (hc hE') (Iso.refl _)

include hw hy hd hd' ha hE hE' in
/-- **A family of bundles tensored with an induced sheaf** is a direct summand of a sum of copies of
the sheaf. -/
theorem exists_dualBasis_tensor :
    ∃ (n : ℕ) (p : Fin n → ((pullbackColourMap hm (prod.snd S V)).obj M ⊗ E ⟶
        (pullbackColourMap hm (prod.snd S V)).obj M))
      (i : Fin n → ((pullbackColourMap hm (prod.snd S V)).obj M ⟶
        (pullbackColourMap hm (prod.snd S V)).obj M ⊗ E)), 𝟙 _ = ∑ j, p j ≫ i j := by
  obtain ⟨e, he, hu⟩ := exists_universal_prod S hd hd' ha
  obtain ⟨n, ψ, s, h⟩ := exists_dualBasis_chart hw hy hE hE' d
  have hv := isUniversalArrowTo_pullback_tensor hd hd' (isPullback_prodMap_id S d).flip he ha E
  let q := pullbackColourMap hm (prod.snd S Y)
  let i : q.obj (𝟙_ _) ⊗ (pullbackColourMap hm (prod.map (𝟙 S) d)).obj E ≅
      (pullbackColourMap hm (prod.map (𝟙 S) d)).obj E :=
    whiskerRightIso (Functor.Monoidal.εIso q).symm _ ≪≫ λ_ _
  refine ⟨n, exists_dualBasis_of_isUniversalArrowTo (G := pullbackColourMap hm (prod.map (𝟙 S) d))
    (ψ := fun j => i.hom ≫ ψ j) (s := fun j => s j ≫ i.inv) hv hu ?_⟩
  simp only [Category.assoc, ← Preadditive.comp_sum]
  simp only [← Category.assoc, ← Preadditive.sum_comp, ← h, Category.comp_id, Iso.hom_inv_id]

include hw hy hd hd' ha hE hE' in
/-- **Maps from an induced sheaf to a family of bundles** are spanned by finitely many ones over
endomorphisms of the sheaf and functions of the parameters, if functions on the chart act on the
generator through endomorphisms. -/
theorem exists_span_family {r : Set (M ⟶ M)}
    (hr : ∀ f : End (𝟙_ (ColoursQCoh hm Y)), ∃ g ∈ r, f ≫ a = a ≫ (pullbackColourMap hm d).map g) :
    ∃ (n : ℕ) (g : Fin n → ((pullbackColourMap hm (prod.snd S V)).obj M ⟶ E)), ∀ v, v ∈
      AddSubgroup.closure {z | ∃ b ∈ r, ∃ j, ∃ c : End (𝟙_ (ColoursQCoh hm S)),
        z = (pullbackColourMap hm (prod.snd S V)).map b ≫ g j ≫
          functionScalar (pulledFunction (pullbackColourMap hm (prod.fst S V)) c) E} := by
  obtain ⟨e, -, hu⟩ := exists_universal_prod S hd hd' ha
  obtain ⟨n, ψ, s, h⟩ := exists_dualBasis_chart hw hy hE hE' d
  refine ⟨n, exists_span_of_isUniversalArrowTo (A := pullbackColourMap hm (prod.fst S V))
    e.hom hu hr (fun f => ?_) h⟩
  have hc (c : End (𝟙_ (ColoursQCoh hm S))) :
      pulledFunction (pullbackColourMap hm (prod.fst S Y)) c =
        pulledFunction (pullbackColourMap hm (prod.map (𝟙 S) d))
          (pulledFunction (pullbackColourMap hm (prod.fst S V)) c) := by
    have h₁ : prod.map (𝟙 S) d ≫ prod.fst S V = prod.fst S Y :=
      (prod.map_fst _ _).trans (Category.comp_id _)
    rw [← pulledFunction_comp, ← h₁]
    exact (pulledFunction_eq (pullbackColourMapComp hm _ _).hom c).symm
  simpa only [hc] using mem_closure_pulledFunction hm hw hy f

end SatakeTheory.MainEquivalence

end
