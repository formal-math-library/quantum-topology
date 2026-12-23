import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ExteriorArrows

/-!
# Direct images of sheaves that vanish on a part

Let `Z` be the product of `W` and a prestack `T`, and let a perfect Artin stack `Y` map to `T`.  If
a sheaf on `Z` vanishes over a prestack `V` over `W`, then so do the direct images to `W` of the
products of its inverse image on `W × Y` with other sheaves.

## Main result

* `SatakeTheory.MainEquivalence.isZero_of_isDirectImage`: the theorem.
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open Limits (IsZero)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]

section Colours

variable {hm : InfinityCat.IsCoCartesianFamily (moduleFamilyProj k)}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftPullback
  isTriangulated_pullbackColourMap

/-- Products with a sheaf that vanishes over `C` vanish over prestacks that map to `C`. -/
theorem isZero_pullback_tensor {A B C D : Prestack k} {r : C ⟶ B} {e : A ⟶ C} {m : D ⟶ B}
    {v : A ⟶ D} (h : v ≫ m = e ≫ r) {N : ColoursQCoh hm B}
    (hN : IsZero ((pullbackColourMap hm r).obj N)) (K : ColoursQCoh hm D) :
    IsZero ((pullbackColourMap hm v).obj ((pullbackColourMap hm m).obj N ⊗ K)) := by
  have h₁ := (pullbackColourMap hm e).map_isZero hN
  have h₂ := Functor.congr_obj ((colourPullback_of_comp h).trans (colourPullback_comp rfl)) N
  refine IsZero.of_iso ?_ (Functor.Monoidal.μIso (pullbackColourMap hm v) _ _).symm
  exact (tensorRight ((pullbackColourMap hm v).obj K)).map_isZero (h₁.of_iso (eqToIso h₂))

end Colours

variable {W T Y Z V P : Prestack k} {p : Z ⟶ W} {t : Z ⟶ T} {c : Y ⟶ T}

/-- **Direct images of sheaves that vanish over a part** vanish there. -/
theorem isZero_of_isDirectImage (hY : IsPerfectArtinStack Y) (hZ : IsIso (prod.lift p t))
    {j : V ⟶ W} {q : P ⟶ V} {s : P ⟶ T} (hP : IsIso (prod.lift q s)) {r : P ⟶ Z}
    (hq : r ≫ p = q ≫ j) (hs : r ≫ t = s) {N : sheafColours Z}
    (hN : IsZero ((colourPullback r).obj N)) {d : prod W Y ⟶ Z} (hd : d ≫ p = prod.fst W Y)
    (hd' : d ≫ t = prod.snd W Y ≫ c) {K : sheafColours (prod W Y)} {F : sheafColours W}
    {a : (colourPullback (prod.fst W Y)).obj F ⟶ (colourPullback d).obj N ⊗ K}
    (ha : IsDirectImage _ a) : IsZero ((colourPullback j).obj F) := by
  have hz := prod.map_fst j (𝟙 Y)
  have hj := (prod.map_snd j (𝟙 Y)).trans (Category.comp_id _)
  have ha' := ha.pullImage_of_leftFibration
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
      (LanglandsTheory.isPullback_points_prodFst W Y).flip Y.property)
    (hasPointwisePushforward_prodFst hY W) (isPullback_dgPointsMap_of_points
      (LanglandsTheory.isPullback_points_of_bases (LanglandsTheory.isPullback_points_prodFst W Y)
        (LanglandsTheory.isPullback_points_prodFst V Y) hz hj) hz) hz
  obtain ⟨e, he, he', -⟩ := exists_coverMap hP c
  have h : prod.map j (𝟙 Y) ≫ d = e ≫ r := by
    rw [← cancel_mono (prod.lift p t)]
    refine prod.hom_ext ?_ ?_
    · simp only [Category.assoc, prod.lift_fst, hd, hz, hq, reassoc_of% he]
    · simp only [Category.assoc, prod.lift_snd, hd', reassoc_of% hj, hs, he']
  have h₀ := isZero_pullback_tensor (hm := isCoCartesianFamily_moduleFamilyProj k) h hN K
  have := Tori.hasZeroObject_sheafColours V
  exact RK1.isZero_of_forall_subsingleton fun M =>
    (Equiv.ofBijective _ (ha' M)).subsingleton_congr.2 ⟨h₀.eq_of_tgt⟩

end SatakeTheory.MainEquivalence
