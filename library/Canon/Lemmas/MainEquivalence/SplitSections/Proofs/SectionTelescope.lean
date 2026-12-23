import Canon.Lemmas.MainEquivalence.SplitSections.Nilpotence
import Canon.Lemmas.MainEquivalence.SplitSections.Proofs.BundleSections
import Canon.Lemmas.MainEquivalence.SplitSections.Proofs.OpenColours
import Canon.Lemmas.MainEquivalence.SplitSections.UnitTensor

/-!
# Telescopes along a section of a vector bundle

Let `κ` be a section of a vector bundle `E` on a prestack.  Let `T` be the telescope of a sequence
of sheaves `W n` whose steps tensor with `κ` and then apply a map `E ⊗ W n ⟶ W (n + 1)`.  Then `T`
is the push-forward of its restriction to the open part where `κ` splits: maps into `T` are maps
between the restrictions.

A sheaf that vanishes on the open part is torsion for the coordinates of `κ` at each point, so each
section of its product with `W n` dies after finitely many steps.

## Main results

* `MainEquivalence.isZero_tensor_telescope`: sheaves that vanish on the open part.
* `MainEquivalence.bijective_map_of_telescope`: maps into the telescope.
-/

universe u

open CategoryTheory Limits MonoidalCategory Opposite Simplicial SSet InfinityCat InfinityFoundations
  InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory
  SatakeTheory.CoarseFunctor SatakeTheory.Tori
open Pretriangulated CategoryTheory.Triangulated.CompactThick
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

attribute [local instance] DivisionRing.toRatAlgebra

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y : Prestack k}

section Detection

attribute [local instance] quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap

/-- **Sheaves without sections at the points vanish.** -/
theorem isZero_of_sections {M : ColoursQCoh hm Y}
    (h : ∀ (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (n : ℤ)
      (v : 𝟙_ _ ⟶ (pullbackColourMap hm (pointSlice.toBase Y y.1.1)).obj (M⟦n⟧)), v = 0) :
    IsZero M := by
  have hdet := (qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
    exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
    exists_adjunction_baseChange Y).2.2
  obtain ⟨x, ⟨i⟩⟩ := exists_iso_colourAt (C := qcohMonoidal hm Y) M
  have : (hoToColours hm Y).IsEquivalence := isEquivalence_underlyingToColours _
  suffices hx : IsZero (hoObj x : hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y))) from
    (IsZero.of_full_of_faithful_of_isZero (hoToColours hm Y).inv _
      (hx.of_iso ((hoToColours hm Y).asEquivalence.unitIso.app _).symm)).of_iso i.symm
  refine (isZero_hoObj_iff_forall_homologyVanishes (isStableCategory_qcoh Y) hdet x).2
    fun y n => ?_
  let S := pointSlice Y y.1.1
  let f : S ⟶ Y := pointSlice.toBase Y y.1.1
  let L := hoToColours hm S
  have : L.IsEquivalence := isEquivalence_underlyingToColours _
  let := (chosenColours hm S).commShift
  obtain ⟨e⟩ := nonempty_objColour_iso_unit (C := qcohMonoidal hm S)
    (IsUnitVertex.isUnitObject _ (isUnitVertex_structureSheaf S))
  obtain ⟨K, hK⟩ := SatakeTheory.DerivedFoundations.exists_isShift (isStableCategory_qcoh S) n
    (structureSheaf S)
  have hK' := (hK K).2 ⟨Iso.refl _⟩
  obtain ⟨j⟩ := (isShift_iff (suspensionHoQCoh hm S) (isStableCategory_qcoh S) n _ K).1 hK'
  let t : (𝟙_ (ColoursQCoh hm S))⟦n⟧ ≅ L.obj (hoObj K) :=
    (shiftFunctor _ n).mapIso e.symm ≪≫ ((L.commShiftIso n).app _).symm ≪≫ L.mapIso j
  have h₁ : valueTuple S ((underlyingPullback f).app _ x) (pointSlice.identityDGPoint Y y) =
      valueTuple Y x y := by
    rw [valueTuple_pullback, pointSlice.dgPointsMap_identityDGPoint]
  rw [← h₁]
  let φ := underlyingToColoursIso (C := qcohMonoidal hm Y) (D := qcohMonoidal hm S)
    (isSymMonFunctor_pullback hm f)
  let j' : L.obj (hoObj ((underlyingPullback f).app _ x)) ≅ (pullbackColourMap hm f).obj M :=
    (φ.app (hoObj x)).symm ≪≫ (pullbackColourMap hm f).mapIso i
  have h₂ : Subsingleton ((𝟙_ (ColoursQCoh hm S))⟦n⟧ ⟶ (pullbackColourMap hm f).obj M) := by
    refine ((shiftEquiv (ColoursQCoh hm S) n).toAdjunction.homEquiv _ _).subsingleton_congr.2
      (((Iso.refl (𝟙_ _)).homCongr (((pullbackColourMap hm f).commShiftIso (-n)).app
        M)).subsingleton_congr.1 ?_)
    exact ⟨fun a b => (h y (-n) a).trans (h y (-n) b).symm⟩
  exact (subsingleton_hom_iff_homologyVanishes (pointSlice.isStronglyInitial_identityDGPoint Y y
    (isEquivalence_toAnimated k)) hK').1 (((t.homCongr j'.symm).trans
      (Functor.FullyFaithful.ofFullyFaithful L).homEquiv.symm).subsingleton_congr.1 h₂)

end Detection

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours hasCoproductsColours monoidalPreadditiveColours
  commShiftLeftColours commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours
  commShiftPullback isTriangulated_pullbackColourMap

variable {E : ColoursQCoh hm Y} (hE : toSkeleton E ∈ bundleClasses Y) (κ : 𝟙_ _ ⟶ E)
  {P : Set (Y.points _⦋0⦌)} (hP : ∀ x y, SSet.Edge x y → x ∈ P → y ∈ P)
  (hκ : ∀ z, z ∈ P ↔ IsSplitMono ((pullbackColourMap hm (pointSlice.toBase Y z)).map κ))
  {W : ℕ → ColoursQCoh hm Y} (m : ∀ n, E ⊗ W n ⟶ W (n + 1)) {T : ColoursQCoh hm Y} {a : _ ⟶ T}
  {b : T ⟶ _} (hT : Triangle.mk (telescopeMap.{u} W fun n => (λ_ _).inv ≫ κ ▷ W n ≫ m n) a b ∈
    distTriang (ColoursQCoh hm Y))

include hE hκ hT

/-- Sheaves that vanish where `κ` splits have no sections on the telescope. -/
theorem section_tensor_telescope_eq_zero {K : ColoursQCoh hm Y}
    (hK : IsZero ((pullbackColourMap hm (subprestackMap Y hP)).obj K))
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (v : 𝟙_ _ ⟶ (pullbackColourMap hm (pointSlice.toBase Y y.1.1)).obj (K ⊗ T)) : v = 0 := by
  let S := pointSlice Y y.1.1
  let G := pullbackColourMap hm (pointSlice.toBase Y y.1.1)
  have hy := pointSlice.isStronglyInitial_identityDGPoint Y y (isEquivalence_toAnimated k)
  obtain ⟨n, e, f, hef⟩ := exists_coordinates (hm := hm) (E := G.obj E)
    (toSkeleton_pullbackColourMap hm _ E ▸ pullbackClass_mem_bundleClasses _ hE) hy
  let t (i : Fin n) : End (𝟙_ (ColoursQCoh hm S)) := ε G ≫ G.map κ ≫ f i
  have hκ' : ε G ≫ G.map κ = ∑ i, (t i : 𝟙_ _ ⟶ 𝟙_ _) ≫ e i := by
    rw [← Category.comp_id (ε G ≫ G.map κ), ← hef, Preadditive.comp_sum]
    simp [t]
  have hO : factorsFiniteSums.{u} (ColoursQCoh hm S) (𝟙_ _) :=
    (factorsFiniteSums_unit (isPerfectArtinStack_of_isStronglyInitial hy)).2
  have := preservesCoproducts_tensorLeft K (ULift.{u} ℕ)
  have := preservesCoproducts_pullbackColourMap (hq := hm) (pointSlice.toBase Y y.1.1) (ULift.{u} ℕ)
  refine eq_zero_of_telescope (tensorLeft K ⋙ G) hO hT (fun n v => ?_) v
  exact exists_comp_map_stepTo_eq_zero (F := MonoidalCategory.tensorLeft K ⋙ G)
    (fun i j => commute_end_unit (t i) (t j))
    (fun n v => comp_map_section_eq_sum G K (m n) hκ' v) (fun i n v =>
      exists_pow_comp_eq_zero hκ hef rfl (((MonoidalCategory.tensorRight _).map_isZero hK).of_iso
        (Functor.Monoidal.μIso (pullbackColourMap hm (subprestackMap Y hP)) K (W n)).symm) v) v

/-- Sheaves that vanish where `κ` splits vanish when they are tensored with the telescope. -/
theorem isZero_tensor_telescope {K : ColoursQCoh hm Y}
    (hK : IsZero ((pullbackColourMap hm (subprestackMap Y hP)).obj K)) : IsZero (K ⊗ T) := by
  refine isZero_of_sections fun y n v => ?_
  let F := pullbackColourMap hm (subprestackMap Y hP)
  let G := pullbackColourMap hm (pointSlice.toBase Y y.1.1)
  let i : K⟦n⟧ ⊗ T ≅ (K ⊗ T)⟦n⟧ := ((MonoidalCategory.tensorRight T).commShiftIso n).app K
  have h := section_tensor_telescope_eq_zero hE κ hP hκ m hT (K := K⟦n⟧)
    (((shiftFunctor _ n).map_isZero hK).of_iso ((F.commShiftIso n).app K)) y (v ≫ G.map i.inv)
  rw [← cancel_mono (G.map i.inv), h, zero_comp]

/-- **Telescopes along a section of a vector bundle** are push-forwards from the open part where the
section splits: maps into the telescope are maps between the restrictions. -/
theorem bijective_map_of_telescope (N : ColoursQCoh hm Y) :
    Function.Bijective ((pullbackColourMap hm (subprestackMap Y hP)).map : (N ⟶ T) → _) := by
  have hΛ := isFunctionLocus_of_isSplitMono hE hκ
  have := mono_dgPointsMap_subprestackMap Y hP
  have hc := hΛ.hasCompactUnits (leftFibrations_dgPointsAlgebra Y) (by
    rw [compl_compl]
    exact range_dgPointsMap_subprestackMap Y hP)
  obtain ⟨G, adj, hG, hadj⟩ := exists_openPush (hm := hm)
    (leftFibrations_dgPointsMap_subprestackMap Y hP) hc
  have := hG (𝟙_ _) T
  have := hadj (𝟙_ _)
  exact bijective_map_of_isZero_tensor adj
    (fun K hK => isZero_tensor_telescope hE κ hP hκ m hT hK) N

end MainEquivalence

end
