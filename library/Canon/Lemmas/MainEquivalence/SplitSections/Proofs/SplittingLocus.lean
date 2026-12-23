import Canon.Lemmas.DerivedGeometry.BaseChange.OpenSubprestack
import Canon.Lemmas.MainEquivalence.SplitSections.Coordinates
import Canon.Lemmas.MainEquivalence.SplitSections.Proofs.PointModules

/-!
# The locus where a section of a vector bundle splits

Let `κ` be a section of a sheaf `E` on a prestack with coordinates at a dg point `y`: the identity
of `E` is a sum of maps through the structure sheaf there.  At the points under `y` the section
splits exactly where its coordinates generate the unit ideal.  If a sheaf vanishes where `κ` splits,
its sections at `y` are killed by powers of the coordinates.

## Main results

* `MainEquivalence.exists_coordinates_dgPoint`: where the section splits.
* `MainEquivalence.exists_pow_comp_eq_zero`: sheaves that vanish there.
-/

universe u

open CategoryTheory Limits MonoidalCategory Opposite Simplicial SSet InfinityCat InfinityFoundations
  InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral.RankOne

noncomputable section

attribute [local instance] DivisionRing.toRatAlgebra

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y : Prestack k}
  {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

section Locus

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {E : ColoursQCoh hm Y} {κ : 𝟙_ _ ⟶ E} {P : Set (Y.points _⦋0⦌)}
  (hκ : ∀ z, z ∈ P ↔ IsSplitMono ((pullbackColourMap hm (pointSlice.toBase Y z)).map κ))
  {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  (hR : (dgPoints.algebra Y).app _ y = algebraVertex R)

include hκ in
/-- The locus where a section splits, read on modules. -/
theorem mem_iff_isSplitMono_pointModule : y.1.1 ∈ P ↔ IsSplitMono ((pointModule hm hR).map κ) := by
  let V := pointModule hm (algebra_identityDGPoint hR)
  have : V.IsEquivalence := isEquivalence_pointModule _
    (pointSlice.isStronglyInitial_identityDGPoint Y y (isEquivalence_toAnimated k))
  obtain ⟨e⟩ := nonempty_pullback_pointModule_iso (hm := hm) (pointSlice.toBase Y y.1.1)
    (algebra_identityDGPoint hR) (pointSlice.dgPointsMap_identityDGPoint Y y) hR
  rw [hκ, ← V.isSplitMono_iff]
  exact ⟨isSplitMono_map_of_iso e, isSplitMono_map_of_iso e.symm⟩

include hκ in
/-- **Coordinates of a section at a dg point.** -/
theorem exists_coordinates_dgPoint {n : ℕ}
    {e : Fin n → (𝟙_ _ ⟶ (pullbackColourMap hm (pointSlice.toBase Y y.1.1)).obj E)}
    {f : Fin n → ((pullbackColourMap hm (pointSlice.toBase Y y.1.1)).obj E ⟶ 𝟙_ _)}
    (hef : ∑ i, f i ≫ e i = 𝟙 _) :
    ∃ r : Fin n → R.1.zeroHomology,
      (∀ i, (pointModule hm (algebra_identityDGPoint hR)).map (ε _ ≫ (pullbackColourMap hm
        (pointSlice.toBase Y y.1.1)).map κ ≫ f i) = scalarEnd (r i) _) ∧
      ∀ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1)
        (z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (a : SSet.Edge y z),
        (dgPoints.algebra Y).app _ a.edge = (algebraEdge φ).edge →
        (z.1.1 ∈ P ↔
          Ideal.span (Set.range fun i => CommDGAlgCat.zeroHomologyMap φ (r i)) = ⊤) := by
  let p := pointSlice.toBase Y y.1.1
  let G := pullbackColourMap hm p
  choose r hr using fun i => (bijective_scalarEnd_pointModule_unit (hm := hm)
    (algebra_identityDGPoint hR)).2 ((pointModule hm (algebra_identityDGPoint hR)).map
      (ε G ≫ G.map κ ≫ f i))
  refine ⟨r, fun i => (hr i).symm, fun S φ z a ha => ?_⟩
  have hp := pointSlice.dgPointsMap_identityDGPoint Y y
  have hS : (dgPoints.algebra Y).app _ z = algebraVertex S := by
    have h' := SSet.δ_naturality_apply (dgPoints.algebra Y) (n := 0) 0 a.edge
    rwa [a.tgt_eq, ha, (algebraEdge φ).tgt_eq] at h'
  -- the edge starts at the identity of the slice
  obtain ⟨a₁, h₁, h₂⟩ := (pointSlice.leftFibrations_dgPointsMap Y y.1.1).exists_lift_edge
    (pointSlice.identityDGPoint Y y) a.edge (a.src_eq.trans hp.symm)
  let z' := (dgPoints (pointSlice Y y.1.1) : SSet.{u + 1}).δ 0 a₁
  let a' : SSet.Edge (pointSlice.identityDGPoint Y y) z' := SSet.Edge.mk a₁ h₁ rfl
  have hz : (dgPointsMap p).app _ z' = z := by
    rw [SSet.δ_naturality_apply, h₂, a.tgt_eq]
  have ha' : (dgPoints.algebra (pointSlice Y y.1.1)).app _ a'.edge = (algebraEdge φ).edge := by
    rw [← ha, ← h₂, ← dgPointsMap_algebra p]
    rfl
  have hS' : (dgPoints.algebra (pointSlice Y y.1.1)).app _ z' = algebraVertex S := by
    rw [← hS, ← hz, ← dgPointsMap_algebra p]
    rfl
  have hst := isStableCategory_moduleCategory S
  have := hst.quasicategory
  let : Preadditive (hoFunctor.obj (moduleCategory S)) := hoPreadditive hst
  have := hasFiniteBiproducts_hoFunctor hst
  have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory S)) :=
    hasBinaryBiproducts_of_finite_biproducts _
  let := moduleCategoryLinear S
  let V := pointModule hm hS'
  have : V.Additive := additive_pointModule hS'
  obtain ⟨i⟩ := nonempty_pullback_pointModule_iso (hm := hm) p hS' hz hS
  have h₃ : IsSplitMono ((pointModule hm hS).map κ) ↔ IsSplitMono (V.map (ε G ≫ G.map κ)) := by
    rw [V.map_comp, isSplitMono_isIso_comp_iff]
    exact ⟨isSplitMono_map_of_iso i.symm, isSplitMono_map_of_iso i⟩
  rw [mem_iff_isSplitMono_pointModule hκ hS, h₃]
  refine isSplitMono_map_iff_span_eq_top V hef ?_ fun i => ?_
  · refine (congrArg Function.Bijective (funext fun t => ?_)).mp
      (bijective_scalarEnd_pointModule_unit (hm := hm) hS')
    exact (Category.comp_id _).symm
  · rw [Category.assoc]
    exact (pointModule_map_eq_scalarEnd (algebra_identityDGPoint hR) hS' a' ha' (hr i).symm).trans
      (Category.comp_id _).symm

end Locus

section Killed

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {P : Set (Y.points _⦋0⦌)} {hP : ∀ x y, SSet.Edge x y → x ∈ P → y ∈ P}
  {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hR : (dgPoints.algebra Y).app _ y = algebraVertex R)

/-- A sheaf that vanishes on an open part vanishes at its points. -/
theorem isZero_pointModule_of_mem {M : ColoursQCoh hm Y}
    (hM : IsZero ((pullbackColourMap hm (subprestackMap Y hP)).obj M)) (hy : y.1.1 ∈ P) :
    IsZero ((pointModule hm hR).obj M) := by
  have := quasicategory_moduleCategory R
  let : Preadditive (hoFunctor.obj (moduleCategory R)) :=
    hoPreadditive (isStableCategory_moduleCategory R)
  let o : (dgPoints (subprestack Y hP) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(⟨y.1.1, (vertex_mem_fullSubcomplex_iff _).2 hy⟩, y.1.2), y.2⟩
  have ho : (dgPoints.algebra (subprestack Y hP)).app _ o = algebraVertex R := hR
  obtain ⟨e⟩ := nonempty_pullback_pointModule_iso (hm := hm) (subprestackMap Y hP) ho rfl hR
  have : (pointModule hm ho).Additive := additive_pointModule ho
  exact ((pointModule hm ho).map_isZero hM).of_iso (e.app M).symm

/-- Powers of an endomorphism that is a scalar at a dg point. -/
theorem pointModule_map_pow [Preadditive (hoFunctor.obj (moduleCategory R))]
    [HasBinaryBiproducts (hoFunctor.obj (moduleCategory R))] {M : ColoursQCoh hm Y} {t : End M}
    {r : R.1.zeroHomology} (ht : (pointModule hm hR).map t = scalarEnd r _) (N : ℕ) :
    (pointModule hm hR).map (t ^ N : End M) = scalarEnd (r ^ N) _ := by
  induction N with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ((pointModule hm hR).map_id M).trans
      (congrArg (fun c : CatCenter _ => c.app _) (map_one (scalarCenter R))).symm
  | succ N ih =>
    rw [pow_succ, pow_succ]
    refine ((pointModule hm hR).map_comp _ _).trans ((congrArg₂ (· ≫ ·) ht ih).trans ?_)
    exact (congrArg (fun c : CatCenter _ => c.app _) (map_mul (scalarCenter R) (r ^ N) r)).symm

/-- **Coordinates of a section kill the sheaves that vanish where it splits.** -/
theorem exists_pow_comp_eq_zero {E : ColoursQCoh hm Y} {κ : 𝟙_ _ ⟶ E}
    (hκ : ∀ z, z ∈ P ↔ IsSplitMono ((pullbackColourMap hm (pointSlice.toBase Y z)).map κ)) {n : ℕ}
    {e : Fin n → (𝟙_ _ ⟶ (pullbackColourMap hm (pointSlice.toBase Y y.1.1)).obj E)}
    {f : Fin n → ((pullbackColourMap hm (pointSlice.toBase Y y.1.1)).obj E ⟶ 𝟙_ _)}
    (hef : ∑ i, f i ≫ e i = 𝟙 _) {i : Fin n} {t : End (𝟙_ (ColoursQCoh hm (pointSlice Y y.1.1)))}
    (ht : t = ε _ ≫ (pullbackColourMap hm (pointSlice.toBase Y y.1.1)).map κ ≫ f i)
    {M : ColoursQCoh hm Y} (hM : IsZero ((pullbackColourMap hm (subprestackMap Y hP)).obj M))
    (v : 𝟙_ _ ⟶ (pullbackColourMap hm (pointSlice.toBase Y y.1.1)).obj M) :
    ∃ N : ℕ, (t ^ N : End (𝟙_ _)) ≫ v = 0 := by
  obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra Y).app _ y = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  obtain ⟨r, hr, hrP⟩ := exists_coordinates_dgPoint hκ hR hef
  have hst := isStableCategory_moduleCategory R
  have := hst.quasicategory
  let : Preadditive (hoFunctor.obj (moduleCategory R)) := hoPreadditive hst
  have := hasFiniteBiproducts_hoFunctor hst
  have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory R)) :=
    hasBinaryBiproducts_of_finite_biproducts _
  have hR' := algebra_identityDGPoint hR
  let V := pointModule hm hR'
  have : V.IsEquivalence := isEquivalence_pointModule _
    (pointSlice.isStronglyInitial_identityDGPoint Y y (isEquivalence_toAnimated k))
  have : V.Additive := additive_pointModule hR'
  obtain ⟨N, hN⟩ := exists_pow_scalarEnd_comp_eq_zero hR' (f := r i)
    (M := (pullbackColourMap hm (pointSlice.toBase Y y.1.1)).obj M) (fun S φ hφ w a ha hS => by
      let p := pointSlice.toBase Y y.1.1
      let a' := (a.map (dgPointsMap p)).ofEq (pointSlice.dgPointsMap_identityDGPoint Y y) rfl
      have ha' : (dgPoints.algebra Y).app _ a'.edge = (algebraEdge φ).edge := by
        rw [← ha, ← dgPointsMap_algebra p]
        rfl
      have hS' : (dgPoints.algebra Y).app _ ((dgPointsMap p).app _ w) = algebraVertex S := by
        rw [← hS, ← dgPointsMap_algebra p]
        rfl
      obtain ⟨j⟩ := nonempty_pullback_pointModule_iso (hm := hm) p hS rfl hS'
      exact (isZero_pointModule_of_mem hS' hM ((hrP S φ _ a' ha').2
        (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩) hφ))).of_iso (j.app M))
      (V.map v)
  refine ⟨N, V.map_injective ?_⟩
  rw [V.map_comp, V.map_zero, ← hN]
  exact congrArg (· ≫ V.map v) (pointModule_map_pow hR' (ht ▸ hr i) N)

end Killed

end MainEquivalence

end
