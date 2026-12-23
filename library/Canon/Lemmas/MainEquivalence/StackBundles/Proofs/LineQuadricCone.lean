import Canon.Lemmas.MainEquivalence.Crystals.Proofs.Contraction
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SurjectivePullback
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ZeroSection
import Canon.Lemmas.MainEquivalence.StackBundles.DualPairPoints
import Canon.Lemmas.MainEquivalence.StackBundles.LineQuadrics
import Canon.Lemmas.MainEquivalence.UnitCones.Proofs.EmptyElements
import Canon.Lemmas.MainEquivalence.UnitCones.Proofs.UnitElements

/-!
# The cone of the unit along quadrics over the affine line

The direct image of the unit sheaf along the quadric of a vector bundle over the affine line is the
unit sheaf where the coordinate is invertible, as the quadric contracts there.  So the cone of the
unit comes from the zero section, where it is the cone along the dual pairs.  Comparison with the
bundle zero, whose quadric consists of the units, gives the cone over the base.

## Main results

* `LanglandsStatement.StackBundle.zeroOver_lineQuadric`: the cone off the zero section.
* `LanglandsStatement.StackBundle.nonempty_iso_zeroSection`: the cone on the zero section.
* `LanglandsStatement.StackBundle.isUnitCone_lineQuadric`: the cone over the base.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open SatakeTheory SatakeTheory.MainEquivalence
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor (unitObject)
open SatakeTheory.OneLabel (ZeroOver)

noncomputable section

namespace LanglandsStatement.StackBundle

section Units

variable {k : Type u} [CommRing k] (X : ClassicalPrestack k)

/-- The quadric of the bundle zero over the affine line consists of the units. -/
def unitsQuadricMap : (elementsPrestack (elementsPrestack X (X.p ⋙ forget (CommAlgCat.{u} k)))
      (zero X).lineQuadric).toBasedCategory ⥤ᵇ
    (elementsPrestack X (X.p ⋙ unitPairs k)).toBasedCategory where
  obj a := ⟨a.1.1, ⟨(a.1.2, a.2.1.2.2 ()), by
    refine Eq.trans ((zero_add _).symm.trans ?_) a.2.2
    exact congrArg₂ (· + ·) (map_zero a.2.1.2.1).symm
      (Fintype.sum_unique fun i => _ * a.2.1.2.2 i).symm⟩⟩
  map φ := ⟨φ.1.1, Subtype.ext (Prod.ext φ.1.2 (congrArg (fun p => p.1.2.2 ()) φ.2))⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

theorem bijective_unitsQuadricMap_map (a b) :
    Function.Bijective ((unitsQuadricMap X).map : (a ⟶ b) → _) := by
  refine ⟨fun φ ψ h => CategoryOfElements.ext _ _ _ (CategoryOfElements.ext _ _ _ ?_), fun ψ => ?_⟩
  · exact congrArg (fun t => t.val) h
  · exact ⟨⟨⟨ψ.1, congrArg (fun p => p.1.1) ψ.2⟩, Subtype.ext (Prod.ext rfl (Prod.ext
      (LinearMap.ext fun w : PUnit => (map_zero _).trans (map_zero _).symm)
      (funext fun _ => congrArg (fun p => p.1.2) ψ.2)))⟩, rfl⟩

theorem exists_unitsQuadricMap_obj_eq (b) : ∃ a, (unitsQuadricMap X).obj a = b :=
  ⟨⟨⟨b.1, b.2.1.1⟩, ⟨(PUnit.unit, 0, fun _ => b.2.1.2),
    (congrArg (_ + ·) (Fintype.sum_unique _)).trans ((zero_add _).trans b.2.2)⟩⟩, rfl⟩

end Units

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {r : ℕ}

/-- Crystals that vanish over a class of points have shifts that do. -/
theorem zeroOver_shift {O : ObjectProperty X.obj} (hO : ∀ {a b : X.obj}, (a ⟶ b) → O a → O b)
    {M : StableHomotopy (isStableCategory_qcoh X.deRham)} (hM : ZeroOver {a | O a} M) (n : ℤ) :
    ZeroOver {a | O a}
      ((shiftFunctor (StableHomotopy (isStableCategory_qcoh X.deRham)) n).obj M) := by
  obtain ⟨_, _⟩ : ∃ _ : (restrictCrystals O hO).CommShift ℤ,
      (restrictCrystals O hO).IsTriangulated :=
    FurtherTheory.StableHomotopy.exists_isTriangulated_map.{u, u + 1}
      (Prestack.preservesSmallColimits_underlyingPullback_field _)
  exact (isZero_restrictCrystals_iff hO).1 (((shiftFunctor _ n).map_isZero
    ((isZero_restrictCrystals_iff hO).2 hM)).of_iso
      (((restrictCrystals O hO).commShiftIso n).app M))

omit [CharZero k] in
/-- Morphisms keep the points of the affine line with an invertible coordinate. -/
theorem mem_offZeroSection {a b : (elementsPrestack X (X.p ⋙ forget (CommAlgCat.{u} k))).obj}
    (φ : a ⟶ b) (ha : a ∈ offZeroSection X) : b ∈ offZeroSection X :=
  (congrArg (IsUnit (M := X.p.obj b.1)) φ.2).mp (IsUnit.map (X.p.map φ.1).hom ha)

variable (V : StackBundle X r) {K : StableHomotopy (isStableCategory_qcoh
  (elementsPrestack X (X.p ⋙ forget (CommAlgCat.{u} k))).deRham)}

/-- **The cone of the unit along the quadric vanishes** off the zero section. -/
theorem zeroOver_lineQuadric
    (h : IsUnitCone (pullbackCrystals (elementsProj _ V.lineQuadric)) (unitObject _) K) :
    ZeroOver (offZeroSection X) K := by
  let A := elementsPrestack X (X.p ⋙ forget (CommAlgCat.{u} k))
  let x (a : A.obj) (_ : Unit) : A.p.obj a := a.2
  have hx {a b : A.obj} (φ : a ⟶ b) (i : Unit) : (A.p.map φ).hom (x a i) = x b i := φ.2
  let O : ObjectProperty A.obj := (· ∈ offZeroSection X)
  let ι := restrictPointsι A O mem_offZeroSection
  let c (z : O.FullSubcategory) (_ : Unit) : A.p.obj z.1 := Ring.inverse (x z.1 ())
  have hu (z : O.FullSubcategory) : IsUnit (x z.1 ()) := z.2
  have hc (z : O.FullSubcategory) : ∑ i, x z.1 i * c z i = 1 := by
    simpa [c] using Ring.mul_inverse_cancel _ (hu z)
  have hm {z z' : O.FullSubcategory} (m : z ⟶ z') (i : Unit) :
      (A.p.map m.hom).hom (c z i) = c z' i := by
    refine (hu z').mul_left_cancel ?_
    rw [Ring.mul_inverse_cancel _ (hu z'), ← hx m.hom (), ← map_mul,
      Ring.mul_inverse_cancel _ (hu z), map_one]
  refine (isZero_restrictCrystals_iff mem_offZeroSection).1 ((h.elementsTransport
    V.hasSmoothElements_lineQuadric ι (Iso.refl _)).isZero fun N => ?_)
  obtain ⟨_, _⟩ := full_and_faithful_pullbackCrystals_of_contraction
    (A := ι.toFunctor ⋙ V.lineQuadric) (fun z => (V.onElements _).quadricPoint hx (hc z))
    (fun m => (V.onElements _).quadric_map_quadricPoint hx m.hom _ _ (hm m))
    (fun z q t => (V.onElements _).contractQuadric hx (hc z) q t)
    (fun m q t => (V.onElements _).quadric_map_contractQuadric hx m.hom _ _ (hm m) q t)
    (fun z q => (V.onElements _).contractQuadric_zero hx _ q)
    (fun z q => (V.onElements _).contractQuadric_one hx _ q)
  exact ⟨Functor.map_injective _, Functor.map_surjective _⟩

/-- **On the zero section** the cone of the unit along the quadric is that along the dual pairs. -/
theorem nonempty_iso_zeroSection
    (h : IsUnitCone (pullbackCrystals (elementsProj _ V.lineQuadric)) (unitObject _) K)
    {L : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (hL : IsUnitCone (pullbackCrystals (elementsProj X V.dualPairs)) (unitObject _) L) :
    Nonempty ((pullbackCrystals (elementsConstant X 0)).obj K ≅ L) := by
  let T := elementsPrestack X V.dualPairs
  let q := elementsProj T (T.p ⋙ forget (CommAlgCat.{u} k))
  have h₀ : IsUnitCone (pullbackCrystals (elementsProj X (V.constantQuadric 0))) (unitObject _)
      ((pullbackCrystals (elementsConstant X 0)).obj K) :=
    h.elementsTransport V.hasSmoothElements_lineQuadric (elementsConstant X 0) (Iso.refl _)
  have := isEquivalence_pullback_of_surjective V.bijective_zeroQuadricMap_map
    V.exists_zeroQuadricMap_obj_eq
  have h₁ := (IsUnitCone.comp_iff (pullbackCrystals V.zeroQuadricMap) fun _ =>
    ⟨Functor.map_injective _, Functor.map_surjective _⟩).2 h₀
  have e₁ : pullbackCrystals (elementsProj X (V.constantQuadric 0)) ⋙
      pullbackCrystals V.zeroQuadricMap = pullbackCrystals (q.comp (elementsProj X V.dualPairs)) :=
    pullbackCrystals_comp rfl
  have e₂ : pullbackCrystals (elementsProj X V.dualPairs) ⋙ pullbackCrystals q =
      pullbackCrystals (q.comp (elementsProj X V.dualPairs)) :=
    pullbackCrystals_comp rfl
  rw [e₁, ← e₂] at h₁
  have : (pullbackCrystals q).Full := (full_and_faithful_sheafPullback_elementsProj_forget T).1
  have : (pullbackCrystals q).Faithful := (full_and_faithful_sheafPullback_elementsProj_forget T).2
  exact ((IsUnitCone.comp_iff (pullbackCrystals q) fun _ =>
    ⟨Functor.map_injective _, Functor.map_surjective _⟩).1 h₁).nonempty_iso hL

/-- The cone of the unit over the base of an affine line is the direct image. -/
theorem isUnitCone_comp_forget
    {F : (elementsPrestack X (X.p ⋙ forget (CommAlgCat.{u} k))).obj ⥤ Type u}
    (h : IsUnitCone (pullbackCrystals (elementsProj _ F)) (unitObject _) K)
    {R : StableHomotopy (isStableCategory_qcoh
      (elementsPrestack X (X.p ⋙ forget (CommAlgCat.{u} k))).deRham) ⥤
        StableHomotopy (isStableCategory_qcoh X.deRham)}
    (adj : pullbackCrystals (elementsProj X (X.p ⋙ forget (CommAlgCat.{u} k))) ⊣ R) :
    IsUnitCone (pullbackCrystals ((elementsProj _ F).comp
      (elementsProj X (X.p ⋙ forget (CommAlgCat.{u} k))))) (unitObject X.deRham) (R.obj K) := by
  let q := elementsProj X (X.p ⋙ forget (CommAlgCat.{u} k))
  have : (pullbackCrystals q).Full := (full_and_faithful_sheafPullback_elementsProj_forget X).1
  have : (pullbackCrystals q).Faithful := (full_and_faithful_sheafPullback_elementsProj_forget X).2
  obtain ⟨_, _⟩ : ∃ _ : (pullbackCrystals q).CommShift ℤ, (pullbackCrystals q).IsTriangulated :=
    FurtherTheory.StableHomotopy.exists_isTriangulated_map.{u, u + 1}
      (Prestack.preservesSmallColimits_underlyingPullback_field _)
  rw [← CoarseFunctor.hoPull_obj_unitObject (deRhamMap q)] at h
  rw [← pullbackCrystals_comp rfl]
  exact h.push adj

/-- **The cone of the unit along the quadric over the affine line**, over the base: two degrees
higher than along the dual pairs. -/
theorem isUnitCone_lineQuadric {a : ℤ}
    (h : IsUnitCone (pullbackCrystals (elementsProj X V.dualPairs)) (unitObject X.deRham)
      ((unitObject X.deRham)⟦a⟧)) :
    IsUnitCone (pullbackCrystals ((elementsProj _ V.lineQuadric).comp
      (elementsProj X (X.p ⋙ forget (CommAlgCat.{u} k))))) (unitObject X.deRham)
        ((unitObject X.deRham)⟦a - 2⟧) := by
  let q := elementsProj X (X.p ⋙ forget (CommAlgCat.{u} k))
  let σ := pullbackCrystals (elementsConstant X 0)
  obtain ⟨R, ⟨adj⟩, -⟩ := exists_rightAdjoint_elementsProj (hasSmoothElements_forget X)
  obtain ⟨K, hK⟩ := exists_isUnitCone_elementsProj V.hasSmoothElements_lineQuadric (unitObject _)
  obtain ⟨K₀, hK₀⟩ :=
    exists_isUnitCone_elementsProj (zero X).hasSmoothElements_lineQuadric (unitObject _)
  obtain ⟨_, _⟩ : ∃ _ : σ.CommShift ℤ, σ.IsTriangulated :=
    FurtherTheory.StableHomotopy.exists_isTriangulated_map.{u, u + 1}
      (Prestack.preservesSmallColimits_underlyingPullback_field _)
  obtain ⟨_, _⟩ : ∃ _ : (pullbackCrystals q).CommShift ℤ, (pullbackCrystals q).IsTriangulated :=
    FurtherTheory.StableHomotopy.exists_isTriangulated_map.{u, u + 1}
      (Prestack.preservesSmallColimits_underlyingPullback_field _)
  let := adj.rightAdjointCommShift ℤ
  -- the cone is a shift of that of the bundle zero
  obtain ⟨e⟩ := V.nonempty_iso_zeroSection hK h
  obtain ⟨e₀⟩ := (zero X).nonempty_iso_zeroSection hK₀
    (isUnitCone_of_isEmpty (zero X).isEmpty_dualPairs)
  obtain ⟨i⟩ := nonempty_iso_of_zeroSection X (V.zeroOver_lineQuadric hK)
    (zeroOver_shift mem_offZeroSection ((zero X).zeroOver_lineQuadric hK₀) (a - 1))
    (e ≪≫ (shiftFunctorAdd' _ 1 (a - 1) a (by omega)).app _ ≪≫
      (shiftFunctor _ (a - 1)).mapIso e₀.symm ≪≫ ((σ.commShiftIso (a - 1)).app K₀).symm)
  -- the quadric of the bundle zero consists of the units
  have := isEquivalence_pullback_of_surjective (bijective_unitsQuadricMap_map X)
    (exists_unitsQuadricMap_obj_eq X)
  have h₀ := (IsUnitCone.comp_iff (pullbackCrystals (unitsQuadricMap X)) fun _ =>
    ⟨Functor.map_injective _, Functor.map_surjective _⟩).2 (isUnitCone_units X)
  have e₁ : pullbackCrystals (elementsProj X (X.p ⋙ unitPairs k)) ⋙
      pullbackCrystals (unitsQuadricMap X) =
        pullbackCrystals ((elementsProj _ (zero X).lineQuadric).comp q) :=
    pullbackCrystals_comp rfl
  rw [e₁] at h₀
  obtain ⟨j⟩ := (isUnitCone_comp_forget hK₀ adj).nonempty_iso h₀
  exact (isUnitCone_comp_forget hK adj).of_iso (R.mapIso i ≪≫ (R.commShiftIso (a - 1)).app K₀ ≪≫
    (shiftFunctor _ (a - 1)).mapIso j ≪≫
      (shiftFunctorAdd' _ (-1) (a - 1) (a - 2) (by omega)).symm.app _)

end LanglandsStatement.StackBundle

end
