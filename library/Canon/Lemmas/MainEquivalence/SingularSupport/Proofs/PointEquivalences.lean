import Canon.Lemmas.MainEquivalence.Deformations.Proofs.UnitShifts
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.PointSheaves
import Canon.Lemmas.MainEquivalence.SingularSupport.Proofs.ClassesAlong
import Canon.Lemmas.MainEquivalence.SingularSupport.Proofs.ModuleFunctionals
import Canon.Lemmas.MainEquivalence.SingularSupport.Proofs.PointFunctionals

/-!
# Functionals on a sheaf at a point

Let a dg point of a prestack go to a point over the ground field.  The graded maps of the module of
a sheaf at the dg point to the residue field of the point are maps of the inverse image of the sheaf
at the point, and classes of degree two act by the classes along deformations of the point.

## Main results

* `SatakeTheory.MainEquivalence.exists_gradedFunctionals`: the graded maps and the action.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial SSet InfinityCat CommDGAlgCat
open DerivedGeometry DerivedGeometry.DG DerivedGeometry.DGModule
open DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open SSet (hoObj)

namespace SatakeTheory.MainEquivalence

attribute [local instance] FreeGenerators.order DivisionRing.toRatAlgebra
  quasicategory_underlyingSSet_qcohMonoidal preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh
  additive_shift_hoQCoh pretriangulated_hoQCoh preadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours monoidalPreadditiveColours
  commShiftPullback isTriangulated_pullbackColourMap linearColours linear_pullbackColourMap
  monoidalLinearColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y : Prestack k} {σ : Y.points _⦋0⦌}
  {K : CommAlgCat.{u} k}

/-- Endomorphisms of a shift of the structure sheaf of a point are scalars. -/
theorem exists_eq_smul_of_iso {Z : Prestack k} (hZ : IsPointwiseEquivalence (toPoint Z)) {n : ℤ}
    {L L' : ColoursQCoh hm Z} (e : L ≅ (𝟙_ _)⟦n⟧) (a : L ≅ L') (m : L ⟶ L') :
    ∃ c : k, m = c • a.hom := by
  obtain ⟨g, hg⟩ := (shiftFunctor _ n).map_surjective (e.inv ≫ m ≫ a.inv ≫ e.hom)
  obtain ⟨c, rfl⟩ := exists_eq_smul_id_unit hZ g
  have := _root_.MainEquivalence.linear_shiftColours (hm := hm) Z n
  refine ⟨c, ?_⟩
  rw [Functor.map_smul, CategoryTheory.Functor.map_id] at hg
  rw [← cancel_epi e.inv, ← cancel_mono (a.inv ≫ e.hom), Category.assoc, ← hg]
  simp

/-- Isomorphisms with the value of a functor, from an equality. -/
theorem exists_iso_eqToHom {B C : Type*} [Category* B] [Category* C] {F : B ⥤ C} {X : C} {V M : B}
    (h : X = F.obj V) (r : V ≅ M) :
    ∃ t : X ≅ F.obj M, ∃ h, t.hom = eqToHom h ≫ F.map r.hom :=
  ⟨eqToIso h ≪≫ F.mapIso r, h, by simp⟩

omit [Quasicategory (DGAlgebra k)] in
/-- The module of a sheaf at a dg point, over the slice. -/
theorem stableValue_obj_hoPull {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hy : (dgPoints.algebra Y).app _ y = algebraVertex R)
    (hy' : (dgPoints.algebra (pointSlice Y y.1.1)).app _ (pointSlice.identityDGPoint Y y) =
      algebraVertex R) {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌} {M : SemifreeModule R.1.obj}
    (hM : (Prestack.pointValue hy).app _ x = moduleObject _ M) :
    (stableValue hy').obj ((hoPull (pointSlice.toBase Y y.1.1)).obj (hoObj x)) =
      stableObject M := by
  have h : hoPull (pointSlice.toBase Y y.1.1) ⋙ stableValue hy' = stableValue hy :=
    (StableHomotopy.map_comp _ _).symm.trans (congrArg _ (underlyingPullback_comp_pointValue _ hy'
      (pointSlice.dgPointsMap_identityDGPoint Y y) hy))
  exact (Functor.congr_obj h (hoObj x)).trans (congrArg hoObj hM)

/-- **Functionals on a sheaf at a point**: graded maps from a module to the residue field at a point
are maps of inverse images at the point, and classes of degree two act by the classes along
deformations. -/
theorem exists_gradedFunctionals (hK : Function.Bijective (algebraMap k K))
    (hσ : Y.proj.app _ σ = constantVertex K) {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hy : (dgPoints.algebra Y).app _ y = algebraVertex (algebraOf ((dgPoints.algebra Y).app _ y)))
    (ε : SSet.Edge y.1.1 σ) (G : FreeGenerators (algebraOf ((dgPoints.algebra Y).app _ y)).1)
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ y)).1 →ₐ[k] K}
    (hh : dgPoints.IsEvaluationAlong (edgeClass ε) θ) {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    {M : SemifreeModule (algebraOf ((dgPoints.algebra Y).app _ y)).1.obj}
    (hM : (Prestack.pointValue hy).app _ x = moduleObject _ M)
    {L : ColoursQCoh hm (pointSlice Y σ)} (e : L ≅ (𝟙_ _)⟦(2 : ℤ)⟧) :
    ∃ (J : ℕ → ColoursQCoh hm (pointSlice Y σ)) (a : ∀ n, J n ⊗ L ≅ J (n + 2))
      (Φ : ∀ n : ℕ, homHomology M.toDGModule (heartModule _ (.of _ (_ ⧸ RingHom.ker θ))).toDGModule
        (-n) ≃+ ((pullbackColourMap hm (pointSlice.toBase Y σ)).obj
          ((toColours hm Y).obj (hoObj x)) ⟶ J n)),
      (∀ n (c : k) z, Φ n (algebraMap k (zeroHomology
        (algebraOf ((dgPoints.algebra Y).app _ y)).1) c • z) = c • Φ n z) ∧
        ∀ {g} {d : ShiftDeformation K (Fin 1 → K) σ}
          (_ : d.IsPushforward (edgeClass ε) (G.shiftMap θ (fun _ : Fin 1 ↦ g) fun _ ↦ 1)) {f}
          (_ : IsClassAlong d f), ∃ c : k, ∀ (n : ℕ) (h : -2 + -n = -((n + 2 : ℕ) : ℤ)) z,
            Φ (n + 2) (homComp h z (contractAtiyah M (homClass g))) =
              c • (f ≫ Φ n z ▷ L ≫ (a n).hom) := by
  have hv := pointSlice.isStronglyInitial_identityDGPoint Y y (isEquivalence_toAnimated k)
  have hy' := _root_.MainEquivalence.algebra_identityDGPoint (hR := hy)
  have h₁ := exists_moduleColours hm hv hy'
  obtain ⟨E, _, _, _, ⟨e₀⟩, ⟨e₁⟩⟩ := h₁
  have h₂ := exists_pointFunctional hK hσ hh hy' e₀ e₁
  obtain ⟨w, hw, hw', κ, hκ, hκ'⟩ := h₂
  have h₃ := nonempty_shift_iso_tensorLeft hm (pointSlice Y y.1.1)
  obtain ⟨j⟩ := h₃
  let p := pointSlice.toBase Y y.1.1
  let F := pullbackColourMap hm (pointSlice.toBase (pointSlice Y y.1.1) (altSlice.edgeVertex _ ε)) ⋙
    pullbackColourMap hm w
  have hx : (stableValue hy').obj ((hoPull p).obj (hoObj x)) = stableObject M :=
    stableValue_obj_hoPull hy hy' hM
  let r : (pullbackColourMap hm p).obj ((toColours hm Y).obj (hoObj x)) ≅ E.obj (stableObject M) :=
    ((toColoursPull hm p).app (hoObj x)).symm ≪≫ e₁.app _ ≪≫ E.mapIso (eqToIso hx)
  have ht : (pullbackColourMap hm (pointSlice.toBase Y σ)).obj ((toColours hm Y).obj (hoObj x)) =
      F.obj ((pullbackColourMap hm p).obj ((toColours hm Y).obj (hoObj x))) :=
    ((areIdentified_colourPullback₃ hw).obj_eq _).symm
  have ht := exists_iso_eqToHom ht r
  obtain ⟨t, ht⟩ := ht
  have h₄ := exists_shiftedFunctional_equiv hv e₁ (F := F) j hκ t
  obtain ⟨Φ, hΦ, hΦ'⟩ := h₄
  let a₀ : L ≅ F.obj ((𝟙_ _)⟦(1 : ℤ)⟧ ⊗ (𝟙_ _)⟦(1 : ℤ)⟧) := e ≪≫ (unitShiftIso F j).symm
  refine ⟨fun n => F.obj (tensorPowers _ n), fun n => whiskerLeftIso _ a₀ ≪≫
    Functor.Monoidal.μIso F _ _ ≪≫ F.mapIso (α_ _ _ _).symm, Φ, hΦ', fun {g d} hd {f} hf => ?_⟩
  have h₅ := hf.exists_functional_comp hy' e₁ hw hw' j _ hκ' e G hd r t ht
  obtain ⟨m, hm'⟩ := h₅
  have h₆ := exists_eq_smul_of_iso (isPointwiseEquivalence_toPoint_slice hK hσ) e a₀ m
  obtain ⟨c, rfl⟩ := h₆
  refine ⟨c, fun n h z => ?_⟩
  refine (hΦ _ _).trans ((comp_shiftedFunctional_homComp hm' n h z).trans ?_)
  exact congrArg (fun s => c • (f ≫ s ▷ L ≫ _)) (hΦ _ _).symm

end SatakeTheory.MainEquivalence
