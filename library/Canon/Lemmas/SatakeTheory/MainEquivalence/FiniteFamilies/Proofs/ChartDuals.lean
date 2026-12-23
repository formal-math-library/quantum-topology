import Canon.Lemmas.CategoryTheory.Triangulated.ProjectiveDimension
import Canon.Lemmas.SatakeTheory.MainEquivalence.FiniteFamilies.Proofs.DualDegrees
import Canon.Lemmas.SatakeTheory.MainEquivalence.FiniteFamilies.Proofs.EmptyCharts
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.AffineSheaves
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.FunctionValues
import Canon.Lemmas.SatakeTheory.MainEquivalence.Resolutions.Proofs.SheafDegrees

/-!
# Duals of direct images that are finite over a chart

Let an affine family be finite and of projective dimension at most `n` over a smooth chart of a
stack.  Then the direct image of its structure sheaf has a dual on the chart, in degrees at most
`n`.

## Main results

* `SatakeTheory.MainEquivalence.DirectImage.hasDualLE`: direct images between affines.
* `SatakeTheory.MainEquivalence.AffineFamily.hasDualLE_hoPull_image`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
  Triangulated.CompactThick

namespace CategoryTheory

/-- Maps from the unit to the shifts of a dual object. -/
theorem subsingleton_unit_hom_shift {C : Type*} [Category* C] [MonoidalCategory C] [HasShift C ℤ]
    {X X' : C} [ExactPairing X X'] [(tensorRight X').CommShift ℤ] {i : ℤ}
    [Subsingleton (X ⟶ (𝟙_ C)⟦i⟧)] : Subsingleton (𝟙_ C ⟶ X'⟦i⟧) :=
  ((((λ_ X).homCongr (Iso.refl _)).symm.trans (tensorRightHomEquiv (𝟙_ C) X X' ((𝟙_ C)⟦i⟧))).trans
    ((Iso.refl _).homCongr (((tensorRight X').commShiftIso i).app (𝟙_ C) ≪≫
      (shiftFunctor C i).mapIso (λ_ X')))).symm.subsingleton

end CategoryTheory

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {S W : Prestack k} {x : DiscretePoint W.proj}
  (hx : IsStronglyInitial x.pt) {y : DiscretePoint S.proj} (hy : IsStronglyInitial y.pt) {g : S ⟶ W}
  {φ : x.R ⟶ y.R} {e : Edge x.pt ((Hom.points g).app _ y.pt)}
  (he : W.proj.app _ e.edge = (discreteEdge φ).edge) (D : DirectImage g)

/-- Functions on an affine act on maps from the structure sheaf. -/
def functionsEquiv : (End (unitObject W))ᵐᵒᵖ ≃+* x.R :=
  (RingEquiv.op (RingEquiv.ofBijective (ordinaryValue x.over)
    (bijective_ordinaryValue x.over hx))).trans (RingEquiv.toOpposite x.R).symm

include hx in
/-- Functions have degree zero. -/
theorem subsingleton_shift_unitObject {n : ℤ} (hn : n ≠ 0) :
    Subsingleton ((unitObject W)⟦n⟧ ⟶ unitObject W) :=
  have : Subsingleton (unitObject W ⟶ (shiftEquiv' (StableHomotopy (isStableCategory_qcoh W)) n (-n)
      (add_neg_cancel n)).inverse.obj (unitObject W)) :=
    subsingleton_unitObject_shift hx x.over (neg_ne_zero.2 hn)
  ((shiftEquiv' _ n (-n) (add_neg_cancel n)).toAdjunction.homEquiv (unitObject W)
    (unitObject W)).subsingleton

namespace DirectImage

include hy in
/-- Sections of direct images have degree zero. -/
theorem subsingleton_shift_hom {n : ℤ} (hn : n ≠ 0) :
    Subsingleton ((unitObject W)⟦n⟧ ⟶ D.sheaf) := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh W)
    (hD := isStableCategory_qcoh S) (preservesSmallColimits_underlyingPullback_field g)
  have := subsingleton_shift_unitObject hy hn
  have : Subsingleton ((hoPull g).obj ((unitObject W)⟦n⟧) ⟶ unitObject S) :=
    (Iso.homCongr (((hoPull g).commShiftIso n).app _ ≪≫
      (shiftFunctor _ n).mapIso (eqToIso (hoPull_obj_unitObject g))) (Iso.refl _)).subsingleton
  exact ⟨fun _ _ => D.hom_ext (this.elim _ _)⟩

include hy he in
/-- The sections of a direct image from an affine to another one are functions. -/
theorem exists_addEquiv : ∃ L : (unitObject W ⟶ D.sheaf) ≃+ y.R,
    ∀ a m, L (a ≫ m) = φ.hom (ordinaryValue x.over a) * L m := by
  let L (s : unitObject W ⟶ D.sheaf) : y.R := ordinaryValue y.over (pullSection g s ≫ D.counit)
  have hL : Function.Bijective L := by
    refine (bijective_ordinaryValue y.over hy).comp ?_
    have h := (eqToIso (hoPull_obj_unitObject g)).homFromEquiv.bijective.comp
      (D.bijective (unitObject W))
    exact (congrArg Function.Bijective (funext fun s => by
      rw [pullSection, Category.assoc]
      rfl)).mpr h
  refine ⟨AddEquiv.mk' (Equiv.ofBijective L hL) fun s t => ?_, fun a s => ?_⟩
  · change ordinaryValue y.over (pullSection g (s + t) ≫ D.counit) = _
    rw [pullSection_add, Preadditive.add_comp]
    exact map_add (ordinaryValue y.over) _ _
  · have h : pullSection g (a ≫ s) ≫ D.counit = pullFunction g a ≫ pullSection g s ≫ D.counit := by
      simp [pullFunction, pullSection]
    change ordinaryValue y.over (pullSection g (a ≫ s) ≫ D.counit) = _
    rw [h, ← ordinaryValue_pullFunction x.over y.over g he a, mul_comm]
    exact map_mul (ordinaryValue y.over) _ _

variable (hfin : φ.hom.toRingHom.Finite) {n : ℕ} (hn : HasProjectiveDimensionLE
  ((ModuleCat.restrictScalars φ.hom.toRingHom).obj (.of y.R y.R)) n)

include hx hy he hfin hn

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- The sections of a direct image form a finite module, of the projective dimension of the
functions. -/
theorem hasProjectiveDimensionLE :
    Module.Finite (End (unitObject W))ᵐᵒᵖ (unitObject W ⟶ D.sheaf) ∧
      HasProjectiveDimensionLE (ModuleCat.of (End (unitObject W))ᵐᵒᵖ
        (unitObject W ⟶ D.sheaf)) n := by
  obtain ⟨L, hL⟩ := D.exists_addEquiv hy he
  let σ := functionsEquiv hx
  let l : (unitObject W ⟶ D.sheaf) ≃ₛₗ[RingHomClass.toRingHom σ]
      (ModuleCat.restrictScalars φ.hom.toRingHom).obj (.of y.R y.R) :=
    { L with map_smul' := fun r m => hL r.unop m }
  have : Module.Finite x.R ((ModuleCat.restrictScalars φ.hom.toRingHom).obj (.of y.R y.R)) := hfin
  exact ⟨.of_surjective l.symm.toLinearMap l.symm.surjective,
    ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv.{u, u + 1} σ.symm l.symm n⟩

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours isTriangulatedColours hasCoproductsColours
  commShiftToColours isTriangulated_toColours commShiftRightColours

/-- **Direct images between affines**, finite and of projective dimension at most `n`, have a dual
in degrees at most `n`. -/
theorem hasDualLE [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
    [IsNoetherianRing x.R] : HasDualLE hm n D.sheaf := by
  let O := unitObject W
  let M := D.sheaf
  have : IsNoetherianRing (End O)ᵐᵒᵖ :=
    isNoetherianRing_of_ringEquiv x.R (functionsEquiv hx).symm
  obtain ⟨_, hn'⟩ := D.hasProjectiveDimensionLE hx hy he hfin hn
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh W) (isCocomplete_qcoh W)
  obtain ⟨hM, hd⟩ := Triangulated.prop_of_hasProjectiveDimensionLE
    (fun Z hZ => isZero_of_forall_unitObject hx x.over hZ)
    (fun n => subsingleton_shift_unitObject hx) (factorsFiniteSums.{u} _)
    (factorsFiniteSums_unitObject hx x.over).2 (Z := O)
    (fun i hi => subsingleton_unitObject_shift hx x.over hi.ne')
    (fun n => D.subsingleton_shift_hom hy) hn'
  obtain ⟨c, hc, -⟩ := Tori.exists_dgPoint_of_isStronglyInitial hx x.over
  let E := toColours hm W
  have : E.asEquivalence.functor.Additive := inferInstanceAs (toColours hm W).Additive
  have : E.inv.Additive := E.asEquivalence.inverse_additive
  obtain ⟨X', ⟨_⟩⟩ := (factorsFiniteSums_iff_exactPairing (hm := hm)
    (isPerfectArtinStack_of_isStronglyInitial hc) (E.obj M)).1
      (Triangulated.factorsFiniteSums_of_fullyFaithful (F := E.inv)
        ((factorsFiniteSums.{u} _).prop_of_iso (E.asEquivalence.unitIso.app M) hM))
  let M' := E.objPreimage X'
  let _ : ExactPairing (E.obj M) (E.obj M') := exactPairingCongrRight (E.objObjPreimageIso X')
  obtain ⟨v⟩ := nonempty_toColours_unitObject_iso hm W
  refine ⟨M', connectiveHo_of_value hc fun a m hm' =>
    (forall_unit_shift_hom_eq_zero_iff (hm := hm) hc).1 (fun f => ?_) a, ⟨inferInstance⟩⟩
  have : Subsingleton (M ⟶ O⟦(n : ℤ) - m⟧) := hd _ (by lia)
  have : Subsingleton (E.obj M ⟶ (𝟙_ (ColoursQCoh hm W))⟦(n : ℤ) - m⟧) :=
    ((Functor.FullyFaithful.ofFullyFaithful E).homEquiv.trans
      ((Iso.refl _).homCongr ((E.commShiftIso ((n : ℤ) - m)).app O ≪≫
        (shiftFunctor _ _).mapIso v))).symm.subsingleton
  have := subsingleton_unit_hom_shift (X := E.obj M) (X' := E.obj M') (i := (n : ℤ) - m)
  have : Subsingleton ((𝟙_ (ColoursQCoh hm W))⟦m⟧ ⟶ E.obj (M'⟦(n : ℤ)⟧)) :=
    (((shiftEquiv' _ m (-m) (add_neg_cancel m)).toAdjunction.homEquiv (𝟙_ _)
      (E.obj (M'⟦(n : ℤ)⟧))).trans ((Iso.refl _).homCongr ((shiftFunctor _ (-m)).mapIso
        ((E.commShiftIso (n : ℤ)).app M') ≪≫
          (shiftFunctorAdd' _ (n : ℤ) (-m) (n - m) (by lia)).symm.app _))).subsingleton
  exact this.elim _ _

end DirectImage

namespace AffineFamily

variable [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))
  {Y : Prestack k} {R : Type u} [CommRing R] [Algebra k R] (F : AffineFamily Y R)

open Limits (pullback.fst) in
/-- **Families that are finite over a smooth chart**, of projective dimension at most `n`, have
direct images with a dual in degrees at most `n` there. -/
theorem hasDualLE_hoPull_image (hY : HasAffineDiagonal Y.proj)
    (w : DiscretePoint Y.proj) [Algebra.Smooth k w.R]
    {q : DiscretePoint (chartBaseChange w F.map).hom} (hq : IsStronglyInitial q.pt)
    (e : Edge (DiscretePoint.identity w).pt
      ((pullback.fst (chartMap Y w.pt) (Hom.points (pathReplacement.proj F.map))).app _ q.pt))
    (hfin : (DiscretePoint.hom (x := DiscretePoint.identity w) (y := q.map _ rfl)
      e).hom.toRingHom.Finite) {n : ℕ}
    (hn : HasProjectiveDimensionLE ((ModuleCat.restrictScalars (DiscretePoint.hom
      (x := DiscretePoint.identity w) (y := q.map _ rfl) e).hom.toRingHom).obj (.of q.R q.R)) n) :
    HasDualLE hm n ((hoPull (pointSlice.toBase Y w.pt)).obj F.image) := by
  have := animatedAlgebras.quasicategory k
  let p := pathReplacement.proj F.map
  have hp : leftFibrations (Hom.points p) := pathReplacement.leftFibrations_points F.map
  have ha : IsAffineMorphism (Hom.points p) := isAffineMorphism_points_of_dgPointsMap _
    (Prestack.isAffineMorphism_pathReplacement_proj F.map (isEquivalence_toAnimated k) hY
      ⟨_, F.isStronglyInitial_point⟩)
  let t := pointSlice.toBase Y w.pt
  let g := strictPullback.fst t p hp
  let x₀ : DiscretePoint (Prestack.pointSlice Y w.pt).proj := DiscretePoint.identity w
  let q₀ : DiscretePoint (strictPullback t p hp).proj := q
  obtain ⟨D, hD⟩ := (DirectImage.ofAdjunction F.adj).exists_pathReplacement
  let D' : DirectImage g := ⟨(hoPull t).obj D.sheaf, _, D.bijective_restrictFunctional
    (strictPullback.condition t p hp).symm hp ha (strictPullback.isPullback_points t p hp).flip⟩
  have : IsNoetherianRing x₀.R := Algebra.FiniteType.isNoetherianRing k w.R
  obtain ⟨e', he', -⟩ := DiscretePoint.exists_edge_over (Prestack.pointSlice Y w.pt).property
    (x := x₀) (y := q₀.map _ (Hom.points_proj g)) e
  have h : HasDualLE hm n D'.sheaf := D'.hasDualLE (x := x₀) (y := q₀)
    (HomInitial.isStronglyInitial_identity w.pt) hq he' hfin hn
  exact (congrArg (fun M => HasDualLE hm n ((hoPull t).obj M)) hD).mp h

end AffineFamily

end SatakeTheory.MainEquivalence
