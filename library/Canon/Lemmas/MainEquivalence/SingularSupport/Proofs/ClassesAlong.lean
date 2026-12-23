import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ClassAlong
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ClassFunctionals
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.DerivedThickening
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.PushforwardSlices
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SlicePullbacks
import Canon.Lemmas.MainEquivalence.SingularSupport.Proofs.DerivedPointMaps
import Canon.Lemmas.MainEquivalence.SplitSections.Proofs.PointModules

/-!
# Classes along deformations of a point

Let a dg point of a prestack go to a point over the ground field.  A class of degree two on the
module of a sheaf at the dg point gives a deformation of the point, and along it the sheaf has a
class.  On graded maps of inverse images at the point the two classes act alike, up to a scalar.

## Main results

* `SatakeTheory.MainEquivalence.IsClassAlong.exists_functional_comp`: the action.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial SSet InfinityCat CommDGAlgCat DerivedGeometry
open DerivedGeometry.DG DerivedGeometry.DGModule DerivedGeometry.Prestack LanglandsSpectral
open LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor Functor.LaxMonoidal

namespace SatakeTheory.MainEquivalence

attribute [local instance] FreeGenerators.order DivisionRing.toRatAlgebra
  quasicategory_underlyingSSet_qcohMonoidal preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh
  additive_shift_hoQCoh pretriangulated_hoQCoh preadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours monoidalPreadditiveColours
  commShiftPullback isTriangulated_pullbackColourMap linearColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y : Prestack k} {σ : Y.points _⦋0⦌}
  {K : CommAlgCat.{u} k} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {ε : SSet.Edge y.1.1 σ}
  (hy : (dgPoints.algebra (pointSlice Y y.1.1)).app _ (pointSlice.identityDGPoint Y y) =
    algebraVertex (algebraOf ((dgPoints.algebra Y).app _ y)))
  {E : StableHomotopy (isStableCategory_moduleCategory
    (algebraOf ((dgPoints.algebra Y).app _ y))) ⥤ ColoursQCoh hm (pointSlice Y y.1.1)}
  [E.CommShift ℤ] (e₁ : toColours hm _ ≅ stableValue hy ⋙ E)
  {w : pointSlice Y σ ⟶ pointSlice (pointSlice Y y.1.1) (altSlice.edgeVertex _ ε)}
  (hw : w ≫ pointSlice.toBase _ _ ≫ pointSlice.toBase Y _ = pointSlice.toBase Y σ)
  (hw' : (Hom.points w).app _ (pointSlice.identityPoint Y σ) = pointSlice.identityPoint _ _)
  (j : shiftFunctor (ColoursQCoh hm (pointSlice Y y.1.1)) (1 : ℤ) ≅ tensorLeft ((𝟙_ _)⟦(1 : ℤ)⟧))
  (N : SemifreeModule (algebraOf ((dgPoints.algebra Y).app _ y)).1.obj)
  {κ : (pullbackColourMap hm (pointSlice.toBase _ _) ⋙ pullbackColourMap hm w).obj
    (E.obj (stableObject N)) ⟶ 𝟙_ _}
  (hκ : ∀ f : (pullbackColourMap hm _ ⋙ pullbackColourMap hm w).obj _ ⟶ 𝟙_ _, ∃ s, f = κ ≫ s)

include hw e₁ hw' hκ in
/-- **Composition with a class of degree two** is composition with the class along a deformation. -/
theorem IsClassAlong.exists_functional_comp
    {d : ShiftDeformation K (Fin 1 → K) σ} {M : ColoursQCoh hm Y}
    {L : ColoursQCoh hm (pointSlice Y σ)} (e : L ≅ (𝟙_ _)⟦(2 : ℤ)⟧)
    {f : (pullbackColourMap hm (pointSlice.toBase Y σ)).obj M ⟶
      (pullbackColourMap hm (pointSlice.toBase Y σ)).obj M ⊗ L} (hf : IsClassAlong d f)
    (G : FreeGenerators (algebraOf ((dgPoints.algebra Y).app _ y)).1)
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ y)).1 →ₐ[k] K} {g}
    (hd : d.IsPushforward (edgeClass ε) (G.shiftMap θ (fun _ : Fin 1 ↦ g) fun _ ↦ 1))
    {M' : ColoursQCoh hm (pointSlice Y y.1.1)}
    (r : (pullbackColourMap hm (pointSlice.toBase _ _)).obj M ≅ M')
    (t : (pullbackColourMap hm (pointSlice.toBase Y σ)).obj M ≅
      (pullbackColourMap hm (pointSlice.toBase _ _) ⋙ pullbackColourMap hm w).obj M')
    (ht : ∃ h, t.hom = eqToHom h ≫
      (pullbackColourMap hm (pointSlice.toBase _ _) ⋙ pullbackColourMap hm w).map r.hom) :
    ∃ m : L ⟶ (pullbackColourMap hm _ ⋙ pullbackColourMap hm w).obj
        ((𝟙_ _)⟦(1 : ℤ)⟧ ⊗ (𝟙_ _)⟦(1 : ℤ)⟧),
      ∀ {n : ℕ} (h : (2 : ℤ) + n = (n + 2 : ℕ))
        (z : ShiftedHom M' (E.obj (stableObject N)) (n : ℤ)),
        shiftedFunctional j (pullbackColourMap hm _ ⋙ pullbackColourMap hm w) κ
          (z.comp ((shiftedClass 2 (contractAtiyah N (homClass g))).map E) h) =
            (t.inv ≫ f ≫ t.hom ▷ L) ≫
              shiftedFunctional j (pullbackColourMap hm _ ⋙ pullbackColourMap hm w) κ z ▷ L ≫
                _ ◁ m ≫ μ (pullbackColourMap hm _ ⋙ pullbackColourMap hm w) _ _ ≫
                  (pullbackColourMap hm _ ⋙ pullbackColourMap hm w).map
                    (α_ (tensorPowers _ n) _ _).inv := by
  obtain ⟨ε', D, u, hu, l, hε', hD, hu', hx⟩ := hf
  obtain ⟨φ, q, ρ, g', hφ, hq, hρ, hg'⟩ := exists_sliceMap_pushforward ε hd hε'
  have h₁ : ∃ ρ' : SSet.Edge (X := (pointSlice Y y.1.1).points) (altSlice.edgeVertex _ ε)
      ((Hom.points q).app _ D.point),
      (Hom.points (pointSlice.toBase Y y.1.1)).app _ ρ'.edge = Y.points.σ 0 σ := by
    rw [hD]
    exact ⟨ρ, hρ⟩
  obtain ⟨ρ', hρ'⟩ := h₁
  obtain ⟨i, _, hi⟩ : ∃ i : (pullbackColourMap hm (pointSlice.toBase _ _) ⋙
      pullbackColourMap hm w) ⋙ pullbackColourMap hm u ≅ pullbackColourMap hm q ⋙
        pullbackColourMap hm D.baseIncl, NatTrans.IsMonoidal i.hom ∧ ∀ M, ∃ e,
          i.hom.app ((pullbackColourMap hm (pointSlice.toBase Y _)).obj M) = eqToHom e :=
    exists_pullback_iso_of_pointSlice hm hq ρ' hρ' hw hw' hu hu'
  have := pointSlice.quasicategory_base Y
  have := pointSlice.quasicategory_base (pointSlice Y (resolvedDGPoint d.point).1.1)
  have hv := pointSlice.isStronglyInitial_identityDGPoint Y y (isEquivalence_toAnimated k)
  have hz := pointSlice.isStronglyInitial_identityDGPoint Y (resolvedDGPoint d.point)
    (isEquivalence_toAnimated k)
  have hS := _root_.MainEquivalence.algebra_identityDGPoint (hR := (rfl : (dgPoints.algebra Y).app _
    (resolvedDGPoint d.point) = algebraVertex (resolvedAlgebra _)))
  have hZ := isPointwiseEquivalence_toPoint_base D
  have hue : IsPointwiseEquivalence u := isPointwiseEquivalence_of_isStronglyInitial u
    (HomInitial.isStronglyInitial_identity D.point) (hu' ▸ HomInitial.isStronglyInitial_identity σ)
  obtain ⟨E', _, _, _, ⟨e₀⟩, -⟩ := exists_moduleColours hm hz hS
  have : ∀ M N, IsIso (D.baseAdj.projectionMap M N) := (derivedThickening D).isIso_projectionMap
  exact exists_comp_shiftedFunctional D.isDerivation_baseTriangle hZ hue i j
    (fun v w a => exists_map_eq_of_point hZ D.baseAdj e₀ v w a) hκ
    (fun v ψ => exists_map_shiftedClass_comp_eq hv hy e₁ hz hS hg' G hφ N hZ D.baseAdj v ψ)
    (hi M) r (congrArg (fun F => F.obj M) (pullbackColourMap_comp hm hq))
    ((pullbackSquare hm hu).app M) (pullbackSquare_hom_app hm hu M) t ht e l hx

end SatakeTheory.MainEquivalence
