import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.TuplesCover
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FunctionScalars
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.RationalPoints

/-!
# Functions at rational points

A rational point of a scheme is a point of its de Rham prestack, with a strongly initial dg point
over the resolution of the field.  There functions are constants, and a section that generates a
sheaf is not zero.

## Main results

* `SatakeTheory.CoarseFunctor.exists_deRhamPoint`: the points.
* `SatakeTheory.CoarseFunctor.hoPull_map_eq_smul_id`: functions.
* `SatakeTheory.CoarseFunctor.map_ne_zero_of_isIso_comp`: sections.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  Opposite Simplicial SSet
open DeRhamCrystal (parameters)
open LanglandsTheory.CrystalPoint (finiteTypePoints finiteTypePoints_algebra schemePrestack)
open LanglandsStatement (chartPoint)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- Points with values in the ground field are rational points. -/
theorem exists_left_eq (x' : parameters (CommAlgCat.of k k) ⟶ X) :
    ∃ x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X,
      @Eq (Spec (CommRingCat.of k) ⟶ X.left) x'.left x.left := by
  have h₁ : (parameters (CommAlgCat.of k k)).hom = 𝟙 (Spec (CommRingCat.of k)) := Spec.map_id _
  obtain ⟨f, hf⟩ : ∃ f : Spec (CommRingCat.of k) ⟶ X.left, x'.left = f := ⟨_, rfl⟩
  have h₂ : f ≫ X.hom = 𝟙 _ := (congrArg (· ≫ X.hom) hf.symm).trans ((Over.w x').trans h₁)
  exact ⟨Over.homMk (U := Over.mk (𝟙 (Spec (CommRingCat.of k)))) f h₂, hf⟩

variable [CharZero k]

/-- Dg points that go to a classical point lie over the resolution of its algebra. -/
theorem isOverResolution_of_finiteTypePoints {Y : Prestack k}
    {c : Y ⟶ (schemePrestack X).deRham} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {q : ReductionPoint X}
    (h : (dgPointsMap c).app _ y = (finiteTypePoints X).app (op ⦋0⦌) (nerveEquiv.symm q)) :
    IsOverResolution y q.1.obj :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra c) (op ⦋0⦌)) y).symm.trans
    ((congrArg ((dgPoints.algebra _).app (op ⦋0⦌)) h).trans ((ConcreteCategory.congr_hom
      (NatTrans.congr_app (finiteTypePoints_algebra X) (op ⦋0⦌)) (nerveEquiv.symm q)).trans
        (congrArg ((resolvedPoints k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))))

/-- **Rational points** of a scheme are points of its de Rham prestack. -/
theorem exists_deRhamPoint (x' : parameters (CommAlgCat.of k k) ⟶ X) :
    ∃ (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (z : point k ⟶ (schemePrestack X).deRham)
      (v : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌),
      @Eq (Spec (CommRingCat.of k) ⟶ X.left) x'.left x.left ∧
      toPoint _ ≫ z = (schemeDeRham k).map x ∧ IsStronglyInitial v ∧
        (dgPointsMap z).app _ v = (finiteTypePoints X).app (op ⦋0⦌)
          (nerveEquiv.symm (chartPoint k x')) := by
  obtain ⟨x, hx⟩ := exists_left_eq x'
  have : IsIso (toPoint ((schemeDeRham k).obj (Over.mk (𝟙 (Spec (CommRingCat.of k)))))) :=
    isIso_of_isIso_points (LanglandsSpectral.isIso_proj_schemeDeRham_point k)
  have hz := IsIso.hom_inv_id_assoc (toPoint ((schemeDeRham k).obj
    (Over.mk (𝟙 (Spec (CommRingCat.of k)))))) ((schemeDeRham k).map x)
  obtain ⟨v, hv, hv'⟩ := exists_isStronglyInitial_rationalPoint hz hx
  exact ⟨x, _, v, hx, hz, hv, hv'⟩

variable {U : Prestack k} {r : point k ⟶ U} {v : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌}
  (h : IsOverResolution v (.of k k))

/-- The pullback of a function to a point is its value. -/
theorem hoPull_map_eq_smul_id (hv : IsStronglyInitial v) {κ : End (unitObject U)} {c : k}
    (hκ : functionAt h (pullFunction r κ) = c) : (hoPull r).map κ = c • 𝟙 _ := by
  have h₁ : pullFunction r κ = c • 1 := by
    refine (bijective_functionAt hv h).1 (hκ.trans ?_)
    rw [functionAt_smul, map_one]
    exact (mul_one c).symm
  have key : ∀ {K L : StableHomotopy (isStableCategory_qcoh (point k))} (u : K = L) (φ : K ⟶ K),
      (eqToHom u.symm ≫ φ) ≫ eqToHom u = c • 𝟙 L → φ = c • 𝟙 K := by
    rintro K _ rfl φ h
    simpa using h
  exact key (hoPull_obj_unitObject r) _ h₁

include h in
/-- A section that generates a sheaf is not zero at a point. -/
theorem map_ne_zero_of_isIso_comp {K L : StableHomotopy (isStableCategory_qcoh U)}
    {a : unitObject U ⟶ K} {g : K ⟶ L} (ha : IsIso (a ≫ g)) : (hoPull r).map a ≠ 0 := fun h₀ => by
  have h₁ : 𝟙 ((hoPull r).obj (unitObject U)) = 0 := by
    rw [← (hoPull r).map_id, ← IsIso.hom_inv_id (a ≫ g), Category.assoc, (hoPull r).map_comp, h₀,
      zero_comp]
  rw [hoPull_obj_unitObject] at h₁
  have : Nontrivial (CommAlgCat.of k k) := inferInstanceAs (Nontrivial k)
  have : Nontrivial (End (unitObject (point k))) := (functionAt h).domain_nontrivial
  exact one_ne_zero (α := End (unitObject (point k))) h₁

end SatakeTheory.CoarseFunctor

end
