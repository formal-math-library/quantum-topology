import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FunctionValues
import Canon.Lemmas.SatakeTheory.Unique.Proofs.LineCoverings

/-!
# Values of functions at points with automorphisms

The values of functions on a prestack at a family of points are fixed by the maps of the family. So
a function is constant if the automorphisms of one point fix only constants and functions are
determined by their values there.

## Main results

* `SatakeTheory.MainEquivalence.map_functionAt`: the values are fixed.
* `SatakeTheory.MainEquivalence.exists_pullFunction_eq_of_loop`: constant functions.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack

namespace SatakeTheory.MainEquivalence

open CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

/-- Functions on a prestack whose value at a dg point is constant come from the point. -/
theorem exists_pullFunction_eq {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {A : CommAlgCat.{u} k}
    (hw : IsOverResolution w A) (hi : Function.Injective (functionAt hw))
    {f : End (unitObject Y)} {c : k} (hf : functionAt hw f = algebraMap k A c) :
    ∃ a : End (unitObject (Prestack.point k)), pullFunction (toPoint Y) a = f := by
  have : IsIso (Prestack.point k).proj := inferInstanceAs (IsIso (𝟙 _))
  have : IsIso (dgPoints.algebra (Prestack.point k)) :=
    (isPullback_dgPoints (Prestack.point k)).isIso_snd_of_isIso
  let j := inv (dgPoints.algebra (Prestack.point k))
  let m : CommAlgCat.of k k ⟶ A := CommAlgCat.isInitialSelf.to A
  let v := j.app (op ⦋0⦌) ((resolvedPoints k).app (op ⦋0⦌) (nerveEquiv.symm (CommAlgCat.of k k)))
  have hv : IsOverResolution v (CommAlgCat.of k k) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (IsIso.inv_hom_id (dgPoints.algebra (Prestack.point k))) (op ⦋0⦌)) _
  have hv' : IsStronglyInitial v :=
    (isStronglyInitial_dgPoint_iff (Prestack.point k) trivialFibrations_point v).1
      ((hv.trans (resolvedPoints_app_nerveEquiv_symm _)).symm ▸
        TrivialTorsors.isStronglyInitial_resolvedGround)
  obtain ⟨a, ha⟩ := (bijective_functionAt hv' hv).2 c
  let E₀ := ((nerve.edgeMk m).map (resolvedPoints k)).map j
  have e : j.app (op ⦋0⦌) ((resolvedPoints k).app (op ⦋0⦌) (nerveEquiv.symm A)) =
      (dgPointsMap (toPoint Y)).app (op ⦋0⦌) w := by
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra (toPoint Y))
      (op ⦋0⦌)) w
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app
      (IsIso.hom_inv_id (dgPoints.algebra (Prestack.point k))) (op ⦋0⦌))
        ((dgPointsMap (toPoint Y)).app (op ⦋0⦌) w)
    exact (congrArg (j.app (op ⦋0⦌)) (h₁.trans hw)).symm.trans h₂
  refine ⟨a, hi ((functionAt_pullFunction hv hw (E₀.ofEq rfl e) (m := m) ?_ a).trans ?_)⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (IsIso.inv_hom_id (dgPoints.algebra (Prestack.point k))) (op ⦋1⦌)) _
  · rw [ha, hf]
    exact m.hom.commutes c

section Loops

variable {Q : Type (u + 1)} [Category.{u} Q] {B : Q ⥤ CommAlgCat.{u} k} {x : nerve Q ⟶ Y.points}
  {s : nerve Q ⟶ (dgPoints Y : SSet.{u + 1})} (hs : IsResolvedLift (nerveMap B) x s) {q : Q}

include hs in
/-- A lift of points lies over the resolutions of their algebras. -/
theorem isOverResolution_lift : IsOverResolution (s.app (op ⦋0⦌) (nerveEquiv.symm q)) (B.obj q) :=
  (hs.algebra_vertex q).trans (resolvedPoints_app_nerveEquiv_symm _).symm

/-- **Loops of points fix the values of functions.** -/
theorem map_functionAt (m : q ⟶ q) (f : End (unitObject Y)) :
    (B.map m).hom (functionAt (isOverResolution_lift hs) f) =
      functionAt (isOverResolution_lift hs) f := by
  have h := isOverResolution_lift hs (q := q)
  have hE := (hs.algebra_edge m).trans (resolvedPoints_app_edgeMk (B.map m)).symm
  exact (resolvedRing_sheafValueMap (unitObject Y) h h ((nerve.edgeMk m).map s) hE _).symm.trans
    (congrArg (resolvedRing (unitObject Y) h)
      (sheafValueMap_functionValue (unitObject Y) ((nerve.edgeMk m).map s) f))

/-- Functions are determined by their value at a dg point if sections are. -/
theorem injective_functionAt {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {A : CommAlgCat.{u} k}
    (h : IsOverResolution v A) (hi : Function.Injective (sectionValue (unitObject Y) v)) :
    Function.Injective (functionAt h) := fun a b hab => hi <| by
  have h' : functionValue (unitObject Y) v a = functionValue (unitObject Y) v b :=
    (resolvedRing (unitObject Y) h).injective hab
  have e := (sectionValue_comp (unitObject Y) a (𝟙 _)).trans ((congrArg
    (· • sectionValue (unitObject Y) v (𝟙 _)) h').trans
      (sectionValue_comp (unitObject Y) b (𝟙 _)).symm)
  rwa [Category.comp_id, Category.comp_id] at e

include hs in
/-- Functions that loops force to be constant come from the point. -/
theorem exists_pullFunction_eq_of_loop {m : q ⟶ q}
    (hm : ∀ r : B.obj q, (B.map m).hom r = r → ∃ c, r = algebraMap k _ c)
    (hi : Function.Injective (sectionValue (unitObject Y) (s.app (op ⦋0⦌) (nerveEquiv.symm q))))
    (f : End (unitObject Y)) :
    ∃ a : End (unitObject (Prestack.point k)), pullFunction (toPoint Y) a = f := by
  obtain ⟨c, hc⟩ := hm _ (map_functionAt hs m f)
  exact exists_pullFunction_eq (isOverResolution_lift hs) (injective_functionAt _ hi) hc

end Loops

end SatakeTheory.MainEquivalence

end
