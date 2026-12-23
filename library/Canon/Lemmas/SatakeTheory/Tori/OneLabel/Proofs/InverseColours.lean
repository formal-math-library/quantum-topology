import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ChainEnds
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.EndDegrees

/-!
# Colours that undo each other

Let two D-modules on chains of one label act on crystals on bundles of a torus and undo each other,
and let neither vanish at the rational chains that shift the degrees by `l` and by `-l`.  Then each
is invertible on the chains that shift the degrees like this, and zero at all other chains.

## Main definitions and results

* `SatakeTheory.Tori.IsDegreeLine`: crystals that are invertible on the bundles of given degrees and
  zero off them.
* `SatakeTheory.Tori.isUnit_of_undone`, `SatakeTheory.Tori.vanishesAt_of_undone`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
  LanglandsTheory.Hecke LanglandsStatement.ModuleOperation
open DerivedGeometry.ClassicalPrestack (deRhamMap elementsProj restrictPointsLift)
open DerivedGeometry.Prestack (sheafPullback pullbackClass sheafClass underlyingPullback)
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.OneLabel

noncomputable section

namespace SatakeTheory.Tori

/-- An object with a split monomorphism to zero is zero. -/
theorem isZero_of_isSplitMono {C : Type*} [Category* C] {x y : C} {f : x ⟶ y} (hf : IsSplitMono f)
    (hy : IsZero y) : IsZero x where
  unique_to z := ⟨⟨⟨f ≫ hy.to_ z⟩, fun g => by
    rw [← Category.id_comp g, ← IsSplitMono.id f, Category.assoc, hy.eq_of_src (_ ≫ g) (hy.to_ z)]
    rfl⟩⟩
  unique_from z := ⟨⟨⟨hy.from_ z ≫ retraction f⟩, fun g => by
    rw [← Category.comp_id g, ← IsSplitMono.id f, ← Category.assoc,
      hy.eq_of_tgt (g ≫ _) (hy.from_ z)]
    rfl⟩⟩

section Lines

variable {k : Type u} [Field k] [CharZero k] {V W Y : ClassicalPrestack k}

/-- A product with a pullback is zero where the pullback is. -/
theorem isZero_obj_of_mul_pullback {P K : (Prestack.QCoh W.deRham : SSet.{u + 1}) _⦋0⦌}
    {S : W.toBasedCategory ⥤ᵇ Y.toBasedCategory} {M : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌}
    (h : sheafClass P = sheafClass K * pullbackClass (deRhamMap S) (sheafClass M))
    (G : V.toBasedCategory ⥤ᵇ W.toBasedCategory)
    (hM : IsZero ((sheafPullback (deRhamMap (G.comp S))).obj (hoObj M))) :
    IsZero ((sheafPullback (deRhamMap G)).obj (hoObj P)) := by
  rw [← hoObj_underlyingPullback] at hM ⊢
  refine isZero_of_sheafClass_eq_mul (B := (underlyingPullback (deRhamMap G)).app _ K) ?_ hM
  rw [← Prestack.pullbackClass_sheafClass, ← Prestack.pullbackClass_sheafClass,
    ← Prestack.pullbackClass_sheafClass, h, map_mul, pullbackClass_deRhamMap_comp, mul_comm]

/-- The target of a map that is an isomorphism at a point vanishes where the source does. -/
theorem vanishesAt_iff_of_isIso {P : (Prestack.QCoh W.deRham : SSet.{u + 1}) _⦋0⦌}
    {T : W.toBasedCategory ⥤ᵇ Y.toBasedCategory} {N : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌}
    {η : hoObj P ⟶ (sheafPullback (deRhamMap T)).obj (hoObj N)} {a : W.obj}
    (h : IsIso ((sheafPullback (deRhamMap (elementsProj W (coyoneda.obj (op a))))).map η)) :
    VanishesAt (hoObj N) (T.obj a) ↔ VanishesAt (hoObj P) a :=
  (vanishesAt_obj_iff T a).symm.trans (@asIso _ _ _ _ _ h).isZero_iff.symm

/-- A factor of a product that has an isomorphism to an invertible sheaf is invertible. -/
theorem isUnit_pullbackClass_of_isIso {P K : (Prestack.QCoh W.deRham : SSet.{u + 1}) _⦋0⦌}
    {c : Prestack.SheafClasses W.deRham} (h : sheafClass P = sheafClass K * c)
    {T : W.toBasedCategory ⥤ᵇ Y.toBasedCategory} {N : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌}
    {η : hoObj P ⟶ (sheafPullback (deRhamMap T)).obj (hoObj N)}
    {F : V.toBasedCategory ⥤ᵇ W.toBasedCategory} (hi : IsIso ((sheafPullback (deRhamMap F)).map η))
    (hN : IsUnit (pullbackClass (deRhamMap F) (pullbackClass (deRhamMap T) (sheafClass N)))) :
    IsUnit (pullbackClass (deRhamMap F) (sheafClass K)) := by
  rw [← pullbackClass_eq_of_isIso hi, h, map_mul] at hN
  exact isUnit_of_mul_isUnit_left hN

/-- A product with a sheaf that is invertible at a point vanishes there exactly when the sheaf that
is pulled back vanishes at its image. -/
theorem vanishesAt_image_iff {P K : (Prestack.QCoh W.deRham : SSet.{u + 1}) _⦋0⦌}
    {S : W.toBasedCategory ⥤ᵇ Y.toBasedCategory} {N : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌}
    (h : sheafClass P = sheafClass K * pullbackClass (deRhamMap S) (sheafClass N)) {a : W.obj}
    (hK : IsUnit (pullbackClass (deRhamMap (elementsProj W (coyoneda.obj (op a))))
      (sheafClass K))) : VanishesAt (hoObj N) (S.obj a) ↔ VanishesAt (hoObj P) a := by
  rw [Prestack.pullbackClass_sheafClass, mul_comm] at h
  have e := vanishesAt_iff_of_isUnit h hK
  rw [hoObj_underlyingPullback] at e
  exact (vanishesAt_obj_iff S a).symm.trans e.symm

end Lines

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))} {r : ℕ}

/-- A crystal on bundles with a root and a tuple of points is invertible on the bundles of given
degrees and zero off them. -/
def IsDegreeLine {s : ℕ} (χ : Fin r → (AddMonoidAlgebra k ℤ →ₐc[k] H)) (d : Fin r → ℤ)
    (M : (Prestack.QCoh (rootedTuples L s).deRham : SSet.{u + 1}) _⦋0⦌) : Prop :=
  IsLineOn (Y := rootedTuples L s) (fun y => HasDegrees χ d y.fst.point) (fun y => offPart (k := k)
    (Y := bunStack X (hopfGroup k H)) (HasDegrees χ d) y.fst.point) M

variable {Y Z : HeckeActionOperad.{u + 1}} {h : Y ⟶ Z} {a : Fin Y.points.index.card}
  (ha : actingInputs (mapOperation h) = {a}) (hone : ∃! j, Reaches (mapOperation h) a j)
  (f : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) {d : Fin r → ℤ}
  {K K' : (Prestack.QCoh (rootedCurveFibre L (mapOperation h)).deRham : SSet.{u + 1}) _⦋0⦌}
  {M N : (Prestack.QCoh (rootedTuples L Z.size).deRham : SSet.{u + 1}) _⦋0⦌}
  (hK : HasProductArrow (startCentre L (mapOperation h)) (startTuple L h) (endTuple L h) K M N)
  (hM : IsDegreeLine (coordinate f) d M)

include hH ha hone hK hM in
/-- At a chain whose first bundle has the degrees of the crystal the value of the action vanishes
exactly when the acting D-module does. -/
theorem vanishesAt_endTuple_iff {c : (rootedCurveFibre L (mapOperation h)).obj}
    (hc : HasDegrees (coordinate f) d ((cutFunctor (GlobalCut.start _)).obj
      ((forgetCurveRoots L _).obj c))) :
    VanishesAt (hoObj N) ((endTuple L h).obj c) ↔ VanishesAt (hoObj K) c := by
  have := Prestack.quasicategory_qcoh (rootedCurveFibre L (mapOperation h)).deRham
  obtain ⟨P, η, hη, hP, hcl⟩ := hK
  refine (vanishesAt_iff_of_isIso (isIso_map_finish hH hη hP ha hone (e := f) (d := d)
    (fun G hG => isZero_obj_of_mul_pullback hcl G (hM.2 (G.comp (startTuple L h)) hG)) hc)).trans
      (vanishesAt_iff_of_isUnit hcl ?_)
  rw [← pullbackClass_deRhamMap_comp]
  exact hM.1 _ fun v => hc.of_hom ((cutFunctor _).map ((forgetCurveRoots L _).map v.2))

variable (hK' : HasProductArrow (startCentre L (mapOperation h)) (startTuple L h) (endTuple L h) K'
    N M) (t : StackLine.Iso (StackLine.trivial (bunStack X (hopfGroup k H))) L)
  {ι : Type u} [Fintype ι] (i₀ : ι) {j : ι → Fin (mapOperation h).tgt.size} (hj : IsStep j)
  {l : Fin r → ℤ}
  (h₀ : ∀ c : (rootedCurveFibre L (mapOperation h)).obj,
    Nonempty ((rootedCurveFibre L (mapOperation h)).p.obj c ≅ CommAlgCat.of k k) →
      endDegrees L _ (coordinate f) d (d + l) c → ¬VanishesAt (hoObj K) c)
  (h₁ : ∀ c : (rootedCurveFibre L (mapOperation h)).obj,
    Nonempty ((rootedCurveFibre L (mapOperation h)).p.obj c ≅ CommAlgCat.of k k) →
      endDegrees L _ (coordinate f) (d + l) d c → ¬VanishesAt (hoObj K') c)

include hH ha hone hK hK' hM t i₀ hj h₀ h₁ in
/-- **A D-module that undoes another is invertible** on the chains that lead back to the degrees of
a crystal on which it does. -/
theorem isUnit_of_undone {V : ClassicalPrestack k}
    (F : V.toBasedCategory ⥤ᵇ (rootedCurveFibre L (mapOperation h)).toBasedCategory)
    (hF : ∀ v, endDegrees L _ (coordinate f) (d + l) d (F.obj v)) :
    IsUnit (pullbackClass (deRhamMap F) (sheafClass K')) := by
  have := Prestack.quasicategory_qcoh (rootedCurveFibre L (mapOperation h)).deRham
  obtain ⟨P, η, hη, hP, hcl⟩ := hK'
  have hu : IsUnit (pullbackClass (deRhamMap (endDegreesι L (mapOperation h) (coordinate f) (d + l)
      d)) (pullbackClass (deRhamMap (endTuple L h)) (sheafClass M))) := by
    rw [← pullbackClass_deRhamMap_comp]
    exact hM.1 _ fun v => v.2.2
  have hi := isIso_map_endDegrees hH hη hP ha hone f hu fun c hc hd =>
    not_vanishesAt_of_mul_pullback hc hcl (h₁ c hc hd) fun hN => by
      obtain ⟨b, ⟨i⟩, hb⟩ := (exists_chain_ends f t i₀ hj (y := (startTuple L h).obj c) hd.1 d).2
      refine h₀ b ?_ ⟨hb, ?_⟩ ((vanishesAt_endTuple_iff hH ha hone f hK hM hb).1 (hN.of_hom i.hom))
      · exact hc.map fun j => ((rootedTuples L Z.size).p.mapIso i).symm ≪≫ j
      · exact hd.1.of_hom i.hom.fst.point
  have h := (isUnit_pullbackClass_of_isIso hcl hi hu).map
    (pullbackClass (deRhamMap (restrictPointsLift (hP := endDegrees_of_hom) F hF)))
  rwa [← pullbackClass_deRhamMap_comp] at h

omit h₀ h₁ hK hK' hM in
include hH ha hone t i₀ hj in
/-- **A D-module that is undone by another vanishes** at the chains that do not shift the degrees by
`l`, if both do not vanish at the rational chains that shift the degrees by `l` and by `-l`. -/
theorem vanishesAt_of_undone
    (hMN : ∀ d, ∃ M N : (Prestack.QCoh (rootedTuples L Z.size).deRham : SSet.{u + 1}) _⦋0⦌,
      IsDegreeLine (coordinate f) d M ∧
      HasProductArrow (startCentre L (mapOperation h)) (startTuple L h) (endTuple L h) K M N ∧
      HasProductArrow (startCentre L (mapOperation h)) (startTuple L h) (endTuple L h) K' N M)
    (h₀ : ∀ (d : Fin r → ℤ) (c : (rootedCurveFibre L (mapOperation h)).obj),
      Nonempty ((rootedCurveFibre L (mapOperation h)).p.obj c ≅ CommAlgCat.of k k) →
        endDegrees L _ (coordinate f) d (d + l) c → ¬VanishesAt (hoObj K) c)
    (h₁ : ∀ (d : Fin r → ℤ) (c : (rootedCurveFibre L (mapOperation h)).obj),
      Nonempty ((rootedCurveFibre L (mapOperation h)).p.obj c ≅ CommAlgCat.of k k) →
        endDegrees L _ (coordinate f) (d + l) d c → ¬VanishesAt (hoObj K') c)
    {c : (rootedCurveFibre L (mapOperation h)).obj} {d d' : Fin r → ℤ}
    (hc : HasDegrees (coordinate f) d ((cutFunctor (GlobalCut.start _)).obj
      ((forgetCurveRoots L _).obj c)))
    (hc' : HasDegrees (coordinate f) d' ((cutFunctor (finish _)).obj
      ((forgetCurveRoots L _).obj c))) (hd : d' ≠ d + l) : VanishesAt (hoObj K) c := by
  have := Prestack.quasicategory_qcoh (rootedCurveFibre L (mapOperation h)).deRham
  obtain ⟨M, N, hM, hK, hK'⟩ := hMN d
  refine (vanishesAt_endTuple_iff hH ha hone f hK hM hc).1 ?_
  obtain ⟨b, ⟨i⟩, hb⟩ := (exists_chain_ends f t i₀ hj (y := (endTuple L h).obj c) hc' (d' - l)).1
  obtain ⟨M', N', hM', hK₁, hK₁'⟩ := hMN (d' - l)
  have hi : HasDegrees (coordinate f) (d' - l + l) ((cutFunctor (GlobalCut.start _)).obj
      ((forgetCurveRoots L _).obj b)) := by
    rw [sub_add_cancel]
    exact hc'.of_hom i.hom.fst.point
  have hu := isUnit_of_undone hH ha hone f hK₁ hM' hK₁' t i₀ hj (h₀ _) (h₁ _)
    (elementsProj (rootedCurveFibre L (mapOperation h)) (coyoneda.obj (op b)))
      fun v => endDegrees_of_hom v.2 ⟨hi, hb⟩
  obtain ⟨P, η, hη, hP, hcl⟩ := hK'
  have hT : VanishesAt (hoObj M) ((endTuple L h).obj b) := hM.2 _ fun v =>
    (hb.of_hom v.2.fst.point).offPart fun h => hd (sub_eq_iff_eq_add.1 h)
  exact VanishesAt.of_hom ((vanishesAt_image_iff hcl hu).2 (isZero_of_isSplitMono
    (isSplitMono_map_finish hH hη hP ha hone f b) ((vanishesAt_obj_iff _ b).2 hT))) i.inv

end SatakeTheory.Tori

end
