import Canon.Lemmas.MainEquivalence.Centre.Proofs.PointCrystals
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.UnitDegree
import Canon.Lemmas.MainEquivalence.Transformations.Proofs.InverseSections
import Canon.Lemmas.MainEquivalence.Transformations.Proofs.RestrictionMaps

/-!
# Rotations of charts and sections of crystals

Let `m` and `s` be maps from a smooth chart `a` of a prestack to a smooth chart `b`, and `t` an
endomorphism of `b` with `m ≫ t = m`, while `s ≫ t` is `s` up to an element of the centre of the
prestack.  The sections of a crystal on `a` become sections on `b` along `m` and along `s`, and `t`
acts on those on `b`.  It fixes the sections along `m`, and on those along `s` it is the action of
the element of the centre.

## Main results

* `SatakeTheory.MainEquivalence.exists_chartRotation`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite SatakeTheory.CoarseFunctor
open DerivedGeometry.ClassicalPrestack (crystalFunctor pointSpec)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open DerivedGeometry.ReductionPoint (schemePointsPrestack)
open DerivedGeometry.SmoothCrystals (functionsModule)
open SatakeTheory.CoarseFunctor.Frame SatakeTheory.CoarseFunctor.Joint

namespace CategoryTheory

/-- Natural maps of elements along a fixed object. -/
theorem map_map_of_fixed {C C' D D' : Type*} [Category* C] [Category* C'] [Ring D] [Ring D']
    {H : C ⥤ ModuleCat.{u} D} {H' : C' ⥤ ModuleCat.{u} D'} {S : C ⥤ C'} {T : C' ⥤ C'}
    (hS : S ⋙ T = S) {Y : C} {Z : C'} {θ : S.obj Y ⟶ Z} {τ : T.obj Z ⟶ Z} {g : Y ⟶ Y}
    (hθ : ∃ p, T.map θ ≫ τ = eqToHom p ≫ S.map g ≫ θ) {u : ∀ N, H.obj N →+ H'.obj (S.obj N)}
    (hu : ∀ {N N'} (g : N ⟶ N') (x : H.obj N), u N' (H.map g x) = H'.map (S.map g) (u N x))
    {v : ∀ N, H'.obj N →+ H'.obj (T.obj N)}
    (hv : ∀ {N N'} (g : N ⟶ N') (x : H'.obj N), v N' (H'.map g x) = H'.map (T.map g) (v N x))
    (huv : ∀ N (x : H.obj N), H'.map (eqToHom (Functor.congr_obj hS N)) (v _ (u N x)) = u N x)
    (x : H.obj Y) : H'.map τ (v Z (H'.map θ (u Y x))) = H'.map θ (u Y (H.map g x)) := by
  obtain ⟨p, hp⟩ := hθ
  have h := congrArg (fun f => H'.map f (v _ (u Y x))) hp
  simp only [H'.map_comp, ConcreteCategory.comp_apply] at h
  rw [hv, h, hu]
  exact congrArg (fun z => H'.map θ (H'.map (S.map g) z)) (huv Y x)

end CategoryTheory

attribute [local instance] functionsModule

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- Inverse images along composites. -/
theorem inverseAlong_comp_of_fixed {f : A →ₐ[k] B} {t : B →ₐ[k] B} (h : ∀ r, t (f r) = f r) :
    inverseAlong f ⋙ inverseAlong t = inverseAlong f := by
  have hf : CommAlgCat.ofHom f ≫ CommAlgCat.ofHom t = CommAlgCat.ofHom f :=
    CommAlgCat.hom_ext (AlgHom.ext h)
  rw [← inverse_comp, ← Functor.map_comp, ← Functor.map_comp, ← op_comp, hf]

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [Algebra.Smooth k A] [Algebra.Smooth k B]

/-- The maps of sections of a crystal with a rotation. -/
theorem exists_rotationMaps {f g : A →ₐ[k] B} (hf : f.toRingHom.Flat) (hg : g.toRingHom.Flat)
    {t : B →ₐ[k] B} (ht : t.toRingHom.Flat) (htf : ∀ r, t (f r) = f r) (htg : ∀ r, t (g r) = g r)
    {S S' : AffineCrystals k A ⥤ AffineCrystals k B} {T : AffineCrystals k B ⥤ AffineCrystals k B}
    (hS : S = inverseAlong f) (hS' : S' = inverseAlong g) (hT : T = inverseAlong t)
    {O : AffineCrystals k A} {O' : AffineCrystals k B}
    (i : ModuleCat.of (differentialOperators k A) A ≅ (sectionModule k A).obj O)
    (i' : ModuleCat.of (differentialOperators k B) B ≅ (sectionModule k B).obj O')
    (hO : S.obj O = O') (hO' : S'.obj O = O') (hTO : T.obj O' = O')
    {P : differentialOperators k B} {Q : differentialOperators k A}
    (hP : ∀ b, (P : Module.End k B) b = 0 → t b = b) (hPf : ∀ r, (P : Module.End k B) (f r) = 0)
    (hPg : ∀ r, (P : Module.End k B) (g r) = g ((Q : Module.End k A) r))
    (hQ : (Q : Module.End k A) 1 = 0) {Y : AffineCrystals k A} {Z : AffineCrystals k B}
    (θ : S.obj Y ⟶ Z) [IsIso θ] (θ' : S'.obj Y ⟶ Z) [IsIso θ'] (τ : T.obj Z ⟶ Z) {γ : Y ⟶ Y}
    (h : ∃ p, T.map θ ≫ τ = eqToHom p ≫ θ)
    (h' : ∃ p, T.map θ' ≫ τ = eqToHom p ≫ S'.map γ ≫ θ') :
    ∃ (u u' : (sectionModule k A).obj Y →+ (sectionModule k B).obj Z)
      (v : (sectionModule k B).obj Z →+ (sectionModule k B).obj Z),
      (∀ x, P • u x = 0) ∧ (∀ y, y ∈ AddSubgroup.closure {y | ∃ (s : B) (x : _),
        (mulOperator s : differentialOperators k B) • u x = y}) ∧
      (∀ (P : differentialOperators k B) (Q : differentialOperators k A),
        (∀ r, (P : Module.End k B) (g r) = g ((Q : Module.End k A) r)) →
          ∀ x, P • u' x = u' (Q • x)) ∧
      (∀ e : B →+* A, (∀ r, e (g r) = r) → Function.Injective u') ∧
      (∀ (b : B) y, v ((mulOperator b : differentialOperators k B) • y) =
        (mulOperator (t b) : differentialOperators k B) • v y) ∧
      (∀ x, v (u x) = u x) ∧ ∀ x, v (u' x) = u' ((sectionModule k A).map γ x) := by
  subst hS hS' hT
  obtain ⟨u, hu, hus, huc, -⟩ := exists_sectionMap hf
  obtain ⟨u', hu', hus', -, hui⟩ := exists_sectionMap hg
  obtain ⟨v, hv, hvb, hvO⟩ := exists_sectionMap_fixed ht i' hTO
  have h₁ := map_sectionMap_eq hf htf rfl (inverseAlong_comp_of_fixed htf) i i' hO hTO hv hvb hvO
    (Q := 0) hP (fun r => (hPf r).trans (map_zero f).symm) rfl hu hus
  have h₂ := map_sectionMap_eq hg htg rfl (inverseAlong_comp_of_fixed htg) i i' hO' hTO hv hvb hvO
    hP hPg hQ hu' hus'
  let l {Y Z : AffineCrystals k B} (θ : Y ⟶ Z) := ((sectionModule k B).map θ).hom
  refine ⟨(l θ).toAddMonoidHom.comp (u Y), (l θ').toAddMonoidHom.comp (u' Y),
    (l τ).toAddMonoidHom.comp (v Z), fun x => ?_, fun y => ?_, fun P Q h x => ?_, fun e he => ?_,
    fun b y => ?_, fun x => ?_, map_map_of_fixed (inverseAlong_comp_of_fixed htg) h' hu' hv h₂⟩
  · refine ((l θ).map_smul P _).symm.trans (((congrArg (l θ) (hus Y P 0 (fun r =>
      (hPf r).trans (map_zero f).symm) x)).trans ?_))
    rw [zero_smul, map_zero, map_zero]
  · obtain ⟨y, rfl⟩ := ((sectionModule k B).mapIso (asIso θ)).toLinearEquiv.surjective y
    have h := AddSubgroup.mem_map_of_mem (l θ).toAddMonoidHom (huc Y y)
    rw [AddMonoidHom.map_closure] at h
    refine AddSubgroup.closure_mono ?_ h
    rintro _ ⟨_, ⟨s, x, rfl⟩, rfl⟩
    exact ⟨s, x, ((l θ).map_smul _ _).symm⟩
  · exact ((l θ').map_smul P _).symm.trans (congrArg (l θ') (hus' Y P Q h x))
  · exact ((sectionModule k B).mapIso (asIso θ')).toLinearEquiv.injective.comp (hui e he Y)
  · exact (congrArg (l τ) (hvb Z b y)).trans ((l τ).map_smul _ _)
  · have h : ∃ p, (inverseAlong t).map θ ≫ τ =
        eqToHom p ≫ (inverseAlong f).map (𝟙 Y) ≫ θ := by simpa using h
    refine (map_map_of_fixed (inverseAlong_comp_of_fixed htf) h hu hv h₁ x).trans ?_
    rw [CategoryTheory.Functor.map_id]
    rfl

end SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {X : ClassicalPrestack k}

/-- The functions on a chart are the sections of the structure sheaf. -/
theorem nonempty_functions_iso (a : X.obj) [Algebra.Smooth k (X.p.obj a)] {n : ℕ}
    (c : CoordinateSystem k (X.p.obj a) (Fin n)) :
    Nonempty (ModuleCat.of (differentialOperators k (X.p.obj a)) (X.p.obj a) ≅
      (sectionModule k (X.p.obj a)).obj ((chartRestriction a).obj (unitObject X.deRham))) := by
  obtain ⟨i⟩ := nonempty_chartComplex_unitObject_iso a c
  exact ⟨(DerivedCategory.singleHomologyIso _).symm ≪≫
    (DerivedCategory.homologyFunctor _ 0).mapIso i.symm⟩

omit [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] in
/-- The inverse images of crystals along a map of points, in terms of the algebras. -/
theorem crystalFunctor_obj_schemeMorphism {a b : X.obj} (m : a ⟶ b) :
    ((crystalFunctor (schemePointsPrestack (pointSpec b))
      (schemePointsPrestack (pointSpec a))).obj (schemeMorphism m) :
        AffineCrystals k (X.p.obj a) ⥤ AffineCrystals k (X.p.obj b)) =
      inverseAlong (X.p.map m).hom := by
  have h : ((crystalFunctor (schemePointsPrestack (pointSpec b))
      (schemePointsPrestack (pointSpec a))).obj (schemeMorphism m) :
        AffineCrystals k (X.p.obj a) ⥤ AffineCrystals k (X.p.obj b)) =
      inverse ((Scheme.schemePoints (CommRingCat.of k)).map
        ((algSpec (CommRingCat.of k)).map (X.p.map m).op)) := rfl
  exact h

omit [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] in
/-- Inverse images keep the structure sheaf. -/
theorem inverseAlong_obj_functions {a b : X.obj} (m : a ⟶ b) : (inverseAlong (X.p.map m).hom).obj
    ((chartRestriction a).obj (unitObject X.deRham)) =
      (chartRestriction b).obj (unitObject X.deRham) := by
  have h (w : X.obj) :
      (chartRestriction w).obj (unitObject X.deRham) = CoarseFunctor.unitObject _ :=
    hoPull_obj_unitObject _
  exact (congrArg (inverseAlong (X.p.map m).hom).obj (h a)).trans
    ((hoPull_obj_unitObject _).trans (h b).symm)

/-- **The maps of sections of a crystal with a rotation** of a chart. -/
theorem exists_chartRotation {a b : X.obj} [Algebra.Smooth k (X.p.obj a)]
    [Algebra.Smooth k (X.p.obj b)] {m s : a ⟶ b} {t : b ⟶ b} {z : X.baseCenter} (hτ : m ≫ t = m)
    (h : s ≫ t = z.1.app a ≫ s) (hm : (X.p.map m).hom.toRingHom.Flat)
    (hs : (X.p.map s).hom.toRingHom.Flat) (ht : (X.p.map t).hom.toRingHom.Flat)
    {d e : ℕ} (c : CoordinateSystem k (X.p.obj a) (Fin d))
    (c' : CoordinateSystem k (X.p.obj b) (Fin e))
    {P : differentialOperators k (X.p.obj b)} {Q : differentialOperators k (X.p.obj a)}
    (hP : ∀ r, (P : Module.End k _) r = 0 → (X.p.map t).hom r = r)
    (hPm : ∀ r, (P : Module.End k _) ((X.p.map m).hom r) = 0)
    (hPs : ∀ r, (P : Module.End k _) ((X.p.map s).hom r) =
      (X.p.map s).hom ((Q : Module.End k _) r))
    (hQ : (Q : Module.End k (X.p.obj a)) 1 = 0)
    (F : StableHomotopy (isStableCategory_qcoh X.deRham)) :
    ∃ (u u' : (chartModule a).obj F →+ (chartModule b).obj F)
      (v : (chartModule b).obj F →+ (chartModule b).obj F),
      (∀ x, P • u x = 0) ∧ (∀ y, y ∈ AddSubgroup.closure {y | ∃ (r : X.p.obj b) (x : _),
        (mulOperator r : differentialOperators k (X.p.obj b)) • u x = y}) ∧
      (∀ (P : differentialOperators k (X.p.obj b)) (Q : differentialOperators k (X.p.obj a)),
        (∀ r, (P : Module.End k _) ((X.p.map s).hom r) =
          (X.p.map s).hom ((Q : Module.End k _) r)) → ∀ x, P • u' x = u' (Q • x)) ∧
      (∀ e : X.p.obj b →+* X.p.obj a, (∀ r, e ((X.p.map s).hom r) = r) → Function.Injective u') ∧
      (∀ (r : X.p.obj b) y, v ((mulOperator r : differentialOperators k (X.p.obj b)) • y) =
        (mulOperator ((X.p.map t).hom r) : differentialOperators k (X.p.obj b)) • v y) ∧
      (∀ x, v (u x) = u x) ∧
      ∀ x, v (u' x) = u' ((chartModule a).map ((crystalAction X z).app F) x) := by
  have := (isStableCategory_qcoh X.deRham).quasicategory
  have hi := nonempty_functions_iso a c
  have hi' := nonempty_functions_iso b c'
  obtain ⟨i⟩ := hi
  obtain ⟨i'⟩ := hi'
  have htm (r) : (X.p.map t).hom ((X.p.map m).hom r) = (X.p.map m).hom r := by
    have h' : X.p.map m ≫ X.p.map t = X.p.map m := by rw [← X.p.map_comp, hτ]
    exact congrArg (fun f => f.hom r) h'
  have hts (r) : (X.p.map t).hom ((X.p.map s).hom r) = (X.p.map s).hom r := by
    have h' : X.p.map s ≫ X.p.map t = X.p.map s := by
      rw [← X.p.map_comp, h, X.p.map_comp, z.2 a, Category.id_comp]
    exact congrArg (fun f => f.hom r) h'
  let I {v w : X.obj} (m : v ⟶ w) : AffineCrystals k (X.p.obj v) ⥤ AffineCrystals k (X.p.obj w) :=
    (crystalFunctor (schemePointsPrestack (pointSpec w))
      (schemePointsPrestack (pointSpec v))).obj (schemeMorphism m)
  have hI {v w : X.obj} (m : v ⟶ w) : I m = inverseAlong (X.p.map m).hom :=
    crystalFunctor_obj_schemeMorphism m
  have hO {v w : X.obj} (m : v ⟶ w) : (I m).obj ((chartRestriction v).obj (unitObject X.deRham)) =
      (chartRestriction w).obj (unitObject X.deRham) :=
    (Functor.congr_obj (hI m) _).trans (inverseAlong_obj_functions m)
  let θ {v w : X.obj} (m : v ⟶ w) : (I m).obj ((chartRestriction v).obj F) ⟶
      (chartRestriction w).obj F := restrictionMap F m
  have hθ {v w : X.obj} (m : v ⟶ w) : IsIso (θ m) := isIso_restrictionMap F m
  have h₁ : ∃ p, (I t).map (θ m) ≫ θ t = eqToHom p ≫ θ m := exists_map_restrictionMap_comp F hτ
  have h₂ : ∃ p, (I t).map (θ s) ≫ θ t = eqToHom p ≫
      (I s).map ((chartRestriction a).map ((crystalAction X z).app F)) ≫ θ s :=
    exists_map_restrictionMap_of_centre F h
  exact exists_rotationMaps hm hs ht htm hts (hI m) (hI s) (hI t) i i' (hO m) (hO s) (hO t) hP hPm
    hPs hQ (θ m) (θ s) (θ t) h₁ h₂

end SatakeTheory.MainEquivalence

end
