import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Algebras
import Canon.Lemmas.LanglandsTheory.Family.LeftFibrationNerve
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.CartesianPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.RelativeLifting
import Mathlib.RingTheory.RingHom.Smooth

/-!
# Maps of prestacks with universal points

A map of prestacks in groupoids is affine if its points over each point `x` of the target are the
maps out of one of them, which lives over an algebra over that of `x`.

## Main definitions

* `SatakeTheory.Transforms.HasUniversalPoints`: affine maps, with a condition on the maps of algebras.
* `SatakeTheory.Transforms.smoothMaps`, `SatakeTheory.Transforms.polynomialMaps`: two such conditions.

## Main results

* `SatakeTheory.Transforms.HasUniversalPoints.of_isCartesian`: base change.
* `SatakeTheory.Transforms.HasUniversalPoints.comp`: composites.
* `SatakeTheory.Transforms.hasUniversalPoints_elementsProj`: prestacks of elements.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.Transforms

variable {k : Type u} [CommRing k]

variable (k) in
/-- The smooth maps of algebras. -/
def smoothMaps : MorphismProperty (CommAlgCat.{u} k) := fun _ _ f => f.hom.toRingHom.Smooth

variable (k) in
/-- The inclusions of algebras into polynomial algebras over them. -/
def polynomialMaps : MorphismProperty (CommAlgCat.{u} k) := fun _ B f =>
  ∃ (n : ℕ) (x : Fin n → B), BunUnipotent.IsFreeExtension f x

instance : (smoothMaps k).IsStableUnderComposition where
  comp_mem _ _ hf hg := RingHom.Smooth.comp hf hg

instance : (smoothMaps k).RespectsIso := .mk _
  (fun e _ hf => .comp (.of_bijective (CommAlgCat.algEquivOfIso e).bijective) hf)
  fun e _ hf => .comp hf (.of_bijective (CommAlgCat.algEquivOfIso e).bijective)

instance : (polynomialMaps k).RespectsIso := .mk _
  (fun e f ⟨n, x, h⟩ => ⟨n, x, fun C i y => by simpa [Iso.eq_inv_comp] using h C (e.inv ≫ i) y⟩)
  fun e f ⟨n, x, h⟩ => ⟨n, e.hom ∘ x, fun C i y => by
    obtain ⟨φ, ⟨h₁, h₂⟩, hu⟩ := h C i y
    refine ⟨e.inv ≫ φ, ⟨by simp [h₁], fun t => by simp [h₂]⟩, fun ψ ⟨h₃, h₄⟩ => ?_⟩
    rw [← hu (e.hom ≫ ψ) ⟨by simpa using h₃, fun t => h₄ t⟩, Iso.inv_hom_id_assoc]⟩

variable {E X Y P W : ClassicalPrestack k}

/-- Affine maps of prestacks whose maps of algebras satisfy `Q`: over each point `x` of the target
there is a universal point, and its algebra is one over that of `x` by a map in `Q`. -/
structure HasUniversalPoints (Q : MorphismProperty (CommAlgCat.{u} k))
    (q : E.toBasedCategory ⥤ᵇ X.toBasedCategory) : Prop where
  leftFibrations : SSet.leftFibrations (pointsMap q)
  exists_universal (x : X.obj) : ∃ (c : E.obj) (m : x ⟶ q.obj c),
    Q (imageMap q m) ∧ q.toFunctor.IsUniversalArrowTo m

variable {Q : MorphismProperty (CommAlgCat.{u} k)} {q : E.toBasedCategory ⥤ᵇ X.toBasedCategory}

/-- **Base change** of affine maps. -/
theorem HasUniversalPoints.of_isCartesian [Q.RespectsIso] (hq : HasUniversalPoints Q q)
    {t : W.toBasedCategory ⥤ᵇ E.toBasedCategory} {a : W.toBasedCategory ⥤ᵇ P.toBasedCategory}
    {s : P.toBasedCategory ⥤ᵇ X.toBasedCategory} (sq : IsCartesian t a q s) :
    HasUniversalPoints Q a where
  leftFibrations :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq hq.leftFibrations
  exists_universal p := by
    obtain ⟨c, m, hm, hu⟩ := hq.exists_universal (s.obj p)
    obtain ⟨p', φ, i, hφ⟩ := exists_lift_of_hom s p m
    obtain ⟨c', j, hj⟩ := LanglandsTheory.exists_isHomLift_of_leftFibrations hq.leftFibrations c i.hom
    obtain ⟨w, rfl, rfl⟩ := sq.exists_obj (IsHomLift.codomain_eq _ i.hom j)
    have hj' : q.map j ≫ eqToHom (sq.obj_eq w).symm = i.hom := by
      have h1 := IsHomLift.fac q.toFunctor i.hom j
      simpa using h1.symm
    have : IsIso j := by
      have h1 : q.map j = i.hom ≫ eqToHom (sq.obj_eq w) := by simp [← hj']
      have h2 : IsIso (X.p.map (q.map j)) := by
        rw [h1]
        infer_instance
      rw [map_map_eq, isIso_comp_left_iff, isIso_comp_right_iff] at h2
      exact isIso_of_isIso_map j
    have key {w' : W.obj} (χ : w ⟶ w') :
        m ≫ q.map (j ≫ t.map χ) ≫ eqToHom (sq.obj_eq w').symm = s.map (φ ≫ a.map χ) := by
      rw [s.map_comp, ← hφ, sq.map_eq, ← hj', q.map_comp]
      simp
    refine ⟨w, φ, ?_, fun w' => ⟨fun χ χ' h => ?_, fun ψ => ?_⟩⟩
    · have h1 : Q (X.p.map (s.map φ)) := by
        rw [← hφ, Functor.map_comp, Q.cancel_right_of_respectsIso]
        exact (Q.cancel_right_of_respectsIso _ _).1 hm
      rw [map_map_eq, Q.cancel_left_of_respectsIso, Q.cancel_right_of_respectsIso] at h1
      exact (Q.cancel_right_of_respectsIso _ _).2 h1
    · have h1 : t.map χ = t.map χ' := by
        rw [← cancel_epi j]
        refine (hu _).1 ((cancel_mono (eqToHom (sq.obj_eq w').symm)).1 ?_)
        exact (Category.assoc _ _ _).trans ((key χ).trans ((congrArg s.map h).trans
          ((key χ').symm.trans (Category.assoc _ _ _).symm)))
      refine sq.hom_ext h1 (P.hom_ext_of_factor φ ?_ h)
      have h2 : s.map (a.map χ) = s.map (a.map χ') := by rw [sq.map_eq, sq.map_eq, h1]
      have h3 := congrArg X.p.map h2
      rw [map_map_eq s (a.map χ), map_map_eq s (a.map χ')] at h3
      exact (cancel_mono _).1 ((cancel_epi _).1 h3)
    · obtain ⟨χ₁, h₁⟩ := (hu (t.obj w')).2 (s.map ψ ≫ eqToHom (sq.obj_eq w'))
      obtain ⟨χ₂, h₂, h₃⟩ := exists_factor_of_map s φ ψ
        (eqToHom (sq.obj_eq w) ≫ q.map (inv j ≫ χ₁) ≫ eqToHom (sq.obj_eq w').symm) (by
          have h₂ : q.map j ≫ q.map (inv j ≫ χ₁) = q.map χ₁ := by
            rw [← q.map_comp, IsIso.hom_inv_id_assoc]
          replace h₁ : m ≫ q.map χ₁ = s.map ψ ≫ eqToHom (sq.obj_eq w') := h₁
          rw [← hφ, ← hj']
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [reassoc_of% h₂, reassoc_of% h₁, eqToHom_trans, eqToHom_refl, Category.comp_id])
      obtain ⟨χ, -, rfl⟩ := sq.exists_map _ χ₂ h₃
      exact ⟨χ, h₂⟩

/-- **Composites** of affine maps. -/
theorem HasUniversalPoints.comp [Q.IsStableUnderComposition] (hq : HasUniversalPoints Q q)
    {p : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} (hp : HasUniversalPoints Q p) :
    HasUniversalPoints Q (q.comp p) where
  leftFibrations := MorphismProperty.comp_mem (W := SSet.leftHornInclusions.rlp) _ _
    hq.leftFibrations hp.leftFibrations
  exists_universal y := by
    obtain ⟨x, m, hm, hu⟩ := hp.exists_universal y
    obtain ⟨c, n, hn, hv⟩ := hq.exists_universal x
    exact ⟨c, m ≫ p.map n, imageMap_comp q p m n ▸ Q.comp_mem _ _ hm hn, (hu.comp_iff n).2 hv⟩

/-- **Prestacks of elements** with a universal element over each point. -/
theorem hasUniversalPoints_elementsProj {F : X.obj ⥤ Type u}
    (h : ∀ x : X.obj, ∃ (c : X.obj) (m : x ⟶ c) (v : F.obj c), Q (X.p.map m) ∧
      ∀ {y : X.obj} (f : x ⟶ y) (w : F.obj y), ∃! t : c ⟶ y, m ≫ t = f ∧ F.map t v = w) :
    HasUniversalPoints Q (elementsProj X F) where
  leftFibrations := leftFibrations_pointsMap_elementsProj X F
  exists_universal x := by
    obtain ⟨c, m, v, hm, hu⟩ := h x
    refine ⟨⟨c, v⟩, m, ?_, fun w => ⟨fun φ φ' h => CategoryOfElements.ext F _ _ ?_, fun f => ?_⟩⟩
    · change Q (X.p.map m ≫ 𝟙 _)
      rwa [Category.comp_id]
    · exact (hu _ w.2).unique ⟨rfl, φ.2⟩ ⟨h.symm, φ'.2⟩
    · obtain ⟨t, ht, -⟩ := hu f w.2
      exact ⟨⟨t, ht.2⟩, ht.1⟩

end SatakeTheory.Transforms

end
