import Canon.Lemmas.MainEquivalence.LineImages.Graphs
import Canon.Lemmas.MainEquivalence.LineImages.TowerLift

/-!
# Sections of families of affine spaces

The points of a section of a family of affine spaces are those whose elements are given functions,
so sections are closed.  Two pullbacks of the same maps of prestacks are isomorphic.

## Main results

* `SatakeTheory.MainEquivalence.exists_inverse_of_isPullback`: pullbacks are unique.
* `SatakeTheory.MainEquivalence.cutOut_section`: sections are closed.
-/

noncomputable section

universe u

open CategoryTheory Limits InfinityCat SatakeTheory.OneLabel
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack (pointsMap)
open LanglandsTheory.Kashiwara (CutOut avoiding cutOut_avoiding)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {X Y : ClassicalPrestack k}

/-- The identity, with the same elements. -/
theorem timesFunctorMap_id (Φ : CommAlgCat.{u} k ⥤ Type u) (X : ClassicalPrestack k) :
    timesFunctorMap Φ (BasedFunctor.id X.toBasedCategory) = BasedFunctor.id _ := by
  have key {R : CommAlgCat.{u} k} (x : Φ.obj R) : Φ.map (𝟙 R) x = x := by
    rw [Φ.map_id]
    rfl
  exact based_ext (elements_functor_ext rfl fun z => congrArg (Sigma.mk z.1) (key z.2))

/-- The identity of a family of affine spaces. -/
theorem affineTowerMap_id (X : ClassicalPrestack k) : ∀ d,
    affineTowerMap (BasedFunctor.id X.toBasedCategory) d = BasedFunctor.id _
  | 0 => rfl
  | d + 1 => (congrArg (timesFunctorMap _) (affineTowerMap_id X d)).trans (timesFunctorMap_id _ _)

variable {P Q Q' : ClassicalPrestack k}
  {b : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} {s : P.toBasedCategory ⥤ᵇ Y.toBasedCategory}
  {t : Q.toBasedCategory ⥤ᵇ X.toBasedCategory} {a : Q.toBasedCategory ⥤ᵇ P.toBasedCategory}
  {t' : Q'.toBasedCategory ⥤ᵇ X.toBasedCategory} {a' : Q'.toBasedCategory ⥤ᵇ P.toBasedCategory}

/-- **Two pullbacks of the same maps** are isomorphic. -/
theorem exists_inverse_of_isPullback
    (sq : IsPullback (pointsMap t) (pointsMap a) (pointsMap b) (pointsMap s))
    (sq' : IsPullback (pointsMap t') (pointsMap a') (pointsMap b) (pointsMap s)) :
    ∃ (l : Q.toBasedCategory ⥤ᵇ Q'.toBasedCategory) (m : Q'.toBasedCategory ⥤ᵇ Q.toBasedCategory),
      l.comp m = BasedFunctor.id _ ∧ m.comp l = BasedFunctor.id _ ∧
        (l.comp t' = t ∧ l.comp a' = a) ∧ m.comp t = t' ∧ m.comp a = a' := by
  have w : t.comp b = a.comp s := based_ext (NerveCone.nerveMap_injective sq.w)
  have w' : t'.comp b = a'.comp s := based_ext (NerveCone.nerveMap_injective sq'.w)
  obtain ⟨l, h₁, h₂⟩ := exists_lift_of_isPullback sq' w
  obtain ⟨m, h₃, h₄⟩ := exists_lift_of_isPullback sq w'
  refine ⟨l, m, ext_of_isPullback sq ?_ ?_, ext_of_isPullback sq' ?_ ?_, ⟨h₁, h₂⟩, h₃, h₄⟩
  · exact (congrArg l.comp h₃).trans h₁
  · exact (congrArg l.comp h₄).trans h₂
  · exact (congrArg m.comp h₁).trans h₃
  · exact (congrArg m.comp h₂).trans h₄

section Sections

variable {n : ℕ}
  {σ : Y.toBasedCategory ⥤ᵇ (affineTower Y n).toBasedCategory}
  (hσ : σ.comp (affineTowerProj Y n) = BasedFunctor.id _)

include hσ

/-- **Sections of families of affine spaces are closed.** -/
theorem cutOut_section : CutOut (affineTower Y n) {x | ∃ y, Nonempty (σ.obj y ⟶ x)}
    (avoiding _ {x | ∃ y, Nonempty (σ.obj y ⟶ x)}) := by
  classical
  let ρ := (affineTowerProj Y n).comp σ
  let c := affineTowerCoord Y n
  let d (a : (affineTower Y n).obj) (i : Fin n) : (affineTower Y n).p.obj a :=
    c a i - (eqToHom (ρ.w_obj a)).hom (c (ρ.obj a) i)
  have hd {a b : (affineTower Y n).obj} (φ : a ⟶ b) (i : Fin n) :
      ((affineTower Y n).p.map φ).hom (d a i) = d b i := by
    have h : eqToHom (ρ.w_obj a) ≫ (affineTower Y n).p.map φ =
        (affineTower Y n).p.map (ρ.map φ) ≫ eqToHom (ρ.w_obj b) := by
      have := Functor.congr_hom ρ.w φ
      rw [Functor.comp_map] at this
      simp [this]
    rw [map_sub, map_affineTowerCoord φ i]
    exact congrArg (c b i - ·) ((congrArg (fun ψ => ψ.hom (c (ρ.obj a) i)) h).trans
      (congrArg (eqToHom (ρ.w_obj b)).hom (map_affineTowerCoord (ρ.map φ) i)))
  have h0 (y : Y.obj) (i : Fin n) : d (σ.obj y) i = 0 := by
    have key {a b : (affineTower Y n).obj} (h : a = b)
        (h' : (affineTower Y n).p.obj a = (affineTower Y n).p.obj b) :
        (eqToHom h').hom (c a i) = c b i := by
      subst h
      rfl
    exact sub_eq_zero.2 (key (congrArg (fun F => σ.obj (F.obj y)) hσ) _).symm
  refine cutOut_avoiding fun a => ⟨Finset.univ.image (d a), fun b φ => ?_⟩
  have hb : (∀ x ∈ Finset.univ.image (d a), ((affineTower Y n).p.map φ).hom x = 0) ↔
      ∀ i, d b i = 0 := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, hd]
  refine Iff.trans (b := ∀ i, d b i = 0) ⟨?_, fun h => ?_⟩ hb.symm
  · rintro ⟨y, ⟨g⟩⟩ i
    rw [← hd g, h0, map_zero]
  · have e : (affineTowerProj Y n).obj (ρ.obj b) = (affineTowerProj Y n).obj b :=
      congrArg (fun F => F.obj ((affineTowerProj Y n).obj b)) hσ
    obtain ⟨f, -⟩ := exists_affineTower_hom (eqToHom (ρ.w_obj b)) (eqToHom e)
      (IsHomLift.of_fac' _ _ _ ((affineTowerProj Y n).w_obj _) ((affineTowerProj Y n).w_obj b)
        (by rw [eqToHom_map, eqToHom_trans, eqToHom_trans])) fun i => (sub_eq_zero.1 (h i)).symm
    exact ⟨_, ⟨f⟩⟩

/-- Maps between the points of a section are those of the base. -/
theorem bijective_section_map (a b : Y.obj) : Function.Bijective (σ.map : (a ⟶ b) → _) := by
  have e : σ.toFunctor ⋙ (affineTowerProj Y n).toFunctor = 𝟭 _ := congrArg (fun F => F.toFunctor) hσ
  have : (σ.toFunctor ⋙ (affineTowerProj Y n).toFunctor).Full := e ▸ inferInstance
  have : (σ.toFunctor ⋙ (affineTowerProj Y n).toFunctor).Faithful := e ▸ inferInstance
  have := Functor.Full.of_comp_faithful σ.toFunctor (affineTowerProj Y n).toFunctor
  have := Functor.Faithful.of_comp σ.toFunctor (affineTowerProj Y n).toFunctor
  exact ⟨σ.toFunctor.map_injective, σ.toFunctor.map_surjective⟩

end Sections

end SatakeTheory.MainEquivalence

end
