import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.SectionComplement
import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# The complement of the graph of the affine line in the projective line

The complement of a rational point of the projective line is an affine line.  In the product of both
lines the complement of the graph of the inclusion is an affine plane.

## Main results

* `SatakeTheory.Transforms.exists_affineLine_graph`
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite MvPolynomial AlgebraicGeometry.projectiveLine
open AlgebraicGeometry (Spec projectiveLine IsOpenImmersion algSpec Proj grading Scheme)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace SatakeTheory.Transforms

/-- Translations are defined over the smaller ring. -/
@[reassoc]
theorem shearMap_lineBaseMap {R : Type u} [CommRing R] (A : Type u) [CommRing A] [Algebra R A]
    (c : R) (i : Fin 2) :
    shearMap (algebraMap R A c) i ≫ lineBaseMap R A = lineBaseMap R A ≫ shearMap c i := by
  have key (f g : grading 1 R →+*ᵍ grading 1 A) (hf hg) (h : f = g) :
      Proj.map f hf = Proj.map g hg := by
    subst h
    rfl
  refine (Proj.map_comp _ _ _ _).symm.trans ((key _ _ _ _ ?_).trans (Proj.map_comp _ _ _ _))
  refine DFunLike.ext _ _ fun p => ?_
  refine RingHom.congr_fun
    (f := (shear (algebraMap R A c) i).toRingHom.comp (lineBaseHom R A).toRingHom)
    (g := (lineBaseHom R A).toRingHom.comp (shear c i).toRingHom)
    (MvPolynomial.ringHom_ext (fun a => ?_) fun j => ?_) p
  · simp [shear_C, lineBaseHom_C]
  · obtain rfl | rfl : j = i ∨ j = i + 1 := by fin_cases i <;> fin_cases j <;> simp
    · simp [shear_X_self, lineBaseHom_X]
    · simp [shear_X_succ, lineBaseHom_X, lineBaseHom_C]

/-- An isomorphism carries complementary ranges to complementary ranges. -/
theorem range_comp_eq_compl {X Y Y' Z : Scheme.{u}} {f : X ⟶ Y} {g : Z ⟶ Y}
    (h : Set.range f = (Set.range g)ᶜ) (e : Y ⟶ Y') [IsIso e] :
    Set.range (f ≫ e) = (Set.range (g ≫ e))ᶜ := by
  have key {W : Scheme.{u}} (u : W ⟶ Y) : Set.range (u ≫ e) = e '' Set.range u := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun x => Scheme.Hom.comp_apply u e x)
  rw [key, key, h]
  exact Set.image_compl_eq e.homeomorph.bijective

/-- The complement of the graph over the polynomial ring. -/
theorem exists_range_eq_compl {k : Type u} [CommRing k] (c : k) (i : Fin 2) :
    ∃ (h : Spec (.of (MvPolynomial (Fin 1) (MvPolynomial (Fin 1) k))) ⟶
        (projectiveLine (MvPolynomial (Fin 1) k)).left)
      (s : Spec (.of (MvPolynomial (Fin 1) k)) ⟶ (projectiveLine (MvPolynomial (Fin 1) k)).left),
      IsOpenImmersion h ∧
      h ≫ (projectiveLine (MvPolynomial (Fin 1) k)).hom =
        Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 1) k) _)) ∧
      s ≫ (projectiveLine (MvPolynomial (Fin 1) k)).hom = 𝟙 _ ∧
      s ≫ lineBaseMap k _ = chart k (i + 1) ≫ shearMap c i ∧
      Set.range h = (Set.range s)ᶜ := by
  let x : MvPolynomial (Fin 1) k := X 0
  let c' : MvPolynomial (Fin 1) k := algebraMap k _ c
  refine ⟨(chart _ (i + 1 + 1) ≫ shearMap x (i + 1)) ≫ shearMap c' i,
    (Spec.map (CommRingCat.ofHom (eval fun _ : Fin 1 => x)) ≫ chart _ (i + 1)) ≫ shearMap c' i,
    inferInstanceAs (IsOpenImmersion ((_ ≫ _) ≫ _)), ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, shearMap_hom, shearMap_hom, chart_hom]
  · rw [Category.assoc, Category.assoc, shearMap_hom, chart_hom, ← Spec.map_comp]
    refine (congrArg Spec.map ?_).trans (Spec.map_id _)
    exact CommRingCat.hom_ext (RingHom.ext fun p => eval_C p)
  · rw [Category.assoc, Category.assoc, shearMap_lineBaseMap, chart_lineBaseMap_assoc,
      ← Category.assoc, ← Spec.map_comp]
    refine (congrArg (· ≫ _) ((congrArg Spec.map ?_).trans (Spec.map_id _))).trans
      (Category.id_comp _)
    refine CommRingCat.hom_ext (MvPolynomial.ringHom_ext (fun r => ?_) fun j => ?_)
    · simp
    · simp [x, Subsingleton.elim j 0]
  · exact range_comp_eq_compl (range_chart_shearMap x (i + 1)) _

variable (k : Type u) [Field k]

/-- The affine line. -/
abbrev affineLine : Over (Spec (.of k)) :=
  (algSpec (.of k)).obj (op (.of k (MvPolynomial (Fin 1) k)))

/-- **The complement of the graph of the affine line**. -/
theorem exists_affineLine_graph (b : Over.mk (𝟙 (Spec (.of k))) ⟶ projectiveLine k) :
    ∃ (j : affineLine k ⟶ projectiveLine k)
      (g : pullback (affineLine k).hom (affineLine k).hom ⟶
        pullback (affineLine k).hom (projectiveLine k).hom),
      IsOpenImmersion j.left ∧ Set.range j.left = (Set.range b.left)ᶜ ∧ IsOpenImmersion g ∧
        g ≫ pullback.fst _ _ = pullback.fst _ _ ∧ Set.range g =
          (Set.range (pullback.lift (𝟙 (affineLine k).left) j.left
            ((Category.id_comp _).trans (Over.w j).symm)))ᶜ := by
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1
    ((iSup_opensRange_chart k).ge (Set.mem_univ (b.left (default : Spec (.of k)))))
  obtain ⟨c, hc⟩ := exists_eq_eval k b.left (Over.w b) hi
  obtain ⟨h, s, h1, h2, h3, h4, h5⟩ := exists_range_eq_compl c i
  have hj : (chart k (i + 1) ≫ shearMap c i) ≫ (projectiveLine k).hom =
      Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k))) := by
    rw [Category.assoc, shearMap_hom, chart_hom]
  let j : affineLine k ⟶ projectiveLine k := Over.homMk (chart k (i + 1) ≫ shearMap c i) hj
  have h6 := (isPullback_lineBaseMap k (MvPolynomial (Fin 1) k)).flip
  have h7 := (isPullback_affineLine k (MvPolynomial (Fin 1) k)).flip
  let e₁ : (projectiveLine (MvPolynomial (Fin 1) k)).left ≅
      pullback (affineLine k).hom (projectiveLine k).hom := h6.isoPullback
  let e₂ : Spec (.of (MvPolynomial (Fin 1) (MvPolynomial (Fin 1) k))) ≅
      pullback (affineLine k).hom (affineLine k).hom := h7.isoPullback
  have h8 : IsOpenImmersion (chart k (i + 1) ≫ shearMap c i) := inferInstance
  refine ⟨j, e₂.inv ≫ h ≫ e₁.hom, h8, ?_, inferInstanceAs (IsOpenImmersion (_ ≫ _ ≫ _)), ?_, ?_⟩
  · rw [hc]
    exact range_chart_shearMap c i
  · refine (Category.assoc _ _ _).trans ((congrArg (e₂.inv ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (h ≫ ·) h6.isoPullback_hom_fst).trans h2))).trans ?_)
    exact h7.isoPullback_inv_fst
  · have h9 : s ≫ e₁.hom = pullback.lift (𝟙 (affineLine k).left) j.left
        ((Category.id_comp _).trans (Over.w j).symm) := by
      refine pullback.hom_ext ?_ ?_
      · exact (Category.assoc _ _ _).trans (((congrArg (s ≫ ·) h6.isoPullback_hom_fst).trans
          h3).trans (pullback.lift_fst _ _ _).symm)
      · exact (Category.assoc _ _ _).trans (((congrArg (s ≫ ·) h6.isoPullback_hom_snd).trans
          h4).trans (pullback.lift_snd _ _ _).symm)
    have h10 : Set.range (e₂.inv ≫ h ≫ e₁.hom) = Set.range (h ≫ e₁.hom) :=
      (congrArg Set.range (funext fun x => Scheme.Hom.comp_apply e₂.inv (h ≫ e₁.hom) x)).trans
        (e₂.inv.homeomorph.surjective.range_comp _)
    exact h10.trans ((range_comp_eq_compl h5 e₁.hom).trans
      (congrArg (fun u : Spec _ ⟶ _ => (Set.range u)ᶜ) h9))

end SatakeTheory.Transforms

end
