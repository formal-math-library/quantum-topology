/-
Images of sections under the identity and a turn of the sphere with two points.
-/
import Canon.TopologicalTheories.ConformalBlocks.VacuaFunctor
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.VacuaValues
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.VacuaFunctor

/-!
# The class and the direction of a morphism in the images of sections

On the sphere with two points of label `1` of `sl(2)` at level one a flat section takes at the
curve turned once about a point `-i` times its value: the image under the turn is `i` times the
section, not `-i` times as along the inverse, and that under the identity is the section, which is
not pushed along the turn, a diffeomorphism outside the class keeping points and labels.

## Main results

* `QuantisationTheory.VacuaTests.exists_isSectionImage_turn`: the image under the turn.
* `QuantisationTheory.VacuaTests.exists_isSectionImage_not_outside_class`: only the class pushes.
-/

open BordismB BordismB.MarkedSurface CFT CategoryTheory
  FarTopology.ConformalBlocks FarTopology.ConformalBlocks.VacuaValues
open scoped Manifold

noncomputable section

namespace QuantisationTheory.VacuaTests

/-- The sphere with two points of label `1`. -/
def boxSphere : MarkedSurface.Labeled (LevelLabel (le_rfl : 2 ≤ 2) 1) :=
  standardLabeled fun _ : Fin 2 => levelOneBox

/-- One turn about the first point, with the integer `0`. -/
def boxTurn : boxSphere ⟶ boxSphere := pointTurnHom (fun _ : Fin 2 => levelOneBox) 0 1 0

/-- The standard curve of the sphere with two points. -/
def boxCurve : PointedCurve boxSphere.toMarkedSurface 0 := standardCurve 2

/-- The turn as a diffeomorphism of the labelled sphere. -/
def boxDiffeo : Morphism.MarkedDiffeo boxSphere.toMarkedSurface boxSphere.toMarkedSurface :=
  pointTurn 2 0 1

/-- The turn moves no factor. -/
theorem indexEquiv_boxDiffeo (i : PointIndex boxSphere.toMarkedSurface 0) :
    indexEquiv boxDiffeo 0 i = i := by
  rcases i with p | k
  · obtain ⟨l, rfl⟩ := (standardNumbering 2).surjective p
    exact congrArg Sum.inl (Subtype.ext (pointTurn_apply 2 0 l 1))
  · exact k.elim0

/-- **At the turned curve a flat section takes `-i` times its value.** -/
theorem apply_image_boxDiffeo (Φ : sectionSpace boxSphere) :
    Φ.1 0 (boxCurve.image boxDiffeo) = (-Complex.I) • Φ.1 0 boxCurve := by
  have h := apply_image_pointTurn (n := 2) (L := labelWeight boxSphere) Φ 0 1
  refine h.trans (congrArg (fun r : ℂ => r • Φ.1 0 boxCurve) ?_)
  have hw : labelWeight boxSphere (standardNumbering 2 0) = levelOneBox.weight :=
    congrArg LevelLabel.weight (standardLabeled_label (fun _ : Fin 2 => levelOneBox) 0)
  have hΔ : conformalWeight levelOneBox.weight = 1 / 4 := by
    simp [conformalWeight, LevelLabel.weight, levelOneBox]
    norm_num
  erw [hw]
  rw [hΔ, ← Complex.exp_neg_pi_div_two_mul_I]
  congr 1
  push_cast
  ring

/-- A morphism of the sphere with the integer `0` acts by `1` on the powers of the ghost theory. -/
theorem ghostFactor_boxSphere (α : ℂ) (f : boxSphere ⟶ boxSphere) (hf : f.toMorphism.weight = 0)
    (c : PointedCurve boxSphere.toMarkedSurface 0) : ghostFactor α f.toMorphism c = 1 := by
  have : Subsingleton (AlgebraicTopology.singularCohomologyB ℤ
      boxSphere.toMarkedSurface.surface.carrier ℤ 1) :=
    subsingleton_cohomology_standardSphere 2
  simp [ghostFactor_of_subsingleton, hf]

/-- The sphere has a section other than zero, not zero at its curve. -/
theorem exists_apply_ne_zero : ∃ Φ : sectionSpace boxSphere, Φ.1 0 boxCurve ≠ 0 := by
  obtain ⟨V, e, -⟩ := exists_isVacuaIdentification_level (le_rfl : 2 ≤ 2) 1
  have : Nontrivial (V.obj (standardLabeled fun _ : Fin 2 => levelOneBox)) :=
    Module.nontrivial_of_finrank_eq_succ (n := 0) (finrank_obj_standard_pair V)
  obtain ⟨x, hx⟩ := exists_ne (0 : V.obj (standardLabeled fun _ : Fin 2 => levelOneBox))
  refine ⟨e _ x, fun h => hx ((e _).injective ?_)⟩
  rw [map_zero]
  exact (bijective_vacuumValue le_rfl (labelWeight boxSphere) boxCurve).1
    (a₁ := e _ x) (a₂ := 0) (Subtype.ext (h.trans rfl))

/-- **The image under the turn is `i` times the section**, and `-i` times, which is pushing along
the inverse, is none. -/
theorem exists_isSectionImage_turn :
    ∃ Φ : sectionSpace boxSphere, IsSectionImage boxTurn Φ (Complex.I • Φ) ∧
      ¬ IsSectionImage boxTurn Φ ((-Complex.I) • Φ) := by
  obtain ⟨Φ, hne⟩ := exists_apply_ne_zero
  obtain ⟨Ψ, hΨ, huniq⟩ := existsUnique_isSectionImage boxTurn Φ
  set d := boxCurve.image boxDiffeo
  have hd : Φ.1 0 d = (-Complex.I) • Φ.1 0 boxCurve := apply_image_boxDiffeo Φ
  have h := (isPushforward_iff _).1 (hΨ boxDiffeo rfl 0 _ _ (boxCurve.isImage_image _))
  rw [ghostFactor_boxSphere _ boxTurn rfl d, one_smul] at h
  have h' : Ψ.1 0 d = Φ.1 0 boxCurve :=
    h.trans (pushForm_of_indexEquiv_eq indexEquiv_boxDiffeo _ _)
  have hI : Ψ = Complex.I • Φ := (bijective_vacuumValue le_rfl (labelWeight boxSphere) d).1
    (Subtype.ext (h'.trans (by
      show _ = Complex.I • Φ.1 0 d
      rw [hd, smul_smul]
      simp)))
  refine ⟨Φ, hI ▸ hΨ, fun hneg => hne ?_⟩
  have e := congrArg (fun Ψ : sectionSpace boxSphere => Ψ.1 0 d) ((huniq _ hneg).trans hI)
  change (-Complex.I) • Φ.1 0 d = Complex.I • Φ.1 0 d at e
  rw [hd, smul_smul, smul_smul, ← sub_eq_zero, ← sub_smul] at e
  refine (smul_eq_zero.1 e).resolve_left ?_
  simp
  norm_num [Complex.ext_iff]

/-- **Only the diffeomorphisms of the class push the values**: the image of some section under the
identity is not, at an image of the curve under the turn, the value pushed along the turn. -/
theorem exists_isSectionImage_not_outside_class :
    ∃ Φ : sectionSpace boxSphere, IsSectionImage (𝟙 boxSphere) Φ Φ ∧
      PointedCurve.IsImage boxDiffeo boxCurve (boxCurve.image boxDiffeo) ∧
      ghostFactor (centralCharge 2 1 / 2) (𝟙 boxSphere : boxSphere ⟶ boxSphere).toMorphism
        (boxCurve.image boxDiffeo) = 1 ∧
      ¬ IsPushforward le_rfl boxDiffeo (labelWeight boxSphere) (labelWeight boxSphere)
          (fun p => congrArg LevelLabel.weight (boxTurn.preservesLabels boxDiffeo rfl p))
          ((1 : ℂ) • Φ.1 0 boxCurve) (Φ.1 0 (boxCurve.image boxDiffeo)) := by
  obtain ⟨Φ, hne⟩ := exists_apply_ne_zero
  refine ⟨Φ, isSectionImage_id (existsUnique_isSectionImage _) Φ, boxCurve.isImage_image _,
    ghostFactor_boxSphere _ _ rfl _, fun h => hne ?_⟩
  have e := ((isPushforward_iff _).1 h).trans
    (pushForm_of_indexEquiv_eq indexEquiv_boxDiffeo _ _)
  rw [apply_image_boxDiffeo, ← sub_eq_zero, ← sub_smul] at e
  refine (smul_eq_zero.1 e).resolve_left ?_
  norm_num [Complex.ext_iff]

end QuantisationTheory.VacuaTests

end
