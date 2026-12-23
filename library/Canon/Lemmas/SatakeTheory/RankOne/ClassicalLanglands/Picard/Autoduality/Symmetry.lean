import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.TrivialOnReduced
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Autoduality.DetTranslate

/-!
# Symmetry of the family of bundles pulled back to the square of the curve

Let `u` be a class on `X × J` rigid along `x` and `f : X ⟶ J` send a rational point `y` to the
class of `O(y - x)`. On `X × X` the inverse image of `u` is then `O(Δ)` less the two projections
of `x`, as both are rigid and agree on rational slices. The diagonal is symmetric, so the
restrictions of this class to `{y} × X` and to `X × {y}` agree.

## Main results

* `AlgebraicGeometry.Autoduality.along_whiskerLeft_mul_graphIdealClass`.
* `AlgebraicGeometry.Autoduality.along_lift_symm`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry

open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme Scheme.LineClass _root_.AlgebraicGeometry.DetCohomology
  SatakeTheory.RankOne.AlgebraicGeometry.DetCohomology

/-- The inverse image of an invertible ideal along an isomorphism fixing the subscheme. -/
theorem Scheme.Modules.nonempty_pullback_idealModule_iso_of_isIso {Z Y : Scheme.{u}} {i : Z ⟶ Y}
    (hI : (Scheme.Modules.idealModule i).IsInvertible) (g : Y ⟶ Y) [IsIso g] (h : i ≫ g = i) :
    Nonempty ((Scheme.Modules.pullback g).obj (Scheme.Modules.idealModule i) ≅
      Scheme.Modules.idealModule i) := by
  refine Modules.nonempty_pullback_idealModule_iso (q := 𝟙 Z) hI hI (by simpa using h) fun z ↦ ?_
  obtain ⟨V, hV, hzV, -⟩ := exists_isAffineOpen_mem_and_subset
    (show z ∈ (⊤ : Y.Opens) from trivial)
  have hinv : g ⁻¹ᵁ ((inv g) ⁻¹ᵁ V) = V := by
    rw [← Scheme.Hom.comp_preimage, IsIso.hom_inv_id]
    rfl
  refine ⟨(inv g) ⁻¹ᵁ V, V, hinv.ge, hV, hzV, fun r hr ↦ ?_⟩
  have hU : (inv g) ⁻¹ᵁ V ≤ (inv g) ⁻¹ᵁ V := le_rfl
  have hback : g.appLE ((inv g) ⁻¹ᵁ V) V hinv.ge ((inv g).app V r) = r := by
    rw [Scheme.Hom.app_eq_appLE, ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE]
    simp only [IsIso.hom_inv_id]
    exact ConcreteCategory.congr_hom
      ((Scheme.Hom.app_eq_appLE (𝟙 Y) (U := V)).symm.trans (Scheme.Hom.id_app V)) r
  rw [← hback]
  refine Ideal.mem_map_of_mem _ ?_
  have hinv' : i ≫ inv g = i := by rw [IsIso.comp_inv_eq, h]
  change i.app _ ((inv g).app V r) = 0
  have happ : ∀ (p : Z ⟶ Y) (_ : p = i) (e : i ⁻¹ᵁ ((inv g) ⁻¹ᵁ V) ≤ p ⁻¹ᵁ V),
      p.appLE V (i ⁻¹ᵁ ((inv g) ⁻¹ᵁ V)) e r = 0 := by
    rintro p rfl e
    rw [← Scheme.Hom.appLE_map p (U := V) le_rfl (homOfLE e).op, ConcreteCategory.comp_apply,
      ← Scheme.Hom.app_eq_appLE, hr, map_zero]
  rw [i.app_eq_appLE, Scheme.Hom.app_eq_appLE, ← ConcreteCategory.comp_apply,
    Scheme.Hom.appLE_comp_appLE]
  exact happ _ hinv' _

namespace Autoduality

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- The diagonal class is symmetric. -/
theorem along_braiding_graphIdealClass :
    along (β_ X X).hom (graphIdealClass (𝟙 X)) = graphIdealClass (𝟙 X) := by
  have h : lift (𝟙 X) (𝟙 X) ≫ (β_ X X).hom = lift (𝟙 X) (𝟙 X) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have : IsIso (β_ X X).hom.left := inferInstanceAs (IsIso ((Over.forget _).map (β_ X X).hom))
  obtain ⟨e⟩ := Scheme.Modules.nonempty_pullback_idealModule_iso_of_isIso
    (isInvertible_idealModule_section (lift_left_snd (𝟙 X))) (β_ X X).hom.left
    (congrArg CommaMorphism.left h)
  exact mk_eq_mk_iff.2 ⟨e⟩

/-- The ideal class of a rational point on the curve itself. -/
def pointIdealClass (y : 𝟙_ _ ⟶ X) : X.left.LineClass :=
  along (lift (𝟙 X) (toUnit X)) (graphIdealClass y)

theorem along_fst_pointIdealClass (y : 𝟙_ _ ⟶ X) :
    along (fst X (𝟙_ _)) (pointIdealClass y) = graphIdealClass y := by
  rw [pointIdealClass, along_along, show fst X (𝟙_ _) ≫ lift (𝟙 X) (toUnit X) = 𝟙 _ by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact toUnit_unique _ _]
  exact pullback_id _

theorem along_diagonal_left (y : 𝟙_ _ ⟶ X) :
    along (lift (𝟙 X) (toUnit X ≫ y)) (graphIdealClass (𝟙 X)) = pointIdealClass y := by
  rw [show lift (𝟙 X) (toUnit X ≫ y) = lift (𝟙 X) (toUnit X) ≫ X ◁ y by
    apply CartesianMonoidalCategory.hom_ext <;> simp, ← along_along, along_graphIdealClass,
    Category.comp_id, pointIdealClass]

theorem along_diagonal_right (y : 𝟙_ _ ⟶ X) :
    along (lift (toUnit X ≫ y) (𝟙 X)) (graphIdealClass (𝟙 X)) = pointIdealClass y := by
  rw [← along_braiding_graphIdealClass, along_along, ← along_diagonal_left]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp

variable {J : Over (Spec (CommRingCat.of k))} {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X}
  {u : (X ⊗ J).left.LineClass} {f : X ⟶ J}
  (hux : ∀ {S : Over (Spec (CommRingCat.of k))} (a : S ⟶ J),
    along (lift (toUnit S ≫ x) a) u = 1)
  (hf : ∀ y : 𝟙_ _ ⟶ X, along (X ◁ (y ≫ f)) u * graphIdealClass y = graphIdealClass x)

include hux hf in
/-- The class pulled back to the square of the curve. -/
theorem along_whiskerLeft_mul_graphIdealClass :
    along (X ◁ f) u * graphIdealClass (𝟙 X) =
      along (fst X X) (pointIdealClass x) * along (snd X X) (pointIdealClass x) := by
  have := ClassicalLanglands.CurveBridge.isIntegral X.hom
  have : LocallyOfFiniteType X.hom := inferInstance
  have hconst : ∀ {S : Over (Spec (CommRingCat.of k))} (z : 𝟙_ _ ⟶ X),
      along (toUnit S ≫ z) (pointIdealClass x) = 1 := fun z ↦ by
    have : Subsingleton (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
      inferInstanceAs (Subsingleton (PrimeSpectrum k))
    rw [← along_along, eq_one_of_subsingleton (along z (pointIdealClass x)), along_one]
  refine div_eq_one.1 (eq_one_of_forall_rational_point x _ ?_ fun s ↦ ?_)
  · have h₁ : along (lift (toUnit X ≫ x) (𝟙 X)) (along (X ◁ f) u) = 1 := by
      rw [along_along, ← hux f]
      congr 1
      apply CartesianMonoidalCategory.hom_ext <;> simp
    simp only [along_div, along_mul, h₁, along_diagonal_right, along_along, lift_fst, lift_snd,
      hconst, _root_.one_mul]
    rw [show along (𝟙 X) (pointIdealClass x) = pointIdealClass x from pullback_id _, div_self']
  · have h₁ : along (X ◁ s) (along (X ◁ f) u) = along (X ◁ (s ≫ f)) u := by
      rw [along_along, ← whiskerLeft_comp]
    simp only [along_div, along_mul, h₁, along_graphIdealClass, Category.comp_id, along_along,
      whiskerLeft_fst, whiskerLeft_snd, hf]
    rw [toUnit_unique (snd X (𝟙_ _)) (toUnit _), hconst, _root_.mul_one,
      along_fst_pointIdealClass, div_self']

include hux hf in
/-- The restrictions to `{y} × X` and to `X × {y}` agree. -/
theorem along_lift_symm (y : 𝟙_ _ ⟶ X) :
    along (lift (toUnit X ≫ y) f) u = along (lift (𝟙 X) (toUnit X ≫ y ≫ f)) u := by
  have key := along_whiskerLeft_mul_graphIdealClass hux hf
  have hconst : ∀ z : 𝟙_ _ ⟶ X, along (toUnit X ≫ z) (pointIdealClass x) = 1 := fun z ↦ by
    have : Subsingleton (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
      inferInstanceAs (Subsingleton (PrimeSpectrum k))
    rw [← along_along, eq_one_of_subsingleton (along z (pointIdealClass x)), along_one]
  have hl := congrArg (along (lift (toUnit X ≫ y) (𝟙 X))) key
  have hr := congrArg (along (lift (𝟙 X) (toUnit X ≫ y))) key
  simp only [along_mul, along_diagonal_right, along_diagonal_left, along_along, lift_fst, lift_snd,
    hconst, _root_.one_mul, _root_.mul_one] at hl hr
  refine mul_right_cancel (b := pointIdealClass y) ?_
  rw [show lift (toUnit X ≫ y) f = lift (toUnit X ≫ y) (𝟙 X) ≫ X ◁ f by
      apply CartesianMonoidalCategory.hom_ext <;> simp,
    show lift (𝟙 X) (toUnit X ≫ y ≫ f) = lift (𝟙 X) (toUnit X ≫ y) ≫ X ◁ f by
      apply CartesianMonoidalCategory.hom_ext <;> simp, hl, hr]

end Autoduality

end SatakeTheory.RankOne.AlgebraicGeometry
