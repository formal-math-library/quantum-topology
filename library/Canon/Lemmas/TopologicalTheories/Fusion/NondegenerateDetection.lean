import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.HigherFusion.FusionTwo.Nondegenerate
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Objects
import Canon.Lemmas.Bicategory.LiftPseudofunctor
import Canon.Lemmas.Supplements.FusionTwo.Nondegenerate
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# What nondegeneracy detects

In a nondegenerate braided monoidal 2-category every nonzero object of the sylleptic centre lies
in the component of the unit, and the unit, with a suitable trivialisation, has no simple
compatible endomorphism but the identity.

## Main results

* `FarTopology.Fusion.exists_hom_unit_of_centre`: central objects lie in the unit component.
* `FarTopology.Fusion.exists_centre_unit_endomorphisms`: compatible lines are trivial.
-/

universe x w v u

open CategoryTheory Bicategory Limits
open HigherFusion

namespace FarTopology.Fusion

variable {k : Type x} [Field k] {B : Type u} [Bicategory.{w, v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] {MB : MonoidalBicategory B}
  {Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
    MB.tensorUnit MB.twoUnitors}

/-- A zero object of a category of compatible 1-morphisms is zero in `B`. -/
theorem isZero_val {a b : SyllepticCentre Br} {f : a ⟶ b} (h : IsZero f) : IsZero f.1 :=
  (IsZero.iff_id_eq_zero _).2 (congrArg (·.hom) ((IsZero.iff_id_eq_zero _).1 h))

/-- In a nondegenerate braided monoidal 2-category a nonzero object of the sylleptic centre
receives a nonzero 1-morphism from the unit. -/
theorem exists_hom_unit_of_centre [IsAlgClosed k] (hnd : IsNondegenerate k Br)
    (a : SyllepticCentre Br) (ha : ¬IsZero (𝟙 a.obj)) :
    ∃ f : MB.tensorUnit.unit ⟶ a.obj, ¬IsZero f := by
  obtain ⟨-, F, a₀, hF, ⟨ha₀, -⟩, ⟨hι⟩⟩ := isNondegenerate_iff_exists_line.1 hnd
  have := hF.isEquivalence.isBiequivalence.2 a a
  have := hF.isEquivalence.isBiequivalence.2 a₀ a
  have := hF.isLinear.additive a₀ a
  have := hF.isLinear.additive a a
  have hne : Nonempty (F.obj a).ι := by
    rw [← not_isEmpty_iff]
    intro he
    refine ha (isZero_val (f := 𝟙 a) ((IsZero.iff_id_eq_zero _).2
      ((F.mapFunctor a a).map_injective ?_)))
    rw [Functor.map_zero]
    exact GradedTwoVect.hom₂_ext fun b _ => he.elim ((F.map (𝟙 a)).src b)
  let g : F.obj a₀ ⟶ F.obj a :=
    ⟨PUnit, fun _ => hι.default, fun _ => hne.some, fun _ => Subsingleton.elim _ _⟩
  obtain ⟨f, ⟨e⟩⟩ : ∃ f : a₀ ⟶ a, Nonempty ((F.mapFunctor a₀ a).obj f ≅ g) :=
    ⟨_, ⟨(F.mapFunctor a₀ a).objObjPreimageIso g⟩⟩
  refine ⟨eqToHom ha₀.symm ≫ f.1, fun h => ?_⟩
  have hz : ∀ {x y z : B} (e : x = y) (g : y ⟶ z), IsZero (eqToHom e ≫ g) → IsZero g := by
    rintro x y z rfl g hg
    exact hg.of_iso (λ_ g).symm
  have hf : IsZero f.1 := hz ha₀.symm f.1 h
  have hg : IsZero g := ((F.mapFunctor a₀ a).map_isZero ((IsZero.iff_id_eq_zero f).2
    (ObjectProperty.hom_ext _ ((IsZero.iff_id_eq_zero f.1).1 hf)))).of_iso e.symm
  have h1 := congrArg (fun η : g ⟶ g => η.mat PUnit.unit PUnit.unit)
    ((IsZero.iff_id_eq_zero g).1 hg)
  simp only [GradedTwoVect.id_mat, if_true] at h1
  exact one_ne_zero h1

/-- In a nondegenerate braided monoidal 2-category some object of the sylleptic centre over the
unit, if the unit is simple, has no simple compatible endomorphism but the identity. -/
theorem exists_centre_unit_endomorphisms [IsAlgClosed k] (hnd : IsNondegenerate k Br)
    [Simple (𝟙 MB.tensorUnit.unit)]
    [HasKernels (MB.tensorUnit.unit ⟶ MB.tensorUnit.unit)] :
    ∃ a : SyllepticCentre Br, a.obj = MB.tensorUnit.unit ∧
      ∀ f : a ⟶ a, Simple f.1 → Nonempty (f.1 ≅ 𝟙 a.obj) := by
  obtain ⟨-, F, a₀, hF, ⟨ha₀, -⟩, ⟨hι⟩⟩ := isNondegenerate_iff_exists_line.1 hnd
  have := hF.isEquivalence.isBiequivalence.2 a₀ a₀
  have := hF.isLinear.additive a₀ a₀
  refine ⟨a₀, ha₀, fun f hs => ?_⟩
  have hne : Nonempty (F.map f).basis := by
    rw [← not_isEmpty_iff]
    intro he
    have h : IsZero ((F.mapFunctor a₀ a₀).obj f) := GradedTwoVect.isZero_of_isEmpty he
    refine Simple.not_isZero f.1 (isZero_val ((IsZero.iff_id_eq_zero f).2
      ((F.mapFunctor a₀ a₀).map_injective ?_)))
    rw [Functor.map_zero]
    exact h.eq_of_src _ _
  let η : 𝟙 (F.obj a₀) ⟶ F.map f :=
    ⟨fun _ _ => 1, fun b c h => absurd ⟨hι.instSubsingleton.elim _ _,
      hι.instSubsingleton.elim _ _⟩ h⟩
  let ε : (F.mapFunctor a₀ a₀).obj (𝟙 a₀) ⟶ (F.mapFunctor a₀ a₀).obj f :=
    (F.mapId a₀).hom ≫ η
  have hε : ε ≠ 0 := fun h => by
    have h' : η = 0 := by
      have := congrArg ((F.mapId a₀).inv ≫ ·) h
      exact ((Iso.inv_hom_id_assoc (F.mapId a₀) η).symm.trans this).trans Limits.comp_zero
    exact one_ne_zero (congrArg (fun θ : 𝟙 (F.obj a₀) ⟶ F.map f =>
      θ.mat hι.default hne.some) h')
  obtain ⟨u, hu⟩ := (F.mapFunctor a₀ a₀).map_surjective ε
  have hu0 : u.hom ≠ 0 := fun h => hε (by
    rw [← hu, show u = 0 from ObjectProperty.hom_ext _ h, Functor.map_zero])
  have : Simple (𝟙 a₀.obj) := by rw [ha₀]; infer_instance
  have : HasKernels (a₀.obj ⟶ a₀.obj) := by rw [ha₀]; infer_instance
  have := isIso_of_hom_simple hu0
  exact ⟨(asIso u.hom).symm⟩

end FarTopology.Fusion
