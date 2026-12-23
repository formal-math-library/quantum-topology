import Canon.Lemmas.Supergeometry.Line.ConstantTheory
import Canon.Lemmas.Supergeometry.Line.PartTwist

/-!
# The field theory of a closed and open part of a manifold

The twist of a closed and open part `P` of a manifold has a field theory over every manifold, which
gives the functions to the objects in `P` and zero to those with a point outside.

## Main definitions

* `Supermanifold.partTheory P g`: the field theory.

## Main results

* `Supermanifold.injective_act_partTheory`: sections of the twist are determined by their action.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open ModuleSheaf LineBordism.Over

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {Z : Type u} [TopologicalSpace Z] [ChartedSpace G Z] [IsManifold J ∞ Z] [T2Space Z]
  [SecondCountableTopology Z] {S : Supermanifold.{u}} {P : Clopens Z} {g : C^∞⟮I, X; J, Z⟯}

theorem act_val {A₀ A₁ : LineObject.Over I X S} (B : LineBordism.Over A₀ A₁) {U : Opens S.space}
    (x : (cutFunctions ((B.push g).within P)).sections U)
    (e : (cutFunctions (((refl A₀).push g).within P)).sections U) :
    ((cutProduct ((B.push g).within P) (((refl A₀).push g).within P)
      (((refl A₁).push g).within P)).app U x e).1 = (mulBilinear S).app U x.1 e.1 :=
  cutProduct_val (inf_le_left.trans
    ((within_glue ((Gluing.reflRight B).push g)).trans_le inf_le_left)) x e

variable (P g) in
/-- The field theory of a closed and open part of a manifold. -/
def partTheory : LineFieldTheory (partTwist J P) I X g where
  obj A := cutFunctions (((refl A).push g).within P)
  map {_ _ f} _ _ φ := (pullbackMap f).cut (φ.push g).mem_within
  isPullback_map {_ _ f} _ _ φ := (isPullback_pullbackMap f).cut (φ.push g).mem_within
  map_id _ _ _ _ := rfl
  map_comp _ _ _ _ _ _ := rfl
  map_flip _ _ _ _ := rfl
  act _ := cutProduct _ _ _
  one_act A U x := Subtype.ext <| by
    refine (act_val (refl A) _ x).trans (Eq.trans ?_ (indicator_mul_val le_rfl x))
    exact congrArg ((mulBilinear _).app U · x.1) (restrict_indicator _ le_top)
  glue_act {S} _ _ _ B₁ B₂ B k U x₂ x₁ e := Subtype.ext <| by
    refine (act_val B _ e).trans (Eq.trans ?_ (act_val B₂ x₂ _).symm)
    refine (congrArg ((mulBilinear S).app U · e.1) (glue_val (k.push g) x₂ x₁)).trans
      (Eq.trans ?_ (congrArg ((mulBilinear S).app U x₂.1) (act_val B₁ x₁ e)).symm)
    exact mul_assoc (G := S.functions U) _ _ _
  map_act {_ S f} _ _ _ _ B' B _ _ _ _ _ U x e := Subtype.ext <| by
    refine (congrArg (f.pullback U) (act_val B x e)).trans (Eq.trans ?_ (act_val B' _ _).symm)
    exact map_mul (f.pullback U).toAlgHom _ _
  union _ := cutProduct _ _ _
  isTensor_union {S} _ _ _ w := .of_real <| by
    rw [within_union (w.push g)]
    exact (isTensor_mulBilinear S).cut _ _
  union_comm {S} _ _ _ w w' _ _ U x y p q hx hy := Subtype.ext <| by
    refine (union_val (w.push g) x y).trans (Eq.trans ?_ (congrArg ((-1 : ℤ) ^ (p * q) • ·)
      (union_val (w'.push g) y x).symm))
    exact (S.functions U).mul_comm_of_parity (congrArg Subtype.val hx) (congrArg Subtype.val hy)
  union_assoc {S} _ _ _ _ _ _ w₁₂ w w₂₃ w' _ _ _ U x y z := Subtype.ext <| by
    rw [union_val (w.push g), union_val (w₁₂.push g), union_val (w'.push g), union_val (w₂₃.push g)]
    exact mul_assoc (G := S.functions U) _ _ _
  map_union {_ S f} _ _ _ _ _ _ w' w _ _ _ _ _ U x y := Subtype.ext <| by
    refine (congrArg (f.pullback U) (union_val (w.push g) x y)).trans
      (Eq.trans ?_ (union_val (w'.push g) _ _).symm)
    exact map_mul (f.pullback U).toAlgHom _ _
  act_union {S} _ _ _ _ _ _ B C D w w₀ w₁ _ _ _ _ U x y e e' p q h h' := Subtype.ext <| by
    refine (act_val D _ _).trans (Eq.trans ?_ (congrArg ((-1 : ℤ) ^ (p * q) • ·)
      (union_val (w₁.push g) _ _).symm))
    refine (congrArg₂ ((mulBilinear S).app U · ·) (union_val (w.push g) x y)
      (union_val (w₀.push g) e e')).trans (Eq.trans ?_ (congrArg ((-1 : ℤ) ^ (p * q) • ·)
        (congrArg₂ ((mulBilinear S).app U · ·) (act_val B x e) (act_val C y e'))).symm)
    exact mul_comm q p ▸ (S.functions U).mul_mul_mul_comm_of_parity
      (congrArg Subtype.val h') (congrArg Subtype.val h)
  unit A _ := cutOne _
  isFreeOn_unit A h := .of_real (isFreeOn_cutOne (within_refl_eq_top (A := A.push g) h))
    (Subtype.ext (parity_indicator _ ⊤))
  map_unit {_ _ f} _ _ φ _ _ := Subtype.ext (pullback_indicator f (φ.push g).mem_within ⊤)
  unit_union {S} A _ _ w h _ _ U x := Subtype.ext <| by
    refine (union_val (w.push g) _ x).trans (Eq.trans ?_ (indicator_mul_val
      (le_top.trans (within_refl_eq_top (A := A.push g) h (P := P)).ge) x))
    exact congrArg ((mulBilinear S).app U · x.1) (restrict_indicator _ le_top)

theorem injective_act_partTheory {A₀ A₁ : LineObject.Over I X S} (B : LineBordism.Over A₀ A₁)
    (U : Opens S.space) : Function.Injective (((partTheory P g).act B).app U) := fun x y h => by
  let e := ((partTheory P g).obj A₀).restrict (le_top : U ≤ ⊤) (cutOne _)
  have key z : (((partTheory P g).act B).app U z e).1 = z.1 := by
    refine (act_val B z _).trans (Eq.trans ?_ (mul_indicator_val
      ((within_glue ((Gluing.reflLeft B).push g)).trans_le inf_le_right) z))
    exact congrArg ((mulBilinear S).app U z.1) (restrict_indicator _ le_top)
  exact Subtype.ext ((key x).symm.trans ((congrArg (fun l => (l e).1) h).trans (key y)))

end Supermanifold

end
