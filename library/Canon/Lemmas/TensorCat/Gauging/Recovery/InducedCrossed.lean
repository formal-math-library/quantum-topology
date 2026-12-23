/-
The induced-module equivalence, degrees and braidings.
-/
import Canon.Lemmas.TensorCat.GCrossed.Nondegenerate.Centralizer
import Canon.Lemmas.TensorCat.Gauging.GradedExt
import Canon.Lemmas.TensorCat.Gauging.Recovery.InducedTranslation

/-!
# The crossed structure recovered from the equivariantization

Let `S` be a braided `G`-crossed structure on `C`, the equivariantization carry a braiding
induced by `S`, and the half-braidings of the regular algebra `A` be that braiding.  The
half-braidings are then the unit constraints on the points of `A`, the induced module of an
object of degree `g` is twisted by the right translation by `g⁻¹`, and the crossed braiding goes
to the morphism induced by the braiding between relative tensor products.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u w

namespace TensorCat.Gauging

variable {k : Type w} [Field k] {G : Type w} [Group G] [Fintype G] [DecidableEq G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} [BraidedCategory (Equivariant S.action)]
  {T : CentralFunctor (Rep.FinDim k G) (Equivariant S.action)}

namespace RegularPoints

open Equivariant (indFamily indHom indMulHom)

variable {P : RegularPoints T} (hb : S.BraidingRule)
  (hβ : ∀ X, T.regularBraiding X = β_ T.regularAlgebra.X X)

include hb in
/-- The braiding of the regular algebra with an object is the unit constraint on the points. -/
theorem point_whiskerRight_braiding (X : Equivariant S.action) (x : G) :
    P.point x ▷ X.obj ≫ (β_ T.regularAlgebra.X X).hom.1 =
      (λ_ X.obj).hom ≫ (ρ_ X.obj).inv ≫ X.obj ◁ P.point x := by
  rw [hb T.regularAlgebra.X X 1 (𝟙_ C) S.grading.unit_mem (P.point x), Equivariant.u_one_hom,
    ← Category.assoc, ← S.trivialBraiding_hom, S.trivialBraiding_unit_left, Category.assoc]

include hb hβ in
/-- The half-braidings of the regular algebra are the unit constraints on the points. -/
theorem isPointFlip : P.IsPointFlip := fun X x => by
  rw [hβ]
  exact point_whiskerRight_braiding hb X x

include hb in
/-- The braiding of a homogeneous part of an object with the regular algebra moves the points by
left multiplication by the degree. -/
theorem whiskerLeft_point_braiding {X : Equivariant S.action} {h : G} {W : C}
    (hW : S.grading.component h W) (j : W ⟶ X.obj) (x : G) :
    W ◁ P.point x ≫ j ▷ T.regularAlgebra.X.obj ≫ (β_ X T.regularAlgebra.X).hom.1 =
      (ρ_ W).hom ≫ (λ_ W).inv ≫ P.point (h * x) ▷ W ≫ T.regularAlgebra.X.obj ◁ j := by
  rw [hb X T.regularAlgebra.X h W hW j, reassoc_of% S.braiding_naturality_right h W hW (P.point x),
    ← comp_whiskerRight_assoc, P.map_point', comp_whiskerRight_assoc,
    reassoc_of% S.braiding_unit_right h W hW]

include hb in
/-- The double braiding and the action of a point, on a homogeneous part of a module. -/
theorem point_monodromy {M : Mod (Equivariant S.action) T.regularAlgebra.X} {h : G} {W : C}
    (hW : S.grading.component h W) (j : W ⟶ M.X.obj) (x : G) :
    𝟙_ C ◁ j ≫ P.point x ▷ M.X.obj ≫
        (β_ T.regularAlgebra.X M.X).hom.1 ≫ (β_ M.X T.regularAlgebra.X).hom.1 ≫ act M =
      (λ_ W).hom ≫ j ≫ P.pointAct M (h * x) := by
  rw [reassoc_of% point_whiskerRight_braiding (P := P) hb M.X x, leftUnitor_naturality_assoc,
    rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    reassoc_of% whiskerLeft_point_braiding (P := P) hb hW j x, Iso.inv_hom_id_assoc,
    ← whisker_exchange_assoc, P.point_whiskerRight_act, leftUnitor_naturality_assoc,
    Iso.inv_hom_id_assoc]

variable [HasFiniteBiproducts C] [MonoidalPreadditive C] [∀ g, (S.action.F g).Additive]

include hb in
/-- The induced module of an object of degree `g` is twisted by the right translation by
`g⁻¹`. -/
theorem indModule_monodromy {g : G} {X : C} (hX : S.grading.component g X) :
    (β_ T.regularAlgebra.X (P.indModule X).X).hom ≫
        (β_ (P.indModule X).X T.regularAlgebra.X).hom ≫
          ModObj.smul (M := T.regularAlgebra.X) (X := (P.indModule X).X) =
      (T.regularTranslation g⁻¹).hom ▷ (P.indModule X).X ≫
        ModObj.smul (M := T.regularAlgebra.X) (X := (P.indModule X).X) := by
  refine Equivariant.hom_ext ?_
  change (β_ T.regularAlgebra.X (P.indModule X).X).hom.1 ≫
      (β_ (P.indModule X).X T.regularAlgebra.X).hom.1 ≫ act (P.indModule X) =
    (T.regularTranslation g⁻¹).hom.1 ▷ (P.indModule X).X.obj ≫ act (P.indModule X)
  refine P.map_hom_ext_of_points (tensorRight (P.indModule X).X.obj) fun x => ?_
  change P.point x ▷ _ ≫ _ = P.point x ▷ _ ≫ _
  refine S.grading.whiskerLeft_hom_ext fun h W hW j => ?_
  rw [point_monodromy (P := P) hb hW j x, ← comp_whiskerRight_assoc, P.point_translation,
    inv_inv, P.point_whiskerRight_act, leftUnitor_naturality_assoc, P.pointAct_indModule,
    P.pointAct_indModule]
  refine congrArg ((λ_ W).hom ≫ ·) ?_
  let j' : W ⟶ ⨁ indFamily S.action X := j
  change j' ≫ biproduct.π (indFamily S.action X) (h * x) ≫ biproduct.ι _ (h * x) =
    j' ≫ biproduct.π (indFamily S.action X) (x * g) ≫ biproduct.ι _ (x * g)
  have h0 : ∀ y, h ≠ y * g * y⁻¹ → j' ≫ biproduct.π (indFamily S.action X) y = 0 :=
    fun y hy => S.grading.eq_zero_of_ne hy hW (S.map_component y g X hX) _
  by_cases hh : h = x * g * x⁻¹
  · rw [show h * x = x * g by rw [hh, inv_mul_cancel_right]]
  · rw [← Category.assoc, h0 (h * x) fun e => hh ?_, ← Category.assoc,
      h0 (x * g) fun e => hh (by rw [e]; group), zero_comp, zero_comp]
    have e' : h * 1 = h * (x * g * x⁻¹ * h⁻¹) := by
      rw [mul_one]
      exact e.trans (by group)
    exact (mul_inv_eq_one.1 (mul_left_cancel e').symm).symm

omit [BraidedCategory (Equivariant S.action)] in
/-- A morphism with the rule of the braiding on the summands goes to the crossed braiding. -/
theorem rule_indMulHom {g : G} {X : C} (hX : S.grading.component g X) (Y : C)
    (B : (⨁ indFamily S.action X) ⊗ (⨁ indFamily S.action Y) ⟶
      (⨁ indFamily S.action Y) ⊗ (⨁ indFamily S.action X))
    (hB : ∀ x, biproduct.ι (indFamily S.action X) x ▷ (⨁ indFamily S.action Y) ≫ B =
      (S.braiding _ _ (S.map_component x g X hX) (⨁ indFamily S.action Y)).hom ≫
        indHom S.action Y (x * g * x⁻¹) ▷ (S.action.F x).obj X ≫
          (⨁ indFamily S.action Y) ◁ biproduct.ι (indFamily S.action X) x) :
    B ≫ translationInv g Y ▷ (⨁ indFamily S.action X) ≫
        indMulHom S.action ((S.action.F g).obj Y) X =
      indMulHom S.action X Y ≫
        biproduct.map fun x => (S.action.F x).map (S.braiding g X hX Y).hom := by
  refine Equivariant.map_biproduct_hom_ext (tensorRight (⨁ indFamily S.action Y))
    (indFamily S.action X) fun x => ?_
  refine Equivariant.map_biproduct_hom_ext (tensorLeft ((S.action.F x).obj X))
    (indFamily S.action Y) fun y => ?_
  change (S.action.F x).obj X ◁ biproduct.ι (indFamily S.action Y) y ≫
      biproduct.ι (indFamily S.action X) x ▷ (⨁ indFamily S.action Y) ≫ _ =
    (S.action.F x).obj X ◁ biproduct.ι (indFamily S.action Y) y ≫
      biproduct.ι (indFamily S.action X) x ▷ (⨁ indFamily S.action Y) ≫ _
  have hW := S.map_component x g X hX
  have e1 := hB x
  rw [reassoc_of% e1, whisker_exchange_assoc,
    reassoc_of% S.braiding_naturality_right _ _ hW (biproduct.ι (indFamily S.action Y) y),
    ← comp_whiskerRight_assoc, Equivariant.map_ι_indHom, ← comp_whiskerRight_assoc,
    ← tensorHom_def_assoc, ← tensorHom_def'_assoc]
  refine biproduct.hom_ext _ _ fun w => ?_
  simp only [Category.assoc, biproduct.map_π, Equivariant.indMulHom_π,
    Equivariant.indMulHom_π_assoc, tensorHom_comp_tensorHom_assoc]
  by_cases hw : x = w
  · subst hw
    rw [translationInv_π, biproduct.ι_π_self]
    by_cases hy : y = x
    · subst hy
      have hc := S.braiding_action y g X hX Y
      rw [biproduct.ι_π_self, id_tensorHom_id, Category.id_comp,
        biproduct.ι_π_assoc, dif_pos (inv_mul_cancel_right (y * g) y), tensorHom_id]
      rw [← cancel_epi (δ (S.action.F y) X Y), Functor.Monoidal.δ_μ_assoc,
        show (S.action.γ (y * g * y⁻¹) y).hom.app Y ≫
            eqToHom (congrArg (indFamily S.action Y) (inv_mul_cancel_right (y * g) y)) ≫
              (S.action.γ y g).inv.app Y =
          ((S.action.γ (y * g * y⁻¹) y).hom.app Y ≫
            eqToHom (congrArg (fun m => (S.action.F m).obj Y)
              (inv_mul_cancel_right (y * g) y))) ≫ (S.action.γ y g).inv.app Y from
          (Category.assoc _ _ _).symm,
        comp_whiskerRight_assoc, ← reassoc_of% hc, ← comp_whiskerRight_assoc,
        Iso.hom_inv_id_app]
      dsimp only [Functor.comp_obj]
      rw [id_whiskerRight, Category.id_comp, Functor.Monoidal.δ_μ, Category.comp_id]
    · rw [biproduct.ι_π_ne _ hy, MonoidalPreadditive.tensor_zero, zero_comp,
        biproduct.ι_π_ne_assoc _ ?_, zero_comp, comp_zero, MonoidalPreadditive.zero_tensor,
        zero_comp, comp_zero]
      intro e
      exact hy (mul_left_cancel (e.trans (inv_mul_cancel_right (x * g) x).symm))
  · rw [biproduct.ι_π_ne _ hw, MonoidalPreadditive.tensor_zero, zero_comp, comp_zero,
      MonoidalPreadditive.zero_tensor, zero_comp]

include hb in
/-- The braiding of two induced objects, the first of an object of degree `g`, and the crossed
braiding. -/
theorem braiding_indMulHom {g : G} {X : C} (hX : S.grading.component g X) (Y : C) :
    (β_ (Equivariant.ind S.action X) (Equivariant.ind S.action Y)).hom.1 ≫
        translationInv g Y ▷ (⨁ indFamily S.action X) ≫
          indMulHom S.action ((S.action.F g).obj Y) X =
      indMulHom S.action X Y ≫
        biproduct.map fun x => (S.action.F x).map (S.braiding g X hX Y).hom :=
  rule_indMulHom hX Y _ fun x =>
    hb (Equivariant.ind S.action X) (Equivariant.ind S.action Y) _ _
      (S.map_component x g X hX) (biproduct.ι (indFamily S.action X) x)

end RegularPoints

end TensorCat.Gauging
