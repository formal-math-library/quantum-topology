/-
The presented ribbon category read in a braided category with a self-dual object.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.Curl
import Canon.Lemmas.Tangle.Ribbon.Functor
import Canon.Lemmas.Tangle.Ribbon.Valuation

/-!
# The presented ribbon category in a braided category with a self-dual object

Let `X` be an object of a braided monoidal category with an exact pairing of `X` with itself for
which the curls on the two sides of `X` agree.  The ribbon category presented by crossings, cups
and caps has a monoidal functor to the category which sends a strand of either direction to `X`,
the crossings to the braiding and its inverse, and all cups and caps to the pairing: it forgets
the directions of the strands.

## Main definitions

* `StatementNotions.SelfDual.valuation`: the values of the generators.
* `StatementNotions.SelfDual.functor`: the functor.
-/

open CategoryTheory MonoidalCategory BraidedCategory Autonomous Autonomous.WordCat
open TangleB (RibbonCat)
open TangleB.RibbonCat (Diag sig Rel)

universe v u

noncomputable section

namespace StatementNotions.SelfDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] (X : C)
  [ExactPairing X X]

/-- The values of the generators: the strands are sent to `X`, the crossings to the braiding and
its inverse, the cups and caps to the pairing. -/
def valuation : Valuation sig C where
  obj _ := X
  pairing _ := inferInstance
  box g := match g with
    | (true, _, _) => X ◁ (ρ_ X).hom ≫ (β_ X X).hom ≫ X ◁ (ρ_ X).inv
    | (false, _, _) => X ◁ (ρ_ X).hom ≫ (β_ X X).inv ≫ X ◁ (ρ_ X).inv

theorem map_cross_true (s t : Bool) :
    (valuation X).functor.map (Diag.cross true s t) =
      X ◁ (ρ_ X).hom ≫ (β_ X X).hom ≫ X ◁ (ρ_ X).inv :=
  (valuation X).functor_map_genHom _

theorem map_cross_false (s t : Bool) :
    (valuation X).functor.map (Diag.cross false s t) =
      X ◁ (ρ_ X).hom ≫ (β_ X X).inv ≫ X ◁ (ρ_ X).inv :=
  (valuation X).functor_map_genHom _

theorem map_cup (s : Bool) :
    (valuation X).functor.map (Diag.cup s) = η_ X X ≫ X ◁ (ρ_ X).inv :=
  (valuation X).functor_map_genHom _

theorem map_cap (s : Bool) :
    (valuation X).functor.map (Diag.cap s) = X ◁ (ρ_ X).hom ≫ ε_ X X :=
  (valuation X).functor_map_genHom _

theorem map_cup' (s : Bool) :
    (valuation X).functor.map (Diag.cup' s) = η_ X X ≫ X ◁ (ρ_ X).inv := by
  cases s
  · exact map_cup X true
  · exact map_cup X false

theorem map_cap' (s : Bool) :
    (valuation X).functor.map (Diag.cap' s) = X ◁ (ρ_ X).hom ≫ ε_ X X := by
  cases s
  · exact map_cap X true
  · exact map_cap X false

/-- The negative curl of a self-dual object on its right. -/
def negRight : X ⟶ X :=
  @Curl.curlRight C _ _ (reverseBraiding C) X _

/-- The negative curl of a self-dual object on its left. -/
def negLeft : X ⟶ X :=
  @Curl.curlLeft C _ _ (reverseBraiding C) X _

/-- The positive right curl of a strand. -/
theorem map_curlR_true (s : Bool) :
    (valuation X).functor.map (Diag.curlR true s) = Curl.curlRight X ▷ 𝟙_ C := by
  dsimp only [Diag.curlR]
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_rightUnitor, Functor.Monoidal.map_rightUnitor_inv,
    map_cross_true, map_cup, map_cap']
  simp only [Valuation.functor_μ, Valuation.functor_δ, Valuation.functor_ε, Valuation.functor_η]
  dsimp only [Valuation.functor_obj, Diag.pt, Obj.as_mk, tensor_as, unit_as, List.cons_append,
    List.nil_append, listObj, appIso_cons_hom, appIso_nil_hom, appIso_cons_inv, appIso_nil_inv,
    valuation]
  simp only [Curl.curlRight, Curl.curl]
  monoidal

/-- The negative right curl of a strand. -/
theorem map_curlR_false (s : Bool) :
    (valuation X).functor.map (Diag.curlR false s) = negRight X ▷ 𝟙_ C := by
  dsimp only [Diag.curlR]
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_rightUnitor, Functor.Monoidal.map_rightUnitor_inv,
    map_cross_false, map_cup, map_cap']
  simp only [Valuation.functor_μ, Valuation.functor_δ, Valuation.functor_ε, Valuation.functor_η]
  dsimp only [Valuation.functor_obj, Diag.pt, Obj.as_mk, tensor_as, unit_as, List.cons_append,
    List.nil_append, listObj, appIso_cons_hom, appIso_nil_hom, appIso_cons_inv, appIso_nil_inv,
    valuation]
  simp only [negRight, Curl.curlRight, Curl.curl]
  monoidal

/-- The positive left curl of a strand. -/
theorem map_curlL_true (s : Bool) :
    (valuation X).functor.map (Diag.curlL true s) = Curl.curlLeft X ▷ 𝟙_ C := by
  dsimp only [Diag.curlL]
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_leftUnitor_inv,
    map_cross_true, map_cup', map_cap]
  simp only [Valuation.functor_μ, Valuation.functor_δ, Valuation.functor_ε, Valuation.functor_η]
  dsimp only [Valuation.functor_obj, Diag.pt, Obj.as_mk, tensor_as, unit_as, List.cons_append,
    List.nil_append, listObj, appIso_cons_hom, appIso_nil_hom, appIso_cons_inv, appIso_nil_inv,
    valuation]
  simp only [Curl.curlLeft]
  monoidal

/-- The negative left curl of a strand. -/
theorem map_curlL_false (s : Bool) :
    (valuation X).functor.map (Diag.curlL false s) = negLeft X ▷ 𝟙_ C := by
  dsimp only [Diag.curlL]
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_leftUnitor_inv,
    map_cross_false, map_cup', map_cap]
  simp only [Valuation.functor_μ, Valuation.functor_δ, Valuation.functor_ε, Valuation.functor_η]
  dsimp only [Valuation.functor_obj, Diag.pt, Obj.as_mk, tensor_as, unit_as, List.cons_append,
    List.nil_append, listObj, appIso_cons_hom, appIso_nil_hom, appIso_cons_inv, appIso_nil_inv,
    valuation]
  simp only [negLeft, Curl.curlLeft]
  monoidal

variable {X}

omit [BraidedCategory C] in
/-- Two endomorphisms with the same mate on the other side are equal. -/
theorem ext_whiskerRight {f g : X ⟶ X} (h : f ▷ X ≫ ε_ X X = g ▷ X ≫ ε_ X X) : f = g := by
  have e : ∀ k : X ⟶ X, k =
      𝟙 _ ⊗≫ X ◁ η_ X X ⊗≫ (k ▷ X ≫ ε_ X X) ▷ X ⊗≫ 𝟙 _ := fun k => by
    symm
    calc _ = 𝟙 _ ⊗≫ (X ◁ η_ X X ≫ k ▷ (X ⊗ X)) ⊗≫ ε_ X X ▷ X ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ k ⊗≫ (X ◁ η_ X X ⊗≫ ε_ X X ▷ X) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
          monoidal
      _ = _ := by
          rw [ExactPairing.coevaluation_evaluation'']
          monoidal
  rw [e f, e g, h]

theorem negRight_inverse (hX : Curl.curlRight X = Curl.curlLeft X) :
    Curl.curlRight X ≫ negRight X = 𝟙 X ∧ negRight X ≫ Curl.curlRight X = 𝟙 X :=
  Curl.curl_inverse hX _
    (@Curl.whiskerLeft_curlRight_evaluation C _ _ (reverseBraiding C) X _)

/-- The negative curls on the two sides agree when the positive ones do. -/
theorem negLeft_eq_negRight (hX : Curl.curlRight X = Curl.curlLeft X) :
    negLeft X = negRight X := by
  obtain ⟨h1, h2⟩ := negRight_inverse hX
  have hL : negLeft X ▷ X ≫ ε_ X X = (β_ X X).hom ≫ ε_ X X :=
    @Curl.curlLeft_whiskerRight_evaluation C _ _ (reverseBraiding C) X _
  have hR : X ◁ negRight X ≫ ε_ X X = (β_ X X).hom ≫ ε_ X X :=
    @Curl.whiskerLeft_curlRight_evaluation C _ _ (reverseBraiding C) X _
  refine ext_whiskerRight (hL.trans (hR.symm.trans ?_))
  have ht := congrArg (fun m => (negRight X ▷ X) ≫ (X ◁ negRight X) ≫ m) (Curl.curl_turn hX)
  rw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc, h2, id_whiskerRight, Category.id_comp,
    ← MonoidalCategory.whiskerLeft_comp_assoc, h2, MonoidalCategory.whiskerLeft_id,
    Category.id_comp] at ht
  exact ht

/-- The values of the generators satisfy the relations of the presented ribbon category. -/
theorem respects (hX : Curl.curlRight X = Curl.curlLeft X) ⦃A B : Diag⦄ (f g : A ⟶ B)
    (h : Rel f g) : (valuation X).functor.map f = (valuation X).functor.map g := by
  cases h with
  | inv p s t =>
    rw [Functor.map_comp, CategoryTheory.Functor.map_id]
    cases p
    · have key : (X ◁ (ρ_ X).hom ≫ (β_ X X).inv ≫ X ◁ (ρ_ X).inv) ≫
          (X ◁ (ρ_ X).hom ≫ (β_ X X).hom ≫ X ◁ (ρ_ X).inv) = 𝟙 (X ⊗ (X ⊗ 𝟙_ C)) := by
        simp
      exact (congrArg₂ (· ≫ ·) (map_cross_false X s t) (map_cross_true X t s)).trans key
    · have key : (X ◁ (ρ_ X).hom ≫ (β_ X X).hom ≫ X ◁ (ρ_ X).inv) ≫
          (X ◁ (ρ_ X).hom ≫ (β_ X X).inv ≫ X ◁ (ρ_ X).inv) = 𝟙 (X ⊗ (X ⊗ 𝟙_ C)) := by
        simp
      exact (congrArg₂ (· ≫ ·) (map_cross_true X s t) (map_cross_false X t s)).trans key
  | yangBaxter s t u =>
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
      Functor.Monoidal.map_associator_inv, map_cross_true]
    simp only [Valuation.functor_μ, Valuation.functor_δ]
    dsimp only [Valuation.functor_obj, Diag.pt, Obj.as_mk, tensor_as, unit_as, List.cons_append,
      List.nil_append, listObj, appIso_cons_hom, appIso_nil_hom, appIso_cons_inv, appIso_nil_inv,
      valuation]
    calc
      _ = 𝟙 _ ⊗≫ ((α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫
            (α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ (X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom ≫
            X ◁ (β_ X X).hom) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
        rw [yang_baxter]
      _ = _ := by
        monoidal
  | cupRight s t =>
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
      Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_rightUnitor,
      Functor.Monoidal.map_leftUnitor_inv, map_cross_true, map_cup]
    simp only [Valuation.functor_μ, Valuation.functor_δ,
      Valuation.functor_ε, Valuation.functor_η]
    dsimp only [Valuation.functor_obj, Diag.pt, Obj.as_mk, tensor_as, unit_as, List.cons_append,
      List.nil_append, listObj, appIso_cons_hom, appIso_nil_hom, appIso_cons_inv, appIso_nil_inv,
      valuation]
    calc
      _ = 𝟙 _ ⊗≫ (X ◁ η_ X X ≫ (α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom ≫
            X ◁ (β_ X X).hom) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ ((ρ_ X).hom ≫ (λ_ X).inv ≫ η_ X X ▷ X ≫ (α_ X X X).hom) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
        rw [Pivotal.whiskerLeft_comp_braiding_tensor]
      _ = _ := by
        monoidal
  | cupLeft s t =>
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
      Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_leftUnitor,
      Functor.Monoidal.map_rightUnitor_inv, map_cross_true, map_cup]
    simp only [Valuation.functor_μ, Valuation.functor_δ,
      Valuation.functor_ε, Valuation.functor_η]
    dsimp only [Valuation.functor_obj, Diag.pt, Obj.as_mk, tensor_as, unit_as, List.cons_append,
      List.nil_append, listObj, appIso_cons_hom, appIso_nil_hom, appIso_cons_inv, appIso_nil_inv,
      valuation]
    calc
      _ = 𝟙 _ ⊗≫ (η_ X X ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫
            (β_ X X).hom ▷ X) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ ((λ_ X).hom ≫ (ρ_ X).inv ≫ X ◁ η_ X X ≫ (α_ X X X).inv) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
        rw [Pivotal.whiskerRight_comp_braiding_tensor]
      _ = _ := by
        monoidal
  | capRight s t =>
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
      Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_rightUnitor,
      Functor.Monoidal.map_leftUnitor_inv, map_cross_true, map_cap]
    simp only [Valuation.functor_μ, Valuation.functor_δ,
      Valuation.functor_ε, Valuation.functor_η]
    dsimp only [Valuation.functor_obj, Diag.pt, Obj.as_mk, tensor_as, unit_as, List.cons_append,
      List.nil_append, listObj, appIso_cons_hom, appIso_nil_hom, appIso_cons_inv, appIso_nil_inv,
      valuation]
    calc
      _ = 𝟙 _ ⊗≫ ((β_ X X).hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫
            ε_ X X ▷ X) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ ((α_ X X X).hom ≫ X ◁ ε_ X X ≫ (ρ_ X).hom ≫ (λ_ X).inv) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
        rw [Pivotal.braiding_tensor_comp_whiskerRight]
      _ = _ := by
        monoidal
  | capLeft s t =>
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
      Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_leftUnitor,
      Functor.Monoidal.map_rightUnitor_inv, map_cross_true, map_cap]
    simp only [Valuation.functor_μ, Valuation.functor_δ,
      Valuation.functor_ε, Valuation.functor_η]
    dsimp only [Valuation.functor_obj, Diag.pt, Obj.as_mk, tensor_as, unit_as, List.cons_append,
      List.nil_append, listObj, appIso_cons_hom, appIso_nil_hom, appIso_cons_inv, appIso_nil_inv,
      valuation]
    calc
      _ = 𝟙 _ ⊗≫ (X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom ≫
            X ◁ ε_ X X) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ ((α_ X X X).inv ≫ ε_ X X ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
        rw [Pivotal.braiding_tensor_comp_whiskerLeft]
      _ = _ := by
        monoidal
  | curlL_pos s => rw [map_curlL_true, map_curlR_true, hX]
  | curlL_neg s => rw [map_curlL_false, map_curlR_false, negLeft_eq_negRight hX]
  | curlR_pos_neg s =>
    have key : Curl.curlRight X ▷ 𝟙_ C ≫ negRight X ▷ 𝟙_ C = 𝟙 (X ⊗ 𝟙_ C) := by
      rw [← comp_whiskerRight, (negRight_inverse hX).1]
      exact id_whiskerRight _ _
    rw [Functor.map_comp, CategoryTheory.Functor.map_id]
    exact (congrArg₂ (· ≫ ·) (map_curlR_true X s) (map_curlR_false X s)).trans key
  | curlR_neg_pos s =>
    have key : negRight X ▷ 𝟙_ C ≫ Curl.curlRight X ▷ 𝟙_ C = 𝟙 (X ⊗ 𝟙_ C) := by
      rw [← comp_whiskerRight, (negRight_inverse hX).2]
      exact id_whiskerRight _ _
    rw [Functor.map_comp, CategoryTheory.Functor.map_id]
    exact (congrArg₂ (· ≫ ·) (map_curlR_false X s) (map_curlR_true X s)).trans key

/-- The functor that reads the presented ribbon category in a braided category through an object
paired with itself, for which the curls on the two sides agree. -/
def functor (hX : Curl.curlRight X = Curl.curlLeft X) : RibbonCat ⥤ C :=
  MonoidalQuotient.lift (valuation X).functor (respects hX)

instance (hX : Curl.curlRight X = Curl.curlLeft X) : (functor hX).Monoidal :=
  inferInstanceAs (MonoidalQuotient.lift (valuation X).functor (respects hX)).Monoidal

theorem functor_cross (hX : Curl.curlRight X = Curl.curlLeft X) (s t : Bool) :
    Functor.LaxMonoidal.μ (functor hX) (RibbonCat.pt s) (RibbonCat.pt t) ≫
        (functor hX).map (RibbonCat.X s t).hom =
      (β_ ((functor hX).obj (RibbonCat.pt s)) ((functor hX).obj (RibbonCat.pt t))).hom ≫
        Functor.LaxMonoidal.μ (functor hX) (RibbonCat.pt t) (RibbonCat.pt s) := by
  have hμ : ∀ s t : Bool, Functor.LaxMonoidal.μ (functor hX) (RibbonCat.pt s) (RibbonCat.pt t) =
      (α_ X (𝟙_ C) (X ⊗ 𝟙_ C)).hom ≫ X ◁ (λ_ (X ⊗ 𝟙_ C)).hom := fun s t => rfl
  have hm : (functor hX).map (RibbonCat.X s t).hom =
      X ◁ (ρ_ X).hom ≫ (β_ X X).hom ≫ X ◁ (ρ_ X).inv := map_cross_true X s t
  have hβ : (β_ (X ⊗ 𝟙_ C) (X ⊗ 𝟙_ C)).hom =
      ((ρ_ X).hom ⊗ₘ (ρ_ X).hom) ≫ (β_ X X).hom ≫ ((ρ_ X).inv ⊗ₘ (ρ_ X).inv) := by
    rw [← BraidedCategory.braiding_naturality, ← Category.assoc, tensorHom_comp_tensorHom,
      Iso.hom_inv_id, id_tensorHom_id, Category.id_comp]
  rw [hμ, hμ, hm]
  refine Eq.trans ?_ (congrArg (· ≫ (α_ X (𝟙_ C) (X ⊗ 𝟙_ C)).hom ≫
    X ◁ (λ_ (X ⊗ 𝟙_ C)).hom) hβ).symm
  simp only [tensorHom_def]
  monoidal

/-- The functor is compatible with the braidings. -/
instance (hX : Curl.curlRight X = Curl.curlLeft X) : (functor hX).Braided where
  braided := RibbonCat.braided_of_pt (functor hX) (functor_cross hX)

end StatementNotions.SelfDual

end
