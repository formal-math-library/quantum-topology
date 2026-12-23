import Canon.Other.Proofs.Category.CoendAlgebra
import Canon.Other.Proofs.Lemmas.Category.EndomorphismMomentMap
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.Basic

/-!
# Contracted loops of a looped action

With an object `X` acting before `V`, the loop of `V` is an endomorphism of the action of `X ⊗ V`,
natural in both. For a tensor product it is the two loops with a braiding between them, so that the
contractions of the pairs are dinatural and multiply as the pairs in the coend algebra do. Moving a
further acting object past a contraction links it with the pair.

## Main results

* `Canon.LoopedAction.contraction_dinatural`, `Canon.LoopedAction.contraction_mul`: the contractions
  form a multiplicative family on the pairs.
* `Canon.LoopedAction.contraction_act`: the contraction on an object which has been acted on.
-/

open CategoryTheory MonoidalCategory ExactPairing

noncomputable section

namespace Canon

universe v u vE uE

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {E : Type uE} [Category.{vE} E]

attribute [local instance] endofunctorMonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace LoopedAction

variable (act : A ⥤ E ⥤ E) [act.Monoidal]

/-- A map between actions on `X` acting on `P`, as one between actions of tensor products. -/
def beside (P : E) (X : A) {Z Z' : A}
    (f : (act.obj Z).obj ((act.obj X).obj P) ⟶ (act.obj Z').obj ((act.obj X).obj P)) :
    (act.obj (X ⊗ Z)).obj P ⟶ (act.obj (X ⊗ Z')).obj P :=
  (δ act X Z).app P ≫ f ≫ (μ act X Z').app P

/-- A map between two actions, with `b` acting afterwards. -/
def followed (P : E) {Y Z : A} (b : A) (f : (act.obj Y).obj P ⟶ (act.obj Z).obj P) :
    (act.obj (Y ⊗ b)).obj P ⟶ (act.obj (Z ⊗ b)).obj P :=
  (δ act Y b).app P ≫ (act.obj b).map f ≫ (μ act Z b).app P

omit [BraidedCategory A] in
theorem beside_map (P : E) (X : A) {Z Z' : A} (g : Z ⟶ Z') :
    beside act P X ((act.map g).app _) = (act.map (X ◁ g)).app P := by
  simp [beside]

omit [BraidedCategory A] in
theorem beside_comp (P : E) (X : A) {Z Z' Z'' : A}
    (f : (act.obj Z).obj ((act.obj X).obj P) ⟶ (act.obj Z').obj ((act.obj X).obj P))
    (g : (act.obj Z').obj ((act.obj X).obj P) ⟶ (act.obj Z'').obj ((act.obj X).obj P)) :
    beside act P X (f ≫ g) = beside act P X f ≫ beside act P X g := by
  simp [beside]

omit [MonoidalCategory A] [BraidedCategory A] [act.Monoidal] in
@[reassoc]
theorem map_comp_app (P : E) {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (act.map (f ≫ g)).app P = (act.map f).app P ≫ (act.map g).app P := by
  simp

omit [BraidedCategory A] in
theorem beside_followed (P : E) (X b : A) {Y Z : A}
    (f : (act.obj Y).obj ((act.obj X).obj P) ⟶ (act.obj Z).obj ((act.obj X).obj P)) :
    beside act P X (followed act ((act.obj X).obj P) b f) =
      (act.map (α_ X Y b).inv).app P ≫ followed act P b (beside act P X f) ≫
        (act.map (α_ X Z b).hom).app P := by
  simp [beside, followed, obj_μ_app, obj_μ_inv_app]

variable {act}

theorem loop_natural (L : LoopedAction act) (a : A) {P Q : E} (f : P ⟶ Q) :
    (act.obj a).map f ≫ (L.loop a).hom.app Q = (L.loop a).hom.app P ≫ (act.obj a).map f :=
  (L.loop a).hom.naturality f

variable (L : LoopedAction act) (P : E)

/-- The loop of `V`, with `X` having acted before it. -/
def whiskeredLoop (X V : A) : (act.obj (X ⊗ V)).obj P ⟶ (act.obj (X ⊗ V)).obj P :=
  beside act P X ((L.loop V).hom.app ((act.obj X).obj P))

@[reassoc]
theorem whiskeredLoop_natural {X X' : A} (f : X ⟶ X') (V : A) :
    (act.map (f ▷ V)).app P ≫ L.whiskeredLoop P X' V =
      L.whiskeredLoop P X V ≫ (act.map (f ▷ V)).app P := by
  simp only [whiskeredLoop, beside, Category.assoc]
  rw [← δ_naturalityₗ_assoc, reassoc_of% (L.loop_natural V ((act.map f).app P)), μ_naturalityₗ]

@[reassoc]
theorem whiskeredLoop_natural' (X : A) {V V' : A} (g : V ⟶ V') :
    (act.map (X ◁ g)).app P ≫ L.whiskeredLoop P X V' =
      L.whiskeredLoop P X V ≫ (act.map (X ◁ g)).app P := by
  simp only [whiskeredLoop, beside, Category.assoc]
  have h := NatTrans.congr_app (L.naturality g) ((act.obj X).obj P)
  simp only [NatTrans.comp_app] at h
  rw [← δ_naturalityᵣ_assoc, reassoc_of% h, μ_naturalityᵣ]

/-- The loop beside an object is the loop on it between two inverse braidings. -/
theorem whiskeredLoop_eq (c a : A) :
    L.whiskeredLoop P c a = (act.map (β_ a c).inv).app P ≫
      followed act P c ((L.loop a).hom.app P) ≫ (act.map (β_ c a).inv).app P := by
  simp [whiskeredLoop, beside, followed, L.loop_act]

/-- The loop beside a tensor product, seen from the object acted on by its first factor. -/
theorem whiskeredLoop_tensor (X c a : A) :
    L.whiskeredLoop P (X ⊗ c) a =
      (act.map (α_ X c a).hom).app P ≫
        beside act P X (L.whiskeredLoop ((act.obj X).obj P) c a) ≫
          (act.map (α_ X c a).inv).app P := by
  have h := L.loop_natural a ((δ act X c).app P)
  simp only [whiskeredLoop, beside]
  rw [← cancel_mono ((δ act (X ⊗ c) a).app P ≫ (act.obj a).map ((δ act X c).app P))]
  simp only [Category.assoc, μ_δ_app_assoc]
  rw [← h]
  simp [obj_μ_inv_app]

/-- The loop of a tensor product is made of the two loops and a braiding undone afterwards. -/
theorem loop_tensor_eq (a b : A) :
    (L.loop (a ⊗ b)).hom.app P = L.whiskeredLoop P a b ≫ (act.map (β_ a b).hom).app P ≫
      L.whiskeredLoop P b a ≫ (act.map (β_ a b).inv).app P := by
  have hn := NatTrans.congr_app (L.naturality ((β_ a b).hom ≫ (β_ b a).hom)) P
  rw [NatTrans.comp_app, NatTrans.comp_app, L.loop_tensor] at hn
  rw [L.whiskeredLoop_eq P b a, ← cancel_mono ((act.map ((β_ a b).hom ≫ (β_ b a).hom)).app P),
    L.loop_tensor, ← hn]
  simp [whiskeredLoop, beside, followed]

/-- The loop of a tensor product with `X` having acted before. -/
theorem whiskeredLoop_tensor_right (X V W : A) :
    L.whiskeredLoop P X (V ⊗ W) = (act.map (α_ X V W).inv).app P ≫
      L.whiskeredLoop P (X ⊗ V) W ≫
      (act.map ((α_ X V W).hom ≫ X ◁ (β_ V W).hom ≫ (α_ X W V).inv)).app P ≫
      L.whiskeredLoop P (X ⊗ W) V ≫
      (act.map ((α_ X W V).hom ≫ X ◁ (β_ V W).inv)).app P := by
  conv_lhs => rw [whiskeredLoop, L.loop_tensor_eq]
  simp only [beside_comp, beside_map, L.whiskeredLoop_tensor, map_comp_app, Category.assoc]
  simp only [← map_comp_app, ← map_comp_app_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id]
  simp

/-- The contraction is the loop beside the dual, contracted. -/
theorem contraction_eq (V : A) [HasRightDual V] :
    L.contraction P V = L.whiskeredLoop P (Vᘁ : A) V ≫
      (act.map (ε_ V (Vᘁ : A))).app P ≫ (η act).app P := by
  simp [contraction, whiskeredLoop, beside]

@[reassoc]
theorem contraction_natural {P Q : E} (f : P ⟶ Q) (V : A) [HasRightDual V] :
    (act.obj ((Vᘁ : A) ⊗ V)).map f ≫ L.contraction Q V = L.contraction P V ≫ f := by
  simp only [contraction, Category.assoc]
  rw [← δ_naturality_assoc, reassoc_of% (L.loop_natural V ((act.obj (Vᘁ : A)).map f)),
    μ_naturality_assoc, NatTrans.naturality_assoc]
  exact congrArg (fun t => _ ≫ _ ≫ _ ≫ _ ≫ t) ((η act).naturality f)

theorem contraction_dinatural {V W : A} [HasRightDual V] [HasRightDual W] (g : V ⟶ W) :
    (act.map ((Wᘁ : A) ◁ g)).app P ≫ L.contraction P W =
      (act.map (gᘁ ▷ V)).app P ≫ L.contraction P V := by
  rw [L.contraction_eq, L.contraction_eq, L.whiskeredLoop_natural'_assoc,
    L.whiskeredLoop_natural_assoc, ← map_comp_app_assoc, ← map_comp_app_assoc,
    rightAdjointMate_comp_evaluation]

/-- The loop of the unit object is trivial. -/
theorem loop_unit : (L.loop (𝟙_ A)).hom.app P = 𝟙 _ := by
  have h := L.loop_tensor_eq P (𝟙_ A) (𝟙_ A)
  have hn := NatTrans.congr_app (L.naturality (λ_ (𝟙_ A)).hom) P
  simp only [whiskeredLoop_eq, followed, braiding_tensorUnit_right, braiding_inv_tensorUnit_right,
    unitors_equal, Iso.hom_inv_id] at h
  have hu : (act.obj (𝟙_ A)).map ((L.loop (𝟙_ A)).hom.app P) =
      (μ act (𝟙_ A) (𝟙_ A)).app P ≫ (act.map (ρ_ (𝟙_ A)).hom).app P ≫ (L.loop (𝟙_ A)).hom.app P ≫
        (act.map (ρ_ (𝟙_ A)).inv).app P ≫ (δ act (𝟙_ A) (𝟙_ A)).app P := by
    rw [← cancel_mono ((μ act (𝟙_ A) (𝟙_ A)).app P)]
    simp
  rw [hu] at h
  simp only [δ_μ_app, δ_μ_app_assoc, Category.assoc, Category.comp_id, ← unitors_equal] at h
  rw [NatTrans.comp_app, NatTrans.comp_app, h] at hn
  simp only [Category.assoc, ← map_comp_app, ← map_comp_app_assoc, Iso.hom_inv_id,
    Category.comp_id, Category.id_comp] at hn
  rw [cancel_epi] at hn
  simp [unitors_equal] at hn
  rw [← cancel_epi ((L.loop (𝟙_ A)).hom.app P), Category.comp_id]
  exact hn.symm

theorem contraction_unit :
    (act.map (λ_ (𝟙_ A)).inv).app P ≫ L.contraction P (𝟙_ A) = (η act).app P := by
  have h : ε_ (𝟙_ A) ((𝟙_ A)ᘁ : A) = (ρ_ (𝟙_ A)).hom := rfl
  rw [L.contraction_eq, whiskeredLoop, loop_unit, h]
  simp [beside, ← map_comp_app_assoc, ← unitors_equal]

/-- A contraction on an object on which `Z` has acted, as a map out of an action on `P`. -/
theorem contraction_act_eq (Z W : A) [HasRightDual W] :
    (δ act Z ((Wᘁ : A) ⊗ W)).app P ≫ L.contraction ((act.obj Z).obj P) W =
      (act.map (α_ Z (Wᘁ : A) W).inv).app P ≫ L.whiskeredLoop P (Z ⊗ (Wᘁ : A)) W ≫
        (act.map ((α_ Z (Wᘁ : A) W).hom ≫ Z ◁ ε_ W (Wᘁ : A) ≫ (ρ_ Z).hom)).app P := by
  rw [L.contraction_eq, L.whiskeredLoop_tensor]
  simp [beside, η_app_obj]

/-- An acting object and a pair which link: the dual crosses over and the object under. -/
def linkPair (c V : A) [HasRightDual V] : c ⊗ ((Vᘁ : A) ⊗ V) ⟶ ((Vᘁ : A) ⊗ V) ⊗ c :=
  (α_ c (Vᘁ : A) V).inv ≫ (β_ c (Vᘁ : A)).hom ▷ V ≫ (α_ (Vᘁ : A) c V).hom ≫
    (Vᘁ : A) ◁ (β_ V c).inv ≫ (α_ (Vᘁ : A) V c).inv

/-- The contraction on an object acted on by `c` is the one on the object, once `c` has linked
with the pair. -/
theorem contraction_act (c V : A) [HasRightDual V] :
    (δ act c ((Vᘁ : A) ⊗ V)).app P ≫ L.contraction ((act.obj c).obj P) V =
      (act.map (linkPair c V)).app P ≫ (δ act ((Vᘁ : A) ⊗ V) c).app P ≫
        (act.obj c).map (L.contraction P V) := by
  have hn := L.whiskeredLoop_natural P (β_ c (Vᘁ : A)).inv V
  have hw : L.whiskeredLoop P (c ⊗ (Vᘁ : A)) V = (act.map ((β_ c (Vᘁ : A)).hom ▷ V)).app P ≫
      L.whiskeredLoop P ((Vᘁ : A) ⊗ c) V ≫ (act.map ((β_ c (Vᘁ : A)).inv ▷ V)).app P := by
    rw [← hn, ← map_comp_app_assoc, hom_inv_whiskerRight]
    simp
  have hb : (α_ (Vᘁ : A) V c).hom ≫ (Vᘁ : A) ◁ (β_ c V).inv ≫ (α_ (Vᘁ : A) c V).inv ≫
      (β_ c (Vᘁ : A)).inv ▷ V ≫ (α_ c (Vᘁ : A) V).hom ≫ c ◁ ε_ V (Vᘁ : A) ≫ (ρ_ c).hom =
      ε_ V (Vᘁ : A) ▷ c ≫ (λ_ c).hom := by
    have := BraidedCategory.braiding_inv_naturality_left (ε_ V (Vᘁ : A)) c
    rw [BraidedCategory.braiding_tensor_right_inv, braiding_inv_tensorUnit_right] at this
    simp only [Category.assoc] at this
    rw [← cancel_mono (ρ_ c).inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact this.symm
  rw [L.contraction_act_eq, hw, L.whiskeredLoop_tensor, L.whiskeredLoop_eq,
    L.contraction_eq]
  simp only [beside_comp, beside_map, beside_followed, map_comp_app, Category.assoc]
  simp only [← map_comp_app_assoc, ← map_comp_app]
  rw [hb, linkPair]
  simp [followed, whiskeredLoop, beside]

/-- The contractions are multiplicative. -/
theorem contraction_mul (V W : A) [HasRightDual V] [HasRightDual W] :
    (act.map (coendMulComponent V W)).app P ≫
        @contraction A _ _ _ E _ act _ L P (V ⊗ W) hasRightDualTensor =
      (δ act ((Vᘁ : A) ⊗ V) ((Wᘁ : A) ⊗ W)).app P ≫
        (act.obj ((Wᘁ : A) ⊗ W)).map (L.contraction P V) ≫ L.contraction P W := by
  set g : ((Wᘁ : A) ⊗ (Vᘁ : A)) ⊗ W ⟶ (Vᘁ : A) := (α_ (Wᘁ : A) (Vᘁ : A) W).hom ≫
    (Wᘁ : A) ◁ (β_ (Vᘁ : A) W).hom ≫ (α_ (Wᘁ : A) W (Vᘁ : A)).inv ≫
    ε_ W (Wᘁ : A) ▷ (Vᘁ : A) ≫ (λ_ (Vᘁ : A)).hom with hg
  rw [L.contraction_natural, ← Category.assoc, L.contraction_act_eq]
  have hl := L.whiskeredLoop_tensor_right P ((Wᘁ : A) ⊗ (Vᘁ : A)) V W
  have he := braiding_inv_evaluation_tensor V W
  have hp := pair_passes_pair V W
  have hc : coendMulComponent V W ≫ (α_ ((Wᘁ : A) ⊗ (Vᘁ : A)) V W).inv =
      (α_ ((Vᘁ : A) ⊗ V) (Wᘁ : A) W).inv ≫
        ((β_ ((Vᘁ : A) ⊗ V) (Wᘁ : A)).hom ≫ (α_ (Wᘁ : A) (Vᘁ : A) V).inv) ▷ W := by
    simp only [coendMulComponent]; monoidal
  rw [L.contraction_eq (V := V)]
  rw [@contraction_eq A _ _ _ E _ act _ L P (V ⊗ W) hasRightDualTensor]
  show (act.map (coendMulComponent V W)).app P ≫
      L.whiskeredLoop P ((Wᘁ : A) ⊗ (Vᘁ : A)) (V ⊗ W) ≫
      (act.map (@evaluation A _ _ (V ⊗ W) ((Wᘁ : A) ⊗ (Vᘁ : A)) ExactPairing.tensor)).app P ≫ _ = _
  rw [hl]
  simp only [Category.assoc]
  rw [← map_comp_app_assoc _ _ (coendMulComponent V W), hc, map_comp_app_assoc]
  congr 1
  rw [L.whiskeredLoop_natural_assoc]
  congr 1
  rw [← map_comp_app_assoc _ _ (((α_ ((Wᘁ : A) ⊗ (Vᘁ : A)) W V).hom) ≫ _), Category.assoc, he,
    map_comp_app_assoc _ _ (g ▷ V), ← L.whiskeredLoop_natural_assoc,
    ← map_comp_app_assoc, ← map_comp_app_assoc]
  simp only [Category.assoc, hg]
  rw [hp]

end LoopedAction

end Canon

end
