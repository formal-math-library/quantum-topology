/-
Morphisms from the induced central objects to module endofunctors.
-/
import Canon.Lemmas.Center.Induction
import Canon.Lemmas.TensorCat.ActionAdjunction
import Canon.Lemmas.TensorCat.CenterAction

/-!
# The action of an induced central object maps to every module endofunctor

Let `C` be a rigid linear monoidal category with a finite split semisimple family, acting on a
linear category `M`, and let `Y` be a module endofunctor of `M`. A natural transformation `ν`
from the action of an object `V` of `C` to the underlying functor of `Y` extends to a morphism
of module endofunctors from the action of the induced central object of `V` to `Y`, and the
extension is not zero when `ν` is not zero. This is the surjectivity of the functor from the
centre of `C` to the dual category of `M`.

* `TensorCat.GroupTheoretical.inductionApp`, `TensorCat.GroupTheoretical.inductionToEnd`: the
  extension, on components and as a morphism of module endofunctors.
* `TensorCat.GroupTheoretical.inductionToEnd_ne_zero`: it is not zero when `ν` is not zero.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction Pivotal

universe w v₁ u₁ v₂ u₂ w'

namespace TensorCat.GroupTheoretical

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear CenterInduction

section Evaluation

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M]

/-- The evaluation of an exact pairing, acting on an object of a module category. -/
def actEval (Z Z' : C) [ExactPairing Z Z'] (n : M) : Z' ⊙ₗ Z ⊙ₗ n ⟶ n :=
  (αₗ Z' Z n).inv ≫ ε_ Z Z' ⊵ₗ n ≫ (λₗ n).hom

/-- The coevaluation of an exact pairing, acting on an object of a module category. -/
def actCoev (Z Z' : C) [ExactPairing Z Z'] (n : M) : n ⟶ Z ⊙ₗ Z' ⊙ₗ n :=
  (λₗ n).inv ≫ η_ Z Z' ⊵ₗ n ≫ (αₗ Z Z' n).hom

/-- The acting evaluation slides a morphism through to its mate. -/
theorem rightMate_actEval {Z Z' W W' : C} [ExactPairing Z Z'] [ExactPairing W W'] (f : Z ⟶ W)
    (n : M) : rightMate Z Z' W W' f ⊵ₗ (Z ⊙ₗ n) ≫ actEval Z Z' n =
      W' ⊴ₗ f ⊵ₗ n ≫ actEval W W' n := by
  have h := congrArg (fun g => g ⊵ₗ n) (rightMate_evaluation Z Z' W W' f)
  simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, Category.assoc] at h
  simp only [actEval, actionHomLeft_action, Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% h]
  simp

/-- The acting evaluation of a tensor product of exact pairings. -/
theorem actEval_tensor (Z Z' c c' : C) [ExactPairing Z Z'] [ExactPairing c c'] (n : M) :
    actEval (Z ⊗ c) (c' ⊗ Z') n =
      (αₗ c' Z' ((Z ⊗ c) ⊙ₗ n)).hom ≫ c' ⊴ₗ Z' ⊴ₗ (αₗ Z c n).hom ≫
        c' ⊴ₗ actEval Z Z' (c ⊙ₗ n) ≫ actEval c c' n := by
  have e : ε_ (Z ⊗ c) (c' ⊗ Z') = (α_ c' Z' (Z ⊗ c)).hom ≫
      c' ◁ ((α_ Z' Z c).inv ≫ ε_ Z Z' ▷ c ≫ (λ_ c).hom) ≫ ε_ c c' := by
    rw [ExactPairing.tensor_evaluation]
    monoidal
  have h := associator_actionHom c' Z' (Z ⊗ c) n
  have h' : (α_ c' Z' (Z ⊗ c)).hom ⊵ₗ n ≫ (αₗ c' (Z' ⊗ Z ⊗ c) n).hom =
      (αₗ (c' ⊗ Z') (Z ⊗ c) n).hom ≫ (αₗ c' Z' ((Z ⊗ c) ⊙ₗ n)).hom ≫
        c' ⊴ₗ (αₗ Z' (Z ⊗ c) n).inv := by
    rw [← cancel_mono (c' ⊴ₗ (αₗ Z' (Z ⊗ c) n).hom)]
    simpa only [Category.assoc, actionHomRight_inv_hom, Category.comp_id] using h
  have h2 : (αₗ Z' (Z ⊗ c) n).inv ≫ (α_ Z' Z c).inv ⊵ₗ n =
      Z' ⊴ₗ (αₗ Z c n).hom ≫ (αₗ Z' Z (c ⊙ₗ n)).inv ≫ (αₗ (Z' ⊗ Z) c n).inv := by
    rw [← cancel_mono ((α_ Z' Z c).hom ⊵ₗ n),
      ← cancel_mono (αₗ Z' (Z ⊗ c) n).hom, ← cancel_mono (Z' ⊴ₗ (αₗ Z c n).hom)]
    simp only [Category.assoc, inv_hom_actionHomLeft_assoc, associator_actionHom,
      Iso.inv_hom_id_assoc]
    simp
  rw [actEval, e]
  simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, actionHomRight_comp, Category.assoc,
    actEval]
  rw [reassoc_of% h', Iso.inv_hom_id_assoc]
  simp only [← actionHomRight_comp_assoc]
  rw [reassoc_of% h2]
  simp [leftUnitor_actionHom]

/-- A morphism commutes with the acting coevaluation. -/
theorem actCoev_naturality (Z Z' : C) [ExactPairing Z Z'] {n n' : M} (g : n ⟶ n') :
    actCoev Z Z' n ≫ Z ⊴ₗ Z' ⊴ₗ g = g ≫ actCoev Z Z' n' :=
  ((actionLeftAdjunction M Z Z').unit.naturality g).symm

/-- A morphism commutes with the acting evaluation. -/
theorem actEval_naturality (Z Z' : C) [ExactPairing Z Z'] {n n' : M} (g : n ⟶ n') :
    Z' ⊴ₗ Z ⊴ₗ g ≫ actEval Z Z' n' = actEval Z Z' n ≫ g :=
  (actionLeftAdjunction M Z Z').counit.naturality g

/-- The triangle identity of the acting coevaluation and evaluation. -/
theorem actCoev_actEval (Z Z' : C) [ExactPairing Z Z'] (n : M) :
    actCoev Z Z' (Z ⊙ₗ n) ≫ Z ⊴ₗ actEval Z Z' n = 𝟙 (Z ⊙ₗ n) :=
  (actionLeftAdjunction M Z Z').right_triangle_components n

/-- Inserting a coevaluation in `(Z' ⊗ V ⊗ Z) ⊗ c` is, on an object of a module category, the
acting coevaluation followed by a reassociation. -/
theorem pushR_actionHomLeft (V c c' Z' Z : C) [ExactPairing c c'] (m : M) :
    pushR V c c' Z' Z c ⊵ₗ m ≫ (αₗ c ((c' ⊗ Z') ⊗ V ⊗ (Z ⊗ c)) m).hom =
      actCoev c c' (((Z' ⊗ V ⊗ Z) ⊗ c) ⊙ₗ m) ≫
        c ⊴ₗ ((αₗ c' ((Z' ⊗ V ⊗ Z) ⊗ c) m).inv ≫
          (c' ◁ ((α_ Z' (V ⊗ Z) c).hom ≫ Z' ◁ (α_ V Z c).hom) ≫
            (α_ c' Z' (V ⊗ (Z ⊗ c))).inv) ⊵ₗ m) := by
  set S := (Z' ⊗ V ⊗ Z) ⊗ c with hS
  set θ := c' ◁ ((α_ Z' (V ⊗ Z) c).hom ≫ Z' ◁ (α_ V Z c).hom) ≫
            (α_ c' Z' (V ⊗ (Z ⊗ c))).inv with hθ
  have e : pushR V c c' Z' Z c = (λ_ S).inv ≫ η_ c c' ▷ S ≫ (α_ c c' S).hom ≫ c ◁ θ := by
    dsimp only [pushR, hθ, hS]
    monoidal
  have h : (α_ c c' S).hom ⊵ₗ m ≫ (αₗ c (c' ⊗ S) m).hom =
      (αₗ (c ⊗ c') S m).hom ≫ (αₗ c c' (S ⊙ₗ m)).hom ≫ c ⊴ₗ (αₗ c' S m).inv := by
    rw [← cancel_mono (c ⊴ₗ (αₗ c' S m).hom)]
    simp
  have hl : (λ_ S).inv ⊵ₗ m = (λₗ (S ⊙ₗ m)).inv ≫ (αₗ (𝟙_ C) S m).inv := by
    rw [← cancel_epi ((λ_ S).hom ⊵ₗ m), hom_inv_actionHomLeft, leftUnitor_actionHom]
    simp
  rw [e, comp_actionHomLeft, comp_actionHomLeft, comp_actionHomLeft, whiskerLeft_actionHomLeft,
    hl, whiskerRight_actionHomLeft]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h, actionHomRight_comp]
  simp only [actCoev, actionHomLeft_action, Category.assoc, Iso.inv_hom_id_assoc]
  rfl

end Evaluation

section Universal

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]
  {ι : Type w'} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
  (V : C) [HasBiproduct (summand X X' V)] {D : Type u₂} [Category.{v₂} D] [Preadditive D]

/-- The universal property of the induced object under an additive functor with values in any
preadditive category. -/
theorem map_iota_desc' (G : C ⥤ D) [G.Additive] {T : D} (h : IsSplitSemisimple k X)
    (φ : ∀ (Z Z' : C) [ExactPairing Z Z'], G.obj (Z' ⊗ V ⊗ Z) ⟶ T)
    (hφ : ∀ (Z Z' W W' : C) [ExactPairing Z Z'] [ExactPairing W W'] (f : Z ⟶ W),
      G.map (dmap V (rightMate Z Z' W W' f) (𝟙 Z)) ≫ φ Z Z' =
        G.map (dmap V (𝟙 W') f) ≫ φ W W')
    (Z Z' : C) [ExactPairing Z Z'] :
    G.map (iota X' V h Z Z') ≫ ∑ i, G.map (prj X X' V i) ≫ φ (X i) (X' i) = φ Z Z' := by
  classical
  obtain ⟨D'⟩ := h.decomp Z
  rw [iota_eq_iotaOf X' V h D', iotaOf, G.map_sum, Preadditive.sum_comp]
  have hdesc : ∀ a, G.map (inj X X' V a) ≫ ∑ i, G.map (prj X X' V i) ≫ φ (X i) (X' i) =
      φ (X a) (X' a) := by
    intro a
    rw [Preadditive.comp_sum, Finset.sum_eq_single a]
    · rw [← Category.assoc, ← G.map_comp, biproduct.ι_π_self, G.map_id, Category.id_comp]
    · intro i _ hi
      rw [← Category.assoc, ← G.map_comp, biproduct.ι_π_ne _ (Ne.symm hi), G.map_zero, zero_comp]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  have step : ∀ j, G.map (dmap V (rightMate (X (D'.idx j)) (X' (D'.idx j)) Z Z' (D'.ι j))
      (D'.π j) ≫ inj X X' V (D'.idx j)) ≫ ∑ i, G.map (prj X X' V i) ≫ φ (X i) (X' i) =
      G.map (dmap V (rightMate Z Z' Z Z' (D'.π j ≫ D'.ι j)) (𝟙 Z)) ≫ φ Z Z' := by
    intro j
    rw [G.map_comp, Category.assoc, hdesc]
    have h2 : dmap V (rightMate (X (D'.idx j)) (X' (D'.idx j)) Z Z' (D'.ι j)) (D'.π j) =
        dmap V (rightMate (X (D'.idx j)) (X' (D'.idx j)) Z Z' (D'.ι j)) (𝟙 Z) ≫
          dmap V (𝟙 _) (D'.π j) := by
      rw [dmap_comp, Category.comp_id, Category.id_comp]
    rw [h2, G.map_comp, Category.assoc, ← hφ Z Z' (X (D'.idx j)) (X' (D'.idx j)) (D'.π j),
      ← Category.assoc, ← G.map_comp, dmap_comp, Category.comp_id,
      ← rightMate_comp (Y' := X' (D'.idx j))]
  rw [Finset.sum_congr rfl fun j _ => step j, ← Preadditive.sum_comp, ← G.map_sum,
    ← dmap_sum_left, ← rightMate_sum, D'.total, rightMate_id, dmap_id, G.map_id,
    Category.id_comp]

end Universal

section Hom

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [ActionLinear k C M] {V : C} {Y : ModuleEnd k C M} (ν : ∀ n : M, V ⊙ₗ n ⟶ Y.toFunctor.obj n)
  (hν : ∀ {n n' : M} (g : n ⟶ n'), V ⊴ₗ g ≫ ν n' = ν n ≫ Y.toFunctor.map g)

/-- A natural transformation out of the action of `V`, read on the values of the action. -/
def slideMap (Z : C) (m : M) : (V ⊗ Z) ⊙ₗ m ⟶ Z ⊙ₗ Y.toFunctor.obj m :=
  (αₗ V Z m).hom ≫ ν (Z ⊙ₗ m) ≫ δₗ Y.toFunctor Z m

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [ActionLinear k C M] in
include hν in
/-- `slideMap` is natural in the acting object. -/
theorem slideMap_naturality_left {Z W : C} (f : Z ⟶ W) (m : M) :
    (V ◁ f) ⊵ₗ m ≫ slideMap ν W m = slideMap ν Z m ≫ f ⊵ₗ Y.toFunctor.obj m := by
  have h : V ⊴ₗ f ⊵ₗ m ≫ ν (W ⊙ₗ m) = ν (Z ⊙ₗ m) ≫ Y.toFunctor.map (f ⊵ₗ m) :=
    hν _
  rw [slideMap, slideMap, whiskerLeft_actionHomLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h, δₗ_naturality_left]

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [ActionLinear k C M] in
include hν in
/-- `slideMap` is natural in the object acted upon. -/
theorem slideMap_naturality_right (Z : C) {m m' : M} (g : m ⟶ m') :
    (V ⊗ Z) ⊴ₗ g ≫ slideMap ν Z m' = slideMap ν Z m ≫ Z ⊴ₗ Y.toFunctor.map g := by
  have h : V ⊴ₗ Z ⊴ₗ g ≫ ν (Z ⊙ₗ m') = ν (Z ⊙ₗ m) ≫ Y.toFunctor.map (Z ⊴ₗ g) :=
    hν _
  rw [slideMap, slideMap, tensor_actionHomRight]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h, δₗ_naturality_right]

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [ActionLinear k C M] in
include hν in
/-- `slideMap` at a tensor product is made of its value at the first factor and the module
structure. -/
theorem slideMap_tensor (Z c : C) (m : M) :
    (α_ V Z c).hom ⊵ₗ m ≫ slideMap ν (Z ⊗ c) m ≫ (αₗ Z c (Y.toFunctor.obj m)).hom =
      (αₗ (V ⊗ Z) c m).hom ≫ slideMap ν Z (c ⊙ₗ m) ≫ Z ⊴ₗ δₗ Y.toFunctor c m := by
  have h : V ⊴ₗ (αₗ Z c m).hom ≫ ν (Z ⊙ₗ c ⊙ₗ m) =
      ν ((Z ⊗ c) ⊙ₗ m) ≫ Y.toFunctor.map (αₗ Z c m).hom :=
    hν _
  rw [slideMap, slideMap]
  simp only [Category.assoc]
  rw [δₗ_associativity, ← reassoc_of% h, associator_actionHom_assoc]

/-- The component on `Z' ⊗ V ⊗ Z` of the extension of a natural transformation out of the
action of `V`. -/
def inductionComp (Z Z' : C) [ExactPairing Z Z'] (m : M) :
    (Z' ⊗ V ⊗ Z) ⊙ₗ m ⟶ Y.toFunctor.obj m :=
  (αₗ Z' (V ⊗ Z) m).hom ≫ Z' ⊴ₗ slideMap ν Z m ≫ actEval Z Z' (Y.toFunctor.obj m)

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [ActionLinear k C M] in
include hν in
/-- The components are natural in the object acted upon. -/
theorem inductionComp_naturality (Z Z' : C) [ExactPairing Z Z'] {m m' : M} (g : m ⟶ m') :
    (Z' ⊗ V ⊗ Z) ⊴ₗ g ≫ inductionComp ν Z Z' m' =
      inductionComp ν Z Z' m ≫ Y.toFunctor.map g := by
  rw [inductionComp, inductionComp, tensor_actionHomRight]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← actionHomRight_comp_assoc, slideMap_naturality_right ν hν, actionHomRight_comp_assoc,
    actEval_naturality]

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [ActionLinear k C M] in
include hν in
/-- The components are dinatural. -/
theorem inductionComp_dinatural (Z Z' W W' : C) [ExactPairing Z Z'] [ExactPairing W W']
    (f : Z ⟶ W) (m : M) :
    dmap V (rightMate Z Z' W W' f) (𝟙 Z) ⊵ₗ m ≫ inductionComp ν Z Z' m =
      dmap V (𝟙 W') f ⊵ₗ m ≫ inductionComp ν W W' m := by
  simp only [dmap, MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.comp_id,
    Category.id_comp, inductionComp]
  rw [whiskerRight_actionHomLeft, whiskerLeft_actionHomLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← action_exchange_assoc, rightMate_actEval, ← actionHomRight_comp_assoc,
    ← actionHomRight_comp_assoc, slideMap_naturality_left ν hν]

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [ActionLinear k C M] in
include hν in
/-- The components are compatible with the module structure of `Y`. -/
theorem pushR_inductionComp (Z Z' c c' : C) [ExactPairing Z Z'] [ExactPairing c c'] (m : M) :
    pushR V c c' Z' Z c ⊵ₗ m ≫ (αₗ c ((c' ⊗ Z') ⊗ V ⊗ (Z ⊗ c)) m).hom ≫
        c ⊴ₗ inductionComp ν (Z ⊗ c) (c' ⊗ Z') m =
      (αₗ (Z' ⊗ V ⊗ Z) c m).hom ≫ inductionComp ν Z Z' (c ⊙ₗ m) ≫ δₗ Y.toFunctor c m := by
  set G := (αₗ (Z' ⊗ V ⊗ Z) c m).hom ≫ inductionComp ν Z Z' (c ⊙ₗ m) ≫ δₗ Y.toFunctor c m
    with hG
  have key : ((αₗ c' ((Z' ⊗ V ⊗ Z) ⊗ c) m).inv ≫
      (c' ◁ ((α_ Z' (V ⊗ Z) c).hom ≫ Z' ◁ (α_ V Z c).hom) ≫
        (α_ c' Z' (V ⊗ (Z ⊗ c))).inv) ⊵ₗ m) ≫ inductionComp ν (Z ⊗ c) (c' ⊗ Z') m =
      c' ⊴ₗ G ≫ actEval c c' (Y.toFunctor.obj m) := by
    have h1 : (α_ c' Z' (V ⊗ Z ⊗ c)).inv ⊵ₗ m ≫ (αₗ (c' ⊗ Z') (V ⊗ Z ⊗ c) m).hom =
        (αₗ c' (Z' ⊗ V ⊗ Z ⊗ c) m).hom ≫ c' ⊴ₗ (αₗ Z' (V ⊗ Z ⊗ c) m).hom ≫
          (αₗ c' Z' ((V ⊗ Z ⊗ c) ⊙ₗ m)).inv := by
      rw [← cancel_epi ((α_ c' Z' (V ⊗ Z ⊗ c)).hom ⊵ₗ m), hom_inv_actionHomLeft_assoc,
        associator_actionHom_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [inductionComp, comp_actionHomLeft, whiskerLeft_actionHomLeft, actEval_tensor]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% h1, tensor_actionHomRight, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc, comp_actionHomLeft, whiskerLeft_actionHomLeft]
    simp only [← actionHomRight_comp_assoc]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    congr 2
    rw [hG, inductionComp]
    simp only [Category.assoc]
    rw [← actEval_naturality]
    simp only [← actionHomRight_comp_assoc, slideMap_tensor ν hν]
    simp [associator_actionHom_assoc]
  rw [← Category.assoc, pushR_actionHomLeft, Category.assoc, ← actionHomRight_comp, key,
    actionHomRight_comp, ← Category.assoc, actCoev_naturality, Category.assoc, actCoev_actEval,
    Category.comp_id]

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [ActionLinear k C M] in
include hν in
/-- The component of the unit object gives the natural transformation back. -/
theorem inductionComp_unit (m : M) :
    ((λ_ V).inv ≫ 𝟙_ C ◁ (ρ_ V).inv) ⊵ₗ m ≫ inductionComp ν (𝟙_ C) (𝟙_ C) m = ν m := by
  have hε : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
  have hτ : (ρ_ V).inv ⊵ₗ m ≫ slideMap ν (𝟙_ C) m ≫ (λₗ (Y.toFunctor.obj m)).hom = ν m := by
    have h : V ⊴ₗ (λₗ m).inv ≫ ν (𝟙_ C ⊙ₗ m) = ν m ≫ Y.toFunctor.map (λₗ m).inv :=
      hν _
    have hr : (ρ_ V).inv ⊵ₗ m = V ⊴ₗ (λₗ m).inv ≫ (αₗ V (𝟙_ C) m).inv := by
      rw [← cancel_epi ((ρ_ V).hom ⊵ₗ m), hom_inv_actionHomLeft, rightUnitor_actionHom]
      simp
    rw [slideMap, hr]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% h, ← reassoc_of% δₗ_unitality_inv Y.toFunctor m, Iso.inv_hom_id,
      Category.comp_id]
  have hl : (λ_ V).inv ⊵ₗ m = (λₗ (V ⊙ₗ m)).inv ≫ (αₗ (𝟙_ C) V m).inv := by
    rw [← cancel_epi ((λ_ V).hom ⊵ₗ m), hom_inv_actionHomLeft, leftUnitor_actionHom]
    simp
  rw [inductionComp, comp_actionHomLeft, whiskerLeft_actionHomLeft, hl, actEval, hε,
    rightUnitor_actionHom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, unit_actionHomRight]
  rw [Iso.inv_hom_id, Category.comp_id]
  exact hτ

variable [RigidCategory C] {ι : Type w'} [Fintype ι] {X : ι → C} (X' : ι → C)
  [∀ i, ExactPairing (X i) (X' i)] [HasBiproduct (summand X X' V)]
  (h : IsSplitSemisimple k X) [∀ c : C, PreservesFiniteColimits (actionLeft M c)]

/-- The component at `m` of the extension of a natural transformation out of the action of
`V` to the action of the induced object. -/
noncomputable def inductionApp (m : M) : indObj X X' V ⊙ₗ m ⟶ Y.toFunctor.obj m :=
  ∑ i, prj X X' V i ⊵ₗ m ≫ inductionComp ν (X i) (X' i) m

omit [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [ActionLinear k C M]
  [∀ c : C, PreservesFiniteColimits (actionLeft M c)] in
include hν in
/-- The extension is natural. -/
theorem inductionApp_naturality {m m' : M} (g : m ⟶ m') :
    indObj X X' V ⊴ₗ g ≫ inductionApp ν X' m' = inductionApp ν X' m ≫ Y.toFunctor.map g := by
  rw [inductionApp, inductionApp, Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [action_exchange_assoc, inductionComp_naturality ν hν, Category.assoc]

omit [RigidCategory C] [∀ c : C, PreservesFiniteColimits (actionLeft M c)] in
include hν h in
/-- The extension restricted along a canonical morphism. -/
theorem iota_inductionApp (Z Z' : C) [ExactPairing Z Z'] (m : M) :
    iota X' V h Z Z' ⊵ₗ m ≫ inductionApp ν X' m = inductionComp ν Z Z' m := by
  have : (actionRight C m).Additive :=
    ⟨fun {_ _ f g} => ActionLinear.add_actionHomLeft (k := k) f g m⟩
  exact map_iota_desc' X' V (actionRight C m) h (fun Z Z' _ => inductionComp ν Z Z' m)
    (fun Z Z' W W' _ _ f => inductionComp_dinatural ν hν Z Z' W W' f m) Z Z'

omit [∀ c : C, PreservesFiniteColimits (actionLeft M c)] in
include hν h in
/-- The extension commutes with the module structures. -/
theorem δₗ_inductionApp (c : C) (m : M) :
    (αₗ (indObj X X' V) c m).inv ≫ sigma X' V h c cᘁ ⊵ₗ m ≫
        (αₗ c (indObj X X' V) m).hom ≫ c ⊴ₗ inductionApp ν X' m =
      inductionApp ν X' (c ⊙ₗ m) ≫ δₗ Y.toFunctor c m := by
  have : (actionRight C (c ⊙ₗ m)).Additive :=
    ⟨fun {_ _ f g} => ActionLinear.add_actionHomLeft (k := k) f g (c ⊙ₗ m)⟩
  have ext : ∀ {T : M} {f g : indObj X X' V ⊙ₗ c ⊙ₗ m ⟶ T},
      (∀ i, inj X X' V i ⊵ₗ (c ⊙ₗ m) ≫ f = inj X X' V i ⊵ₗ (c ⊙ₗ m) ≫ g) → f = g := by
    intro T f g hfg
    have hid : ∑ i, prj X X' V i ⊵ₗ (c ⊙ₗ m) ≫ inj X X' V i ⊵ₗ (c ⊙ₗ m) =
        𝟙 (indObj X X' V ⊙ₗ c ⊙ₗ m) := by
      simp only [← comp_actionHomLeft]
      refine ((actionRight C (c ⊙ₗ m)).map_sum
        (fun i => prj X X' V i ≫ inj X X' V i) Finset.univ).symm.trans ?_
      rw [prj_inj_total]
      exact (actionRight C (c ⊙ₗ m)).map_id _
    rw [← Category.id_comp f, ← Category.id_comp g, ← hid, Preadditive.sum_comp,
      Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, Category.assoc, hfg]
  refine ext fun i => ?_
  rw [← iota_family X' V h i, ← Category.assoc (iota X' V h (X i) (X' i) ⊵ₗ _)
    (inductionApp ν X' _), iota_inductionApp ν hν X' h]
  have hs : (iota X' V h (X i) (X' i) ▷ c) ⊵ₗ m ≫ sigma X' V h c cᘁ ⊵ₗ m =
      pushR V c cᘁ (X' i) (X i) c ⊵ₗ m ≫
        (c ◁ iota X' V h (X i ⊗ c) (cᘁ ⊗ X' i)) ⊵ₗ m := by
    rw [← comp_actionHomLeft, iota_whiskerRight_sigma, braidComp, comp_actionHomLeft]
  rw [actionHomLeft_action]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% hs, whiskerLeft_actionHomLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← actionHomRight_comp, iota_inductionApp ν hν X' h, pushR_inductionComp ν hν,
    Iso.inv_hom_id_assoc]

/-- The morphism of module endofunctors out of the action of the induced central object that
extends a natural transformation out of the action of `V`. -/
noncomputable def inductionToEnd : centerObj k M (induction X' V h) ⟶ Y :=
  ⟨{ app := fun m => inductionApp ν X' m
     naturality := fun _ _ g => inductionApp_naturality ν hν X' g }, fun c m => by
    change ((αₗ (indObj X X' V) c m).inv ≫ ((induction X' V h).2.β c).hom ⊵ₗ m ≫
      (αₗ c (indObj X X' V) m).hom) ≫ c ⊴ₗ inductionApp ν X' m = _
    rw [induction_β_hom X' V h c cᘁ]
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).trans
      (δₗ_inductionApp ν hν X' h c m)⟩

/-- The extension is not zero when the natural transformation is not zero. -/
theorem inductionToEnd_ne_zero (m : M) (hm : ν m ≠ 0) :
    (ModuleEnd.natTrans (inductionToEnd ν hν X' h)).app m ≠ 0 := by
  intro h0
  apply hm
  have h1 := inductionComp_unit ν hν m
  rw [← iota_inductionApp ν hν X' h] at h1
  rw [← h1]
  have h2 : inductionApp ν X' m = 0 := h0
  rw [h2, comp_zero, comp_zero]

end Hom

end TensorCat.GroupTheoretical
