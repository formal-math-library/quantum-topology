/-
Morphisms into the image of an object of a semisimple category, through its simple summands.
-/
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.SplitSimple
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Morphisms through the simple summands of an object

Let `C` be a semisimple locally finite `k`-linear category over an algebraically closed field
`k`, with a simple object `X_l` chosen in each class `l`, and `F : C ⥤ D` a `k`-linear functor.
For objects `Y` of `C` and `W` of `D` every morphism `W ⟶ F Y` is, in a unique way, a sum of
composites `W ⟶ F X_l ⟶ F Y`: composition is a linear bijection

`⨁_l Hom(W, F X_l) ⊗ Hom(X_l, Y) ⟶ Hom(W, F Y)`.

This is the decomposition `Y = ⨁_l Hom(X_l, Y) ⊗ X_l` seen on spaces of morphisms. The map is
not named here: the statements are about any linear map with the given values on the pure
tensors of the summands, so that they apply to whichever construction of it is at hand.

* `TensorCat.leftUnit_comp_associator_hom`, `TensorCat.middleUnit_comp_associator_hom`,
  `TensorCat.rightUnit_comp_associator_hom`: the two bracketings of a morphism into a product
  of three objects one of which comes from the unit object.
* `TensorCat.conj_whiskerRight_comp_associator_hom`, `TensorCat.conj_whiskerLeft`: the two
  bracketings of morphisms transported along isomorphisms of the objects.
* `TensorCat.leftUnitor_inv_comp_whiskerRight_comp_associator_hom_conj`,
  `TensorCat.rightUnitor_inv_comp_whiskerLeft_conj`: the two bracketings of a morphism
  `𝟙 ⟶ S ⊗ S` with the unit constraints, transported along an isomorphism of `S`.
* `TensorCat.apply_eq_finsum_lof`: a linear map on a direct sum is the sum of its values on the
  components.
* `TensorCat.bijective_of_apply_lof_tmul_comp_map`,
  `TensorCat.bijective_of_apply_lof_tmul_map_comp`: the bijection, with the two factors of the
  tensor product in either order.
* `TensorCat.bijective_of_apply_lof_tmul_comp_whiskerLeft`,
  `TensorCat.bijective_of_apply_lof_tmul_comp_whiskerRight`: the cases `F = Z ⊗ -` and
  `F = - ⊗ Z` of a monoidal category, which decompose the morphisms into a product of three
  objects bracketed on the right and on the left.
* `TensorCat.apply_eq_smul_tmul_of_apply_eq`, `TensorCat.smul_tmul_ne_tmul`,
  `TensorCat.unit_comp_whiskerLeft_unit_ne_zero`: the component of an element whose sum of
  composites is a multiple of one composite, and a composite that is not zero.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple TensorProduct DirectSum

universe w v u v' u'

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [IsLocallyFinite k C]

section Unit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The two bracketings of a morphism into a product whose first factor comes from the unit
object: the associator turns `g ≫ ((λ⁻¹ ≫ e ▷ X₂) ▷ X₃)` into `(λ⁻¹ ≫ e ▷ X₄) ≫ (O ◁ g)`. -/
theorem leftUnit_comp_associator_hom {O X₂ X₃ X₄ : C} (e : 𝟙_ C ⟶ O) (g : X₄ ⟶ X₂ ⊗ X₃) :
    g ≫ ((λ_ X₂).inv ≫ e ▷ X₂) ▷ X₃ ≫ (α_ O X₂ X₃).hom = ((λ_ X₄).inv ≫ e ▷ X₄) ≫ O ◁ g := by
  rw [comp_whiskerRight, Category.assoc, associator_naturality_left, ← Category.assoc _ _ (e ▷ _),
    ← leftUnitor_tensor_inv, Category.assoc, ← whisker_exchange, ← Category.assoc,
    ← Category.assoc, leftUnitor_inv_naturality]

/-- The two bracketings of a morphism into a product whose last factor comes from the unit
object: the associator turns `(ρ⁻¹ ≫ J ◁ e) ≫ (f ▷ O)` into `f ≫ (X₁ ◁ (ρ⁻¹ ≫ X₂ ◁ e))`. -/
theorem rightUnit_comp_associator_hom {O X₁ X₂ J : C} (e : 𝟙_ C ⟶ O) (f : J ⟶ X₁ ⊗ X₂) :
    ((ρ_ J).inv ≫ J ◁ e) ≫ f ▷ O ≫ (α_ X₁ X₂ O).hom = f ≫ X₁ ◁ ((ρ_ X₂).inv ≫ X₂ ◁ e) := by
  rw [Category.assoc, whisker_exchange_assoc, associator_naturality_right,
    ← rightUnitor_inv_naturality_assoc, rightUnitor_tensor_inv, Category.assoc,
    Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp]

/-- The two bracketings of a morphism into a product whose middle factor comes from the unit
object: the associator turns `g ≫ ((ρ⁻¹ ≫ X₁ ◁ e) ▷ X₃)` into `g ≫ (X₁ ◁ (λ⁻¹ ≫ e ▷ X₃))`. -/
theorem middleUnit_comp_associator_hom {O X₁ X₃ X₄ : C} (e : 𝟙_ C ⟶ O) (g : X₄ ⟶ X₁ ⊗ X₃) :
    g ≫ ((ρ_ X₁).inv ≫ X₁ ◁ e) ▷ X₃ ≫ (α_ X₁ O X₃).hom = g ≫ X₁ ◁ ((λ_ X₃).inv ≫ e ▷ X₃) := by
  rw [comp_whiskerRight, Category.assoc, associator_naturality_middle, ← Category.assoc (_ ▷ _),
    MonoidalCategory.whiskerLeft_comp]
  congr 2
  monoidal

/-- The first bracketing of two morphisms transported along isomorphisms of the five objects:
the associator of the transported objects is the transported associator. -/
theorem conj_whiskerRight_comp_associator_hom {X₁ X₂ X₃ X₁₂ D₁ D₂ D₃ D₁₂ : C} (e₁ : X₁ ≅ D₁)
    (e₂ : X₂ ≅ D₂) (e₃ : X₃ ≅ D₃) (e₁₂ : X₁₂ ≅ D₁₂) (F : D₁₂ ⟶ D₁ ⊗ D₂) :
    (e₁₂.inv ⊗ₘ e₃.inv) ≫ (e₁₂.hom ≫ F ≫ (e₁.inv ⊗ₘ e₂.inv)) ▷ X₃ ≫ (α_ X₁ X₂ X₃).hom =
      F ▷ D₃ ≫ (α_ D₁ D₂ D₃).hom ≫ (e₁.inv ⊗ₘ (e₂.inv ⊗ₘ e₃.inv)) := by
  rw [← associator_naturality, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id_assoc, Category.comp_id, Category.id_comp]

/-- The second bracketing of two morphisms transported along isomorphisms of the five
objects. -/
theorem conj_whiskerLeft {X₁ X₂ X₃ X₂₃ D₁ D₂ D₃ D₂₃ : C} (e₁ : X₁ ≅ D₁) (e₂ : X₂ ≅ D₂)
    (e₃ : X₃ ≅ D₃) (e₂₃ : X₂₃ ≅ D₂₃) (B : D₂₃ ⟶ D₂ ⊗ D₃) :
    (e₁.inv ⊗ₘ e₂₃.inv) ≫ X₁ ◁ (e₂₃.hom ≫ B ≫ (e₂.inv ⊗ₘ e₃.inv)) =
      D₁ ◁ B ≫ (e₁.inv ⊗ₘ (e₂.inv ⊗ₘ e₃.inv)) := by
  rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    Iso.inv_hom_id_assoc, Category.comp_id, Category.id_comp]

/-- The first bracketing of a morphism `F : 𝟙 ⟶ S ⊗ S` with the left unit constraint,
transported along an isomorphism `ε : S ≅ D`. -/
theorem leftUnitor_inv_comp_whiskerRight_comp_associator_hom_conj {S D : C} (ε : S ≅ D)
    (F : 𝟙_ C ⟶ S ⊗ S) :
    ((λ_ S).inv ≫ F ▷ S ≫ (α_ S S S).hom) ≫ (ε.hom ⊗ₘ (ε.hom ⊗ₘ ε.hom)) =
      ε.hom ≫ (λ_ D).inv ≫ (F ≫ (ε.hom ⊗ₘ ε.hom)) ▷ D ≫ (α_ D D D).hom := by
  rw [Category.assoc, Category.assoc, ← associator_naturality, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, leftUnitor_inv_naturality_assoc,
    ← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    Category.comp_id]

/-- The second bracketing of a morphism `F : 𝟙 ⟶ S ⊗ S` with the right unit constraint,
transported along an isomorphism `ε : S ≅ D`. -/
theorem rightUnitor_inv_comp_whiskerLeft_conj {S D : C} (ε : S ≅ D) (F : 𝟙_ C ⟶ S ⊗ S) :
    ((ρ_ S).inv ≫ S ◁ F) ≫ (ε.hom ⊗ₘ (ε.hom ⊗ₘ ε.hom)) =
      ε.hom ≫ (ρ_ D).inv ≫ D ◁ (F ≫ (ε.hom ⊗ₘ ε.hom)) := by
  rw [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
    rightUnitor_inv_naturality_assoc, ← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom,
    Category.id_comp, Category.comp_id]

end Unit

section DirectSum

/-- A linear map on a direct sum is the sum of its values on the components of an element. -/
theorem apply_eq_finsum_lof {R : Type*} [Semiring R] {ι : Type*} [DecidableEq ι] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] {N : Type*} [AddCommMonoid N] [Module R N]
    (T : (⨁ i, M i) →ₗ[R] N) (x : ⨁ i, M i) :
    T x = ∑ᶠ i, T (DirectSum.lof R ι M i (x i)) := by
  classical
  rw [finsum_eq_sum_of_support_subset (s := DFinsupp.support x)]
  · conv_lhs => rw [← DirectSum.sum_support_of x]
    rw [map_sum]
    rfl
  · intro i hi
    rw [Function.mem_support] at hi
    rw [Finset.mem_coe, DFinsupp.mem_support_toFun]
    intro h0
    apply hi
    rw [h0, map_zero, map_zero]

end DirectSum

section Functor

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] (F : C ⥤ D) [F.Additive]
  [F.Linear k] [DecidableEq (SimpleClass C)]

/-- A morphism `u` between two chosen simple objects moves across the tensor product of the
summands: it is a scalar if the two classes agree, and zero otherwise. -/
theorem lof_comp_map_tmul (W : D) (Y : C) (l m : SimpleClass C) (a : W ⟶ F.obj l.out)
    (u : l.out ⟶ m.out) (b : m.out ⟶ Y) :
    DirectSum.lof k (SimpleClass C) (fun l => (W ⟶ F.obj l.out) ⊗[k] (l.out ⟶ Y)) m
        ((a ≫ F.map u) ⊗ₜ[k] b) =
      DirectSum.lof k (SimpleClass C) (fun l => (W ⟶ F.obj l.out) ⊗[k] (l.out ⟶ Y)) l
        (a ⊗ₜ[k] (u ≫ b)) := by
  obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  by_cases h : l = m
  · subst h
    obtain ⟨c, rfl⟩ := exists_eq_smul_id_of_surjective_algebraMap
      (IsLocallyFinite.bijective_algebraMap_end k l.out).2 u
    rw [F.map_smul, F.map_id, Linear.comp_smul, Category.comp_id, Linear.smul_comp,
      Category.id_comp, TensorProduct.smul_tmul]
  · have hu : u = 0 := (SimpleClass.homOrthogonal_out h).elim u 0
    rw [hu, F.map_zero, Limits.comp_zero, Limits.zero_comp, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, map_zero, map_zero]

variable [IsSemisimple C]

/-- Every morphism `W ⟶ F Y` is in a unique way a sum of composites `W ⟶ F X_l ⟶ F Y` through
the chosen simple objects: a linear map on `⨁_l Hom(W, F X_l) ⊗ Hom(X_l, Y)` that sends
`a ⊗ b` to `a ≫ F b` is bijective. -/
theorem bijective_of_apply_lof_tmul_comp_map (W : D) (Y : C)
    (R : (⨁ l : SimpleClass C, (W ⟶ F.obj l.out) ⊗[k] (l.out ⟶ Y)) →ₗ[k] (W ⟶ F.obj Y))
    (hR : ∀ l a b, R (DirectSum.lof k (SimpleClass C)
      (fun l => (W ⟶ F.obj l.out) ⊗[k] (l.out ⟶ Y)) l (a ⊗ₜ[k] b)) = a ≫ F.map b) :
    Function.Bijective R := by
  obtain ⟨E⟩ := nonempty_decomposition_out k Y
  let S : (W ⟶ F.obj Y) →ₗ[k] ⨁ l : SimpleClass C, (W ⟶ F.obj l.out) ⊗[k] (l.out ⟶ Y) :=
    ∑ t : Fin E.n, DirectSum.lof k (SimpleClass C)
        (fun l => (W ⟶ F.obj l.out) ⊗[k] (l.out ⟶ Y)) (E.idx t) ∘ₗ
      (TensorProduct.mk k (W ⟶ F.obj (E.idx t).out) ((E.idx t).out ⟶ Y)).flip (E.ι t) ∘ₗ
        Linear.rightComp k W (F.map (E.π t))
  have hS : ∀ h : W ⟶ F.obj Y, S h = ∑ t : Fin E.n, DirectSum.lof k (SimpleClass C)
      (fun l => (W ⟶ F.obj l.out) ⊗[k] (l.out ⟶ Y)) (E.idx t)
        ((h ≫ F.map (E.π t)) ⊗ₜ[k] E.ι t) := fun h => by
    simp only [S, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      TensorProduct.mk_apply, Linear.rightComp_apply]
  have hRS : ∀ h : W ⟶ F.obj Y, R (S h) = h := fun h => by
    rw [hS, map_sum]
    simp only [hR, Category.assoc, ← F.map_comp]
    rw [← Preadditive.comp_sum, ← F.map_sum, E.total, F.map_id, Category.comp_id]
  have hSR : S ∘ₗ R = LinearMap.id := by
    refine DirectSum.linearMap_ext k fun l => TensorProduct.ext' fun a b => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hR, hS, LinearMap.comp_apply,
      LinearMap.id_apply]
    calc ∑ t : Fin E.n, DirectSum.lof k (SimpleClass C)
          (fun l => (W ⟶ F.obj l.out) ⊗[k] (l.out ⟶ Y)) (E.idx t)
            (((a ≫ F.map b) ≫ F.map (E.π t)) ⊗ₜ[k] E.ι t)
        = ∑ t : Fin E.n, DirectSum.lof k (SimpleClass C)
          (fun l => (W ⟶ F.obj l.out) ⊗[k] (l.out ⟶ Y)) l
            (a ⊗ₜ[k] ((b ≫ E.π t) ≫ E.ι t)) :=
          Finset.sum_congr rfl fun t _ => by
            rw [Category.assoc, ← F.map_comp, lof_comp_map_tmul]
      _ = DirectSum.lof k (SimpleClass C)
          (fun l => (W ⟶ F.obj l.out) ⊗[k] (l.out ⟶ Y)) l (a ⊗ₜ[k] b) := by
          rw [← map_sum, ← TensorProduct.tmul_sum]
          simp only [Category.assoc]
          rw [← Preadditive.comp_sum, E.total, Category.comp_id]
  refine ⟨fun x y hxy => ?_, fun h => ⟨S h, hRS h⟩⟩
  have h2 := congrArg S hxy
  rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, hSR] at h2

/-- The statement `TensorCat.bijective_of_apply_lof_tmul_comp_map` with the two factors of the
tensor products exchanged: a linear map on `⨁_j Hom(X_j, Y) ⊗ Hom(W, F X_j)` that sends `f ⊗ g`
to `g ≫ F f` is bijective. -/
theorem bijective_of_apply_lof_tmul_map_comp (W : D) (Y : C)
    (R : (⨁ j : SimpleClass C, (j.out ⟶ Y) ⊗[k] (W ⟶ F.obj j.out)) →ₗ[k] (W ⟶ F.obj Y))
    (hR : ∀ j f g, R (DirectSum.lof k (SimpleClass C)
      (fun j => (j.out ⟶ Y) ⊗[k] (W ⟶ F.obj j.out)) j (f ⊗ₜ[k] g)) = g ≫ F.map f) :
    Function.Bijective R := by
  let T : (⨁ l : SimpleClass C, (W ⟶ F.obj l.out) ⊗[k] (l.out ⟶ Y)) →ₗ[k]
      ⨁ j : SimpleClass C, (j.out ⟶ Y) ⊗[k] (W ⟶ F.obj j.out) :=
    DirectSum.toModule k (SimpleClass C) _ fun l =>
      DirectSum.lof k (SimpleClass C) (fun j => (j.out ⟶ Y) ⊗[k] (W ⟶ F.obj j.out)) l ∘ₗ
        (TensorProduct.comm k (W ⟶ F.obj l.out) (l.out ⟶ Y)).toLinearMap
  let T' : (⨁ j : SimpleClass C, (j.out ⟶ Y) ⊗[k] (W ⟶ F.obj j.out)) →ₗ[k]
      ⨁ l : SimpleClass C, (W ⟶ F.obj l.out) ⊗[k] (l.out ⟶ Y) :=
    DirectSum.toModule k (SimpleClass C) _ fun l =>
      DirectSum.lof k (SimpleClass C) (fun l => (W ⟶ F.obj l.out) ⊗[k] (l.out ⟶ Y)) l ∘ₗ
        (TensorProduct.comm k (l.out ⟶ Y) (W ⟶ F.obj l.out)).toLinearMap
  have hTT' : T ∘ₗ T' = LinearMap.id := by
    refine DirectSum.linearMap_ext k fun l => TensorProduct.ext' fun a b => ?_
    simp only [T, T', LinearMap.comp_apply, DirectSum.toModule_lof, LinearEquiv.coe_coe,
      TensorProduct.comm_tmul, LinearMap.id_apply]
  have hT : ∀ l a b, (R ∘ₗ T) (DirectSum.lof k (SimpleClass C)
      (fun l => (W ⟶ F.obj l.out) ⊗[k] (l.out ⟶ Y)) l (a ⊗ₜ[k] b)) = a ≫ F.map b := by
    intro l a b
    simp only [T, LinearMap.comp_apply, DirectSum.toModule_lof, LinearEquiv.coe_coe,
      TensorProduct.comm_tmul, hR]
  have hRT := bijective_of_apply_lof_tmul_comp_map F W Y (R ∘ₗ T) hT
  refine ⟨fun x y hxy => ?_, fun h => ?_⟩
  · have hx : ∀ z, T (T' z) = z := fun z => by rw [← LinearMap.comp_apply, hTT']; rfl
    have h2 : (R ∘ₗ T) (T' x) = (R ∘ₗ T) (T' y) := by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hx, hx, hxy]
    have h3 := congrArg T (hRT.1 h2)
    rwa [hx, hx] at h3
  · obtain ⟨z, hz⟩ := hRT.2 h
    exact ⟨T z, hz⟩

end Functor

section Monoidal

variable [IsSemisimple C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [DecidableEq (SimpleClass C)]

/-- Every morphism `W ⟶ Z ⊗ Y` is in a unique way a sum of composites
`W ⟶ Z ⊗ X_l ⟶ Z ⊗ Y` through the chosen simple objects: a linear map on
`⨁_l Hom(W, Z ⊗ X_l) ⊗ Hom(X_l, Y)` that sends `a ⊗ b` to `a ≫ (Z ◁ b)` is bijective. -/
theorem bijective_of_apply_lof_tmul_comp_whiskerLeft (W Z Y : C)
    (R : (⨁ l : SimpleClass C, (W ⟶ Z ⊗ l.out) ⊗[k] (l.out ⟶ Y)) →ₗ[k] (W ⟶ Z ⊗ Y))
    (hR : ∀ l a b, R (DirectSum.lof k (SimpleClass C)
      (fun l => (W ⟶ Z ⊗ l.out) ⊗[k] (l.out ⟶ Y)) l (a ⊗ₜ[k] b)) = a ≫ Z ◁ b) :
    Function.Bijective R :=
  bijective_of_apply_lof_tmul_comp_map (tensorLeft Z) W Y R hR

/-- Every morphism `W ⟶ Y ⊗ Z` is in a unique way a sum of composites
`W ⟶ X_j ⊗ Z ⟶ Y ⊗ Z` through the chosen simple objects: a linear map on
`⨁_j Hom(X_j, Y) ⊗ Hom(W, X_j ⊗ Z)` that sends `f ⊗ g` to `g ≫ (f ▷ Z)` is bijective. -/
theorem bijective_of_apply_lof_tmul_comp_whiskerRight (W Y Z : C)
    (R : (⨁ j : SimpleClass C, (j.out ⟶ Y) ⊗[k] (W ⟶ j.out ⊗ Z)) →ₗ[k] (W ⟶ Y ⊗ Z))
    (hR : ∀ j f g, R (DirectSum.lof k (SimpleClass C)
      (fun j => (j.out ⟶ Y) ⊗[k] (W ⟶ j.out ⊗ Z)) j (f ⊗ₜ[k] g)) = g ≫ f ▷ Z) :
    Function.Bijective R :=
  bijective_of_apply_lof_tmul_map_comp (tensorRight Z) W Y R hR

/-- An element `y` of `⨁_l Hom(W, Z ⊗ X_l) ⊗ Hom(X_l, Y)` whose sum of composites is a multiple
`c • a ≫ (Z ◁ b)` of one composite through `X_l` has the component `c • a ⊗ b` at `l`. -/
theorem apply_eq_smul_tmul_of_apply_eq (W Z Y : C)
    (R : (⨁ l : SimpleClass C, (W ⟶ Z ⊗ l.out) ⊗[k] (l.out ⟶ Y)) →ₗ[k] (W ⟶ Z ⊗ Y))
    (hR : ∀ l a b, R (DirectSum.lof k (SimpleClass C)
      (fun l => (W ⟶ Z ⊗ l.out) ⊗[k] (l.out ⟶ Y)) l (a ⊗ₜ[k] b)) = a ≫ Z ◁ b)
    (y : ⨁ l : SimpleClass C, (W ⟶ Z ⊗ l.out) ⊗[k] (l.out ⟶ Y)) (l : SimpleClass C)
    (a : W ⟶ Z ⊗ l.out) (b : l.out ⟶ Y) (c : k) (hy : R y = c • a ≫ Z ◁ b) :
    y l = c • a ⊗ₜ[k] b := by
  have h1 : y = c • DirectSum.lof k (SimpleClass C)
      (fun l => (W ⟶ Z ⊗ l.out) ⊗[k] (l.out ⟶ Y)) l (a ⊗ₜ[k] b) := by
    apply (bijective_of_apply_lof_tmul_comp_whiskerLeft W Z Y R hR).1
    rw [hy, map_smul, hR]
  rw [h1]
  exact congrArg (c • ·) (DirectSum.lof_apply
    (M := fun l : SimpleClass C => (W ⟶ Z ⊗ l.out) ⊗[k] (l.out ⟶ Y)) k l (a ⊗ₜ[k] b))

omit [IsAlgClosed k] [IsLocallyFinite k C] [IsSemisimple C] [MonoidalPreadditive C]
  [MonoidalLinear k C] in
/-- If the composite `a ≫ (Z ◁ b)` is not zero, then the tensor `a ⊗ b` is not equal to a
multiple of itself by a scalar other than `1`. -/
theorem smul_tmul_ne_tmul (W Z Y : C)
    (R : (⨁ l : SimpleClass C, (W ⟶ Z ⊗ l.out) ⊗[k] (l.out ⟶ Y)) →ₗ[k] (W ⟶ Z ⊗ Y))
    (hR : ∀ l a b, R (DirectSum.lof k (SimpleClass C)
      (fun l => (W ⟶ Z ⊗ l.out) ⊗[k] (l.out ⟶ Y)) l (a ⊗ₜ[k] b)) = a ≫ Z ◁ b)
    (l : SimpleClass C) (a : W ⟶ Z ⊗ l.out) (b : l.out ⟶ Y) (c : k) (hc : c ≠ 1)
    (hab : a ≫ Z ◁ b ≠ 0) : c • a ⊗ₜ[k] b ≠ a ⊗ₜ[k] b := by
  intro h
  have h1 : (c - 1) • a ⊗ₜ[k] b = 0 := by rw [sub_smul, one_smul, h, sub_self]
  have h2 : a ⊗ₜ[k] b = 0 := (smul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hc)
  apply hab
  rw [← hR l a b, h2, map_zero, map_zero]

omit [IsAlgClosed k] [Linear k C] [IsLocallyFinite k C] [IsSemisimple C] [MonoidalPreadditive C]
  [DecidableEq (SimpleClass C)] in
/-- For a simple object `O` isomorphic to the unit object, the composite of the morphism
`u = λ⁻¹ ≫ (e ▷ O) : O ⟶ O ⊗ O` with `O ◁ u` is not zero. -/
theorem unit_comp_whiskerLeft_unit_ne_zero {O : C} [Simple O] (e : 𝟙_ C ≅ O) :
    ((λ_ O).inv ≫ e.hom ▷ O) ≫ O ◁ ((λ_ O).inv ≫ e.hom ▷ O) ≠ 0 := by
  intro h
  have hiso : IsIso (((λ_ O).inv ≫ e.hom ▷ O) ≫ O ◁ ((λ_ O).inv ≫ e.hom ▷ O)) := inferInstance
  rw [h] at hiso
  exact id_nonzero O (by rw [← IsIso.hom_inv_id (0 : O ⟶ O ⊗ (O ⊗ O)), Limits.zero_comp])

end Monoidal

end TensorCat
