/-
Regularity and finiteness for a category with a retraction generator.
-/
import Canon.TensorCat.ModuleEnd
import Canon.Lemmas.SemisimpleAbelian.Indecomposable
import Canon.Lemmas.TensorCat.MoritaCentre.RetractGenerator

/-!
# Averaging with a retraction generator

Let `R` be a retraction generator of a category `M` with a bilinear action of a category `C`.
A morphism `a : X p ⟶ Y p` between the values of two module endofunctors at the generating
object extends to a morphism of module endofunctors `RetractGenerator.extend R a`, with
components `X m ⟶ X (coord m ⊙ₗ p) ≅ coord m ⊙ₗ X p ⟶ coord m ⊙ₗ Y p ≅ Y (coord m ⊙ₗ p) ⟶ Y m`,
and every morphism of module endofunctors is the extension of its component at `p`.

If morphisms of `C` are regular, so are those of `M` and of the dual category; if `C` has
finite-dimensional morphism spaces, so have both. Hence, for a semisimple finite `C`:

* `RetractGenerator.exists_regular`, `RetractGenerator.finite_hom`;
* `RetractGenerator.isSemisimple`, `RetractGenerator.isFiniteAbelian`: `M` is a finite semisimple
  category, if it has finite biproducts and split idempotents;
* `RetractGenerator.exists_regular_moduleEnd`, `RetractGenerator.finite_hom_moduleEnd`.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

noncomputable section

namespace TensorCat.RetractGenerator

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] (R : RetractGenerator k C M)

/-- A morphism is the retraction of its image under the coordinates. -/
theorem eq_incl_coord_proj {m n : M} (f : m ⟶ n) :
    f = R.incl m ≫ R.coord.map f ⊵ₗ R.p ≫ R.proj n := by
  rw [R.proj_naturality, ← Category.assoc, R.incl_proj, Category.id_comp]

section Linear

variable [ActionLinear k C M]

/-- A morphism between free objects, cut down to a morphism between two objects. -/
def cut (m n : M) : (R.coord.obj m ⟶ R.coord.obj n) →ₗ[k] (m ⟶ n) where
  toFun g := R.incl m ≫ g ⊵ₗ R.p ≫ R.proj n
  map_add' g g' := by
    rw [ActionLinear.add_actionHomLeft (k := k), Preadditive.add_comp, Preadditive.comp_add]
  map_smul' r g := by
    rw [ActionLinear.smul_actionHomLeft, Linear.smul_comp, Linear.comp_smul, RingHom.id_apply]

include R in
/-- Morphism spaces are finite dimensional when those of the acting category are. -/
theorem finite_hom (h : ∀ X Y : C, Module.Finite k (X ⟶ Y)) (m n : M) :
    Module.Finite k (m ⟶ n) :=
  have := h (R.coord.obj m) (R.coord.obj n)
  Module.Finite.of_surjective (R.cut m n) fun f =>
    ⟨R.coord.map f, (R.eq_incl_coord_proj f).symm⟩

include R in
omit [ActionLinear k C M] in
/-- Morphisms are regular when those of the acting category are. -/
theorem exists_regular (h : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f)
    {m n : M} (f : m ⟶ n) : ∃ g : n ⟶ m, f ≫ g ≫ f = f := by
  obtain ⟨g, hg⟩ := h (R.coord.map f)
  refine ⟨R.incl n ≫ g ⊵ₗ R.p ≫ R.proj m, ?_⟩
  rw [Category.assoc, Category.assoc, ← R.proj_naturality f, reassoc_of% R.incl_naturality f,
    ← comp_actionHomLeft_assoc, ← comp_actionHomLeft_assoc, Category.assoc, hg]
  exact (R.eq_incl_coord_proj f).symm

variable [IsFiniteAbelian k C] [IsSemisimple C]

include R in
/-- A finite semisimple category acting gives finitely many objects, its simple objects acted
on the generator, one of which maps nontrivially to any given nonzero object. -/
theorem exists_generators : ∃ (N : ℕ) (G : Fin N → M),
    ∀ A : M, 𝟙 A ≠ 0 → ∃ (j : Fin N) (f : G j ⟶ A), f ≠ 0 := by
  obtain ⟨N, S, -, hall⟩ := IsFiniteAbelian.finite_simples (k := k) (C := C)
  refine ⟨N, fun j => S j ⊙ₗ R.p, fun A hA => ?_⟩
  obtain ⟨n, T, ι, π, hT, hsum⟩ := SemisimpleAbelian.exists_cover_of_forall_bicone
    (fun Z : C => Simple Z) (exists_bicone_simple k) (R.coord.obj A)
  by_contra! hcon
  apply hA
  have h0 : R.proj A = 0 := by
    let L : (R.coord.obj A ⟶ R.coord.obj A) →+ (R.coord.obj A ⊙ₗ R.p ⟶ A) :=
      AddMonoidHom.mk' (fun f => f ⊵ₗ R.p ≫ R.proj A) fun f g => by
        rw [ActionLinear.add_actionHomLeft (k := k), Preadditive.add_comp]
    rw [← Category.id_comp (R.proj A), ← id_actionHomLeft, ← hsum]
    change L _ = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    change (π a ≫ ι a) ⊵ₗ R.p ≫ R.proj A = 0
    obtain ⟨j, ⟨e⟩⟩ := hall (T a) (hT a)
    have h1 := hcon j (e.inv ⊵ₗ R.p ≫ ι a ⊵ₗ R.p ≫ R.proj A)
    have h2 : ι a ⊵ₗ R.p ≫ R.proj A = 0 := by
      rw [← cancel_epi (e.inv ⊵ₗ R.p), h1, comp_zero]
    rw [comp_actionHomLeft, Category.assoc, h2, comp_zero]
  rw [← R.incl_proj, h0, comp_zero]

variable [IsIdempotentComplete M]

include R in
/-- A category with a retraction generator over a finite semisimple category and split
idempotents is semisimple. -/
theorem isSemisimple : IsSemisimple M :=
  SemisimpleAbelian.isSemisimple_of_regular k
    (fun f => R.exists_regular (SemisimpleAbelian.exists_regular_of_isSemisimple k) f)
    fun m => R.finite_hom IsLocallyFinite.finite_hom m m

include R in
/-- A category with a retraction generator over a finite semisimple category, with finite
biproducts and split idempotents, is a finite linear abelian category. -/
theorem isFiniteAbelian [HasFiniteBiproducts M] : IsFiniteAbelian k M := by
  obtain ⟨N, G, hG⟩ := R.exists_generators
  exact SemisimpleAbelian.isFiniteAbelian_of_regular k
    (fun f => R.exists_regular (SemisimpleAbelian.exists_regular_of_isSemisimple k) f)
    (R.finite_hom IsLocallyFinite.finite_hom) G hG

end Linear

section ModuleEnd

variable (X Y : ModuleEnd k C M)

/-- On a free object `d ⊙ₗ p`, the morphism that a morphism `a : X p ⟶ Y p` gives. -/
def freeExtend (a : X.toFunctor.obj R.p ⟶ Y.toFunctor.obj R.p) (d : C) :
    X.toFunctor.obj (d ⊙ₗ R.p) ⟶ Y.toFunctor.obj (d ⊙ₗ R.p) :=
  δₗ X.toFunctor d R.p ≫ d ⊴ₗ a ≫ μₗ Y.toFunctor d R.p

variable (a : X.toFunctor.obj R.p ⟶ Y.toFunctor.obj R.p)

/-- The morphism on free objects is natural in the coefficient object. -/
theorem freeExtend_naturality {d d' : C} (f : d ⟶ d') :
    X.toFunctor.map (f ⊵ₗ R.p) ≫ R.freeExtend X Y a d' =
      R.freeExtend X Y a d ≫ Y.toFunctor.map (f ⊵ₗ R.p) := by
  simp only [freeExtend, Category.assoc]
  rw [δₗ_naturality_left_assoc, ← μₗ_naturality_left, action_exchange_assoc]

/-- The morphism on free objects is compatible with the action. -/
theorem freeExtend_tensor (c d : C) :
    R.freeExtend X Y a (c ⊗ d) ≫ Y.toFunctor.map (αₗ c d R.p).hom =
      X.toFunctor.map (αₗ c d R.p).hom ≫ δₗ X.toFunctor c (d ⊙ₗ R.p) ≫
        c ⊴ₗ R.freeExtend X Y a d ≫ μₗ Y.toFunctor c (d ⊙ₗ R.p) := by
  simp only [freeExtend, Category.assoc]
  rw [μₗ_associativity, tensor_actionHomRight]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [δₗ_associativity_assoc]
  simp only [actionHomRight_comp, Category.assoc]

/-- The component at `m` of the extension of `a`. -/
def extendApp (m : M) : X.toFunctor.obj m ⟶ Y.toFunctor.obj m :=
  X.toFunctor.map (R.incl m) ≫ R.freeExtend X Y a (R.coord.obj m) ≫
    Y.toFunctor.map (R.proj m)

/-- The extension commutes with the module structures. -/
theorem extendApp_action (c : C) (m : M) :
    c ⊴ₗ R.extendApp X Y a m ≫ μₗ Y.toFunctor c m =
      μₗ X.toFunctor c m ≫ R.extendApp X Y a (c ⊙ₗ m) := by
  have h := R.freeExtend_tensor X Y a c (R.coord.obj m)
  rw [← cancel_epi (μₗ X.toFunctor c (R.coord.obj m ⊙ₗ R.p) ≫
    X.toFunctor.map (αₗ c (R.coord.obj m) R.p).inv)] at h
  simp only [Category.assoc, Iso.map_inv_hom_id_assoc, μₗ_comp_δₗ_assoc] at h
  simp only [extendApp, actionHomRight_comp, Category.assoc]
  rw [μₗ_naturality_right, ← reassoc_of% h, μₗ_naturality_right_assoc]
  congr 1
  rw [← R.proj_action c m, ← R.incl_action c m]
  simp only [Functor.map_comp, Category.assoc, Iso.map_hom_inv_id_assoc]
  rw [← reassoc_of% R.freeExtend_naturality X Y a (R.coordIso c m).hom]

/-- A morphism `X p ⟶ Y p` extends to a morphism of module endofunctors. -/
def extend : X ⟶ Y :=
  ⟨{ app := R.extendApp X Y a
     naturality := fun m n f => by
      simp only [extendApp]
      simp only [Category.assoc]
      rw [← X.toFunctor.map_comp_assoc, R.incl_naturality, X.toFunctor.map_comp_assoc,
        reassoc_of% R.freeExtend_naturality X Y a (R.coord.map f), ← Y.toFunctor.map_comp,
        ← Y.toFunctor.map_comp, R.proj_naturality] },
    fun c m => by
      have h := R.extendApp_action X Y a c m
      rw [← cancel_epi (δₗ X.toFunctor c m), δₗ_comp_μₗ_assoc] at h
      change δₗ X.toFunctor c m ≫ c ⊴ₗ R.extendApp X Y a m =
        R.extendApp X Y a (c ⊙ₗ m) ≫ δₗ Y.toFunctor c m
      rw [← h]
      simp⟩

/-- The components of the extension, unfolded. -/
theorem extend_app (m : M) : (ModuleEnd.natTrans (R.extend X Y a)).app m =
    X.toFunctor.map (R.incl m) ≫ δₗ X.toFunctor (R.coord.obj m) R.p ≫
      R.coord.obj m ⊴ₗ a ≫ μₗ Y.toFunctor (R.coord.obj m) R.p ≫
        Y.toFunctor.map (R.proj m) := by
  change R.extendApp X Y a m = _
  simp [extendApp, freeExtend]

variable {X Y}

/-- A morphism of module endofunctors is the extension of its component at the generator. -/
theorem extend_natTrans_app (ν : X ⟶ Y) :
    R.extend X Y ((ModuleEnd.natTrans ν).app R.p) = ν := by
  ext m
  rw [extend_app, ModuleEnd.δₗ_natTrans_assoc, δₗ_comp_μₗ_assoc, (ModuleEnd.natTrans ν).naturality_assoc,
    ← Y.toFunctor.map_comp, R.incl_proj, Y.toFunctor.map_id, Category.comp_id]

variable {Z : ModuleEnd k C M}

/-- Extensions compose with morphisms of module endofunctors on the left. -/
theorem comp_extend (ν : X ⟶ Y) (b : Y.toFunctor.obj R.p ⟶ Z.toFunctor.obj R.p) :
    ν ≫ R.extend Y Z b = R.extend X Z ((ModuleEnd.natTrans ν).app R.p ≫ b) := by
  ext m
  rw [ModuleEnd.natTrans_comp, NatTrans.comp_app, extend_app, extend_app, actionHomRight_comp,
    Category.assoc, ModuleEnd.δₗ_natTrans_assoc, (ModuleEnd.natTrans ν).naturality_assoc]

/-- Extensions compose with morphisms of module endofunctors on the right. -/
theorem extend_comp (ν : Y ⟶ Z) :
    R.extend X Y a ≫ ν = R.extend X Z (a ≫ (ModuleEnd.natTrans ν).app R.p) := by
  ext m
  rw [ModuleEnd.natTrans_comp, NatTrans.comp_app, extend_app, extend_app, actionHomRight_comp]
  simp only [Category.assoc]
  rw [ModuleEnd.natTrans_μₗ_assoc, (ModuleEnd.natTrans ν).naturality]

include R in
/-- A morphism of module endofunctors is determined by its component at the generator. -/
theorem hom_ext_moduleEnd {ν ξ : X ⟶ Y}
    (h : (ModuleEnd.natTrans ν).app R.p = (ModuleEnd.natTrans ξ).app R.p) : ν = ξ := by
  rw [← R.extend_natTrans_app ν, h, R.extend_natTrans_app]

include R in
/-- Morphisms of module endofunctors are regular when those of the category acted on are. -/
theorem exists_regular_moduleEnd (h : ∀ {m n : M} (f : m ⟶ n), ∃ g : n ⟶ m, f ≫ g ≫ f = f)
    (ν : X ⟶ Y) : ∃ ξ : Y ⟶ X, ν ≫ ξ ≫ ν = ν := by
  obtain ⟨b, hb⟩ := h ((ModuleEnd.natTrans ν).app R.p)
  refine ⟨R.extend Y X b, ?_⟩
  rw [extend_comp, comp_extend, hb, extend_natTrans_app]

variable [ActionLinear k C M]

variable (X Y) in
include R in
/-- Morphism spaces of module endofunctors are finite dimensional when those of the category
acted on are. -/
theorem finite_hom_moduleEnd (h : ∀ m n : M, Module.Finite k (m ⟶ n)) :
    Module.Finite k (X ⟶ Y) :=
  have := h (X.toFunctor.obj R.p) (Y.toFunctor.obj R.p)
  FiniteDimensional.of_injective
    ({ toFun := fun ν => (ModuleEnd.natTrans ν).app R.p
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } :
      (X ⟶ Y) →ₗ[k] (X.toFunctor.obj R.p ⟶ Y.toFunctor.obj R.p))
    fun _ _ h => R.hom_ext_moduleEnd h

end ModuleEnd

end TensorCat.RetractGenerator
