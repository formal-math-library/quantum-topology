/-
The Deligne tensor product of two finite tensor categories over a perfect field is rigid, so
that two finite tensor categories over a perfect field have a product.
-/
import Canon.Lemmas.CategoryTheory.CokernelDual
import Canon.Lemmas.CategoryTheory.TensorFlat
import Canon.Lemmas.TensorCat.ActionExact
import Canon.Lemmas.TensorCat.Dual.DeligneSimpleRetract
import Canon.Lemmas.TensorCat.Dual.ProductExistence
import Canon.Lemmas.TensorCat.RigidBilinear

/-!
# Rigidity of the Deligne tensor product over a perfect field

Let `C` and `D` be rigid monoidal finite linear abelian categories over a perfect field `k`,
and let `P` be a Deligne tensor product of them with a monoidal structure, right exact and
linear in each variable, for which the universal functor `T : (c, d) ↦ c ⊠ d` is monoidal.
Then `P` is rigid (Deligne, *Catégories tannakiennes*, 5.17). The objects `c ⊠ d` have the
duals `cᘁ ⊠ dᘁ` and `ᘁc ⊠ ᘁd`, so tensoring with them on either side is exact; the projective
objects and, the field being perfect, the simple objects of `P` are retracts of such objects;
hence the tensor product of `P` is exact in each variable, and an object of `P`, being the
cokernel of a morphism between two objects `c ⊠ d`, has duals: the kernels of the duals of
that morphism.

* `CategoryTheory.preservesMonomorphisms_tensorLeft_of_retract`,
  `CategoryTheory.preservesMonomorphisms_tensorRight_of_retract`: tensoring with a retract of
  `Z` preserves monomorphisms if tensoring with `Z` does.
* `TensorCat.IsDeligneTensorProduct.exists_isColimit_cokernelCofork`: every object of a Deligne
  tensor product is the cokernel of a morphism between two objects `T (c, d)`.
* `TensorCat.IsDeligneTensorProduct.nonempty_rigidCategory`: the Deligne tensor product of two
  rigid monoidal finite linear abelian categories over a perfect field is rigid.
* `TensorCat.FinTensorCat.exists_product`: two finite tensor categories over a perfect field
  have a product.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace CategoryTheory

variable {P : Type u} [Category.{v} P] [MonoidalCategory P]

/-- Tensoring on the left with a retract of an object `Z` preserves monomorphisms as soon as
tensoring on the left with `Z` does. -/
theorem preservesMonomorphisms_tensorLeft_of_retract {X Z : P} (i : X ⟶ Z) (r : Z ⟶ X)
    (hir : i ≫ r = 𝟙 X) (hZ : (tensorLeft Z).PreservesMonomorphisms) :
    (tensorLeft X).PreservesMonomorphisms where
  preserves {a b} f hf := by
    have hm : Mono (Z ◁ f) := (tensorLeft Z).map_mono f
    refine ⟨fun {W} g h hgh => ?_⟩
    have hgh' : g ≫ X ◁ f = h ≫ X ◁ f := hgh
    have h1 : g ≫ i ▷ a = h ≫ i ▷ a := by
      rw [← cancel_mono (Z ◁ f), Category.assoc, Category.assoc, ← whisker_exchange,
        reassoc_of% hgh']
    have h2 : i ▷ a ≫ r ▷ a = 𝟙 (X ⊗ a) := by
      rw [← comp_whiskerRight, hir, id_whiskerRight]
    calc g = (g ≫ i ▷ a) ≫ r ▷ a := by rw [Category.assoc, h2]; exact (Category.comp_id g).symm
      _ = (h ≫ i ▷ a) ≫ r ▷ a := by rw [h1]
      _ = h := by rw [Category.assoc, h2]; exact Category.comp_id h

/-- Tensoring on the right with a retract of an object `Z` preserves monomorphisms as soon
as tensoring on the right with `Z` does. -/
theorem preservesMonomorphisms_tensorRight_of_retract {X Z : P} (i : X ⟶ Z) (r : Z ⟶ X)
    (hir : i ≫ r = 𝟙 X) (hZ : (tensorRight Z).PreservesMonomorphisms) :
    (tensorRight X).PreservesMonomorphisms where
  preserves {a b} f hf := by
    have hm : Mono (f ▷ Z) := (tensorRight Z).map_mono f
    refine ⟨fun {W} g h hgh => ?_⟩
    have hgh' : g ≫ f ▷ X = h ≫ f ▷ X := hgh
    have h1 : g ≫ a ◁ i = h ≫ a ◁ i := by
      rw [← cancel_mono (f ▷ Z), Category.assoc, Category.assoc, whisker_exchange,
        reassoc_of% hgh']
    have h2 : a ◁ i ≫ a ◁ r = 𝟙 (a ⊗ X) := by
      rw [← MonoidalCategory.whiskerLeft_comp, hir, MonoidalCategory.whiskerLeft_id]
    calc g = (g ≫ a ◁ i) ≫ a ◁ r := by rw [Category.assoc, h2]; exact (Category.comp_id g).symm
      _ = (h ≫ a ◁ i) ≫ a ◁ r := by rw [h1]
      _ = h := by rw [Category.assoc, h2]; exact Category.comp_id h

end CategoryTheory

namespace TensorCat

variable {k : Type w} [Field k]

section Cokernel

variable {C : Type (w + 1)} [Category.{w} C] [Preadditive C] [Linear k C] [IsFiniteAbelian k C]
variable {D : Type (w + 1)} [Category.{w} D] [Preadditive D] [Linear k D] [IsFiniteAbelian k D]
variable {P : Type (w + 1)} [Category.{w} P] [Abelian P] [Linear k P]
variable {T : C ⥤ D ⥤ P}

/-- In a Deligne tensor product of finite linear abelian categories, every object is the
cokernel of a morphism between two objects `T (c, d)`: an object `T (c₀, d₀)` maps onto it, and
an object `T (c₁, d₁)` maps onto the kernel. -/
theorem IsDeligneTensorProduct.exists_isColimit_cokernelCofork
    (hT : IsDeligneTensorProduct k T) (X : P) :
    ∃ (c₁ : C) (d₁ : D) (c₀ : C) (d₀ : D) (f : (T.obj c₁).obj d₁ ⟶ (T.obj c₀).obj d₀)
      (π : (T.obj c₀).obj d₀ ⟶ X) (w : f ≫ π = 0),
      Nonempty (IsColimit (CokernelCofork.ofπ π w)) := by
  obtain ⟨c₀, d₀, π, hπ⟩ := hT.exists_epi X
  obtain ⟨c₁, d₁, ρ, hρ⟩ := hT.exists_epi (kernel π)
  have h := Abelian.epiIsCokernelOfKernel (KernelFork.ofι (kernel.ι π) (kernel.condition π))
    (kernelIsKernel π)
  exact ⟨c₁, d₁, c₀, d₀, ρ ≫ kernel.ι π, π, by rw [Category.assoc, kernel.condition, comp_zero],
    ⟨isCokernelEpiComp h ρ rfl⟩⟩

end Cokernel

section Rigid

variable {C : Type (w + 1)} [Category.{w} C] [Preadditive C] [Linear k C] [IsFiniteAbelian k C]
  [MonoidalCategory C]
variable {D : Type (w + 1)} [Category.{w} D] [Preadditive D] [Linear k D] [IsFiniteAbelian k D]
  [MonoidalCategory D]
variable {P : Type (w + 1)} [Category.{w} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
variable {T : C ⥤ D ⥤ P}

/-- Over a perfect field, a Deligne tensor product of two rigid monoidal finite linear abelian
categories, with a monoidal structure that is right exact and linear in each variable and for
which the universal functor is monoidal, is rigid (Deligne, *Catégories tannakiennes*, 5.17).
The objects `c ⊠ d` have both duals; projective and simple objects are retracts of such
objects, so that the tensor product is exact in each variable; and every object is the
cokernel of a morphism between two objects `c ⊠ d`, whose duals give its duals. -/
theorem IsDeligneTensorProduct.nonempty_rigidCategory [PerfectField k]
    (hT : IsDeligneTensorProduct k T) [(Functor.uncurry.obj T).Monoidal]
    (hP : IsRightExactBilinear k (curriedTensor P))
    (hC : Nonempty (RigidCategory C)) (hD : Nonempty (RigidCategory D)) :
    Nonempty (RigidCategory P) := by
  have hfin : IsFiniteAbelian k P := hT.isFiniteAbelian
  have hMP : MonoidalPreadditive P := monoidalPreadditive_of_isRightExactBilinear k P hP
  obtain ⟨a, ha⟩ := hT.abelian
  subst ha
  obtain ⟨_⟩ := hC
  obtain ⟨_⟩ := hD
  have hEP : EnoughProjectives P := hfin.enoughProjectives
  have hl : ∀ p : P, PreservesFiniteColimits (tensorLeft p) := fun p => (hP.1 p).2.2
  have hr : ∀ p : P, PreservesFiniteColimits (tensorRight p) := fun p => (hP.2 p).2.2
  -- the objects `T (c, d)` have both duals
  have hrd₀ : ∀ (c : C) (d : D), Nonempty (HasRightDual ((T.obj c).obj d)) := fun c d => by
    obtain ⟨e⟩ := nonempty_exactPairing_prod c (cᘁ) d (dᘁ)
    exact ⟨{  rightDual := (Functor.uncurry.obj T).obj ((cᘁ : C), (dᘁ : D))
              exact := Functor.Monoidal.mapExactPairing (Functor.uncurry.obj T) (c, d)
                ((cᘁ : C), (dᘁ : D)) }⟩
  have hld₀ : ∀ (c : C) (d : D), Nonempty (HasLeftDual ((T.obj c).obj d)) := fun c d => by
    obtain ⟨e⟩ := nonempty_exactPairing_prod (ᘁc) c (ᘁd) d
    exact ⟨{  leftDual := (Functor.uncurry.obj T).obj ((ᘁc : C), (ᘁd : D))
              exact := Functor.Monoidal.mapExactPairing (Functor.uncurry.obj T)
                ((ᘁc : C), (ᘁd : D)) (c, d) }⟩
  -- retracts of the objects `T (c, d)` are flat on both sides
  have hflat₀ : ∀ p : P,
      (∃ (c : C) (d : D) (s : p ⟶ (T.obj c).obj d) (r : (T.obj c).obj d ⟶ p), s ≫ r = 𝟙 p) →
        (tensorLeft p).PreservesMonomorphisms ∧ (tensorRight p).PreservesMonomorphisms := by
    rintro p ⟨c, d, s, r, hsr⟩
    obtain ⟨_⟩ := hrd₀ c d
    obtain ⟨_⟩ := hld₀ c d
    exact ⟨preservesMonomorphisms_tensorLeft_of_retract s r hsr
        (Functor.preservesMonomorphisms_of_adjunction
          (tensorLeftAdjunction ((T.obj c).obj d) (((T.obj c).obj d)ᘁ))),
      preservesMonomorphisms_tensorRight_of_retract s r hsr
        (Functor.preservesMonomorphisms_of_adjunction
          (tensorRightAdjunction (ᘁ((T.obj c).obj d)) ((T.obj c).obj d)))⟩
  -- every object is flat on both sides, so the tensor product is exact in each variable
  have hflat : ∀ p : P,
      (tensorLeft p).PreservesMonomorphisms ∧ (tensorRight p).PreservesMonomorphisms :=
    preservesMonomorphisms_tensor_of_simple (fun p => hfin.hasFiniteLength p) hl hr
      (fun p hp => by
        obtain ⟨c, d, π, hπ⟩ := hT.exists_epi p
        exact hflat₀ p ⟨c, d, Projective.factorThru (𝟙 p) π, π, Projective.factorThru_comp _ _⟩)
      (fun p hp => hflat₀ p (hT.exists_retract_of_simple p hp))
  have hll : ∀ p : P, PreservesFiniteLimits (tensorLeft p) := fun p => by
    have := (hflat p).1
    have := hl p
    exact preservesFiniteLimits_of_preservesMonomorphisms ⟨_, rfl⟩ ⟨_, rfl⟩ (tensorLeft p)
  have hrl : ∀ p : P, PreservesFiniteLimits (tensorRight p) := fun p => by
    have := (hflat p).2
    have := hr p
    exact preservesFiniteLimits_of_preservesMonomorphisms ⟨_, rfl⟩ ⟨_, rfl⟩ (tensorRight p)
  -- an object is the cokernel of a morphism between two objects `T (c, d)`, which have duals
  have hrd : ∀ X : P, Nonempty (HasRightDual X) := fun X => by
    obtain ⟨c₁, d₁, c₀, d₀, f, π, w, ⟨h⟩⟩ := hT.exists_isColimit_cokernelCofork X
    obtain ⟨_⟩ := hrd₀ c₁ d₁
    obtain ⟨_⟩ := hrd₀ c₀ d₀
    exact HasRightDual.nonempty_of_cokernel hll hl f π w h
  have hld : ∀ X : P, Nonempty (HasLeftDual X) := fun X => by
    obtain ⟨c₁, d₁, c₀, d₀, f, π, w, ⟨h⟩⟩ := hT.exists_isColimit_cokernelCofork X
    obtain ⟨_⟩ := hld₀ c₁ d₁
    obtain ⟨_⟩ := hld₀ c₀ d₀
    exact HasLeftDual.nonempty_of_cokernel hrl hr f π w h
  exact ⟨{ toRightRigidCategory := { rightDual := fun X => (hrd X).some }
           toLeftRigidCategory := { leftDual := fun X => (hld X).some } }⟩

end Rigid

namespace FinTensorCat

/-- Over a perfect field, two finite tensor categories have a product, a finite tensor
category presented as their Deligne tensor product. -/
theorem exists_product [PerfectField k] (C D : FinTensorCat.{w, w, w + 1} k) :
    ∃ E : FinTensorCat.{w, w, w + 1} k, Nonempty (Product C D E) :=
  exists_product_of_rigid C D fun P _ _ _ _ T _ hT hP => by
    have := hT.isFiniteAbelian
    exact hT.nonempty_rigidCategory hP C.rigid D.rigid

end FinTensorCat

end TensorCat
