import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Module.Torsion.Basic

/-!
# The torsion of a presheaf

The sections of a presheaf of modules that a power of `ℓ` annihilates form a presheaf, and so do the
sections modulo these.

## Main definitions

* `WebsterWilliamson.torsionPresheaf`
* `WebsterWilliamson.freePresheaf`

## Main results

* `WebsterWilliamson.injective_nsmul_freePresheaf`
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson

variable {A : Type} [CommRing A] (ℓ : ℕ)

/-- The elements that a power of `ℓ` annihilates. -/
abbrev powerTorsion (A M : Type) [CommRing A] [AddCommGroup M] [Module A M] : Submodule A M :=
  .torsion' A M (Submonoid.powers ℓ)

theorem powerTorsion_le_comap {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module A M]
    [Module A N] (f : M →ₗ[A] N) : powerTorsion ℓ A M ≤ (powerTorsion ℓ A N).comap f :=
  fun x ⟨n, hn⟩ ↦ ⟨n, (map_nsmul f n.1 x).symm.trans ((congrArg f hn).trans (map_zero f))⟩

variable {C : Type*} [Category* C] (M : Cᵒᵖ ⥤ ModuleCat.{0} A)

/-- The sections that a power of `ℓ` annihilates. -/
def torsionPresheaf : Cᵒᵖ ⥤ ModuleCat.{0} A where
  obj X := .of A (powerTorsion ℓ A (M.obj X))
  map f := ModuleCat.ofHom ((M.map f).hom.restrict (powerTorsion_le_comap ℓ _))
  map_id X := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext <|
    ConcreteCategory.congr_hom (M.map_id X) x.1
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext <|
    ConcreteCategory.congr_hom (M.map_comp f g) x.1

/-- The sections modulo those that a power of `ℓ` annihilates. -/
def freePresheaf : Cᵒᵖ ⥤ ModuleCat.{0} A where
  obj X := .of A (M.obj X ⧸ powerTorsion ℓ A (M.obj X))
  map f := ModuleCat.ofHom (Submodule.mapQ _ _ (M.map f).hom (powerTorsion_le_comap ℓ _))
  map_id X := ModuleCat.hom_ext <| Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦
    congrArg (Submodule.Quotient.mk (p := powerTorsion ℓ A (M.obj X)))
      (ConcreteCategory.congr_hom (M.map_id X) x)
  map_comp {_ _ Z} f g := ModuleCat.hom_ext <| Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦
    congrArg (Submodule.Quotient.mk (p := powerTorsion ℓ A (M.obj Z)))
      (ConcreteCategory.congr_hom (M.map_comp f g) x)

/-- The inclusion of the torsion. -/
def torsionPresheafι : torsionPresheaf ℓ M ⟶ M where
  app X := ModuleCat.ofHom (Submodule.subtype _)

/-- The projection to the quotient by the torsion. -/
def freePresheafπ : M ⟶ freePresheaf ℓ M where
  app X := ModuleCat.ofHom (Submodule.mkQ _)

theorem torsionPresheafι_comp : torsionPresheafι ℓ M ≫ freePresheafπ ℓ M = 0 := by
  ext X x
  exact (Submodule.Quotient.mk_eq_zero _).2 x.2

theorem injective_torsionPresheafι (X : Cᵒᵖ) : Function.Injective ((torsionPresheafι ℓ M).app X) :=
  Subtype.val_injective

theorem surjective_freePresheafπ (X : Cᵒᵖ) : Function.Surjective ((freePresheafπ ℓ M).app X) :=
  Submodule.mkQ_surjective _

theorem exists_torsionPresheafι_eq {X : Cᵒᵖ} {x : M.obj X} (hx : (freePresheafπ ℓ M).app X x = 0) :
    ∃ y, (torsionPresheafι ℓ M).app X y = x :=
  ⟨⟨x, (Submodule.Quotient.mk_eq_zero _).1 hx⟩, rfl⟩

theorem injective_nsmul_freePresheaf (X : Cᵒᵖ) :
    Function.Injective fun x : (freePresheaf ℓ M).obj X ↦ ℓ • x := by
  refine (injective_iff_map_eq_zero (nsmulAddMonoidHom (α := (freePresheaf ℓ M).obj X) ℓ)).2
    fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := surjective_freePresheafπ ℓ M X x
  obtain ⟨⟨_, n, rfl⟩, hn⟩ : ℓ • y ∈ powerTorsion ℓ A (M.obj X) :=
    (Submodule.Quotient.mk_eq_zero _).1 ((map_nsmul ((freePresheafπ ℓ M).app X).hom ℓ y).trans hx)
  exact (Submodule.Quotient.mk_eq_zero _).2 ⟨⟨_, n + 1, rfl⟩, by
    change ℓ ^ (n + 1) • y = 0
    rw [pow_succ, mul_smul]
    exact hn⟩

end WebsterWilliamson
