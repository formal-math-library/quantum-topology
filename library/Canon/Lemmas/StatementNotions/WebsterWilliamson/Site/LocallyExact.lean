import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.LocallySurjective

/-!
# Exact sequences of sheaves of modules

A sequence of sheaves of modules is exact, if the sections in the kernel come locally from sections
of the first sheaf.

## Main results

* `StatementNotions.WebsterWilliamson.exact_of_locally`
* `StatementNotions.WebsterWilliamson.exact_of_isLocalBoundary`: exactness by comparison with another
  complex.
-/

universe w v u

open CategoryTheory Limits Opposite

namespace StatementNotions.WebsterWilliamson

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type w} [Ring R]

/-- Two sections of a sheaf of modules are equal, if they are equal locally. -/
theorem section_ext (P : Sheaf J (ModuleCat.{w} R)) {X : C} {T : Sieve X} (hT : T ∈ J X)
    {x y : P.obj.obj (.op X)}
    (h : ∀ ⦃Y : C⦄ (f : Y ⟶ X), T f → P.obj.map f.op x = P.obj.map f.op y) : x = y := by
  have key := (P.property (.of R R) T hT).isSeparatedFor.ext
    (t₁ := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x))
    (t₂ := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ y)) fun Y f hf =>
      ModuleCat.hom_ext (LinearMap.ext_ring (by simpa using! h f hf))
  simpa using! ConcreteCategory.congr_hom key (1 : R)

/-- A sequence of sheaves of modules is exact, if the sections in the kernel come locally from
sections of the first sheaf. -/
theorem exact_of_locally [HasSheafify J (ModuleCat.{w} R)]
    (S : ShortComplex (Sheaf J (ModuleCat.{w} R)))
    (h : ∀ (X : C) (x : S.X₂.obj.obj (.op X)), S.g.hom.app _ x = 0 →
      ∃ T ∈ J X, ∀ ⦃Y : C⦄ (f : Y ⟶ X), T f →
        ∃ y, S.f.hom.app (.op Y) y = S.X₂.obj.map f.op x) : S.Exact := by
  rw [S.exact_iff_kernel_ι_comp_cokernel_π_zero]
  ext X x
  obtain ⟨T, hT, h'⟩ := h X.unop ((kernel.ι S.g).hom.app X x)
    (ConcreteCategory.congr_hom (congr(($(kernel.condition S.g)).hom.app X)) x)
  refine section_ext _ hT fun Y f hf => ?_
  obtain ⟨y, hy⟩ := h' f hf
  have h₁ := ConcreteCategory.congr_hom ((cokernel.π S.f).hom.naturality f.op)
    ((kernel.ι S.g).hom.app X x)
  have h₂ := ConcreteCategory.congr_hom (congr(($(cokernel.condition S.f)).hom.app (.op Y))) y
  refine h₁.symm.trans ((congrArg ((cokernel.π S.f).hom.app (.op Y)) hy.symm).trans (h₂.trans ?_))
  exact (map_zero _).symm

/-- Let a map of complexes of sheaves be given. If every cycle of the target is the sum of a boundary
and of the image of a local boundary, then the target is exact. -/
theorem exact_of_isLocalBoundary [HasSheafify J (ModuleCat.{w} R)]
    {X Y X' Y' Z' : Sheaf J (ModuleCat.{w} R)} {d : X ⟶ Y} {d' : X' ⟶ Y'} {e' : Y' ⟶ Z'}
    {a : X ⟶ X'} {b : Y ⟶ Y'} (hab : d ≫ b = a ≫ d') (hde : d' ≫ e' = 0)
    (h : ∀ (q : C) (x : Y'.obj.obj (op q)), e'.hom.app _ x = 0 →
      ∃ (y : Y.obj.obj (op q)) (z : X'.obj.obj (op q)), b.hom.app _ y + d'.hom.app _ z = x ∧
        Presheaf.imageSieve d.hom y ∈ J q) : (ShortComplex.mk d' e' hde).Exact := by
  refine exact_of_locally _ fun q x hx ↦ ?_
  obtain ⟨y, z, rfl, hy⟩ := h q x hx
  refine ⟨_, hy, fun q' f ⟨t, ht⟩ ↦ ⟨a.hom.app _ t + X'.obj.map f.op z, ?_⟩⟩
  have h₁ := ConcreteCategory.congr_hom (congr(($hab).hom.app (op q'))) t
  have h₂ := ConcreteCategory.congr_hom (d'.hom.naturality f.op) z
  have h₃ := ConcreteCategory.congr_hom (b.hom.naturality f.op) y
  rw [map_add, map_add]
  exact congr($(h₁.symm.trans ((congrArg (b.hom.app _) ht).trans h₃)) + $h₂)

end StatementNotions.WebsterWilliamson
