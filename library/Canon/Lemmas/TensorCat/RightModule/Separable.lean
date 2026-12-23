/-
Semisimplicity of the category of right modules over an algebra and separability of the algebra.
-/
import Canon.Lemmas.Ostrik.RigidAlgebra.RightModules
import Canon.Lemmas.Ostrik.SeparableAlgebra
import Canon.Lemmas.Bimod.ExactModule

/-!
# Semisimple categories of right modules and separable algebras

Let `C` be a fusion category and `A` an algebra of `C`, not assumed commutative.

* `TensorCat.RightMod.internalHom`: the underlying object of a module is the internal Hom from
  the regular module to it.
* `TensorCat.RightMod.isFiniteAbelian_of_isSeparableAlgebra`,
  `TensorCat.RightMod.isSemisimple_of_isSeparableAlgebra`: if `A` is separable, the right modules
  form a semisimple finite abelian category.
* `TensorCat.RightMod.isSeparableAlgebra_of_isSemisimple`: conversely, over an algebraically
  closed field of characteristic zero, if the right modules form a semisimple locally finite
  category, `A` is separable.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonObj

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

namespace TensorCat.RightMod

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

/-- The underlying object of a module is the internal Hom from the regular module to it. -/
def internalHom (N : RightMod A) : InternalHom C (regular A) N where
  obj := N.X
  homEquiv Z :=
    { toFun := fun f => FreeMod.unit A Z ≫ f.1
      invFun := fun g => freeDesc N g
      left_inv := fun f => free_hom_ext (M := N) (X := Z) (unit_whiskerRight_act N _)
      right_inv := fun g => unit_whiskerRight_act N g }
  homEquiv_naturality {Z Z'} f g := by
    change FreeMod.unit A Z ≫ f ▷ A ≫ g.1 = f ≫ FreeMod.unit A Z' ≫ g.1
    exact (FreeMod.unit_naturality_assoc f g.1).symm

/-- The evaluation of the internal Hom is the action. -/
theorem internalHom_ev (N : RightMod A) : (internalHom N).ev.1 = N.act := by
  change 𝟙 N.X ▷ A ≫ N.act = N.act
  rw [id_whiskerRight, Category.id_comp]

/-- The multiplication of the internal endomorphisms of the regular module is that of the
algebra. -/
theorem endMon_mul : μ[(Ostrik.endMon (internalHom (A := A))).X] = μ[A] := by
  change FreeMod.unit A (A ⊗ A) ≫ (α_ A A A).hom ≫
    A ◁ (internalHom (regular A)).ev.1 ≫ (internalHom (regular A)).ev.1 = μ[A]
  rw [internalHom_ev]
  change ((ρ_ (A ⊗ A)).inv ≫ (A ⊗ A) ◁ η[A]) ≫ (α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A] = μ[A]
  rw [Category.assoc, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, MonObj.mul_one]
  monoidal

/-- The internal endomorphisms of the regular module are separable exactly when the algebra
is. -/
theorem isSeparableAlgebra_endMon_iff :
    IsSeparableAlgebra (Ostrik.endMon (internalHom (A := A))).X ↔ IsSeparableAlgebra A := by
  constructor <;> rintro ⟨s, h1, h2, h3⟩ <;> refine ⟨s, ?_, ?_, ?_⟩
  · rw [← endMon_mul]; exact h1
  · rw [← endMon_mul]; exact h2
  · rw [← endMon_mul]; exact h3
  · rw [endMon_mul]; exact h1
  · rw [endMon_mul]; exact h2
  · rw [endMon_mul]; exact h3

end General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {A : C} [MonObj A]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include k in
/-- Over a separable algebra the functor to bimodules over the trivial algebra is an
equivalence. -/
theorem toRightMod_isEquivalence (hA : IsSeparableAlgebra A) :
    (Ostrik.toRightMod (internalHom (A := A))).IsEquivalence := by
  have : IsIdempotentComplete C := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite (k := k)
  have := isIdempotentComplete (A := A)
  obtain ⟨hrigid⟩ := (inferInstance : IsMultitensor k C).rigid
  refine Ostrik.toRightMod_isEquivalence _ (fun X => Ostrik.isIso_tau _ X (Xᘁ) _) (fun N => ?_)
    (isSeparableAlgebra_endMon_iff.2 hA)
  obtain ⟨i, p, h⟩ := exists_retract_free hA N
  exact ⟨N.X, i, p, h⟩

/-- The right modules over a separable algebra of a fusion category form a finite abelian
category. -/
theorem isFiniteAbelian_of_isSeparableAlgebra (hA : IsSeparableAlgebra A) :
    IsFiniteAbelian k (RightMod A) := by
  have := actionLinear k A
  have := Bimod.isFiniteAbelian_of_isSeparableAlgebra k isSeparableAlgebra_trivial
    (B := Ostrik.endMon (internalHom (A := A))) (isSeparableAlgebra_endMon_iff.2 hA)
  have := toRightMod_isEquivalence k hA
  let F := Ostrik.toRightMod (internalHom (A := A))
  have : F.Additive := Ostrik.toRightMod_additive k _
  have : F.Linear k := Ostrik.toRightMod_linear k _
  have : F.asEquivalence.functor.Additive := ‹F.Additive›
  have : F.asEquivalence.functor.Linear k := ‹F.Linear k›
  have : F.asEquivalence.symm.functor.Additive := F.asEquivalence.inverse_additive
  have : F.asEquivalence.symm.functor.Linear k := F.asEquivalence.inverseLinear k
  exact IsFiniteAbelian.of_equivalence k F.asEquivalence.symm

include k in
/-- The right modules over a separable algebra of a fusion category form a semisimple
category. -/
theorem isSemisimple_of_isSeparableAlgebra (hA : IsSeparableAlgebra A) :
    IsSemisimple (RightMod A) := by
  have := actionLinear k A
  have := Bimod.isSemisimple_of_isSeparableAlgebra k isSeparableAlgebra_trivial
    (B := Ostrik.endMon (internalHom (A := A))) (isSeparableAlgebra_endMon_iff.2 hA)
  have := toRightMod_isEquivalence k hA
  exact IsSemisimple.of_isEquivalence (Ostrik.toRightMod (internalHom (A := A))).inv

variable [IsAlgClosed k] [CharZero k]

include k in
/-- Over an algebraically closed field of characteristic zero, an algebra of a fusion category
whose right modules form a semisimple locally finite category is separable. -/
theorem isSeparableAlgebra_of_isSemisimple [IsLocallyFinite k (RightMod A)]
    [IsSemisimple (RightMod A)] : IsSeparableAlgebra A := by
  have := actionLinear k A
  refine isSeparableAlgebra_endMon_iff.1
    (Ostrik.isSeparableAlgebra_endMon_of_charZero k (internalHom (A := A)) fun N => ?_)
  obtain ⟨g, hg⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k (internalHom N).ev
  have h : (internalHom N).ev.1 ≫ g.1 ≫ (internalHom N).ev.1 = (internalHom N).ev.1 :=
    congrArg Subtype.val hg
  refine ⟨N.X, g, (internalHom N).ev, hom_ext ?_⟩
  change g.1 ≫ (internalHom N).ev.1 = 𝟙 N.X
  rw [internalHom_ev] at h ⊢
  have hs : ((ρ_ N.X).inv ≫ N.X ◁ η[A]) ≫ N.act = 𝟙 N.X := by
    rw [Category.assoc, N.act_one, Iso.inv_hom_id]
  calc g.1 ≫ N.act = (((ρ_ N.X).inv ≫ N.X ◁ η[A]) ≫ N.act) ≫ g.1 ≫ N.act := by
        rw [hs]; exact (Category.id_comp _).symm
    _ = 𝟙 N.X := by rw [Category.assoc _ N.act]; erw [h]; exact hs

end TensorCat.RightMod
