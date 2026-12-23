import Canon.Lemmas.CategoryTheory.KaroubiLeftRigid
import Canon.Lemmas.CategoryTheory.KaroubiLinear
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.Lemmas.SemisimpleAbelian.Indecomposable
import Canon.Lemmas.TensorCat.FreeMod.Forget
import Canon.Lemmas.TensorCat.FreeMod.Rigid
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.TensorCat.Condensable
import Mathlib.CategoryTheory.Idempotents.Biproducts

/-!
# The fusion category of modules over a condensable algebra

Let `A` be a commutative algebra of a braided monoidal category `C`.  The category
`TensorCat.ProjMod A` is the idempotent completion of the category `TensorCat.FreeMod A` of
free `A`-modules: its objects are the retracts of free modules.  It inherits the tensor
product, the duals, the finite direct sums and the linear structure of the free modules.

When `C` is a fusion category over a field `k` and `A` is condensable (commutative, separable
and connected), `ProjMod A` is a fusion category (`TensorCat.ProjMod.isFusion`): morphisms of
free modules are von Neumann regular by averaging over a separability idempotent, the free
modules on the simple objects of `C` map non-trivially to every non-zero object, and the
endomorphisms of the unit object are the morphisms `𝟙 ⟶ A`, which form a line.

## Main definitions

* `TensorCat.ProjMod A`: the idempotent completion of the category of free `A`-modules, with
  its monoidal, rigid and linear structures.
* `TensorCat.ProjMod.free A : C ⥤ ProjMod A`: the free module functor; it is monoidal, additive
  and linear.
* `TensorCat.ProjMod.isFusion`: `ProjMod A` is a fusion category for a condensable algebra `A`
  of a braided fusion category.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents MonoidalCategory MonObj

universe w v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The category of retracts of free modules over an algebra `A` of a monoidal category: the
idempotent completion of the category `FreeMod A` of free right `A`-modules.  An object is a
free module `V ⊗ A` with an idempotent endomorphism, given by a morphism `V ⟶ V ⊗ A`. -/
abbrev ProjMod (A : C) [MonObj A] : Type (max u v) := Karoubi (FreeMod A)

namespace ProjMod

/-- Regularity passes to retracts: if every morphism of free modules is von Neumann regular,
so is every morphism of retracts of free modules. -/
theorem exists_comp_comp_eq {A : C} [MonObj A]
    (hreg : ∀ {V W : FreeMod A} (f : V ⟶ W), ∃ g : W ⟶ V, f ≫ g ≫ f = f) {P Q : ProjMod A}
    (f : P ⟶ Q) : ∃ g : Q ⟶ P, f ≫ g ≫ f = f := by
  obtain ⟨g, hg⟩ := hreg f.f
  refine ⟨⟨Q.p ≫ g ≫ P.p, by simp only [Category.assoc, P.idem, Q.idem_assoc]⟩, ?_⟩
  apply Karoubi.Hom.ext
  simp only [Karoubi.comp_f, Category.assoc, Karoubi.p_comp, Karoubi.comp_p_assoc, hg]

section Linear

variable {A : C} [MonObj A] [Preadditive C] [MonoidalPreadditive C]
variable (k : Type w) [Field k] [Linear k C]

/-- Finitely many retracts of free modules (the free modules on the simple objects) map
non-trivially to every non-zero retract of a free module over an algebra of a fusion
category. -/
theorem exists_generators [IsFusion k C] (A : C) [MonObj A] :
    ∃ (n : ℕ) (G : Fin n → ProjMod A),
      ∀ P : ProjMod A, 𝟙 P ≠ 0 → ∃ (j : Fin n) (f : G j ⟶ P), f ≠ 0 := by
  obtain ⟨n, S, -, hS⟩ := IsMultifusion.finite_simples (k := k) (C := C)
  refine ⟨n, fun j => (toKaroubi (FreeMod A)).obj (FreeMod.of (S j)), fun P hP => ?_⟩
  have hp : P.p.hom ≠ 0 := fun h => hP (Karoubi.Hom.ext (FreeMod.hom_ext h))
  obtain ⟨m, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k P.X.obj
  -- the idempotent is not zero on some simple summand of the generating object
  obtain ⟨i, hi⟩ : ∃ i, b.ι i ≫ e.inv ≫ P.p.hom ≠ 0 := by
    by_contra hne
    refine hp ?_
    have h0 : e.inv ≫ P.p.hom = 0 := hb.isColimit.hom_ext fun ⟨i⟩ => by
      have hi : b.ι i ≫ e.inv ≫ P.p.hom = 0 := not_not.1 fun hi => hne ⟨i, hi⟩
      simpa using hi
    rw [← cancel_epi e.inv, h0, comp_zero]
  obtain ⟨j, ⟨φ⟩⟩ := hS (T i) (hT i)
  refine ⟨j, ⟨(FreeMod.inc (φ.inv ≫ b.ι i ≫ e.inv) : FreeMod.of (S j) ⟶ P.X) ≫ P.p, ?_⟩,
    fun h => hi ?_⟩
  · change 𝟙 _ ≫ (_ ≫ P.p) ≫ P.p = _ ≫ P.p
    rw [Category.id_comp, Category.assoc, P.idem]
  · have h1 : ((FreeMod.inc (φ.inv ≫ b.ι i ≫ e.inv) : FreeMod.of (S j) ⟶ P.X) ≫ P.p).hom = 0 :=
      congrArg (fun g : (toKaroubi (FreeMod A)).obj (FreeMod.of (S j)) ⟶ P => g.f.hom) h
    rw [FreeMod.inc_comp_hom, Category.assoc, Category.assoc] at h1
    rw [← cancel_epi φ.inv, h1, comp_zero]

variable [MonoidalLinear k C]

/-- The category of retracts of free modules is linear when `C` is. -/
instance linear : Linear k (ProjMod A) := Karoubi.linear k

/-- The underlying morphism of free modules of a morphism of retracts, linearly. -/
def homLinearMap (P Q : ProjMod A) : (P ⟶ Q) →ₗ[k] (P.X.obj ⟶ Q.X.obj ⊗ A) where
  toFun f := f.f.hom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A morphism of retracts of free modules is determined by its underlying morphism. -/
theorem homLinearMap_injective (P Q : ProjMod A) : Function.Injective (homLinearMap k P Q) :=
  fun _ _ h => Karoubi.Hom.ext (FreeMod.hom_ext h)

/-- The morphism spaces of retracts of free modules are finite dimensional when those of `C`
are. -/
theorem finite_hom (P Q : ProjMod A) [Module.Finite k (P.X.obj ⟶ Q.X.obj ⊗ A)] :
    Module.Finite k (P ⟶ Q) :=
  Module.Finite.of_injective (homLinearMap k P Q) (homLinearMap_injective k P Q)

end Linear

section Monoidal

variable [BraidedCategory C] {A : C} [MonObj A] [IsCommMonObj A]

/-- The tensor product of retracts of free modules over a commutative algebra: that of the
idempotent completion of the monoidal category of free modules. -/
instance monoidalCategory : MonoidalCategory (ProjMod A) := Karoubi.monoidalCategory

/-- Retracts of free modules have right duals when the objects of `C` have. -/
noncomputable instance rightRigidCategory [RightRigidCategory C] :
    RightRigidCategory (ProjMod A) := Karoubi.rightRigidCategory

/-- Retracts of free modules have left duals when the objects of `C` have. -/
noncomputable instance leftRigidCategory [LeftRigidCategory C] :
    LeftRigidCategory (ProjMod A) := Karoubi.leftRigidCategory

/-- The category of retracts of free modules is rigid when `C` is. -/
noncomputable instance rigidCategory [RigidCategory C] : RigidCategory (ProjMod A) where

variable (A) in
/-- The free module functor from `C` to the retracts of free `A`-modules. -/
def free : C ⥤ ProjMod A := FreeMod.free A ⋙ toKaroubi (FreeMod A)

/-- The free module functor to the retracts of free modules is monoidal. -/
instance freeMonoidal : (free A).Monoidal :=
  inferInstanceAs (FreeMod.free A ⋙ toKaroubi (FreeMod A)).Monoidal

variable [Preadditive C] [MonoidalPreadditive C]

/-- The free module functor to the retracts of free modules is additive. -/
instance free_additive : (free A).Additive :=
  inferInstanceAs (FreeMod.free A ⋙ toKaroubi (FreeMod A)).Additive

variable (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]

/-- The tensor product of retracts of free modules is linear in each variable. -/
instance monoidalLinear : MonoidalLinear k (ProjMod A) := Karoubi.monoidalLinear k

/-- The free module functor to the retracts of free modules is linear. -/
instance free_linear : (free A).Linear k where
  map_smul f c := Karoubi.Hom.ext (FreeMod.inc_smul k c f)

/-- If the morphisms from the unit object to `A` form a line, the endomorphisms of the unit
object of the category of retracts of free `A`-modules are the scalars. -/
theorem bijective_algebraMap_end_unit (h : Module.finrank k (𝟙_ C ⟶ A) = 1) :
    Function.Bijective (algebraMap k (End (𝟙_ (ProjMod A)))) := by
  -- the morphisms `𝟙 ⟶ 𝟙 ⊗ A` form a line
  have hW : Module.finrank k (𝟙_ C ⟶ 𝟙_ C ⊗ A) = 1 := by
    rw [← h]
    exact (Linear.homCongr k (Iso.refl (𝟙_ C)) (λ_ A)).finrank_eq
  -- the unit of `A` is not zero
  have hη : η[A] ≠ 0 := by
    intro h0
    have hA : 𝟙 A = 0 := by
      rw [← cancel_epi (λ_ A).hom, ← MonObj.one_mul, h0]
      simp
    have hz : ∀ f : 𝟙_ C ⟶ A, f = 0 := fun f => by rw [← Category.comp_id f, hA, comp_zero]
    have : Subsingleton (𝟙_ C ⟶ A) := ⟨fun f g => (hz f).trans (hz g).symm⟩
    rw [Module.finrank_zero_of_subsingleton] at h
    exact zero_ne_one h
  have h1 : homLinearMap k (𝟙_ (ProjMod A)) (𝟙_ (ProjMod A)) (𝟙 _) ≠ 0 := by
    change FreeMod.unit A (𝟙_ C) ≠ 0
    intro h0
    refine hη ?_
    have h2 : FreeMod.unit A (𝟙_ C) ≫ (λ_ A).hom = η[A] := by
      rw [FreeMod.unit, Category.assoc, leftUnitor_naturality, unitors_equal,
        Iso.inv_hom_id_assoc]
    rw [← h2, h0, zero_comp]
  constructor
  · intro c c' hcc
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at hcc
    have hcc' : c • 𝟙 (𝟙_ (ProjMod A)) = c' • 𝟙 (𝟙_ (ProjMod A)) := hcc
    have h2 : (c - c') • homLinearMap k (𝟙_ (ProjMod A)) (𝟙_ (ProjMod A)) (𝟙 _) = 0 := by
      rw [← map_smul, sub_smul, sub_eq_zero.2 hcc', map_zero]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact sub_eq_zero.1 h3
    · exact absurd h3 h1
  · intro f
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h1).1 hW
      (homLinearMap k (𝟙_ (ProjMod A)) (𝟙_ (ProjMod A)) f)
    refine ⟨c, homLinearMap_injective k _ _ ?_⟩
    rw [← hc, ← map_smul, Algebra.algebraMap_eq_smul_one]
    rfl

/-- **Modules over a condensable algebra form a fusion category.**  Let `A` be a condensable
algebra (commutative, separable and connected) of a braided fusion category `C` over a field
`k`.  Then the idempotent completion of the category of free `A`-modules, with the tensor
product over `A`, is a fusion category. -/
theorem isFusion [IsFusion k C] (hA : IsCondensable k A) : IsFusion k (ProjMod A) := by
  obtain ⟨-, hsep, hconn⟩ := hA
  have hbi : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
  obtain ⟨r⟩ := IsMultitensor.rigid (k := k) (C := C)
  have hfin : ∀ P Q : ProjMod A, Module.Finite k (P ⟶ Q) := fun P Q =>
    haveI : Module.Finite k (P.X.obj ⟶ Q.X.obj ⊗ A) := IsLocallyFinite.finite_hom _ _
    finite_hom k P Q
  obtain ⟨n, G, hG⟩ := exists_generators k A
  exact SemisimpleAbelian.isFusion_of_regular k
    (fun f => exists_comp_comp_eq (fun g => FreeMod.exists_comp_comp_eq hsep
      (fun h => SemisimpleAbelian.exists_regular_of_isSemisimple k h) g) f)
    hfin G hG ⟨inferInstance⟩ inferInstance inferInstance (bijective_algebraMap_end_unit k hconn)

end Monoidal

end ProjMod

end TensorCat
