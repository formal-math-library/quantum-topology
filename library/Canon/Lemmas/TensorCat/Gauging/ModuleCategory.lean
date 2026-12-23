/-
The category of modules over a separable algebra of a semisimple category.
-/
import Canon.CategoryTheory.Monoidal.ModLinear
import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.RetractFree
import Canon.Lemmas.TensorCat.Gauging.FreeModule
import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.ModEquivalence
import Canon.Lemmas.TensorCat.EquivariantFusion.Fusion

/-!
# Modules over a separable algebra

Let `A` be an algebra of a linear monoidal category `D` with a separability section.  The
category of `A`-modules has the finite biproducts of `D`; every morphism of modules is von
Neumann regular when those of `D` are, by averaging over the section; its morphisms form finite
dimensional spaces when those of `D` do; and in a fusion category the free modules on the simple
objects map non-trivially to every non-zero module.
-/

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory MonObj Limits
open CategoryTheory.Separable CategoryTheory.CentralFunctor

namespace TensorCat.Gauging

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] {A : D} [MonObj A]

/-- The action of the algebra on a module. -/
abbrev act (M : Mod D A) : A ⊗ M.X ⟶ M.X := ModObj.smul (M := A) (X := M.X)

variable [Preadditive D] [MonoidalPreadditive D]

/-- Modules have the finite biproducts of the underlying category. -/
theorem hasFiniteBiproducts_mod [HasFiniteBiproducts D] : HasFiniteBiproducts (Mod D A) := by
  refine ⟨fun n => ⟨fun M => ?_⟩⟩
  let P := ⨁ fun i => (M i).X
  let sm : A ⊗ P ⟶ P :=
    ∑ i, A ◁ biproduct.π (fun i => (M i).X) i ≫ act (M i) ≫ biproduct.ι (fun i => (M i).X) i
  have hπ : ∀ i, sm ≫ biproduct.π (fun i => (M i).X) i =
      A ◁ biproduct.π (fun i => (M i).X) i ≫ act (M i) := fun i => by
    rw [Preadditive.sum_comp, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [biproduct.ι_π_ne _ hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  let modP : ModObj A P :=
    { smul := sm
      one_smul := by
        change η[A] ▷ P ≫ sm = (λ_ P).hom
        refine biproduct.hom_ext _ _ fun i => ?_
        have h1 : η[A] ▷ (M i).X ≫ act (M i) = (λ_ _).hom := ModObj.one_smul (M := A) (M i).X
        rw [Category.assoc, hπ, ← whisker_exchange_assoc, h1, leftUnitor_naturality]
      mul_smul := by
        change μ[A] ▷ P ≫ sm = (α_ _ _ _).hom ≫ A ◁ sm ≫ sm
        refine biproduct.hom_ext _ _ fun i => ?_
        have h1 : μ[A] ▷ (M i).X ≫ act (M i) = (α_ _ _ _).hom ≫ A ◁ act (M i) ≫ act (M i) :=
          ModObj.mul_smul (M := A) (M i).X
        simp only [Category.assoc, hπ]
        rw [← whisker_exchange_assoc, h1, ← MonoidalCategory.whiskerLeft_comp_assoc, hπ,
          MonoidalCategory.whiskerLeft_comp_assoc, associator_naturality_right_assoc] }
  have hι : ∀ i, act (M i) ≫ biproduct.ι (fun i => (M i).X) i =
      A ◁ biproduct.ι (fun i => (M i).X) i ≫ sm := fun i => by
    refine biproduct.hom_ext _ _ fun j => ?_
    rw [Category.assoc, Category.assoc, hπ, ← MonoidalCategory.whiskerLeft_comp_assoc]
    by_cases hij : i = j
    · subst hij; simp
    · simp [biproduct.ι_π_ne _ hij]
  let b : Bicone M :=
    { pt := (letI := modP; ⟨P⟩)
      π := fun i => Mod.Hom.mk' (biproduct.π (fun i => (M i).X) i) (hπ i)
      ι := fun i => Mod.Hom.mk' (biproduct.ι (fun i => (M i).X) i) (hι i)
      ι_π := fun i j => Mod.hom_ext _ _ (by
        split_ifs with hij
        · subst hij
          exact biproduct.ι_π_self _ i
        · exact biproduct.ι_π_ne _ hij) }
  refine hasBiproduct_of_total b (Mod.hom_ext _ _ ?_)
  refine Eq.trans ?_ (biproduct.total (f := fun i => (M i).X))
  exact (Functor.map_sum (Mod.forget (D := D) A) _ _).trans rfl

variable {s : A ⟶ A ⊗ A} (hs : IsSeparability A s)

include hs in
omit [Preadditive D] [MonoidalPreadditive D] in
/-- Morphisms of modules over a separable algebra are regular when morphisms of `D` are. -/
theorem exists_comp_comp_eq_mod (hreg : ∀ {X Y : D} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f)
    {M N : Mod D A} (f : M ⟶ N) : ∃ g : N ⟶ M, f ≫ g ≫ f = f := by
  obtain ⟨g, hg⟩ := hreg f.hom
  refine ⟨Mod.Hom.mk' (sepSec A s N.X ≫ A ◁ g ≫ act M) ?_, Mod.hom_ext _ _ ?_⟩
  · change act N ≫ sepSec A s N.X ≫ A ◁ g ≫ act M =
      A ◁ (sepSec A s N.X ≫ A ◁ g ≫ act M) ≫ act M
    have hm : μ[A] ▷ M.X ≫ act M = (α_ _ _ _).hom ≫ A ◁ act M ≫ act M :=
      ModObj.mul_smul (M := A) M.X
    rw [reassoc_of% smul_sepSec A s N.X hs, ← whisker_exchange_assoc, hm,
      ← associator_inv_naturality_right_assoc, Iso.inv_hom_id_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  · have hf : act M ≫ f.hom = A ◁ f.hom ≫ act N := f.isModHom.smul_hom
    have hn : f.hom ≫ sepSec A s N.X = sepSec A s M.X ≫ A ◁ f.hom := by
      simp only [sepSec, Category.assoc]
      rw [← MonoidalCategory.whiskerLeft_comp, hf, leftUnitor_inv_naturality_assoc,
        whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp,
        associator_naturality_right_assoc]
    change f.hom ≫ (sepSec A s N.X ≫ A ◁ g ≫ act M) ≫ f.hom = f.hom
    simp only [Category.assoc]
    rw [hf, reassoc_of% hn, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, hg, ← hf,
      reassoc_of% sepSec_smul A s M.X hs.1]

variable (k : Type w) [Field k] [Linear k D] [MonoidalLinear k D]

/-- The spaces of morphisms of modules are finite dimensional when those of `D` are. -/
theorem finite_hom_mod (hfin : ∀ X Y : D, Module.Finite k (X ⟶ Y)) (M N : Mod D A) :
    Module.Finite k (M ⟶ N) :=
  haveI := hfin M.X N.X
  Module.Finite.of_injective ((Mod.forget (D := D) A).mapLinearMap k)
    fun _ _ h => Mod.hom_ext _ _ h

omit [MonoidalLinear k D] in
include k in
/-- In a fusion category finitely many free modules map non-trivially to every non-zero
module. -/
theorem exists_generators_mod [IsFusion k D] :
    ∃ (n : ℕ) (S : Fin n → Mod D A),
      ∀ M : Mod D A, 𝟙 M ≠ 0 → ∃ (j : Fin n) (f : S j ⟶ M), f ≠ 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  obtain ⟨n, S, -, hS⟩ := IsMultifusion.finite_simples (k := k) (C := D)
  refine ⟨n, fun j => (freeMod A).obj (S j), fun M hM => ?_⟩
  obtain ⟨m, R, b, hR, ⟨hb⟩, ⟨e⟩⟩ :=
    (IsSemisimple.isSemisimpleObject M.X : IsSemisimpleObject M.X)
  have hX : 𝟙 M.X ≠ 0 := fun h => hM (Mod.hom_ext _ _ h)
  have hm : 0 < m := by
    by_contra h0
    obtain rfl : m = 0 := by omega
    refine hX ?_
    have h1 : 𝟙 b.pt = 0 := hb.isLimit.hom_ext fun ⟨i⟩ => i.elim0
    rw [← e.hom_inv_id, ← Category.id_comp e.inv, h1, zero_comp, comp_zero]
  have := hR ⟨0, hm⟩
  obtain ⟨j, ⟨φ⟩⟩ := hS (R ⟨0, hm⟩) (hR ⟨0, hm⟩)
  refine ⟨j, (freeHomEquiv A (S j) M).symm (φ.inv ≫ b.ι ⟨0, hm⟩ ≫ e.inv), fun h => ?_⟩
  have h1 : freeUnit A (S j) ≫
      ((freeHomEquiv A (S j) M).symm (φ.inv ≫ b.ι ⟨0, hm⟩ ≫ e.inv)).hom =
        φ.inv ≫ b.ι ⟨0, hm⟩ ≫ e.inv :=
    (freeHomEquiv A (S j) M).apply_symm_apply _
  rw [h] at h1
  have h2 : φ.hom ≫ (φ.inv ≫ b.ι ⟨0, hm⟩ ≫ e.inv) ≫ e.hom ≫ b.π ⟨0, hm⟩ = 𝟙 _ := by
    simp
  rw [← h1] at h2
  refine id_nonzero (R ⟨0, hm⟩) (h2.symm.trans ?_)
  change φ.hom ≫ (((λ_ _).inv ≫ η[A] ▷ _) ≫ (0 : A ⊗ S j ⟶ M.X)) ≫ _ = 0
  simp

end TensorCat.Gauging
