import Canon.Lemmas.TensorCat.FusionTower.Intertwiner
import Canon.Lemmas.TensorCat.FusionTower.Trace
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Morphisms of the limit category from matrices in frames

Let `F` and `G` be frames of the objects `c` and `d` in the limit category of a tower. A matrix
`ξ` over the endomorphisms of the unit object, with rows indexed by `G` and columns by `F`, gives
the morphism `∑ j k, (F.f k)† ≫ ξ j k ≫ G.f j` from `c` to `d`. This file proves the laws of this
assignment: it is additive, it sends the matrix of a morphism of `C` back to that morphism, it
turns the products with the sectors of the frames into composition with `x ⊗ 𝟙`, it is read off
from the matrix cut down by the idempotents of the two sectors, and the trace norm of the
morphism is the sum of the trace norms of the entries of a matrix that is cut down.

## Main definitions

* `TensorCat.TowerFrame.assemble F G ξ`: the morphism of the limit category with matrix `ξ`.

## Main statements

* `TensorCat.TowerFrame.assemble_intertwiner`: the matrix of `g` gives back `g`.
* `TensorCat.TowerFrame.comp_assemble_comp_dagger`: the matrix of `assemble F G ξ`.
* `TensorCat.TowerFrame.assemble_sector_mul`, `TensorCat.TowerFrame.assemble_mul_sector`: products
  with sectors.
* `TensorCat.TowerFrame.exists_level`, `TensorCat.TowerFrame.exists_homMk_assemble`: a frame lives
  at a finite level, and so does the morphism of a matrix of that level.
* `TensorCat.TowerLimit.unitWhisker_homMk`: `x ⊗ 𝟙` at a level.
* `TensorCat.TowerFrame.tr_assemble`: the trace norm of `assemble F G ξ`.

The endomorphisms of an object multiply by `x * y = y ≫ x`, so the entries of a product of
matrices are `(M * N) a b = ∑ l, N l b ≫ M a l`.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace TensorCat

open DaggerCategory

attribute [local instance] DaggerCategory.starRingEnd DaggerCategory.starModuleEnd

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The class of a finite sum of morphisms of level `n` is the sum of their classes. -/
theorem TowerLimit.homMk_sum {A : C} {c d : TowerLimit A} (n : ℕ) {ι : Type*} (s : Finset ι)
    (f : ι → TowerHom A n c.obj d.obj) :
    TowerLimit.homMk n (∑ i ∈ s, f i) = ∑ i ∈ s, TowerLimit.homMk n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, TowerLimit.homMk_add, ih]

section Assemble

variable [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C] {A : C}

namespace TowerFrame

/-- The morphism `c ⟶ d` of the limit category with matrix `ξ` in the frames `F`, `G`:
`∑ j k, (F.f k)† ≫ ξ j k ≫ G.f j`. -/
noncomputable def assemble {c d : C} (F : TowerFrame A c) (G : TowerFrame A d)
    (ξ : Matrix G.J F.J (towerAlg A)) : (⟨c⟩ : TowerLimit A) ⟶ ⟨d⟩ :=
  ∑ j, ∑ k, dagger (F.f k) ≫ (ξ j k : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) ≫ G.f j

/-- The morphism of a difference of matrices is the difference of their morphisms. -/
theorem assemble_sub {c d : C} (F : TowerFrame A c) (G : TowerFrame A d)
    (ξ ζ : Matrix G.J F.J (towerAlg A)) :
    F.assemble G (ξ - ζ) = F.assemble G ξ - F.assemble G ζ := by
  unfold assemble
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  change dagger (F.f k) ≫ ((ξ j k : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) - ζ j k) ≫ G.f j = _
  rw [Preadditive.sub_comp, Preadditive.comp_sub]

/-- The matrix of a morphism `g` of `C` in two frames gives back the image of `g` in the limit
category. -/
theorem assemble_intertwiner {c d : C} (F : TowerFrame A c) (G : TowerFrame A d) (g : c ⟶ d) :
    F.assemble G (F.intertwiner G g) = TowerLimit.ofHom A g :=
  sum_comp_intertwiner_comp F G g

/-- The matrix of `assemble F G ξ` in the frames is `ξ` cut down by the idempotents of the two
sectors. -/
theorem comp_assemble_comp_dagger {c d : C} (F : TowerFrame A c) (G : TowerFrame A d)
    (ξ : Matrix G.J F.J (towerAlg A)) (a : G.J) (b : F.J) :
    F.f b ≫ F.assemble G ξ ≫ dagger (G.f a) =
      ((G.sector 1 * ξ * F.sector 1) a b : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) := by
  calc F.f b ≫ F.assemble G ξ ≫ dagger (G.f a)
      = ∑ j, ∑ k, F.f b ≫ dagger (F.f k) ≫ (ξ j k : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) ≫
          G.f j ≫ dagger (G.f a) := by
        unfold assemble
        simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    _ = ∑ k, ∑ j, F.f b ≫ dagger (F.f k) ≫ (ξ j k : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) ≫
          G.f j ≫ dagger (G.f a) := Finset.sum_comm
    _ = ((G.sector 1 * ξ * F.sector 1) a b : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) := by
        rw [mul_apply_eq_sum_comp]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_apply_eq_sum_comp, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [sector_one_apply, sector_one_apply]
        simp only [Category.assoc]

/-- The product with the sector of the target frame on the left is composition with `x ⊗ 𝟙` on
the side of the target. -/
theorem assemble_sector_mul {c d : C} (F : TowerFrame A c) (G : TowerFrame A d)
    (x : towerAlg A) (ξ : Matrix G.J F.J (towerAlg A)) :
    F.assemble G (G.sector x * ξ) =
      F.assemble G ξ ≫ (TowerLimit.unitWhisker A d x : (⟨d⟩ : TowerLimit A) ⟶ ⟨d⟩) := by
  calc F.assemble G (G.sector x * ξ)
      = ∑ j, ∑ k, ∑ l, (dagger (F.f k) ≫ (ξ l k : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) ≫ G.f l ≫
          (TowerLimit.unitWhisker A d x : (⟨d⟩ : TowerLimit A) ⟶ ⟨d⟩)) ≫
            dagger (G.f j) ≫ G.f j := by
        unfold assemble
        simp only [mul_apply_eq_sum_comp, sector_apply, Preadditive.sum_comp,
          Preadditive.comp_sum, Category.assoc]
    _ = ∑ k, ∑ l, ∑ j, (dagger (F.f k) ≫ (ξ l k : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) ≫ G.f l ≫
          (TowerLimit.unitWhisker A d x : (⟨d⟩ : TowerLimit A) ⟶ ⟨d⟩)) ≫
            dagger (G.f j) ≫ G.f j :=
        Finset.sum_comm.trans (Finset.sum_congr rfl fun k _ => Finset.sum_comm)
    _ = ∑ k, ∑ l, dagger (F.f k) ≫ (ξ l k : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) ≫ G.f l ≫
          (TowerLimit.unitWhisker A d x : (⟨d⟩ : TowerLimit A) ⟶ ⟨d⟩) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [← Preadditive.comp_sum, G.sum_dagger_comp, Category.comp_id]
    _ = F.assemble G ξ ≫ (TowerLimit.unitWhisker A d x : (⟨d⟩ : TowerLimit A) ⟶ ⟨d⟩) := by
        unfold assemble
        simp only [Preadditive.sum_comp, Category.assoc]
        exact Finset.sum_comm

/-- The product with the sector of the source frame on the right is composition with `x ⊗ 𝟙` on
the side of the source. -/
theorem assemble_mul_sector {c d : C} (F : TowerFrame A c) (G : TowerFrame A d)
    (x : towerAlg A) (ξ : Matrix G.J F.J (towerAlg A)) :
    F.assemble G (ξ * F.sector x) =
      (TowerLimit.unitWhisker A c x : (⟨c⟩ : TowerLimit A) ⟶ ⟨c⟩) ≫ F.assemble G ξ := by
  calc F.assemble G (ξ * F.sector x)
      = ∑ j, ∑ k, ∑ l, (dagger (F.f k) ≫ F.f k) ≫
          (TowerLimit.unitWhisker A c x : (⟨c⟩ : TowerLimit A) ⟶ ⟨c⟩) ≫ dagger (F.f l) ≫
            (ξ j l : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) ≫ G.f j := by
        unfold assemble
        simp only [mul_apply_eq_sum_comp, sector_apply, Preadditive.sum_comp,
          Preadditive.comp_sum, Category.assoc]
    _ = ∑ j, ∑ l, ∑ k, (dagger (F.f k) ≫ F.f k) ≫
          (TowerLimit.unitWhisker A c x : (⟨c⟩ : TowerLimit A) ⟶ ⟨c⟩) ≫ dagger (F.f l) ≫
            (ξ j l : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) ≫ G.f j :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j, ∑ l, (TowerLimit.unitWhisker A c x : (⟨c⟩ : TowerLimit A) ⟶ ⟨c⟩) ≫
          dagger (F.f l) ≫ (ξ j l : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) ≫ G.f j := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        rw [← Preadditive.sum_comp, F.sum_dagger_comp, Category.id_comp]
    _ = (TowerLimit.unitWhisker A c x : (⟨c⟩ : TowerLimit A) ⟶ ⟨c⟩) ≫ F.assemble G ξ := by
        unfold assemble
        simp only [Preadditive.comp_sum]

/-- A frame lives at a finite level: from some level on, all its morphisms are classes of
morphisms of that level. -/
theorem exists_level {c : C} (F : TowerFrame A c) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ a, ∃ φ : TowerHom A n (𝟙_ C) c, F.f a = TowerLimit.homMk n φ := by
  choose m x hx using fun a => TowerLimit.exists_homMk (F.f a)
  refine ⟨Finset.univ.sup m, fun n hn a => ?_⟩
  have ha : m a ≤ n := (Finset.le_sup (Finset.mem_univ a)).trans hn
  exact ⟨towerAmpLE A (𝟙_ C) c ha (x a), (hx a).trans (TowerLimit.homMk_towerAmpLE ha (x a)).symm⟩

/-- If the two frames and the entries of a matrix are of level `n`, so is the morphism of the
matrix. -/
theorem exists_homMk_assemble {c d : C} (F : TowerFrame A c) (G : TowerFrame A d) {n : ℕ}
    (hF : ∀ a, ∃ φ : TowerHom A n (𝟙_ C) c, F.f a = TowerLimit.homMk n φ)
    (hG : ∀ a, ∃ φ : TowerHom A n (𝟙_ C) d, G.f a = TowerLimit.homMk n φ)
    (ξ : Matrix G.J F.J (towerAlg A))
    (hξ : ∀ j k, ∃ y : TowerHom A n (𝟙_ C) (𝟙_ C), ξ j k = TowerLimit.homMk n y) :
    ∃ x : TowerHom A n c d, F.assemble G ξ = TowerLimit.homMk n x := by
  choose φ hφ using hF
  choose ψ hψ using hG
  choose y hy using hξ
  refine ⟨∑ j, ∑ k, dagger (φ k) ≫ y j k ≫ ψ j, ?_⟩
  unfold assemble
  rw [TowerLimit.homMk_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [TowerLimit.homMk_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hφ k, hψ j, hy j k, TowerLimit.dagger_homMk]
  exact (congrArg (TowerLimit.homMk n (dagger (φ k)) ≫ ·)
    (TowerLimit.homMk_comp_homMk n _ _)).trans (TowerLimit.homMk_comp_homMk n _ _)

end TowerFrame

/-- `x ⊗ 𝟙_c` for `x` of level `n`: the class of `y ▷ c`, when `x` is the class of the
endomorphism `y` of `W_n`. -/
theorem TowerLimit.unitWhisker_homMk (c : C) (n : ℕ) (y : towerObj A n ⟶ towerObj A n) :
    (TowerLimit.unitWhisker A c (TowerLimit.homMk (c := ⟨𝟙_ C⟩) (d := ⟨𝟙_ C⟩) n
        ((ρ_ (towerObj A n)).hom ≫ y ≫ (ρ_ (towerObj A n)).inv)) :
      (⟨c⟩ : TowerLimit A) ⟶ ⟨c⟩) = TowerLimit.homMk (c := ⟨c⟩) (d := ⟨c⟩) n (y ▷ c) := by
  rw [TowerLimit.unitWhisker_apply, TowerLimit.whiskerRight_homMk, TowerLimit.ofHom_eq_homMk _ n,
    TowerLimit.ofHom_eq_homMk _ n, TowerLimit.homMk_comp_homMk, TowerLimit.homMk_comp_homMk]
  congr 1
  monoidal

end Assemble

section Trace

variable [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {A : C}

/-- The trace norm of the morphism of a matrix that is cut down by the idempotents of the two
sectors is the sum of the trace norms of its entries. -/
theorem TowerFrame.tr_assemble (hA : FPdim A ≠ 0) {c d : C} (F : TowerFrame A c)
    (G : TowerFrame A d) (ξ : Matrix G.J F.J (towerAlg A))
    (hξ : G.sector 1 * ξ * F.sector 1 = ξ) :
    TowerLimit.tr ⟨c⟩ (F.assemble G ξ ≫ dagger (F.assemble G ξ)) =
      ∑ j, ∑ k, TowerLimit.tr (⟨𝟙_ C⟩ : TowerLimit A)
        ((ξ j k : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) ≫ dagger (ξ j k)) := by
  have hent : ∀ j k, (ξ j k : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) =
      F.f k ≫ F.assemble G ξ ≫ dagger (G.f j) := fun j k => by
    rw [F.comp_assemble_comp_dagger G ξ j k, hξ]
  set t := F.assemble G ξ with ht
  have hk : ∀ k, ∑ j, TowerLimit.tr (⟨𝟙_ C⟩ : TowerLimit A)
      ((ξ j k : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) ≫ dagger (ξ j k)) =
      TowerLimit.tr ⟨c⟩ ((t ≫ dagger t ≫ dagger (F.f k)) ≫ F.f k) := fun k => by
    rw [← TowerLimit.tr_comp_comm hA (F.f k) (t ≫ dagger t ≫ dagger (F.f k)), ← map_sum]
    refine congrArg _ ?_
    calc ∑ j, (ξ j k : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) ≫ dagger (ξ j k)
        = ∑ j, F.f k ≫ t ≫ (dagger (G.f j) ≫ G.f j) ≫ dagger t ≫ dagger (F.f k) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hent j k, dagger_comp, dagger_comp, dagger_dagger]
          simp only [Category.assoc]
      _ = F.f k ≫ t ≫ (∑ j, dagger (G.f j) ≫ G.f j) ≫ dagger t ≫ dagger (F.f k) := by
          simp only [Preadditive.sum_comp, Preadditive.comp_sum]
      _ = F.f k ≫ t ≫ dagger t ≫ dagger (F.f k) := by
          rw [G.sum_dagger_comp, Category.id_comp]
  rw [Finset.sum_comm]
  simp only [hk]
  rw [← map_sum]
  refine congrArg _ ?_
  calc t ≫ dagger t = t ≫ dagger t ≫ ∑ k, dagger (F.f k) ≫ F.f k := by
        rw [F.sum_dagger_comp, Category.comp_id]
    _ = ∑ k, (t ≫ dagger t ≫ dagger (F.f k)) ≫ F.f k := by
        simp only [Preadditive.comp_sum, Category.assoc]

end Trace

end TensorCat
