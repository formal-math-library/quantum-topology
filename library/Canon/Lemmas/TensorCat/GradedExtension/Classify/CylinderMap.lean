/-
Based homotopies of maps out of a nerve as data on a cylinder.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Classify.NerveData
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Products.Basic

/-!
# Homotopies and cylinders

The cylinder on the nerve of `J` is the nerve of `J × Fin 2`, so a homotopy of simplicial maps
from the nerve of `J` to the nerve of a class of bimodule categories is data on `J × Fin 2`.

* `CategoryTheory.nerve.toCylinder`, `CategoryTheory.nerve.ofCylinder`: the comparison maps.
* `TensorCat.BimodClass.NerveData.value_const`: values on constant chains.
* `TensorCat.BimodClass.NerveData.exists_homotopy_iff`: a homotopy constant on the line over an
  object is data on the cylinder with the two ends given and the constant line over it.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet

universe w v' u'

namespace CategoryTheory.nerve

variable (J : Type) [Category.{v'} J]

/-- A simplex of the nerve of `J × Fin 2` as a simplex of the cylinder. -/
def toCylinder : nerve (J × Fin 2) ⟶ nerve J ⊗ Δ[1] where
  app n := ↾fun τ => (τ ⋙ CategoryTheory.Prod.fst J (Fin 2),
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i => (τ.obj i).2, fun _ _ h => leOfHom (τ.map (homOfLE h)).2⟩))
  naturality _ _ f := by
    ext τ
    rfl

/-- A simplex of the cylinder as a simplex of the nerve of `J × Fin 2`. -/
def ofCylinder : nerve J ⊗ Δ[1] ⟶ nerve (J × Fin 2) where
  app n := ↾fun x => Functor.prod' x.1 (stdSimplex.asOrderHom x.2).monotone.functor
  naturality _ _ f := by
    ext x
    rfl

end CategoryTheory.nerve

namespace TensorCat.BimodClass.NerveData

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {J : Type} [Category.{w + 2} J]
  {S : BimodClass.{w, w, w + 1, w + 2} k C}

/-- The value of a simplicial map on a constant chain is degenerate. -/
theorem value_const (φ : nerve J ⟶ S.sSet) (j : J) {n : ℕ} :
    value φ (n := n) ((Functor.const _).obj j) =
      (value φ (ComposableArrows.mk₀ j)).pullback _ (OrderHom.const _ (0 : Fin 1)) :=
  value_comp_monotone φ (ComposableArrows.mk₀ j) (OrderHom.const _ (0 : Fin 1))

/-- A homotopy constant on the line over an object is data on the cylinder with the given ends
whose restriction to that line is constant. -/
theorem exists_homotopy_iff (φ₀ φ₁ : nerve J ⟶ S.sSet) (j : J) :
    (∃ K : nerve J ⊗ Δ[1] ⟶ S.sSet, ι₀ ≫ K = φ₀ ∧ ι₁ ≫ K = φ₁ ∧
      (Subcomplex.ofSimplex (X := nerve J) (n := 0) (ComposableArrows.mk₀ j)).ι ▷ Δ[1] ≫ K =
        fst _ _ ≫ (Subcomplex.ofSimplex (X := nerve J) (n := 0) (ComposableArrows.mk₀ j)).ι ≫
          φ₀) ↔
    ∃ D : S.NerveData (J × Fin 2), (D.comap (Prod.sectL J 0)).toMap = φ₀ ∧
      (D.comap (Prod.sectL J 1)).toMap = φ₁ ∧
        ∀ {n : ℕ} (τ : ComposableArrows (Fin 2) n),
          (D.comap (Prod.sectR j (Fin 2))).simplex τ = value φ₀ ((Functor.const _).obj j) := by
  constructor
  · rintro ⟨K, h₀, h₁, h₂⟩
    have hD := toMap_ofMap (nerve.toCylinder J ≫ K)
    refine ⟨ofMap (nerve.toCylinder J ≫ K), ?_, ?_, fun {n} τ => ?_⟩
    · ext n σ
      refine (ConcreteCategory.congr_hom (congr_app hD n) (σ ⋙ Prod.sectL J 0)).trans ?_
      exact ConcreteCategory.congr_hom (congr_app h₀ n) σ
    · ext n σ
      refine (ConcreteCategory.congr_hom (congr_app hD n) (σ ⋙ Prod.sectL J 1)).trans ?_
      exact ConcreteCategory.congr_hom (congr_app h₁ n) σ
    · refine (ConcreteCategory.congr_hom (congr_app hD (op ⦋n⦌))
        (τ ⋙ Prod.sectR j (Fin 2))).trans ?_
      let x : ((Subcomplex.ofSimplex (X := nerve J) (n := 0) (ComposableArrows.mk₀ j)) :
          SSet).obj (op ⦋n⦌) := ⟨(Functor.const _).obj j,
        (Subcomplex.mem_ofSimplex_obj_iff (X := nerve J) _ _).2
          ⟨SimplexCategory.const _ _ 0, rfl⟩⟩
      exact ConcreteCategory.congr_hom (congr_app h₂ (op ⦋n⦌))
        ((x, stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
          ⟨τ.obj, fun _ _ h => leOfHom (τ.map (homOfLE h))⟩)) : _ × _)
  · rintro ⟨D, h₀, h₁, h₂⟩
    refine ⟨nerve.ofCylinder J ≫ D.toMap, ?_, ?_, ?_⟩
    · rw [← h₀]
      ext n σ
      rfl
    · rw [← h₁]
      ext n σ
      rfl
    · ext n ⟨⟨x, hx⟩, s⟩
      obtain ⟨f, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
      exact h₂ (stdSimplex.asOrderHom s).monotone.functor

end TensorCat.BimodClass.NerveData

end
