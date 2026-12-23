import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositeIso
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.ParameterSegal
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.TrivialFibrationInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SegalColimits

/-!
# Composite algebras in the powers of a symmetric monoidal quasicategory

A section in the power of a symmetric monoidal quasicategory at a finite pointed set is composite
as soon as its components are.

## Main results

* `Canon.SymmetricMonoidalQuasicategory.isCompositeAlgebra_of_proj`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Canon.SymmetricMonoidalQuasicategory

variable {S : SymmetricMonoidalQuasicategory.{u}} {n : ℕ} {m : SegalGamma} {k : MultiSimplex n}

/-- A section in the value at `⟨m⟩` is composite when its components are. -/
theorem isCompositeAlgebra_of_proj
    {s : NerveSection (nerveMap (Over.forget k).op) ((S.gridDiagram n).obj m)}
    (h : ∀ β : Fin m.card,
      IsCompositeAlgebra (s.push ((S.gridDiagram n).map (SegalGamma.proj m.card β)))) :
    IsCompositeAlgebra s := by
  refine (isCompositeAlgebra_iff_cylinder s).2 fun φ x hx ↦ ?_
  let X := (SegalGamma.ofSimplices n).obj (op (MultiSimplex.one n))
  refine (S.isColimitCylinder_iff_proj (m := m.card * X.card) hx).2 fun i ↦ ?_
  obtain ⟨⟨β, c⟩, rfl⟩ := finProdFinEquiv.surjective i
  let α := ((S.gridDiagram n).map (SegalGamma.proj m.card β)).app (op (MultiSimplex.one n))
  let γ : Fin (1 * X.card) := finProdFinEquiv ((0 : Fin 1), c)
  have hy : SSet.ι₁ ≫ barMap s φ ≫ α = SSet.const (α.app _ x) :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ α) hx)).trans (SSet.const_comp _ _)
  have hβ := (isCompositeAlgebra_iff_cylinder _).1 (h β) φ (α.app _ x)
    (by rw [barMap_push]; exact hy)
  rw [barMap_push] at hβ
  have hγ := (S.isColimitCylinder_iff_proj (m := 1 * X.card) hy).1 hβ γ
  have e : α ≫ S.projMap γ = S.projMap (finProdFinEquiv (β, c)) := by
    refine (S.diagram.map_comp _ _).symm.trans (congrArg S.diagram.map ?_)
    have h₁ : (SegalGamma.ofSimplices n).map (𝟙 (op (MultiSimplex.one n))) = 𝟙 X :=
      (SegalGamma.ofSimplices n).map_id _
    refine Eq.trans ?_ ((SegalGamma.smash_map_proj_comp_proj (N := X.card) β γ).trans ?_)
    · exact congrArg (fun g ↦ SegalGamma.smash.map (X := (SegalGamma.mk m.card, X))
        (Y := (SegalGamma.mk 1, X)) (SegalGamma.proj m.card β, g) ≫ SegalGamma.proj _ γ) h₁
    · rw [show (finProdFinEquiv.symm γ).2 = c by simp [γ]]
  have hz : (S.projMap γ).app _ (α.app _ x) = (S.projMap (finProdFinEquiv (β, c))).app _ x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e _) x
  exact hz ▸ ((Category.assoc _ _ _).trans (congrArg (barMap s φ ≫ ·) e)) ▸ hγ

end Canon.SymmetricMonoidalQuasicategory
