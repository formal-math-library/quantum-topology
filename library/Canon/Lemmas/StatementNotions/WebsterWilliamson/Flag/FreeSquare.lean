import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.SquareImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.FreeBaseChange

/-!
# The fibre products with a chart in a square of quotient stacks

Let a smooth affine map of quotient stacks have a base change to a further quotient stack. The fibre
product of a chart of this stack with the base change is also the fibre product of its image with
the map. So both have the same cohomology.

## Main definitions

* `WebsterWilliamson.QuotientStack.freeSquare`: the map of free sheaves.

## Main results

* `WebsterWilliamson.QuotientStack.bijective_restrictExt_freeSquare`: both have the same cohomology.
-/

universe w

open CategoryTheory Opposite Abelian StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {S₀ S T₀ T : QuotientStack k} {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] {φ : Map S₀ S} (hφ : φ.IsSmooth) {π₀ : Map T₀ S₀}
  (hπ₀ : π₀.IsSmooth) {π : Map T S} (hπ : π.IsSmooth) {a : Map T₀ T} (ha : a.IsSmooth)
  (t : (π.comp a).Translation (φ.comp π₀))

section Hom

variable {p : Chart S₀ F} {r : Chart T₀ F} (e : (chartMap hπ₀).obj r ⟶ p)

/-- The image of a morphism to a chart in a square of quotient stacks. -/
def squareHom : (chartMap hπ).obj ((chartMap ha).obj r) ⟶ (chartMap hφ).obj p :=
  (t.chartMapIso F (hπ.comp ha) (hφ.comp hπ₀)).hom.app r ≫ (chartMap hφ).map e

theorem translation_squareHom : (squareHom hφ hπ₀ hπ ha t e).translation =
    φ.onGroup r.ring e.translation * t.elem r.point :=
  congrArg (· * t.elem r.point) (mapGroup_id (φ.onGroup r.ring e.translation))

/-- The image of a morphism represents morphisms if its point is universal. -/
theorem bijective_squareHom (hp : e.power = 0) (hl : p.level ≤ r.level) {u : S.Group r.ring}
    (hu : φ.onGroup r.ring e.translation * t.elem r.point = u)
    (h : ∀ {C : Type} [CommRing C] [Algebra k C] (f : p.ring →ₐ[k] C) (x : T.Points C)
      (g : S.Group C), g • π.onPoints x = mapPoint f (φ.onPoints p.point) →
        ∃! σ : (r.ring →ₐ[k] C) × T.Group C, σ.1.comp e.algHom = f ∧
          σ.2 • x = mapPoint σ.1 (a.onPoints r.point) ∧
            mapGroup σ.1 u * π.onGroup C σ.2 = g)
    (q : Chart T F) : Function.Bijective fun f : q ⟶ (chartMap ha).obj r ↦
      (chartMap hπ).map f ≫ squareHom hφ hπ₀ hπ ha t e := by
  refine bijective_map_comp_of_existsUnique (e := squareHom hφ hπ₀ hπ ha t e)
    ((zero_add _).trans hp) hl (fun f x g hg ↦ ?_) q
  rw [translation_squareHom, hu]
  exact h f x g hg

end Hom

variable {ℓ : ℕ} [Fact ℓ.Prime] (p : Chart S₀ F)

variable (ℓ) in
/-- The free sheaf of a chart in a square of quotient stacks. -/
def freeSquare : (inverseImage hπ₀ ℤ_[ℓ]).obj
    (Sheaf.freeYoneda (etaleTopology S₀ F) p (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])) ⟶
      (inverseImage ha ℤ_[ℓ]).obj ((inverseImage hπ ℤ_[ℓ]).obj
        (Sheaf.freeYoneda (etaleTopology S F) ((chartMap hφ).obj p) (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]))) :=
  (inverseImage hπ₀ ℤ_[ℓ]).map (freeChart hφ ℤ_[ℓ] p) ≫ (squareIso F ℓ hφ hπ₀ hπ ha t).hom.app _

variable {p} {r : Chart T₀ F} (e : (chartMap hπ₀).obj r ⟶ p)

theorem freeSquare_app_chartSection :
    (freeSquare hφ hπ₀ hπ ha t ℓ p).hom.app (op r) (chartSection hπ₀ ℤ_[ℓ] e) =
      chartSection hπ ℤ_[ℓ] (squareHom hφ hπ₀ hπ ha t e) := by
  let P := Sheaf.freeYoneda (etaleTopology S F) ((chartMap hφ).obj p) (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])
  let u := (t.chartMapIso F (hπ.comp ha) (hφ.comp hπ₀)).hom.app r
  have h : chartSection hπ ℤ_[ℓ] (squareHom hφ hπ₀ hπ ha t e) =
      P.obj.map u.op (P.obj.map ((chartMap hφ).map e).op (sectionEquiv (𝟙 _))) :=
    chartSection_comp ℤ_[ℓ] u ((chartMap hφ).map e)
  rw [h]
  refine (congr($(squareIso_hom_app_app hφ hπ₀ hπ ha t P r) _)).trans ?_
  exact congrArg (P.obj.map u.op) (freeChart_app_chartSection e)

variable {v₀ : Chart S₀ F ⥤ Chart T₀ F} (adj₀ : chartMap hπ₀ ⊣ v₀) {v : Chart S F ⥤ Chart T F}
  (adj : chartMap hπ ⊣ v)
  (he₀ : ∀ q, Function.Bijective fun f : q ⟶ r ↦ (chartMap hπ₀).map f ≫ e)
  (he : ∀ q, Function.Bijective fun f : q ⟶ (chartMap ha).obj r ↦
    (chartMap hπ).map f ≫ squareHom hφ hπ₀ hπ ha t e)

include adj₀ adj he₀ he

theorem bijective_freeSquare_comp (X : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) :
    Function.Bijective fun f : (inverseImage hπ ℤ_[ℓ]).obj
      (Sheaf.freeYoneda (etaleTopology S F) ((chartMap hφ).obj p) (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])) ⟶ X ↦
        freeSquare hφ hπ₀ hπ ha t ℓ p ≫ (inverseImage ha ℤ_[ℓ]).map f := by
  refine (Function.Bijective.of_comp_iff' (bijective_app_chartSection e adj₀ he₀
    ((inverseImage ha ℤ_[ℓ]).obj X)) _).1 ?_
  refine (congrArg Function.Bijective (funext fun f ↦ ?_)).mpr
    (bijective_app_chartSection (squareHom hφ hπ₀ hπ ha t e) adj he X)
  exact congrArg (f.hom.app (op ((chartMap ha).obj r)))
    (freeSquare_app_chartSection hφ hπ₀ hπ ha t e)

variable [IsAlgClosed F] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]

/-- The cohomology of the fibre product with a chart does not depend on the quotient stack. -/
theorem bijective_restrictExt_freeSquare (b : ℤ) (n : ℕ) :
    Function.Bijective (restrictExt (inverseImage ha ℤ_[ℓ]) (freeSquare hφ hπ₀ hπ ha t ℓ p)
      (constantSheaf F ℓ ∅ b) n) :=
  bijective_restrictExt_constantSheaf ha
    (bijective_freeSquare_comp hφ hπ₀ hπ ha t e adj₀ adj he₀ he)
    (ext_inverseImage_torsionSheaf_eq_zero adj) (ext_inverseImage_torsionSheaf_eq_zero adj₀) ∅ b n

end WebsterWilliamson.QuotientStack
