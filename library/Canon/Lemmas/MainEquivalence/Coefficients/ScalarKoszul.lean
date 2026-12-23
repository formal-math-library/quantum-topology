import Canon.Lemmas.MainEquivalence.Coefficients.IteratedConeFunctor
import Canon.Lemmas.MainEquivalence.Coefficients.LineKernel

/-!
# Koszul complexes of commuting scalars

Let `R → R'` be a map of rings and `q₁, …, q_n` commuting elements of `R'` that commute with the
image of `R`. They act on complexes of `R'`-modules, linearly over `R`. The iterated cones are
complexes of `R`-modules, with the modules modulo all `q_i` in the highest degree.

## Main definitions and results

* `DerivedGeometry.scalarKoszul`: the iterated cone.
* `DerivedGeometry.nonempty_coneCompScalarKoszulIso`: one scalar after the others.
-/

universe u

noncomputable section

open CategoryTheory CochainComplex

namespace DerivedGeometry

variable {R R₁ R₂ : Type*} [Ring R] [Ring R₁] [Ring R₂]

theorem scalarTransformation_comm {ρ : R →+* R₁} {q q' : R₁} (hq : ∀ r, Commute (ρ r) q)
    (hq' : ∀ r, Commute (ρ r) q') (h : Commute q q') :
    scalarTransformation.{u} ρ q hq ≫ scalarTransformation ρ q' hq' =
      scalarTransformation ρ q' hq' ≫ scalarTransformation ρ q hq := by
  refine NatTrans.ext (funext fun N => ModuleCat.hom_ext (LinearMap.ext fun (x : N) => ?_))
  exact (smul_smul q' q x).trans ((congrArg (· • x) h.eq.symm).trans (smul_smul q q' x).symm)

/-- **The Koszul complex of commuting scalars** on complexes of modules. -/
def scalarKoszul (ρ : R →+* R₁) {n : ℕ} (q : Fin n → R₁) (hq : ∀ i r, Commute (ρ r) (q i))
    (h : ∀ i j, Commute (q i) (q j)) :
    CochainComplex (ModuleCat.{u} R₁) ℤ ⥤ CochainComplex (ModuleCat.{u} R) ℤ :=
  iteratedConeFunctor
    (fun i => NatTrans.mapHomologicalComplex (scalarTransformation ρ (q i) (hq i)) _)
    (mapHomologicalComplex_comm fun i j => scalarTransformation_comm (hq i) (hq j) (h i j))

variable {ρ : R →+* R₁} {ρ' : R₁ →+* R₂} {σ : R →+* R₂} (hσ : σ = ρ'.comp ρ) {n : ℕ}
  {q : Fin n → R₁} (hq : ∀ i r, Commute (ρ r) (q i)) (h : ∀ i j, Commute (q i) (q j)) {q₀ : R₂}
  (hq₀ : ∀ r, Commute (ρ' r) q₀) {p : Fin (n + 1) → R₂} (hp : ∀ i r, Commute (σ r) (p i))
  (h' : ∀ i j, Commute (p i) (p j))

include hσ in
/-- **The cone of one scalar followed by the Koszul complex of the others.** -/
theorem nonempty_coneCompScalarKoszulIso (hp₀ : q₀ = p 0) (hpq : ∀ i, ρ' (q i) = p i.succ) :
    Nonempty (DerivedCategory.coneComplexes (scalarTransformation.{u} ρ' q₀ hq₀) ⋙
      scalarKoszul ρ q hq h ≅ scalarKoszul σ p hp h') := by
  refine ⟨coneCompIteratedConeIso _ (fun i j => scalarTransformation_comm (hq i) (hq j) (h i j)) ≪≫
    iteratedConeFunctorIso _ _ (Functor.mapHomologicalComplexCompIso
      (ModuleCat.restrictScalarsComp' _ _ _ hσ).symm _) fun i => ?_⟩
  refine NatTrans.ext (funext fun K => HomologicalComplex.hom_ext _ _ fun l => ?_)
  refine ModuleCat.hom_ext (LinearMap.ext fun (x : K.X l) => ?_)
  induction i using Fin.cases with
  | zero => exact congrArg (· • x) hp₀
  | succ i => exact congrArg (· • x) (hpq i)

end DerivedGeometry

end
