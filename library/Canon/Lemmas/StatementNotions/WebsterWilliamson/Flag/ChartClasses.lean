import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.BaseChange
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.ClassBases

/-!
# Classes on the lines in a vector bundle over a chart

A basis of the classes on the lines in a vector bundle, over a chart, can be found on the inverse
image of the vector bundle to any quotient stack with this chart.

## Main results

* `WebsterWilliamson.QuotientStack.VectorBundle.isExtBasis_inverseImageClass_chart`
-/

universe w

open CategoryTheory Opposite Abelian StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {S₀ S : QuotientStack k} {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {φ : Map S₀ S}

namespace VectorBundle

variable {ι : Type} [Fintype ι] [DecidableEq ι] (V : VectorBundle S ι)
  (hφ : φ.IsSmooth) (p : Chart S₀ F) {κ : Type*} [Fintype κ] {β : κ → ℤ} {b : ℤ} {d : κ → ℕ}
  {n : ℕ}
  {z : ∀ i, Ext (C := Sheaf (etaleTopology V.lines F) (ModuleCat.{0} ℤ_[ℓ]))
    (constantSheaf F ℓ ∅ (β i)) (constantSheaf F ℓ ∅ b) (d i)}
  {z₀ : ∀ i, Ext (C := Sheaf (etaleTopology (V.pullback φ).lines F) (ModuleCat.{0} ℤ_[ℓ]))
    (constantSheaf F ℓ ∅ (β i)) (constantSheaf F ℓ ∅ b) (d i)}
  (hz : ∀ i, twistMap (V.isSmooth_linesMap hφ) (β i) b (d i) (z i) = z₀ i)

include hz in
/-- A basis of the classes on the lines over a chart, from the inverse image of the bundle. -/
theorem isExtBasis_inverseImageClass_chart
    (h₀ : IsExtBasis (inverseImage (V.pullback φ).isSmooth_projection ℤ_[ℓ])
      (fun i ↦ inverseImageClass (V.pullback φ).isSmooth_projection (z₀ i))
      (Sheaf.freeYoneda (etaleTopology S₀ F) p (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])) n) :
    IsExtBasis (inverseImage V.isSmooth_projection ℤ_[ℓ])
      (fun i ↦ inverseImageClass V.isSmooth_projection (z i))
      (Sheaf.freeYoneda (etaleTopology S F) ((chartMap hφ).obj p) (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]))
      n := by
  have e := V.isLocalEquivalence_toProjectors
  have e₀ := (V.pullback φ).isLocalEquivalence_toProjectors
  choose z' hz' using fun i ↦ (e.bijective_twistMap (b := β i) (b' := b) (n := d i)).2 (z i)
  have h₁ (i : κ) : twistMap e₀.isSmooth (β i) b (d i)
      (twistMap (V.isSmooth_projectorsMap hφ) (β i) b (d i) (z' i)) = z₀ i := by
    rw [← hz, ← hz']
    exact (twistMap_twistMap (V.isSmooth_projectorsMap hφ) e₀.isSmooth _).trans
      (twistMap_twistMap e.isSmooth (V.isSmooth_linesMap hφ) _).symm
  rw [isExtBasis_inverseImageClass_comp_iff (V.pullback φ).isSmooth_ofProjectors e₀.isSmooth
    (V.pullback φ).isSmooth_projection rfl h₁ (e₀.bijective_mapExtAddHom _ _ n)] at h₀
  rw [isExtBasis_inverseImageClass_comp_iff V.isSmooth_ofProjectors e.isSmooth V.isSmooth_projection
    rfl hz' (e.bijective_mapExtAddHom _ _ n)]
  exact isExtBasis_inverseImageClass_of_square hφ (V.pullback φ).isSmooth_ofProjectors
    V.isSmooth_ofProjectors (V.isSmooth_projectorsMap hφ) (.refl _) (fun _ ↦ rfl)
    (bijective_restrictExt_freeChart hφ p ∅)
    (bijective_restrictExt_freeSquare hφ (V.pullback φ).isSmooth_ofProjectors
      V.isSmooth_ofProjectors (V.isSmooth_projectorsMap hφ) (.refl _)
      ((V.pullback φ).projectorChartProjection p) (V.pullback φ).projectorAdjunction
      V.projectorAdjunction ((V.pullback φ).bijective_projectorChartProjection p)
      (V.bijective_projectorSquare hφ p) b n) h₀

end VectorBundle

end WebsterWilliamson.QuotientStack
