/-
The signed counts of a model of the surgery triangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.GenericAssembly
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.SignRule

/-!
# Signed models of the surgery triangle

In a model of the surgery triangle the generators of the pair `(0, 2)` are copies of those of
`(0, 1)` and `(0, 3)`.  With signs the tops of the upper pairs are cycles with product zero, and the
triangles from each generator to its copy count a unit.

## Main definition

* `RefinedNotions.SignedNaturality.SignRule.IsSurgeryModel`: the signed counts of a model.
-/

open HeegaardFloer FloerAnalysis
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {M : MultiDiagram 4}

/-- The signed counts of a model of the surgery triangle at regular paths `J`: the tops `θ` and `θ'`
are cycles with product zero, and each generator has a unit to its copy. -/
structure SignRule.IsSurgeryModel (σ : SignRule M.Surface M.d) (m : Fin M.k)
    (Δ : MultiAnalyticData M) (J : Fin 4 → Fin 4 → M.PathOn) (θ : M.Generator 1 2)
    (θ' : M.Generator 2 3) (g : M.Generator 0 1 ⊕ M.Generator 0 3 ≃ M.Generator 0 2) : Prop where
  /-- The paths are regular. -/
  path (i j : Fin 4) (h : i < j) : Δ.IsRegularPath 3 i j h.ne (J i j)
  /-- The first top is a cycle. -/
  cycle₁₂ (x : M.Generator 1 2) : σ.discs m (J 1 2) θ x = 0
  /-- The second top is a cycle. -/
  cycle₂₃ (x : M.Generator 2 3) : σ.discs m (J 2 3) θ' x = 0
  /-- The product of the tops is zero. -/
  product : ∃ K, Δ.IsRegularFamily 3 J 1 2 3 K ∧ ∀ v : M.Generator 1 3, σ.triangles m K θ θ' v = 0
  /-- The triangles from the generators of the first pair to their copies. -/
  first : ∃ K, Δ.IsRegularFamily 3 J 0 1 2 K ∧ ∀ x, IsUnit (σ.triangles m K x θ (g (Sum.inl x)))
  /-- The triangles from the copies to the generators of the last pair. -/
  second : ∃ K, Δ.IsRegularFamily 3 J 0 2 3 K ∧ ∀ y, IsUnit (σ.triangles m K (g (Sum.inr y)) θ' y)

end RefinedNotions.SignedNaturality
