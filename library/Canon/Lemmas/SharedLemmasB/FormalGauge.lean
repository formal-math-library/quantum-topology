import Canon.Lemmas.Ocneanu.DeformationGauge

/-!
# Gauges and equivalence of formal deformations

Two formal deformations of a monoidal category are equivalent exactly when a formal gauge carries
one to the other.
-/

open CategoryTheory MonoidalCategory

namespace SharedLemmasB

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- Two formal deformations are equivalent exactly when a gauge carries one to the other. -/
theorem isEquivalent_iff_exists_carries {D D' : TensorCat.FormalDeformation C} :
    D.IsEquivalent D' ↔ ∃ G : TensorCat.FormalGauge C, G.Carries D D' := by
  refine ⟨?_, fun ⟨_, h⟩ => h.isEquivalent⟩
  rintro ⟨μ, ε, hμ, hε, hn, ha, hl, hr⟩
  refine ⟨⟨μ, ε, hμ, hε, hn⟩, fun X Y Z => ?_, hl, hr⟩
  rw [TensorCat.FormalGauge.left_hom, TensorCat.FormalGauge.right_hom, Category.assoc]
  exact ha X Y Z

end SharedLemmasB
