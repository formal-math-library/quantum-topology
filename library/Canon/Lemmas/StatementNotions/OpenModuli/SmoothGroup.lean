/-
Groups with smooth families.
-/
import Canon.Lemmas.StableMappingClass.Classifying.SimplexPoint

/-!
# Groups with smooth families

A group can have a notion of smooth families over vector spaces, and with it one of smooth families
over extended simplices.

## Main definitions

* `StatementNotions.OpenModuli.SmoothGroup`.
* `StatementNotions.OpenModuli.SmoothGroup.IsSimplex`.
-/

open Set Function HigherBord StableMappingClass.Classifying
open scoped ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

/-- A notion of smooth families of elements of a group over vector spaces. -/
structure SmoothGroup (G : Type*) [Group G] where
  /-- The smooth families. -/
  IsFamily : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V], (V → G) → Prop
  /-- The unit is a smooth family. -/
  one : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V], IsFamily (1 : V → G)
  /-- Smooth families have smooth reparametrisations. -/
  comp : ∀ {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f : V → G} {σ : W → V}, IsFamily f → ContDiff ℝ ∞ σ →
      IsFamily fun w => f (σ w)
  /-- Products of smooth families are smooth. -/
  mul : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : V → G}, IsFamily f →
    IsFamily g → IsFamily fun v => f v * g v
  /-- Inverses of smooth families are smooth. -/
  inv : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → G}, IsFamily f →
    IsFamily fun v => (f v)⁻¹

namespace SmoothGroup

variable {G : Type*} [Group G] (𝒢 : SmoothGroup G) {l m : ℕ}

/-- A smooth family over the extended simplex. -/
def IsSimplex (f : ExtSimplex l → G) : Prop := 𝒢.IsFamily fun v => f (simplexPoint v)

variable {𝒢}

/-- A family over the extended simplex is restricted along a smooth map into it. -/
theorem IsSimplex.comp {f : ExtSimplex l → G} (hf : 𝒢.IsSimplex f) {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {σ : W → ExtSimplex l}
    (hσ : ContDiff ℝ ∞ fun w => (σ w).1) : 𝒢.IsFamily fun w => f (σ w) := by
  have h := 𝒢.comp hf hσ
  simpa only [simplexPoint_val] using h

/-- Pullback along a map of extended simplices. -/
theorem IsSimplex.map {f : ExtSimplex l → G} (hf : 𝒢.IsSimplex f) (θ : Fin (m + 1) → Fin (l + 1)) :
    𝒢.IsSimplex fun s => f (ExtSimplex.map θ s) :=
  hf.comp ((ExtSimplex.pushforward θ).contDiff.comp contDiff_simplexPoint)

/-- Products of families over the extended simplex. -/
theorem IsSimplex.mul {f g : ExtSimplex l → G} (hf : 𝒢.IsSimplex f) (hg : 𝒢.IsSimplex g) :
    𝒢.IsSimplex fun s => f s * g s := 𝒢.mul hf hg

/-- Inverses of families over the extended simplex. -/
theorem IsSimplex.inv {f : ExtSimplex l → G} (hf : 𝒢.IsSimplex f) :
    𝒢.IsSimplex fun s => (f s)⁻¹ := 𝒢.inv hf

/-- Every element is joined to the unit by a smooth family. -/
def IsPathConnected (𝒢 : SmoothGroup G) : Prop :=
  ∀ g : G, ∃ k : ℝ → G, 𝒢.IsFamily k ∧ k 0 = g ∧ k 1 = 1

/-- Every family which is the unit for large parameters contracts through such families. -/
def LoopsContract (𝒢 : SmoothGroup G) : Prop :=
  ∀ (n : ℕ) (k : (Fin (n + 1) → ℝ) → G), 𝒢.IsFamily k → (∃ R : ℝ, ∀ x, R ≤ ‖x‖ → k x = 1) →
    ∃ (R : ℝ) (F : ℝ × (Fin (n + 1) → ℝ) → G), 𝒢.IsFamily F ∧ (∀ x, F (0, x) = k x) ∧
      (∀ x, F (1, x) = 1) ∧ ∀ t x, R ≤ ‖x‖ → F (t, x) = 1

end SmoothGroup

end StatementNotions.OpenModuli
