/-
Relations between core systems which contain isotopies and crossing changes.
-/
import Canon.Lemmas.Skein.Homotopy.FlatCrossing

/-!
# Relations between core systems

The argument that freely homotopic core systems have the same class in the skein module at
`A = -1` uses the skein module only through two facts: the two ends of a smooth family of core
systems are equivalent, and so are two systems which differ by the crossing change at a flat
crossing.  A *core relation* (`Skein.Homotopy.CoreRelation`) is a relation between numbered core
systems with these properties; the argument is made for an arbitrary core relation, and so it
applies to numbered oriented links as well.

## Main definitions

* `Skein.Homotopy.CoreRelation o`: core relations of an oriented three-manifold.
* `Skein.Homotopy.CoreRelation.skein`: skein equivalence is a core relation.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein.Homotopy

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A **core relation** on the core systems of an oriented manifold: a relation between systems
of the same number of curves which is an equivalence relation on core systems, holds between the
two ends of a smooth family of core systems, and holds between two systems which are flat
crossings of opposite signs of the same strands in one chart and agree, parameter by parameter,
outside the image of the standard ball. -/
structure CoreRelation (o : Manifold.Orientation I M) where
  /-- The relation. -/
  Rel : ∀ {n : ℕ}, (Fin n → ℝ → M) → (Fin n → ℝ → M) → Prop
  /-- The relation is reflexive. -/
  refl : ∀ {n : ℕ} (c : Fin n → ℝ → M), Rel c c
  /-- The relation is symmetric. -/
  symm : ∀ {n : ℕ} {c c' : Fin n → ℝ → M}, Rel c c' → Rel c' c
  /-- The relation is transitive through core systems. -/
  trans : ∀ {n : ℕ} {c c' c'' : Fin n → ℝ → M}, IsCoreSystem I c' → Rel c c' → Rel c' c'' →
    Rel c c''
  /-- The two ends of a family of core systems are related. -/
  of_isCoreFamily : ∀ {n : ℕ} {C : ℝ → Fin n → ℝ → M}, IsCoreFamily I C → Rel (C 0) (C 1)
  /-- A crossing change at a flat crossing relates the two systems. -/
  of_isFlatCrossing : ∀ {n : ℕ} {c c' : Fin n → ℝ → M}, IsCoreSystem I c → IsCoreSystem I c' →
    ∀ {φ : EuclideanSpace ℝ (Fin 3) → M}, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ →
      Function.Injective φ → (Manifold.Orientation.euclidean 3).Preserves o φ →
      ∀ {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ}, IsFlatCrossing c φ i₁ i₂ t₁ c₁ t₂ c₂ 1 →
        IsFlatCrossing c' φ i₁ i₂ t₁ c₁ t₂ c₂ (-1) →
        (∀ i s, c i s ∉ φ '' standardBall → c' i s = c i s) →
        (∀ i s, c' i s ∉ φ '' standardBall → c i s = c' i s) → Rel c c'

/-- Skein equivalence under an unframed linear map is a core relation. -/
def CoreRelation.skein [T2Space M] {o : Manifold.Orientation I M} (hE : Module.finrank ℝ E = 3)
    {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N] {T : SkeinModule o R (-1) →ₗ[R] N}
    (hT : IsUnframed T) : CoreRelation o where
  Rel c c' := SkeinEq T c c'
  refl _ _ _ h h' := hT h h'
  symm h := h.symm
  trans hc' h h' := SkeinEq.trans hE hc' h h'
  of_isCoreFamily hC := hT.skeinEq_of_isCoreFamily hE hC
  of_isFlatCrossing {n c c'} hc hc' {φ} hφs hφi hφo {i₁ i₂ t₁ c₁ t₂ c₂} hst hst' h h' :=
    hT.skeinEq_of_isFlatCrossing hE hc hc' hφs hφi hφo hst hst' fun _ hx =>
      ⟨fun ⟨i, s, e⟩ => ⟨i, s, (h i s (by rwa [e])).trans e⟩,
        fun ⟨i, s, e⟩ => ⟨i, s, (h' i s (by rwa [e])).trans e⟩⟩

end Skein.Homotopy
