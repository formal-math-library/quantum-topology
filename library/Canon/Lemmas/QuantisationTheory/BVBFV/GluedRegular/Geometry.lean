/-
The two pieces seen from the boundary of the glued manifold.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.Restriction

/-!
# The boundary of a glued manifold inside those of the pieces

The boundary of a glued manifold is that of the pieces off the seam, and a field on it is the
pull-back of its restrictions.

## Main results

* `QuantisationTheory.BVBFV.GluedRegular.image_compl_seam₁`, `…image_compl_seam₂`
* `QuantisationTheory.BVBFV.GluedRegular.leftKind_spec`, `…rightKind_spec`
-/

open Set
open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedRegular

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) {ι : Type}

/-- The boundary of the first piece off the seam. -/
theorem image_compl_seam₁ : (Sum.inl : P₁.N → P₁.N ⊕ P₂.N) '' (range G.seam₁)ᶜ =
    range G.outer ∩ range Sum.inl := by
  rw [G.outer_spec.2.2.1]
  ext (x | x) <;> simp

/-- The boundary of the second piece off the seam. -/
theorem image_compl_seam₂ : (Sum.inr : P₂.N → P₁.N ⊕ P₂.N) '' (range G.seam₂)ᶜ =
    range G.outer ∩ range Sum.inr := by
  rw [G.outer_spec.2.2.1]
  ext (x | x) <;> simp

/-- The points of the glued boundary on the first piece form a clopen set. -/
theorem isClopen_preimage_range_inl : IsClopen (G.outer ⁻¹' range Sum.inl) :=
  ⟨isClosed_range_inl.preimage G.outer_spec.1.continuous,
    isOpen_range_inl.preimage G.outer_spec.1.continuous⟩

/-- Those on the second piece are the others. -/
theorem preimage_range_inr : G.outer ⁻¹' range Sum.inr = (G.outer ⁻¹' range Sum.inl)ᶜ := by
  rw [← preimage_compl, Set.compl_range_inl]

/-- A boundary field of a glued manifold at a point of either piece. -/
theorem restrict_apply {s : Set P.N} {s₁ : Set P₁.N} {s₂ : Set P₂.N}
    (h₁ : ∀ w y, G.outer w = Sum.inl y → w ∈ s → y ∈ s₁)
    (h₂ : ∀ w y, G.outer w = Sum.inr y → w ∈ s → y ∈ s₂) {q : ℕ} (β : formsOn P s q) (z : P.N)
    (v : Fin q → EuclideanSpace ℝ (Fin n)) :
    (∀ x, G.outer z = Sum.inl x →
      β.1 z v = (G.restrictLeft h₁ q β).1 x fun i => mfderiv (𝓡 n) (𝓡 n) G.outer z (v i)) ∧
    ∀ x, G.outer z = Sum.inr x →
      β.1 z v = (G.restrictRight h₂ q β).1 x fun i => mfderiv (𝓡 n) (𝓡 n) G.outer z (v i) := by
  have h := congrArg (fun a => a v) (congrFun (G.restrict_spec h₁ h₂ β).2 z)
  have key : ∀ (α₁ : (y : P₁.N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ)
      (α₂ : (y : P₂.N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) (p : P₁.N ⊕ P₂.N)
      (w : Fin q → EuclideanSpace ℝ (Fin n)),
      (∀ x, p = Sum.inl x → sumForm α₁ α₂ p w = α₁ x w) ∧
        ∀ x, p = Sum.inr x → sumForm α₁ α₂ p w = α₂ x w := fun α₁ α₂ p w =>
    ⟨by rintro x rfl; rfl, by rintro x rfl; rfl⟩
  exact ⟨fun x hx => h.trans ((Manifold.pullback_apply ..).trans ((key _ _ _ _).1 x hx)),
    fun x hx => h.trans ((Manifold.pullback_apply ..).trans ((key _ _ _ _).2 x hx))⟩

variable {c : FieldKind ι}

/-- **A glued field and its restriction to the first piece.** -/
theorem leftKind_spec (β : KindForms n P.N P.aPart c) :
    (∀ s, (leftKind G c β).1 (G.seam₁ s) = 0) ∧
      ∀ z x, G.outer z = Sum.inl x → ∀ v : Fin c.2.2 → EuclideanSpace ℝ (Fin n),
        β.1 z v = (leftKind G c β).1 x fun i => mfderiv (𝓡 n) (𝓡 n) G.outer z (v i) := by
  obtain ⟨_ | _, I, q⟩ := c
  · exact ⟨fun s => ((G.restrict_spec G.outer_bPart_left G.outer_bPart_right β).1 s).1,
      fun z x hx v => (restrict_apply G G.outer_bPart_left G.outer_bPart_right β z v).1 x hx⟩
  · exact ⟨fun s => ((G.restrict_spec G.outer_aPart_left G.outer_aPart_right β).1 s).1,
      fun z x hx v => (restrict_apply G G.outer_aPart_left G.outer_aPart_right β z v).1 x hx⟩

/-- **A glued field and its restriction to the second piece.** -/
theorem rightKind_spec (β : KindForms n P.N P.aPart c) :
    (∀ s, (rightKind G c β).1 (G.seam₂ s) = 0) ∧
      ∀ z x, G.outer z = Sum.inr x → ∀ v : Fin c.2.2 → EuclideanSpace ℝ (Fin n),
        β.1 z v = (rightKind G c β).1 x fun i => mfderiv (𝓡 n) (𝓡 n) G.outer z (v i) := by
  obtain ⟨_ | _, I, q⟩ := c
  · exact ⟨fun s => ((G.restrict_spec G.outer_bPart_left G.outer_bPart_right β).1 s).2,
      fun z x hx v => (restrict_apply G G.outer_bPart_left G.outer_bPart_right β z v).2 x hx⟩
  · exact ⟨fun s => ((G.restrict_spec G.outer_aPart_left G.outer_aPart_right β).1 s).2,
      fun z x hx v => (restrict_apply G G.outer_aPart_left G.outer_aPart_right β z v).2 x hx⟩

end QuantisationTheory.BVBFV.GluedRegular

end
