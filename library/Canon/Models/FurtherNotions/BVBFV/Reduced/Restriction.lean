/-
Restriction of classes of a glued manifold to a piece and extension by zero from one.
-/
import Canon.Lemmas.FurtherNotions.BVBFV.ZeroExtension

/-!
# Restriction and extension by zero

For a manifold `M` glued from `M₁` and `M₂` the classes of `H(M, ∂₁M)` restrict to `M₁` and those of
`H(M, ∂₂M)` restrict to `M₂`.  Classes of the other piece extend by zero, and the two maps are
consecutive in the exact sequence of the gluing.

## Main definitions

* `FurtherNotions.ReducedSpace.restrictA`, `restrictB`: restriction to a piece.
* `FurtherNotions.ReducedSpace.extendA`, `extendB`: extension by zero from the other.

## Main results

* `FurtherNotions.ReducedSpace.exists_extendA_eq`, `exists_extendB_eq`: exactness.
-/

open scoped Manifold ContDiff
open Manifold Module Set Function BVBFV FurtherNotions.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.ReducedSpace

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) {p q : ℕ}

/-- Restriction `H(M, ∂₁M) → H(M₁, ∂₁M₁)` of classes to the first piece. -/
def restrictA (p : ℕ) : P.cohomologyA p →ₗ[ℝ] P₁.cohomologyA p :=
  Classical.epsilon fun r => ∀ (α : P.closedA p) (α₁ : P₁.closedA p),
    α₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 →
      r (P.classA p α) = P₁.classA p α₁

/-- Restriction `H(M, ∂₂M) → H(M₂, ∂₂M₂)` of classes to the second piece. -/
def restrictB (q : ℕ) : P.cohomologyB q →ₗ[ℝ] P₂.cohomologyB q :=
  Classical.epsilon fun r => ∀ (β : P.closedB q) (β₂ : P₂.closedB q),
    β₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 →
      r (P.classB q β) = P₂.classB q β₂

/-- The restriction of the class of a form to the first piece is the class of the restricted form.
-/
theorem restrictA_class (α : P.closedA p) (α₁ : P₁.closedA p)
    (h : α₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1) :
    restrictA G p (P.classA p α) = P₁.classA p α₁ := by
  obtain ⟨res, r, hres, hr⟩ := G.exists_restrictionA p
  exact Classical.epsilon_spec (⟨r, fun α α₁ h => (hr α).trans (congrArg _ (Subtype.ext
    (Subtype.ext ((hres α).trans h.symm))))⟩ : ∃ r, ∀ (α : P.closedA p) (α₁ : P₁.closedA p),
      α₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 →
        r (P.classA p α) = P₁.classA p α₁) α α₁ h

/-- The restriction of the class of a form to the second piece is the class of the restricted form.
-/
theorem restrictB_class (β : P.closedB q) (β₂ : P₂.closedB q)
    (h : β₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1) :
    restrictB G q (P.classB q β) = P₂.classB q β₂ := by
  obtain ⟨res, r, hres, hr⟩ := G.exists_restrictionB q
  exact Classical.epsilon_spec (⟨r, fun β β₂ h => (hr β).trans (congrArg _ (Subtype.ext
    (Subtype.ext ((hres β).trans h.symm))))⟩ : ∃ r, ∀ (β : P.closedB q) (β₂ : P₂.closedB q),
      β₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 →
        r (P.classB q β) = P₂.classB q β₂) β β₂ h

/-- A closed form relative to `∂₁M` restricts to a closed form relative to `∂₁M₁` on the first
piece. -/
theorem exists_restrictA (α : P.closedA p) : ∃ α₁ : P₁.closedA p,
    α₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 := by
  obtain ⟨res, -, hres, -⟩ := G.exists_restrictionA p
  exact ⟨res α, hres α⟩

/-- A closed form relative to `∂₂M` restricts to a closed form relative to `∂₂M₂` on the second
piece. -/
theorem exists_restrictB (β : P.closedB q) : ∃ β₂ : P₂.closedB q,
    β₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 := by
  obtain ⟨res, -, hres, -⟩ := G.exists_restrictionB q
  exact ⟨res β, hres β⟩

/-- **Extension by zero** `H(M₂, ∂₁M₂) → H(M, ∂₁M)` from the second piece. -/
def extendA (p : ℕ) : P₂.cohomologyA p →ₗ[ℝ] P.cohomologyA p :=
  Classical.epsilon fun κ => ∀ (α : P.closedA p) (α₂ : P₂.closedA p),
    pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 = 0 →
    α₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1 →
      κ (P₂.classA p α₂) = P.classA p α

/-- **Extension by zero** `H(M₁, ∂₂M₁) → H(M, ∂₂M)` from the first piece. -/
def extendB (q : ℕ) : P₁.cohomologyB q →ₗ[ℝ] P.cohomologyB q :=
  Classical.epsilon fun κ => ∀ (β : P.closedB q) (β₁ : P₁.closedB q),
    pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 = 0 →
    β₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β.1.1 →
      κ (P₁.classB q β₁) = P.classB q β

/-- The extension by zero from the second piece extends the forms by zero, and it is adjoint to the
restriction of classes relative to `∂₂M`. -/
theorem extendA_spec (p : ℕ) :
    (∀ (α : P.closedA p) (α₂ : P₂.closedA p),
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 = 0 →
      α₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1 →
      extendA G p (P₂.classA p α₂) = P.classA p α) ∧
    ∀ q, q + p = n + 1 → ∀ y x,
      classPairing P p q y (extendA G p x) = classPairing P₂ p q (restrictB G q y) x := by
  have hex : ∃ κ : P₂.cohomologyA p →ₗ[ℝ] P.cohomologyA p,
      (∀ (α : P.closedA p) (α₂ : P₂.closedA p),
        pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 = 0 →
        α₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1 →
        κ (P₂.classA p α₂) = P.classA p α) ∧
      ∀ q, q + p = n + 1 → ∀ y x,
        classPairing P p q y (κ x) = classPairing P₂ p q (restrictB G q y) x := by
    by_cases hp : p ≤ n + 1
    · obtain ⟨κ, hκ, h⟩ := exists_extensionA G (p := p) (restrictB_class G (q := n + 1 - p))
        (by omega)
      refine ⟨κ, hκ, fun q hq y x => ?_⟩
      obtain rfl : q = n + 1 - p := by omega
      exact h x y
    · exact ⟨0, fun α _ _ _ => (P.cohomologyA_eq_zero (by omega) (P.classA p α)).symm,
        fun q hq => absurd hq (by omega)⟩
  have h' := Classical.epsilon_spec (hex.imp fun _ h => h.1)
  obtain ⟨κ, hκ, h⟩ := hex
  obtain rfl : extendA G p = κ := LinearMap.ext fun x => by
    obtain ⟨y, rfl⟩ := classA_surjective P₂ _ x
    obtain ⟨α, y', hα, hy', e⟩ := exists_extension_by_zeroA G y
    exact e ▸ (h' α y' hα hy').trans (hκ α y' hα hy').symm
  exact ⟨hκ, h⟩

/-- The extension by zero from the first piece extends the forms by zero, and it is adjoint to the
restriction of classes relative to `∂₁M`. -/
theorem extendB_spec (q : ℕ) :
    (∀ (β : P.closedB q) (β₁ : P₁.closedB q),
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 = 0 →
      β₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β.1.1 →
      extendB G q (P₁.classB q β₁) = P.classB q β) ∧
    ∀ p, q + p = n + 1 → ∀ y x,
      classPairing P p q (extendB G q y) x = classPairing P₁ p q y (restrictA G p x) := by
  have hex : ∃ κ : P₁.cohomologyB q →ₗ[ℝ] P.cohomologyB q,
      (∀ (β : P.closedB q) (β₁ : P₁.closedB q),
        pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 = 0 →
        β₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β.1.1 →
        κ (P₁.classB q β₁) = P.classB q β) ∧
      ∀ p, q + p = n + 1 → ∀ y x,
        classPairing P p q (κ y) x = classPairing P₁ p q y (restrictA G p x) := by
    by_cases hq : q ≤ n + 1
    · obtain ⟨κ, hκ, h⟩ := exists_extensionB G (q := q) (restrictA_class G (p := n + 1 - q))
        (by omega)
      refine ⟨κ, hκ, fun p hp => ?_⟩
      obtain rfl : p = n + 1 - q := by omega
      exact h
    · exact ⟨0, fun β _ _ _ => (P.cohomologyB_eq_zero (by omega) (P.classB q β)).symm,
        fun p hp => absurd hp (by omega)⟩
  have h' := Classical.epsilon_spec (hex.imp fun _ h => h.1)
  obtain ⟨κ, hκ, h⟩ := hex
  obtain rfl : extendB G q = κ := LinearMap.ext fun x => by
    obtain ⟨y, rfl⟩ := classB_surjective P₁ _ x
    obtain ⟨β, y', hβ, hy', e⟩ := exists_extension_by_zeroB G y
    exact e ▸ (h' β y' hβ hy').trans (hκ β y' hβ hy').symm
  exact ⟨hκ, h⟩

/-- A form that vanishes on the first piece has the class extended by zero from its class on the
second piece. -/
theorem extendA_class (α : P.closedA p) (α₂ : P₂.closedA p)
    (h : pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 = 0)
    (h₂ : α₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1) :
    extendA G p (P₂.classA p α₂) = P.classA p α :=
  (extendA_spec G p).1 α α₂ h h₂

/-- A form that vanishes on the second piece has the class extended by zero from its class on the
first piece. -/
theorem extendB_class (β : P.closedB q) (β₁ : P₁.closedB q)
    (h : pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 = 0)
    (h₁ : β₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β.1.1) :
    extendB G q (P₁.classB q β₁) = P.classB q β :=
  (extendB_spec G q).1 β β₁ h h₁

/-- The extension by zero from the second piece is adjoint to the restriction to the second piece.
-/
theorem classPairing_extendA (h : q + p = n + 1) (y : P.cohomologyB q) (x : P₂.cohomologyA p) :
    classPairing P p q y (extendA G p x) = classPairing P₂ p q (restrictB G q y) x :=
  (extendA_spec G p).2 q h y x

/-- The extension by zero from the first piece is adjoint to the restriction to the first piece. -/
theorem classPairing_extendB (h : q + p = n + 1) (y : P₁.cohomologyB q) (x : P.cohomologyA p) :
    classPairing P p q (extendB G q y) x = classPairing P₁ p q y (restrictA G p x) :=
  (extendB_spec G q).2 p h y x

/-- A class that is extended by zero from the second piece dies on the first. -/
theorem restrictA_extendA (x : P₂.cohomologyA p) : restrictA G p (extendA G p x) = 0 := by
  obtain ⟨y, rfl⟩ := classA_surjective P₂ _ x
  obtain ⟨α, y', hα, hy', e⟩ := exists_extension_by_zeroA G y
  rw [← e, extendA_class G α y' hα hy', restrictA_class G α 0 hα.symm, map_zero]

/-- A class that is extended by zero from the first piece dies on the second. -/
theorem restrictB_extendB (y : P₁.cohomologyB q) : restrictB G q (extendB G q y) = 0 := by
  obtain ⟨z, rfl⟩ := classB_surjective P₁ _ y
  obtain ⟨β, z', hβ, hz', e⟩ := exists_extension_by_zeroB G z
  rw [← e, extendB_class G β z' hβ hz', restrictB_class G β 0 hβ.symm, map_zero]

/-- **Exactness**: a class that dies on the first piece is extended by zero from the second. -/
theorem exists_extendA_eq {x : P.cohomologyA p} (hx : restrictA G p x = 0) :
    ∃ x₂, extendA G p x₂ = x := by
  obtain ⟨α, rfl⟩ := classA_surjective P _ x
  obtain ⟨α₁, hα₁⟩ := exists_restrictA G α
  obtain ⟨θ, hθ, e⟩ := exists_inl_eq_zero G hα₁ ((restrictA_class G α α₁ hα₁).symm.trans hx)
  have hd : Manifold.extDeriv (𝓡∂ (n + 1))
      (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) θ.1.1) = 0 := by
    rw [extDeriv_pullback θ.1.2.1 G.contMDiff_fold_inr, P.extDeriv_eq_zero θ, pullback_zero]
  exact ⟨_, (extendA_class G θ ⟨⟨_, G.pullback_inr_mem_of_inl_eq_zero θ hθ⟩,
    LinearMap.mem_ker.2 hd⟩ hθ rfl).trans e⟩

/-- **Exactness**: a class that dies on the second piece is extended by zero from the first. -/
theorem exists_extendB_eq {y : P.cohomologyB q} (hy : restrictB G q y = 0) :
    ∃ y₁, extendB G q y₁ = y := by
  obtain ⟨β, rfl⟩ := classB_surjective P _ y
  obtain ⟨β₂, hβ₂⟩ := exists_restrictB G β
  obtain ⟨θ, hθ, e⟩ := exists_inr_eq_zero G hβ₂ ((restrictB_class G β β₂ hβ₂).symm.trans hy)
  have hd : Manifold.extDeriv (𝓡∂ (n + 1))
      (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) θ.1.1) = 0 := by
    rw [extDeriv_pullback θ.1.2.1 G.contMDiff_fold_inl, P.extDeriv_eq_zero θ, pullback_zero]
  exact ⟨_, (extendB_class G θ ⟨⟨_, G.pullback_inl_mem_of_inr_eq_zero θ hθ⟩,
    LinearMap.mem_ker.2 hd⟩ hθ rfl).trans e⟩

end FurtherNotions.ReducedSpace
