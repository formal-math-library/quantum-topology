/-
The exchange of the heights of two parallel arcs of the bigon on the left edge.
-/
import Canon.Lemmas.Skein.BigonIsotopies

/-!
# Height exchange for two parallel arcs of the bigon

Two parallel arcs of the bigon, the second above the first on both edges, are isotopic to a
crossing of two arcs.  The skein relation at this crossing expresses their class in the stated
skein algebra through the class of two arcs returning to their edges, which is computed by the
trivial arc relations, and the class of two parallel arcs whose heights on the left edge are
exchanged.

## Main statement

* `Skein.Bigon.exists_heightExchange`: the resulting relation.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace Bigon

/-- **Height exchange on the left edge.**  In the stated skein algebra of the bigon, the class
of two parallel arcs with the states `η₀`, `μ₀` on the lower and `η₁`, `μ₁` on the upper arc, the
upper arc being higher on both edges, is `r²` times an element `Y η₀ η₁ μ₀ μ₁` plus `r⁻²` times
the class of two parallel arcs with the states `η₁`, `μ₀` and `η₀`, `μ₁`, of which the first is
higher on the left edge and lower on the right edge.  The element `Y η₀ η₁ μ₀ μ₁` is the class of
two arcs returning to their edges: it vanishes when `η₀ = η₁`, it vanishes when `η₀ = -`,
`η₁ = +` and `μ₀ = μ₁`, and it is `r⁻¹ r⁻¹` when `η₀ = μ₀ = -` and `η₁ = μ₁ = +`. -/
theorem exists_heightExchange (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ Y : ℤˣ → ℤˣ → ℤˣ → ℤˣ → StatedSkein orientation R r,
      (∀ η₀ η₁ μ₀ μ₁ : ℤˣ,
        StatedSkein.mk orientation R r (levelTangle ![0, 1] ![0, 1] ![0, 1] injective_levels₂
            separated_flat₂ separated_flat₂ (endLabels ![η₀, η₁] ![μ₀, μ₁])) =
          ((r ^ 2 : Rˣ) : R) • Y η₀ η₁ μ₀ μ₁ + (((r ^ 2)⁻¹ : Rˣ) : R) •
            StatedSkein.mk orientation R r (levelTangle ![0, 1] ![1, 0] ![0, 1] injective_levels₂
              separated_twist₂ separated_flat₂ (endLabels ![η₁, η₀] ![μ₀, μ₁]))) ∧
      (∀ s μ₀ μ₁ : ℤˣ, Y s s μ₀ μ₁ = 0) ∧ (∀ s : ℤˣ, Y (-1) 1 s s = 0) ∧
      Y (-1) 1 (-1) 1 = ((r⁻¹ : Rˣ) : R) • ((r⁻¹ : Rˣ) : R) • 1 := by
  have hmk : ∀ T T' : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ,
      (Quot.mk _ T : StatedTangle.Class ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ) = Quot.mk _ T' →
      StatedSkein.mk orientation R r T = StatedSkein.mk orientation R r T' := by
    intro T T' h
    unfold StatedSkein.mk
    rw [h]
  have hY : ∀ σ : Fin 2 → Bool → ℤˣ, StatedSkein.mk orientation R r (zeroTangle σ) =
      StatedSkein.mk orientation R r (capTangle (zeroLabels σ)) := fun σ =>
    hmk _ _ (mk_zeroTangle σ)
  refine ⟨fun η₀ η₁ μ₀ μ₁ =>
    StatedSkein.mk orientation R r (zeroTangle (endLabels ![η₀, η₁] ![μ₀, μ₁])), ?_, ?_, ?_, ?_⟩
  · intro η₀ η₁ μ₀ μ₁
    have hl : inftyLabels (endLabels ![η₀, η₁] ![μ₀, μ₁]) = endLabels ![η₁, η₀] ![μ₀, μ₁] := by
      funext j b
      fin_cases j <;> cases b <;> rfl
    have key : StatedSkein.mk orientation R r (crossTangle (endLabels ![η₀, η₁] ![μ₀, μ₁])) -
        ((r ^ 2 : Rˣ) : R) •
          StatedSkein.mk orientation R r (zeroTangle (endLabels ![η₀, η₁] ![μ₀, μ₁])) -
        (((r ^ 2)⁻¹ : Rˣ) : R) •
          StatedSkein.mk orientation R r (inftyTangle (endLabels ![η₀, η₁] ![μ₀, μ₁])) = 0 :=
      (Submodule.Quotient.mk_eq_zero (statedSkeinSubmodule orientation R r)).2
        (Submodule.subset_span (Or.inl (Or.inl (Or.inl (Or.inl
          ⟨_, _, _, isSkeinTriple_crossTangle (endLabels ![η₀, η₁] ![μ₀, μ₁]), rfl⟩)))))
    rw [← hmk _ _ (mk_crossTangle (endLabels ![η₀, η₁] ![μ₀, μ₁])), ← hl,
      ← hmk _ _ (mk_inftyTangle (endLabels ![η₀, η₁] ![μ₀, μ₁]))]
    exact sub_eq_zero.1 ((sub_sub _ _ _).symm.trans key)
  · intro s μ₀ μ₁
    change StatedSkein.mk orientation R r (zeroTangle (endLabels ![s, s] ![μ₀, μ₁])) = 0
    rw [hY]
    exact mk_capTangle_eq_zero_left R r _ rfl
  · intro s
    change StatedSkein.mk orientation R r (zeroTangle (endLabels ![-1, 1] ![s, s])) = 0
    rw [hY]
    exact mk_capTangle_eq_zero_right R r _ rfl rfl rfl
  · change StatedSkein.mk orientation R r (zeroTangle (endLabels ![-1, 1] ![-1, 1])) = _
    rw [hY]
    exact mk_capTangle_pos_neg R r _ rfl rfl rfl rfl

end Bigon

end Skein
