/-
The chain map of an equivariant map of a space with balls to a space with fibres.
-/
import Canon.Lemmas.ExtendedBloch.CuspChains

/-!
# Pushing the relative complex forward

Let an equivariant map of a space with balls send every ball into one fibre of a map `q` to a set
of points, and let chains of the target be sent to a complex with simplices in one fibre going to
zero and points to their fibres. Composition is then an equivariant chain map on the complex
relative to the balls. This is how a developing map that is constant in cosets near the cusps
gives a decoration of all simplices.

## Main results

* `CuspChains.BallSystem.exists_pushChainMap`.
-/

noncomputable section

open Finsupp SingularSubdivision Set EquivariantChain

namespace CuspChains.BallSystem

variable {G H P Y X : Type*} [Group G] [TopologicalSpace H] [MulAction G H] [MulAction G P]
  [ContinuousConstSMul G H] [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
  [MulAction G X] (S : BallSystem G H P)

/-- **An equivariant map constant in fibres on the balls gives a chain map.** -/
theorem exists_pushChainMap (F : C(H, Y)) (hF : ∀ (g : G) x, F (g • x) = g • F x) (q : Y → X)
    (v : P → X) (hv : ∀ (g : G) p, v (g • p) = g • v p)
    (hball : ∀ p, ∀ x ∈ S.ball p, q (F x) = v p)
    {T : ℕ → Type*} [∀ n, AddCommGroup (T n)] [∀ n, DistribMulAction G (T n)]
    {δ : ∀ n, T (n + 1) →+ T n}
    (e : ∀ k, SChain Y k →+ T k)
    (he : ∀ k (g : G) (σ : C(Splx k, Y)), e k (single (g • σ) 1) = g • e k (single σ 1))
    (hed : ∀ k (σ : C(Splx (k + 1), Y)),
      δ k (e (k + 1) (single σ 1)) = e k (sbdry Y k (single σ 1)))
    (point : X → T 0) (hpoint : ∀ (g : G) y, point (g • y) = g • point y)
    (he₀ : ∀ σ : C(Splx 0, Y), e 0 (single σ 1) = point (q (σ (stdSimplex.vertex 0))))
    (he₁ : ∀ k (σ : C(Splx (k + 1), Y)), (∀ s t, q (σ s) = q (σ t)) →
      e (k + 1) (single σ 1) = 0) :
    ∃ Φ : ∀ k, S.Simplex k → T k, IsChainMap (G := G) S.boundary δ Φ ∧
      (∀ k σ, Φ k (.inl σ) = e k (single (F.comp σ.1) 1)) ∧
      ∀ p, Φ 0 (.inr ⟨p, rfl⟩) = point (v p) := by
  let Φ : ∀ k, S.Simplex k → T k := fun k s => match k, s with
    | k, .inl σ => e k (single (F.comp σ.1) 1)
    | 0, .inr p => point (v p.1)
    | _ + 1, .inr _ => 0
  refine ⟨Φ, ⟨fun k g s => ?_, fun k s => ?_⟩, fun k σ => by cases k <;> rfl, fun p => rfl⟩
  · rcases s with σ | ⟨p, hk⟩
    · have h : F.comp (g • σ.1) = g • F.comp σ.1 := ContinuousMap.ext fun t => hF g (σ.1 t)
      cases k <;> (show e _ (single (F.comp (g • σ.1)) 1) = g • e _ (single (F.comp σ.1) 1)
                   rw [h, he])
    · subst hk
      show point (v (g • p)) = g • point (v p)
      rw [hv, hpoint]
  · rcases s with σ | p
    · have key : ∀ τ : C(Splx k, H),
          linearCombination ℤ (Φ k) (S.reduce k τ) = e k (single (F.comp τ) 1) := fun τ => by
        by_cases h : ∀ p, ¬ range τ ⊆ S.ball p
        · rw [S.reduce_of_forall h, linearCombination_single, one_smul]
        · obtain ⟨p, hp⟩ := _root_.not_forall_not.1 h
          cases k with
          | zero =>
            rw [S.reduce_zero_of_subset hp, linearCombination_single, one_smul, he₀]
            exact congrArg point (hball p _ (hp ⟨_, rfl⟩)).symm
          | succ k =>
            rw [S.reduce_succ_of_subset hp, map_zero, he₁ k (F.comp τ) fun s t =>
              (hball p _ (hp ⟨s, rfl⟩)).trans (hball p _ (hp ⟨t, rfl⟩)).symm]
      show δ k (e (k + 1) (single (F.comp σ.1) 1)) =
        linearCombination ℤ (Φ k) (S.reduceChain k (sbdry H k (single σ.1 1)))
      rw [hed, sbdry_single, sbdry_single]
      simp only [map_sum, map_smul, reduceChain, linearCombination_single, one_smul, key,
        map_zsmul]
      rfl
    · exact absurd p.2 (Nat.succ_ne_zero k)

end CuspChains.BallSystem
