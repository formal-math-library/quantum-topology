/-
Long deck transformations of the classes of curves make a stretch map move curves linearly.
-/
import Canon.Lemmas.Geometry.Hyperbolic.Graph.Nesting
import Canon.Lemmas.Surface.FlatCover.Scaling

/-!
# Linear displacement from long deck transformations

Let the vertices of a graph have deck transformations of a flat cover with disjoint periodic
lines for neighbours, and let an automorphism correspond to a lift which stretches the two
measures. The vertices with a deck transformation horizontally long by `ε` are then nested, as
neighbours of much longer ones have no vertical anchor, and the automorphism moves linearly.

* `Surface.FlatCover.exists_linear_le_dist`.
-/

open Set

namespace Surface.FlatCover

variable {G X W : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {D : FlatCover G X}
  {CG : SimpleGraph W} {decks : W → Set G} {Φ : X ≃ₜ X} {θ : G ≃* G} {c : ℝ}

/-- Iterated stretching of a long deck transformation of a vertex. -/
theorem exists_hLong_pow (hc : 0 < c) (hΦ : D.IsStretch Φ θ c) (e : CG ≃g CG)
    (hmap : ∀ v, ∀ γ ∈ decks v, θ γ ∈ decks (e v)) {v : W} {γ : G} (hγ : γ ∈ decks v) {H : ℝ}
    (h : D.HLong γ H) (k : ℕ) : ∃ δ ∈ decks ((e ^ k) v), D.HLong δ (c ^ k * H) := by
  induction k with
  | zero => exact ⟨γ, by simpa using hγ, by simpa using h⟩
  | succ k ih =>
    obtain ⟨δ, hδ, hl⟩ := ih
    refine ⟨θ δ, ?_, ?_⟩
    · rw [pow_succ', RelIso.mul_apply]
      exact hmap _ _ hδ
    · rw [pow_succ', mul_assoc]
      exact hl.stretch hΦ hc

/-- **Linear displacement.** -/
theorem exists_linear_le_dist (hG : CG.Connected) (e : CG ≃g CG) (hc : 1 < c)
    (hΦ : D.IsStretch Φ θ c) (hΦ' : D.rotate.IsStretch Φ.symm θ.symm c)
    (hne : ∀ v, (decks v).Nonempty) (hmap : ∀ v, ∀ γ ∈ decks v, θ γ ∈ decks (e v))
    (hmap' : ∀ v, ∀ γ ∈ decks v, θ.symm γ ∈ decks (e.symm v))
    (hdisj : ∀ v w, CG.Adj v w → ∀ α ∈ decks v, ∀ β ∈ decks w, ∃ L L' : ℝ → X,
      Continuous L ∧ Continuous L' ∧ (∀ t, L (t + 1) = α • L t) ∧
        (∀ t, L' (t + 1) = β • L' t) ∧ ∀ a : G, Disjoint (range L) ((a • ·) '' range L'))
    {ε H₀ : ℝ} (hε : 0 < ε)
    (hdich : ∀ v, ∀ γ ∈ decks v, D.HLong γ ε ∨ D.VAnchor γ ε)
    (hdich' : ∀ v, ∀ γ ∈ decks v, D.rotate.HLong γ ε ∨ D.HLong γ ε)
    (hcross : ∀ α β, D.HLong α H₀ → D.VAnchor β ε → ∀ L L' : ℝ → X, Continuous L →
      Continuous L' → (∀ t, L (t + 1) = α • L t) → (∀ t, L' (t + 1) = β • L' t) →
        ∃ a : G, (range L ∩ (a • ·) '' range L').Nonempty)
    (hbdd : ∀ v, ∃ H, ∀ γ ∈ decks v, ¬ D.HLong γ H)
    (hbdd' : ∀ v, ∃ H, ∀ γ ∈ decks v, ¬ D.rotate.HLong γ H) :
    ∃ (v : W) (a b : ℝ), 0 < a ∧ ∀ k : ℕ, a * k - b ≤ CG.dist v ((e ^ k) v) := by
  have hc0 : 0 < c := one_pos.trans hc
  set U := {v | ∃ γ ∈ decks v, D.HLong γ ε}
  have hgrow : ∀ H, ∃ k : ℕ, H ≤ c ^ k * ε := fun H => by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (H / ε) hc
    exact ⟨k, ((div_lt_iff₀ hε).1 hk).le⟩
  obtain ⟨v₀⟩ := hG.nonempty
  obtain ⟨N, hN⟩ := hgrow H₀
  have hNpos : c ^ N * ε ≤ c ^ (N + 1) * ε :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc.le N.le_succ) hε.le
  -- some vertex is in `U`, some is not
  obtain ⟨u, hu⟩ : U.Nonempty := by
    by_contra hU
    rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at hU
    obtain ⟨H, hH⟩ := hbdd' v₀
    obtain ⟨k, hk⟩ := hgrow H
    obtain ⟨γ, hγ⟩ := hne ((e ^ k) v₀)
    obtain ⟨δ, hδ, hl⟩ := exists_hLong_pow hc0 hΦ' e.symm hmap' hγ
      ((hdich' _ γ hγ).resolve_right fun h => hU _ ⟨γ, hγ, h⟩) k
    rw [show e.symm = e⁻¹ from rfl, inv_pow, ← RelIso.mul_apply, inv_mul_cancel,
      RelIso.coe_one, id] at hδ
    exact hH δ hδ (hl.mono hk)
  obtain ⟨w, hw⟩ : ∃ w, w ∉ U := by
    by_contra! hU
    obtain ⟨H, hH⟩ := hbdd v₀
    obtain ⟨k, hk⟩ := hgrow H
    obtain ⟨γ, hγ, hl⟩ := hU ((e ^ k)⁻¹ v₀)
    obtain ⟨δ, hδ, hl'⟩ := exists_hLong_pow hc0 hΦ e hmap hγ hl k
    rw [← RelIso.mul_apply, mul_inv_cancel, RelIso.coe_one, id] at hδ
    exact hH δ hδ (hl'.mono hk)
  refine SimpleGraph.exists_linear_le_dist_of_nesting hG e U N.succ_pos ?_ ?_ hu hw
  · rintro v ⟨γ, hγ, hl⟩
    exact ⟨θ γ, hmap v γ hγ, (hl.stretch hΦ hc0).mono (le_mul_of_one_le_left hε.le hc.le)⟩
  · rintro v ⟨γ, hγ, hl⟩ x hx
    obtain ⟨α, hα, hαl⟩ := exists_hLong_pow hc0 hΦ e hmap hγ hl (N + 1)
    obtain ⟨β, hβ⟩ := hne x
    refine ⟨β, hβ, (hdich x β hβ).resolve_right fun han => ?_⟩
    obtain ⟨L, L', hL, hL', hLα, hLβ, hd⟩ := hdisj _ _ hx α hα β hβ
    obtain ⟨a, ha⟩ := hcross α β (hαl.mono (hN.trans hNpos)) han L L' hL hL' hLα hLβ
    exact Set.not_disjoint_iff_nonempty_inter.2 ha (hd a)

end Surface.FlatCover
