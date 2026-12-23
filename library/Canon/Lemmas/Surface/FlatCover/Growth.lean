/-
The hypotheses of the linear displacement of a flat cover.
-/
import Canon.Lemmas.Surface.FlatCover.CompleteLeaves
import Canon.Lemmas.Surface.FlatCover.Crossing.Tails
import Canon.Lemmas.Surface.FlatCover.Displacement

/-!
# Growth under a stretch map from the dichotomy, the crossing and the bound

A flat cover stretched by `c > 1` moves linearly a graph whose vertices have
conjugacy classes, up to inversion, of deck transformations with disjoint lines for neighbours,
provided that each of them is long or has an anchor, that a long one crosses an anchored one and
that no one of them is arbitrarily long.  An anchor of the rotated structure makes long, and being
long is invariant under conjugation and inversion.

* `Surface.FlatCover.Separates.inv`, `HLong.inv`, `HLong.conj`: invariance.
* `Surface.FlatCover.hLong_of_rotate_vAnchor`: a rotated anchor.
* `Surface.FlatCover.exists_linear_le_dist_of_dichotomy`: the growth.
-/

open Complex Filter Topology Set

namespace Surface.FlatCover

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {D : FlatCover G X} {γ : G}
  {H ε : ℝ}

/-- The inverse separates what the transformation separates. -/
theorem Separates.inv {L : Set X} (h : Separates γ L) : Separates γ⁻¹ L := by
  obtain ⟨y, hy⟩ := h
  refine ⟨y, hy.mono fun k ⟨h1, h2, h3⟩ => ⟨h2, ?_⟩⟩
  rw [inv_inv]
  refine ⟨h1, fun hmem => h3 ?_⟩
  rw [← connectedComponentIn_eq hmem]
  exact mem_connectedComponentIn h2

/-- The inverse is as long. -/
theorem HLong.inv (h : D.HLong γ H) : D.HLong γ⁻¹ H := by
  obtain ⟨g, a, m₀, m₁, ha, hg, h₀, h₁, e₀, e₁, s₀, s₁⟩ := h
  exact ⟨g, a, m₀, m₁, ha, hg, h₀, h₁, e₀, e₁, s₀.inv, s₁.inv⟩

/-- A conjugate is as long. -/
theorem HLong.conj [ContinuousConstSMul G X] (h : D.HLong γ H) (a : G) :
    D.HLong (a * γ * a⁻¹) H := by
  obtain ⟨g, b, m₀, m₁, hb, hg, h₀, h₁, e₀, e₁, s₀, s₁⟩ := h
  refine ⟨fun t => a • g t, b, fun t => a • m₀ t, fun t => a • m₁ t, hb, hg.smul a, h₀.smul a,
    h₁.smul a, congrArg (a • ·) e₀, congrArg (a • ·) e₁, ?_, ?_⟩
  · have := s₀.conj a
    rwa [← range_comp] at this
  · have := s₁.conj a
    rwa [← range_comp] at this

/-- **A rotated anchor makes long.** -/
theorem hLong_of_rotate_vAnchor [T2Space X] (hε : 0 < ε) (h : D.rotate.VAnchor γ ε) :
    D.HLong γ (ε / 2) := by
  obtain ⟨g, hg, hsep⟩ := h
  rw [isVSeg_rotate] at hg
  have key : ∀ α β, α < β → Ioo α β ⊆ Icc 0 ε →
      ∃ t ∈ Ioo α β, ∃ m, D.IsVSeg m univ ∧ m 0 = g t ∧ Separates γ (range m) := by
    intro α β hαβ hsub
    obtain ⟨t, ht, m, hm, hm0⟩ : ∃ t ∈ Ioo α β, ∃ m, D.IsVSeg m univ ∧ m 0 = g t := by
      by_contra hcon
      refine Cardinal.Real.Ioo_countable_iff.not.2 (not_le.2 hαβ)
        (hg.countable_not_complete.mono ?_)
      exact fun t ht => ⟨hsub ht, fun ⟨m, hm, hm0⟩ => hcon ⟨t, ht, m, hm, hm0⟩⟩
    exact ⟨t, ht, m, hm, hm0, (hsep t (hsub ht) m (isHSeg_rotate_univ.2 hm) hm0).1⟩
  obtain ⟨t₀, ht₀, m₀, hm₀, e₀, s₀⟩ :=
    key 0 (ε / 4) (by linarith) fun t ht => ⟨ht.1.le, by linarith [ht.2]⟩
  obtain ⟨t₁, ht₁, m₁, hm₁, e₁, s₁⟩ :=
    key (3 * ε / 4) ε (by linarith) fun t ht => ⟨by linarith [ht.1], ht.2.le⟩
  refine ⟨fun u => g (u + t₀), t₁ - t₀, m₀, m₁, by linarith [ht₀.2, ht₁.1],
    hg.comp_add_const t₀ fun u hu => ⟨by linarith [hu.1, ht₀.1], by linarith [hu.2, ht₁.2]⟩,
    hm₀, hm₁, by simpa using e₀, by simpa using e₁, s₀, s₁⟩

/-- **Growth.** A flat cover stretched by `c > 1` moves some vertex linearly. -/
theorem exists_linear_le_dist_of_dichotomy {W : Type*} {CG : SimpleGraph W} {decks : W → Set G}
    {Φ : X ≃ₜ X} {θ : G ≃* G} {c : ℝ} [T2Space X] [ContinuousConstSMul G X]
    (hG : CG.Connected) (e : CG ≃g CG) (hc : 1 < c) (hΦ : D.IsStretch Φ θ c)
    (hΦ' : D.IsStretch Φ.symm θ.symm c⁻¹)
    (hne : ∀ v, (decks v).Nonempty) (hmap : ∀ v, ∀ γ ∈ decks v, θ γ ∈ decks (e v))
    (hmap' : ∀ v, ∀ γ ∈ decks v, θ.symm γ ∈ decks (e.symm v))
    (hdisj : ∀ v w, CG.Adj v w → ∀ α ∈ decks v, ∀ β ∈ decks w, ∃ L L' : ℝ → X,
      Continuous L ∧ Continuous L' ∧ (∀ t, L (t + 1) = α • L t) ∧
        (∀ t, L' (t + 1) = β • L' t) ∧ ∀ a : G, Disjoint (range L) ((a • ·) '' range L'))
    (hconj : ∀ v, ∀ γ ∈ decks v, ∀ δ ∈ decks v, ∃ j, δ = j * γ * j⁻¹ ∨ δ = j * γ⁻¹ * j⁻¹)
    (hT1 : ∀ D' : FlatCover G X, D' = D ∨ D' = D.rotate →
      ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ v, ∀ γ ∈ decks v, D'.HLong γ ε ∨ D'.VAnchor γ ε)
    (hT2 : ∀ ε > 0, ∃ H₀, ∀ α β, D.HLong α H₀ → D.VAnchor β ε → ∀ L L' : ℝ → X,
      Continuous L → Continuous L' → (∀ t, L (t + 1) = α • L t) →
        (∀ t, L' (t + 1) = β • L' t) → ∃ a : G, (range L ∩ (a • ·) '' range L').Nonempty)
    (hT3 : ∀ D' : FlatCover G X, D' = D ∨ D' = D.rotate →
      ∀ v, ∀ γ ∈ decks v, ∃ H, ¬ D'.HLong γ H) :
    ∃ (v : W) (a b : ℝ), 0 < a ∧ ∀ k : ℕ, a * k - b ≤ CG.dist v ((e ^ k) v) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := hT1 D (Or.inl rfl)
  obtain ⟨ε₂, hε₂, h₂⟩ := hT1 D.rotate (Or.inr rfl)
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  obtain ⟨H₀, hH₀⟩ := hT2 (ε / 2) (half_pos hε)
  have hstretch' : D.rotate.IsStretch Φ.symm θ.symm c := inv_inv c ▸ hΦ'.rotate
  have bound : ∀ D' : FlatCover G X, D' = D ∨ D' = D.rotate →
      ∀ v, ∃ H, ∀ γ ∈ decks v, ¬ D'.HLong γ H := by
    intro D' hD' v
    obtain ⟨δ, hδ⟩ := hne v
    obtain ⟨H, hH⟩ := hT3 D' hD' v δ hδ
    refine ⟨H, fun γ hγ h => hH ?_⟩
    obtain ⟨j, rfl | rfl⟩ := hconj v γ hγ δ hδ
    exacts [h.conj j, h.inv.conj j]
  refine exists_linear_le_dist hG e hc hΦ hstretch' hne hmap hmap' hdisj (half_pos hε)
    (fun v γ hγ => h₁ (ε / 2) ⟨half_pos hε, by linarith [min_le_left ε₁ ε₂]⟩ v γ hγ)
    (fun v γ hγ => ?_) hH₀ (bound D (Or.inl rfl)) (bound D.rotate (Or.inr rfl))
  rcases h₂ ε ⟨hε, min_le_right _ _⟩ v γ hγ with h | h
  · exact Or.inl (h.mono (half_le_self hε.le))
  · exact Or.inr (hLong_of_rotate_vAnchor hε h)

end Surface.FlatCover
