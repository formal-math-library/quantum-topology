/-
Labels seen along the edges of a plane graph are carried everywhere or nowhere.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue

/-!
# Labels along the edges of a plane graph

An edge of a labelled plane graph has a colour when it is read forwards and the dual colour when it
is read backwards. Let a homeomorphism of the plane carry one such graph onto another. Along a
connected set of points of edges it carries the colours everywhere as soon as it carries them at one
point, since it keeps or reverses the direction in which the edge is read.

## Main definitions

* `Skein.WebDrawing.IsEdgePoint`: near a point a set is an arc that is read forwards and backwards.
* `Skein.WebDrawing.Meets`: labels seen from a point are carried along some points near it.

## Main results

* `Skein.WebDrawing.Meets.eventually_eq`: labels are carried along an edge.
-/

open Set Topology Filter

namespace Skein.WebDrawing

/-- A continuous injective function on an interval is strictly monotone. -/
theorem strictMonoOn_or_strictAntiOn {J : Set ℝ} (hJ : J.OrdConnected) {f : ℝ → ℝ}
    (hf : ContinuousOn f J) (hi : InjOn f J) : StrictMonoOn f J ∨ StrictAntiOn f J := by
  by_contra! h
  simp only [StrictMonoOn, StrictAntiOn, not_forall] at h
  obtain ⟨⟨x, hx, y, hy, hxy, h₁⟩, x', hx', y', hy', hxy', h₂⟩ := h
  have hsub : Icc (min x x') (max y y') ⊆ J := hJ.out
    (by rcases min_choice x x' with h | h <;> rw [h] <;> assumption)
    (by rcases max_choice y y' with h | h <;> rw [h] <;> assumption)
  have m₁ : x ∈ Icc (min x x') (max y y') := ⟨min_le_left _ _, hxy.le.trans (le_max_left _ _)⟩
  have m₂ : y ∈ Icc (min x x') (max y y') := ⟨(min_le_left _ _).trans hxy.le, le_max_left _ _⟩
  have m₃ : x' ∈ Icc (min x x') (max y y') := ⟨min_le_right _ _, hxy'.le.trans (le_max_right _ _)⟩
  have m₄ : y' ∈ Icc (min x x') (max y y') := ⟨(min_le_right _ _).trans hxy'.le, le_max_right _ _⟩
  rcases (hf.mono hsub).strictMonoOn_of_injOn_Icc' (m₁.1.trans m₁.2) (hi.mono hsub) with h | h
  exacts [h₁ (h m₁ m₂ hxy), h₂ (h m₃ m₄ hxy')]

variable {C X : Type*} {τ : C → C} {G G' : Set ℂ} {V V' : ℂ → ℂ → Set (C ⊕ X)}

/-- Near the point `z₀` the set `G` is an arc, or the end of an arc, and from its points one sees
its colour forwards and the dual colour backwards. -/
def IsEdgePoint (τ : C → C) (G : Set ℂ) (V : ℂ → ℂ → Set (C ⊕ X)) (z₀ : ℂ) : Prop :=
  ∃ (ρ : ℂ → ℝ) (σ : ℝ → ℂ) (K : Set ℝ) (c : C), Continuous ρ ∧ Continuous σ ∧
    (∀ s, ρ (σ s) = s) ∧ IsLowerSet K ∧ (∀ᶠ z in 𝓝 z₀, z ∈ G ↔ ρ z ∈ K ∧ σ (ρ z) = z) ∧
      ∀ᶠ z in 𝓝[G] z₀, ∀ᶠ w in 𝓝[G] z,
        V z w = {a | ρ z < ρ w ∧ a = .inl c ∨ ρ w < ρ z ∧ a = .inl (τ c)}

/-- The labels seen from the point `z` are carried along some points near it. -/
def Meets (ψ : ℂ ≃ₜ ℂ) (G : Set ℂ) (V V' : ℂ → ℂ → Set (C ⊕ X)) (z : ℂ) : Prop :=
  ∃ᶠ w in 𝓝[G] z, w ≠ z ∧ V z w = V' (ψ z) (ψ w)

/-- Near a point of an edge the labels are carried everywhere or nowhere. -/
theorem IsEdgePoint.eventually (hτ : Function.Involutive τ) {ψ : ℂ ≃ₜ ℂ} (hψ : ψ '' G = G')
    {z₀ : ℂ} (hz₀ : z₀ ∈ G) (h : IsEdgePoint τ G V z₀) (h' : IsEdgePoint τ G' V' (ψ z₀)) :
    ∀ᶠ z in 𝓝[G] z₀, ∀ᶠ z' in 𝓝[G] z₀, Meets ψ G V V' z →
      Meets ψ G V V' z' ∧ ∀ᶠ w in 𝓝[G] z', V z' w = V' (ψ z') (ψ w) := by
  obtain ⟨ρ, σ, K, c, hρ, hσ, hρσ, hK, hG, hV⟩ := h
  obtain ⟨ρ', σ', K', c', hρ', hσ', -, -, hG', hV'⟩ := h'
  have hz := (hG.self_of_nhds.1 hz₀).2
  have hψt : ∀ z, Tendsto ψ (𝓝[G] z) (𝓝[G'] (ψ z)) := fun z =>
    hψ ▸ ψ.continuous.continuousWithinAt.tendsto_nhdsWithin (mapsTo_image _ _)
  have hσt : ∀ z, σ (ρ z) = z → Tendsto σ (𝓝 (ρ z)) (𝓝 z) := fun z hz => by
    conv_rhs => rw [← hz]
    exact hσ.tendsto _
  -- the position on the second arc in terms of that on the first
  let f : ℝ → ℝ := fun s => ρ' (ψ (σ s))
  have hf : Continuous f := hρ'.comp (ψ.continuous.comp hσ)
  have h₁ : ∀ᶠ s in 𝓝 (ρ z₀), s ∈ K → σ s ∈ G ∧ σ' (f s) = ψ (σ s) := by
    filter_upwards [(hσt z₀ hz).eventually hG,
      ((ψ.continuous.tendsto _).comp (hσt z₀ hz)).eventually hG'] with s h₂ h₃ hs
    have h₄ : σ s ∈ G := h₂.2 (by rw [hρσ]; exact ⟨hs, rfl⟩)
    exact ⟨h₄, (h₃.1 (hψ ▸ mem_image_of_mem ψ h₄)).2⟩
  obtain ⟨ε, hε, h₁⟩ := Metric.eventually_nhds_iff_ball.1 h₁
  let J : Set ℝ := K ∩ Ioo (ρ z₀ - ε) (ρ z₀ + ε)
  have h₁ : ∀ s ∈ J, σ s ∈ G ∧ σ' (f s) = ψ (σ s) := fun s hs =>
    h₁ s (Real.ball_eq_Ioo _ _ ▸ hs.2) hs.1
  have hi : InjOn f J := fun s hs t ht e => by
    have := (h₁ s hs).2.symm.trans ((congrArg σ' e).trans (h₁ t ht).2)
    rw [← hρσ s, ← hρσ t, ψ.injective this]
  -- the points near `z₀` and what one sees from them
  let Q (z : ℂ) : Prop := ρ z ∈ J ∧ σ (ρ z) = z
  have hQ : ∀ᶠ z in 𝓝[G] z₀, Q z := by
    have h₂ : ∀ᶠ z in 𝓝 z₀, ρ z ∈ Ioo (ρ z₀ - ε) (ρ z₀ + ε) :=
      hρ.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [nhdsWithin_le_nhds hG, nhdsWithin_le_nhds h₂, self_mem_nhdsWithin]
      with z h₃ h₄ h₅
    exact ⟨⟨(h₃.1 h₅).1, h₄⟩, (h₃.1 h₅).2⟩
  let P (z : ℂ) : Prop := Q z ∧ ∀ᶠ w in 𝓝[G] z, Q w ∧
    V z w = {a | ρ z < ρ w ∧ a = .inl c ∨ ρ w < ρ z ∧ a = .inl (τ c)} ∧
    V' (ψ z) (ψ w) =
      {a | f (ρ z) < f (ρ w) ∧ a = .inl c' ∨ f (ρ w) < f (ρ z) ∧ a = .inl (τ c')}
  have hP : ∀ᶠ z in 𝓝[G] z₀, P z := by
    filter_upwards [hQ, eventually_eventually_nhdsWithin.2 hQ, hV, (hψt z₀).eventually hV']
      with z h₂ h₃ h₄ h₅
    refine ⟨h₂, ?_⟩
    filter_upwards [h₃, h₄, (hψt z).eventually h₅] with w h₆ h₇ h₈
    refine ⟨h₆, h₇, ?_⟩
    simp only [f]
    rw [h₈, h₂.2, h₆.2]
  have hne : ∀ z, Q z → ∃ᶠ w in 𝓝[G] z, w ≠ z := fun z ⟨h₂, h₃⟩ => by
    have h₄ : Tendsto σ (𝓝[<] (ρ z)) (𝓝[G] z) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(hσt z h₃).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT h₂.2.1] with s hs hs'
      exact (h₁ s ⟨hK hs.le h₂.1, hs'.1, hs'.2.trans h₂.2.2⟩).1
    refine h₄.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs e
    rw [mem_Iio, ← e, hρσ] at hs
    exact lt_irrefl _ hs
  -- the colours agree, or they do not
  obtain ⟨p, hp₁, hp₂⟩ : ∃ p : Prop, (∀ z, P z → Meets ψ G V V' z → p) ∧
      (p → ∀ z, P z → ∀ᶠ w in 𝓝[G] z, V z w = V' (ψ z) (ψ w)) := by
    have hw : ∀ {z w}, Q z → Q w → w ≠ z → ρ z < ρ w ∨ ρ w < ρ z := fun h₂ h₃ h₄ =>
      lt_or_gt_of_ne fun e => h₄ (by rw [← h₃.2, ← e, h₂.2])
    rcases strictMonoOn_or_strictAntiOn (hK.ordConnected.inter ordConnected_Ioo) hf.continuousOn hi
      with hm | hm
    · refine ⟨c = c', fun z ⟨h₂, h₃⟩ h₄ => ?_, ?_⟩
      · obtain ⟨w, ⟨h₅, h₆⟩, h₇, h₈, h₉⟩ := (h₄.and_eventually h₃).exists
        rw [h₈, h₉] at h₆
        rcases hw h₂ h₇ h₅ with h | h
        · have := (Set.ext_iff.1 h₆ (.inl c)).1 (.inl ⟨h, rfl⟩)
          simpa [hm h₂.1 h₇.1 h, (hm h₂.1 h₇.1 h).not_gt] using this
        · have := (Set.ext_iff.1 h₆ (.inl (τ c))).1 (.inr ⟨h, rfl⟩)
          simpa [hm h₇.1 h₂.1 h, (hm h₇.1 h₂.1 h).not_gt, hτ.injective.eq_iff] using this
      · rintro rfl z ⟨h₂, h₃⟩
        filter_upwards [h₃] with w ⟨h₄, h₅, h₆⟩
        rw [h₅, h₆, hm.lt_iff_lt h₂.1 h₄.1, hm.lt_iff_lt h₄.1 h₂.1]
    · refine ⟨τ c = c', fun z ⟨h₂, h₃⟩ h₄ => ?_, ?_⟩
      · obtain ⟨w, ⟨h₅, h₆⟩, h₇, h₈, h₉⟩ := (h₄.and_eventually h₃).exists
        rw [h₈, h₉] at h₆
        rcases hw h₂ h₇ h₅ with h | h
        · have := (Set.ext_iff.1 h₆ (.inl c)).1 (.inl ⟨h, rfl⟩)
          have : c = τ c' := by simpa [hm h₂.1 h₇.1 h, (hm h₂.1 h₇.1 h).not_gt] using this
          rw [this, hτ]
        · have := (Set.ext_iff.1 h₆ (.inl (τ c))).1 (.inr ⟨h, rfl⟩)
          simpa [hm h₇.1 h₂.1 h, (hm h₇.1 h₂.1 h).not_gt] using this
      · rintro rfl z ⟨h₂, h₃⟩
        filter_upwards [h₃] with w ⟨h₄, h₅, h₆⟩
        rw [h₅, h₆, hm.lt_iff_gt h₂.1 h₄.1, hm.lt_iff_gt h₄.1 h₂.1, hτ]
        exact Set.ext fun a => or_comm
  filter_upwards [hP] with z h₂
  filter_upwards [hP] with z' h₃ h₄
  have h₅ := hp₂ (hp₁ z h₂ h₄) z' h₃
  exact ⟨(hne z' h₃.1).and_eventually h₅, h₅⟩

/-- **Labels are carried along an edge.** In a connected set of points of edges they are carried
everywhere when they are carried at one point. -/
theorem Meets.eventually_eq (hτ : Function.Involutive τ) {ψ : ℂ ≃ₜ ℂ} (hψ : ψ '' G = G')
    {A : Set ℂ} (hA : IsPreconnected A) (hAG : A ⊆ G)
    (h : ∀ z ∈ A, IsEdgePoint τ G V z ∧ IsEdgePoint τ G' V' (ψ z)) {a z : ℂ} (ha : a ∈ A)
    (hz : z ∈ A) (haV : Meets ψ G V V' a) :
    Meets ψ G V V' z ∧ ∀ᶠ w in 𝓝[G] z, V z w = V' (ψ z) (ψ w) := by
  refine hA.induction₂' (fun x y => Meets ψ G V V' x → Meets ψ G V V' y ∧
    ∀ᶠ w in 𝓝[G] y, V y w = V' (ψ y) (ψ w)) (fun x hx => ?_)
    (fun x y z _ _ _ h₁ h₂ h₃ => h₂ (h₁ h₃).1) ha hz haV
  have h₁ := (h x hx).1.eventually hτ hψ (hAG hx) (h x hx).2
  refine nhdsWithin_mono x hAG ?_
  filter_upwards [h₁.self_of_nhdsWithin (hAG hx), h₁] with y h₂ h₃
  exact ⟨h₂, h₃.self_of_nhdsWithin (hAG hx)⟩

end Skein.WebDrawing
