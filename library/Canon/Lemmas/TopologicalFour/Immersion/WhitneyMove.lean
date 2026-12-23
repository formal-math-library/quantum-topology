/-
Finger moves and Whitney moves inside a parametrised neighbourhood in a four-manifold.
-/
import Canon.Lemmas.TopologicalFour.Immersion.WhitneyModel
import Canon.Lemmas.Manifold.Push

/-!
# Finger moves and Whitney moves in a parametrised neighbourhood

Let `q` parametrise, preserving orientation, an open subset of an oriented manifold by an open
subset `W` of the model four-space, and let two maps `f` and `g` lie inside this open subset in
the sheet and in a bowl.  If `W` contains the bigon, a push supported in the image of `W` removes
exactly the meetings of `f` and `g` there, the two corners of the bigon, and adds none: the Whitney
move.  If the bowl is at level `1` and `W` contains the segment, a push supported there adds
exactly two meetings: the finger move.  Whatever misses the image of `W` is fixed.

## Main results

* `TopologicalFour.Whitney.exists_isPush_whitneyMove`: the Whitney move.
* `TopologicalFour.Whitney.exists_isPush_fingerMove`: the finger move.
-/

open Set Function Filter Manifold Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace TopologicalFour.Whitney

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [IsManifold I ∞ M] [T2Space M]
  {o : Manifold.Orientation I M} {oE : _root_.Orientation ℝ Space (Fin (finrank ℝ Space))}
  {q : Space → M} {W : Set Space} {A B : Type*} {f : A → M} {g : B → M}

/-- **The Whitney move.**  If `f` and `g` lie in the sheet and in the bowl at level `-1` inside
a parametrised neighbourhood of the bigon, a push supported there removes their meetings in it
and makes no new one. -/
theorem exists_isPush_whitneyMove (hW : IsOpen W) (hbigon : bigon ⊆ W)
    (hsm : ContMDiffOn 𝓘(ℝ, Space) I ∞ q W)
    (hor : ∀ z ∈ W, (Orientation.ofModel 𝓘(ℝ, Space) oE).PreservesAt o q z) (hinj : InjOn q W)
    (hf : ∀ a, f a ∈ q '' W → f a ∈ q '' (W ∩ range sheet))
    (hg : ∀ b, g b ∈ q '' W → g b ∈ q '' (W ∩ range (bowl (-1)))) :
    ∃ Φ : M ≃ₘ⟮I, I⟯ M, IsPush o (q '' W) Φ ∧
      ∀ a b, Φ (f a) = g b ↔ f a = g b ∧ f a ∉ q '' W := by
  obtain ⟨Θ, hΘ, hoff⟩ := exists_whitneyPush hW hbigon
  obtain ⟨Φ, hΦ, hΦq⟩ := hΘ.exists_isPush oE hW hsm hor hinj
  refine ⟨Φ, hΦ, fun a b => ⟨fun h => ?_, fun h => (hΦ.eq_of_notMem h.2).trans h.1⟩⟩
  by_cases ha : f a ∈ q '' W
  · obtain ⟨_, ⟨hzW, s, rfl⟩, hz⟩ := hf a ha
    have hgb : g b ∈ q '' W := h ▸ (hΦ.mem_iff (f a)).2 ha
    obtain ⟨_, ⟨hwW, t, rfl⟩, hw⟩ := hg b hgb
    rw [← hz, ← hw, hΦq _ hzW] at h
    exact absurd (hinj (hΘ.mapsTo 1 hzW) hwW h) (hoff s t)
  · exact ⟨(hΦ.eq_of_notMem ha).symm.trans h, ha⟩

omit [FiniteDimensional ℝ F] [TopologicalSpace M] in
/-- In a parametrised neighbourhood, maps lying in the sheet and in the bowl at level `-1` meet
only at the corners of the bigon. -/
theorem eq_corner_of_meet (hinj : InjOn q W)
    (hf : ∀ a, f a ∈ q '' W → f a ∈ q '' (W ∩ range sheet))
    (hg : ∀ b, g b ∈ q '' W → g b ∈ q '' (W ∩ range (bowl (-1)))) {a : A} {b : B}
    (hab : f a = g b) (ha : f a ∈ q '' W) :
    f a = q (sheet (1, 0)) ∨ f a = q (sheet (-1, 0)) := by
  obtain ⟨_, ⟨hzW, s, rfl⟩, hz⟩ := hf a ha
  obtain ⟨_, ⟨hwW, t, rfl⟩, hw⟩ := hg b (hab ▸ ha)
  rw [← hz]
  rcases sheet_eq_bowl_iff.1 (hinj hzW hwW (hz.trans (hab.trans hw.symm))) with
    ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **The finger move.**  If `f` and `g` lie in the sheet and in the bowl at level `1` inside a
parametrised neighbourhood of the segment, so that they do not meet there, a push supported there
makes them meet in exactly the two new pairs lying over `(±ξ, 0)`.  Near every point of the sheet
it is the passage to the graph of `γ`, which meets the bowl there transversally, with opposite
signs at the two points. -/
theorem exists_isPush_fingerMove (hW : IsOpen W) (hseg : segment ⊆ W)
    (hsm : ContMDiffOn 𝓘(ℝ, Space) I ∞ q W)
    (hor : ∀ z ∈ W, (Orientation.ofModel 𝓘(ℝ, Space) oE).PreservesAt o q z) (hinj : InjOn q W)
    (hf : ∀ a, f a ∈ q '' W → f a ∈ q '' (W ∩ range sheet))
    (hg : ∀ b, g b ∈ q '' W → g b ∈ q '' (W ∩ range (bowl 1))) :
    ∃ (Φ : M ≃ₘ⟮I, I⟯ M) (γ : ℝ × ℝ × ℝ → ℝ) (ξ : ℝ), IsPush o (q '' W) Φ ∧ ContDiff ℝ ∞ γ ∧
      0 < ξ ∧
      (∀ s, sheet s ∈ W → ∀ᶠ s' in 𝓝 s, Φ (q (sheet s')) = q (movedSheet γ s')) ∧
      (∀ p : ℝ × ℝ, p = (ξ, 0) ∨ p = (-ξ, 0) → sheet p ∈ W ∧ movedSheet γ p = bowl 1 p ∧
        Surjective ((fderiv ℝ (movedSheet γ) p).coprod (fderiv ℝ (bowl 1) p))) ∧
      (∀ e : Space ≃ₗ[ℝ] (ℝ × ℝ) × (ℝ × ℝ),
        LinearMap.det (((fderiv ℝ (movedSheet γ) (ξ, 0)).coprod
            (fderiv ℝ (bowl 1) (ξ, 0))).toLinearMap ∘ₗ e.toLinearMap) *
          LinearMap.det (((fderiv ℝ (movedSheet γ) (-ξ, 0)).coprod
            (fderiv ℝ (bowl 1) (-ξ, 0))).toLinearMap ∘ₗ e.toLinearMap) < 0) ∧
      ∀ a b, Φ (f a) = g b ↔ (f a = g b ∧ f a ∉ q '' W) ∨
        (f a = q (sheet (ξ, 0)) ∧ g b = q (bowl 1 (ξ, 0))) ∨
        (f a = q (sheet (-ξ, 0)) ∧ g b = q (bowl 1 (-ξ, 0))) := by
  obtain ⟨Θ, γ, ξ, hΘ, hγ, hξ, hgerm, hmeet, htr, hsign⟩ := exists_fingerPush hW hseg
  obtain ⟨Φ, hΦ, hΦq⟩ := hΘ.exists_isPush oE hW hsm hor hinj
  have hΘs : ∀ s, Θ 1 (sheet s) = movedSheet γ s := fun s => (hgerm s).self_of_nhds
  have hnew : ∀ p : ℝ × ℝ, p = (ξ, 0) ∨ p = (-ξ, 0) → sheet p ∈ W ∧ movedSheet γ p = bowl 1 p := by
    intro p hp
    have he : movedSheet γ p = bowl 1 p :=
      (hmeet p p).2 (hp.imp (fun h => ⟨h, h⟩) fun h => ⟨h, h⟩)
    refine ⟨by_contra fun hne => ?_, he⟩
    have h := congrArg Prod.snd ((hΘ.eq_of_notMem 1 hne).symm.trans ((hΘs p).trans he))
    simp only [sheet, bowl] at h
    linarith [sq_nonneg p.1]
  have himg : ∀ p : ℝ × ℝ, p = (ξ, 0) ∨ p = (-ξ, 0) → Φ (q (sheet p)) = q (bowl 1 p) :=
    fun p hp => by rw [hΦq _ (hnew p hp).1, hΘs, (hnew p hp).2]
  refine ⟨Φ, γ, ξ, hΦ, hγ, hξ, fun s hs => ?_,
    fun p hp => ⟨(hnew p hp).1, (hnew p hp).2, htr p p (hnew p hp).2⟩, hsign,
    fun a b => ⟨fun h => ?_, ?_⟩⟩
  · have hc : ContinuousAt sheet s := by
      unfold sheet
      fun_prop
    filter_upwards [hgerm s, hc.preimage_mem_nhds (hW.mem_nhds hs)] with s' hs' hW'
    rw [hΦq _ hW', hs']
  · by_cases ha : f a ∈ q '' W
    · obtain ⟨_, ⟨hzW, s, rfl⟩, hz⟩ := hf a ha
      have hgb : g b ∈ q '' W := h ▸ (hΦ.mem_iff (f a)).2 ha
      obtain ⟨_, ⟨hwW, t, rfl⟩, hw⟩ := hg b hgb
      rw [← hz, ← hw, hΦq _ hzW] at h
      have h' := (hinj (hΘ.mapsTo 1 hzW) hwW h)
      rw [hΘs] at h'
      rw [← hz, ← hw]
      rcases (hmeet s t).1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inl ⟨(hΦ.eq_of_notMem ha).symm.trans h, ha⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact (hΦ.eq_of_notMem h2).trans h1
    · rw [h1, h2]
      exact himg _ (Or.inl rfl)
    · rw [h1, h2]
      exact himg _ (Or.inr rfl)

end TopologicalFour.Whitney
