/-
Closing functions and handle orders.
-/
import Canon.Manifold.HandleOrder
import Canon.Models.Published5.ClosingFunction.Properties

/-!
# Closing functions and handle orders

* `Published5.StandardDiagram.IsClosingFunction.exists_isHandleOrdered`: a closing function with
  distinct critical values is handle-ordered.
-/

open Filter Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published5.StandardDiagram.IsClosingFunction

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [IsManifold (𝓡 4) ∞ W] [T2Space W] [CompactSpace W] {f : W → ℝ}
  {ξ : ∀ x : W, TangentSpace (𝓡 4) x} {φ : ℝ → W → W} {b : ℝ} {X : StandardDiagram}
  {o : Manifold.Orientation (𝓡 4) W} {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin X.numHandles → ℂ × ℂ → W}

/-- A closing function with distinct critical values is handle-ordered, with any gradient-like
field whose orbits join the handles of index one and three to the extremes alone. -/
theorem exists_isHandleOrdered (h : X.IsClosingFunction o g η f b)
    (hξ : Export.Manifold.IsPseudoGradient 4 f ξ) (hφ : ∀ x, φ 0 x = x)
    (hφξ : ∀ x, IsMIntegralCurve (fun t => φ t x) ξ)
    (hinj : InjOn f {x | Manifold.IsCriticalPoint (𝓡 4) f x})
    (hlow : ∀ x q, ξ q = 0 → Manifold.morseIndexB (𝓡 4) f q = 1 → x ≠ q →
      Tendsto (fun t => φ t x) atTop (𝓝 q) →
        ∃ p, ξ p = 0 ∧ Manifold.morseIndexB (𝓡 4) f p = 0 ∧ Tendsto (fun t => φ t x) atBot (𝓝 p))
    (hhigh : ∀ x q, ξ q = 0 → Manifold.morseIndexB (𝓡 4) f q = 3 → x ≠ q →
      Tendsto (fun t => φ t x) atBot (𝓝 q) →
        ∃ p, ξ p = 0 ∧ Manifold.morseIndexB (𝓡 4) f p = 4 ∧
          Tendsto (fun t => φ t x) atTop (𝓝 p)) :
    ∃ a, Manifold.IsHandleOrdered f ξ φ a b := by
  have hz : ∀ p, ξ p = 0 → Manifold.IsCriticalPoint (𝓡 4) f p := fun p hp => by
    by_contra hc
    have h' := hξ.pos p hc
    rw [hp, map_zero] at h'
    exact lt_irrefl (0 : ℝ) h'
  have hfin : {x | Manifold.IsCriticalPoint (𝓡 4) f x ∧
      Manifold.morseIndexB (𝓡 4) f x ≤ 1}.Finite := by
    refine ((finite_of_encard_eq_coe (k := 1) h.encard_zero).union
      (encard_lt_top_iff.1 (h.encard_one.trans_lt X.dotted.toFinite.encard_lt_top))).subset
        fun x hx => ?_
    rcases (show Manifold.morseIndexB (𝓡 4) f x = 0 ∨ Manifold.morseIndexB (𝓡 4) f x = 1 by
      have := hx.2; omega) with h1 | h1
    exacts [Or.inl ⟨hx.1, h1⟩, Or.inr ⟨hx.1, h1⟩]
  have hfin' : {x | Manifold.IsCriticalPoint (𝓡 4) f x ∧
      Manifold.morseIndexB (𝓡 4) f x = 2}.Finite := h.setOf_two ▸ finite_range _
  obtain ⟨a, ha, hab⟩ := Order.exists_between_finsets (hfin.image f).toFinset
    (insert b (hfin'.image f).toFinset) fun x hx y hy => by
      simp only [Finite.mem_toFinset, mem_image, mem_ofPred_eq, Finset.mem_insert] at hx hy
      obtain ⟨x, hx, rfl⟩ := hx
      rcases hy with rfl | ⟨y, hy, rfl⟩
      · exact (h.lt_iff hx.1).2 (by omega)
      · exact h.lt_of_index_lt x y hx.1 hy.1 (by omega)
  simp only [Finite.mem_toFinset, mem_image, mem_ofPred_eq, Finset.mem_insert, forall_exists_index,
    and_imp, forall_eq_or_imp] at ha hab
  have huniq : ∀ i, {x | Manifold.IsCriticalPoint (𝓡 4) f x ∧
      Manifold.morseIndexB (𝓡 4) f x = i}.encard = 1 →
        ∃! p, ξ p = 0 ∧ Manifold.morseIndexB (𝓡 4) f p = i := fun i hi => by
    obtain ⟨p, hp⟩ := encard_eq_one.1 hi
    obtain ⟨h1, h2⟩ := hp.superset rfl
    exact ⟨p, ⟨hξ.eq_zero p h1, h2⟩, fun q hq => hp.subset ⟨hz q hq.1, hq.2⟩⟩
  exact ⟨a, hξ, hφ, hφξ, hab.1, fun p hp q hq => hinj (hz p hp) (hz q hq),
    fun p hp hi => ha _ p (hz p hp) hi rfl,
    fun p hp hi => ⟨hab.2 _ p (hz p hp) hi rfl, (h.lt_iff (hz p hp)).2 hi.le⟩,
    fun p hp => h.lt_of_three_le p (hz p hp), huniq 0 h.encard_zero, huniq 4 h.encard_four, hlow,
    hhigh⟩

end Published5.StandardDiagram.IsClosingFunction

end
