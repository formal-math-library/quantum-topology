/-
Free homotopy of closed curves is an equivalence relation.
-/
import Canon.Lemmas.Surface.NormalCurve

/-!
# Free homotopy of closed curves

The relation `Surface.LoopHomotopic` on closed curves of period `1`, apart from its use for
framed links, so that the topology of curves does not import the skein theory.

## Main statements

* `Surface.LoopHomotopic.refl`, `Surface.LoopHomotopic.symm`, `Surface.LoopHomotopic.trans`:
  free homotopy is an equivalence relation on continuous closed curves of period `1`.
* `Surface.LoopHomotopic.comp`: it is kept by continuous maps.
* `Surface.LoopHomotopic.const_apply`: a null-homotopic closed curve is freely homotopic to the
  constant curve at each of its points.
-/

noncomputable section

namespace Surface

variable {X : Type*} [TopologicalSpace X] {γ γ' γ'' : ℝ → X}

/-- A continuous closed curve of period `1` is freely homotopic to itself. -/
theorem LoopHomotopic.refl (hγ : Continuous γ) (hp : Function.Periodic γ 1) :
    LoopHomotopic γ γ :=
  ⟨fun p => γ p.2, hγ.comp continuous_snd, fun _ => rfl, fun _ => rfl, fun _ t => hp t⟩

/-- Free homotopy of closed curves is symmetric. -/
theorem LoopHomotopic.symm (h : LoopHomotopic γ γ') : LoopHomotopic γ' γ := by
  obtain ⟨H, hH, h0, h1, hp⟩ := h
  refine ⟨fun p => H (1 - p.1, p.2), hH.comp (by fun_prop), fun t => ?_, fun t => ?_,
    fun u t => hp _ t⟩
  · simpa using h1 t
  · simpa using h0 t

/-- Free homotopy of closed curves is transitive. -/
theorem LoopHomotopic.trans (h : LoopHomotopic γ γ') (h' : LoopHomotopic γ' γ'') :
    LoopHomotopic γ γ'' := by
  obtain ⟨H, hH, h0, h1, hp⟩ := h
  obtain ⟨H', hH', h0', h1', hp'⟩ := h'
  refine ⟨fun p => if p.1 ≤ 1 / 2 then H (2 * p.1, p.2) else H' (2 * p.1 - 1, p.2), ?_,
    fun t => ?_, fun t => ?_, fun u t => ?_⟩
  · refine Continuous.if_le (hH.comp (by fun_prop)) (hH'.comp (by fun_prop)) continuous_fst
      continuous_const fun p hp2 => ?_
    have e1 : 2 * p.1 = 1 := by linarith
    show H (2 * p.1, p.2) = H' (2 * p.1 - 1, p.2)
    rw [e1, sub_self, h1, h0']
  · simp [h0]
  · have : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
    simp only [this, if_false]
    norm_num [h1']
  · by_cases hu : u ≤ 1 / 2
    · simp only [hu, if_true, hp]
    · simp only [hu, if_false, hp']

/-- A closed curve which is freely homotopic to a constant curve is freely homotopic to the
constant curve at each of its points: the homotopy moves the point along a path. -/
theorem LoopHomotopic.const_apply {x : X} (h : LoopHomotopic γ fun _ => x) (t₀ : ℝ) :
    LoopHomotopic γ fun _ => γ t₀ := by
  refine h.trans ?_
  obtain ⟨H, hH, h0, h1, -⟩ := h
  refine ⟨fun p => H (1 - p.1, t₀), hH.comp (by fun_prop), fun t => ?_, fun t => ?_,
    fun u t => rfl⟩
  · simpa using h1 t₀
  · simpa using h0 t₀

/-- The image of a free homotopy of closed curves under a continuous map. -/
theorem LoopHomotopic.comp {Y : Type*} [TopologicalSpace Y] (h : LoopHomotopic γ γ') {f : X → Y}
    (hf : Continuous f) : LoopHomotopic (f ∘ γ) (f ∘ γ') := by
  obtain ⟨H, hH, h0, h1, hp⟩ := h
  exact ⟨f ∘ H, hf.comp hH, fun t => congrArg f (h0 t), fun t => congrArg f (h1 t),
    fun u t => congrArg f (hp u t)⟩

end Surface
