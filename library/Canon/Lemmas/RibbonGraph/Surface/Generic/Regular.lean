/-
Regular heights of curves and squares over a surface.
-/
import Canon.Lemmas.RibbonGraph.Surface.Generic.Path

/-!
# Regular heights

A height is regular for curves and squares in `M × ℝ` when no square reaches it and every curve
crosses it with a non-zero speed. A map that fixes the points outside a closed set and preserves
that set keeps the regularity of the heights that the set avoids, and keeps the part of the
curves and squares between two heights over an open subset of `M` over which the set already
lies there.

## Main definitions

* `RibbonGraphB.IsRegularHeight`, `RibbonGraphB.LiesOverBetween`.

## Main statements

* `RibbonGraphB.IsRegularHeight.map`, `RibbonGraphB.LiesOverBetween.map`.
* `RibbonGraphB.IsDiagramPath.isRegularHeight_level`: the heights `0` and `1` are regular along a
  path of diagrams.
-/

open Set Filter TopologicalSpace
open scoped Topology Manifold

noncomputable section

namespace RibbonGraphB

section

variable {M R K : Type*} [TopologicalSpace M] {γ : R → ℝ → M × ℝ} {κ : K → ℝ × ℝ → M × ℝ}

/-- The height `h` is regular for the curves `γ` and the squares `κ`: no square reaches it and
where a curve reaches it its height changes at a non-zero speed. -/
def IsRegularHeight (γ : R → ℝ → M × ℝ) (κ : K → ℝ × ℝ → M × ℝ) (h : ℝ) : Prop :=
  (∀ c, ∀ q ∈ unitSquare, (κ c q).2 ≠ h) ∧
    ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (γ r s).2 = h → deriv (fun y => (γ r y).2) s ≠ 0

/-- The points of the curves `γ` and the squares `κ` at heights in `[a, b]` lie over `O`. -/
def LiesOverBetween (γ : R → ℝ → M × ℝ) (κ : K → ℝ × ℝ → M × ℝ) (a b : ℝ) (O : Opens M) : Prop :=
  (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (γ r s).2 ∈ Icc a b → (γ r s).1 ∈ O) ∧
    ∀ c, ∀ q ∈ unitSquare, (κ c q).2 ∈ Icc a b → (κ c q).1 ∈ O

variable {Θ : M × ℝ → M × ℝ} {S : Set (M × ℝ)}

/-- A map that is the identity outside a closed set avoiding a regular height, and preserves this
set, keeps the height regular. -/
theorem IsRegularHeight.map {h : ℝ} (hr : IsRegularHeight γ κ h) (hγ : ∀ r, Continuous (γ r))
    (hS : IsClosed S) (hid : ∀ q ∉ S, Θ q = q) (hmaps : MapsTo Θ S S) (hh : ∀ q ∈ S, q.2 ≠ h) :
    IsRegularHeight (fun r s => Θ (γ r s)) (fun c q => Θ (κ c q)) h := by
  refine ⟨fun c q hq e => ?_, fun r s hs e => ?_⟩
  · by_cases hmem : κ c q ∈ S
    · exact hh _ (hmaps hmem) e
    · exact hr.1 c q hq (hid _ hmem ▸ e)
  · by_cases hmem : γ r s ∈ S
    · exact absurd e (hh _ (hmaps hmem))
    · have hev : (fun y => (Θ (γ r y)).2) =ᶠ[𝓝 s] fun y => (γ r y).2 := by
        filter_upwards [(hγ r).continuousAt.preimage_mem_nhds (hS.isOpen_compl.mem_nhds hmem)]
          with y hy using congrArg Prod.snd (hid _ hy)
      rw [hev.deriv_eq]
      exact hr.2 r s hs (hid _ hmem ▸ e)

/-- A map that is the identity outside a set which, between two heights, lies over `O`, and
preserves this set, keeps the part between these heights over `O`. -/
theorem LiesOverBetween.map {a b : ℝ} {O : Opens M} (h : LiesOverBetween γ κ a b O)
    (hid : ∀ q ∉ S, Θ q = q) (hmaps : MapsTo Θ S S) (hO : ∀ q ∈ S, q.2 ∈ Icc a b → q.1 ∈ O) :
    LiesOverBetween (fun r s => Θ (γ r s)) (fun c q => Θ (κ c q)) a b O := by
  refine ⟨fun r s hs e => ?_, fun c q hq e => ?_⟩
  · by_cases hmem : γ r s ∈ S
    · exact hO _ (hmaps hmem) e
    · simp only [hid _ hmem] at e ⊢
      exact h.1 r s hs e
  · by_cases hmem : κ c q ∈ S
    · exact hO _ (hmaps hmem) e
    · simp only [hid _ hmem] at e ⊢
      exact h.2 c q hq e

end

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] {Γ : RibbonGraphB}
  {U : Opens M} {γ : ℝ → Fin Γ.ribbons → ℝ → M × ℝ} {κ : ℝ → Fin Γ.coupons → ℝ × ℝ → M × ℝ}

/-- The curves of a path of diagrams are continuous at each time. -/
theorem IsDiagramPath.continuous_strand (hp : IsDiagramPath Γ U γ κ) (t : ℝ)
    (r : Fin Γ.ribbons) : Continuous (γ t r) :=
  (hp.strand_contMDiff r).continuous.comp (Continuous.prodMk_right t)

/-- A point of a curve of a path of diagrams is over `U`, and unless its height is in `(0, 1)`
this height is `0` or `1` and is crossed at a non-zero speed. -/
theorem IsDiagramPath.strand_cases (hp : IsDiagramPath Γ U γ κ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (r : Fin Γ.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (γ t r s).1 ∈ U ∧ ((γ t r s).2 ∈ Ioo (0 : ℝ) 1 ∨
      ((γ t r s).2 = 0 ∨ (γ t r s).2 = 1) ∧ deriv (fun y => (γ t r y).2) s ≠ 0) := by
  by_cases hfree : ∀ e, Γ.IsFree (r, e) → s ≠ level e
  · exact ⟨(hp.strand_mem t ht r s hs hfree).1, Or.inl (hp.strand_mem t ht r s hs hfree).2⟩
  · push Not at hfree
    obtain ⟨e, he, rfl⟩ := hfree
    obtain ⟨top, m, hm, hall⟩ := hp.free_end (r, e) he
    obtain ⟨h1, h2⟩ := hall t ht
    refine ⟨h1.symm ▸ hm, Or.inr ⟨?_, h2⟩⟩
    rw [h1]
    cases top <;> simp [level]

/-- A path of diagrams is over `U`. -/
theorem IsDiagramPath.liesOverBetween (hp : IsDiagramPath Γ U γ κ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (a b : ℝ) : LiesOverBetween (γ t) (κ t) a b U :=
  ⟨fun r _ hs _ => (hp.strand_cases ht r hs).1, fun c q hq _ => (hp.plaque_mem t ht c q hq).1⟩

/-- The heights `0` and `1` are regular along a path of diagrams. -/
theorem IsDiagramPath.isRegularHeight_level (hp : IsDiagramPath Γ U γ κ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (top : Bool) : IsRegularHeight (γ t) (κ t) (level top) := by
  have hlev : level top ∉ Ioo (0 : ℝ) 1 := by cases top <;> simp [level]
  refine ⟨fun c q hq e => hlev (e ▸ (hp.plaque_mem t ht c q hq).2), fun r s hs e => ?_⟩
  rcases (hp.strand_cases ht r hs).2 with h | h
  · exact absurd (e ▸ h) hlev
  · exact h.2

end RibbonGraphB

end
