/-
Entries of normal maps along the sides of squares.
-/
import Canon.Lemmas.MonopoleFloer.Lines.WayEntries
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Entries of normal maps along the sides of squares

Over a square of data the normal maps from one corner to another one depend on their ends only.  If
two opposite edges of the square rest, then the other two sides are the same way, with rests, and so
their maps have the same entries.  Two squares may have such a side in common.

## Main definition

* `FurtherProofs.MonopoleKnot.DataPath.HasPathWays`: normal maps over a set, and along all paths.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.HasEntry.of_square`: the other side of a square.
* `FurtherProofs.MonopoleKnot.DataPath.HasEntry.of_squares`: two squares with a side in common.
-/

open Manifold MonopoleFloer Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {V W : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Families with equal frames, directions and one-forms are equal. -/
theorem eq_of_frame_eq {P P' : DataPath Y V} (h : P.frame = P'.frame)
    (hd : P.direction = P'.direction) (hf : P.form = P'.form) : P = P' := by
  cases P
  cases P'
  subst h hd hf
  rfl

variable [ConnectedSpace Y] {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a h : ℝ} {l : Λ} {σ : SignSystem A a}
  {c c' : ℤ} {P : DataPath Y V} {P' : DataPath Y W} {C : Set V} {C' : Set W}

/-- Late data over the set `C` are joined by normal maps, and so are those over each path in `C`. -/
structure HasPathWays (P : DataPath Y V) (C : Set V) (h : ℝ)
    (lab : GradedLabel A → Set (MonopoleFloer.Field Y)) (a : ℝ) : Prop where
  hasWays : P.HasWays C h lab a
  hasWays_comp {τ : ℝ → V} (hτ : ContDiff ℝ ∞ τ) (hC : MapsTo τ (Icc 0 1) C) :
    (P.comp hτ).HasWays (Icc 0 1) h lab a

/-- **Equal paths in two families** have the same entries. -/
theorem HasEntry.of_eq (hP : P.HasPathWays C h lab a) {τ : ℝ → V} (hτ : ContDiff ℝ ∞ τ)
    (hτC : MapsTo τ (Icc 0 1) C) {τ' : ℝ → W} (hτ' : ContDiff ℝ ∞ τ')
    (hτC' : MapsTo τ' (Icc 0 1) C') (hd : P.direction = P'.direction)
    (he : ∀ u, P.frame (τ u) = P'.frame (τ' u) ∧ P.form (τ u) = P'.form (τ' u)) (hl : A l ≤ a)
    (h1 : P.HasEntry C h lab l σ (τ 0) (τ 1) c) : P'.HasEntry C' h lab l σ (τ' 0) (τ' 1) c := by
  have h2 : P.comp hτ = P'.comp hτ' :=
    eq_of_frame_eq (funext fun u => (he u).1) hd (funext fun u => (he u).2)
  refine .of_comp hτ' isCompact_Icc hτC' ?_
  rw [← h2]
  exact .comp hτ isCompact_Icc hτC hP.hasWays (hP.hasWays_comp hτ hτC) ⟨le_rfl, zero_le_one⟩
    ⟨zero_le_one, le_rfl⟩ hl h1

/-- **The other side of a square** whose edges rest. -/
theorem HasEntry.of_square {P : DataPath Y (ℝ × ℝ)} {s t : ℝ} (hst : s ≤ t)
    (hP : P.HasPathWays (Icc s t ×ˢ Icc 0 1) h lab a)
    (he : ∀ u, u = s ∨ u = t → ∀ v v', P.frame (u, v) = P.frame (u, v') ∧
      P.form (u, v) = P.form (u, v')) (hl : A l ≤ a) {v v' : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
    (hv' : v' ∈ Icc (0 : ℝ) 1) (h1 : P.HasEntry (Icc s t ×ˢ Icc 0 1) h lab l σ (s, v) (t, v) c) :
    P.HasEntry (Icc s t ×ˢ Icc 0 1) h lab l σ (s, v') (t, v') c := by
  let q := Real.smoothTransition
  let θ (u : ℝ) : ℝ := s + q (3 * u - 1) * (t - s)
  let ζ (u : ℝ) : ℝ := v + q (3 * u) * q (3 - 3 * u) * (v' - v)
  have hθ (u : ℝ) (h : u ≤ 1 / 3) : θ u = s := by
    simp [θ, q, Real.smoothTransition.zero_of_nonpos (show 3 * u - 1 ≤ 0 by linarith)]
  have hθ' (u : ℝ) (h : 2 / 3 ≤ u) : θ u = t := by
    simp [θ, q, Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * u - 1 by linarith)]
  have hζ (u : ℝ) (h : u = 0 ∨ u = 1) : ζ u = v := by
    obtain rfl | rfl := h <;> simp [ζ, q]
  have hζ' (u : ℝ) (h : 1 / 3 ≤ u) (h' : u ≤ 2 / 3) : ζ u = v' := by
    simp [ζ, q, Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * u by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ 3 - 3 * u by linarith)]
  have hq (u : ℝ) : q u ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hθC (u : ℝ) : θ u ∈ Icc s t := by
    have h2 := hq (3 * u - 1)
    exact ⟨by nlinarith [h2.1], by nlinarith [h2.2]⟩
  have hζC (u : ℝ) : ζ u ∈ Icc (0 : ℝ) 1 := by
    have h2 := hq (3 * u)
    have h3 := hq (3 - 3 * u)
    have h4 : q (3 * u) * q (3 - 3 * u) ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg h2.1 h3.1, mul_le_one₀ h2.2 h3.1 h3.2⟩
    exact ⟨by nlinarith [h4.1, h4.2, hv.1, hv'.1], by nlinarith [h4.1, h4.2, hv.2, hv'.2]⟩
  have hθs : ContDiff ℝ ∞ θ := by fun_prop
  have hζs : ContDiff ℝ ∞ ζ := by fun_prop
  have h2 := HasEntry.of_eq (P' := P) (C' := Icc s t ×ˢ Icc 0 1) hP (τ := fun u => (θ u, ζ u))
    (hθs.prodMk hζs) (fun u _ => ⟨hθC u, hζC u⟩) (τ' := fun u => (θ u, v'))
    (hθs.prodMk contDiff_const) (fun u _ => ⟨hθC u, hv'⟩) rfl (fun u => ?_) hl (σ := σ) (c := c)
  · simp only [hθ 0 (by norm_num), hθ' 1 (by norm_num), hζ 0 (.inl rfl), hζ 1 (.inr rfl)] at h2
    exact h2 h1
  · obtain h3 | h3 := le_total u (1 / 3)
    · exact he _ (.inl (hθ u h3)) _ _
    · obtain h4 | h4 := le_total u (2 / 3)
      · simp only [hζ' u h3 h4, and_self]
      · exact he _ (.inr (hθ' u h4)) _ _

/-- Equal data have the same generators. -/
theorem HasOnly.of_eq {p : V} {p' : W} (hd : P.direction = P'.direction)
    (hp : P.frame p = P'.frame p' ∧ P.form p = P'.form p') (h1 : P.HasOnly lab l σ p) :
    P'.HasOnly lab l σ p' := by
  have h2 : P.comp (σ := fun _ : ℝ => p) contDiff_const = P'.comp (σ := fun _ : ℝ => p')
      contDiff_const := eq_of_frame_eq (funext fun _ => hp.1) hd (funext fun _ => hp.2)
  have h3 : (P.comp (σ := fun _ : ℝ => p) contDiff_const).HasOnly lab l σ 0 := h1
  rw [h2] at h3
  exact h3

/-- **Two squares with one side in common.** The edges of both squares rest. -/
theorem HasEntry.of_squares {P P' : DataPath Y (ℝ × ℝ)} {s t t' : ℝ} (hst : s ≤ t) (ht : t ≤ t')
    (hP : P.HasPathWays (Icc s t ×ˢ Icc 0 1) h lab a)
    (hP' : P'.HasPathWays (Icc s t' ×ˢ Icc 0 1) h lab a) (hd : P.direction = P'.direction)
    (he : ∀ u, u = s ∨ u = t → ∀ v v', P.frame (u, v) = P.frame (u, v') ∧
      P.form (u, v) = P.form (u, v'))
    (he' : ∀ u, u = s ∨ u = t' → ∀ v v', P'.frame (u, v) = P'.frame (u, v') ∧
      P'.form (u, v) = P'.form (u, v'))
    (hs : ∀ u ∈ Icc s t, P.frame (u, 1) = P'.frame (u, 1) ∧ P.form (u, 1) = P'.form (u, 1))
    (hl : A l ≤ a) (h1 : P.HasEntry (Icc s t ×ˢ Icc 0 1) h lab l σ (s, 0) (t, 0) c)
    (h2 : P'.HasEntry (Icc s t' ×ˢ Icc 0 1) h lab l σ (t, 1) (t', 1) c')
    (h3 : P.HasOnly lab l σ (t, 0)) :
    P'.HasEntry (Icc s t' ×ˢ Icc 0 1) h lab l σ (s, 0) (t', 0) (c * c') := by
  have h4 := h1.of_square hst hP he hl ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  let θ (u : ℝ) : ℝ := s + Real.smoothTransition u * (t - s)
  have hθs : ContDiff ℝ ∞ fun u => (θ u, (1 : ℝ)) := by fun_prop
  have hθ (u : ℝ) : θ u ∈ Icc s t := by
    have h5 := Real.smoothTransition.nonneg u
    have h6 := Real.smoothTransition.le_one u
    exact ⟨by nlinarith, by nlinarith⟩
  have h5 := HasEntry.of_eq (C' := Icc s t' ×ˢ Icc 0 1) hP hθs
    (fun u _ => ⟨hθ u, zero_le_one, le_rfl⟩) hθs
    (fun u _ => ⟨Icc_subset_Icc_right ht (hθ u), zero_le_one, le_rfl⟩) hd (fun u => hs _ (hθ u)) hl
    (σ := σ) (c := c)
  simp only [θ, Real.smoothTransition.zero, Real.smoothTransition.one, zero_mul, one_mul, add_zero,
    add_sub_cancel] at h5
  have h6 : P'.HasOnly lab l σ (t, 1) :=
    (h3.of_eq rfl (he t (.inr rfl) 0 1)).of_eq hd (hs t ⟨hst, le_rfl⟩)
  exact ((h5 h4).trans hl h2 h6).of_square (hst.trans ht) hP' he' hl ⟨zero_le_one, le_rfl⟩
    ⟨le_rfl, zero_le_one⟩

end FurtherProofs.MonopoleKnot.DataPath
