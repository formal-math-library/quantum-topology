/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.AngleBandFamily
import Canon.Lemmas.QuantumTrace.Unique.AngleBandGerm
import Canon.Lemmas.QuantumTrace.Unique.ChartTwist
import Canon.Lemmas.QuantumTrace.Unique.CurlDiagram
import Canon.Lemmas.QuantumTrace.Unique.WindowAngle
import Canon.Lemmas.QuantumTrace.Unique.WindowChart
import Canon.Lemmas.QuantumTrace.Unique.WindowWallChart
import Canon.Lemmas.Skein.Wall.TwistCurlThin
import Canon.Lemmas.Surface.IdealRealization.Hausdorff

/-!
# One full turn of an angle band is traded for a curl

The bands over a diagram whose transversals turn against the vertical (`Skein.IsTwistData`) are
made vertical one full turn at a time.  This file is the single step: if some component makes a
full turn, there are twist data over a diagram with one more curl whose components make one full
turn less in total, and whose thin bands are isotopic to those of the given data.

The step takes place in a window of a component which makes a full turn, off the crossings of
the diagram: the angles are first changed, without changing the numbers of full turns, so that
one full turn in the sense of the turns of the component happens along the window; the band is
replaced along the window by the full turn of a fibre chart, which is traded for the explicit
curl (`Skein.KRel.exists_thinIsotopic_curl`); the curl, a vertical ribbon, is the band with the
remaining angles over the diagram with the curl.

## Main results

* `Skein.twistTotal_lt`: one full turn less on one component lowers the total number.
* `Skein.exists_ne_zero_of_twistTotal_ne_zero`: a component which makes a full turn.
* `Skein.IsTwistData.exists_angle_window`: the two systems of angles of one step.
* `Skein.IsTwistData.exists_step`: the step.
-/

open scoped Manifold ContDiff
open Set

universe u v t

noncomputable section

namespace Skein

section Total

variable {n m : ℕ}

/-- The total number of full turns is the sum over all the components. -/
theorem twistTotal_eq_sum (kc : Fin n → ℤ) (ka : Fin m → ℤ) :
    twistTotal kc ka = ∑ k : Fin n ⊕ Fin m, (Sum.elim kc ka k).natAbs := by
  rw [Fintype.sum_sum_type]
  rfl

/-- If one component makes fewer full turns and the others as many as before, the total number
of full turns drops. -/
theorem twistTotal_lt {kc kc' : Fin n → ℤ} {ka ka' : Fin m → ℤ} (k₀ : Fin n ⊕ Fin m)
    (h₀ : (Sum.elim kc' ka' k₀).natAbs < (Sum.elim kc ka k₀).natAbs)
    (h : ∀ k, k ≠ k₀ → Sum.elim kc' ka' k = Sum.elim kc ka k) :
    twistTotal kc' ka' < twistTotal kc ka := by
  rw [twistTotal_eq_sum, twistTotal_eq_sum]
  refine Finset.sum_lt_sum (fun k _ => ?_) ⟨k₀, Finset.mem_univ _, h₀⟩
  rcases eq_or_ne k k₀ with rfl | hk
  · exact h₀.le
  · rw [h k hk]

/-- Twist data with a full turn have a component which makes a full turn. -/
theorem exists_ne_zero_of_twistTotal_ne_zero {kc : Fin n → ℤ} {ka : Fin m → ℤ}
    (hk : twistTotal kc ka ≠ 0) : ∃ k₀ : Fin n ⊕ Fin m, Sum.elim kc ka k₀ ≠ 0 := by
  by_contra hne
  refine hk ?_
  rw [twistTotal_eq_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [not_exists_not.1 hne k]
  rfl

end Total

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  {lam : Surface.IdealTriangulation S F E} {n m : ℕ}
  {g : Fin n → F} {y : Fin n → ℝ → Fin 3 → ℝ} {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ}
  {ηc φc : Fin n → ℝ → ℝ} {ηa φa : Fin m → ℝ → ℝ} {kc : Fin n → ℤ} {ka : Fin m → ℤ}

/-- **The angles of one step.**  Along a window chart of the component `k₀` of twist data, and
for an integer `ε`, there are two other systems of angles over the same diagram and heights: the
first with the same numbers of full turns, equal to `ε` times the ramp of one full turn along
the window; the second with `ε` full turns less on the component `k₀`, zero along the window;
off the inner window the two systems differ by multiples of the full turn. -/
theorem IsTwistData.exists_angle_window [Subsingleton F] (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hT : IsTwistData lam g y f x ηc ηa φc φa kc ka) {κ : ℝ × ℝ → Fin 3 → ℝ}
    {k₀ : Fin n ⊕ Fin m} {s₀ ℓ : ℝ} (hκ : IsWindowChart y x κ k₀ s₀ ℓ) (ε : ℤ) :
    ∃ (φc₁ φc₂ : Fin n → ℝ → ℝ) (φa₁ φa₂ : Fin m → ℝ → ℝ) (kc' : Fin n → ℤ) (ka' : Fin m → ℤ),
      IsTwistData lam g y f x ηc ηa φc₁ φa₁ kc ka ∧
      IsTwistData lam g y f x ηc ηa φc₂ φa₂ kc' ka' ∧
      Sum.elim kc' ka' k₀ = Sum.elim kc ka k₀ - ε ∧
      (∀ k, k ≠ k₀ → Sum.elim kc' ka' k = Sum.elim kc ka k) ∧
      (∀ u ∈ Icc (-3 : ℝ) 3, Sum.elim φc₁ φa₁ k₀ (s₀ + ℓ * u) = ε * twistRamp u) ∧
      (∀ u ∈ Icc (-3 : ℝ) 3, Sum.elim φc₂ φa₂ k₀ (s₀ + ℓ * u) = 0) ∧
      ∀ (k : Fin n ⊕ Fin m) (τ : ℝ),
        (¬∃ s' ∈ Icc (s₀ - 2 * ℓ) (s₀ + 2 * ℓ), KRel.SameParam k k₀ τ s') →
        ∃ N : ℤ, Sum.elim φc₁ φa₁ k τ = Sum.elim φc₂ φa₂ k τ + N * (2 * Real.pi) := by
  rcases k₀ with i₀ | j₀
  · obtain ⟨φ₁, φ₂, hφ₁, hφ₂, hper₁, hper₂, hwin, hoff⟩ :=
      exists_loopAngle_window (kc i₀) ε hκ.pos_scale hκ.window.1 hκ.window.2
    refine ⟨Function.update φc i₀ φ₁, Function.update φc i₀ φ₂, φa, φa,
      Function.update kc i₀ (kc i₀ - ε), ka, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine hT.of_angle h hside (fun i => ?_) (fun i τ => ?_) hT.contDiff_arcAngle
        hT.arcAngle_ends
      · rcases eq_or_ne i i₀ with rfl | hi
        · rw [Function.update_self]
          exact hφ₁
        · rw [Function.update_of_ne hi]
          exact hT.contDiff_loopAngle i
      · rcases eq_or_ne i i₀ with rfl | hi
        · simp only [Function.update_self]
          exact hper₁ τ
        · simp only [Function.update_of_ne hi]
          exact hT.loopAngle_add_one i τ
    · refine hT.of_angle h hside (fun i => ?_) (fun i τ => ?_) hT.contDiff_arcAngle
        hT.arcAngle_ends
      · rcases eq_or_ne i i₀ with rfl | hi
        · rw [Function.update_self]
          exact hφ₂
        · rw [Function.update_of_ne hi]
          exact hT.contDiff_loopAngle i
      · rcases eq_or_ne i i₀ with rfl | hi
        · simp only [Function.update_self]
          exact hper₂ τ
        · simp only [Function.update_of_ne hi]
          exact hT.loopAngle_add_one i τ
    · simp only [Sum.elim_inl, Function.update_self]
    · intro k hk
      rcases k with i | j
      · have hi : i ≠ i₀ := fun e => hk (e ▸ rfl)
        simp only [Sum.elim_inl, Function.update_of_ne hi]
      · rfl
    · intro u hu
      simp only [Sum.elim_inl, Function.update_self]
      exact (hwin u hu).1
    · intro u hu
      simp only [Sum.elim_inl, Function.update_self]
      exact (hwin u hu).2
    · intro k τ hn
      rcases k with i | j
      · rcases eq_or_ne i i₀ with rfl | hi
        · simp only [Sum.elim_inl, Function.update_self]
          refine hoff τ fun z => ?_
          by_contra hlt
          rw [not_le, abs_lt] at hlt
          exact hn ⟨τ + z, ⟨by linarith [hlt.1], by linarith [hlt.2]⟩, rfl,
            Or.inr ⟨rfl, z, rfl⟩⟩
        · exact ⟨0, by simp [Function.update_of_ne hi]⟩
      · exact ⟨0, by simp⟩
  · obtain ⟨φ₁, φ₂, δ, hδ, hφ₁, hφ₂, h0, h1, hwin, hoff⟩ :=
      exists_arcAngle_window (ka j₀) ε hκ.pos_scale hκ.window.1 hκ.window.2
    refine ⟨φc, φc, Function.update φa j₀ φ₁, Function.update φa j₀ φ₂, kc,
      Function.update ka j₀ (ka j₀ - ε), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine hT.of_angle h hside hT.contDiff_loopAngle hT.loopAngle_add_one (fun j => ?_)
        (fun j => ?_)
      · rcases eq_or_ne j j₀ with rfl | hj
        · rw [Function.update_self]
          exact hφ₁
        · rw [Function.update_of_ne hj]
          exact hT.contDiff_arcAngle j
      · rcases eq_or_ne j j₀ with rfl | hj
        · refine ⟨δ, hδ, fun τ hτ => ?_, fun τ hτ => ?_⟩
          · rw [Function.update_self]
            exact (h0 τ hτ).1
          · rw [Function.update_self]
            exact (h1 τ hτ).1
        · simp only [Function.update_of_ne hj]
          exact hT.arcAngle_ends j
    · refine hT.of_angle h hside hT.contDiff_loopAngle hT.loopAngle_add_one (fun j => ?_)
        (fun j => ?_)
      · rcases eq_or_ne j j₀ with rfl | hj
        · rw [Function.update_self]
          exact hφ₂
        · rw [Function.update_of_ne hj]
          exact hT.contDiff_arcAngle j
      · rcases eq_or_ne j j₀ with rfl | hj
        · refine ⟨δ, hδ, fun τ hτ => ?_, fun τ hτ => ?_⟩
          · rw [Function.update_self]
            exact (h0 τ hτ).2
          · rw [Function.update_self, Function.update_self]
            exact (h1 τ hτ).2
        · simp only [Function.update_of_ne hj]
          exact hT.arcAngle_ends j
    · simp only [Sum.elim_inr, Function.update_self]
    · intro k hk
      rcases k with i | j
      · rfl
      · have hj : j ≠ j₀ := fun e => hk (e ▸ rfl)
        simp only [Sum.elim_inr, Function.update_of_ne hj]
    · intro u hu
      simp only [Sum.elim_inr, Function.update_self]
      exact (hwin u hu).1
    · intro u hu
      simp only [Sum.elim_inr, Function.update_self]
      exact (hwin u hu).2
    · intro k τ hn
      rcases k with i | j
      · exact ⟨0, by simp⟩
      · rcases eq_or_ne j j₀ with rfl | hj
        · simp only [Sum.elim_inr, Function.update_self]
          refine hoff τ ?_
          by_contra hlt
          rw [not_le, abs_lt] at hlt
          exact hn ⟨τ, ⟨by linarith [hlt.1], by linarith [hlt.2]⟩, rfl, Or.inl rfl⟩
        · exact ⟨0, by simp [Function.update_of_ne hj]⟩

/-- Twist data with a full turn is traded, up to isotopy of the thin bands, for twist
data over a diagram with one more curl and one full turn less. -/
theorem IsTwistData.exists_step [Subsingleton F] (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hT : IsTwistData lam g y f x ηc ηa φc φa kc ka) (hk : twistTotal kc ka ≠ 0) :
    ∃ (y' : Fin n → ℝ → Fin 3 → ℝ) (x' : Fin m → ℝ → Fin 3 → ℝ) (ηc' φc' : Fin n → ℝ → ℝ)
      (ηa' φa' : Fin m → ℝ → ℝ) (kc' : Fin n → ℤ) (ka' : Fin m → ℤ),
      IsTwistData lam g y' f x' ηc' ηa' φc' φa' kc' ka' ∧
      twistTotal kc' ka' < twistTotal kc ka ∧
      KRel.ThinIsotopic (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ (loopAngleBands lam g y ηc φc)
        (loopAngleBands lam g y' ηc' φc') (arcAngleBands lam f x ηa φa)
        (arcAngleBands lam f x' ηa' φa') := by
  have := lam.t2Space
  -- a component which makes a full turn, and the sense `ε` of its turns
  obtain ⟨k₀, hk₀⟩ := exists_ne_zero_of_twistTotal_ne_zero hk
  obtain ⟨ε, hε, hlt⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (Sum.elim kc ka k₀ - ε).natAbs < (Sum.elim kc ka k₀).natAbs := by
    rcases lt_or_gt_of_ne hk₀ with hneg | hpos
    · exact ⟨-1, Or.inr rfl, by omega⟩
    · exact ⟨1, Or.inl rfl, by omega⟩
  have hεr : (ε : ℝ) = 1 ∨ (ε : ℝ) = -1 := by
    rcases hε with rfl | rfl <;> simp
  -- the window, its chart, and the two systems of angles
  obtain ⟨κ, s₀, ℓ, hκ⟩ := hT.isTangleDiagram.exists_isWindowChart k₀
  obtain ⟨W, e, ψ, hψ, hψκ, hcol⟩ := hκ.exists_isWallChart h hside hT.isTangleDiagram
  obtain ⟨φc₁, φc₂, φa₁, φa₂, kc', ka', hT₁, hT₂, hk', hkne, hw₁, hw₂, hoff⟩ :=
    hT.exists_angle_window h hside hκ ε
  have hℓ := hκ.pos_scale
  have hwin := hκ.window
  -- the full turn of the chart, implanted
  obtain ⟨c₁, a₁, τ₁, hτ₁, hg₁, hoff₁, hwin₁, hcore₁, hiso₁⟩ :=
    hT₁.exists_chartTwist hside hT₂ hκ hψ hψκ hεr hw₁ hw₂ hoff
  -- the full turn is traded for the curl
  have hh : ContDiff ℝ ∞ fun u : ℝ => diagramHeight ηc ηa k₀ (s₀ + ℓ * u) := by
    have haff : ContDiff ℝ ∞ fun u : ℝ => s₀ + ℓ * u :=
      contDiff_const.add (contDiff_const.mul contDiff_id)
    rcases k₀ with i₀ | j₀
    · exact (hT.contDiff_loopHeight i₀).comp haff
    · exact (hT.contDiff_arcHeight j₀).comp haff
  have hdom : Icc (s₀ + ℓ * (0 - 3)) (s₀ + ℓ * (0 + 3)) ⊆
      interior (KRel.coreDom (n := n) (m := m) k₀) := by
    rcases k₀ with i₀ | j₀
    · simp [KRel.coreDom]
    · intro s hs
      simp only [KRel.coreDom, Sum.elim_inr, interior_Icc]
      exact ⟨by linarith [hs.1, hwin.1], by linarith [hs.2, hwin.2]⟩
  have hfree : ∀ k, ∀ s ∈ KRel.coreDom (n := n) (m := m) k,
      KRel.core c₁ a₁ k s ∈ ψ '' {q | q 0 ∈ Icc ((0 : ℝ) - 3) (0 + 3) ∧ |q 1| ≤ 2} →
      ∃ u ∈ Icc ((0 : ℝ) - 3) (0 + 3), KRel.SameParam k k₀ s (s₀ + ℓ * u) := by
    rintro k s hs ⟨q, ⟨hq0, hq1⟩, hq⟩
    exact ⟨q 0, hq0, (hcol k s q hs (by simpa using hq0) hq1
      (by rw [hq, hcore₁ k s hs])).2⟩
  obtain ⟨c₂, a₂, hg₂, hoff₂, hwin₂, -, hiso₂⟩ :=
    KRel.exists_thinIsotopic_curl (L := ℤˣ) (d := 0) (ν := ε) (ε := ε) (η := 1) hψ hg₁ hh hℓ
      (by linarith) hτ₁ (by rcases hεr with e | e <;> rw [e] <;> simp)
      (by rcases hεr with e | e <;> rw [e] <;> norm_num) one_pos hdom hfree contDiff_twistRamp
      (fun u hu => twistRamp_of_le (by linarith)) (fun u hu => twistRamp_of_ge (by linarith))
      (fun u hu t ht => hwin₁ u (by simpa using hu) t ht)
  -- the diagram with the curl
  have e₁ : s₀ + ℓ * (0 - 2) = s₀ - 2 * ℓ := by ring
  have e₂ : s₀ + ℓ * (0 + 2) = s₀ + 2 * ℓ := by ring
  rw [e₁, e₂] at hoff₂
  obtain ⟨y', x', ηc', ηa', hT', hiso₃⟩ :=
    hT₂.exists_curlDiagram (η₀ := 1) h hside hκ hψκ hεr
      (div_pos hτ₁ (by norm_num : (0 : ℝ) < 81)) hw₂ hg₂ (hoff₂.trans hoff₁)
      (fun u hu t ht => by
        have h2 := hwin₂ u (by simpa using hu) t ht
        simp only [zero_add, sub_zero] at h2
        exact h2)
  exact ⟨y', x', ηc', φc₂, ηa', φa₂, kc', ka', hT',
    twistTotal_lt k₀ (by rw [hk']; exact hlt) hkne,
    (hT.thinIsotopic h hside hT₁).trans hT₁.isTangleGerm
      (hiso₁.trans hg₁ (hiso₂.trans hg₂ hiso₃))⟩

end Skein
