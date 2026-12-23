/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Framing
import Canon.Lemmas.Skein.Wall.HeightChange

/-!
# Changes of heights which order the wall points in the same way

A change of heights over the surface (`Skein.KRel.IsFibreHeightChange`) does not change the
shadows of the cores of a germ of a tangle: if the cores cross a wall transversally, its image is
in good position with respect to the wall exactly when the new heights of the wall points over
each component of the wall are distinct.  Two changes of heights which order the wall points over
each component of the wall in the same way are joined by the straight line between them, a smooth
family of changes of heights of the germ which is in good position at all times.

## Main results

* `Skein.KRel.IsFibreHeightChange.convexCombination`: a convex combination of two changes of
  heights is a change of heights.
* `Skein.KRel.IsFibreHeightChange.exists_isTangleGermFamily_isCoreGood`: the family joining two
  changes of heights of a germ with the same order of the heights of the wall points.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n m : ℕ}
  {φ₀ φ₁ : S → ℝ → ℝ}

/-- A convex combination of two changes of heights is a change of heights. -/
theorem IsFibreHeightChange.convexCombination (h₀ : IsFibreHeightChange I φ₀)
    (h₁ : IsFibreHeightChange I φ₁) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsFibreHeightChange I fun x z => (1 - t) * φ₀ x z + t * φ₁ x z := by
  refine ⟨?_, fun x z => ?_, fun x hx z => ?_⟩
  · refine ContMDiff.add (f := fun q : S × ℝ => (1 - t) * φ₀ q.1 q.2)
      (g := fun q : S × ℝ => t * φ₁ q.1 q.2) ?_ ?_
    · exact ContMDiff.smul
        (contMDiff_const : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun _ : S × ℝ => (1 - t : ℝ))
        h₀.contMDiff
    · exact ContMDiff.smul
        (contMDiff_const : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun _ : S × ℝ => (t : ℝ))
        h₁.contMDiff
  · have d₀ := (differentiableAt_of_deriv_ne_zero (h₀.deriv_pos x z).ne').hasDerivAt
    have d₁ := (differentiableAt_of_deriv_ne_zero (h₁.deriv_pos x z).ne').hasDerivAt
    have hd : HasDerivAt (fun z => (1 - t) * φ₀ x z + t * φ₁ x z)
        ((1 - t) * deriv (φ₀ x) z + t * deriv (φ₁ x) z) z :=
      (d₀.const_mul (1 - t)).add (d₁.const_mul t)
    rw [hd.deriv]
    have e₀ := mul_nonneg (sub_nonneg.2 ht1) (h₀.deriv_pos x z).le
    have e₁ := mul_nonneg ht0 (h₁.deriv_pos x z).le
    rcases ht0.eq_or_lt with rfl | ht
    · simpa using h₀.deriv_pos x z
    · have := mul_pos ht (h₁.deriv_pos x z)
      linarith
  · rw [h₀.apply_of_mem_boundary x hx, h₁.apply_of_mem_boundary x hx]
    ring

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S]

/-- **Changes of heights with the same order.**  Let the cores of a germ of a tangle cross the
wall transversally, and let two changes of heights order the wall points over each component of
the wall in the same way.  Then they are joined by a smooth family of changes of heights of the
germ whose cores are in good position with respect to the wall at all times: the straight line
between them, the time being slowed down at both ends. -/
theorem IsFibreHeightChange.exists_isTangleGermFamily_isCoreGood
    {o : Manifold.Orientation I S} {W : Set S}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hg : IsTangleGerm I (I.boundary S) c a) (htr : IsCoreTransverse o W c a)
    (h₀ : IsFibreHeightChange I φ₀) (h₁ : IsFibreHeightChange I φ₁)
    (hord : ∀ k k', ∀ s ∈ coreDom (n := n) (m := m) k, ∀ s' ∈ coreDom (n := n) (m := m) k',
      (core c a k s).1 ∈ W → (core c a k' s').1 ∈ W →
      connectedComponentIn W (core c a k s).1 = connectedComponentIn W (core c a k' s').1 →
      ¬SameParam k k' s s' →
      0 < ((heightMap φ₀ (core c a k s)).2 - (heightMap φ₀ (core c a k' s')).2) *
        ((heightMap φ₁ (core c a k s)).2 - (heightMap φ₁ (core c a k' s')).2)) :
    ∃ Φ : ℝ → S → ℝ → ℝ, (∀ u, IsFibreHeightChange I (Φ u)) ∧ Φ 0 = φ₀ ∧ Φ 1 = φ₁ ∧
      IsTangleGermFamily I (I.boundary S) (fun u i q => heightMap (Φ u) (c i q))
        (fun u j q => heightMap (Φ u) (a j q)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, IsCoreGood o W (fun i q => heightMap (Φ u) (c i q))
        (fun j q => heightMap (Φ u) (a j q)) := by
  set Φ : ℝ → S → ℝ → ℝ := fun u x z =>
    (1 - Real.smoothTransition u) * φ₀ x z + Real.smoothTransition u * φ₁ x z with hΦ_def
  have hΦ : ∀ u, IsFibreHeightChange I (Φ u) := fun u =>
    h₀.convexCombination h₁ (Real.smoothTransition.nonneg u) (Real.smoothTransition.le_one u)
  have hlam : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × S × ℝ => Real.smoothTransition q.1 :=
    Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × S × ℝ => Φ q.1 q.2.1 q.2.2 :=
    ContMDiff.add
      (f := fun q : ℝ × S × ℝ => (1 - Real.smoothTransition q.1) * φ₀ q.2.1 q.2.2)
      (g := fun q : ℝ × S × ℝ => Real.smoothTransition q.1 * φ₁ q.2.1 q.2.2)
      ((contMDiff_const.sub hlam).smul (h₀.contMDiff.comp contMDiff_snd))
      (hlam.smul (h₁.contMDiff.comp contMDiff_snd))
  refine ⟨Φ, hΦ, ?_, ?_, hg.isTangleGermFamily_const.heightMap hf fun u _ => hΦ u,
    fun u _ => ⟨htr.heightMap (Φ u), fun k k' s hs s' hs' hw hw' hcomp hh => ?_⟩⟩
  · funext x z
    simp [hΦ_def, Real.smoothTransition.zero]
  · funext x z
    simp [hΦ_def, Real.smoothTransition.one]
  · -- equal heights at the time `u`: the two differences have the same sign
    by_contra hne
    simp only [core_heightMap] at hw hw' hcomp hh
    have hpos := hord k k' s hs s' hs' hw hw' hcomp hne
    simp only [heightMap_snd] at hpos hh
    set A := φ₀ (core c a k s).1 (core c a k s).2 - φ₀ (core c a k' s').1 (core c a k' s').2
    set B := φ₁ (core c a k s).1 (core c a k s).2 - φ₁ (core c a k' s').1 (core c a k' s').2
    have hAB : (1 - Real.smoothTransition u) * A + Real.smoothTransition u * B = 0 := by
      simp only [hΦ_def] at hh
      linear_combination hh
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    have hA : (1 - Real.smoothTransition u) * (A * A) + Real.smoothTransition u * (A * B) = 0 := by
      linear_combination A * hAB
    have t1 : 0 ≤ (1 - Real.smoothTransition u) * (A * A) :=
      mul_nonneg (sub_nonneg.2 h1) (mul_self_nonneg A)
    have t2 : 0 ≤ Real.smoothTransition u * (A * B) := mul_nonneg h0 hpos.le
    have hl : Real.smoothTransition u = 0 := by
      rcases mul_eq_zero.1 (by linarith : Real.smoothTransition u * (A * B) = 0) with h | h
      · exact h
      · exact absurd h hpos.ne'
    rw [hl] at hA
    have hA0 : A = 0 := mul_self_eq_zero.1 (by linarith)
    rw [hA0, zero_mul] at hpos
    exact lt_irrefl _ hpos

end Skein.KRel
