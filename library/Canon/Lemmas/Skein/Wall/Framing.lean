/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Steps
import Canon.Lemmas.Skein.Wall.FamilyTrans
import Canon.Lemmas.Skein.Wall.WallFinite

/-!
# Framings of the same cores in the same class

The relation `Skein.KRel.FramingHomotopic` between germs of tangles (joined by a family of germs
with constant cores) is an equivalence relation on germs of tangles, and the position of the
cores with respect to a wall is the same for all germs with the same cores.

## Main results

* `Skein.KRel.IsTangleGerm.isTangleGermFamily_const`: a germ of a tangle, repeated at all times,
  is a family of germs of tangles.
* `Skein.KRel.FramingHomotopic.refl`, `Skein.KRel.FramingHomotopic.symm`,
  `Skein.KRel.FramingHomotopic.trans`: the relation is reflexive on germs of tangles, symmetric
  and transitive.
* `Skein.KRel.FramingHomotopic.sameCores`, `Skein.KRel.FramingHomotopic.isTangleGerm_left`,
  `Skein.KRel.FramingHomotopic.isTangleGerm_right`: the two germs have the same cores and are
  germs of tangles.
* `Skein.KRel.IsCoreGood.of_sameCores_on`: good position with respect to a wall depends only on
  the cores on their parameters.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ}

/-! ### Constant families and framings in the same class -/

/-- A germ of a tangle, repeated at all times, is a family of germs of tangles. -/
theorem IsTangleGerm.isTangleGermFamily_const {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a) :
    IsTangleGermFamily I X (fun _ => c) fun _ => a :=
  ⟨fun i => (hg.closed.1 i).comp contDiff_snd.contMDiff,
    fun j => (hg.contMDiffOn j).comp contDiff_snd.contMDiff.contMDiffOn fun _ hp => hp.2,
    fun _ _ => hg⟩

/-- A germ of a tangle is a framing of its cores in its own class. -/
theorem FramingHomotopic.refl {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hg : IsTangleGerm I X c a) : FramingHomotopic I X c c a a :=
  ⟨fun _ => c, fun _ => a, hg.isTangleGermFamily_const, rfl, rfl, rfl, rfl,
    fun _ _ => SameCores.refl c a⟩

section

variable {c c' c'' : Fin n → ℝ × ℝ → S × ℝ} {a a' a'' : Fin m → ℝ × ℝ → S × ℝ}

/-- Framings of the same cores in the same class have the same cores. -/
theorem FramingHomotopic.sameCores (h : FramingHomotopic I X c c' a a') :
    SameCores c' c a' a := by
  obtain ⟨C, A, -, -, -, rfl, rfl, hcore⟩ := h
  exact hcore 1 (right_mem_Icc.2 zero_le_one)

/-- The first of two framings of the same cores in the same class is a germ of a tangle. -/
theorem FramingHomotopic.isTangleGerm_left (h : FramingHomotopic I X c c' a a') :
    IsTangleGerm I X c a := by
  obtain ⟨C, A, hG, rfl, rfl, -, -, -⟩ := h
  exact hG.isTangleGerm (left_mem_Icc.2 zero_le_one)

/-- The second of two framings of the same cores in the same class is a germ of a tangle. -/
theorem FramingHomotopic.isTangleGerm_right (h : FramingHomotopic I X c c' a a') :
    IsTangleGerm I X c' a' := by
  obtain ⟨C, A, hG, -, -, rfl, rfl, -⟩ := h
  exact hG.isTangleGerm (right_mem_Icc.2 zero_le_one)

/-- Being framings of the same cores in the same class is symmetric: the family with constant
cores is run through backwards. -/
theorem FramingHomotopic.symm (h : FramingHomotopic I X c c' a a') :
    FramingHomotopic I X c' c a' a := by
  have hc' := h.sameCores
  obtain ⟨C, A, hG, rfl, rfl, rfl, rfl, hcore⟩ := h
  have hmaps : MapsTo (fun u : ℝ => 1 - u) (Icc 0 1) (Icc 0 1) := fun u hu =>
    ⟨sub_nonneg.2 hu.2, sub_le_self 1 hu.1⟩
  refine ⟨fun u => C (1 - u), fun u => A (1 - u), hG.comp (by fun_prop) hmaps, by simp, by simp,
    by simp, by simp, fun u hu => ?_⟩
  exact (hcore (1 - u) (hmaps hu)).trans hc'.symm

/-- Being framings of the same cores in the same class is transitive: the two families with
constant cores are run through one after the other. -/
theorem FramingHomotopic.trans (h : FramingHomotopic I X c c' a a')
    (h' : FramingHomotopic I X c' c'' a' a'') : FramingHomotopic I X c c'' a a'' := by
  have hc' := h.sameCores
  obtain ⟨C, A, hG, rfl, rfl, rfl, rfl, hcore⟩ := h
  obtain ⟨C', A', hG', hC0, hA0, rfl, rfl, hcore'⟩ := h'
  obtain ⟨C'', A'', hG'', e0, e0', e1, e1', hmem⟩ := hG.trans hG' hC0.symm hA0.symm
  refine ⟨C'', A'', hG'', e0, e0', e1, e1', fun u hu => ?_⟩
  rcases hmem u hu with ⟨u', hu', hCu, hAu⟩ | ⟨u', hu', hCu, hAu⟩
  · rw [hCu, hAu]
    exact hcore u' hu'
  · rw [hCu, hAu]
    exact (hcore' u' hu').trans hc'

end

/-! ### Good position and the cores -/

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W : Set S}
  {c c' : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ}

/-- Good position with respect to the wall depends only on the cores on their parameters: a
germ with the cores of a germ of a tangle in good position is in good position.  (The cores of
the arcs are only compared on `[0, 1]`; their wall points are not ends.) -/
theorem IsCoreGood.of_sameCores_on (hg : IsTangleGerm I X c a) (h : IsCoreGood o W c a)
    (hc : SameCores c' c a' a) : IsCoreGood o W c' a' := by
  refine ⟨fun e ψ hψ k s hs hsrc h0 => ?_, fun k k' s hs s' hs' hw hw' hcomp hh => ?_⟩
  · rw [hc k s hs] at hsrc h0
    have hev : (fun s' => e (core c' a' k s').1 0) =ᶠ[𝓝 s] fun s' => e (core c a k s').1 0 := by
      have hnhds : coreDom (n := n) (m := m) k ∈ 𝓝 s := by
        rcases k with i | j
        · exact Filter.univ_mem
        · have hs' := hψ.mem_Ioo_of_arc_mem_source hg hs hsrc
          exact Icc_mem_nhds hs'.1 hs'.2
      filter_upwards [hnhds] with s' hs'
      rw [hc k s' hs']
    rw [hev.deriv_eq]
    exact h.1 e ψ hψ k s hs hsrc h0
  · rw [hc k s hs] at hw hcomp hh
    rw [hc k' s' hs'] at hw' hcomp hh
    exact h.2 k k' s hs s' hs' hw hw' hcomp hh

end Skein.KRel
