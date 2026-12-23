/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.LiftsBallMove
import Canon.Lemmas.Skein.SLnCut.RelativePosition
import Canon.Lemmas.Skein.SLnCut.ShrinkMoves
import Canon.Lemmas.Skein.SLnCut.WallRelations
import Canon.Lemmas.Surface.EdgeGluingCut
import Canon.Lemmas.Surface.EdgeGluingWall

/-!
# The sums over lifts vanish on the interior relators

The webs of an interior relator are isotopic to webs with lifts which differ by the same pictures
in a ball off the seam.  Their lifts with the same states at the crossings form interior relators
of the cut surface, so the sums over lifts satisfy the relation in its stated skein algebra.

## Main results

* `Skein.SLnCut.exists_sumLifts_of_family`: a vanishing relation between sums over lifts, in the
  form wanted for the descent.
* `Skein.SLnCut.exists_sumLifts_interiorRelators`: the interior relators.
-/

open scoped Manifold ContDiff
open Set

universe u

noncomputable section

namespace Skein

open FramedWeb SLnCounit

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {pr : S₀ → S} {n : ℕ}

namespace SLnCut

variable {a b : Set S₀}

/-- **A relation for the descent.**  If isotopic webs with lifts have equal sums, a relation
between the sums over lifts of webs isotopic to those of a formal combination makes the sum
vanish on the combination after one choice of an isotopic web for each of its webs. -/
theorem exists_sumLifts_of_family {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    {f : FramedWeb (𝓡∂ 2) S₀ n → M}
    (hinv : ∀ U U' : FramedWeb (𝓡∂ 2) S n, U.Isotopic U' → (U.lifts pr).Nonempty →
      (U'.lifts pr).Nonempty → ∑ᶠ T ∈ U.lifts pr, f T = ∑ᶠ T ∈ U'.lifts pr, f T)
    {ι : Type*} [Fintype ι] {W W' : ι → FramedWeb (𝓡∂ 2) S n} {coef : ι → R}
    (hW : ∀ i, (W i).Isotopic (W' i) ∧ ((W' i).lifts pr).Nonempty)
    (hzero : ∑ i, coef i • ∑ᶠ T ∈ (W' i).lifts pr, f T = 0) :
    ∃ φ : FramedWeb (𝓡∂ 2) S n → FramedWeb (𝓡∂ 2) S n,
      (∀ U ∈ (∑ i, Finsupp.single (W i) (coef i)).support,
        U.Isotopic (φ U) ∧ ((φ U).lifts pr).Nonempty) ∧
      ((∑ i, Finsupp.single (W i) (coef i)).sum
        fun U r => r • ∑ᶠ T ∈ (φ U).lifts pr, f T) = 0 := by
  classical
  let φ : FramedWeb (𝓡∂ 2) S n → FramedWeb (𝓡∂ 2) S n := fun U =>
    if hU : ∃ j, W j = U then W' hU.choose else U
  have hφ : ∀ i, (W i).Isotopic (φ (W i)) ∧ ((φ (W i)).lifts pr).Nonempty := fun i => by
    have hU : ∃ j, W j = W i := ⟨i, rfl⟩
    simp only [φ, dif_pos hU]
    have h1 := hW hU.choose
    have h2 := h1.1
    rw [hU.choose_spec] at h2
    exact ⟨h2, h1.2⟩
  refine ⟨φ, fun U hU => ?_, ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hU)
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hi)
    exact hφ i
  · rw [← Finsupp.linearCombination_apply, map_sum, ← hzero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.linearCombination_single,
      hinv _ _ (.trans _ _ _ (.symm _ _ (hφ i).1) (hW i).1) (hφ i).2 (hW i).2]

/-- **The interior relators.**  For every interior relator there are isotopic webs with lifts
on whose sums over lifts it vanishes. -/
theorem exists_sumLifts_interiorRelators (h : Surface.IsEdgeGluing o₀ o a b pr) (hn : 0 < n)
    {R : Type*} [CommRing R] {v : Rˣ}
    (hinv : ∀ W W' : FramedWeb (𝓡∂ 2) S n, W.Isotopic W' → (W.lifts pr).Nonempty →
      (W'.lifts pr).Nonempty → ∑ᶠ U ∈ W.lifts pr, StatedSLnSkein.mk o₀ R v U =
        ∑ᶠ U ∈ W'.lifts pr, StatedSLnSkein.mk o₀ R v U)
    {c : FramedWeb (𝓡∂ 2) S n →₀ R} (hc : c ∈ interiorRelators n o (v ^ 2)) :
    ∃ φ : FramedWeb (𝓡∂ 2) S n → FramedWeb (𝓡∂ 2) S n,
      (∀ W ∈ c.support, W.Isotopic (φ W) ∧ ((φ W).lifts pr).Nonempty) ∧
      (c.sum fun W r => r • ∑ᶠ U ∈ (φ W).lifts pr, StatedSLnSkein.mk o₀ R v U) = 0 := by
  classical
  have := h.t2Space
  have := h.t2Space_source
  have key : ∀ {ι : Type} [Fintype ι] (W : ι → FramedWeb (𝓡∂ 2) S n)
      (P : ι → Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))))
      (V : ι → Set (EuclideanSpace ℝ (Fin 3))) (coef : ι → R), IsBallMove o W P V →
      (∀ W₀ : ι → FramedWeb (𝓡∂ 2) S₀ n, IsBallMove o₀ W₀ P V →
        ∑ i, Finsupp.single (W₀ i) (coef i) ∈ interiorRelators n o₀ (v ^ 2)) →
      c = ∑ i, Finsupp.single (W i) (coef i) →
      ∃ φ : FramedWeb (𝓡∂ 2) S n → FramedWeb (𝓡∂ 2) S n,
        (∀ U ∈ c.support, U.Isotopic (φ U) ∧ ((φ U).lifts pr).Nonempty) ∧
        (c.sum fun U r => r • ∑ᶠ T ∈ (φ U).lifts pr, StatedSLnSkein.mk o₀ R v T) = 0 := by
    intro ι _ W P V coef hmove hmem hceq
    obtain ⟨φ, W₁, hφ, hoff, hiso, hpic, hout⟩ := hmove.exists_off_wall h.isWallCurve
    obtain ⟨W', hW', hout'⟩ := h.isCutMap.exists_isotopic_lifts_nonempty_of_hasPicture hn
      (fun L hL => h.exists_isWallChart_subset_source hL)
      uniqueMDiffOn_standardBall
      (hφ.1.mdifferentiable (by simp))
      ((isCompact_centredCube (r := 3) (by norm_num)).image hφ.1.continuous) hoff hpic hout
    rw [hceq]
    refine exists_sumLifts_of_family hinv
      (fun i => ⟨.trans _ _ _ (hiso i) (hW' i).1, (hW' i).2.1⟩) ?_
    refine h.isCutMap.sum_smul_finsum_lifts_eq_zero (fun i => (hW' i).2.1)
      (fun i j => (hout' i j).crossings_eq hoff) fun W₀ hW₀ hst => ?_
    have hmove₀ := h.isCutMap.isBallMove_of_mem_lifts h.2.2.2.2.1 hφ hoff
      (fun i => (hW' i).2.2.1) hout' hW₀ hst
    have h0 := StatedSLnSkein.linearCombination_mk_eq_zero (v := v)
      (Or.inl (hmem W₀ hmove₀) : _ ∈ interiorRelators n o₀ (v ^ 2) ∪ wallRelators n o₀ v)
    rw [← Finsupp.linearCombination_apply] at h0
    simpa only [map_sum, Finsupp.linearCombination_single] using h0
  rcases hc with ((⟨W, hW, rfl⟩ | ⟨W, hW, rfl⟩) | ⟨W, hW, rfl⟩) | ⟨W₀, W, hW, rfl⟩
  · refine key W _ _ ![((v ^ 2 : Rˣ) : R), -(((v ^ 2)⁻¹ : Rˣ) : R),
      -((((v ^ 2) ^ n : Rˣ) : R) - ((((v ^ 2) ^ n)⁻¹ : Rˣ) : R))] hW
      (fun W₀ hW₀ => .inl (.inl (.inl ⟨W₀, hW₀, ?_⟩))) ?_ <;>
    simp [Fin.sum_univ_three, sub_eq_add_neg]
  · refine key W _ _ ![1, -((-1) ^ (n - 1) * (((v ^ 2) ^ (n ^ 2 - 1) : Rˣ) : R))] hW
      (fun W₀ hW₀ => .inl (.inl (.inr ⟨W₀, hW₀, ?_⟩))) ?_ <;>
    simp [Fin.sum_univ_two, sub_eq_add_neg]
  · refine key W _ _ ![1, -((-1) ^ (n - 1) * ∑ k ∈ Finset.range n,
        ((((v ^ 2) ^ n) ^ ((n : ℤ) - 1 - 2 * k) : Rˣ) : R))] hW
      (fun W₀ hW₀ => .inl (.inr ⟨W₀, hW₀, ?_⟩)) ?_ <;>
    simp [Fin.sum_univ_two, sub_eq_add_neg]
  · refine key (fun i : Option (Equiv.Perm (Fin n)) => i.elim W₀ W) _ _
      (fun i => i.elim 1 fun σ => -((-(((v ^ 2) ^ n : Rˣ) : R)) ^ n.choose 2 *
        (-(((v ^ 2) ^ (1 - (n : ℤ)) : Rˣ) : R)) ^ Garside.Perm.invCount σ)) hW
      (fun U hU => .inr ⟨U none, fun σ => U (some σ), ?_, ?_⟩) ?_
    · convert hU using 1
      funext i
      cases i <;> rfl
    all_goals simp [Fintype.sum_option, sub_eq_add_neg]

end SLnCut

end Skein
