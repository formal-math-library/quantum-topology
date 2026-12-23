/-
A link with two ends at one puncture is a combination of links with fewer arcs.
-/
import Canon.Lemmas.Skein.RogerYang.Span.Merge.Select
import Canon.Lemmas.Skein.RogerYang.Span.Merge.JoinLink
import Canon.Lemmas.Skein.RogerYang.Span.Induction

/-!
# Merging the ends at a puncture

By the puncture relation `v L = q ^ (1/2) L_l + q ^ (-1/2) L_r`, and as `v` is a unit, the class of
a link with two ends at one puncture is a combination of the classes of two links with fewer arcs.

## Main statement

* `Skein.RogerYang.Merge.mk_mem_span_fewerArcs`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RogerYang.Merge

open Straighten Skein.RogerYang.Span

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}

/-- **Merging.**  The class of a link with two ends at one puncture is a combination of classes of
links with fewer arcs. -/
theorem mk_mem_span_fewerArcs (o : Manifold.Orientation (𝓡 2) Sbar) (R : Type*) [CommRing R]
    (s : Rˣ) (u : V → Rˣ) (hV : V.Finite) {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
    {a : Fin m → ℝ × ℝ → Sbar × ℝ} (h : IsLinkParam V c a) (hs : ¬HasSimpleEnds a) :
    SkeinModule.mk o R s u (linkOf h) ∈ Submodule.span R (fewerArcsSet o R s u m) := by
  simp only [HasSimpleEnds, Function.Injective, not_forall] at hs
  obtain ⟨q, q', hqq, hne⟩ := hs
  obtain ⟨v, φ, a', hP', j₁, j₂, c₁, c₂, hball, hsp, hmk⟩ :=
    exists_strandPair_of_two_ends o hV h hne hqq
  obtain ⟨n₁, m₁, c₁', a₁', hP₁, hm₁, hL₁⟩ := hsp.exists_isLinkParam_join (e := 1) (by norm_num)
  obtain ⟨n₂, m₂, c₂', a₂', hP₂, hm₂, hL₂⟩ := hsp.exists_isLinkParam_join (e := -1) (by norm_num)
  rw [← mk_eq_of_linkClass_eq hmk]
  set Lp : Link V := linkOf hP'
  have hpart : ∀ {X B Y : Set (Sbar × ℝ)}, Y ⊆ B →
      ((X \ B) ∪ Y) ∩ B = Y ∧ ((X \ B) ∪ Y) \ B = X \ B := fun {X B Y} h =>
    ⟨by rw [union_inter_distrib_right, sdiff_inter_self, empty_union, inter_eq_left.2 h],
      by rw [union_sdiff_distrib, sdiff_idem, sdiff_eq_empty.2 h, union_empty]⟩
  have hmem : ((u v : R) • Finsupp.single (LinkClass.mk Lp) 1 -
      (s : R) • Finsupp.single (LinkClass.mk (linkOf hP₁)) 1 -
      ((s⁻¹ : Rˣ) : R) • Finsupp.single (LinkClass.mk (linkOf hP₂)) 1) ∈
        Submodule.span R (relators o R s u) := by
    refine Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨v, Lp, linkOf hP₁, linkOf hP₂,
      ⟨φ, hball, hsp.inter_ball, ?_, ?_, ?_, ?_⟩, rfl⟩)))
    · change bandSystemSet c₁' a₁' ∩ φ '' standardBall = _
      rw [hL₁]
      exact (hpart (image_mono inter_subset_right)).1
    · change bandSystemSet c₂' a₂' ∩ φ '' standardBall = _
      rw [hL₂]
      exact (hpart (image_mono inter_subset_right)).1
    · change bandSystemSet c a' \ φ '' standardBall = bandSystemSet c₁' a₁' \ φ '' standardBall
      rw [hL₁]
      exact (hpart (image_mono inter_subset_right)).2.symm
    · change bandSystemSet c a' \ φ '' standardBall = bandSystemSet c₂' a₂' \ φ '' standardBall
      rw [hL₂]
      exact (hpart (image_mono inter_subset_right)).2.symm
  have hrel : (u v : R) • SkeinModule.mk o R s u Lp =
      (s : R) • SkeinModule.mk o R s u (linkOf hP₁) +
        ((s⁻¹ : Rˣ) : R) • SkeinModule.mk o R s u (linkOf hP₂) := by
    have h0 := (Submodule.Quotient.mk_eq_zero (Submodule.span R (relators o R s u))).2 hmem
    rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, sub_eq_zero, sub_eq_iff_eq_add] at h0
    exact h0.trans (add_comm _ _)
  rw [← one_smul R (SkeinModule.mk o R s u Lp), ← Units.inv_mul (u v), mul_smul, hrel]
  exact Submodule.smul_mem _ _ (add_mem
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨n₁, m₁, c₁', a₁', hP₁, hm₁, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨n₂, m₂, c₂', a₂', hP₂, hm₂, rfl⟩)))

end Skein.RogerYang.Merge
