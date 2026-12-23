import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.Knot.TangleClosure.ArcFamily
import Canon.Published3.Tangle.StringFamily

/-!
# Moving arcs that are smooth up to their ends

The proofs move the arcs of a tangle by functions that are smooth on the closed parameter interval
`[0, 1]`, up to its ends. By Seeley's extension theorem these are the restrictions of smooth
functions on the line, which the official definitions ask for. So the motions of the proofs are the
official families of string tangles.

## Main results

* `Published3.Links.StringFamily.isArcMotion_iff`
* `Published3.Links.StringFamily.exists_arcFamily_iff`
-/

open Set
open scoped ContDiff

namespace Published3.Links.StringFamily

open Knot

variable {n : ℕ} {γ A : ℝ → Fin n → ℝ → ℂ × ℝ}

/-- The velocity of a moving arc does not depend on its continuation beyond its ends. -/
private theorem derivWithin_eq (hA : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => A p.1 i p.2)
    (h : ∀ u i, EqOn (γ u i) (A u i) (Icc 0 1)) (u : ℝ) (i : Fin n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : derivWithin (γ u i) (Icc 0 1) t = deriv (A u i) t := by
  have hd : ContDiff ℝ ∞ (A u i) := (hA i).comp (contDiff_const.prodMk contDiff_id)
  rw [derivWithin_congr (h u i) (h u i ht)]
  exact (hd.differentiable (by simp) t).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

/-- **Motions of arcs.** A family of arcs is a motion in the sense of the proofs exactly when it
agrees, on the parameter interval `[0, 1]` of the arcs, with an official smooth family of string
tangles. -/
theorem isArcMotion_iff :
    IsArcMotion γ ↔ ∃ A, IsStringFamily A ∧ ∀ u i, EqOn (γ u i) (A u i) (Icc 0 1) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  constructor
  · intro h
    obtain ⟨A, hA, heq⟩ : ∃ A : ℝ → Fin n → ℝ → ℂ × ℝ,
        (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => A p.1 i p.2) ∧
          ∀ u i, EqOn (γ u i) (A u i) (Icc 0 1) := by
      choose g hg hgγ using fun i => SeeleyExtension.exists_contDiffOn_extension_strip_of_convex
        (P := ℝ) convex_univ (by rw [interior_univ]; exact univ_nonempty) isClosed_univ zero_lt_one
        (h.contDiffOn i)
      refine ⟨fun u i t => g i (u, t), fun i => ?_, fun u i t ht =>
        (hgγ i u (mem_univ u) t ht).symm⟩
      rw [← contDiffOn_univ, ← univ_prod_univ]
      exact hg i
    have hd := fun u i t ht => derivWithin_eq hA heq u i (t := t) ht
    refine ⟨A, ⟨hA, fun u i t ht => hd u i t ht ▸ h.derivWithin_ne_zero u i t ht,
      fun u i j s hs t ht hst => h.injective u i j s hs t ht ?_, fun u i t ht => ?_, fun u i => ?_,
      fun u i => ?_⟩, heq⟩
    · rw [heq u i hs, heq u j ht, hst]
    · exact heq u i (Ioo_subset_Icc_self ht) ▸ h.mem_openCylinder u i t ht
    · exact ⟨heq u i h0 ▸ h.zero_mem u i, heq u i h1 ▸ h.one_mem u i⟩
    · exact ⟨hd u i 0 h0 ▸ h.zero_transverse u i, hd u i 1 h1 ▸ h.one_transverse u i⟩
  · rintro ⟨A, hA, h⟩
    have hd := fun u i t ht => derivWithin_eq hA.contDiff h u i (t := t) ht
    refine ⟨fun i => (hA.contDiff i).contDiffOn.congr fun p hp => h p.1 i hp.2,
      fun u i t ht => (hd u i t ht).symm ▸ hA.deriv_ne_zero u i t ht, fun u i j s hs t ht hst =>
        hA.injective u i j s hs t ht ?_, fun u i t ht => ?_, fun u i => ?_, fun u i => ?_,
      fun u i => ?_, fun u i => ?_⟩
    · rw [← h u i hs, ← h u j ht, hst]
    · exact (h u i (Ioo_subset_Icc_self ht)).symm ▸ hA.mem_openCylinder u i t ht
    · exact (h u i h0).symm ▸ (hA.ends_mem u i).1
    · exact (h u i h1).symm ▸ (hA.ends_mem u i).2
    · exact (hd u i 0 h0).symm ▸ (hA.transverse u i).1
    · exact (hd u i 1 h1).symm ▸ (hA.transverse u i).2

/-- **Families of arcs from the bottom to the top.** The families of the proofs are the official
smooth families of string links, on the parameter interval `[0, 1]` of the arcs. -/
theorem exists_arcFamily_iff :
    (∃ α : ArcFamily n, α.arc = γ) ↔
      ∃ A, IsStringLinkFamily A ∧ ∀ u i, EqOn (γ u i) (A u i) (Icc 0 1) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  constructor
  · rintro ⟨α, rfl⟩
    obtain ⟨A, hA, h⟩ := isArcMotion_iff.1 α.isArcMotion
    exact ⟨A, ⟨hA, fun u i => ⟨h u i h0 ▸ α.height_zero u i, h u i h1 ▸ α.height_one u i⟩⟩, h⟩
  · rintro ⟨A, ⟨hA, hA'⟩, h⟩
    exact ⟨⟨γ, isArcMotion_iff.2 ⟨A, hA, h⟩, fun u i => (h u i h0).symm ▸ (hA' u i).1,
      fun u i => (h u i h1).symm ▸ (hA' u i).2⟩, rfl⟩

end Published3.Links.StringFamily
