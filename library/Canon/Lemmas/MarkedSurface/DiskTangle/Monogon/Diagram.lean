/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.Basic
import Canon.Lemmas.MarkedSurface.DiskTangle.StarSide
import Canon.Lemmas.MarkedSurface.DiskTangle.Monogon.StarPetal
import Canon.Lemmas.MarkedSurface.DiskTangle.Monogon.Flat

/-!
# The diagram with the small loop at a marked point

A loop `C` of a curve diagram through a marked point `p` which bounds a disc with no other marked
point is swept onto a small loop `γ ∪ β`, made of an arc `γ` of `C` and a crosscut `β` of the
disc.  This file proves that the diagram with the small loop in place of `C` is again a curve
diagram.

## Main statements

* `MarkedSurface.IsCurveDiagram.union_petal`: the rest of the diagram together with the small
  loop is a curve diagram.
-/

open Set Topology Metric

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M : Set S}

/-- **The diagram with the small loop.**  Let the loop `C = α ∪ γ` of the curve diagram `K₀ ∪ C`
bound a disc `B` whose only marked point is `p`, the rest `K₀` of the diagram crossing `C` off
`p`, and let `β` be a crosscut of `B` from `p` to `b` such that the arcs `γ` and `β` meet `K₀` at
most in `p`.  Then `K₀` together with the loop `γ ∪ β` is a curve diagram. -/
theorem IsCurveDiagram.union_petal {B C K₀ α γ β : Set S} {p b : S}
    (hB : IsDisk B C) (hBo : IsOpen (B \ C)) (hBM : B ∩ M = {p}) (hK₀ : IsClosed K₀)
    (hcross : ∀ x ∈ K₀ ∩ C, x ≠ p → CrossesAt K₀ C x) (hd : IsCurveDiagram M (K₀ ∪ C))
    (hα : Jordan.IsArc α p b) (hγ : Jordan.IsArc γ p b) (hαγ : α ∪ γ = C)
    (hαγi : α ∩ γ = {p, b})
    (hβ : Jordan.IsArc β p b) (hβB : β ⊆ B) (hβC : β ∩ C = {p, b})
    (hKγ : K₀ ∩ γ ⊆ {p}) (hKβ : K₀ ∩ β ⊆ {p}) :
    IsCurveDiagram M (K₀ ∪ (γ ∪ β)) := by
  have hpB : p ∈ B ∩ M := by rw [hBM]; exact mem_singleton p
  have hpM : p ∈ M := hpB.2
  have hCB : C ⊆ B := hB.circle_subset_disc
  have hγC : γ ⊆ C := hαγ ▸ subset_union_right
  have hγB : γ ⊆ B := hγC.trans hCB
  have hBcl : IsClosed B := hB.isClosed_disc
  have hCcl : IsClosed C := hB.isCompact_circle.isClosed
  have hγcl : IsClosed γ := hγ.isCompact.isClosed
  have hβcl : IsClosed β := hβ.isCompact.isClosed
  have hbC : b ∈ C := hγC hγ.right_mem
  have hbp : b ≠ p := hγ.ne.symm
  -- a point of the surface other than `p` in the disc is not marked
  have hnotM : ∀ x ∈ B, x ≠ p → x ∉ M := fun x hxB hxp hxM =>
    hxp (by have : x ∈ B ∩ M := ⟨hxB, hxM⟩; rw [hBM] at this; exact this)
  -- the two arcs of the small loop meet in their end points
  have hγβ : γ ∩ β = {p, b} := by
    refine Subset.antisymm (fun x hx => ?_) ?_
    · have : x ∈ β ∩ C := ⟨hx.2, hγC hx.1⟩
      rwa [hβC] at this
    · rintro x (rfl | rfl)
      · exact ⟨hγ.left_mem, hβ.left_mem⟩
      · exact ⟨hγ.right_mem, hβ.right_mem⟩
  -- planar charts of the surface at the points of the small loop other than `p`
  have hchart : ∀ x ∈ γ ∪ β, x ≠ p → ∃ f : OpenPartialHomeomorph S ℂ, x ∈ f.source := by
    intro x hx hxp
    by_cases hxC : x ∈ C
    · have hxM : x ∉ M := hnotM x (hCB hxC) hxp
      rcases hd.unmarked x (Or.inr hxC) hxM with ⟨e, hxe, -⟩ | ⟨e, hxe, -⟩
      · exact ⟨e, hxe⟩
      · exact ⟨e, hxe⟩
    · obtain ⟨f, hf, -⟩ := hB.exists_chart_diff hBo
      have hxβ : x ∈ β := hx.resolve_left fun h => hxC (hγC h)
      exact ⟨f, by rw [hf]; exact ⟨hβB hxβ, hxC⟩⟩
  have hKC : (K₀ ∩ C).Finite :=
    (isDiskTangle_of_crosses (M := M) (F := {p}) hB hBo hK₀ (finite_singleton p)
      (fun x hx hxp => hcross x hx hxp) hd).finite_inter
  refine ⟨?_, fun x hx hxM => ?_, fun x hx hxM => ?_, ?_⟩
  · -- compact
    have hK₀c : IsCompact K₀ := hd.isCompact.of_isClosed_subset hK₀ subset_union_left
    exact hK₀c.union (hγ.isCompact.union hβ.isCompact)
  · -- unmarked points
    have hxp : x ≠ p := fun h => hxM (h ▸ hpM)
    by_cases hxK : x ∈ K₀
    · have hxγ : x ∉ γ := fun h => hxp (hKγ ⟨hxK, h⟩)
      have hxβ : x ∉ β := fun h => hxp (hKβ ⟨hxK, h⟩)
      by_cases hxC : x ∈ C
      · -- a crossing of `K₀` and `C`: there `K₀` is a line
        obtain ⟨e, hxe, hx0, hKe, -⟩ := hcross x ⟨hxK, hxC⟩ hxp
        have hline : PlanarAt K₀ x {z | z.im = 0} := ⟨e, hxe, hx0, hKe⟩
        refine Or.inl (hline.of_inter_eq (hγcl.union hβcl).isOpen_compl
          (fun h => h.elim hxγ hxβ) ?_)
        ext y
        simp only [mem_inter_iff, mem_union, mem_compl_iff]
        tauto
      · -- off `C` and `β` the set is the old diagram
        have hU : IsOpen (C ∪ β)ᶜ := (hCcl.union hβcl).isOpen_compl
        have hxU : x ∈ (C ∪ β)ᶜ := fun h => h.elim hxC hxβ
        have heq : (K₀ ∪ C) ∩ (C ∪ β)ᶜ = (K₀ ∪ (γ ∪ β)) ∩ (C ∪ β)ᶜ := by
          ext y
          simp only [mem_inter_iff, mem_union, mem_compl_iff]
          constructor
          · rintro ⟨h1 | h1, h2⟩
            · exact ⟨Or.inl h1, h2⟩
            · exact absurd (Or.inl h1) h2
          · rintro ⟨h1 | h1 | h1, h2⟩
            · exact ⟨Or.inl h1, h2⟩
            · exact absurd (Or.inl (hγC h1)) h2
            · exact absurd (Or.inr h1) h2
        rcases hd.unmarked x (Or.inl hxK) hxM with h | h
        · exact Or.inl (h.of_inter_eq hU hxU heq)
        · exact Or.inr (h.of_inter_eq hU hxU heq)
    · -- a point of the small loop off `K₀`
      have hxγβ : x ∈ γ ∪ β := hx.resolve_left hxK
      obtain ⟨f, hxf⟩ := hchart x hxγβ hxp
      refine Or.inl ((planarAt_union_of_isArc hγ hβ hγβ hxγβ hxp f hxf).of_inter_eq
        hK₀.isOpen_compl hxK ?_)
      ext y
      simp only [mem_inter_iff, mem_union, mem_compl_iff]
      tauto
  · -- marked points
    by_cases hxp : x = p
    · subst hxp
      exact exists_star_union_petal hd hK₀ hxM hKC hα hγ hαγ hαγi hβ hβC hKβ
        fun y hy hyp => hchart y (Or.inr hy) hyp
    · -- a marked point other than `p` lies off the disc, where the set is the old diagram
      have hxB : x ∉ B := fun h => hnotM x h hxp hxM
      have hxK : x ∈ K₀ := by
        rcases hx with h | h | h
        · exact h
        · exact absurd (hγB h) hxB
        · exact absurd (hβB h) hxB
      have heq : (K₀ ∪ C) ∩ Bᶜ = (K₀ ∪ (γ ∪ β)) ∩ Bᶜ := by
        ext y
        simp only [mem_inter_iff, mem_union, mem_compl_iff]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact ⟨Or.inl h1, h2⟩
          · exact absurd (hCB h1) h2
        · rintro ⟨h1 | h1 | h1, h2⟩
          · exact ⟨Or.inl h1, h2⟩
          · exact absurd (hγB h1) h2
          · exact absurd (hβB h1) h2
      obtain ⟨dirs, hne, hnorm, h⟩ := hd.marked x (Or.inl hxK) hxM
      refine ⟨dirs, hne, hnorm, ?_⟩
      rcases h with h | ⟨him, h⟩
      · exact Or.inl (h.of_inter_eq hBcl.isOpen_compl hxB heq)
      · exact Or.inr ⟨him, h.of_inter_eq hBcl.isOpen_compl hxB heq⟩
  · -- finitely many marked points
    refine (hd.finite_marked.union (finite_singleton p)).subset ?_
    rintro x ⟨hx | hx | hx, hxM⟩
    · exact Or.inl ⟨Or.inl hx, hxM⟩
    · refine Or.inr ?_
      have : x ∈ B ∩ M := ⟨hγB hx, hxM⟩
      rwa [hBM] at this
    · refine Or.inr ?_
      have : x ∈ B ∩ M := ⟨hβB hx, hxM⟩
      rwa [hBM] at this

end MarkedSurface
