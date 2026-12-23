/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonRules.CollarAgree

/-!
# Transversals of the collars of two germs of which the first has more ends

Let two germs of tangles of the thickened strip have the same transversals through the points
outside a set `K` which are not on the walls; let every end of the second be, up to a distance
`ε`, identically an end of the first, and every end of the first be such an end of the second or
a *free* end (one of a family `F` of ends), which lies in `K` up to the distance `ε`.  Then the collars at the time `1` of the
two germs, of a width `δ ≤ ε`, have the same transversals through the points outside the squeeze
of `K` and outside the end zones of the collars of the free ends
(`Skein.Bigon.isTransversal_collar_of_ends`, `Skein.Bigon.isTransversal_collar_of_ends'`).

A transversal of the collar of a germ is a transversal of the end zone `t ≤ 1/4` of the collar
of an arc, or the squeeze of a transversal of the germ at a parameter off the end zones
(`Skein.Bigon.IsTransversal.collar_cases`); conversely the squeeze of such a transversal is a
transversal of the collar (`Skein.Bigon.IsTransversal.collarPt_comp`).
-/

open scoped Manifold ContDiff Topology
open Set Skein.KRel

noncomputable section

namespace Skein

namespace Bigon

variable {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {c' : Fin n' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a' : Fin m' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-- The squeeze of a transversal of a system of bands which is not through a point of an arc at
a distance `< collarParam δ 1 (1/4)` from an end is a transversal of the collar of the system of
width `δ` at the time `1`. -/
theorem IsTransversal.collarPt_comp {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1)
    {g : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} (htr : IsTransversal c a g)
    (hg : ∀ (j : Fin m) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      s < collarParam δ 1 (1 / 4) ∨ 1 - collarParam δ 1 (1 / 4) < s → a j (s, 0) ≠ g 0) :
    IsTransversal (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (a j))
      fun u => collarPt (g u) := by
  obtain ⟨k, s, hs, h⟩ := htr
  have h0 : Sum.elim c a k (s, 0) = g 0 := h 0 ⟨by norm_num, by norm_num⟩
  cases k with
  | inl i =>
    refine ⟨Sum.inl i, s, hs, fun u hu => ?_⟩
    change collarClosed 1 (c i) (s, u) = collarPt (g u)
    rw [collarClosed_one, ← h u hu]
    rfl
  | inr j =>
    have hs01 : s ∈ Icc (0 : ℝ) 1 := hs
    have hmem : s ∈ Icc (collarParam δ 1 (1 / 4)) (1 - collarParam δ 1 (1 / 4)) := by
      by_contra hne
      rw [mem_Icc, not_and_or, not_le, not_le] at hne
      exact hg j s hs01 hne h0
    rw [← image_collarParam_one_Icc hδ] at hmem
    obtain ⟨t, ht, hPt⟩ := hmem
    refine ⟨Sum.inr j, t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun u hu => ?_⟩
    change collarArc δ 1 (a j) (t, u) = collarPt (g u)
    rw [collarArc_one_of_mem δ (a j) ht u, hPt, ← h u hu]
    rfl

/-- **The transversals of the collar of a germ.**  A transversal of the collar at the time `1`
of a germ is a transversal of the end zone `t ≤ 1/4` of the collar of an arc, or the squeeze of
a transversal of the germ through a point off the walls which is not a point of an arc at a
distance `< collarParam δ 1 (1/4)` from an end. -/
theorem IsTransversal.collar_cases
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) {δ : ℝ}
    (hδ : δ ∈ Ioc (0 : ℝ) 1) {g : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (h : IsTransversal (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (a j)) g) :
    (∃ (j : Fin m) (e : Bool), ∃ t ∈ Icc (0 : ℝ) (1 / 4), ∀ u ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
        collarArc δ 1 (a j) (endAt e t, u) = g u) ∨
      ∃ g₀ : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ, IsTransversal c a g₀ ∧
        (g₀ 0).1 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ∧
        (∀ u ∈ Icc (-(1 / 2) : ℝ) (1 / 2), collarPt (g₀ u) = g u) ∧
        ∀ (j : Fin m) (σ : ℝ), σ ∈ Icc (0 : ℝ) 1 →
          σ < collarParam δ 1 (1 / 4) ∨ 1 - collarParam δ 1 (1 / 4) < σ → a j (σ, 0) ≠ g₀ 0 := by
  have hP0 := collarParam_one_quarter_pos hδ
  obtain ⟨k, s, hs, hk⟩ := h
  cases k with
  | inl i =>
    refine Or.inr ⟨fun u => c i (s, u), ⟨Sum.inl i, s, mem_univ _, fun u _ => rfl⟩, ?_,
      fun u hu => ?_, fun j σ hσ _ heq => hg.closed_ne_arc i s j σ hσ heq.symm⟩
    · rw [← mem_boundary_prod_iff]
      exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
        (hg.closed.2.2.2.2 i s)
    · rw [← hk u hu]
      exact (collarClosed_one (c i) (s, u)).symm
  | inr j =>
    have hs01 : s ∈ Icc (0 : ℝ) 1 := hs
    rcases le_total s (1 / 4) with h14 | h14
    · exact Or.inl ⟨j, false, s, ⟨hs01.1, h14⟩, hk⟩
    · rcases le_total (3 / 4) s with h34 | h34
      · refine Or.inl ⟨j, true, 1 - s, ⟨by linarith [hs01.2], by linarith⟩, fun u hu => ?_⟩
        rw [show endAt true (1 - s) = s from sub_sub_cancel 1 s]
        exact hk u hu
      · have ht' : s ∈ Icc (1 / 4 : ℝ) (3 / 4) := ⟨h14, h34⟩
        have hσ : collarParam δ 1 s ∈
            Icc (collarParam δ 1 (1 / 4)) (1 - collarParam δ 1 (1 / 4)) := by
          rw [← image_collarParam_one_Icc hδ]
          exact mem_image_of_mem _ ht'
        have hσ01 : collarParam δ 1 s ∈ Icc (0 : ℝ) 1 :=
          ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
        refine Or.inr ⟨fun u => a j (collarParam δ 1 s, u),
          ⟨Sum.inr j, _, hσ01, fun u _ => rfl⟩, ?_, fun u hu => ?_, fun j₂ σ₂ hσ₂ hlt heq => ?_⟩
        · rw [hg.fst_mem_boundary_iff j hσ01 0, not_or]
          exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
        · rw [← hk u hu]
          exact (collarArc_one_of_mem δ (a j) ht' u).symm
        · obtain ⟨-, rfl⟩ := hg.arc_injective j₂ j σ₂ hσ₂ _ hσ01 heq
          rcases hlt with hlt | hlt
          · linarith [hσ.1]
          · linarith [hσ.2]

/-- **The collars of two germs of which the first has more ends, from the first to the second.**
Let every end of the arcs `a'` be, up to the distance `ε`, identically an end of the arcs `a`, and
let every end of `a` be such an end of `a'` or a free end (an end of the family `F`), which up to
the distance `ε` lies in `K`.  If every transversal of the first germ through a point outside `K`
which is not on the walls is a transversal of the second germ, then for every width `δ ≤ ε` a
transversal of the collar at the time `1` of the first germ, through a point outside the squeeze
of `K` and outside the end zones `t ≤ 1/4` of the collars of the free ends, is a transversal of
the collar of the second germ. -/
theorem isTransversal_collar_of_ends
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    {K : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)} {F : Fin m → Bool → Prop} {ε δ : ℝ}
    (hδ : δ ∈ Ioc (0 : ℝ) ε) (hδ1 : δ ≤ 1) (he : SameEndGerms a a' ε)
    (he' : ∀ (j : Fin m) (e : Bool),
      (∃ (j' : Fin m') (e' : Bool), ∀ τ ∈ Icc (0 : ℝ) ε, ∀ s : ℝ,
        a j (endAt e τ, s) = a' j' (endAt e' τ, s)) ∨
      (F j e ∧ ∀ τ ∈ Icc (0 : ℝ) ε, a j (endAt e τ, 0) ∈ K))
    (hrun : ∀ f, IsTransversal c a f → f 0 ∉ K →
      (f 0).1 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) → IsTransversal c' a' f)
    {g : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} (hgK : g 0 ∉ collarPt '' K)
    (hgE : ∀ (j : Fin m) (e : Bool), F j e →
      ∀ t ∈ Icc (0 : ℝ) (1 / 4), g 0 ≠ collarArc δ 1 (a j) (endAt e t, 0))
    (h : IsTransversal (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (a j)) g) :
    IsTransversal (fun i => collarClosed 1 (c' i)) (fun j => collarArc δ 1 (a' j)) g := by
  have hδ' : δ ∈ Ioc (0 : ℝ) 1 := ⟨hδ.1, hδ1⟩
  have hδ'' : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.1.le, hδ1⟩
  have hPδ : collarParam δ 1 (1 / 4) ≤ ε :=
    (collarParam_le_of_le hδ'' (by norm_num) (by norm_num) le_rfl).trans hδ.2
  have h00 : (0 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rcases h.collar_cases hg hδ' with ⟨j, e, t, ht, hu⟩ | ⟨g₀, htr, hX, hu, hfar⟩
  · rcases he' j e with ⟨j', e', h'⟩ | hfree
    · have hmem : endAt e' t ∈ Icc (0 : ℝ) 1 := by
        cases e'
        · exact ⟨ht.1, by change t ≤ 1; linarith [ht.2]⟩
        · exact ⟨by change 0 ≤ 1 - t; linarith [ht.2], by change 1 - t ≤ 1; linarith [ht.1]⟩
      refine ⟨Sum.inr j', endAt e' t, hmem, fun u hu' => ?_⟩
      rw [← hu u hu']
      exact (collarArc_one_cond_eq hδ'' hδ.2 h' ht u).symm
    · exact absurd (hu 0 h00).symm (hgE j e hfree.1 t ht)
  · have hK : g₀ 0 ∉ K := fun hK => hgK ⟨_, hK, hu 0 h00⟩
    have htr' := hrun g₀ htr hK hX
    refine (htr'.collarPt_comp hδ' fun j' s' hs' hlt heq => ?_).congr hu
    obtain ⟨k, σ, hσ, hk⟩ := htr
    have h1 := ne_of_sameEndGerms hg he hPδ (j' := j') hs' hlt
    have h0 := hk 0 h00
    cases k with
    | inl i => exact h1.1 i σ (heq.trans h0.symm)
    | inr j =>
      have hσ01 : σ ∈ Icc (0 : ℝ) 1 := hσ
      refine h1.2 j σ ?_ (heq.trans h0.symm)
      by_contra hne
      rw [mem_Icc, not_and_or, not_le, not_le] at hne
      exact hfar j σ hσ01 hne h0

/-- **The collars of two germs of which the first has more ends, from the second to the first.**
Under the hypotheses on the ends of `Skein.Bigon.isTransversal_collar_of_ends`, if every
transversal of the second germ through a point outside `K` which is not on the walls is a
transversal of the first germ, then for every width `δ ≤ ε` a transversal of the collar at the
time `1` of the second germ through a point outside the squeeze of `K` is a transversal of the
collar of the first germ. -/
theorem isTransversal_collar_of_ends'
    (hg' : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c' a')
    {K : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)} {F : Fin m → Bool → Prop} {ε δ : ℝ}
    (hδ : δ ∈ Ioc (0 : ℝ) ε) (hδ1 : δ ≤ 1) (he : SameEndGerms a a' ε)
    (he' : ∀ (j : Fin m) (e : Bool),
      (∃ (j' : Fin m') (e' : Bool), ∀ τ ∈ Icc (0 : ℝ) ε, ∀ s : ℝ,
        a j (endAt e τ, s) = a' j' (endAt e' τ, s)) ∨
      (F j e ∧ ∀ τ ∈ Icc (0 : ℝ) ε, a j (endAt e τ, 0) ∈ K))
    (hrun' : ∀ f, IsTransversal c' a' f → f 0 ∉ K →
      (f 0).1 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) → IsTransversal c a f)
    {g : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} (hgK : g 0 ∉ collarPt '' K)
    (h : IsTransversal (fun i => collarClosed 1 (c' i)) (fun j => collarArc δ 1 (a' j)) g) :
    IsTransversal (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (a j)) g := by
  have hδ' : δ ∈ Ioc (0 : ℝ) 1 := ⟨hδ.1, hδ1⟩
  have hδ'' : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.1.le, hδ1⟩
  have hPδ : collarParam δ 1 (1 / 4) ≤ ε :=
    (collarParam_le_of_le hδ'' (by norm_num) (by norm_num) le_rfl).trans hδ.2
  have h00 : (0 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rcases h.collar_cases hg' hδ' with ⟨j', e', t, ht, hu⟩ | ⟨g₀, htr, hX, hu, hfar⟩
  · obtain ⟨j, e, h'⟩ := he j' e'
    have hmem : endAt e t ∈ Icc (0 : ℝ) 1 := by
      cases e
      · exact ⟨ht.1, by change t ≤ 1; linarith [ht.2]⟩
      · exact ⟨by change 0 ≤ 1 - t; linarith [ht.2], by change 1 - t ≤ 1; linarith [ht.1]⟩
    refine ⟨Sum.inr j, endAt e t, hmem, fun u hu' => ?_⟩
    rw [← hu u hu']
    exact (collarArc_one_cond_eq hδ'' hδ.2 h' ht u).symm
  · have hK : g₀ 0 ∉ K := fun hK => hgK ⟨_, hK, hu 0 h00⟩
    have htr' := hrun' g₀ htr hK hX
    refine (htr'.collarPt_comp hδ' fun j s hs hlt heq => ?_).congr hu
    -- the parameter `s` is at a distance `τ < collarParam δ 1 (1/4)` from the end `e`
    obtain ⟨e, τ, hτ0, hτ1, hτη, rfl⟩ :
        ∃ (e : Bool) (τ : ℝ), 0 ≤ τ ∧ τ ≤ 1 ∧ τ < collarParam δ 1 (1 / 4) ∧ s = endAt e τ := by
      rcases hlt with hlt | hlt
      · exact ⟨false, s, hs.1, hs.2, hlt, rfl⟩
      · exact ⟨true, 1 - s, by linarith [hs.2], by linarith [hs.1], by linarith,
          (sub_sub_cancel 1 s).symm⟩
    have hτε : τ ∈ Icc (0 : ℝ) ε := ⟨hτ0, hτη.le.trans hPδ⟩
    rcases he' j e with ⟨j'', e'', h''⟩ | hfree
    · have hmem : endAt e'' τ ∈ Icc (0 : ℝ) 1 := by
        cases e''
        · exact ⟨hτ0, hτ1⟩
        · exact ⟨by change 0 ≤ 1 - τ; linarith, by change 1 - τ ≤ 1; linarith⟩
      refine hfar j'' (endAt e'' τ) hmem ?_ ((h'' τ hτε 0).symm.trans heq)
      cases e''
      · exact Or.inl hτη
      · exact Or.inr (by change 1 - collarParam δ 1 (1 / 4) < 1 - τ; linarith)
    · exact hK (heq ▸ hfree.2 τ hτε)

end Bigon

end Skein
