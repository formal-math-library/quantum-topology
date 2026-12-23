/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonRules.CollarAgree

/-!
# Collars of two germs of which the first has more ends

Two germs of tangles of the thickened strip are compared, of which the first has the ends of
the second and further ends, the *free* ends, near which its arcs lie in a set `K`.  If the two
germs have the same transversals through the points outside `K` off the walls, then their
collars have framed sets in the box which agree outside every set `Kb` of the box that contains
the image of `K` and the end zones of the collars of the free ends.

This is `Skein.Bigon.germFraming_collar_iff` for germs which do not have the same ends: an
exchange of two strands at a wall removes two ends.  The three zones of a collar are treated as
there.  In the end zone of a free end the collar of the first germ lies in `Kb`.  In the middle
zone of the second germ a point of a core outside `K` is not at a parameter of an end zone of
the first germ: at an end which the two germs share this is the injectivity of the cores of the
second germ, and near a free end the arcs of the first germ lie in `K`.

## Main statements

* `Skein.Bigon.germFraming_collar_iff_of_ends`: the framed sets in the box of the collars of
  the two germs agree outside `Kb`.
-/

open scoped Manifold ContDiff Topology
open Set Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {n m n' m' : ℕ}

/-! ### The end zones of a germ -/

/-- A point of an arc of a germ at a distance `τ < η` from an end is not a point of a closed
core of the germ, nor a point of one of its arcs at a distance `≥ η` from both ends. -/
theorem ne_of_endAt_of_lt {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) {η τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hτη : τ < η) (j₁ : Fin m) (e₁ : Bool) :
    (∀ i s, a j₁ (endAt e₁ τ, 0) ≠ c i (s, 0)) ∧
      ∀ j, ∀ σ ∈ Icc η (1 - η), a j₁ (endAt e₁ τ, 0) ≠ a j (σ, 0) := by
  have hmem : endAt e₁ τ ∈ Icc (0 : ℝ) 1 := by
    cases e₁
    · exact hτ
    · exact ⟨sub_nonneg.2 hτ.2, sub_le_self 1 hτ.1⟩
  refine ⟨fun i s heq => hg.closed_ne_arc i s j₁ _ hmem heq.symm, fun j σ hσ heq => ?_⟩
  obtain ⟨-, hστ⟩ := hg.arc_injective j₁ j _ hmem σ
    ⟨by linarith [hσ.1, hτ.1], by linarith [hσ.2, hτ.1]⟩ heq
  cases e₁
  · simp only [endAt, cond_false] at hστ
    linarith [hσ.1]
  · simp only [endAt, cond_true] at hστ
    linarith [hσ.2]

/-- Let every end of the arcs `a` be, up to the distance `ε`, an end of the arcs of the germ
`(c', a')`, or lie in `K`.  A point of an arc of `a` at a distance `< η ≤ ε` from an end is not
a point outside `K` of a closed core of the germ, nor a point outside `K` of one of its arcs at
a distance `≥ η` from both ends. -/
theorem ne_of_sameEndGerms_or_mem {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {c' : Fin n' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a' : Fin m' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hg' : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c' a')
    {K : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)} {ε η : ℝ}
    (he : ∀ (j : Fin m) (e : Bool),
      (∃ (j' : Fin m') (e' : Bool), ∀ τ ∈ Icc (0 : ℝ) ε, ∀ s : ℝ,
        a j (endAt e τ, s) = a' j' (endAt e' τ, s)) ∨
      ∀ τ ∈ Icc (0 : ℝ) ε, a j (endAt e τ, 0) ∈ K)
    (hη : η ≤ ε) {j : Fin m} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : s < η ∨ 1 - η < s) :
    (∀ i s', c' i (s', 0) ∉ K → a j (s, 0) ≠ c' i (s', 0)) ∧
      ∀ j', ∀ σ ∈ Icc η (1 - η), a' j' (σ, 0) ∉ K → a j (s, 0) ≠ a' j' (σ, 0) := by
  obtain ⟨e, τ, hτ0, hτ1, hτη, rfl⟩ :
      ∃ (e : Bool) (τ : ℝ), 0 ≤ τ ∧ τ ≤ 1 ∧ τ < η ∧ s = endAt e τ := by
    rcases h with h | h
    · exact ⟨false, s, hs.1, hs.2, h, rfl⟩
    · exact ⟨true, 1 - s, by linarith [hs.2], by linarith [hs.1], by linarith,
        (sub_sub_cancel 1 s).symm⟩
  rcases he j e with ⟨j₁, e₁, h₁⟩ | hK
  · rw [h₁ τ ⟨hτ0, hτη.le.trans hη⟩ 0]
    have key := ne_of_endAt_of_lt hg' ⟨hτ0, hτ1⟩ hτη j₁ e₁
    exact ⟨fun i s' _ => key.1 i s', fun j' σ hσ _ => key.2 j' σ hσ⟩
  · have hmem := hK τ ⟨hτ0, hτη.le.trans hη⟩
    exact ⟨fun i s' hn heq => hn (heq ▸ hmem), fun j' σ _ hn heq => hn (heq ▸ hmem)⟩

/-! ### The two halves -/

/-- One half of `Skein.Bigon.germFraming_collar_iff_of_ends`: a framed point outside `Kb` of the
collar of the germ with more ends is a framed point of the collar of the other germ. -/
theorem mem_germFraming_collar_of_mem_of_ends {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {c' : Fin n' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a' : Fin m' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    {K : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)} {Kb : Set (ℝ × ℝ × ℝ)} {ε δ : ℝ}
    (hδ : δ ∈ Ioc (0 : ℝ) ε) (hδ1 : δ ≤ 1) (hK : boxMap '' (collarPt '' K) ⊆ Kb)
    (he : SameEndGerms a a' ε)
    (he' : ∀ (j : Fin m) (e : Bool),
      (∃ (j' : Fin m') (e' : Bool), ∀ τ ∈ Icc (0 : ℝ) ε, ∀ s : ℝ,
        a j (endAt e τ, s) = a' j' (endAt e' τ, s)) ∨
      ∀ t ∈ Icc (0 : ℝ) (1 / 4), boxMap (collarArc δ 1 (a j) (endAt e t, 0)) ∈ Kb)
    (hrun : ∀ f, IsTransversal c a f → f 0 ∉ K →
      (f 0).1 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) → IsTransversal c' a' f)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q.1 ∉ Kb)
    (h : q ∈ germFraming (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (a j))) :
    q ∈ germFraming (fun i => collarClosed 1 (c' i)) (fun j => collarArc δ 1 (a' j)) := by
  have hδ' : δ ∈ Ioc (0 : ℝ) 1 := ⟨hδ.1, hδ1⟩
  have hδ'' : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.1.le, hδ1⟩
  have hPδ : collarParam δ 1 (1 / 4) ≤ ε :=
    (collarParam_le_of_le hδ'' (by norm_num) (by norm_num) le_rfl).trans hδ.2
  rcases h with ⟨j, t, ht, rfl⟩ | ⟨i, t, rfl⟩
  · rcases le_total t (1 / 4) with h14 | h14
    · -- the zone of the start of the arc
      rcases he' j false with ⟨j', e', h'⟩ | hKb
      · have hmem : cond e' (1 - t) t ∈ Icc (0 : ℝ) 1 := by
          cases e'
          · exact ht
          · exact ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩
        exact Or.inl ⟨j', _, hmem, boxMap_boxFrame_congr (Filter.Eventually.of_forall fun s =>
          collarArc_one_cond_eq (e := false) hδ'' hδ.2 h' ⟨ht.1, h14⟩ s)⟩
      · exact absurd (hKb t ⟨ht.1, h14⟩) hq
    · rcases le_total (3 / 4) t with h34 | h34
      · -- the zone of the end of the arc
        have h1t : endAt true (1 - t) = t := sub_sub_cancel 1 t
        rcases he' j true with ⟨j', e', h'⟩ | hKb
        · have hmem : cond e' (1 - (1 - t)) (1 - t) ∈ Icc (0 : ℝ) 1 := by
            cases e'
            · exact ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩
            · exact ⟨sub_nonneg.2 (sub_le_self 1 ht.1), sub_le_self 1 (sub_nonneg.2 ht.2)⟩
          refine Or.inl ⟨j', _, hmem,
            boxMap_boxFrame_congr (Filter.Eventually.of_forall fun s => ?_)⟩
          have hs := collarArc_one_cond_eq (e := true) hδ'' hδ.2 h'
            (τ := 1 - t) ⟨by linarith [ht.2], by linarith⟩ s
          rwa [show cond true (1 - (1 - t)) (1 - t) = t from sub_sub_cancel 1 t] at hs
        · have hmem := hKb (1 - t) ⟨by linarith [ht.2], by linarith⟩
          rw [h1t] at hmem
          exact absurd hmem hq
      · -- the middle zone
        have ht' : t ∈ Icc (1 / 4 : ℝ) (3 / 4) := ⟨h14, h34⟩
        have hσ : collarParam δ 1 t ∈
            Icc (collarParam δ 1 (1 / 4)) (1 - collarParam δ 1 (1 / 4)) := by
          rw [← image_collarParam_one_Icc hδ']
          exact mem_image_of_mem _ ht'
        have hP0 := collarParam_one_quarter_pos hδ'
        have hσ01 : collarParam δ 1 t ∈ Icc (0 : ℝ) 1 :=
          ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
        have hA : ∀ u, collarArc δ 1 (a j) (t, u) = collarPt (a j (collarParam δ 1 t, u)) :=
          collarArc_one_of_mem δ (a j) ht'
        have htr : IsTransversal c a fun u => a j (collarParam δ 1 t, u) :=
          ⟨Sum.inr j, _, hσ01, fun u _ => rfl⟩
        have hK' : a j (collarParam δ 1 t, 0) ∉ K := fun hK' =>
          hq (hK ⟨_, ⟨_, hK', rfl⟩, congrArg boxMap (hA 0).symm⟩)
        have hX : (a j (collarParam δ 1 t, 0)).1 ∉
            ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := by
          rw [hg.fst_mem_boundary_iff j hσ01 0, not_or]
          exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
        have hmem := mem_germFraming_collar_of_isTransversal hδ' (hrun _ htr hK' hX)
          fun j' s' hs' hlt => (ne_of_sameEndGerms hg he hPδ hs' hlt).2 j _ hσ
        rwa [← boxMap_boxFrame_congr (b := collarArc δ 1 (a j)) (t := t)
          (b' := fun p => collarPt (a j (collarParam δ 1 t, p.2))) (t' := 0)
          (Filter.Eventually.of_forall hA)] at hmem
  · -- a closed component
    have hC : ∀ u, collarClosed 1 (c i) (t, u) = collarPt (c i (t, u)) := fun u =>
      collarClosed_one (c i) (t, u)
    have htr : IsTransversal c a fun u => c i (t, u) :=
      ⟨Sum.inl i, t, mem_univ _, fun u _ => rfl⟩
    have hK' : c i (t, 0) ∉ K := fun hK' =>
      hq (hK ⟨_, ⟨_, hK', rfl⟩, congrArg boxMap (hC 0).symm⟩)
    have hX : (c i (t, 0)).1 ∉
            ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := by
      rw [← mem_boundary_prod_iff]
      exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
        (hg.closed.2.2.2.2 i t)
    have hmem := mem_germFraming_collar_of_isTransversal hδ' (hrun _ htr hK' hX)
      fun j' s' hs' hlt => ((ne_of_sameEndGerms hg he hPδ hs' hlt).1 i t)
    rwa [← boxMap_boxFrame_congr (b := collarClosed 1 (c i)) (t := t)
      (b' := fun p => collarPt (c i (t, p.2))) (t' := 0)
      (Filter.Eventually.of_forall hC)] at hmem

/-- The other half of `Skein.Bigon.germFraming_collar_iff_of_ends`: a framed point outside `Kb`
of the collar of the germ with fewer ends is a framed point of the collar of the germ with more
ends. -/
theorem mem_germFraming_collar_of_mem_of_ends' {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {c' : Fin n' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a' : Fin m' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hg' : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c' a')
    {K : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)} {Kb : Set (ℝ × ℝ × ℝ)} {ε δ : ℝ}
    (hδ : δ ∈ Ioc (0 : ℝ) ε) (hδ1 : δ ≤ 1) (hK : boxMap '' (collarPt '' K) ⊆ Kb)
    (he : SameEndGerms a a' ε)
    (he' : ∀ (j : Fin m) (e : Bool),
      (∃ (j' : Fin m') (e' : Bool), ∀ τ ∈ Icc (0 : ℝ) ε, ∀ s : ℝ,
        a j (endAt e τ, s) = a' j' (endAt e' τ, s)) ∨
      ∀ τ ∈ Icc (0 : ℝ) ε, a j (endAt e τ, 0) ∈ K)
    (hrun' : ∀ f, IsTransversal c' a' f → f 0 ∉ K →
      (f 0).1 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) → IsTransversal c a f)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q.1 ∉ Kb)
    (h : q ∈ germFraming (fun i => collarClosed 1 (c' i)) (fun j => collarArc δ 1 (a' j))) :
    q ∈ germFraming (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (a j)) := by
  have hδ' : δ ∈ Ioc (0 : ℝ) 1 := ⟨hδ.1, hδ1⟩
  have hδ'' : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.1.le, hδ1⟩
  have hPδ : collarParam δ 1 (1 / 4) ≤ ε :=
    (collarParam_le_of_le hδ'' (by norm_num) (by norm_num) le_rfl).trans hδ.2
  rcases h with ⟨j', t, ht, rfl⟩ | ⟨i, t, rfl⟩
  · rcases le_total t (1 / 4) with h14 | h14
    · -- the zone of the start of the arc
      obtain ⟨j, e, h'⟩ := he j' false
      have hmem : cond e (1 - t) t ∈ Icc (0 : ℝ) 1 := by
        cases e
        · exact ht
        · exact ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩
      exact Or.inl ⟨j, _, hmem, boxMap_boxFrame_congr (Filter.Eventually.of_forall fun s =>
        collarArc_one_cond_eq (e := false) hδ'' hδ.2 h' ⟨ht.1, h14⟩ s)⟩
    · rcases le_total (3 / 4) t with h34 | h34
      · -- the zone of the end of the arc
        obtain ⟨j, e, h'⟩ := he j' true
        have hmem : cond e (1 - (1 - t)) (1 - t) ∈ Icc (0 : ℝ) 1 := by
          cases e
          · exact ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩
          · exact ⟨sub_nonneg.2 (sub_le_self 1 ht.1), sub_le_self 1 (sub_nonneg.2 ht.2)⟩
        refine Or.inl ⟨j, _, hmem,
          boxMap_boxFrame_congr (Filter.Eventually.of_forall fun s => ?_)⟩
        have hs := collarArc_one_cond_eq (e := true) hδ'' hδ.2 h'
          (τ := 1 - t) ⟨by linarith [ht.2], by linarith⟩ s
        rwa [show cond true (1 - (1 - t)) (1 - t) = t from sub_sub_cancel 1 t] at hs
      · -- the middle zone
        have ht' : t ∈ Icc (1 / 4 : ℝ) (3 / 4) := ⟨h14, h34⟩
        have hσ : collarParam δ 1 t ∈
            Icc (collarParam δ 1 (1 / 4)) (1 - collarParam δ 1 (1 / 4)) := by
          rw [← image_collarParam_one_Icc hδ']
          exact mem_image_of_mem _ ht'
        have hP0 := collarParam_one_quarter_pos hδ'
        have hσ01 : collarParam δ 1 t ∈ Icc (0 : ℝ) 1 :=
          ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
        have hA : ∀ u, collarArc δ 1 (a' j') (t, u) = collarPt (a' j' (collarParam δ 1 t, u)) :=
          collarArc_one_of_mem δ (a' j') ht'
        have htr : IsTransversal c' a' fun u => a' j' (collarParam δ 1 t, u) :=
          ⟨Sum.inr j', _, hσ01, fun u _ => rfl⟩
        have hK' : a' j' (collarParam δ 1 t, 0) ∉ K := fun hK' =>
          hq (hK ⟨_, ⟨_, hK', rfl⟩, congrArg boxMap (hA 0).symm⟩)
        have hX : (a' j' (collarParam δ 1 t, 0)).1 ∉
            ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := by
          rw [hg'.fst_mem_boundary_iff j' hσ01 0, not_or]
          exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
        have hmem := mem_germFraming_collar_of_isTransversal hδ' (hrun' _ htr hK' hX)
          fun j s hs hlt => (ne_of_sameEndGerms_or_mem hg' he' hPδ hs hlt).2 j' _ hσ hK'
        rwa [← boxMap_boxFrame_congr (b := collarArc δ 1 (a' j')) (t := t)
          (b' := fun p => collarPt (a' j' (collarParam δ 1 t, p.2))) (t' := 0)
          (Filter.Eventually.of_forall hA)] at hmem
  · -- a closed component
    have hC : ∀ u, collarClosed 1 (c' i) (t, u) = collarPt (c' i (t, u)) := fun u =>
      collarClosed_one (c' i) (t, u)
    have htr : IsTransversal c' a' fun u => c' i (t, u) :=
      ⟨Sum.inl i, t, mem_univ _, fun u _ => rfl⟩
    have hK' : c' i (t, 0) ∉ K := fun hK' =>
      hq (hK ⟨_, ⟨_, hK', rfl⟩, congrArg boxMap (hC 0).symm⟩)
    have hX : (c' i (t, 0)).1 ∉
            ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := by
      rw [← mem_boundary_prod_iff]
      exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
        (hg'.closed.2.2.2.2 i t)
    have hmem := mem_germFraming_collar_of_isTransversal hδ' (hrun' _ htr hK' hX)
      fun j s hs hlt => (ne_of_sameEndGerms_or_mem hg' he' hPδ hs hlt).1 i t hK'
    rwa [← boxMap_boxFrame_congr (b := collarClosed 1 (c' i)) (t := t)
      (b' := fun p => collarPt (c' i (t, p.2))) (t' := 0)
      (Filter.Eventually.of_forall hC)] at hmem

/-! ### The collars agree outside the box set -/

/-- **The collars of two germs of which the first has more ends.**  Let
every end of the arcs `a'` be, up to the distance `ε`, identically an end of the arcs `a`, and
let every end of `a` be such an end of `a'` or a *free* end: up to the distance `ε` it lies in
`K`, and the end zone of its collar lies, in the box, in `Kb`.  If the two germs have the same
transversals through the points outside `K` which are not on the walls, and `Kb` contains the
image of `K`, then for every width `δ ≤ ε` the framed sets in the box of their collars agree
outside `Kb`. -/
theorem germFraming_collar_iff_of_ends {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {c' : Fin n' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a' : Fin m' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hg' : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c' a')
    {K : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)} {Kb : Set (ℝ × ℝ × ℝ)} {ε δ : ℝ}
    (hδ : δ ∈ Ioc (0 : ℝ) ε) (hδ1 : δ ≤ 1) (hK : boxMap '' (collarPt '' K) ⊆ Kb)
    (he : SameEndGerms a a' ε)
    (he' : ∀ (j : Fin m) (e : Bool),
      (∃ (j' : Fin m') (e' : Bool), ∀ τ ∈ Icc (0 : ℝ) ε, ∀ s : ℝ,
        a j (endAt e τ, s) = a' j' (endAt e' τ, s)) ∨
      ((∀ τ ∈ Icc (0 : ℝ) ε, a j (endAt e τ, 0) ∈ K) ∧
        ∀ t ∈ Icc (0 : ℝ) (1 / 4), boxMap (collarArc δ 1 (a j) (endAt e t, 0)) ∈ Kb))
    (hrun : ∀ f, IsTransversal c a f → f 0 ∉ K →
      (f 0).1 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) → IsTransversal c' a' f)
    (hrun' : ∀ f, IsTransversal c' a' f → f 0 ∉ K →
      (f 0).1 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) → IsTransversal c a f)
    (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) (hq : q.1 ∉ Kb) :
    q ∈ germFraming (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (a j)) ↔
      q ∈ germFraming (fun i => collarClosed 1 (c' i)) (fun j => collarArc δ 1 (a' j)) :=
  ⟨mem_germFraming_collar_of_mem_of_ends hg hδ hδ1 hK he
      (fun j e => (he' j e).imp_right And.right) hrun hq,
    mem_germFraming_collar_of_mem_of_ends' hg' hδ hδ1 hK he
      (fun j e => (he' j e).imp_right And.left) hrun' hq⟩

end Skein.Bigon
