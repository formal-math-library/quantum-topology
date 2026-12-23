/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonRules.CollarPt
import Canon.Lemmas.Skein.BigonCollarProfile
import Canon.Lemmas.Skein.BigonCollarReverse
import Canon.Lemmas.Skein.Wall.Ends

/-!
# Collars of two germs with the same ends and the same transversals

Two germs of tangles of the thickened strip which have identically the same arcs near the ends,
and the same transversals through the points outside a set `K` off the walls, have collars
whose framed sets in the box agree outside the image of `K`.

The collar of width `δ` at the time `1` of an arc has three zones.  At the parameters `t ≤ 1/4`
and `t ≥ 3/4` it is made of the arc at the parameters up to the distance `δ` from an end, where
the two germs are the same maps.  At the parameters `1/4 ≤ t ≤ 3/4`, and along a closed
component, a point of the collar with its transversal is the image under `Skein.Bigon.collarPt`
of a point of a core with its transversal, which is a transversal of the other germ; it is not
at a parameter of the end zones of the other germ, because the cores of a germ are injective.

## Main statements

* `Skein.Bigon.collarArc_one_cond_eq`: the collars of two arcs which agree near an end agree
  in the end zone.
* `Skein.Bigon.germFraming_collar_iff`: the framed sets in the box of the collars of the two
  germs agree outside the image of `K`.
-/

open scoped Manifold ContDiff Topology
open Set Skein.KRel

noncomputable section

namespace Skein

namespace Bigon

variable {n m n' m' : ℕ}

/-! ### The collar at the time `1` -/

/-- Two arcs which agree up to the distance `ε` from their starts have, for a width `δ ≤ ε`,
collars at the time `1` which agree at the parameters `t ≤ 1/4`. -/
theorem collarArc_one_eq_of_forall_eq {a a' : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {ε δ : ℝ}
    (hδ : δ ∈ Icc (0 : ℝ) 1) (hε : δ ≤ ε) (h : ∀ τ ∈ Icc (0 : ℝ) ε, ∀ s, a (τ, s) = a' (τ, s))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 4)) (s : ℝ) :
    collarArc δ 1 a (t, s) = collarArc δ 1 a' (t, s) := by
  have hP : collarParam δ 1 t ∈ Icc (0 : ℝ) ε :=
    ⟨(collarParam_mem hδ 1 ⟨ht.1, by linarith [ht.2]⟩).1,
      (collarParam_le_of_le hδ (by norm_num) ht.1 ht.2).trans hε⟩
  simp only [collarArc]
  rw [h _ hP s, h 0 ⟨le_rfl, hδ.1.trans hε⟩ 0,
    collarShift_of_ge (by linarith [ht.2] : 1 / 4 ≤ 1 - t), zero_mul, zero_mul]

/-- Two arcs which agree up to the distance `ε` from an end of each (the end `t = 1` run
backwards when the flag is `true`) have, for a width `δ ≤ ε`, collars at the time `1` which
agree up to the distance `1/4` from these ends. -/
theorem collarArc_one_cond_eq {a a' : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {ε δ : ℝ}
    (hδ : δ ∈ Icc (0 : ℝ) 1) (hε : δ ≤ ε) {e e' : Bool}
    (h : ∀ τ ∈ Icc (0 : ℝ) ε, ∀ s, a (cond e (1 - τ) τ, s) = a' (cond e' (1 - τ) τ, s)) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) (1 / 4)) (s : ℝ) :
    collarArc δ 1 a (cond e (1 - τ) τ, s) = collarArc δ 1 a' (cond e' (1 - τ) τ, s) := by
  have key : ∀ (b : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (e : Bool),
      collarArc δ 1 b (cond e (1 - τ) τ, s) =
        collarArc δ 1 (fun p => b (cond e (1 - p.1) p.1, p.2)) (τ, s) := by
    intro b e
    cases e
    · rfl
    · exact (congrFun (collarArc_comp_reverse δ 1 b) (τ, s)).symm
  rw [key a e, key a' e']
  exact collarArc_one_eq_of_forall_eq hδ hε h hτ s

/-! ### The point and the frame in the box -/

/-- The point and the framing vector in the box of a component of a germ at a parameter depend
only on the transversal at this parameter, near the core. -/
theorem boxMap_boxFrame_congr {b b' : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {t t' : ℝ}
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), b (t, s) = b' (t', s)) :
    (boxMap (b (t, 0)), boxFrame b t) = (boxMap (b' (t', 0)), boxFrame b' t') := by
  have h0 : b (t, 0) = b' (t', 0) := h.self_of_nhds
  have hd : deriv (fun s => boxStd (b (t, s))) 0 = deriv (fun s => boxStd (b' (t', s))) 0 :=
    Filter.EventuallyEq.deriv_eq (h.mono fun s hs => by simp only [hs])
  rw [boxFrame, boxFrame, h0, hd]

/-! ### The change of the parameter in the middle zone -/

/-- The change of the parameter at the time `1` is positive at `1/4`. -/
theorem collarParam_one_quarter_pos {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    0 < collarParam δ 1 (1 / 4) := by
  have h := strictMonoOn_collarParam hδ 1 (a := 1 / 8) (b := 1 / 4)
    ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  rwa [collarParam_time_one_of_le δ le_rfl] at h

/-- The change of the parameter at the time `1` carries `[1/4, 3/4]` onto the interval between
its value at `1/4` and the symmetric value. -/
theorem image_collarParam_one_Icc {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    collarParam δ 1 '' Icc (1 / 4 : ℝ) (3 / 4) =
      Icc (collarParam δ 1 (1 / 4)) (1 - collarParam δ 1 (1 / 4)) := by
  have hδ' : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.1.le, hδ.2⟩
  have h34 : collarParam δ 1 (3 / 4) = 1 - collarParam δ 1 (1 / 4) := by
    rw [← collarParam_one_sub]
    norm_num
  have hcont : Continuous (collarParam δ 1) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_collarParam δ 1 t).continuousAt
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    rw [← h34]
    exact ⟨monotone_collarParam hδ' 1 ht.1, monotone_collarParam hδ' 1 ht.2⟩
  · rw [← h34]
    exact intermediate_value_Icc (by norm_num) hcont.continuousOn

/-! ### The end zones of the other germ -/

/-- Let every end of the arcs `a'` be, up to the distance `ε`, an end of the arcs of the germ
`(c, a)`.  A point of an arc of `a'` at a distance `< η ≤ ε` from an end is not a point of a
closed core of the germ, nor a point of one of its arcs at a distance `≥ η` from both ends. -/
theorem ne_of_sameEndGerms {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a' : Fin m' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) {ε η : ℝ}
    (he : SameEndGerms a a' ε) (hη : η ≤ ε) {j' : Fin m'} {s' : ℝ} (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : s' < η ∨ 1 - η < s') :
    (∀ i s, a' j' (s', 0) ≠ c i (s, 0)) ∧ ∀ j, ∀ σ ∈ Icc η (1 - η), a' j' (s', 0) ≠ a j (σ, 0) := by
  obtain ⟨e', τ, hτ0, hτ1, hτη, rfl⟩ :
      ∃ (e' : Bool) (τ : ℝ), 0 ≤ τ ∧ τ ≤ 1 ∧ τ < η ∧ s' = cond e' (1 - τ) τ := by
    rcases h with h | h
    · exact ⟨false, s', hs'.1, hs'.2, h, rfl⟩
    · exact ⟨true, 1 - s', by linarith [hs'.2], by linarith [hs'.1], by linarith,
        (sub_sub_cancel 1 s').symm⟩
  obtain ⟨j₁, e₁, h₁⟩ := he j' e'
  have h₂ : a' j' (cond e' (1 - τ) τ, 0) = a j₁ (cond e₁ (1 - τ) τ, 0) :=
    h₁ τ ⟨hτ0, hτη.le.trans hη⟩ 0
  have hmem : cond e₁ (1 - τ) τ ∈ Icc (0 : ℝ) 1 := by
    cases e₁
    · exact ⟨hτ0, hτ1⟩
    · exact ⟨sub_nonneg.2 hτ1, sub_le_self 1 hτ0⟩
  rw [h₂]
  refine ⟨fun i s heq => hg.closed_ne_arc i s j₁ _ hmem heq.symm, fun j σ hσ heq => ?_⟩
  obtain ⟨-, hστ⟩ := hg.arc_injective j₁ j _ hmem σ
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ heq
  cases e₁
  · simp only [cond_false] at hστ
    linarith [hσ.1]
  · simp only [cond_true] at hστ
    linarith [hσ.2]

/-! ### Transversals and the collar -/

/-- A transversal `g` of a system of bands which is not through a point of an arc at a distance
`< collarParam δ 1 (1/4)` from an end gives, under the squeeze, a framed point of the collar of
the system of width `δ` in the box. -/
theorem mem_germFraming_collar_of_isTransversal {c' : Fin n' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a' : Fin m' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1)
    {g : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (htr : IsTransversal c' a' g)
    (hg : ∀ (j' : Fin m') (s' : ℝ), s' ∈ Icc (0 : ℝ) 1 →
      s' < collarParam δ 1 (1 / 4) ∨ 1 - collarParam δ 1 (1 / 4) < s' → a' j' (s', 0) ≠ g 0) :
    (boxMap (collarPt (g 0)), boxFrame (fun p => collarPt (g p.2)) 0) ∈
      germFraming (fun i => collarClosed 1 (c' i)) (fun j => collarArc δ 1 (a' j)) := by
  obtain ⟨k', s', hs', h⟩ := htr
  have hnhds : {u | Sum.elim c' a' k' (s', u) = g u} ∈ 𝓝 (0 : ℝ) :=
    Filter.mem_of_superset (Icc_mem_nhds (by norm_num) (by norm_num)) h
  have h0 : Sum.elim c' a' k' (s', 0) = g 0 := h 0 ⟨by norm_num, by norm_num⟩
  cases k' with
  | inl i' =>
    refine Or.inr ⟨i', s', ?_⟩
    refine boxMap_boxFrame_congr (b := fun p => collarPt (g p.2))
      (Filter.mem_of_superset hnhds fun u hu => ?_)
    change collarPt (g u) = collarClosed 1 (c' i') (s', u)
    rw [collarClosed_one, ← hu]
    rfl
  | inr j' =>
    have hs01 : s' ∈ Icc (0 : ℝ) 1 := hs'
    have hmem : s' ∈ Icc (collarParam δ 1 (1 / 4)) (1 - collarParam δ 1 (1 / 4)) := by
      by_contra hne
      rw [mem_Icc, not_and_or, not_le, not_le] at hne
      exact hg j' s' hs01 hne h0
    rw [← image_collarParam_one_Icc hδ] at hmem
    obtain ⟨t', ht', hPt'⟩ := hmem
    refine Or.inl ⟨j', t', ⟨by linarith [ht'.1], by linarith [ht'.2]⟩, ?_⟩
    refine boxMap_boxFrame_congr (b := fun p => collarPt (g p.2))
      (Filter.mem_of_superset hnhds fun u hu => ?_)
    change collarPt (g u) = collarArc δ 1 (a' j') (t', u)
    rw [collarArc_one_of_mem δ (a' j') ht' u, hPt', ← hu]
    rfl

/-- One half of `Skein.Bigon.germFraming_collar_iff`: a framed point of the collar of the first
germ outside the image of `K` is a framed point of the collar of the second germ. -/
theorem mem_germFraming_collar_of_mem {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {c' : Fin n' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a' : Fin m' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    {K : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)} {ε δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) ε) (hδ1 : δ ≤ 1)
    (he : SameEndGerms a a' ε) (he' : SameEndGerms a' a ε)
    (hrun : ∀ f, IsTransversal c a f → f 0 ∉ K →
      (f 0).1 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) → IsTransversal c' a' f)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q.1 ∉ boxMap '' (collarPt '' K))
    (h : q ∈ germFraming (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (a j))) :
    q ∈ germFraming (fun i => collarClosed 1 (c' i)) (fun j => collarArc δ 1 (a' j)) := by
  have hδ' : δ ∈ Ioc (0 : ℝ) 1 := ⟨hδ.1, hδ1⟩
  have hδ'' : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.1.le, hδ1⟩
  have hP0 := collarParam_one_quarter_pos hδ'
  have hPδ : collarParam δ 1 (1 / 4) ≤ ε :=
    (collarParam_le_of_le hδ'' (by norm_num) (by norm_num) le_rfl).trans hδ.2
  rcases h with ⟨j, t, ht, rfl⟩ | ⟨i, t, rfl⟩
  · rcases le_total t (1 / 4) with h14 | h14
    · -- the zone of the start of the arc
      obtain ⟨j', e', h'⟩ := he' j false
      have hmem : cond e' (1 - t) t ∈ Icc (0 : ℝ) 1 := by
        cases e'
        · exact ht
        · exact ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩
      exact Or.inl ⟨j', _, hmem, boxMap_boxFrame_congr (Filter.Eventually.of_forall fun s =>
        collarArc_one_cond_eq (e := false) hδ'' hδ.2 h' ⟨ht.1, h14⟩ s)⟩
    · rcases le_total (3 / 4) t with h34 | h34
      · -- the zone of the end of the arc
        obtain ⟨j', e', h'⟩ := he' j true
        have hmem : cond e' (1 - (1 - t)) (1 - t) ∈ Icc (0 : ℝ) 1 := by
          cases e'
          · exact ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩
          · exact ⟨sub_nonneg.2 (sub_le_self 1 ht.1), sub_le_self 1 (sub_nonneg.2 ht.2)⟩
        refine Or.inl ⟨j', _, hmem, boxMap_boxFrame_congr (Filter.Eventually.of_forall fun s => ?_)⟩
        have hs := collarArc_one_cond_eq (e := true) hδ'' hδ.2 h'
          (τ := 1 - t) ⟨by linarith [ht.2], by linarith⟩ s
        rwa [show cond true (1 - (1 - t)) (1 - t) = t from sub_sub_cancel 1 t] at hs
      · -- the middle zone
        have ht' : t ∈ Icc (1 / 4 : ℝ) (3 / 4) := ⟨h14, h34⟩
        have hσ : collarParam δ 1 t ∈
            Icc (collarParam δ 1 (1 / 4)) (1 - collarParam δ 1 (1 / 4)) := by
          rw [← image_collarParam_one_Icc hδ']
          exact mem_image_of_mem _ ht'
        have hσ01 : collarParam δ 1 t ∈ Icc (0 : ℝ) 1 :=
          ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
        have hA : ∀ u, collarArc δ 1 (a j) (t, u) = collarPt (a j (collarParam δ 1 t, u)) :=
          collarArc_one_of_mem δ (a j) ht'
        have htr : IsTransversal c a fun u => a j (collarParam δ 1 t, u) :=
          ⟨Sum.inr j, _, hσ01, fun u _ => rfl⟩
        have hK : a j (collarParam δ 1 t, 0) ∉ K := fun hK =>
          hq ⟨_, ⟨_, hK, rfl⟩, congrArg boxMap (hA 0).symm⟩
        have hX : (a j (collarParam δ 1 t, 0)).1 ∉
            ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := by
          rw [hg.fst_mem_boundary_iff j hσ01 0, not_or]
          exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
        have hmem := mem_germFraming_collar_of_isTransversal hδ' (hrun _ htr hK hX)
          fun j' s' hs' hlt => (ne_of_sameEndGerms hg he hPδ hs' hlt).2 j _ hσ
        rwa [← boxMap_boxFrame_congr (b := collarArc δ 1 (a j)) (t := t)
          (b' := fun p => collarPt (a j (collarParam δ 1 t, p.2))) (t' := 0)
          (Filter.Eventually.of_forall hA)] at hmem
  · -- a closed component
    have hC : ∀ u, collarClosed 1 (c i) (t, u) = collarPt (c i (t, u)) := fun u =>
      collarClosed_one (c i) (t, u)
    have htr : IsTransversal c a fun u => c i (t, u) :=
      ⟨Sum.inl i, t, mem_univ _, fun u _ => rfl⟩
    have hK : c i (t, 0) ∉ K := fun hK => hq ⟨_, ⟨_, hK, rfl⟩, congrArg boxMap (hC 0).symm⟩
    have hX : (c i (t, 0)).1 ∉
            ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := by
      rw [← mem_boundary_prod_iff]
      exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
        (hg.closed.2.2.2.2 i t)
    have hmem := mem_germFraming_collar_of_isTransversal hδ' (hrun _ htr hK hX)
      fun j' s' hs' hlt => ((ne_of_sameEndGerms hg he hPδ hs' hlt).1 i t)
    rwa [← boxMap_boxFrame_congr (b := collarClosed 1 (c i)) (t := t)
      (b' := fun p => collarPt (c i (t, p.2))) (t' := 0)
      (Filter.Eventually.of_forall hC)] at hmem

/-- **The collars of two germs with the same ends and the same transversals.**  Let two germs of
tangles of the strip have identically the same arcs up to the distance `ε` from the ends, in both
directions, and the same transversals through the points outside `K` which are not on the walls.
Then for every width `δ ≤ ε` the framed sets in the box of their collars agree outside the image
of `K`. -/
theorem germFraming_collar_iff {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {c' : Fin n' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a' : Fin m' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hg' : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c' a')
    {K : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)} {ε δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) ε) (hδ1 : δ ≤ 1)
    (he : SameEndGerms a a' ε) (he' : SameEndGerms a' a ε)
    (hrun : ∀ f, IsTransversal c a f → f 0 ∉ K →
      (f 0).1 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) → IsTransversal c' a' f)
    (hrun' : ∀ f, IsTransversal c' a' f → f 0 ∉ K →
      (f 0).1 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) → IsTransversal c a f)
    (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) (hq : q.1 ∉ boxMap '' (collarPt '' K)) :
    q ∈ germFraming (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (a j)) ↔
      q ∈ germFraming (fun i => collarClosed 1 (c' i)) (fun j => collarArc δ 1 (a' j)) :=
  ⟨mem_germFraming_collar_of_mem hg hδ hδ1 he he' hrun hq,
    mem_germFraming_collar_of_mem hg' hδ hδ1 he' he hrun' hq⟩

end Bigon

end Skein
