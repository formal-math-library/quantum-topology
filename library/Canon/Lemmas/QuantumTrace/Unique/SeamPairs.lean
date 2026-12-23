/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.ArcSystem
import Canon.Lemmas.Skein.Cut.SeamGlueMatched

/-!
# Gluing a tangle whose ends over the wall are listed in matched pairs

Let `j : S₀ → S` cut the oriented surface `S` along a wall curve (`Skein.IsWallCut`), and let
the ends over the wall of a tangle of the cut surface be listed in pairs `endsA i`, `endsB i`,
`i : Fin N`, the middle points of the two ends of a pair having the same image in `S × ℝ`.  The
tangle is then glued to a tangle of `S` with `N` arcs fewer, up to an isotopy of the tangle of
the cut surface (`Skein.IsWallCut.exists_isTangleParam_lifts_of_matched`), and the lifts of the
glued tangle are counted here by the states of the `N` pairs: they are the isotoped tangle of
the cut surface with the states of the glued tangle at the ends which are not listed and one
state `t i` at the two ends of the `i`-th pair (`Skein.restate`), each choice of `t` once.

## Main statements

* `Skein.IsCutMap.eq_or_exists_pair_of_middle_eq`: two ends whose middle points have the same
  image are equal or form one of the pairs.
* `Skein.IsWallCut.exists_isTangleParam_lifts_of_pairs`: the glued tangle, its number of arcs,
  its ends and its lifts.
-/

open scoped Manifold ContDiff Topology
open Set Function

universe u

namespace Skein

section Restate

variable {m N : ℕ}

/-- The restated state at a listed end is the new state. -/
theorem restate_apply_of_injective (σ : Fin m → Bool → ℤˣ) {ends : Fin N → Fin m × Bool}
    (hends : Injective ends) (t : Fin N → ℤˣ) (i : Fin N) :
    restate σ ends t (ends i).1 (ends i).2 = t i :=
  hends.extend_apply t _ i

/-- The restated state at an end which is not listed is the old state. -/
theorem restate_apply_of_notMem (σ : Fin m → Bool → ℤˣ) {ends : Fin N → Fin m × Bool}
    (t : Fin N → ℤˣ) {p : Fin m × Bool} (hp : p ∉ range ends) :
    restate σ ends t p.1 p.2 = σ p.1 p.2 :=
  Function.extend_apply' _ _ _ hp

end Restate

section General

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {j : S₀ → S} {W : Set S} {n m : ℕ}
  {c₀ : Fin n → ℝ × ℝ → S₀ × ℝ} {a₀ : Fin m → ℝ × ℝ → S₀ × ℝ}

omit [IsManifold (𝓡∂ 2) ∞ S₀] in
/-- Two ends of a boundary tangle with the same middle point are the same end. -/
theorem IsTangleParam.end_eq_of_middle_eq {X : Set S₀} (h₀ : IsTangleParam (𝓡∂ 2) X c₀ a₀)
    {q q' : Fin m × Bool}
    (h : a₀ q.1 (endParam q.2, 0) = a₀ q'.1 (endParam q'.2, 0)) : q = q' := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨h1, h2⟩ := h₀.1.2.2.2.1 q.1 q'.1 _ (endParam_mem_bandRect q.2 h0) _
    (endParam_mem_bandRect q'.2 h0) h
  exact Prod.ext h1 (endParam_injective (congrArg Prod.fst h2))

omit [IsManifold (𝓡∂ 2) ∞ S₀] [IsManifold (𝓡∂ 2) ∞ S] in
/-- **Ends over one point are matched.**  Let `j` be a cut map, and let the ends over the wall
of a tangle of the cut surface be listed in matched pairs `endsA i`, `endsB i`, the middle
points of the two ends of a pair having the same image.  Two ends whose middle points have the
same image are the same end or the two ends of a pair. -/
theorem IsCutMap.eq_or_exists_pair_of_middle_eq (hj : IsCutMap j W)
    (h₀ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₀) c₀ a₀) {N : ℕ}
    {endsA endsB : Fin N → Fin m × Bool} (hAB : ∀ i i', endsA i ≠ endsB i')
    (hW : ∀ q : Fin m × Bool, j (a₀ q.1 (endParam q.2, 0)).1 ∈ W ↔
      q ∈ range endsA ∨ q ∈ range endsB)
    (hmatch : ∀ i, Prod.map j (id : ℝ → ℝ) (a₀ (endsA i).1 (endParam (endsA i).2, 0)) =
      Prod.map j (id : ℝ → ℝ) (a₀ (endsB i).1 (endParam (endsB i).2, 0)))
    {q q' : Fin m × Bool}
    (hq : Prod.map j (id : ℝ → ℝ) (a₀ q.1 (endParam q.2, 0)) =
      Prod.map j (id : ℝ → ℝ) (a₀ q'.1 (endParam q'.2, 0))) :
    q = q' ∨ ∃ i, (q = endsA i ∧ q' = endsB i) ∨ (q = endsB i ∧ q' = endsA i) := by
  -- ends with the same image and the same base point are equal
  have hbase : ∀ q q' : Fin m × Bool, Prod.map j (id : ℝ → ℝ) (a₀ q.1 (endParam q.2, 0)) =
      Prod.map j (id : ℝ → ℝ) (a₀ q'.1 (endParam q'.2, 0)) →
      (a₀ q.1 (endParam q.2, 0)).1 = (a₀ q'.1 (endParam q'.2, 0)).1 → q = q' :=
    fun q q' h1 h2 => h₀.end_eq_of_middle_eq (Prod.ext h2 (congrArg (fun r : S × ℝ => r.2) h1))
  have hfst : ∀ q q' : Fin m × Bool, Prod.map j (id : ℝ → ℝ) (a₀ q.1 (endParam q.2, 0)) =
      Prod.map j (id : ℝ → ℝ) (a₀ q'.1 (endParam q'.2, 0)) →
      j (a₀ q.1 (endParam q.2, 0)).1 = j (a₀ q'.1 (endParam q'.2, 0)).1 :=
    fun q q' h1 => congrArg (fun r : S × ℝ => r.1) h1
  -- an end over the point of a pair is one of the two ends of the pair
  have hclaim : ∀ (i : Fin N) (q'' : Fin m × Bool),
      Prod.map j (id : ℝ → ℝ) (a₀ q''.1 (endParam q''.2, 0)) =
        Prod.map j (id : ℝ → ℝ) (a₀ (endsA i).1 (endParam (endsA i).2, 0)) →
      q'' = endsA i ∨ q'' = endsB i := by
    intro i q'' h1
    rcases hj.fibre_le_two _ _ _ (hfst _ _ h1) (hfst _ _ (hmatch i)) with h2 | h2 | h2
    · exact Or.inl (hbase _ _ h1 h2)
    · exact absurd (hbase _ _ (hmatch i) h2) (hAB i i)
    · exact Or.inr (hbase _ _ (h1.trans (hmatch i)) h2)
  by_cases hqq : q = q'
  · exact Or.inl hqq
  refine Or.inr ?_
  have hne : (a₀ q.1 (endParam q.2, 0)).1 ≠ (a₀ q'.1 (endParam q'.2, 0)).1 :=
    fun h2 => hqq (hbase _ _ hq h2)
  have hw : j (a₀ q.1 (endParam q.2, 0)).1 ∈ W :=
    (hj.eq_of_eq _ _ (hfst _ _ hq)).resolve_left hne
  rcases (hW q).1 hw with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rcases hclaim i q' hq.symm with h3 | h3
    · exact absurd h3.symm hqq
    · exact ⟨i, Or.inl ⟨rfl, h3⟩⟩
  · rcases hclaim i q' (hq.symm.trans (hmatch i).symm) with h3 | h3
    · exact ⟨i, Or.inr ⟨rfl, h3⟩⟩
    · exact absurd h3.symm hqq

/-- **Gluing a tangle with listed matched ends: the lifts.**  Let `j : S₀ → S` cut the oriented
surface `S` along the wall curve `W`, and let the ends over the wall of the tangle `(c₀, a₀)` of
the cut surface be the ends `endsA i` and `endsB i`, `i : Fin N`, all different, the middle
points of `endsA i` and `endsB i` having the same image in `S × ℝ`.  Then there are

* a tangle `(c', a')` of the cut surface, isotopic to `(c₀, a₀)` for every labelling of the
  ends;
* a tangle `(c, a)` of `S` with `N` arcs fewer, and a bijection `f` of the ends of the
  rectangles `a k` to the ends of the rectangles of `a₀` which are not listed, the middle point
  of each end of `a` being the image of the middle point of the corresponding end,

such that for all states `σ` of the ends of `a₀` the lifts of the stated tangle `(c, a)` with
the states `σ ∘ f` are the stated tangles `(c', a')` with the states `σ` changed to `t i` at the
ends `endsA i` and `endsB i`, one for each `t : Fin N → ℤˣ`. -/
theorem IsWallCut.exists_isTangleParam_lifts_of_pairs [T2Space S₀] (h : IsWallCut o₀ o j W)
    (h₀ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₀) c₀ a₀) {N : ℕ}
    {endsA endsB : Fin N → Fin m × Bool} (hA : Injective endsA) (hB : Injective endsB)
    (hAB : ∀ i i', endsA i ≠ endsB i')
    (hW : ∀ q : Fin m × Bool, j (a₀ q.1 (endParam q.2, 0)).1 ∈ W ↔
      q ∈ range endsA ∨ q ∈ range endsB)
    (hmatch : ∀ i, Prod.map j (id : ℝ → ℝ) (a₀ (endsA i).1 (endParam (endsA i).2, 0)) =
      Prod.map j (id : ℝ → ℝ) (a₀ (endsB i).1 (endParam (endsB i).2, 0))) :
    ∃ (c' : Fin n → ℝ × ℝ → S₀ × ℝ) (a' : Fin m → ℝ × ℝ → S₀ × ℝ)
      (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₀) c' a') (n' m' : ℕ)
      (c : Fin n' → ℝ × ℝ → S × ℝ) (a : Fin m' → ℝ × ℝ → S × ℝ)
      (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) (f : Fin m' × Bool → Fin m × Bool),
      (∀ {L : Type} (σ : Fin m → Bool → L),
        (StatedTangle.ofParam h₀ σ).IsotopicB (StatedTangle.ofParam h' σ)) ∧
      m' + N = m ∧ Injective f ∧ (∀ q, q ∈ range f ↔ q ∉ range endsA ∧ q ∉ range endsB) ∧
      (∀ e', a e'.1 (endParam e'.2, 0) =
        Prod.map j (id : ℝ → ℝ) (a₀ (f e').1 (endParam (f e').2, 0))) ∧
      ∀ σ : Fin m → Bool → ℤˣ,
        IsSplittingHom.lifts j
            (StatedTangle.ofParam hp fun k e => σ (f (k, e)).1 (f (k, e)).2) =
          range (fun t : Fin N → ℤˣ =>
            StatedTangle.ofParam h' (restate (restate σ endsA t) endsB t)) ∧
        Injective fun t : Fin N → ℤˣ =>
          StatedTangle.ofParam h' (restate (restate σ endsA t) endsB t) := by
  classical
  have hmatch' : ∀ k e, j (a₀ k (KRel.fromEnd e 0, 0)).1 ∈ W → ∃ k' e', (k', e') ≠ (k, e) ∧
      Prod.map j (id : ℝ → ℝ) (a₀ k' (KRel.fromEnd e' 0, 0)) =
        Prod.map j (id : ℝ → ℝ) (a₀ k (KRel.fromEnd e 0, 0)) := by
    intro k e hw
    rw [KRel.fromEnd_zero] at hw
    rcases (hW (k, e)).1 hw with ⟨i, hi⟩ | ⟨i, hi⟩
    · refine ⟨(endsB i).1, (endsB i).2, fun h1 => hAB i i (hi.trans h1.symm), ?_⟩
      rw [KRel.fromEnd_zero, KRel.fromEnd_zero]
      have h2 := hmatch i
      rw [hi] at h2
      exact h2.symm
    · refine ⟨(endsA i).1, (endsA i).2, fun h1 => hAB i i (h1.trans hi.symm), ?_⟩
      rw [KRel.fromEnd_zero, KRel.fromEnd_zero]
      have h2 := hmatch i
      rw [hi] at h2
      exact h2
  obtain ⟨c', a', h', n', m', c, a, hp, f, hiso, hinj, hrange, hbase, hlifts⟩ :=
    h.exists_isTangleParam_lifts_of_matched h₀ hmatch'
  have hrange' : ∀ q, q ∈ range f ↔ q ∉ range endsA ∧ q ∉ range endsB := fun q => by
    rw [hrange q, hW q, not_or]
  have hAB' : ∀ i, endsA i ∉ range endsB := fun i ⟨i', hi'⟩ => hAB i i' hi'.symm
  refine ⟨c', a', h', n', m', c, a, hp, f, hiso, ?_, hinj, hrange', hbase, fun σ => ⟨?_, ?_⟩⟩
  · -- the number of arcs: the ends of the glued tangle are the ends not listed
    have h1 : (Finset.univ.image f).card = 2 * m' := by
      rw [Finset.card_image_of_injective _ hinj]
      simp [mul_comm]
    have h2 : Finset.univ.image f = (Finset.univ.image endsA ∪ Finset.univ.image endsB)ᶜ := by
      ext q
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_compl,
        Finset.mem_union, not_or]
      exact hrange' q
    have h3 : (Finset.univ.image endsA ∪ Finset.univ.image endsB).card = 2 * N := by
      rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ hA,
        Finset.card_image_of_injective _ hB]
      · simp [two_mul]
      · refine Finset.disjoint_left.2 fun q hqA hqB => ?_
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hqA
        obtain ⟨i', -, hi'⟩ := Finset.mem_image.1 hqB
        exact hAB i i' hi'.symm
    have h4 := Finset.card_compl (Finset.univ.image endsA ∪ Finset.univ.image endsB)
    have h5 : (Finset.univ.image endsA ∪ Finset.univ.image endsB).card ≤
        Fintype.card (Fin m × Bool) := Finset.card_le_univ _
    rw [← h2, h1, h3] at h4
    rw [h3] at h5
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h4 h5
    omega
  · -- the lifts
    ext T₀
    rw [hlifts _ T₀]
    constructor
    · rintro ⟨σ', h1, h2, rfl⟩
      refine ⟨fun i => σ' (endsA i).1 (endsA i).2, ?_⟩
      have key : ∀ q : Fin m × Bool,
          restate (restate σ endsA fun i => σ' (endsA i).1 (endsA i).2) endsB
            (fun i => σ' (endsA i).1 (endsA i).2) q.1 q.2 = σ' q.1 q.2 := by
        intro q
        by_cases hqB : q ∈ range endsB
        · obtain ⟨i, rfl⟩ := hqB
          rw [restate_apply_of_injective _ hB]
          exact h2 _ _ _ _ (hmatch i)
        · rw [restate_apply_of_notMem _ _ hqB]
          by_cases hqA : q ∈ range endsA
          · obtain ⟨i, rfl⟩ := hqA
            rw [restate_apply_of_injective _ hA]
          · rw [restate_apply_of_notMem _ _ hqA]
            obtain ⟨e', rfl⟩ := (hrange' q).2 ⟨hqA, hqB⟩
            exact (h1 e').symm
      exact congrArg (StatedTangle.ofParam h') (funext fun k => funext fun e => key (k, e))
    · rintro ⟨t, rfl⟩
      refine ⟨restate (restate σ endsA t) endsB t, fun e' => ?_, fun k e k' e' hkk => ?_, rfl⟩
      · have h1 := (hrange' (f e')).1 ⟨e', rfl⟩
        rw [restate_apply_of_notMem _ _ h1.2, restate_apply_of_notMem _ _ h1.1]
      · have hAt : ∀ i, restate (restate σ endsA t) endsB t (endsA i).1 (endsA i).2 = t i :=
          fun i => by
            rw [restate_apply_of_notMem _ _ (hAB' i), restate_apply_of_injective _ hA]
        have hBt : ∀ i, restate (restate σ endsA t) endsB t (endsB i).1 (endsB i).2 = t i :=
          fun i => restate_apply_of_injective _ hB _ i
        rcases h.isCutMap.eq_or_exists_pair_of_middle_eq h₀ hAB hW hmatch (q := (k, e))
          (q' := (k', e')) hkk with h3 | ⟨i, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
          rfl
        · have h5 := hAt i
          have h6 := hBt i
          rw [← h3] at h5
          rw [← h4] at h6
          exact h5.trans h6.symm
        · have h5 := hBt i
          have h6 := hAt i
          rw [← h3] at h5
          rw [← h4] at h6
          exact h5.trans h6.symm
  · -- different states of the matched ends give different lifts
    intro t t' htt
    have h1 := h'.bandEnds_injective
      (congrArg (fun T : StatedSurfaceTangle (𝓡∂ 2) S₀ => T.1.2) htt)
    funext i
    have h2 := congrFun (congrFun h1 (endsB i).1) (endsB i).2
    rwa [restate_apply_of_injective _ hB, restate_apply_of_injective _ hB] at h2

end General

end Skein
