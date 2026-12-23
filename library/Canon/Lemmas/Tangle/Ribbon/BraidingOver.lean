/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.KirbySteps.Layers
import Canon.Tangle.FramedRibbon

/-!
# The braiding of framed tangles

The braiding of two words `v` and `w` in the category of framed tangles is made of crossings of two
strands. It is the class of every braid with the blackboard framing in which the strands of `v` pass
over those of `w`.

## Main definitions

* `TangleB.IsBraidOver`: the braids in which some strands pass over the others.

## Main results

* `TangleB.FT.eq_braiding_iff`: the braiding is the only morphism with such a member.
-/

open Set CategoryTheory MonoidalCategory
open scoped ContDiff

namespace TangleB

variable {a c m n : ℕ}

/-- **A braid in which some strands pass over the others.** The strands of the tangle `T` are the
graphs over the height of the plane curves `p i` and `q j`. The strands `p i` stand on the left of
the strands `q j` at the bottom and on their right at the top. Wherever one of them passes over a
strand `q j`, it is in front, with the smaller second coordinate. At every height the strands of
each kind stand in their order from the left to the right. -/
structure IsBraidOver (T : TangleB a c) (p : Fin m → ℝ → ℝ × ℝ) (q : Fin n → ℝ → ℝ × ℝ) :
    Prop where
  /-- the curves of the first kind are smooth -/
  contDiff_left : ∀ i, ContDiff ℝ ∞ (p i)
  /-- the curves of the second kind are smooth -/
  contDiff_right : ∀ j, ContDiff ℝ ∞ (q j)
  /-- the tangle consists of the graphs of the curves -/
  mem_carrier_iff : ∀ x : ℝ × ℝ × ℝ, x ∈ T.carrier ↔ x.2.2 ∈ Icc 0 T.height ∧
    ((∃ i, (x.1, x.2.1) = p i x.2.2) ∨ ∃ j, (x.1, x.2.1) = q j x.2.2)
  /-- the strands of the first kind keep their order -/
  strictMono_left : ∀ z ∈ Icc 0 T.height, StrictMono fun i => (p i z).1
  /-- the strands of the second kind keep their order -/
  strictMono_right : ∀ z ∈ Icc 0 T.height, StrictMono fun j => (q j z).1
  /-- at the bottom the strands of the first kind are on the left -/
  bot_lt : ∀ i j, (p i 0).1 < (q j 0).1
  /-- at the top the strands of the first kind are on the right -/
  top_lt : ∀ i j, (q j T.height).1 < (p i T.height).1
  /-- the strands of the first kind pass over those of the second kind -/
  front : ∀ i j, ∀ z ∈ Icc 0 T.height, (p i z).1 = (q j z).1 → (p i z).2 < (q j z).2

/-- There are braids with the blackboard framing in which the strands of a word pass over those of
another. -/
theorem exists_isBraidOver (v w : List Bool) :
    ∃ (T : FramedTangleB (v.length + w.length) 0) (p : Fin v.length → ℝ → ℝ × ℝ)
      (q : Fin w.length → ℝ → ℝ × ℝ), T.IsBlackboard ∧ T.HasEnds (v ++ w) (w ++ v) ∧
        T.IsBraidOver p q := by
  obtain ⟨σ, hσ, h0, h1, s0, s1⟩ : ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ σ 0 = 0 ∧ σ 1 = 1 ∧
      (∀ z, 0 ≤ σ z) ∧ ∀ z, σ z ≤ 1 :=
    ⟨Real.smoothTransition, Real.smoothTransition.contDiff, Real.smoothTransition.zero,
      Real.smoothTransition.one, Real.smoothTransition.nonneg, Real.smoothTransition.le_one⟩
  let p : Fin v.length → ℝ → ℝ × ℝ := fun i z => (i + 1 + w.length * σ z, -(σ z * (1 - σ z)))
  let q : Fin w.length → ℝ → ℝ × ℝ := fun j z =>
    (v.length + j + 1 - v.length * σ z, σ z * (1 - σ z))
  have hi : ∀ i : Fin v.length, (i : ℝ) + 1 ≤ v.length := fun i => by exact_mod_cast i.2
  have hj : ∀ j : Fin w.length, (j : ℝ) + 1 ≤ w.length := fun j => by exact_mod_cast j.2
  have hi0 : ∀ i : Fin v.length, (0 : ℝ) ≤ i := fun i => Nat.cast_nonneg _
  have hj0 : ∀ j : Fin w.length, (0 : ℝ) ≤ j := fun j => Nat.cast_nonneg _
  have hp : ∀ z, StrictMono fun i => (p i z).1 := fun z i i' h => by
    have : (i : ℝ) < i' := by exact_mod_cast h
    simp only [p]
    linarith
  have hq : ∀ z, StrictMono fun j => (q j z).1 := fun z j j' h => by
    have : (j : ℝ) < j' := by exact_mod_cast h
    simp only [q]
    linarith
  have hb : ∀ i j, (p i 0).1 < (q j 0).1 := fun i j => by
    simp only [p, q, h0]
    linarith [hi i, hj0 j]
  have ht : ∀ i j, (q j 1).1 < (p i 1).1 := fun i j => by
    simp only [p, q, h1]
    linarith [hi0 i, hj j]
  have hf : ∀ i j z, (p i z).1 = (q j z).1 → (p i z).2 < (q j z).2 := fun i j z h => by
    simp only [p, q] at h ⊢
    have a0 : 0 < σ z := (s0 z).lt_of_ne' fun e => by
      rw [e] at h
      linarith [hi i, hj0 j]
    have a1 : 0 < 1 - σ z := sub_pos.2 ((s1 z).lt_of_ne fun e => by
      rw [e] at h
      linarith [hi0 i, hj j])
    linarith [mul_pos a0 a1]
  have hB : IsGraphBraid (v.length + w.length + 1) 1 (Fin.append p q) := by
    refine ⟨by positivity, one_pos, fun i => ?_, fun i z _ => ?_, fun i => ?_, fun i => ?_,
      fun i j z _ e => ?_⟩
    · induction i using Fin.addCases with
      | left i =>
        rw [Fin.append_left]
        exact (contDiff_const.add (contDiff_const.mul hσ)).prodMk
          (hσ.mul (contDiff_const.sub hσ)).neg
      | right i =>
        rw [Fin.append_right]
        exact (contDiff_const.sub (contDiff_const.mul hσ)).prodMk
          (hσ.mul (contDiff_const.sub hσ))
    · have a1 := mul_nonneg (s0 z) (sub_nonneg.2 (s1 z))
      have a2 : σ z * (1 - σ z) < 1 := by nlinarith [s0 z, s1 z]
      have a3 := mul_le_mul_of_nonneg_left (s1 z) (Nat.cast_nonneg (α := ℝ) v.length)
      have a4 := mul_le_mul_of_nonneg_left (s1 z) (Nat.cast_nonneg (α := ℝ) w.length)
      have a5 := mul_nonneg (Nat.cast_nonneg (α := ℝ) v.length) (s0 z)
      have a6 := mul_nonneg (Nat.cast_nonneg (α := ℝ) w.length) (s0 z)
      induction i using Fin.addCases with
      | left i =>
        rw [Fin.append_left]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [p] <;> linarith [hi i, hi0 i]
      | right i =>
        rw [Fin.append_right]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [q] <;> linarith [hj i, hj0 i]
    · induction i using Fin.addCases with
      | left i => simp [p, h0]
      | right i => simp [q, h0]
    · induction i using Fin.addCases with
      | left i => simp [p, h1]
      | right i => simp [q, h1]
    · induction i using Fin.addCases with
      | left i =>
        induction j using Fin.addCases with
        | left j =>
          rw [Fin.append_left, Fin.append_left] at e
          rw [(hp z).injective (Prod.ext_iff.1 e).1]
        | right j =>
          rw [Fin.append_left, Fin.append_right] at e
          exact absurd (Prod.ext_iff.1 e).2 (hf i j z (Prod.ext_iff.1 e).1).ne
      | right i =>
        induction j using Fin.addCases with
        | left j =>
          rw [Fin.append_left, Fin.append_right] at e
          exact absurd (Prod.ext_iff.1 e).2 (hf j i z (Prod.ext_iff.1 e).1.symm).ne'
        | right j =>
          rw [Fin.append_right, Fin.append_right] at e
          rw [(hq z).injective (Prod.ext_iff.1 e).1]
  refine ⟨FramedTangleB.graphBraid hB (isGraphFraming_zero 1) (Fin.append v.get w.get), p, q,
    FramedTangleB.graphBraid_isBlackboard _ _, ⟨?_, ?_⟩, ?_⟩
  · refine (hB.botWord_tangle _ (σ := List.ofFn (Fin.castAdd _) ++ List.ofFn (Fin.natAdd _)) ?_
      fun i => ?_).trans ?_
    · simp only [List.pairwise_append, List.pairwise_ofFn, Fin.append_left, Fin.append_right,
        List.mem_ofFn]
      refine ⟨fun i i' h => hp 0 h, fun j j' h => hq 0 h, ?_⟩
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      rw [Fin.append_left, Fin.append_right]
      exact hb i j
    · induction i using Fin.addCases <;> simp
    · simp only [List.map_append, List.map_ofFn, Function.comp_def, Fin.append_left,
        Fin.append_right, List.ofFn_get]
  · refine (hB.topWord_tangle _ (σ := List.ofFn (Fin.natAdd _) ++ List.ofFn (Fin.castAdd _)) ?_
      fun i => ?_).trans ?_
    · simp only [List.pairwise_append, List.pairwise_ofFn, Fin.append_left, Fin.append_right,
        List.mem_ofFn]
      refine ⟨fun j j' h => hq 1 h, fun i i' h => hp 1 h, ?_⟩
      rintro _ ⟨j, rfl⟩ _ ⟨i, rfl⟩
      rw [Fin.append_left, Fin.append_right]
      exact ht i j
    · induction i using Fin.addCases <;> simp
    · simp only [List.map_append, List.map_ofFn, Function.comp_def, Fin.append_left,
        Fin.append_right, List.ofFn_get]
  · refine ⟨fun i => ?_, fun j => ?_, fun x => ?_, fun z _ => hp z, fun z _ => hq z, hb, ht,
      fun i j z _ => hf i j z⟩
    · have := hB.contDiff (Fin.castAdd _ i)
      rwa [Fin.append_left] at this
    · have := hB.contDiff (Fin.natAdd _ j)
      rwa [Fin.append_right] at this
    · show x ∈ (hB.tangle _).carrier ↔ x.2.2 ∈ Icc 0 1 ∧ _
      rw [hB.mem_carrier_tangle]
      constructor
      · rintro ⟨i, z, hz, rfl⟩
        refine ⟨hz, ?_⟩
        induction i using Fin.addCases with
        | left i => exact Or.inl ⟨i, by rw [Fin.append_left]⟩
        | right i => exact Or.inr ⟨i, by rw [Fin.append_right]⟩
      · rintro ⟨hz, ⟨i, e⟩ | ⟨j, e⟩⟩
        · exact ⟨Fin.castAdd _ i, _, hz, by rw [Fin.append_left, ← e]⟩
        · exact ⟨Fin.natAdd _ j, _, hz, by rw [Fin.append_right, ← e]⟩

namespace FT

open FurtherNotions.KirbySteps

/-- The braids with the blackboard framing in which the strands of `v` pass over those of `w` are
members of the braiding of `v` and `w`. -/
theorem isMember_braiding {v w : List Bool} {T : FramedTangleB a c} (hT : T.IsBlackboard)
    (he : T.HasEnds (v ++ w) (w ++ v)) {p : Fin v.length → ℝ → ℝ × ℝ}
    {q : Fin w.length → ℝ → ℝ × ℝ} (h : T.IsBraidOver p q) :
    IsMember (β_ (of v) (of w)).hom T := by
  have m0 : (0 : ℝ) ∈ Icc 0 T.height := ⟨le_rfl, T.height_pos.le⟩
  have m1 : T.height ∈ Icc 0 T.height := ⟨T.height_pos.le, le_rfl⟩
  let g : Fin v.length ⊕ Fin w.length → ℝ × Bool :=
    Sum.elim (fun i => ((p i 0).1, v.get i)) fun j => ((q j 0).1, w.get j)
  have hg : Function.Injective g := by
    rintro (i | j) (i' | j') e
    · have e1 : (p i 0).1 = (p i' 0).1 := (Prod.ext_iff.1 e).1
      rw [(h.strictMono_left 0 m0).injective e1]
    · exact absurd (congrArg Prod.fst e) (h.bot_lt i j').ne
    · exact absurd (congrArg Prod.fst e) (h.bot_lt i' j).ne'
    · have e1 : (q j 0).1 = (q j' 0).1 := (Prod.ext_iff.1 e).1
      rw [(h.strictMono_right 0 m0).injective e1]
  obtain ⟨P, hp, hq⟩ : ∃ P : ℝ × Bool → ℝ → ℝ × ℝ,
      (∀ i, P ((p i 0).1, v.get i) = p i) ∧ ∀ j, P ((q j 0).1, w.get j) = q j :=
    ⟨Function.extend g (Sum.elim p q) 0, fun i => hg.extend_apply _ _ (Sum.inl i),
      fun j => hg.extend_apply _ _ (Sum.inr j)⟩
  obtain ⟨K, hK⟩ : ∃ K, K = List.ofFn fun i => ((p i 0).1, v.get i) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = List.ofFn fun j => ((q j 0).1, w.get j) := ⟨_, rfl⟩
  have eK : K.map Prod.snd = v := by
    rw [hK, List.map_ofFn]
    exact List.ofFn_get v
  have eB : B.map Prod.snd = w := by
    rw [hB, List.map_ofFn]
    exact List.ofFn_get w
  have mK : ∀ {x}, x ∈ K ↔ ∃ i, ((p i 0).1, v.get i) = x := by rw [hK]; exact List.mem_ofFn
  have mB : ∀ {x}, x ∈ B ↔ ∃ j, ((q j 0).1, w.get j) = x := by rw [hB]; exact List.mem_ofFn
  have hmem : ∀ x ∈ K ++ B, ∀ z ∈ Icc 0 T.height, ((P x z).1, (P x z).2, z) ∈ T.carrier := by
    intro x hx z hz
    refine (h.mem_carrier_iff _).2 ⟨hz, ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨i, rfl⟩ := mK.1 hx
      exact Or.inl ⟨i, by rw [hp]⟩
    · obtain ⟨j, rfl⟩ := mB.1 hx
      exact Or.inr ⟨j, by rw [hq]⟩
  have hbox := fun x hx z hz => T.mem_openBox_or_mem_endLines (hmem x hx z hz)
  -- the strands lie in layers
  have hl : IsLayered T.width T.height (K ++ B) P := by
    refine ⟨T.width_pos, T.height_pos, fun x hx => ?_, fun x hx z hz => ?_, fun x hx => ?_,
      fun x hx => ?_, fun z hz => ?_⟩
    · rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨i, rfl⟩ := mK.1 hx
        rw [hp]
        exact h.contDiff_left i
      · obtain ⟨j, rfl⟩ := mB.1 hx
        rw [hq]
        exact h.contDiff_right j
    · rcases hbox x hx z hz with h1 | h1
      · exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1⟩
      · have h2 : (P x z).2 = 0 := h1.2.2.1
        exact ⟨h1.1, h1.2.1, by rw [h2]; norm_num, by rw [h2]; norm_num⟩
    · rcases hbox x hx 0 m0 with h1 | h1
      · exact absurd h1.2.2.2.2.1 (lt_irrefl _)
      · exact h1.2.2.1
    · rcases hbox x hx _ m1 with h1 | h1
      · exact absurd h1.2.2.2.2.2 (lt_irrefl _)
      · exact h1.2.2.1
    · rw [hK, hB, List.pairwise_append, List.pairwise_ofFn, List.pairwise_ofFn]
      refine ⟨fun i i' hi e => ?_, fun j j' hj e => ?_, fun x hx y hy => ?_⟩
      · rw [hp, hp] at e
        exact absurd e (h.strictMono_left z hz hi).ne
      · rw [hq, hq] at e
        exact absurd e (h.strictMono_right z hz hj).ne
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
        rw [hp, hq]
        exact h.front i j z hz
  have hb : (K ++ B).Pairwise fun a b => (P a 0).1 < (P b 0).1 := by
    rw [hK, hB, List.pairwise_append, List.pairwise_ofFn, List.pairwise_ofFn]
    refine ⟨fun i i' hi => ?_, fun j j' hj => ?_, fun x hx y hy => ?_⟩
    · rw [hp, hp]
      exact h.strictMono_left 0 m0 hi
    · rw [hq, hq]
      exact h.strictMono_right 0 m0 hj
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
      rw [hp, hq]
      exact h.bot_lt i j
  have ht : (B ++ K).Pairwise fun a b => (P a T.height).1 < (P b T.height).1 := by
    rw [hK, hB, List.pairwise_append, List.pairwise_ofFn, List.pairwise_ofFn]
    refine ⟨fun j j' hj => ?_, fun i i' hi => ?_, fun x hx y hy => ?_⟩
    · rw [hq, hq]
      exact h.strictMono_right _ m1 hj
    · rw [hp, hp]
      exact h.strictMono_left _ m1 hi
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
      rw [hp, hq]
      exact h.top_lt i j
  have hpath : Autonomous.WordCat.IsPath (v ++ w) (RibbonCat.braidSlabs [] v w []) (w ++ v) :=
    RibbonCat.isPath_cast (RibbonCat.isPath_braidSlabs _ _ _ _) (by simp) (by simp)
  have hbr : braid true v w = FramedHom.stacking.wordClass _ hpath :=
    (classFunctor_map_braiding_hom v w).symm.trans (FramedHom.stacking.real_ofWord _ hpath)
  have key := IsLayered.isClassOf_braidSlabs FramedHom.stacking (L := []) (R := []) (K := K)
    (B := B) (by simpa using hl) (by simpa using hb) (by simpa using ht) hT rfl rfl (fun x => ?_)
    (he.1.trans (by simp [eK, eB])) (he.2.trans (by simp [eK, eB]))
  · show FramedHom.IsClassOf (braid true v w) T
    rw [hbr]
    exact FramedHom.stacking.isClassOf_wordClass_cast _ _ (by simp [eK, eB])
      (by simp [eK, eB]; rfl) (by simp [eK, eB]; rfl) key
  · rw [h.mem_carrier_iff]
    refine and_congr_right fun hz => ?_
    simp only [List.nil_append, List.append_nil, List.mem_append, or_and_right, exists_or, mK, mB]
    refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      exact ⟨_, ⟨i, rfl⟩, by rw [hp, hi]⟩
    · rintro ⟨_, ⟨i, rfl⟩, hi⟩
      exact ⟨i, by rw [hi, hp]⟩
    · rintro ⟨j, hj⟩
      exact ⟨_, ⟨j, rfl⟩, by rw [hq, hj]⟩
    · rintro ⟨_, ⟨j, rfl⟩, hj⟩
      exact ⟨j, by rw [hj, hq]⟩

/-- **The braiding consists of the braids in which strands pass over strands.** The braiding of the
words `v` and `w` is the only morphism that has a braid with the blackboard framing as a member in
which the strands of `v` pass over those of `w`. -/
theorem eq_braiding_iff {v w : List Bool} {f : of v ⊗ of w ⟶ of w ⊗ of v} :
    f = (β_ (of v) (of w)).hom ↔ ∃ (a c : ℕ) (T : FramedTangleB a c)
      (p : Fin v.length → ℝ → ℝ × ℝ) (q : Fin w.length → ℝ → ℝ × ℝ),
        T.IsBlackboard ∧ T.IsBraidOver p q ∧ IsMember f T := by
  constructor
  · rintro rfl
    obtain ⟨T, p, q, hT, he, h⟩ := exists_isBraidOver v w
    exact ⟨_, _, T, p, q, hT, h, isMember_braiding hT he h⟩
  · rintro ⟨a, c, T, p, q, hT, h, hf⟩
    exact FramedHom.IsClassOf.eq hf (isMember_braiding hT hf.1 h)

end FT

end TangleB
