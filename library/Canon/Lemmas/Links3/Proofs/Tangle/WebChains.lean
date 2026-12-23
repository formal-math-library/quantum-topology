/-
The arcs of a web joined into the arcs and circles of a flat tangle.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.PictureWebs
import Canon.Lemmas.FlatTangle.Weave

/-!
# The strands of a web

The arcs of a web of smooth arcs (`GilmerMasbaum.IsWeb`) follow one another in chains: at its end
an arc is followed by the mate of its reverse.  The arcs of a chain make one strand, which returns
to its start or runs from a free end to another one.  So a web of the strip between the levels `0`
and `1` whose free ends are the marked points fills a flat tangle.

## Main results

* `Published3.Links.FlatTangleWeb.exists_chain`: every arc starts a chain which closes up or stops
  at a free end.
* `Published3.Links.FlatTangleWeb.isStrand_chain`: a chain is a strand.
* `Published3.Links.FlatTangleWeb.isFlatTangle`: a web with the ends of a flat tangle fills a flat
  tangle.
-/

open Set Function Filter GilmerMasbaum
open scoped ContDiff Topology

namespace Published3.Links.FlatTangleWeb

variable {A B : Set ℝ} {lo hi : ℝ} {Z : Type} {γ : Z → ℝ → ℝ × ℝ} {rev mate : Z → Z}

/-- A curve in the plane has no stationary point where one of its coordinates has none. -/
theorem deriv_ne_zero_iff {c : ℝ → ℝ × ℝ} {t : ℝ} (hc : DifferentiableAt ℝ c t) :
    deriv c t ≠ 0 ↔ deriv (fun s => (c s).1) t ≠ 0 ∨ deriv (fun s => (c s).2) t ≠ 0 := by
  have h1 : deriv (fun s => (c s).1) t = (deriv c t).1 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt).deriv
  have h2 : deriv (fun s => (c s).2) t = (deriv c t).2 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt).deriv
  rw [h1, h2, Ne, Prod.ext_iff, not_and_or]
  rfl

/-- The reverse of an arc fills the same set. -/
theorem image_rev (h : IsWeb A B lo hi γ rev mate) (z : Z) :
    γ (rev z) '' Icc 0 1 = γ z '' Icc 0 1 := by
  rw [show γ (rev z) = fun t => γ z (1 - t) from funext (h.rev_apply z),
    ← image_image (γ z) (fun t => 1 - t), image_const_sub_Icc]
  simp

/-- A common point of two arcs which are neither equal nor reverses is the start of one of them
or of its reverse, and the mate of that is the other one or its reverse. -/
theorem eq_or_exists_start (h : IsWeb A B lo hi γ rev mate) {z w : Z} {x : ℝ × ℝ}
    (hz : x ∈ γ z '' Icc 0 1) (hw : x ∈ γ w '' Icc 0 1) :
    w = z ∨ w = rev z ∨
      ∃ z', (z' = z ∨ z' = rev z) ∧ x = γ z' 0 ∧ (w = mate z' ∨ rev w = mate z') := by
  have ends : ∀ {z : Z} {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      s ∈ Ioo (0 : ℝ) 1 ∨ ∃ z', (z' = z ∨ z' = rev z) ∧ γ z s = γ z' 0 := fun {z s} hs => by
    rcases eq_or_lt_of_le hs.1 with rfl | h0
    · exact .inr ⟨z, .inl rfl, rfl⟩
    rcases eq_or_lt_of_le hs.2 with rfl | h1
    · exact .inr ⟨rev z, .inr rfl, (h.rev_zero z).symm⟩
    · exact .inl ⟨h0, h1⟩
  obtain ⟨s, hs, rfl⟩ := hz
  obtain ⟨t, ht, e⟩ := hw
  rcases ends (z := z) hs with hs' | ⟨z', hz', ez⟩
  · exact (h.eq_or_eq z w s hs' t ht e.symm).imp And.left fun k => .inl k.1
  rcases ends (z := w) ht with ht' | ⟨w', hw', ew⟩
  · rcases h.eq_or_eq w z t ht' s hs e with k | k
    · exact .inl k.1.symm
    · exact .inr (.inl (by rw [k.1, h.rev_rev]))
  rcases h.start_eq z' w' (by rw [← ez, ← ew, e]) with rfl | k
  · rcases hz' with rfl | rfl <;> rcases hw' with e' | e'
    · exact .inl e'.symm
    · exact .inr (.inl (by rw [e', h.rev_rev]))
    · exact .inr (.inl e'.symm)
    · exact .inl ((h.rev_rev w).symm.trans ((congrArg rev e').symm.trans (h.rev_rev z)))
  · exact .inr (.inr ⟨z', hz', ez, hw'.imp (fun e' => e'.symm.trans k) fun e' => e'.symm.trans k⟩)

/-- A single arc is a strand. -/
theorem isStrand_arc (h : IsWeb A B lo hi γ rev mate) (z : Z) :
    FlatTangle.IsStrand (γ z '' Icc 0 1) (γ z 0) (γ z 1) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 ((h.upright z).and (h.upright (rev z)))
  refine ⟨γ z, h.contDiff z, fun s hs =>
    (deriv_ne_zero_iff ((h.contDiff z).differentiable (by simp) s)).1 (h.immersed z s hs),
    fun s hs s' hs' e => ?_, rfl, rfl, rfl, ε / 2, by positivity, fun s hs => ?_⟩
  · by_cases k : s ∈ Ioo (0 : ℝ) 1
    · exact .inl ((h.eq_or_eq z z s k s' hs' e).resolve_right
        fun k' => h.rev_ne z k'.1.symm).2.symm
    by_cases k' : s' ∈ Ioo (0 : ℝ) 1
    · exact .inl ((h.eq_or_eq z z s' k' s hs e.symm).resolve_right
        fun k' => h.rev_ne z k'.1.symm).2
    have two : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo (0 : ℝ) 1 → t = 0 ∨ t = 1 := fun t ht ht' => by
      rcases eq_or_lt_of_le ht.1 with rfl | h0
      · exact .inl rfl
      · exact .inr (le_antisymm ht.2 (not_lt.1 fun h1 => ht' ⟨h0, h1⟩))
    rcases two s hs k with rfl | rfl <;> rcases two s' hs' k' with rfl | rfl <;> simp
  · have hd : dist s 0 < ε := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hs.1]
      linarith [hs.2]
    refine ⟨(hball hd).1, ?_⟩
    rw [← h.rev_apply, (hball hd).2, h.rev_zero]

/-- The arcs `c 0, …, c N`, each followed by the mate of its reverse, no two of them being equal or
reverses, make one strand. -/
theorem isStrand_chain (h : IsWeb A B lo hi γ rev mate) {c : ℕ → Z}
    (hc : ∀ j, c (j + 1) = mate (rev (c j))) :
    ∀ N : ℕ, (∀ l ≤ N, ∀ j < l, c l ≠ c j ∧ c l ≠ rev (c j)) →
      FlatTangle.IsStrand (⋃ j ≤ N, γ (c j) '' Icc 0 1) (γ (c 0) 0) (γ (c N) 1)
  | 0, _ => by
    have e : (⋃ j ≤ 0, γ (c j) '' Icc (0 : ℝ) 1) = γ (c 0) '' Icc 0 1 := by
      ext x
      simp
    rw [e]
    exact isStrand_arc h (c 0)
  | N + 1, hN => by
    have inj : ∀ {w w' : Z}, mate (rev w) = mate (rev w') → w = w' := fun {w w'} e => by
      have e' := congrArg mate e
      rw [h.mate_mate, h.mate_mate] at e'
      rw [← h.rev_rev w, e', h.rev_rev]
    have hback : ∀ j, mate (c (j + 1)) = rev (c j) := fun j => by rw [hc, h.mate_mate]
    have hJ : γ (c N) 1 = γ (c (N + 1)) 0 := by rw [hc, h.mate_apply, h.rev_zero]
    have hX := isStrand_chain h hc N fun l hl => hN l (hl.trans N.le_succ)
    rw [biUnion_le_succ]
    have hlast := hN (N + 1) le_rfl
    refine hX.merge (J := γ (c N) 1) (hJ ▸ isStrand_arc h (c (N + 1))) ?_ ?_ ?_
    · -- the start is not the last joint
      rw [hJ]
      intro e
      rcases h.start_eq _ _ e with k | k
      · exact (hlast 0 N.succ_pos).1 k
      · have k' : rev (c N) = c 0 := by
          have := congrArg mate k
          rwa [hback, h.mate_mate] at this
        rcases Nat.eq_zero_or_pos N with rfl | hpos
        · exact h.rev_ne _ k'
        · exact (hN N N.le_succ 0 hpos).2 (by rw [← k', h.rev_rev])
    · -- the end is not the last joint
      rw [hJ, ← h.rev_zero]
      intro e
      rcases h.start_eq _ _ e with k | k
      · exact h.rev_ne _ k.symm
      · exact (hlast N N.lt_succ_self).1 (inj (k.symm.trans (hc N)))
    · intro x hx hx'
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
      have hj' : j < N + 1 := Nat.lt_succ_of_le hj
      rcases eq_or_exists_start h hxj hx' with k | k | ⟨z', hz', e, k⟩
      · exact absurd k (hlast j hj').1
      · exact absurd k (hlast j hj').2
      rcases hz' with rfl | rfl <;> rcases k with k | k
      · -- the last arc starts at the start of the arc `c j`
        exfalso
        have k' : rev (c N) = c j := by
          have := congrArg mate k
          rwa [hback, h.mate_mate] at this
        rcases eq_or_lt_of_le hj with rfl | hjN
        · exact h.rev_ne _ k'
        · exact (hN N N.le_succ j hjN).2 (by rw [← k', h.rev_rev])
      · -- the last arc ends at the start of the arc `c j`
        rcases j with _ | i
        · refine .inr ⟨e, ?_⟩
          rw [e, ← h.rev_zero, k, h.mate_apply]
        · exfalso
          rw [hback] at k
          exact (hlast i (i.lt_succ_self.trans hj')).1
            (by rw [← h.rev_rev (c (N + 1)), k, h.rev_rev])
      · -- the last arc starts at the end of the arc `c j`
        rw [← hc] at k
        rcases eq_or_lt_of_le hj with rfl | hjN
        · exact .inl (e.trans (h.rev_zero _))
        · exact absurd k (hlast _ (Nat.succ_lt_succ hjN)).1
      · -- the last arc ends at the end of the arc `c j`
        exfalso
        rw [← hc] at k
        rcases eq_or_lt_of_le hj with rfl | hjN
        · exact h.rev_ne _ k
        · exact (hlast _ (Nat.succ_lt_succ hjN)).2 (by rw [← k, h.rev_rev])

/-- Every arc starts a chain which returns to its start or stops at a free end. -/
theorem exists_chain [Finite Z] (h : IsWeb A B lo hi γ rev mate) (z : Z) :
    ∃ (c : ℕ → Z) (N : ℕ), c 0 = z ∧ (∀ j, c (j + 1) = mate (rev (c j))) ∧
      (∀ l ≤ N, ∀ j < l, c l ≠ c j ∧ c l ≠ rev (c j)) ∧
      (c (N + 1) = c 0 ∨ c (N + 1) = rev (c N)) := by
  classical
  set c : ℕ → Z := fun j => (fun w => mate (rev w))^[j] z with hc₀
  have hc : ∀ j, c (j + 1) = mate (rev (c j)) := fun j => iterate_succ_apply' _ _ _
  have hback : ∀ j, mate (c (j + 1)) = rev (c j) := fun j => by rw [hc, h.mate_mate]
  have hex : ∃ l, ∃ j < l, c l = c j ∨ c l = rev (c j) := by
    obtain ⟨a, b, hab, e⟩ := Finite.exists_ne_map_eq_of_infinite c
    rcases lt_or_gt_of_ne hab with k | k
    · exact ⟨b, a, k, .inl e.symm⟩
    · exact ⟨a, b, k, .inl e⟩
  have hmin : ∀ l < Nat.find hex, ∀ j < l, c l ≠ c j ∧ c l ≠ rev (c j) := fun l hl j hj => by
    have := Nat.find_min hex hl
    push Not at this
    exact this j hj
  obtain ⟨j, hj, hcl⟩ := Nat.find_spec hex
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hj)
  rw [hN] at hj hcl hmin
  refine ⟨c, N, rfl, hc, fun l hl => hmin l (Nat.lt_succ_of_le hl), ?_⟩
  rcases hcl with k | k
  · rcases j with _ | i
    · exact .inl k
    · have hi : i < N := Nat.lt_of_succ_lt_succ hj
      refine absurd ?_ (hmin N N.lt_succ_self i hi).1
      rw [← h.rev_rev (c N), ← hback N, k, hback, h.rev_rev]
  · have k' : rev (c N) = c (j + 1) := by rw [← hback, k, hc]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hjN
    · exact .inr k
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjN) with e | hjN'
    · exact absurd (e ▸ k') (h.rev_ne _)
    · exact absurd (by rw [← k', h.rev_rev]) (hmin N N.lt_succ_self _ hjN').2

/-- Two arcs belong together if one leads to the other by reverses and mates. -/
def together (rev mate : Z → Z) : Setoid Z :=
  Relation.EqvGen.setoid fun z w => w = rev z ∨ w = mate z

/-- The points of all arcs which belong together with the arc `z`. -/
def strandOf (γ : Z → ℝ → ℝ × ℝ) (rev mate : Z → Z) (z : Z) : Set (ℝ × ℝ) :=
  ⋃ w, ⋃ _ : together rev mate z w, γ w '' Icc 0 1

/-- The reverse belongs to the arc. -/
theorem together_rev (rev mate : Z → Z) (z : Z) : together rev mate z (rev z) :=
  .rel _ _ (.inl rfl)

/-- The mate belongs to the arc. -/
theorem together_mate (rev mate : Z → Z) (z : Z) : together rev mate z (mate z) :=
  .rel _ _ (.inr rfl)

/-- Arcs with a common point belong together. -/
theorem together_of_mem (h : IsWeb A B lo hi γ rev mate) {z w : Z} {x : ℝ × ℝ}
    (hz : x ∈ γ z '' Icc 0 1) (hw : x ∈ γ w '' Icc 0 1) : together rev mate z w := by
  rcases eq_or_exists_start h hz hw with rfl | rfl | ⟨z', hz', -, hw'⟩
  · exact .refl _
  · exact together_rev ..
  · have h1 : together rev mate z z' := by
      rcases hz' with rfl | rfl
      exacts [.refl _, together_rev ..]
    have h2 : together rev mate z' w := by
      rcases hw' with rfl | k
      · exact together_mate ..
      · exact (k ▸ together_mate rev mate z').trans _ _ _ (together_rev rev mate w).symm
    exact h1.trans _ _ _ h2

/-- Two such sets of points are equal or disjoint. -/
theorem together_of_mem_strandOf (h : IsWeb A B lo hi γ rev mate) {z w : Z} {x : ℝ × ℝ}
    (hz : x ∈ strandOf γ rev mate z) (hw : x ∈ strandOf γ rev mate w) :
    together rev mate z w := by
  obtain ⟨z', hz', hx⟩ := mem_iUnion₂.1 hz
  obtain ⟨w', hw', hx'⟩ := mem_iUnion₂.1 hw
  exact (hz'.trans _ _ _ (together_of_mem h hx hx')).trans _ _ _ hw'.symm

/-- **The strands of a web**: the arcs which belong together with `z` are a strand which starts as
`z` does.  It returns to this start and no arc of it is free, or it ends at the start of another
free arc, if `z` is free, and these two are its only free arcs. -/
theorem exists_isStrand [Finite Z] (h : IsWeb A B lo hi γ rev mate) (z : Z)
    (hz : mate z = z ∨ ∀ w, together rev mate z w → mate w ≠ w) :
    (FlatTangle.IsStrand (strandOf γ rev mate z) (γ z 0) (γ z 0) ∧
      ∀ w, together rev mate z w → mate w ≠ w) ∨
    ∃ z', FlatTangle.IsStrand (strandOf γ rev mate z) (γ z 0) (γ z' 0) ∧ mate z = z ∧
      z' ≠ z ∧ mate z' = z' ∧ together rev mate z z' ∧
      ∀ w, together rev mate z w → mate w = w → w = z ∨ w = z' := by
  obtain ⟨c, N, rfl, hc, hN, hlast⟩ := exists_chain h z
  have hback : ∀ j, mate (c (j + 1)) = rev (c j) := fun j => by rw [hc, h.mate_mate]
  have hend : γ (c N) 1 = γ (c (N + 1)) 0 := by rw [hc, h.mate_apply, h.rev_zero]
  have hjoin : ∀ j, together rev mate (c 0) (c j) := fun j => by
    induction j with
    | zero => exact .refl _
    | succ j ih =>
      rw [hc]
      exact (ih.trans _ _ _ (together_rev ..)).trans _ _ _ (together_mate ..)
  have hjoin' : ∀ j, together rev mate (c 0) (rev (c j)) := fun j =>
    (hjoin j).trans _ _ _ (together_rev ..)
  -- the reverse of the last arc is not the first one
  have hne : rev (c N) ≠ c 0 := fun k => by
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · exact h.rev_ne _ k
    · exact (hN N le_rfl 0 hpos).2 (by rw [← k, h.rev_rev])
  -- the arcs of the chain and their reverses are all arcs which belong together with the first one
  have hmate0 : mate (c 0) = c 0 ∨ mate (c 0) = rev (c N) := by
    rcases hlast with k | k
    · exact .inr (by rw [← k, hback])
    · refine .inl (hz.resolve_right fun hz' => hz' _ (hjoin' N) ?_)
      rw [← hc, k]
  have hall : ∀ w, together rev mate (c 0) w → ∃ j ≤ N, w = c j ∨ w = rev (c j) := fun w hw => by
    set C : Set Z := {w | ∃ j ≤ N, w = c j ∨ w = rev (c j)}
    have hr : ∀ w ∈ C, rev w ∈ C := by
      rintro w ⟨j, hj, rfl | rfl⟩
      exacts [⟨j, hj, .inr rfl⟩, ⟨j, hj, .inl (h.rev_rev _)⟩]
    have hm : ∀ w ∈ C, mate w ∈ C := by
      rintro w ⟨j, hj, rfl | rfl⟩
      · rcases j with _ | i
        · rcases hmate0 with k | k
          exacts [⟨0, hj, .inl k⟩, ⟨N, le_rfl, .inr k⟩]
        · exact ⟨i, i.le_succ.trans hj, .inr (hback i)⟩
      · rw [← hc]
        rcases eq_or_lt_of_le hj with rfl | hj'
        · rcases hlast with k | k
          exacts [⟨0, Nat.zero_le _, .inl k⟩, ⟨_, le_rfl, .inr k⟩]
        · exact ⟨j + 1, hj', .inl rfl⟩
    have key : ∀ {z w : Z}, together rev mate z w → (z ∈ C ↔ w ∈ C) := fun {z w} k => by
      induction k with
      | rel z w k =>
        rcases k with rfl | rfl
        · exact ⟨hr z, fun k => h.rev_rev z ▸ hr _ k⟩
        · exact ⟨hm z, fun k => h.mate_mate z ▸ hm _ k⟩
      | refl z => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact (key hw).1 ⟨0, Nat.zero_le _, .inl rfl⟩
  have hset : strandOf γ rev mate (c 0) = ⋃ j ≤ N, γ (c j) '' Icc 0 1 := by
    refine subset_antisymm (iUnion₂_subset fun w hw => ?_)
      (iUnion₂_subset fun j _ => subset_iUnion₂_of_subset (c j) (hjoin j) subset_rfl)
    obtain ⟨j, hj, rfl | rfl⟩ := hall w hw
    · exact subset_iUnion₂_of_subset j hj subset_rfl
    · rw [image_rev h]
      exact subset_iUnion₂_of_subset j hj subset_rfl
  have hstrand := isStrand_chain h hc N hN
  rw [← hset, hend] at hstrand
  rcases hlast with k | k
  · rw [k] at hstrand
    refine .inl ⟨hstrand, hz.resolve_left fun k' => hne ?_⟩
    rw [← hback, k, k']
  · have hfree : mate (rev (c N)) = rev (c N) := by rw [← hc, k]
    rw [k] at hstrand
    refine .inr ⟨rev (c N), hstrand, hz.resolve_right fun hz' => hz' _ (hjoin' N) hfree, hne, hfree,
      hjoin' N, fun w hw hw' => ?_⟩
    obtain ⟨j, hj, rfl | rfl⟩ := hall w hw
    · rcases j with _ | i
      · exact .inl rfl
      · exact absurd (hw'.symm.trans (hback i)) (hN _ hj i i.lt_succ_self).2
    · rw [← hc] at hw'
      rcases eq_or_lt_of_le hj with rfl | hj'
      · exact .inr rfl
      · exact absurd hw' (hN _ hj' j j.lt_succ_self).2

/-- The sets of points of arcs which belong together are the same. -/
theorem strandOf_eq {z w : Z} (h : together rev mate z w) :
    strandOf γ rev mate z = strandOf γ rev mate w := by
  have sub : ∀ {z w : Z}, together rev mate z w →
      strandOf γ rev mate z ⊆ strandOf γ rev mate w := fun {z w} h =>
    iUnion₂_subset fun v hv => subset_iUnion₂_of_subset v (h.symm.trans _ _ _ hv) subset_rfl
  exact subset_antisymm (sub h) (sub h.symm)

/-- A point of a strand of a web is inside the strip, or it is the start of a free arc. -/
theorem mem_Ioo_or_exists_free (h : IsWeb A B lo hi γ rev mate) {z : Z} {x : ℝ × ℝ}
    (hx : x ∈ strandOf γ rev mate z) :
    x.2 ∈ Ioo lo hi ∨ ∃ w, together rev mate z w ∧ mate w = w ∧ x = γ w 0 := by
  obtain ⟨w, hw, t, ht, rfl⟩ := mem_iUnion₂.1 hx
  have start : ∀ w, together rev mate z w → (γ w 0).2 ∈ Ioo lo hi ∨
      ∃ w', together rev mate z w' ∧ mate w' = w' ∧ γ w 0 = γ w' 0 := fun w hw => by
    by_cases k : mate w = w
    · exact .inr ⟨w, hw, k, rfl⟩
    · exact .inl (h.start_inner w k)
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · exact start w hw
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · exact h.rev_zero w ▸ start (rev w) (hw.trans _ _ _ (together_rev ..))
  · exact .inl (h.inner w t ⟨h0, h1⟩)

/-- The horizontal places of the `2 * k` ends of a flat tangle on one of its two lines. -/
def places (k : ℕ) : Set ℝ := {x | ∃ i < 2 * k, x = (i : ℝ) + 1}

/-- The marked points of a flat tangle are those at its places on the two lines. -/
theorem mem_markedPoints {m n : ℕ} {x : ℝ × ℝ} : x ∈ FlatTangle.markedPoints m n ↔
    (x.1 ∈ places n ∧ x.2 = 0) ∨ (x.1 ∈ places m ∧ x.2 = 1) := by
  simp only [FlatTangle.markedPoints, places, mem_ofPred_eq, Prod.ext_iff, exists_or]
  refine or_congr ?_ ?_ <;> exact ⟨fun ⟨k, h, h', h''⟩ => ⟨⟨k, h, h'⟩, h''⟩,
    fun ⟨⟨k, h, h'⟩, h''⟩ => ⟨k, h, h', h''⟩⟩

/-- **A web fills a flat tangle** if it is one of the strip between the levels `0` and `1` and its
free ends are the marked points. -/
theorem isFlatTangle {m n : ℕ} {U : Set (ℝ × ℝ)} (hU : HasWeb (places n) (places m) 0 1 U) :
    IsFlatTangle m n U := by
  classical
  obtain ⟨Z, fZ, γ, rev, mate, h, rfl⟩ := hU
  have hfree : ∀ z, ∃ z', mate z = z →
      FlatTangle.IsStrand (strandOf γ rev mate z) (γ z 0) (γ z' 0) ∧ z' ≠ z ∧ mate z' = z' ∧
      together rev mate z z' ∧ ∀ w, together rev mate z w → mate w = w → w = z ∨ w = z' :=
    fun z => by
      by_cases hz : mate z = z
      · rcases exists_isStrand h z (.inl hz) with k | ⟨z', k, -, k'⟩
        · exact absurd hz (k.2 z (.refl _))
        · exact ⟨z', fun _ => ⟨k, k'⟩⟩
      · exact ⟨z, fun k => absurd k hz⟩
  choose o ho using hfree
  have hmarked : ∀ z, mate z = z → γ z 0 ∈ FlatTangle.markedPoints m n := fun z hz =>
    mem_markedPoints.2 ((h.free z hz).imp (fun k => ⟨k.1, k.2.1⟩) fun k => ⟨k.1, k.2.1⟩)
  let w : FlatTangle.Weave Z m n 0 (⋃ z, γ z '' Icc 0 1) :=
    { act := {z | mate z = z}
      mate := o
      pt := fun z => γ z 0
      strand := strandOf γ rev mate
      rings := strandOf γ rev mate '' {z | ∀ w, together rev mate z w → mate w ≠ w}
      mate_mem := fun z hz => (ho z hz).2.2.1
      mate_mate := fun z hz => by
        obtain ⟨-, hne, hz', ht, -⟩ := ho z hz
        exact (((ho (o z) hz').2.2.2.2 z ht.symm hz).resolve_left fun k => hne k.symm).symm
      mate_ne := fun z hz => (ho z hz).2.1
      strand_mate := fun z hz => (strandOf_eq (ho z hz).2.2.2.1).symm
      isStrand := fun z hz => (ho z hz).1
      inter := fun z hz z' hz' hne hne' x hx hx' =>
        (((ho z hz).2.2.2.2 z' (together_of_mem_strandOf h hx hx') hz').elim hne hne').elim
      interior := fun z hz x hx h1 h2 => by
        refine ⟨(mem_Ioo_or_exists_free h hx).resolve_right ?_, fun l hl => absurd hl l.not_lt_zero⟩
        rintro ⟨w, hw, hw', rfl⟩
        rcases (ho z hz).2.2.2.2 w hw hw' with rfl | rfl
        exacts [h1 rfl, h2 rfl]
      pt_mem := fun z hz => .inl (hmarked z hz)
      marked := fun x hx => by
        have : ∃ z, mate z = z ∧ γ z 0 = x := by
          rcases mem_markedPoints.1 hx with ⟨k, k'⟩ | ⟨k, k'⟩
          · obtain ⟨z, hz, e⟩ := h.bottom _ k
            exact ⟨z, hz, e.trans (Prod.ext rfl k'.symm)⟩
          · obtain ⟨z, hz, e⟩ := h.top _ k
            exact ⟨z, hz, e.trans (Prod.ext rfl k'.symm)⟩
        obtain ⟨z, hz, rfl⟩ := this
        exact ⟨z, hz, rfl, fun z' _ e => (h.start_eq z z' e.symm).elim id fun k => k.trans hz⟩
      junctions := fun l hl => absurd hl l.not_lt_zero
      finite_rings := (toFinite _).image _
      isRing := by
        rintro _ ⟨z, hz, rfl⟩
        rcases exists_isStrand h z (.inr hz) with k | ⟨_, -, k, -⟩
        · refine k.1.isRing fun x hx => (mem_Ioo_or_exists_free h hx).resolve_right ?_
          rintro ⟨w, hw, hw', -⟩
          exact hz w hw hw'
        · exact absurd k (hz z (.refl _))
      rings_disjoint := by
        rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ hne
        exact disjoint_left.2 fun x hx hx' => hne (strandOf_eq (together_of_mem_strandOf h hx hx'))
      strand_ring := by
        rintro z hz _ ⟨z', hz', rfl⟩
        exact disjoint_left.2 fun x hx hx' => hz' z (together_of_mem_strandOf h hx' hx) hz
      union := by
        refine subset_antisymm (union_subset (iUnion₂_subset fun z _ => ?_)
          (sUnion_subset ?_)) (iUnion_subset fun z x hx => ?_)
        · exact iUnion₂_subset fun w _ => subset_iUnion_of_subset w subset_rfl
        · rintro _ ⟨z, -, rfl⟩
          exact iUnion₂_subset fun w _ => subset_iUnion_of_subset w subset_rfl
        · by_cases k : ∃ w, together rev mate z w ∧ mate w = w
          · obtain ⟨w, hw, hw'⟩ := k
            exact .inl (mem_iUnion₂.2 ⟨w, hw', mem_iUnion₂.2 ⟨z, hw.symm, hx⟩⟩)
          · push Not at k
            exact .inr ⟨_, ⟨z, k, rfl⟩, mem_iUnion₂.2 ⟨z, .refl _, hx⟩⟩ }
  exact w.isFlatTangle

end Published3.Links.FlatTangleWeb
