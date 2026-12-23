/-
Ladders of parallel chords of one sign.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Beside

/-!
# Ladders

For a sign that changes along the chords, the successor of a point is the next one of the same sign
in its gap, upwards for the positive sign and downwards for the other.  Where a chord and that at
the successor lead to one gap, the far ends are successors again: the strips between such chords
form a graph.  A simple cycle of strips is bounded by two closed paths, and the paths between them
are side by side one after another.  So a quantity that agrees on paths side by side agrees on both
ends of a ladder.

## Main definitions

* `LowDimensionalTopology.Matching.Sheet.IsSignSucc`: the successor of the same sign.

## Main results

* `LowDimensionalTopology.Matching.Sheet.IsSignSucc.mate`: the far ends are successors.
* `LowDimensionalTopology.Matching.Sheet.Path.eq_of_ladder`: **the ends of a ladder agree**.
* `LowDimensionalTopology.Matching.Sheet.exists_ladder_of_cycle`: cycles of strips bound ladders.
-/

namespace LowDimensionalTopology.Matching.Sheet

variable {n : ℕ} {R : Rim n} {S : Sheet R} {σ : Fin n × ℤ → Bool}

/-- `u` is beyond `x` in the direction of the sign. -/
def IsBeyond (b : Bool) (x u : Fin n × ℤ) : Prop :=
  if b then x.2 < u.2 else u.2 < x.2

instance (b : Bool) (x u : Fin n × ℤ) : Decidable (IsBeyond b x u) := by
  unfold IsBeyond; cases b <;> exact inferInstance

/-- A point is not beyond itself. -/
theorem not_isBeyond_self (b : Bool) (x : Fin n × ℤ) : ¬ IsBeyond b x x := by
  cases b <;> simp [IsBeyond]

/-- The order is transitive. -/
theorem IsBeyond.trans {b : Bool} {x u v : Fin n × ℤ} (h : IsBeyond b x u) (h' : IsBeyond b u v) :
    IsBeyond b x v := by
  cases b <;> simp [IsBeyond] at h h' ⊢ <;> omega

/-- Different points of a gap are in order. -/
theorem isBeyond_or {b : Bool} {x u : Fin n × ℤ} (hg : u.1 = x.1) (hne : u ≠ x) :
    IsBeyond b x u ∨ IsBeyond b u x := by
  have : u.2 ≠ x.2 := fun e => hne (Prod.ext hg e)
  cases b <;> simp [IsBeyond] <;> omega

/-- The order is asymmetric. -/
theorem IsBeyond.asymm {b : Bool} {x u : Fin n × ℤ} (h : IsBeyond b x u) : ¬ IsBeyond b u x :=
  fun h' => not_isBeyond_self b x (h.trans h')

variable (S σ) in
/-- `y` is the next point of the sign of `x` in its gap, in the direction of that sign. -/
def IsSignSucc (x y : Fin n × ℤ) : Prop :=
  y ∈ S.pts ∧ y.1 = x.1 ∧ σ y = σ x ∧ IsBeyond (σ x) x y ∧
    ∀ z ∈ S.pts, z.1 = x.1 → IsBeyond (σ x) x z → IsBeyond (σ x) z y → σ z = !σ x

/-- The successor is unique. -/
theorem IsSignSucc.right_unique {x y y' : Fin n × ℤ} (h : S.IsSignSucc σ x y)
    (h' : S.IsSignSucc σ x y') : y = y' := by
  by_contra hne
  rcases isBeyond_or (b := σ x) (h.2.1.trans h'.2.1.symm) hne with c | c
  · have := h.2.2.2.2 y' h'.1 h'.2.1 h'.2.2.2.1 c
    rw [h'.2.2.1] at this
    exact absurd this (by cases σ x <;> decide)
  · have := h'.2.2.2.2 y h.1 h.2.1 h.2.2.2.1 c
    rw [h.2.2.1] at this
    exact absurd this (by cases σ x <;> decide)

/-- A point is the successor of at most one. -/
theorem IsSignSucc.left_unique {x x' y : Fin n × ℤ} (hx : x ∈ S.pts) (hx' : x' ∈ S.pts)
    (h : S.IsSignSucc σ x y) (h' : S.IsSignSucc σ x' y) : x = x' := by
  by_contra hne
  have hs : σ x' = σ x := h'.2.2.1.symm.trans h.2.2.1
  have hg : x'.1 = x.1 := h'.2.1.symm.trans h.2.1
  rcases isBeyond_or (b := σ x) hg (Ne.symm hne) with c | c
  · have := h.2.2.2.2 x' hx' hg c (hs ▸ h'.2.2.2.1)
    rw [hs] at this
    exact absurd this (by cases σ x <;> decide)
  · have := h'.2.2.2.2 x hx hg.symm (hs ▸ c) (hs ▸ h.2.2.2.1)
    rw [hs] at this
    exact absurd this (by cases σ x <;> decide)

/-- A point before the successor of its sign. -/
theorem exists_isSignSucc {x u : Fin n × ℤ} (hu : u ∈ S.pts) (hg : u.1 = x.1) (hs : σ u = σ x)
    (hb : IsBeyond (σ x) x u) : ∃ y, S.IsSignSucc σ x y ∧ (u = y ∨ IsBeyond (σ x) y u) := by
  classical
  let T := S.pts.filter fun z => z.1 = x.1 ∧ σ z = σ x ∧ IsBeyond (σ x) x z
  have hT : T.Nonempty := ⟨u, Finset.mem_filter.2 ⟨hu, hg, hs, hb⟩⟩
  obtain ⟨y, hy, hmin⟩ :=
    T.exists_min_image (fun z => if σ x then z.2 else -z.2) hT
  simp only [T, Finset.mem_filter] at hy hmin
  refine ⟨y, ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2, fun z hz hzg hxz hzy => ?_⟩, ?_⟩
  · by_contra hcon
    have := hmin z ⟨hz, hzg, by cases h : σ z <;> cases h' : σ x <;> simp_all, hxz⟩
    cases h : σ x <;> simp [IsBeyond, h] at hzy this <;> omega
  · by_contra hcon
    push Not at hcon
    obtain ⟨hne, hnb⟩ := hcon
    have hlt := (isBeyond_or (hg.trans hy.2.1.symm) hne).resolve_left hnb
    have := hmin u ⟨hu, hg, hs, hb⟩
    cases h : σ x <;> simp [IsBeyond, h] at hlt this <;> omega

/-- Parallel chords from one gap reverse the order. -/
theorem isBeyond_mate (hgap : S.NoGapChord) {k : ZMod n} {b : Bool} {x x' y y' : Fin n × ℤ}
    (hx : x ∈ S.pts) (hx' : x' ∈ S.pts) (hg : x'.1 = x.1) (e : S.mate k (.inl x) = .inl y)
    (e' : S.mate k (.inl x') = .inl y') (hg' : y'.1 = y.1) (h : IsBeyond b x x') :
    IsBeyond (!b) y y' := by
  have hsite : ∀ {p q : Fin n × ℤ}, q.1 = p.1 → site (Sum.inl q : Point n) = site (Sum.inl p) :=
    fun h => site_eq_inl_iff.2 ⟨_, by rw [← h]⟩
  have hpar : S.IsParallel k (.inl x) (.inl x') := by
    rw [IsParallel, e, e']; exact (hsite hg').symm
  have hpar' : S.IsParallel k (.inl x') (.inl x) := hpar.symm
  have hpx := (R.inl_mem_levelPts S.pts k).2 hx
  have hpx' := (R.inl_mem_levelPts S.pts k).2 hx'
  cases b <;> simp only [IsBeyond, Bool.false_eq_true, if_false, if_true, Bool.not_false,
    Bool.not_true] at h ⊢
  · have := key_mate_lt_key_mate hpx' hpx ((R.key_inl_lt_iff hg.symm).2 h) (hsite hg.symm)
      (hgap k x' hx') hpar'
    rw [e, e', R.key_inl_lt_iff hg'] at this
    exact this
  · have := key_mate_lt_key_mate hpx hpx' ((R.key_inl_lt_iff hg).2 h) (hsite hg) (hgap k x hx) hpar
    rw [e, e', R.key_inl_lt_iff hg'.symm] at this
    exact this

/-- The far ends of the chords between two parallel ones are between their far ends. -/
theorem exists_mate_between (hgap : S.NoGapChord) {k : ZMod n} {b : Bool}
    {x x' y y' z : Fin n × ℤ} (hx : x ∈ S.pts) (hx' : x' ∈ S.pts) (hg : x'.1 = x.1)
    (e : S.mate k (.inl x) = .inl y) (e' : S.mate k (.inl x') = .inl y') (hg' : y'.1 = y.1)
    (hz : z ∈ S.pts) (hzg : z.1 = x.1) (hxz : IsBeyond b x z) (hzx : IsBeyond b z x') :
    ∃ u, S.mate k (.inl z) = .inl u ∧ u ∈ S.pts ∧ u.1 = y.1 ∧ IsBeyond (!b) y u ∧
      IsBeyond (!b) u y' := by
  have hsite : site (S.mate k (.inl x)) = site (S.mate k (.inl x')) := by
    rw [e, e']; exact (site_eq_inl_iff.2 ⟨_, by rw [← hg']⟩).symm
  have hpar : site (S.mate k (.inl z)) = site (Sum.inl y : Point n) := by
    rw [← e]
    cases b <;> simp only [IsBeyond, Bool.false_eq_true, if_false, if_true] at hxz hzx
    · have := isParallel_of_between (k := k) hgap hx' hx hz hg.symm (hzg.trans hg.symm) hzx hxz
        hsite.symm
      exact this.symm.trans hsite.symm
    · exact (isParallel_of_between (k := k) hgap hx hx' hz hg hzg hxz hzx hsite).symm
  obtain ⟨i, hi⟩ := site_eq_inl_iff.1 hpar
  have hu : (y.1, i) ∈ S.pts := (R.inl_mem_levelPts S.pts k).1
    (hi ▸ S.mate_mem k _ ((R.inl_mem_levelPts S.pts k).2 hz))
  exact ⟨_, hi, hu, rfl, isBeyond_mate hgap hx hz hzg e hi rfl hxz,
    isBeyond_mate hgap hz hx' (hg.trans hzg.symm) hi e' hg' hzx⟩

/-- **The far ends of chords at successive points of one sign are successive.** -/
theorem IsSignSucc.mate (hgap : S.NoGapChord)
    (hσ : ∀ k, ∀ x ∈ S.pts, ∀ y, S.mate k (.inl x) = .inl y → σ y = !σ x) {k : ZMod n}
    {x x' y : Fin n × ℤ} (h : S.IsSignSucc σ x x') (hx : x ∈ S.pts)
    (hpar : S.IsParallel k (.inl x) (.inl x')) (e : S.mate k (.inl x) = .inl y) :
    ∃ y', S.mate k (.inl x') = .inl y' ∧ S.IsSignSucc σ y y' := by
  obtain ⟨hx', hg, hs, hb, hbt⟩ := h
  obtain ⟨i, e'⟩ := site_eq_inl_iff.1
    ((show site (S.mate k (.inl x')) = site (Sum.inl y : Point n) from e ▸ hpar.symm))
  have hpx := (R.inl_mem_levelPts S.pts k).2 hx
  have hpx' := (R.inl_mem_levelPts S.pts k).2 hx'
  have hy : y ∈ S.pts := (R.inl_mem_levelPts S.pts k).1 (e ▸ S.mate_mem k _ hpx)
  have hy' : (y.1, i) ∈ S.pts := (R.inl_mem_levelPts S.pts k).1 (e' ▸ S.mate_mem k _ hpx')
  have hsy := hσ k x hx y e
  refine ⟨_, e', hy', rfl, ?_, hsy ▸ isBeyond_mate hgap hx hx' hg e e' rfl hb,
    fun z hz hzg h₁ h₂ => ?_⟩
  · rw [hσ k x' hx' _ e', hs, hsy]
  · rw [hsy] at h₁ h₂ ⊢
    have ey : S.mate k (.inl y) = .inl x := by rw [← e, S.mate_mate k _ hpx]
    have ey' : S.mate k (.inl (y.1, i)) = .inl x' := by rw [← e', S.mate_mate k _ hpx']
    obtain ⟨u, hu, hu', hug, a₁, a₂⟩ :=
      exists_mate_between hgap hy hy' rfl ey ey' hg hz hzg h₁ h₂
    rw [Bool.not_not] at a₁ a₂
    have := hσ k z hz u hu
    rw [hbt u hu' hug a₁ a₂] at this
    rw [Bool.not_not]
    exact (Bool.not_inj this).symm

namespace Path

variable {m : ℕ}

/-- **The ends of a ladder agree.**  The chords of `Q` have the levels of those of `P`, each point
of `Q` is beyond that of `P` in its gap, and those between have the other sign. -/
theorem eq_of_ladder (hgap : S.NoGapChord)
    (hσ : ∀ k, ∀ x ∈ S.pts, ∀ y, S.mate k (.inl x) = .inl y → σ y = !σ x) {G : Type*}
    (Φ : S.Path m → G) (hΦ : ∀ P Q : S.Path m, P.IsBeside Q → Φ P = Φ Q) (P Q : S.Path m)
    (hlev : ∀ i, Q.level i = P.level i) (hg : ∀ i, (Q.pt i).1 = (P.pt i).1)
    (hb : ∀ i, IsBeyond (σ (Q.pt i)) (P.pt i) (Q.pt i))
    (hbt : ∀ i, ∀ z ∈ S.pts, z.1 = (P.pt i).1 → IsBeyond (σ (Q.pt i)) (P.pt i) z →
      IsBeyond (σ (Q.pt i)) z (Q.pt i) → σ z = !σ (Q.pt i)) : Φ P = Φ Q := by
  classical
  induction hN : ((Q.pt 0).2 - (P.pt 0).2).natAbs using Nat.strong_induction_on generalizing P with
  | _ N ih =>
  subst hN
  have hQ : ∀ i, S.mate (P.level i) (.inl (Q.pt i)) = .inl (Q.pt (i + 1)) := fun i =>
    hlev i ▸ Q.mate_pt i
  have hsQ : ∀ i, σ (Q.pt (i + 1)) = !σ (Q.pt i) := fun i => hσ _ _ (Q.pt_mem i) _ (Q.mate_pt i)
  have hpar : ∀ i, site (S.mate (P.level i) (.inl (P.pt i))) =
      site (S.mate (P.level i) (.inl (Q.pt i))) := fun i => by
    rw [P.mate_pt, hQ]; exact (site_eq_inl_iff.2 ⟨_, by rw [← hg (i + 1)]⟩).symm
  -- the neighbours
  let Nb : Fin n × ℤ → Bool → Fin n × ℤ → Prop := fun x b y =>
    if b then S.IsSucc x y else S.IsSucc y x
  have hnb : ∀ i, ∃ r, r ∈ S.pts ∧ Nb (P.pt i) (σ (Q.pt i)) r ∧
      S.IsParallel (P.level i) (.inl (P.pt i)) (.inl r) ∧
      (r = Q.pt i ∨ IsBeyond (σ (Q.pt i)) r (Q.pt i)) := by
    intro i
    have hbi := hb i
    cases hc : σ (Q.pt i) <;> rw [hc] at hbi <;>
      simp only [IsBeyond, Bool.false_eq_true, if_false, if_true] at hbi
    · obtain ⟨r, hr, hsucc, hp⟩ :=
        exists_parallel_pred hgap (P.pt_mem i) (Q.pt_mem i) (hg i) hbi (hpar i).symm
      refine ⟨r, hr, by simpa [Nb] using hsucc, hp.symm, ?_⟩
      rcases hsucc.2.2.2 _ (Q.pt_mem i) ((hg i).trans hsucc.2.1) with a | a
      · rcases a.eq_or_lt with a | a
        · exact Or.inl (Prod.ext (hsucc.2.1.symm.trans (hg i).symm) a.symm)
        · exact Or.inr (by simpa [IsBeyond] using a)
      · exact absurd a hbi.not_ge
    · obtain ⟨r, hsucc, hp⟩ :=
        exists_parallel_succ hgap (P.pt_mem i) (Q.pt_mem i) (hg i) hbi (hpar i)
      refine ⟨r, hsucc.1, by simpa [Nb] using hsucc, hp, ?_⟩
      rcases hsucc.2.2.2 _ (Q.pt_mem i) (hg i) with a | a
      · exact absurd a hbi.not_ge
      · rcases a.eq_or_lt with a | a
        · exact Or.inl (Prod.ext (hsucc.2.1.trans (hg i).symm) a)
        · exact Or.inr (by simpa [IsBeyond] using a)
  choose r hr hNb hrpar hrQ using hnb
  have hbr : ∀ i, IsBeyond (σ (Q.pt i)) (P.pt i) (r i) := fun i => by
    have := hNb i
    cases hc : σ (Q.pt i) <;> simp [Nb, hc] at this <;> simp [IsBeyond, this.2.2.1]
  have hrg : ∀ i, (r i).1 = (P.pt i).1 := fun i => by
    have := hNb i
    cases hc : σ (Q.pt i) <;> simp [Nb, hc] at this
    · exact this.2.1.symm
    · exact this.2.1
  have hmate : ∀ i, S.mate (P.level i) (.inl (r i)) = .inl (r (i + 1)) := by
    intro i
    have h₀ := hNb i
    have h₁ := hNb (i + 1)
    rw [hsQ] at h₁
    cases hc : σ (Q.pt i) <;>
      simp only [Nb, hc, Bool.not_false, Bool.not_true, if_true, Bool.false_eq_true, if_false]
        at h₀ h₁
    · have hs := hrpar i
      rw [IsParallel, P.mate_pt] at hs
      obtain ⟨u, hu⟩ := site_eq_inl_iff.1 hs.symm
      obtain ⟨y', hy', -, hy''⟩ := h₀.exists_isSucc_mate hgap (hr i) (hrpar i).symm hu
      obtain rfl : P.pt (i + 1) = y' := Sum.inl_injective ((P.mate_pt i).symm.trans hy')
      rw [hu, hy''.right_unique h₁]
    · obtain ⟨y', hy', hy'm, hy''⟩ :=
        h₀.exists_isSucc_mate hgap (P.pt_mem i) (hrpar i) (P.mate_pt i)
      rw [hy', hy''.left_unique h₁ hy'm (hr _)]
  by_cases hfin : ∃ j, r j = Q.pt j
  · obtain ⟨j, hj⟩ := hfin
    have hall : ∀ t, r (j + t) = Q.pt (j + t) := by
      refine Fin.induction (by rwa [add_zero]) fun t ht => ?_
      rw [← Fin.coeSucc_eq_succ, ← add_assoc]
      exact Sum.inl_injective (by rw [← hmate, ht, hQ])
    refine hΦ P Q ⟨hlev, fun i => ?_⟩
    have := hNb i
    rw [show r i = Q.pt i by simpa using hall (i - j)] at this
    cases hc : σ (Q.pt i) <;> simp [Nb, hc] at this <;> simp [this]
  push Not at hfin
  have hlt : ∀ i, IsBeyond (σ (Q.pt i)) (r i) (Q.pt i) := fun i => (hrQ i).resolve_left (hfin i)
  have hsr : ∀ i, σ (r i) = !σ (Q.pt i) := fun i => hbt i _ (hr i) (hrg i) (hbr i) (hlt i)
  let P' : S.Path m :=
    { pt := r
      level := P.level
      pt_mem := hr
      pt_injective := fun i j e => by
        have hs : σ (Q.pt i) = σ (Q.pt j) := Bool.not_inj (by rw [← hsr, ← hsr, e])
        have h₀ := hNb i
        have h₁ := hNb j
        rw [← hs, ← e] at h₁
        refine P.pt_injective ?_
        cases hc : σ (Q.pt i) <;> simp [Nb, hc] at h₀ h₁
        · exact h₀.right_unique h₁
        · exact h₀.left_unique h₁ (P.pt_mem i) (P.pt_mem j)
      mate_pt := hmate
      level_ne := P.level_ne }
  refine (hΦ P P' ⟨fun _ => rfl, fun i => ?_⟩).trans (ih _ ?_ P' hlev
    (fun i => (hg i).trans (hrg i).symm) hlt
    (fun i z hz hzg h₁ h₂ => hbt i z hz (hzg.trans (hrg i)) ((hbr i).trans h₁) h₂) rfl)
  · have := hNb i
    cases hc : σ (Q.pt i) <;> simp [Nb, hc] at this <;> simp [P', this]
  · have h₁ := hbr 0
    have h₂ := hlt 0
    cases hc : σ (Q.pt 0) <;> simp [IsBeyond, hc] at h₁ h₂ <;> simp only [P'] <;> omega

end Path

/-- **A simple cycle of strips bounds a ladder.**  The strip `(level i, tail i)` joins the point
`tail i` to the next tail. -/
theorem exists_ladder_of_cycle (hgap : S.NoGapChord)
    (hσ : ∀ k, ∀ x ∈ S.pts, ∀ y, S.mate k (.inl x) = .inl y → σ y = !σ x) {m : ℕ}
    (tail : Fin (m + 2) → Fin n × ℤ) (level : Fin (m + 2) → ZMod n)
    (hmem : ∀ i, tail i ∈ S.pts) (hinj : Function.Injective tail)
    (hmate : ∀ i, S.mate (level i) (.inl (tail i)) = .inl (tail (i + 1)))
    (hne : ∀ i, level i ≠ level (i + 1))
    (hstrip : ∀ i, ∃ u, S.IsSignSucc σ (tail i) u ∧
      S.IsParallel (level i) (.inl (tail i)) (.inl u)) :
    ∃ P Q : S.Path m, P.pt = tail ∧ P.level = level ∧ Q.level = level ∧
      ∀ i, S.IsSignSucc σ (tail i) (Q.pt i) := by
  choose w hw hwpar using hstrip
  have hmate' : ∀ i, S.mate (level i) (.inl (w i)) = .inl (w (i + 1)) := fun i => by
    obtain ⟨y', h₁, h₂⟩ := (hw i).mate hgap hσ (hmem i) (hwpar i) (hmate i)
    rw [h₁, h₂.right_unique (hw (i + 1))]
  exact ⟨⟨tail, level, hmem, hinj, hmate, hne⟩,
    ⟨w, level, fun i => (hw i).1,
      fun i j e => hinj ((hw i).left_unique (hmem i) (hmem j) (e ▸ hw j)), hmate', hne⟩,
    rfl, rfl, rfl, hw⟩

end LowDimensionalTopology.Matching.Sheet
