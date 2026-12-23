/-
The word of a diagram in which one component has one maximum and one minimum and an outermost
left branch.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.SlabRow
import Canon.Lemmas.SkeinStructure.LoopExpansion.GatherWord
import Canon.Lemmas.SkeinStructure.LoopExpansion.Straighten.DepthChange
import Canon.Lemmas.Tangle.MorseWordStatics

/-!
# Words with a line

Let the first closed curve of a tangle rise on one arc, to the left of everything else, and fall
on the other arc.  In a window of regular end levels between its extrema the diagram then reads
as a word in which the falling arc is a kept strand beside the passive rising one.

## Main results

* `SkeinStructure.LoopExpansion.IsLineCurve`: one rising arc on the left of everything, one
  falling arc.
* `SkeinStructure.LoopExpansion.IsLineCurve.exists_isLineWord`.
-/

open Set TangleB Autonomous.WordCat Kontsevich.CutWalk SkeinStructure.LoopExpansion

namespace SkeinStructure.LoopExpansion

section Curve

variable {k : ℕ}

/-- The first closed curve of `S` rises from the parameter `τb` to `τt`, left of all other
points at the same heights, and falls from `τt` to `τb + 1`. -/
structure IsLineCurve (S : TangleB 0 (k + 1)) (τb τt : ℝ) : Prop where
  lt : τb < τt
  lt_add_one : τt < τb + 1
  rises : ∀ τ ∈ Ioo τb τt, 0 < (deriv (S.circle 0) τ).2.2
  falls : ∀ τ ∈ Ioo τt (τb + 1), (deriv (S.circle 0) τ).2.2 < 0
  leftmost : ∀ τ ∈ Ioo τb τt, ∀ c σ, (S.circle c σ).2.2 = (S.circle 0 τ).2.2 →
    S.circle c σ ≠ S.circle 0 τ → (S.circle 0 τ).1 < (S.circle c σ).1

namespace IsLineCurve

variable {S : TangleB 0 (k + 1)} {τb τt : ℝ} (hS : IsLineCurve S τb τt)
include hS

/-- The height rises strictly on the first arc. -/
theorem strictMonoOn : StrictMonoOn (circleHeight S 0) (Icc τb τt) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (S.contDiff_circleHeight 0).continuous.continuousOn
    (fun τ _ => (hasDerivAt_circleHeight S 0 τ).hasDerivWithinAt)
    (by rw [interior_Icc]; exact hS.rises)

/-- The height falls strictly on the second arc. -/
theorem strictAntiOn : StrictAntiOn (circleHeight S 0) (Icc τt (τb + 1)) :=
  strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    (S.contDiff_circleHeight 0).continuous.continuousOn
    (fun τ _ => (hasDerivAt_circleHeight S 0 τ).hasDerivWithinAt)
    (by rw [interior_Icc]; exact hS.falls)

/-- A height between the extrema is taken once on the first arc. -/
theorem exists_rising {z : ℝ} (hz : z ∈ Ioo (circleHeight S 0 τb) (circleHeight S 0 τt)) :
    ∃ σ ∈ Ioo τb τt, circleHeight S 0 σ = z :=
  intermediate_value_Ioo hS.lt.le (S.contDiff_circleHeight 0).continuous.continuousOn hz

/-- A height between the extrema is taken once on the second arc. -/
theorem exists_falling {z : ℝ} (hz : z ∈ Ioo (circleHeight S 0 τb) (circleHeight S 0 τt)) :
    ∃ τ ∈ Ioo τt (τb + 1), circleHeight S 0 τ = z := by
  refine intermediate_value_Ioo' hS.lt_add_one.le
    (S.contDiff_circleHeight 0).continuous.continuousOn ?_
  rwa [S.circleHeight_periodic 0 τb]

/-- The points of the first arc have nothing on their left. -/
theorem circlePlace_eq_zero {σ : ℝ} (hσ : σ ∈ Ioo τb τt) : circlePlace S 0 σ = 0 := by
  unfold circlePlace
  suffices h : S.levelJets 0 (S.circle 0 σ).1 (circleHeight S 0 σ) = ∅ by rw [h, ncard_empty]
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro j ⟨hj, hz, -, hx⟩
  obtain ⟨c, r, rfl⟩ := exists_circle_of_mem_jets hj
  exact (hS.leftmost σ hσ c r hz fun e => (ne_of_lt hx) (congrArg Prod.fst e)).not_gt hx

/-- **The state of a regular level.** The word of a regular level between the extrema begins with
the rising arc and has the falling arc at its place. -/
theorem exists_state {z : ℝ} (hz : z ∈ Ioo (circleHeight S 0 τb) (circleHeight S 0 τt))
    {l : List Bool} (hl : S.IsLevelWord 0 S.width z l) :
    ∃ τ A B, τ ∈ Ioo τt (τb + 1) ∧ circleHeight S 0 τ = z ∧
      circlePlace S 0 τ = A.length + 1 ∧ l = false :: (A ++ true :: B) := by
  obtain ⟨σ, hσ, hσz⟩ := hS.exists_rising hz
  obtain ⟨τ, hτ, hτz⟩ := hS.exists_falling hz
  obtain ⟨-, L₀, R₀, e₀, hL₀⟩ := eventually_circlePlace (hσz.symm ▸ hl)
  rw [hS.circlePlace_eq_zero hσ, List.length_eq_zero_iff] at hL₀
  subst hL₀
  rw [List.nil_append, decide_eq_false (not_lt.2 (hS.rises σ hσ).le)] at e₀
  obtain ⟨-, L, R, e, hL⟩ := eventually_circlePlace (hτz.symm ▸ hl)
  rw [decide_eq_true (hS.falls τ hτ)] at e
  cases L with
  | nil => simp [e₀] at e
  | cons x A =>
    have hx : x = false := by
      rw [e₀] at e
      exact (List.cons.inj e).1.symm
    subst hx
    exact ⟨τ, A, R, hτ, hτz, by rw [← hL]; rfl, e⟩

/-- A window with one node reads as one slab that keeps the falling arc. -/
theorem exists_isLineWord_layer {lo hi ζ : ℝ} {s : Slab RibbonCat.sig}
    (hlo : lo < ζ) (hhi : ζ < hi) (hlay : S.IsLayerAt 0 S.width ζ s)
    (hreg : ∀ z ∈ Icc lo hi, z ≠ ζ → ∃ l, S.IsLevelWord 0 S.width z l)
    {σ σ' τ τ' : ℝ} (hσ : σ ∈ Ioo τb τt) (hσ' : σ' ∈ Ioo τb τt)
    (hσz : circleHeight S 0 σ = lo) (hσz' : circleHeight S 0 σ' = hi)
    (hτ : τ ∈ Ioo τt (τb + 1)) (hτ' : τ' ∈ Ioo τt (τb + 1))
    (hτz : circleHeight S 0 τ = lo) (hτz' : circleHeight S 0 τ' = hi)
    {A B A' B' : List Bool} (hA : circlePlace S 0 τ = A.length + 1)
    (hA' : circlePlace S 0 τ' = A'.length + 1) (hsrc : s.src = false :: (A ++ true :: B))
    (htgt : s.tgt = false :: (A' ++ true :: B')) :
    ∃ s', s = Slab.addLeft (S := RibbonCat.sig) [false] s' ∧
      IsLineWord true (A, B) [s'] (A', B') := by
  have hlt := hlo.trans hhi
  have hmono := hS.strictMonoOn
  have hanti := hS.strictAntiOn
  have hσσ : σ < σ' := (hmono.lt_iff_lt (Ioo_subset_Icc_self hσ) (Ioo_subset_Icc_self hσ')).1
    (hσz ▸ hσz' ▸ hlt)
  have hττ : τ' < τ := (hanti.lt_iff_gt (Ioo_subset_Icc_self hτ) (Ioo_subset_Icc_self hτ')).1
    (hτz ▸ hτz' ▸ hlt)
  have hpu : IsPassage S lo hi 0 σ σ' := by
    refine ⟨hσσ, Or.inl hσz, Or.inr hσz', fun r hr => ?_⟩
    have hr' : r ∈ Icc τb τt := ⟨(hσ.1.trans hr.1).le, (hr.2.trans hσ'.2).le⟩
    exact ⟨hσz ▸ hmono (Ioo_subset_Icc_self hσ) hr' hr.1,
      hσz' ▸ hmono hr' (Ioo_subset_Icc_self hσ') hr.2⟩
  have hpd : IsPassage S lo hi 0 τ' τ := by
    refine ⟨hττ, Or.inr hτz', Or.inl hτz, fun r hr => ?_⟩
    have hr' : r ∈ Icc τt (τb + 1) := ⟨(hτ'.1.trans hr.1).le, (hr.2.trans hτ.2).le⟩
    exact ⟨hτz ▸ hanti hr' (Ioo_subset_Icc_self hτ) hr.2,
      hτz' ▸ hanti (Ioo_subset_Icc_self hτ') hr' hr.1⟩
  have hup := hpu.simpleThrough_slabRow hlo hhi hlay hreg
  rw [hS.circlePlace_eq_zero hσ, hS.circlePlace_eq_zero hσ', hσz, hσz',
    decide_eq_false hlt.ne, decide_eq_true rfl] at hup
  have hdn := hpd.simpleThrough_slabRow hlo hhi hlay hreg
  rw [hA, hA', hτz, hτz', decide_eq_false hlt.ne, decide_eq_true rfl] at hdn
  obtain ⟨L, g, R⟩ := s
  simp only [Slab.src, Slab.tgt] at hsrc htgt
  -- the rising arc is on the left of the node
  cases L with
  | nil =>
    cases g with
    | box b =>
      have h := simpleThrough_slabRow_mid (⟨[], .box b, R⟩ : Slab RibbonCat.sig) false (loc := 0)
        (by obtain ⟨p, s, t⟩ := b; cases p <;> simp [piece, Diagram.Elementary.ends])
      rw [List.length_nil, Nat.zero_add, hup] at h
      obtain ⟨p, s, t⟩ := b
      cases p <;> simp [piece, Diagram.Elementary.through] at h
    | cap b =>
      have h := simpleThrough_slabRow_mid (⟨[], .cap b, R⟩ : Slab RibbonCat.sig) false (loc := 0)
        (by simp [piece, Diagram.Elementary.ends])
      rw [List.length_nil, Nat.zero_add, hup] at h
      simp [piece, Diagram.Elementary.through] at h
    | cup b =>
      have hR : 0 < R.length := by
        cases R with
        | nil => simp [Gen.dom] at hsrc
        | cons x R => simp
      have h := simpleThrough_slabRow_right (⟨[], .cup b, R⟩ : Slab RibbonCat.sig) false hR
      simp [piece, Diagram.Elementary.ends, hup] at h
  | cons x L₀ =>
    have hx : x = false := (List.cons.inj hsrc).1
    subst hx
    have hsrc' : L₀ ++ g.dom ++ R = A ++ true :: B := by
      rw [List.append_assoc]; exact (List.cons.inj hsrc).2
    have htgt' : L₀ ++ g.cod ++ R = A' ++ true :: B' := by
      rw [List.append_assoc]; exact (List.cons.inj htgt).2
    refine ⟨⟨L₀, g, R⟩, rfl, ?_⟩
    have hlen : A'.length < L₀.length + g.cod.length + R.length := by
      have := congrArg List.length htgt'
      simp at this
      omega
    rcases lt_or_ge A'.length L₀.length with hcase | hcase
    · -- the falling arc left of the node
      have h := simpleThrough_slabRow_left (⟨false :: L₀, g, R⟩ : Slab RibbonCat.sig) true
        (a := A'.length + 1) (Nat.succ_lt_succ hcase)
      rw [hdn] at h
      have hAA : A.length = A'.length := by simpa using h
      obtain ⟨e1, e2⟩ : L₀.take A'.length = A' ∧ (L₀.drop A'.length ++ g.cod ++ R) =
          true :: B' := by
        refine List.append_inj (s₁ := L₀.take A'.length) ?_
          (by rw [List.length_take]; omega)
        rw [← htgt', ← List.append_assoc, ← List.append_assoc, List.take_append_drop]
      obtain ⟨y, l₀, hy⟩ : ∃ y l₀, L₀.drop A'.length = y :: l₀ := by
        cases h' : L₀.drop A'.length with
        | nil =>
          have := congrArg List.length h'
          simp at this
          omega
        | cons y l₀ => exact ⟨y, l₀, rfl⟩
      rw [hy, List.cons_append, List.cons_append] at e2
      obtain ⟨rfl, rfl⟩ := List.cons.inj e2
      have hL : L₀ = A' ++ true :: l₀ := by
        conv_lhs => rw [← List.take_append_drop A'.length L₀, e1, hy]
      subst hL
      obtain ⟨rfl, e3⟩ : A' = A ∧ l₀ ++ g.dom ++ R = B := by
        have := List.append_inj (s₁ := A') (s₂ := A)
          (t₁ := true :: (l₀ ++ g.dom ++ R)) (t₂ := true :: B)
          (by simpa using hsrc') hAA.symm
        exact ⟨this.1, (List.cons.inj this.2).2⟩
      subst e3
      rw [List.append_assoc, List.append_assoc]
      exact IsLineWord.right A' l₀ R g (IsLineWord.nil _)
    rcases lt_or_ge A'.length (L₀.length + g.cod.length) with hcase' | hcase'
    · -- the falling arc at the node
      have hloc : A'.length - L₀.length < g.cod.length := by omega
      have h := simpleThrough_slabRow_mid (⟨false :: L₀, g, R⟩ : Slab RibbonCat.sig) true
        (loc := A'.length - L₀.length) (by rw [ends_piece_true]; exact hloc)
      rw [show (false :: L₀).length + (A'.length - L₀.length) = A'.length + 1 by
        simp only [List.length_cons]; omega, hdn] at h
      cases g with
      | cap b => simp [Gen.cod] at hloc
      | cup b => simp [piece, Diagram.Elementary.through] at h
      | box b =>
        obtain ⟨p, u, v⟩ := b
        have hA2 : A.length + 1 = L₀.length + 1 + (1 - (A'.length - L₀.length)) := by
          cases p <;> simpa [piece, Diagram.Elementary.through] using h
        have hd : (Gen.box (S := RibbonCat.sig) (p, u, v)).dom = [u, v] := rfl
        have hc : (Gen.box (S := RibbonCat.sig) (p, u, v)).cod = [v, u] := rfl
        rw [hd] at hsrc'
        rw [hc] at htgt' hloc
        simp only [List.length_cons, List.length_nil] at hloc
        rcases Nat.eq_zero_or_pos (A'.length - L₀.length) with h0 | h0
        · -- it moves to the left
          obtain ⟨rfl, e⟩ := List.append_inj (s₁ := L₀) (s₂ := A') (t₁ := [v, u] ++ R)
            (t₂ := true :: B') (by simpa using htgt') (by omega)
          obtain ⟨rfl, e'⟩ := List.append_inj (s₁ := L₀ ++ [u]) (s₂ := A) (t₁ := v :: R)
            (t₂ := true :: B) (by simpa using hsrc') (by simp; omega)
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at e e'
          obtain ⟨rfl, rfl⟩ := e
          obtain ⟨-, rfl⟩ := e'
          exact IsLineWord.moveLeft L₀ R p u (IsLineWord.nil _)
        · -- it moves to the right
          obtain ⟨rfl, e⟩ := List.append_inj (s₁ := L₀) (s₂ := A) (t₁ := [u, v] ++ R)
            (t₂ := true :: B) (by simpa using hsrc') (by omega)
          obtain ⟨rfl, e'⟩ := List.append_inj (s₁ := L₀ ++ [v]) (s₂ := A') (t₁ := u :: R)
            (t₂ := true :: B') (by simpa using htgt') (by simp; omega)
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at e e'
          obtain ⟨rfl, rfl⟩ := e
          obtain ⟨-, rfl⟩ := e'
          exact IsLineWord.moveRight L₀ R p v (IsLineWord.nil _)
    · -- the falling arc right of the node
      obtain ⟨r, hr⟩ : ∃ r, A'.length = L₀.length + g.cod.length + r :=
        Nat.exists_eq_add_of_le hcase'
      have h := simpleThrough_slabRow_right (⟨false :: L₀, g, R⟩ : Slab RibbonCat.sig) true
        (r := r) (show r < R.length by omega)
      simp only [ends_piece_true, ends_piece_false, Bool.not_true, List.length_cons] at h
      rw [show L₀.length + 1 + g.cod.length + r = A'.length + 1 by omega, hdn] at h
      have hA3 : A.length = L₀.length + g.dom.length + r := by
        simp only [Prod.mk.injEq, true_and] at h
        omega
      have hR1 : (L₀ ++ g.cod ++ R.take r) = A' ∧ R.drop r = true :: B' := by
        refine List.append_inj (s₁ := L₀ ++ g.cod ++ R.take r) (s₂ := A') ?_ (by simp; omega)
        rw [← htgt', List.append_assoc _ _ (R.drop r), List.take_append_drop]
      have hR2 : (L₀ ++ g.dom ++ R.take r) = A ∧ R.drop r = true :: B := by
        refine List.append_inj (s₁ := L₀ ++ g.dom ++ R.take r) (s₂ := A) ?_ (by simp; omega)
        rw [← hsrc', List.append_assoc _ _ (R.drop r), List.take_append_drop]
      obtain ⟨rfl, e1⟩ := hR1
      obtain ⟨rfl, e2⟩ := hR2
      obtain rfl : B = B' := (List.cons.inj (e2.symm.trans e1)).2
      have hR : R = R.take r ++ true :: B := by rw [← e2, List.take_append_drop]
      rw [List.append_assoc, List.append_assoc]
      conv in (Slab.mk L₀ g R) => rw [hR]
      exact IsLineWord.left L₀ (R.take r) B g (IsLineWord.nil _)

end IsLineCurve

end Curve

section Words

/-- Words that keep the strand compose. -/
theorem IsLineWord.trans {o : Bool} {p q r : List Bool × List Bool}
    {W W' : List (Slab RibbonCat.sig)} (h : IsLineWord o p W q) (h' : IsLineWord o q W' r) :
    IsLineWord o p (W ++ W') r := by
  induction h with
  | nil p => exact h'
  | left l r b g _ ih => exact .left l r b g (ih h')
  | right a l r g _ ih => exact .right a l r g (ih h')
  | moveRight a b p t _ ih => exact .moveRight a b p t (ih h')
  | moveLeft a b p t _ ih => exact .moveLeft a b p t (ih h')

end Words

end SkeinStructure.LoopExpansion

namespace SkeinStructure.LoopExpansion.IsLineCurve

variable {k : ℕ} {S : TangleB 0 (k + 1)} {τb τt : ℝ} (hS : IsLineCurve S τb τt)
include hS

/-- **The word between the extrema.** A window between the extrema with regular end levels reads
as a word that keeps the falling arc, beside the passive rising one; the states at the two ends
are given by the places of the falling arc. -/
theorem exists_isLineWord (zs : List ℝ) :
    ∀ (ws : List (List (Slab RibbonCat.sig))) (lo hi : ℝ), zs.Pairwise (· < ·) →
      (∀ z ∈ zs, lo < z ∧ z < hi) → List.Forall₂ (S.IsItemAt 0 S.width []) zs ws →
      (∀ z ∈ Icc lo hi, z ∉ zs → ∃ l, S.IsLevelWord 0 S.width z l) → lo < hi →
      circleHeight S 0 τb < lo → hi < circleHeight S 0 τt →
      ∀ {τ τ' : ℝ} {l l' A B A' B' : List Bool}, S.IsLevelWord 0 S.width lo l →
      S.IsLevelWord 0 S.width hi l' → τ ∈ Ioo τt (τb + 1) → τ' ∈ Ioo τt (τb + 1) →
      circleHeight S 0 τ = lo → circleHeight S 0 τ' = hi →
      circlePlace S 0 τ = A.length + 1 → circlePlace S 0 τ' = A'.length + 1 →
      l = false :: (A ++ true :: B) → l' = false :: (A' ++ true :: B') →
      ∃ W, ws.flatten = W.map (Slab.addLeft (S := RibbonCat.sig) [false]) ∧
        IsLineWord true (A, B) W (A', B') := by
  have hin : ∀ {z : ℝ}, circleHeight S 0 τb < z → z < circleHeight S 0 τt →
      0 ≤ z ∧ z ≤ S.height := fun hb ht =>
    ⟨((height_circle_mem_Ioo S 0 τb).1.trans hb).le,
      (ht.trans (height_circle_mem_Ioo S 0 τt).2).le⟩
  induction zs with
  | nil =>
    intro ws lo hi _ _ hf ho hlh hb ht τ τ' l l' A B A' B' hl hl' hτ hτ' hz hz' hA hA' el el'
    cases hf
    refine ⟨[], rfl, ?_⟩
    have hreg : ∀ z ∈ Icc lo hi, ∃ l, S.IsLevelWord 0 S.width z l := fun z hz =>
      ho z hz List.not_mem_nil
    obtain ⟨l₀, h₀⟩ := exists_isLevelWord_of_forall (hin hb (hlh.trans ht)).1
      (hin (hb.trans hlh) ht).2 hreg
    have hll : l = l' := (hl.unique (h₀ lo (left_mem_Icc.2 hlh.le))).trans
      (hl'.unique (h₀ hi (right_mem_Icc.2 hlh.le))).symm
    have hττ : τ' < τ := (hS.strictAntiOn.lt_iff_gt (Ioo_subset_Icc_self hτ)
      (Ioo_subset_Icc_self hτ')).1 (hz ▸ hz' ▸ hlh)
    have hpl : circlePlace S 0 τ = circlePlace S 0 τ' := by
      refine circlePlace_eq_of_regular (isPreconnected_Icc (a := τ') (b := τ))
        (fun r hr => hreg _ ?_) (right_mem_Icc.2 hττ.le) (left_mem_Icc.2 hττ.le)
      have hr' : r ∈ Icc τt (τb + 1) := ⟨hτ'.1.le.trans hr.1, hr.2.trans hτ.2.le⟩
      exact ⟨hz ▸ hS.strictAntiOn.antitoneOn hr' (Ioo_subset_Icc_self hτ) hr.2,
        hz' ▸ hS.strictAntiOn.antitoneOn (Ioo_subset_Icc_self hτ') hr' hr.1⟩
    rw [el, el'] at hll
    obtain ⟨e1, e2⟩ := List.append_inj (List.cons.inj hll).2 (by omega)
    obtain rfl := e1
    obtain rfl := (List.cons.inj e2).2
    exact IsLineWord.nil _
  | cons ζ zs ih =>
    intro ws lo hi hs hr hf ho hlh hb ht τ τ' l l' A B A' B' hl hl' hτ hτ' hz hz' hA hA' el el'
    cases hf with
    | @cons _ w₀ _ ws' hitem hrest =>
    obtain ⟨s, hlay, rfl⟩ := isItemAt_nil_iff.1 hitem
    rw [List.pairwise_cons] at hs
    obtain ⟨hlζ, hζh⟩ := hr ζ List.mem_cons_self
    -- a regular level above the node and below the others
    obtain ⟨m, hζm, hmh, hbetween⟩ : ∃ m, ζ < m ∧ m < hi ∧ ∀ z ∈ zs, m < z := by
      cases zs with
      | nil => exact ⟨(ζ + hi) / 2, by linarith, by linarith, by simp⟩
      | cons z₁ rest =>
        have h₁ := hs.1 z₁ List.mem_cons_self
        have h₂ := (hr z₁ (List.mem_cons_of_mem _ List.mem_cons_self)).2
        refine ⟨(ζ + z₁) / 2, by linarith, by linarith, fun z hz => ?_⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · linarith
        · have := (List.pairwise_cons.1 hs.2).1 z hz
          linarith
    have hreg₁ : ∀ z ∈ Icc lo m, z ≠ ζ → ∃ l, S.IsLevelWord 0 S.width z l := fun z hz' hne =>
      ho z ⟨hz'.1, hz'.2.trans hmh.le⟩ fun hmem => by
        rcases List.mem_cons.1 hmem with e | hmem
        · exact hne e
        · exact (hbetween z hmem).not_ge hz'.2
    have hreg₂ : ∀ z ∈ Icc m hi, z ∉ zs → ∃ l, S.IsLevelWord 0 S.width z l := fun z hz' hn =>
      ho z ⟨(hlζ.trans hζm).le.trans hz'.1, hz'.2⟩ fun hmem => by
        rcases List.mem_cons.1 hmem with e | hmem
        · exact (hζm.trans_le hz'.1).ne e.symm
        · exact hn hmem
    obtain ⟨lm, hlm⟩ := hreg₁ m ⟨(hlζ.trans hζm).le, le_rfl⟩ hζm.ne'
    have hmI : m ∈ Ioo (circleHeight S 0 τb) (circleHeight S 0 τt) :=
      ⟨hb.trans (hlζ.trans hζm), hmh.trans ht⟩
    obtain ⟨τm, Am, Bm, hτm, hzm, hAm, elm⟩ := hS.exists_state hmI hlm
    obtain ⟨σ, hσ, hσz⟩ := hS.exists_rising (z := lo) ⟨hb, hlh.trans ht⟩
    obtain ⟨σm, hσm, hσmz⟩ := hS.exists_rising hmI
    obtain ⟨hsrc, htgt⟩ : l = s.src ∧ s.tgt = lm :=
      (isWordIn_singleton hlζ hζm hlay hreg₁).isPath (hlζ.trans hζm).le
        (hin hb (hlh.trans ht)).1 (hin hmI.1 hmI.2).2 hl hlm
    obtain ⟨s', es, hW₁⟩ := hS.exists_isLineWord_layer hlζ hζm hlay hreg₁ hσ hσm hσz hσmz hτ hτm
      hz hzm hA hAm (hsrc.symm.trans el) (htgt.trans elm)
    obtain ⟨W, eW, hW⟩ := ih ws' m hi hs.2
      (fun z hz' => ⟨hbetween z hz', (hr z (List.mem_cons_of_mem _ hz')).2⟩) hrest hreg₂ hmh
      hmI.1 ht hlm hl' hτm hτ' hzm hz' hAm hA' elm el'
    exact ⟨s' :: W, by simp [es, eW], hW₁.trans hW⟩

end SkeinStructure.LoopExpansion.IsLineCurve

namespace SkeinStructure.LoopExpansion.IsLineCurve

variable {k : ℕ} {S : TangleB 0 (k + 1)} {τb τt : ℝ} (hS : IsLineCurve S τb τt)
include hS

omit hS in
/-- A height that is taken nowhere is an empty level. -/
theorem isLevelWord_nil {z : ℝ}
    (hz : ∀ c σ, (S.circle c σ).2.2 ≠ z) : S.IsLevelWord 0 S.width z [] := by
  refine ⟨fun j hj hjz => ?_, [], fun j => iff_of_false List.not_mem_nil fun hj => ?_,
    List.Pairwise.nil, by simp, rfl⟩
  · obtain ⟨c, σ, rfl⟩ := exists_circle_of_mem_jets hj
    exact absurd hjz (hz c σ)
  · obtain ⟨c, σ, rfl⟩ := exists_circle_of_mem_jets hj.1
    exact hz c σ hj.2.1

/-- The height of the first curve lies between its extrema. -/
theorem height_mem_Icc (σ : ℝ) :
    circleHeight S 0 σ ∈ Icc (circleHeight S 0 τb) (circleHeight S 0 τt) := by
  obtain ⟨r, hr, he⟩ := (S.circleHeight_periodic 0).exists_mem_Ico zero_lt_one σ τb
  rw [he]
  rcases le_total r τt with h | h
  · exact ⟨hS.strictMonoOn.monotoneOn (left_mem_Icc.2 hS.lt.le) ⟨hr.1, h⟩ hr.1,
      hS.strictMonoOn.monotoneOn ⟨hr.1, h⟩ (right_mem_Icc.2 hS.lt.le) h⟩
  · have e := S.circleHeight_periodic 0 τb
    exact ⟨e ▸ hS.strictAntiOn.antitoneOn ⟨h, hr.2.le⟩ (right_mem_Icc.2 hS.lt_add_one.le)
        hr.2.le,
      hS.strictAntiOn.antitoneOn (left_mem_Icc.2 hS.lt_add_one.le) ⟨h, hr.2.le⟩ h⟩

/-- **The word of a diagram with a line.** If the other components lie strictly between the
extrema of the first curve, the word of the diagram is one minimum, a word with the falling arc
kept beside the passive rising one, and one maximum. -/
theorem exists_eq_of_isMorseWord {w : List (Slab RibbonCat.sig)} (hW : S.IsMorseWord w)
    (hrange : ∀ c σ, c ≠ 0 →
      (S.circle c σ).2.2 ∈ Ioo (circleHeight S 0 τb) (circleHeight S 0 τt)) :
    ∃ W, w = ⟨[], Gen.cup (S := RibbonCat.sig) false, []⟩ ::
        (W.map (Slab.addLeft (S := RibbonCat.sig) [false]) ++
          [⟨[], Gen.cap (S := RibbonCat.sig) true, []⟩]) ∧
      IsLineWord true ([], []) W ([], []) := by
  obtain ⟨zs, ws, hs, hr, hf, rfl, ho⟩ := hW
  obtain ⟨zb, hzb⟩ : ∃ zb, zb = circleHeight S 0 τb := ⟨_, rfl⟩
  obtain ⟨zt, hzt⟩ : ∃ zt, zt = circleHeight S 0 τt := ⟨_, rfl⟩
  have hlt : zb < zt := by
    rw [hzb, hzt]
    exact hS.strictMonoOn (left_mem_Icc.2 hS.lt.le) (right_mem_Icc.2 hS.lt.le) hS.lt
  have hall : ∀ c σ, (S.circle c σ).2.2 ∈ Icc zb zt := fun c σ => by
    rw [hzb, hzt]
    by_cases hc : c = 0
    · subst hc; exact hS.height_mem_Icc σ
    · exact Ioo_subset_Icc_self (hrange c σ hc)
  have hb0 : 0 < zb := hzb ▸ (height_circle_mem_Ioo S 0 τb).1
  have ht1 : zt < S.height := hzt ▸ (height_circle_mem_Ioo S 0 τt).2
  have hmem : ∀ {τ z}, circleHeight S 0 τ = z → (deriv (S.circle 0) τ).2.2 = 0 → z ∈ zs := by
    intro τ z hz h0
    by_contra hn
    have hzI : z ∈ Icc 0 S.height := hz ▸ Ioo_subset_Icc_self (height_circle_mem_Ioo S 0 τ)
    obtain ⟨l, hl⟩ := (ho z hzI hn).1
    exact vert_ne_zero_of_isLevelWord (hz.symm ▸ hl) h0
  have hcrit : ∀ τ, (∀ σ, circleHeight S 0 σ ≤ circleHeight S 0 τ) ∨
      (∀ σ, circleHeight S 0 τ ≤ circleHeight S 0 σ) → (deriv (S.circle 0) τ).2.2 = 0 := by
    rintro τ (h | h)
    · exact IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall h)
        (hasDerivAt_circleHeight S 0 τ)
    · exact IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall h)
        (hasDerivAt_circleHeight S 0 τ)
  have hzbs : zb ∈ zs := hmem hzb.symm (hcrit τb (Or.inr fun σ => (hS.height_mem_Icc σ).1))
  have hzts : zt ∈ zs := hmem hzt.symm (hcrit τt (Or.inl fun σ => (hS.height_mem_Icc σ).2))
  have hzsI : ∀ z ∈ zs, z ∈ Icc zb zt := by
    intro z hz
    obtain ⟨w₀, -, hitem⟩ := exists_of_forall₂_of_mem hf hz
    by_contra hn
    exact (isLevelWord_nil fun c σ e => hn (by simpa only [e] using hall c σ)).not_isItemAt
      (fun m hm => absurd hm List.not_mem_nil) _ hitem
  -- the first and the last node
  cases hf with
  | nil => simp at hzbs
  | @cons z₀ w₀ zs₁ ws₁ hitem₀ hf₁ =>
  rw [List.pairwise_cons] at hs
  obtain rfl : z₀ = zb := by
    rcases List.mem_cons.1 hzbs with e | e
    · exact e.symm
    · exact absurd (hs.1 _ e) (not_lt.2 (hzsI _ List.mem_cons_self).1)
  have hne : zs₁ ≠ [] := by
    rintro rfl
    exact hlt.ne (List.mem_singleton.1 hzts).symm
  obtain ⟨zs₂, z₁, rfl⟩ := (List.eq_nil_or_concat' zs₁).resolve_left hne
  obtain ⟨ws₂, ws₃, hf₂, hf₃, rfl⟩ : ∃ ws₂ ws₃,
      List.Forall₂ (S.IsItemAt 0 S.width []) zs₂ ws₂ ∧
      List.Forall₂ (S.IsItemAt 0 S.width []) [z₁] ws₃ ∧ ws₁ = ws₂ ++ ws₃ :=
    ⟨_, _, List.forall₂_take_append _ _ _ hf₁.flip |>.flip, List.forall₂_drop_append _ _ _ hf₁.flip
      |>.flip, (List.take_append_drop _ _).symm⟩
  cases hf₃ with
  | @cons _ w₁ _ _ hitem₁ hnil =>
  cases hnil
  have hs₂ := List.pairwise_append.1 hs.2
  obtain rfl : z₁ = zt := by
    rcases List.mem_cons.1 hzts with e | e
    · exact absurd e hlt.ne'
    · rcases List.mem_append.1 e with e | e
      · exact absurd (hs₂.2.2 zt e z₁ List.mem_cons_self)
          (not_lt.2 (hzsI _ (by simp)).2)
      · exact (List.mem_singleton.1 e).symm
  have hmid : ∀ z ∈ zs₂, z₀ < z ∧ z < z₁ := fun z hz =>
    ⟨hs.1 z (by simp [hz]), hs₂.2.2 z hz z₁ List.mem_cons_self⟩
  -- regular levels next to the extrema
  obtain ⟨lo, hi, hblo, hlh, hht, hbetween⟩ : ∃ lo hi, z₀ < lo ∧ lo < hi ∧ hi < z₁ ∧
      ∀ z ∈ zs₂, lo < z ∧ z < hi := by
    cases zs₂ with
    | nil => exact ⟨(2 * z₀ + z₁) / 3, (z₀ + 2 * z₁) / 3, by linarith, by linarith, by linarith,
        by simp⟩
    | cons a rest =>
      obtain ⟨M, hM, hmax⟩ := (a :: rest).toFinset.exists_max_image id ⟨a, by simp⟩
      have ha : ∀ z ∈ (a :: rest), a ≤ z := fun z hz => by
        rcases List.mem_cons.1 hz with e | e
        · exact e.ge
        · exact ((List.pairwise_cons.1 hs₂.1).1 z e).le
      have hM' : M ∈ a :: rest := List.mem_toFinset.1 hM
      have h1 := (hmid a List.mem_cons_self).1
      have h2 := (hmid M hM').2
      have h3 := ha M hM'
      refine ⟨(z₀ + a) / 2, (M + z₁) / 2, by linarith, by linarith, by linarith, fun z hz => ?_⟩
      have h4 := ha z hz
      have h5 : z ≤ M := hmax z (List.mem_toFinset.2 hz)
      constructor <;> linarith
  have hreg : ∀ z ∈ Icc 0 S.height, z ≠ z₀ → z ∉ zs₂ → z ≠ z₁ →
      ∃ l, S.IsLevelWord 0 S.width z l := fun z hz h1 h2 h3 =>
    (ho z hz (by simp [h1, h2, h3])).1
  have hbl : ∀ z ∈ Icc 0 lo, z ≠ z₀ → ∃ l, S.IsLevelWord 0 S.width z l := fun z hz h1 =>
    hreg z ⟨hz.1, hz.2.trans (by linarith)⟩ h1 (fun h => (hbetween z h).1.not_ge hz.2)
      (by rintro rfl; linarith [hz.2])
  have hth : ∀ z ∈ Icc hi S.height, z ≠ z₁ → ∃ l, S.IsLevelWord 0 S.width z l := fun z hz h1 =>
    hreg z ⟨le_trans (by linarith) hz.1, hz.2⟩ (by rintro rfl; linarith [hz.1])
      (fun h => (hbetween z h).2.not_ge hz.1) h1
  have hmidreg : ∀ z ∈ Icc lo hi, z ∉ zs₂ → ∃ l, S.IsLevelWord 0 S.width z l := fun z hz hn =>
    hreg z ⟨le_trans (by linarith) hz.1, hz.2.trans (by linarith)⟩
      (by rintro rfl; linarith [hz.1]) hn (by rintro rfl; linarith [hz.2])
  obtain ⟨l, hl⟩ := hbl lo ⟨by linarith, le_rfl⟩ hblo.ne'
  obtain ⟨l', hl'⟩ := hth hi ⟨le_rfl, by linarith⟩ hht.ne
  obtain ⟨s₀, hlay₀, rfl⟩ := isItemAt_nil_iff.1 hitem₀
  obtain ⟨s₁, hlay₁, rfl⟩ := isItemAt_nil_iff.1 hitem₁
  obtain ⟨hsrc₀, htgt₀⟩ : [] = s₀.src ∧ s₀.tgt = l :=
    (isWordIn_singleton hb0 hblo hlay₀ hbl).isPath (by linarith)
      le_rfl (by linarith)
      (isLevelWord_nil fun c σ e => by linarith [(hall c σ).1]) hl
  obtain ⟨hsrc₁, htgt₁⟩ : l' = s₁.src ∧ s₁.tgt = [] :=
    (isWordIn_singleton hht ht1 hlay₁ hth).isPath (by linarith)
      (by linarith) le_rfl hl'
      (isLevelWord_nil fun c σ e => by linarith [(hall c σ).2])
  obtain ⟨τ, A, B, hτ, hτz, hA, el⟩ := hS.exists_state (z := lo)
    ⟨hzb ▸ hblo, hzt ▸ (hlh.trans hht)⟩ hl
  obtain ⟨τ', A', B', hτ', hτz', hA', el'⟩ := hS.exists_state (z := hi)
    ⟨hzb ▸ (hblo.trans hlh), hzt ▸ hht⟩ hl'
  obtain ⟨W, eW, hLW⟩ := hS.exists_isLineWord zs₂ ws₂ lo hi hs₂.1 hbetween hf₂ hmidreg hlh
    (hzb ▸ hblo) (hzt ▸ hht) hl hl' hτ hτ' hτz hτz' hA hA' el el'
  -- the two extrema
  obtain ⟨L₀, g₀, R₀⟩ := s₀
  obtain ⟨L₁, g₁, R₁⟩ := s₁
  simp only [Slab.src, Slab.tgt] at hsrc₀ htgt₀ hsrc₁ htgt₁
  obtain ⟨rfl, h₀, rfl⟩ : L₀ = [] ∧ g₀.dom = [] ∧ R₀ = [] := by
    simpa [List.append_eq_nil_iff] using hsrc₀.symm
  obtain ⟨rfl, h₁, rfl⟩ : L₁ = [] ∧ g₁.cod = [] ∧ R₁ = [] := by
    simpa [List.append_eq_nil_iff] using htgt₁
  cases g₀ with
  | box g => simp [Gen.dom, RibbonCat.sig] at h₀
  | cap b => simp [Gen.dom] at h₀
  | cup b =>
    cases g₁ with
    | box g => simp [Gen.cod, RibbonCat.sig] at h₁
    | cup c => simp [Gen.cod] at h₁
    | cap c =>
      rw [el] at htgt₀
      rw [el'] at hsrc₁
      simp only [Gen.cod, Gen.dom, List.nil_append, List.append_nil] at htgt₀ hsrc₁
      obtain ⟨rfl, rfl⟩ : A = [] ∧ B = [] := by
        have := congrArg List.length htgt₀
        simp at this
        exact ⟨List.length_eq_zero_iff.1 (by omega), List.length_eq_zero_iff.1 (by omega)⟩
      obtain ⟨rfl, rfl⟩ : A' = [] ∧ B' = [] := by
        have := congrArg List.length hsrc₁
        simp at this
        exact ⟨List.length_eq_zero_iff.1 (by omega), List.length_eq_zero_iff.1 (by omega)⟩
      simp only [List.nil_append, List.cons.injEq, and_true] at htgt₀ hsrc₁
      obtain rfl : b = false := htgt₀.1
      obtain rfl : c = true := hsrc₁.2.symm
      exact ⟨W, by simp [eW], hLW⟩

end SkeinStructure.LoopExpansion.IsLineCurve
