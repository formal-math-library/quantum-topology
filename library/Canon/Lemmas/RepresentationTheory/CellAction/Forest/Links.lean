import Canon.Lemmas.RepresentationTheory.CellAction.Forest.Steps
import Canon.Lemmas.RepresentationTheory.CellAction.Links

/-!
# The links of the cells of a forest

The targets of a vertex at another letter are the vertices of that letter one step from it. The
transport to a vertex above takes the second coordinate; to one below, along a simple edge or
between levels, it takes the combination that survives there.
-/

open MvPolynomial

namespace CellAction

namespace Vertex

variable {k S : Type} [Field k] [NeZero (2 : k)] [Fintype S] [DecidableEq S]
  {Ω : Weights k S} {len : S → S → ℕ}

/-- The vertices of a letter one step from a vertex. -/
def neighbours (v : Vertex Ω len) (t : S) : Set (Vertex Ω len) :=
  {w | w.letter = t ∧ (IsStep v w ∨ IsStep w v)}

omit [NeZero (2 : k)] [Fintype S] [DecidableEq S] in
theorem finite_neighbours (v : Vertex Ω len) (t : S) : (neighbours v t).Finite := by
  classical
  let levels : Set (Base S × List S) := match v.base with
    | .level s o n => {(.level o s (n + 1), []), (.level o s (n - 1), [])}
    | .root _ => ∅
  have hlev : levels.Finite := by
    simp only [levels]
    split <;> simp
  refine ((hlev.insert (v.base, t :: v.path)).insert (v.base, v.path.tail)).preimage
    (f := fun w : Vertex Ω len => (w.base, w.path)) (fun a _ b _ h => ?_) |>.subset ?_
  · exact Vertex.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
  rintro w ⟨hw, h | h⟩
  · rcases h with ⟨hb, c, hp⟩ | ⟨s, o, n, h1, h2, h3, h4⟩
    · have : c = t := by rw [← hw, letter, hp]; rfl
      simp [hb, hp, this]
    · simp [levels, h1, h2, h3, h4]
  · rcases h with ⟨hb, c, hp⟩ | ⟨s, o, n, h1, h2, h3, h4⟩
    · simp [hb, hp]
    · simp [levels, h1, h2, h3, h4]

/-- The targets of a vertex at a letter. -/
noncomputable def targets (v : Vertex Ω len) (t : S) : Finset (Vertex Ω len) :=
  (finite_neighbours v t).toFinset

variable {v w w' : Vertex Ω len} {t : S}

omit [NeZero (2 : k)] [Fintype S] [DecidableEq S] in
theorem mem_targets : w ∈ targets v t ↔ w.letter = t ∧ (IsStep v w ∨ IsStep w v) :=
  (finite_neighbours v t).mem_toFinset

omit [NeZero (2 : k)] [Fintype S] [DecidableEq S] in
theorem mem_targets_comm (h : w ∈ targets v t) : v ∈ targets w v.letter :=
  mem_targets.2 ⟨rfl, (mem_targets.1 h).2.symm⟩

theorem letter_ne_of_mem_targets (h : w ∈ targets v t) : v.letter ≠ t := by
  obtain ⟨rfl, hs⟩ := mem_targets.1 h
  rcases hs with hs | hs
  exacts [hs.letter_ne, hs.letter_ne.symm]

omit [NeZero (2 : k)] [Fintype S] [DecidableEq S] in
/-- A simple step up and a step down never share their letter. -/
theorem not_tailStep_of_step (h : IsTailStep v w) (h' : IsStep w' v) :
    w.letter ≠ w'.letter := by
  intro e
  refine h.not_mem.1 ?_
  rw [e]
  rcases h' with ⟨hb, c, hp⟩ | hl
  · rw [supp, hp, List.cons_append, letter, ← hb]
    exact List.mem_cons_of_mem _ (v.base.last_mem _)
  · obtain ⟨s, o, n, h1, h2, h3, h4⟩ := hl
    rw [supp, h4, h3]
    simp [letter, h1, h2, Base.last, Base.top, Base.letters]

/-- A simple step up and a level step up never share their letter. -/
theorem not_tailStep_of_levelStep (h : IsTailStep v w) (h' : IsLevelStep v w') :
    w.letter ≠ w'.letter := by
  intro e
  refine h.not_mem.1 ?_
  rw [e]
  obtain ⟨s, o, p, -, -, hw', hvp, -, hvb, -⟩ := h'.exists_data
  rw [supp, hvp, hvb, hw']
  simp [Base.letters]

omit [NeZero (2 : k)] [Fintype S] [DecidableEq S] in
theorem IsTailStep.eq (h : IsTailStep v w) (h' : IsTailStep v w') (he : w.letter = w'.letter) :
    w = w' := by
  obtain ⟨hb, c, hp⟩ := h
  obtain ⟨hb', c', hp'⟩ := h'
  refine Vertex.ext (hb.trans hb'.symm) ?_
  have : c = c' := by simpa [letter, hp, hp', Base.last] using he
  rw [hp, hp', this]

omit [NeZero (2 : k)] [Fintype S] [DecidableEq S] in
theorem IsTailStep.eq_below (h : IsTailStep w v) (h' : IsTailStep w' v) : w = w' := by
  obtain ⟨hb, c, hp⟩ := h
  obtain ⟨hb', c', hp'⟩ := h'
  exact Vertex.ext (hb.symm.trans hb') (List.cons.inj (hp.symm.trans hp')).2

omit [NeZero (2 : k)] [Fintype S] [DecidableEq S] in
theorem IsLevelStep.eq (h : IsLevelStep v w) (h' : IsLevelStep v w') : w = w' := by
  obtain ⟨s, o, n, h1, h2, h3, h4⟩ := h
  obtain ⟨s', o', n', h1', h2', h3', h4'⟩ := h'
  obtain ⟨rfl, rfl, rfl⟩ := Base.level.inj (h1.symm.trans h1')
  exact Vertex.ext (h3.trans h3'.symm) (h4.trans h4'.symm)

omit [NeZero (2 : k)] [Fintype S] [DecidableEq S] in
theorem IsLevelStep.eq_below (h : IsLevelStep w v) (h' : IsLevelStep w' v) : w = w' := by
  obtain ⟨s, o, n, h1, h2, h3, h4⟩ := h
  obtain ⟨s', o', n', h1', h2', h3', h4'⟩ := h'
  obtain ⟨rfl, rfl, hn⟩ := Base.level.inj (h3.symm.trans h3')
  obtain rfl : n = n' := by omega
  exact Vertex.ext (h1.trans h1'.symm) (h2.trans h2'.symm)

/-- Two targets at one letter are the two levels next to a level. -/
theorem eq_or_levels (h : w ∈ targets v t) (h' : w' ∈ targets v t) :
    w = w' ∨ (IsLevelStep v w ∧ IsLevelStep w' v) ∨ (IsLevelStep v w' ∧ IsLevelStep w v) := by
  obtain ⟨hw, h⟩ := mem_targets.1 h
  obtain ⟨hw', h'⟩ := mem_targets.1 h'
  have he : w.letter = w'.letter := hw.trans hw'.symm
  rcases h with (h | h) | h
  · rcases h' with (h' | h') | h'
    · exact Or.inl (h.eq h' he)
    · exact absurd he (not_tailStep_of_levelStep h h')
    · exact absurd he (not_tailStep_of_step h h')
  · rcases h' with (h' | h') | (h' | h')
    · exact absurd he.symm (not_tailStep_of_levelStep h' h)
    · exact Or.inl (h.eq h')
    · obtain ⟨_, _, _, -, -, -, hp, -⟩ := h.exists_data
      obtain ⟨-, c, hc⟩ := h'
      simp [hp] at hc
    · exact Or.inr (Or.inl ⟨h, h'⟩)
  · rcases h' with (h' | h') | h'
    · exact absurd he.symm (not_tailStep_of_step h' h)
    · rcases h with h | h
      · obtain ⟨_, _, _, -, -, -, hp, -⟩ := h'.exists_data
        obtain ⟨-, c, hc⟩ := h
        simp [hp] at hc
      · exact Or.inr (Or.inr ⟨h', h⟩)
    · rcases h with h | h <;> rcases h' with h' | h'
      · exact Or.inl (h.eq_below h')
      · obtain ⟨_, _, _, -, -, hp⟩ := id h'
        obtain ⟨-, c, hc⟩ := h
        obtain ⟨_, _, _, -, -, -, -, hvp, -⟩ := h'.exists_data
        simp [hvp] at hc
      · obtain ⟨_, _, _, -, -, -, -, hvp, -⟩ := h.exists_data
        obtain ⟨-, c, hc⟩ := h'
        simp [hvp] at hc
      · exact Or.inl (h.eq_below h')

/-! ### Coefficients -/

/-- The coefficient of the second coordinate in the transport one step down. -/
noncomputable def sndDown (v : Vertex Ω len) : MvPolynomial S k :=
  match v.base, v.path with
  | β, c :: l => 2 * X c - Ω.nbrSum (β.last l)
  | .level s o n, [] => C (pairSeq (Ω.edgeConst s o) n).1 * Ω.nbrSum o
  | .root _, [] => 0

/-- The coefficient of the first coordinate in the transport one step down. -/
noncomputable def fstDown (v : Vertex Ω len) : k :=
  match v.base, v.path with
  | _, _ :: _ => -1
  | .level s o n, [] => (pairSeq (Ω.edgeConst s o) n).2
  | .root _, [] => 0

open Classical in
/-- The coefficient of the second coordinate in the transport. -/
noncomputable def sndCoeff (v w : Vertex Ω len) : MvPolynomial S k :=
  if IsStep v w then 1 else sndDown v

open Classical in
/-- The coefficient of the first coordinate in the transport. -/
noncomputable def fstCoeff (v w : Vertex Ω len) : MvPolynomial S k :=
  if IsStep v w then 0 else C (fstDown v)

open Classical in
/-- The first coordinate of the section. -/
noncomputable def invFst (v w : Vertex Ω len) : MvPolynomial S k :=
  if IsStep v w then -(C (stepWeight v w) * Ω.nbrSum w.letter) else C (fstDown v)⁻¹

open Classical in
/-- The second coordinate of the section. -/
noncomputable def invSnd (v w : Vertex Ω len) : MvPolynomial S k :=
  if IsStep v w then 1 else 0

omit [NeZero (2 : k)] in
theorem coeff_of_isStep (h : IsStep v w) :
    sndCoeff v w = 1 ∧ fstCoeff v w = 0 ∧
      invFst v w = -(C (stepWeight v w) * Ω.nbrSum w.letter) ∧ invSnd v w = 1 := by
  simp [sndCoeff, fstCoeff, invFst, invSnd, h]

theorem coeff_of_isStep_below (h : IsStep w v) :
    sndCoeff v w = sndDown v ∧ fstCoeff v w = C (fstDown v) ∧
      invFst v w = C (fstDown v)⁻¹ ∧ invSnd v w = 0 := by
  simp [sndCoeff, fstCoeff, invFst, invSnd, h.asymm]

omit [NeZero (2 : k)] in
theorem IsTailStep.down_eq (h : IsTailStep w v) :
    sndDown v = 2 * X v.letter - Ω.nbrSum w.letter ∧ fstDown v = -1 := by
  obtain ⟨hb, c, hp⟩ := h
  simp only [sndDown, fstDown, letter, hp, hb]
  cases w.base <;> simp [Base.last, Base.top]

/-- The data of a step down between levels. -/
theorem IsLevelStep.exists_data_below (h : IsLevelStep w v) :
    ∃ s o p, Ω.IsMultiple s o ∧ v.letter = s ∧ w.letter = o ∧
      v.ideal = Ω.levelIdeal s o (p + 2) ∧ w.ideal = Ω.levelIdeal o s (p + 1) ∧
      p + 2 < len s o ∧ v.base = .level s o (p + 2) ∧ v.path = [] ∧
      sndDown v = C (pairSeq (Ω.edgeConst s o) (p + 2)).1 * Ω.nbrSum o ∧
      fstDown v = (pairSeq (Ω.edgeConst s o) (p + 2)).2 := by
  obtain ⟨o, s, p, hm, hwl, hvl, hwp, hvp, hwb, hwi, hvi, hp⟩ := h.exists_data
  obtain ⟨a, b, n, h1, -, h3, -⟩ := id h
  obtain ⟨rfl, rfl, rfl⟩ := Base.level.inj (hwb.symm.trans h1)
  exact ⟨s, o, p, hm.symm, hvl, hwl, hvi, hwi, hp, h3, hvp, by simp [sndDown, h3, hvp],
    by simp [fstDown, h3, hvp]⟩

theorem fstDown_ne_zero (hfor : Ω.IsForest len) (h : IsStep w v) : fstDown v ≠ 0 := by
  rcases h with h | h
  · rw [h.down_eq.2]; exact neg_ne_zero.2 one_ne_zero
  · obtain ⟨s, o, p, hm, -, -, -, -, hp, -, -, -, hf⟩ := h.exists_data_below
    rw [hf]; exact hfor.pairSeq_ne_zero hm _ (by omega) hp

/-! ### Transport -/

variable {M N : Type} [AddCommGroup M] [Module (MvPolynomial S k) M] [AddCommGroup N]
  [Module (MvPolynomial S k) N] {u : M →+ N} {x y : M}

theorem isSolution_transport (hw : w ∈ targets v t) (h : Ω.IsTwist t u)
    (hfor : Ω.IsForest len) (he : (cells Ω len).IsSolution v (u x + Ω.root t • u y)) :
    (cells Ω len).IsSolution w (sndCoeff v w • y + fstCoeff v w • x) := by
  obtain ⟨rfl, hs⟩ := mem_targets.1 hw
  rcases hs with hs | hs
  · rw [(coeff_of_isStep hs).1, (coeff_of_isStep hs).2.1, one_smul, zero_smul, add_zero]
    rcases hs with hs | hs
    · refine Cells.isSolution_snd_of_parts h (fun f hf => ?_) he
      change f ∈ w.ideal at hf
      rw [hs.ideal_eq] at hf
      exact hf
    · obtain ⟨s, o, p, hm, -, hwl, -, -, -, hvi, hwi, -⟩ := hs.exists_data
      rw [hwl] at h he
      exact Cells.isSolution_above hm.1 hvi hwi h he
  · rw [(coeff_of_isStep_below hs).1, (coeff_of_isStep_below hs).2.1]
    rcases hs with hs | hs
    · rw [hs.down_eq.1, hs.down_eq.2, map_neg, map_one, neg_smul, one_smul, ← sub_eq_add_neg]
      exact (hs.isLeafStep hfor).isSolution_back h he
    · obtain ⟨s, o, p, hm, -, hwl, hvi, hwi, -, -, -, hsd, hfd⟩ := hs.exists_data_below
      rw [hwl] at h he
      rw [hsd, hfd]
      exact Cells.isSolution_below hm.1 hvi hwi h he

theorem negligible_below_level_zero {s o : S} (hm : Ω.IsMultiple s o)
    (hvi : v.ideal = Ω.levelIdeal s o 1) (h : Ω.IsTwist o u)
    (he : (cells Ω len).IsSolution v (u x + Ω.root o • u y)) :
    (C (pairSeq (Ω.edgeConst s o) 1).1 * Ω.nbrSum o) • y +
      (C (pairSeq (Ω.edgeConst s o) 1).2 : MvPolynomial S k) • x = 0 := by
  simpa using (Cells.smul_pow_nbrSum (p := 0) hm.1 hvi h he).1

/-- The coefficient at a level of the map of a twist at its partner has only the term of the
level above. -/
theorem cellLin_below_eq_zero (hfor : Ω.IsForest len) {s o : S} {p : ℕ} (hm : Ω.IsMultiple s o)
    (hvb : v.base = .level s o (p + 1)) (hvp : v.path = []) (hp : p + 1 < len s o)
    (h : Ω.IsTwist o u) (he : (cells Ω len).IsSolution v (u x + Ω.root o • u y))
    (hn : ∀ q, p = q + 1 → ∀ w', IsLevelStep w' v → (cells Ω len).Negligible w'
      ((C (pairSeq (Ω.edgeConst s o) (p + 1)).1 * Ω.nbrSum o) • y +
        (C (pairSeq (Ω.edgeConst s o) (p + 1)).2 : MvPolynomial S k) • x))
    (g : M →+ (cells Ω len).CellRing v) (hg : Ω.IsInvLinear o g) :
    (cells Ω len).cellLin v (g ((C (pairSeq (Ω.edgeConst s o) (p + 1)).1 * Ω.nbrSum o) • y +
      (C (pairSeq (Ω.edgeConst s o) (p + 1)).2 : MvPolynomial S k) • x)) = 0 := by
  have hvl : v.letter = s := by simp [letter, hvb, hvp, Base.last, Base.top]
  have hvi : v.ideal = Ω.levelIdeal s o (p + 1) := by
    simp [ideal, hvb, hvp, Weights.pathIdeal, Weights.baseIdeal]
  rcases p with _ | q
  · rw [negligible_below_level_zero hm hvi h he, map_zero, map_zero]
  let w' : Vertex Ω len :=
    ⟨.level o s (q + 1), [], ⟨hm.symm, by omega, by rw [hfor.len_comm hm]; omega⟩, trivial⟩
  have hw' : IsLevelStep w' v := ⟨o, s, q + 1, rfl, rfl, hvb, hvp⟩
  refine Cells.cellLin_of_negligible_below (w := w') hm.1 hvi rfl hvl ?_ ?_
    (hfor.pairSeq_ne_zero hm _ (by omega) hp) (Cells.smul_pow_nbrSum hm.1 hvi h he).1
    (hn q rfl w' hw') g hg
  · simp [cells, letter, w', Base.last, Base.top]
  · simp [cells, ideal, w', Weights.pathIdeal, Weights.baseIdeal]

theorem negligible_transport (hfor : Ω.IsForest len) (hw : w ∈ targets v t) (h : Ω.IsTwist t u)
    (he : (cells Ω len).IsSolution v (u x + Ω.root t • u y))
    (hn : (cells Ω len).Negligible v (u x + Ω.root t • u y)) :
    (cells Ω len).Negligible w (sndCoeff v w • y + fstCoeff v w • x) := by
  obtain ⟨rfl, hs⟩ := mem_targets.1 hw
  rcases hs with hs | hs
  · rw [(coeff_of_isStep hs).1, (coeff_of_isStep hs).2.1, one_smul, zero_smul, add_zero]
    refine Cells.negligible_of_cellConst hs.le fun g hg => ?_
    rcases hs with hs' | hs'
    · exact (mul_eq_zero.1 ((Cells.negligible_iff_of_X_mem hs'.not_mem.2.1.symm h
        (v.X_mem_ideal hs'.not_mem.1) he).1 hn g hg)).resolve_left
        (IsStep.entry_ne (Or.inl hs'))
    · obtain ⟨s, o, p, hm, hvl, hwl, hvp, -, hvb, hvi, -, hp⟩ := hs'.exists_data
      rw [hfor.len_comm hm] at hp
      change Ω.IsInvLinear w.letter g at hg
      rw [hwl] at h he hn hg
      have h2 := Cells.cellLin_level (x := x) (y := y) (p := p) hm.1 hvl g hg
      rw [(Cells.negligible_twist_iff h).1 hn g hg, mul_zero,
        cellLin_below_eq_zero hfor hm hvb hvp (by omega) h he (fun q hq w' hw' => ?_) g hg,
        zero_add] at h2
      · exact (mul_eq_zero.1 h2.symm).resolve_left
          (mul_ne_zero hm.1.entry_ne (hfor.pairSeq_ne_zero hm _ (by omega) (by omega)))
      subst hq
      obtain ⟨s', o', q', -, -, hwl', -, hwi', -, hvb', -⟩ := hw'.exists_data_below
      obtain ⟨rfl, rfl, hqq⟩ := Base.level.inj (hvb.symm.trans hvb')
      obtain rfl : q = q' := by omega
      exact Cells.negligible_below hm.1 hvi hvl hwl' hwi'
        (hfor.pairSeq_ne_zero hm _ (by omega) (by omega)) h hn
  · rw [(coeff_of_isStep_below hs).1, (coeff_of_isStep_below hs).2.1]
    rcases hs with hs | hs
    · rw [hs.down_eq.1, hs.down_eq.2, map_neg, map_one, neg_smul, one_smul, ← sub_eq_add_neg]
      exact ((hs.isLeafStep hfor).negligible_iff h he).1 hn
    · obtain ⟨s, o, p, hm, hvl, hwl, hvi, hwi, hp, -, -, hsd, hfd⟩ := hs.exists_data_below
      rw [hwl] at h he hn
      rw [hsd, hfd]
      exact Cells.negligible_below hm.1 hvi hvl hwl hwi
        (hfor.pairSeq_ne_zero hm _ (by omega) (by omega)) h hn

theorem negligible_of_transport (hfor : Ω.IsForest len) (hne : v.letter ≠ t) (h : Ω.IsTwist t u)
    (he : (cells Ω len).IsSolution v (u x + Ω.root t • u y))
    (hn : ∀ w ∈ targets v t, (cells Ω len).Negligible w (sndCoeff v w • y + fstCoeff v w • x)) :
    (cells Ω len).Negligible v (u x + Ω.root t • u y) := by
  by_cases ht : t ∈ v.supp
  swap
  · refine (Cells.negligible_iff_of_X_mem hne h (v.X_mem_ideal ht) he).2 fun g hg => ?_
    change Ω.entry v.letter t * _ = 0
    by_cases h0 : Ω.entry v.letter t = 0
    · rw [h0, zero_mul]
    let w := v.extend t (isSimple_of_not_mem hfor ht h0) ht
    have hs : IsTailStep v w := ⟨rfl, t, rfl⟩
    have hy := hn w (mem_targets.2 ⟨rfl, Or.inl (Or.inl hs)⟩)
    rw [(coeff_of_isStep (Or.inl hs)).1, (coeff_of_isStep (Or.inl hs)).2.1, one_smul, zero_smul,
      add_zero] at hy
    rw [hs.isNext.cellConst_eq_zero hy g hg, mul_zero]
  cases hp : v.path with
  | cons c l =>
    have hc : v.letter = c := by simp [letter, hp, Base.last]
    by_cases htp : t = v.base.last l
    · have hpath : Ω.IsPathFrom v.base (c :: l) := hp ▸ v.isPath
      let w : Vertex Ω len := ⟨v.base, l, v.isBase, hpath.2.2⟩
      have hs : IsTailStep w v := ⟨rfl, c, hp⟩
      have hw : w.letter = t := htp.symm
      subst hw
      have hz := hn w (mem_targets.2 ⟨rfl, Or.inr (Or.inl hs)⟩)
      rw [(coeff_of_isStep_below (Or.inl hs)).1, (coeff_of_isStep_below (Or.inl hs)).2.1,
        hs.down_eq.1, hs.down_eq.2, map_neg, map_one, neg_smul, one_smul, ← sub_eq_add_neg] at hz
      exact ((hs.isLeafStep hfor).negligible_iff h he).2 hz
    · exact negligible_of_mem_supp hfor hp ht (fun e => hne (hc.trans e.symm)) htp h he
  | nil =>
    have hl : v.letter = v.base.top := by simp [letter, hp, Base.last]
    rw [supp, hp, List.nil_append] at ht
    cases hb : v.base with
    | root r =>
      rw [hb] at ht hl
      exact absurd (hl.trans (List.mem_singleton.1 ht).symm) hne
    | level s o n =>
      rw [hb] at ht hl
      rcases List.mem_cons.1 ht with rfl | ht
      · exact absurd hl hne
      obtain rfl := List.mem_singleton.1 ht
      have hβ := hb ▸ v.isBase
      obtain ⟨hm, hn1, hn2⟩ := hβ
      obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
      have hvi : v.ideal = Ω.levelIdeal s t (p + 1) := by
        simp [ideal, hb, hp, Weights.pathIdeal, Weights.baseIdeal]
      rw [Cells.negligible_twist_iff h]
      intro g hg
      have h2 := Cells.cellLin_level (x := x) (y := y) (p := p) hm.1 hl g hg
      rw [cellLin_below_eq_zero hfor hm hb hp hn2 h he (fun q hq w' hw' => ?_) g hg,
        zero_add] at h2
      · have hbne := hfor.pairSeq_ne_zero hm (p + 1) hn1 hn2
        refine (mul_eq_zero.1 (h2.trans ?_)).resolve_left hbne
        by_cases hup : p + 2 < len s t
        · let w : Vertex Ω len := ⟨.level t s (p + 2), [],
            ⟨hm.symm, by omega, by rw [hfor.len_comm hm]; omega⟩, trivial⟩
          have hs : IsLevelStep v w := ⟨s, t, p + 1, hb, hp, rfl, rfl⟩
          have hwl : w.letter = t := rfl
          have hy := hn w (mem_targets.2 ⟨hwl, Or.inl (Or.inr hs)⟩)
          rw [(coeff_of_isStep (Or.inr hs)).1, (coeff_of_isStep (Or.inr hs)).2.1, one_smul,
            zero_smul, add_zero] at hy
          rw [(IsStep.isNext hfor (Or.inr hs)).cellConst_eq_zero hy g hg, mul_zero]
        · rw [show p + 2 = len s t by omega, hfor.pairSeq_len hm, mul_zero, zero_mul]
      · obtain ⟨s', o', q', -, -, hwl', -, -, -, hvb', -, hsd, hfd⟩ := hw'.exists_data_below
        obtain ⟨rfl, rfl, hqq⟩ := Base.level.inj (hb.symm.trans hvb')
        obtain rfl : p = q' + 1 := by omega
        have hz := hn w' (mem_targets.2 ⟨hwl', Or.inr (Or.inr hw')⟩)
        rwa [(coeff_of_isStep_below (Or.inr hw')).1, (coeff_of_isStep_below (Or.inr hw')).2.1,
          hsd, hfd] at hz

theorem isSolution_inv (hfor : Ω.IsForest len) (hw : w ∈ targets v t) (h : Ω.IsTwist t u) {m : M}
    (hm : (cells Ω len).IsSolution w m) :
    (cells Ω len).IsSolution v (u (invFst v w • m) + Ω.root t • u (invSnd v w • m)) := by
  obtain ⟨rfl, hs⟩ := mem_targets.1 hw
  rcases hs with hs | hs
  · rw [(coeff_of_isStep hs).2.2.1, (coeff_of_isStep hs).2.2.2]
    exact (hs.isNext hfor).isSolution_inv h hm
  · rw [(coeff_of_isStep_below hs).2.2.1, (coeff_of_isStep_below hs).2.2.2, zero_smul, map_zero,
      smul_zero, add_zero, h.invLinear _ (Ω.refl_C _ _)]
    refine Cells.IsSolution.smul (fun f hf => ?_) _
    exact (Cells.isSolution_u h hm) f (hs.le hf)

theorem coeff_inv (hfor : Ω.IsForest len) (hw : w ∈ targets v t) :
    sndCoeff v w * invSnd v w + fstCoeff v w * invFst v w = 1 := by
  rcases (mem_targets.1 hw).2 with hs | hs
  · obtain ⟨h1, h2, h3, h4⟩ := coeff_of_isStep hs
    rw [h1, h2, h4]; ring
  · obtain ⟨h1, h2, h3, h4⟩ := coeff_of_isStep_below hs
    rw [h2, h3, h4, mul_zero, zero_add, ← map_mul, mul_inv_cancel₀ (fstDown_ne_zero hfor hs),
      map_one]

theorem coeff_inv_of_ne (hfor : Ω.IsForest len) (hw : w ∈ targets v t) (hw' : w' ∈ targets v t)
    (hne : w ≠ w') : sndCoeff v w' * invSnd v w + fstCoeff v w' * invFst v w = 0 := by
  rcases (eq_or_levels hw hw').resolve_left hne with ⟨hs, hs'⟩ | ⟨hs', hs⟩
  · obtain ⟨-, -, h3, h4⟩ := coeff_of_isStep (Or.inr hs : IsStep v w)
    obtain ⟨h1, h2, -, -⟩ := coeff_of_isStep_below (Or.inr hs' : IsStep w' v)
    obtain ⟨s, o, p, hm, -, -, -, -, hp, hvb, hvp, hsd, hfd⟩ := hs'.exists_data_below
    obtain ⟨s', o', p', -, -, hwl, -, hwp, hvb', -⟩ := hs.exists_data
    obtain ⟨rfl, rfl, -⟩ := Base.level.inj (hvb.symm.trans hvb')
    have hr : stepWeight v w = (pairSeq (Ω.edgeConst s o) (p + 2)).1 /
        (pairSeq (Ω.edgeConst s o) (p + 2)).2 := by simp [stepWeight, hvb, hwp]
    have hb := hfor.pairSeq_ne_zero hm (p + 2) (by omega) hp
    rw [h1, h2, h3, h4, hsd, hfd, hwl, hr, mul_one, mul_neg, ← mul_assoc, ← map_mul,
      mul_div_cancel₀ _ hb, add_neg_cancel]
  · obtain ⟨-, -, -, h4⟩ := coeff_of_isStep_below (Or.inr hs : IsStep w v)
    obtain ⟨-, h2, -, -⟩ := coeff_of_isStep (Or.inr hs' : IsStep v w')
    rw [h4, h2]; ring

omit [NeZero (2 : k)] in
theorem isHomogeneous_sndDown (v : Vertex Ω len) : (sndDown v).IsHomogeneous 1 := by
  rw [sndDown]
  split
  · refine IsHomogeneous.sub ?_ (Ω.isHomogeneous_nbrSum _)
    rw [← map_ofNat (C (σ := S) (R := k)) 2]
    exact (isHomogeneous_X k _).C_mul _
  · exact (Ω.isHomogeneous_nbrSum _).C_mul _
  · exact isHomogeneous_zero _ _ _

theorem coeff_mem (hw : w ∈ targets v t) {P : ℤ → AddSubgroup M}
    (hP : IsGradedFamily (k := k) (S := S) P) {a : ℤ} (hx : x ∈ P (a + 1)) (hy : y ∈ P (a - 1)) :
    sndCoeff v w • y + fstCoeff v w • x ∈
      P (a + (cells Ω len).depth v - (cells Ω len).depth w) := by
  rcases (mem_targets.1 hw).2 with hs | hs
  · rw [(coeff_of_isStep hs).1, (coeff_of_isStep hs).2.1, one_smul, zero_smul, add_zero,
      show a + (cells Ω len).depth v - (cells Ω len).depth w = a - 1 by
        rw [hs.height_add]; ring]
    exact hy
  · rw [(coeff_of_isStep_below hs).1, (coeff_of_isStep_below hs).2.1,
      show a + (cells Ω len).depth v - (cells Ω len).depth w = a + 1 by rw [hs.height_add]; ring]
    refine add_mem ?_ (by simpa using hP (isHomogeneous_C S (fstDown v)) hx)
    have := hP (isHomogeneous_sndDown v) hy
    rwa [show a - 1 + 2 * ((1 : ℕ) : ℤ) = a + 1 by push_cast; ring] at this

theorem inv_mem (hw : w ∈ targets v t) {P : ℤ → AddSubgroup M}
    (hP : IsGradedFamily (k := k) (S := S) P) {a : ℤ} {m : M}
    (hm : m ∈ P (a + (cells Ω len).depth v - (cells Ω len).depth w)) :
    invFst v w • m ∈ P (a + 1) ∧ invSnd v w • m ∈ P (a - 1) := by
  rcases (mem_targets.1 hw).2 with hs | hs
  · rw [show a + (cells Ω len).depth v - (cells Ω len).depth w = a - 1 by
      rw [hs.height_add]; ring] at hm
    obtain ⟨-, -, h3, h4⟩ := coeff_of_isStep hs
    rw [h3, h4, one_smul]
    refine ⟨?_, hm⟩
    have := hP ((Ω.isHomogeneous_nbrSum w.letter).C_mul (stepWeight v w)) hm
    rw [show a - 1 + 2 * ((1 : ℕ) : ℤ) = a + 1 by push_cast; ring] at this
    rw [neg_smul]
    exact neg_mem this
  · rw [show a + (cells Ω len).depth v - (cells Ω len).depth w = a + 1 by
      rw [hs.height_add]; ring] at hm
    obtain ⟨-, -, h3, h4⟩ := coeff_of_isStep_below hs
    rw [h3, h4, zero_smul]
    exact ⟨by simpa using hP (isHomogeneous_C S (fstDown v)⁻¹) hm, zero_mem _⟩

/-- The coordinates of a multiple of the image of an element in a twist. -/
theorem coord_smul_u (h : Ω.IsTwist t u) (r : MvPolynomial S k) (m : M) :
    h.fst (r • u m) = Ω.evenPart t r • m ∧ h.snd (r • u m) = Ω.oddPart t r • m := by
  have : r • u m = u (Ω.evenPart t r • m) + Ω.root t • u (Ω.oddPart t r • m) := by
    conv_lhs => rw [← Ω.evenPart_add_root_mul_oddPart t r]
    rw [h.invLinear _ (Ω.evenPart_invariant t r), h.invLinear _ (Ω.oddPart_invariant t r),
      add_smul, mul_smul]
  rw [this]
  exact h.coord_pair _ _

theorem back (hfor : Ω.IsForest len) (hw : w ∈ targets v t) : ∃ κ : k, κ ≠ 0 ∧
    ∀ v' ∈ targets w v.letter, ∀ {M N : Type} [AddCommGroup M] [Module (MvPolynomial S k) M]
      [AddCommGroup N] [Module (MvPolynomial S k) N] {u : M →+ N},
      ∀ h : Ω.IsTwist v.letter u, ∀ {m : M}, (cells Ω len).IsSolution v m →
        (cells Ω len).Negligible v' (sndCoeff w v' •
            h.snd ((sndCoeff v w + fstCoeff v w * Ω.root t) • u m) +
          fstCoeff w v' • h.fst ((sndCoeff v w + fstCoeff v w * Ω.root t) • u m) -
            (C (open Classical in if v' = v then κ else 0) : MvPolynomial S k) • m) := by
  classical
  obtain ⟨rfl, hs⟩ := mem_targets.1 hw
  have hv := mem_targets_comm hw
  rcases hs with hs | hs
  · -- back after a step up
    refine ⟨fstDown w, fstDown_ne_zero hfor hs, fun v' hv' M N _ _ _ _ u h m _ => ?_⟩
    obtain ⟨h1, h2, -, -⟩ := coeff_of_isStep hs
    obtain ⟨hf, hsn⟩ := h.coord_u m
    rw [h1, h2, zero_mul, add_zero, one_smul, hf, hsn, smul_zero, zero_add]
    by_cases e : v' = v
    · subst e
      rw [if_pos rfl, (coeff_of_isStep_below hs).2.1, sub_self]
      exact Cells.Negligible.zero
    · rcases (eq_or_levels hv' hv).resolve_left e with ⟨hs', -⟩ | ⟨hs', -⟩
      · rw [if_neg e, (coeff_of_isStep (Or.inr hs' : IsStep w v')).2.1, map_zero, sub_self]
        exact Cells.Negligible.zero
      · exact absurd (Or.inr hs') hs.asymm
  · -- back after a step down
    obtain ⟨h1, h2, -, -⟩ := coeff_of_isStep_below hs
    rcases hs with hs | hs
    · refine ⟨1, one_ne_zero, fun v' hv' M N _ _ _ _ u h m _ => ?_⟩
      have hv'v : v' = v := by
        rcases eq_or_levels hv' hv with e | ⟨-, h'⟩ | ⟨h', -⟩
        · exact e
        · exact absurd (Or.inr h') (IsStep.asymm (Or.inl hs))
        · obtain ⟨_, _, _, -, -, -, -, hp, -⟩ := h'.exists_data
          obtain ⟨-, c, hc⟩ := hs
          simp [hc] at hp
      subst hv'v
      rw [if_pos rfl, h1, h2, hs.down_eq.1, hs.down_eq.2, (coord_smul_u h _ m).1,
        (coord_smul_u h _ m).2, (coeff_of_isStep (Or.inl hs : IsStep w v')).1,
        (coeff_of_isStep (Or.inl hs : IsStep w v')).2.1, one_smul, zero_smul, add_zero, map_one,
        ← sub_smul]
      have hμ := Ω.parts_eq (t := v'.letter)
        (r := 2 * X v'.letter - Ω.nbrSum w.letter + C (-1 : k) * Ω.root w.letter)
        (a := Ω.nbrSum v'.letter - 2 * X w.letter) (b := 1)
        (by rw [Ω.root_eq w.letter, Ω.root_eq v'.letter, map_neg, map_one]; ring)
        (by simp only [map_sub, map_mul, map_ofNat, Ω.refl_nbrSum,
          Ω.refl_X_of_ne hs.not_mem.2.1.symm])
        (map_one _)
      rw [hμ.2, sub_self, zero_smul]
      exact Cells.Negligible.zero
    · obtain ⟨s, o, p, hm, hvl, hwl, -, -, hp, hvb, -, hsd, hfd⟩ := hs.exists_data_below
      set c := Ω.edgeConst s o
      set a := (pairSeq c (p + 2)).1
      set b := (pairSeq c (p + 2)).2
      set μ : MvPolynomial S k := C a * Ω.nbrSum o + C b * Ω.root o
      have hodd : Ω.oddPart s μ = C ((2 : k)⁻¹ * (Ω.entry s o * (b - a))) := by
        have hN : Ω.demazure s (Ω.nbrSum o) = C (-Ω.entry s o) := by
          rw [Weights.nbrSum, map_neg, map_sum, Finset.sum_eq_single s, map_neg]
          · rw [Ω.demazure_mul_of_invariant (Ω.refl_C s _), Ω.demazure_X_self, mul_one]
          · intro x _ hx
            rw [Ω.demazure_mul_of_invariant (Ω.refl_C s _), Ω.demazure_X_of_ne hx, mul_zero]
          · intro hsm; simp [hm.1.ne] at hsm
        have hR : Ω.demazure s (Ω.root o) = C (Ω.entry s o) := by
          rw [Ω.root_eq, map_sub, hN, show (2 : MvPolynomial S k) = C 2 from (map_ofNat C 2).symm,
            Ω.demazure_mul_of_invariant (Ω.refl_C s _), Ω.demazure_X_of_ne hm.1.ne.symm,
            mul_zero, map_neg, zero_sub, neg_neg]
        simp only [μ, Weights.oddPart, map_add, Ω.demazure_mul_of_invariant (Ω.refl_C s _), hN, hR]
        simp only [map_mul, map_sub, map_neg]
        ring
      have hne : (2 : k)⁻¹ * (Ω.entry s o * (b - a)) ≠ 0 := by
        rw [pairSeq_sub]
        exact mul_ne_zero (inv_ne_zero two_ne_zero) (mul_ne_zero hm.1.entry_ne
          (mul_ne_zero hm.1.one_add_edgeConst_ne_zero
            (hfor.pairSeq_ne_zero hm _ (by omega) (by omega))))
      refine ⟨_, hne, fun v' hv' M N _ _ _ _ u h m _ => ?_⟩
      rw [h1, h2, hsd, hfd, hwl, (coord_smul_u h _ m).1, (coord_smul_u h _ m).2, hvl]
      change (cells Ω len).Negligible v'
        (sndCoeff w v' • Ω.oddPart s μ • m + fstCoeff w v' • Ω.evenPart s μ • m - _)
      rw [hodd]
      by_cases e : v' = v
      · subst e
        rw [if_pos rfl, (coeff_of_isStep (Or.inr hs : IsStep w v')).1,
          (coeff_of_isStep (Or.inr hs : IsStep w v')).2.1, one_smul, zero_smul, add_zero, sub_self]
        exact Cells.Negligible.zero
      · rcases (eq_or_levels hv' hv).resolve_left e with ⟨-, hs'⟩ | ⟨-, hs'⟩
        · exact absurd (Or.inr hs') (IsStep.asymm (Or.inr hs))
        obtain ⟨s', o', p', -, -, hvl', -, -, -, hwb, -, hsd', hfd'⟩ := hs'.exists_data_below
        have hs1 : v'.letter = s := by
          rw [← hvl]; exact (mem_targets.1 hv').1
        obtain ⟨-, hwb'⟩ : True ∧ w.base = .level o s (p + 1) := by
          obtain ⟨o₁, s₁, n₁, h1', -, h3', -⟩ := id hs
          obtain ⟨e1, e2, hn⟩ := Base.level.inj (h3'.symm.trans hvb)
          exact ⟨trivial, by rw [h1', e1, e2, show n₁ = p + 1 by omega]⟩
        obtain ⟨e1, e2, -⟩ := Base.level.inj (hwb.symm.trans hwb')
        rw [e1, e2] at hsd' hfd'
        rw [if_neg e, map_zero, zero_smul, sub_zero, smul_smul, smul_smul, ← add_smul,
          (coeff_of_isStep_below (Or.inr hs' : IsStep v' w)).1,
          (coeff_of_isStep_below (Or.inr hs' : IsStep v' w)).2.1, hsd', hfd']
        have hεμ : constCoeff k (Ω.evenPart s μ) = 0 := by
          have h0 : constCoeff k μ = 0 := by
            simp [μ, constCoeff_mul, Ω.constCoeff_nbrSum, Ω.constCoeff_root]
          rw [← Ω.evenPart_add_root_mul_oddPart s μ, map_add, constCoeff_mul,
            Ω.constCoeff_root, zero_mul, add_zero] at h0
          exact h0
        refine Cells.negligible_smul ?_ ?_ m
        · rw [map_add, constCoeff_mul, constCoeff_mul, constCoeff_mul, hεμ,
            Ω.constCoeff_nbrSum]
          ring
        · change linCoeff k v'.letter _ = 0
          rw [hs1, map_add, linCoeff_mul, linCoeff_mul, linCoeff_mul, constCoeff_mul,
            Ω.linCoeff_nbrSum, if_pos rfl, linCoeff_C, linCoeff_C, linCoeff_C,
            Ω.constCoeff_nbrSum, Ω.linCoeff_eq_zero_of_invariant (Ω.evenPart_invariant s μ)]
          ring

/-- The links of the cells of a forest. -/
noncomputable def links (hfor : Ω.IsForest len) : Links (cells Ω len) where
  targets := targets
  π_eq h := (mem_targets.1 h).1
  symm h := mem_targets_comm h
  letter_ne h := letter_ne_of_mem_targets h
  sndCoeff := sndCoeff
  fstCoeff := fstCoeff
  invFst := invFst
  invSnd := invSnd
  isSolution_transport := fun hw => fun h => fun he => isSolution_transport hw h hfor he
  negligible_iff := fun hne => fun h => fun he =>
    ⟨fun hn _ hw => negligible_transport hfor hw h he hn,
      negligible_of_transport hfor hne h he⟩
  isSolution_inv := fun hw => fun h => fun hm => isSolution_inv hfor hw h hm
  coeff_inv hw := coeff_inv hfor hw
  coeff_inv_of_ne hw hw' hne := coeff_inv_of_ne hfor hw hw' hne
  coeff_mem := fun hw => fun hP => fun hx hy => coeff_mem hw hP hx hy
  inv_mem := fun hw => fun hP => fun hm => inv_mem hw hP hm
  back hw := back hfor hw

end Vertex

end CellAction
