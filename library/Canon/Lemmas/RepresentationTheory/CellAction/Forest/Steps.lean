import Canon.Lemmas.RepresentationTheory.CellAction.Dihedral
import Canon.Lemmas.RepresentationTheory.CellAction.Forest

/-!
# The steps between vertices of a forest

A vertex is linked to its extensions by one simple edge and, at the levels of a multiple edge, to
the next level. A letter other than that of a vertex leads to a link, or is far from it; in the
latter case some relation of the vertex shows that a twist at the letter is negligible there.
-/

open MvPolynomial

namespace CellAction

namespace Vertex

variable {k S : Type} [Field k] [NeZero (2 : k)] [Fintype S] [DecidableEq S]
  {Ω : Weights k S} {len : S → S → ℕ}

/-- `w` extends `v` by one letter. -/
def IsTailStep (v w : Vertex Ω len) : Prop := w.base = v.base ∧ ∃ c, w.path = c :: v.path

/-- `w` is the level after `v` of the same edge. -/
def IsLevelStep (v w : Vertex Ω len) : Prop :=
  ∃ s o n, v.base = .level s o n ∧ v.path = [] ∧ w.base = .level o s (n + 1) ∧ w.path = []

/-- `w` is one step beyond `v`. -/
def IsStep (v w : Vertex Ω len) : Prop := IsTailStep v w ∨ IsLevelStep v w

variable {v w : Vertex Ω len}

theorem IsStep.height_add (h : IsStep v w) :
    (cells Ω len).depth w = (cells Ω len).depth v + 1 := by
  simp only [cells]
  rcases h with ⟨hb, c, hp⟩ | ⟨s, o, n, h1, h2, h3, h4⟩
  · rw [hb, hp, List.length_cons]; push_cast; ring
  · rw [h1, h2, h3, h4]; simp [Base.height]

theorem IsStep.asymm (h : IsStep v w) : ¬IsStep w v := fun h' => by
  have h1 := h.height_add
  have h2 := h'.height_add
  omega

/-! ### Paths and supports -/

omit [NeZero (2 : k)] [Fintype S] [DecidableEq S] in
theorem nodup_supp (v : Vertex Ω len) : v.supp.Nodup := by
  obtain ⟨β, l, hβ, hl⟩ := v
  simp only [supp]
  induction l with
  | nil =>
    cases β with
    | root r => simp [Base.letters]
    | level s o n => simpa [Base.letters] using hβ.1.1.ne
  | cons c l ih => exact List.nodup_cons.2 ⟨hl.2.1, ih hl.2.2⟩

omit [NeZero (2 : k)] [Fintype S] [DecidableEq S] in
theorem isChain_supp (v : Vertex Ω len) :
    v.supp.IsChain (fun x y => Ω.entry x y ≠ 0) := by
  obtain ⟨β, l, hβ, hl⟩ := v
  simp only [supp]
  induction l with
  | nil =>
    cases β with
    | root r => simp [Base.letters]
    | level s o n => simpa [Base.letters] using hβ.1.1.entry_ne
  | cons c l ih =>
    refine List.isChain_cons.2 ⟨fun y hy => ?_, ih hl.2.2⟩
    have : y = β.last l := by
      cases l with
      | nil =>
        cases β <;> simp [Base.letters] at hy <;> exact hy.symm
      | cons d l => simpa [Base.last] using hy.symm
    exact this ▸ hl.1.entry_ne

omit [NeZero (2 : k)] [Fintype S] [DecidableEq S] in
/-- Within a support only neighbours in the path have a pairing with the letter of the vertex. -/
theorem entry_eq_zero_of_mem (hfor : Ω.IsForest len) {c t : S} {l : List S}
    (hv : v.path = c :: l) (ht : t ∈ v.supp) (htc : t ≠ c) (htp : t ≠ v.base.last l) :
    Ω.entry c t = 0 := by
  rw [supp, hv, List.cons_append, List.mem_cons] at ht
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (ht.resolve_left htc)
  have hne : l₁ ≠ [] := by
    rintro rfl
    refine htp ?_
    have h := congrArg List.head? hl
    cases l with
    | nil => revert h; cases v.base <;> simp [Base.letters, Base.last, Base.top, eq_comm]
    | cons d l => simpa [Base.last, eq_comm] using h
  have hsupp : v.supp = (c :: l₁ ++ [t]) ++ l₂ := by simp [supp, hv, hl]
  exact hfor.noCycle (List.Nodup.of_append_left (hsupp ▸ v.nodup_supp)) hne
    (List.IsChain.left_of_append (hsupp ▸ v.isChain_supp))

omit [NeZero (2 : k)] [Fintype S] [DecidableEq S] in
/-- An adjacent letter outside the support is joined by a simple edge. -/
theorem isSimple_of_not_mem (hfor : Ω.IsForest len) {t : S} (ht : t ∉ v.supp)
    (he : Ω.entry v.letter t ≠ 0) : Ω.IsSimple t v.letter := by
  by_contra hs
  have hne : t ≠ v.letter := fun e => ht (e ▸ v.letter_mem_supp)
  have hm : Ω.IsMultiple v.letter t :=
    ⟨⟨hne.symm, he, fun h0 => he (hfor.symm h0)⟩, fun h => hs h.symm⟩
  have hnd : (t :: v.supp).Nodup := List.nodup_cons.2 ⟨ht, v.nodup_supp⟩
  have hch := v.isChain_supp
  obtain ⟨β, l, hβ, hl⟩ := v
  cases β with
  | root r => exact hβ l hl t hm
  | level s o n =>
    refine hfor.oneMultiple (a := t) (b := o) (l := l ++ [s]) (by simp) ?_ ?_ ?_ ?_
    · simpa [supp, Base.letters] using hnd
    · simp only [supp, Base.letters] at hch
      rw [List.cons_append, List.append_assoc]
      refine List.isChain_cons.2 ⟨fun y hy => ?_, hch⟩
      have : y = (Base.level s o n).last l := by
        cases l <;> simpa [Base.last, Base.top, eq_comm] using hy
      exact this ▸ hm.symm.1.entry_ne
    · have : (l ++ [s]).head (by simp) = (Base.level s o n).last l := by
        cases l <;> simp [Base.last, Base.top]
      rw [this]; exact hm.symm
    · rw [List.getLast_append_singleton]; exact hβ.1

/-- The extension of a vertex by a letter. -/
def extend (v : Vertex Ω len) (t : S) (hs : Ω.IsSimple t v.letter) (ht : t ∉ v.supp) :
    Vertex Ω len :=
  ⟨v.base, t :: v.path, v.isBase, hs, ht, v.isPath⟩

omit [NeZero (2 : k)] [Fintype S] [DecidableEq S] in
theorem IsTailStep.not_mem (h : IsTailStep v w) :
    w.letter ∉ v.supp ∧ Ω.IsSimple w.letter v.letter := by
  obtain ⟨β, l, hβ, hl⟩ := v
  obtain ⟨β', l', hβ', hl'⟩ := w
  obtain ⟨hb, c, hp⟩ := h
  dsimp only at hb hp
  subst hb hp
  exact ⟨hl'.2.1, hl'.1⟩

theorem IsTailStep.ideal_eq (h : IsTailStep v w) : w.ideal = Ω.pull w.letter v.ideal := by
  obtain ⟨hb, c, hp⟩ := h
  simp only [ideal, letter, hb, hp]
  rfl

/-- The data of a step between levels. -/
theorem IsLevelStep.exists_data (h : IsLevelStep v w) :
    ∃ s o p, Ω.IsMultiple s o ∧ v.letter = s ∧ w.letter = o ∧ v.path = [] ∧ w.path = [] ∧
      v.base = .level s o (p + 1) ∧ v.ideal = Ω.levelIdeal s o (p + 1) ∧
      w.ideal = Ω.levelIdeal o s (p + 2) ∧ p + 2 < len o s := by
  obtain ⟨s, o, n, h1, h2, h3, h4⟩ := h
  have hv := v.isBase
  have hw := w.isBase
  rw [h1] at hv
  rw [h3] at hw
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by have := hv.2.1; omega⟩
  refine ⟨s, o, p, hv.1, ?_, ?_, h2, h4, h1, ?_, ?_, hw.2.2⟩
  · simp [letter, h1, h2, Base.last, Base.top]
  · simp [letter, h3, h4, Base.last, Base.top]
  · simp [ideal, h1, h2, Weights.pathIdeal, Weights.baseIdeal]
  · simp [ideal, h3, h4, Weights.pathIdeal, Weights.baseIdeal]

theorem IsStep.le (h : IsStep v w) : w.ideal ≤ v.ideal := by
  rcases h with h | h
  · rw [h.ideal_eq]; exact Ω.pull_le
  · obtain ⟨s, o, p, hm, -, -, -, -, -, hv, hw, -⟩ := h.exists_data
    rw [hv, hw]; exact Ω.levelIdeal_le hm.1 (p + 1)

theorem IsTailStep.isLeafStep (hfor : Ω.IsForest len) (h : IsTailStep v w) :
    (cells Ω len).IsLeafStep v w := by
  obtain ⟨hnm, hs⟩ := h.not_mem
  have hX := v.X_mem_ideal hnm
  have hvc : v.letter ≠ w.letter := hs.1.symm
  obtain ⟨hb, c', hp⟩ := id h
  refine ⟨hs.2.1, hs.2.2, IsStep.le (Or.inl h), hX, ?_, fun f hf hinv => ?_⟩
  swap
  · change f ∈ w.ideal
    rw [h.ideal_eq]
    exact Ω.invariant_mem_pull hinv hf
  change (X w.letter * (X w.letter - X v.letter) : MvPolynomial S k) ∈ w.ideal
  rw [h.ideal_eq, Weights.mem_pull]
  set c := w.letter with hc
  set d := v.letter with hd
  have hodd : Ω.oddPart c (X c * (X c - X d)) = C (2 : k)⁻¹ * (Ω.nbrSum c - X d) := by
    rw [Weights.oddPart, Ω.demazure_mul, Ω.demazure_X_self, Ω.refl_X_self, map_sub,
      Ω.demazure_X_self, Ω.demazure_X_of_ne hvc, Ω.root_eq]
    ring
  have ho : Ω.oddPart c (X c * (X c - X d)) ∈ v.ideal := by
    rw [hodd]
    refine Ideal.mul_mem_left _ _ ?_
    rw [Weights.nbrSum, ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hvc, Finset.mem_univ d⟩),
      show Ω.entry d c = -1 from hs.2.2, map_neg, map_one, neg_add, neg_mul, one_mul, neg_neg,
      add_sub_cancel_left]
    refine neg_mem (sum_mem fun a ha => ?_)
    obtain ⟨had, hac⟩ := Finset.mem_erase.1 ha
    by_cases hm : a ∈ v.supp
    · have hpc : w.path = c :: v.path := by rw [hc, letter, hb, hp]; rfl
      have hmem : a ∈ w.supp := by
        rw [supp, hpc, hb]; exact List.mem_cons_of_mem _ hm
      have h0 : Ω.entry c a = 0 :=
        entry_eq_zero_of_mem hfor hpc hmem (Finset.ne_of_mem_erase hac) (by rw [hb]; exact had)
      rw [hfor.symm h0, map_zero, zero_mul]
      exact zero_mem _
    · exact Ideal.mul_mem_left _ _ (v.X_mem_ideal hm)
  refine ⟨?_, ho⟩
  rw [eq_sub_of_add_eq (Ω.evenPart_add_root_mul_oddPart c _)]
  exact sub_mem (Ideal.mul_mem_right _ _ hX) (Ideal.mul_mem_left _ _ ho)

/-- The weight of a step: `a / b` between levels, one along a simple edge. -/
noncomputable def stepWeight (v w : Vertex Ω len) : k :=
  match v.base, w.path with
  | .level s o n, [] => (pairSeq (Ω.edgeConst s o) n).1 / (pairSeq (Ω.edgeConst s o) n).2
  | _, _ => 1

theorem IsTailStep.isNext (h : IsTailStep v w) : (cells Ω len).IsNext v w 1 := by
  intro f hf
  change _ ∈ w.ideal
  rw [h.ideal_eq]
  refine Ω.invariant_mem_pull (t := w.letter) ?_ ?_
  · simp only [cells, map_sub, map_mul, map_one, Weights.evenPart_invariant,
      Weights.oddPart_invariant, Weights.refl_nbrSum]
  · have e : Ω.evenPart w.letter f - C (1 : k) * Ω.nbrSum w.letter * Ω.oddPart w.letter f =
        f - X w.letter * (2 * Ω.oddPart w.letter f) := by
      conv_rhs => arg 1; rw [← Ω.evenPart_add_root_mul_oddPart w.letter f]
      rw [Ω.root_eq, map_one]
      ring
    change Ω.evenPart w.letter f - C (1 : k) * Ω.nbrSum w.letter * Ω.oddPart w.letter f ∈ v.ideal
    rw [e]
    exact sub_mem hf (Ideal.mul_mem_right _ _ (v.X_mem_ideal h.not_mem.1))

theorem IsStep.isNext (hfor : Ω.IsForest len) (h : IsStep v w) :
    (cells Ω len).IsNext v w (stepWeight v w) := by
  rcases h with h | h
  · obtain ⟨hb, c, hp⟩ := id h
    have : stepWeight v w = 1 := by rw [stepWeight, hp]; cases v.base <;> rfl
    rw [this]; exact h.isNext
  · obtain ⟨s, o, p, hm, hv, hw, hvp, hwp, hvb, hvi, hwi, hp⟩ := h.exists_data
    have hr : stepWeight v w = (pairSeq (Ω.edgeConst s o) (p + 1)).1 /
        (pairSeq (Ω.edgeConst s o) (p + 1)).2 := by rw [stepWeight, hvb, hwp]
    rw [hr]
    exact Cells.isNext_level hm.1 hvi hw hwi
      (hfor.pairSeq_ne_zero hm _ (by omega) (by rw [← hfor.len_comm hm]; omega))

theorem IsStep.entry_ne (h : IsStep v w) : Ω.entry v.letter w.letter ≠ 0 := by
  rcases h with h | h
  · exact h.not_mem.2.symm.entry_ne
  · obtain ⟨s, o, p, hm, hv, hw, -⟩ := h.exists_data
    rw [hv, hw]; exact hm.1.entry_ne

theorem IsStep.letter_ne (h : IsStep v w) : v.letter ≠ w.letter := by
  rcases h with h | h
  · exact h.not_mem.2.1.symm
  · obtain ⟨s, o, p, hm, hv, hw, -⟩ := h.exists_data
    rw [hv, hw]; exact hm.1.ne

/-! ### Far letters -/

theorem pathIdeal_append {β : Base S} {A l : List S} :
    Ω.pathIdeal β (A ++ l) ≤ Ω.pathIdeal β l := by
  induction A with
  | nil => exact le_rfl
  | cons c A ih => exact le_trans Ω.pull_le ih

theorem mem_pathIdeal_append {β : Base S} {l : List S} {f : MvPolynomial S k}
    (hf : f ∈ Ω.pathIdeal β l) :
    ∀ {A : List S}, (∀ a ∈ A, Ω.refl a f = f) → f ∈ Ω.pathIdeal β (A ++ l)
  | [], _ => hf
  | _ :: _, hA => Ω.invariant_mem_pull (hA _ (List.mem_cons_self ..))
      (mem_pathIdeal_append hf fun a ha => hA a (List.mem_cons_of_mem _ ha))

/-- Below every simple step some relation has a part at the lower letter with a coefficient at
the upper one. -/
theorem IsTailStep.exists_witness (hfor : Ω.IsForest len) (h : IsTailStep v w) :
    ∃ f ∈ v.ideal, (∀ a ∉ v.supp, Ω.refl a f = f) ∧
      linCoeff k w.letter (Ω.oddPart v.letter f) ≠ 0 := by
  obtain ⟨β, l, hβ, hl⟩ := v
  obtain ⟨hnm, hs⟩ := h.not_mem
  set d := w.letter
  have hhalf : (C (2 : k)⁻¹ : MvPolynomial S k) ≠ 0 := by simp [two_ne_zero]
  cases l with
  | nil =>
    cases β with
    | root r =>
      refine ⟨X r ^ 2, Ideal.subset_span (Set.mem_insert _ _), fun a ha => ?_, ?_⟩
      · rw [map_pow, Ω.refl_X_of_ne fun e => ha (by simp [supp, Base.letters, ← e])]
      · change linCoeff k d (Ω.oddPart r (X r ^ 2)) ≠ 0
        change Ω.IsSimple d r at hs
        rw [Weights.oddPart, pow_two, Ω.demazure_mul, Ω.demazure_X_self, Ω.refl_X_self,
          linCoeff_mul, constCoeff_C, linCoeff_C]
        simp [linCoeff_X, Ω.linCoeff_root, hs.1.symm, hs.2.1, two_ne_zero]
    | level s o n =>
      have hm := hβ.1
      refine ⟨Ω.quad s o, Ω.edgeIdeal_le_levelIdeal n Ω.quad_mem_edgeIdeal, fun a ha => ?_, ?_⟩
      · simp only [supp, Base.letters, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false, not_or] at ha
        simp only [Weights.quad, map_add, map_mul, map_pow, Ω.refl_C,
          Ω.refl_X_of_ne (Ne.symm ha.1), Ω.refl_X_of_ne (Ne.symm ha.2)]
      · change linCoeff k d (Ω.oddPart s (Ω.quad s o)) ≠ 0
        change Ω.IsSimple d s at hs
        simp only [supp, Base.letters, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false, not_or] at hnm
        have hC : ∀ c : k, Ω.demazure s (C c) = 0 := fun c => Ω.demazure_eq_zero.2 (Ω.refl_C s c)
        rw [Weights.oddPart, linCoeff_mul, constCoeff_C, linCoeff_C, zero_mul, add_zero]
        simp [Weights.quad, pow_two, Ω.demazure_mul, hC, Ω.demazure_X_self, Ω.refl_X_self,
          Ω.demazure_X_of_ne hm.1.ne.symm, linCoeff_mul, linCoeff_X, Ω.linCoeff_root, hs.1.symm,
          Ne.symm hnm.2, hs.2.1, two_ne_zero, hm.1.entry_ne]
  | cons t l' =>
    let u : Vertex Ω len := ⟨β, l', hβ, hl.2.2⟩
    have hu : IsTailStep u ⟨β, t :: l', hβ, hl⟩ := ⟨rfl, t, rfl⟩
    refine ⟨_, (hu.isLeafStep hfor).rel_mem, fun a ha => ?_, ?_⟩
    · have h1 : a ≠ t := fun e => ha (by simp [supp, e])
      have h2 : a ≠ β.last l' := fun e => ha (List.mem_cons_of_mem _ (e ▸ β.last_mem l'))
      change Ω.refl a (X t * (X t - X (β.last l'))) = X t * (X t - X (β.last l'))
      rw [map_mul, map_sub, Ω.refl_X_of_ne h1.symm, Ω.refl_X_of_ne h2.symm]
    · change linCoeff k d (Ω.oddPart t (X t * (X t - X (β.last l')))) ≠ 0
      change Ω.IsSimple d t at hs
      have h2 : d ≠ β.last l' := fun e => hnm (List.mem_cons_of_mem _ (e ▸ β.last_mem l'))
      have h3 : β.last l' ≠ t := hl.1.1.symm
      rw [Weights.oddPart, Ω.demazure_mul, Ω.demazure_X_self, map_sub, Ω.demazure_X_self,
        Ω.demazure_X_of_ne h3, Ω.refl_X_self, linCoeff_mul, constCoeff_C, linCoeff_C]
      simp [linCoeff_X, Ω.linCoeff_root, hs.1.symm, h2.symm, hs.2.1, two_ne_zero]

/-- A twist at a letter of the support that is not adjacent to that of the vertex is negligible
there. -/
theorem negligible_of_mem_supp (hfor : Ω.IsForest len) {c t : S} {l : List S}
    (hv : v.path = c :: l) (ht : t ∈ v.supp) (htc : t ≠ c) (htp : t ≠ v.base.last l)
    {M N : Type} [AddCommGroup M] [Module (MvPolynomial S k) M] [AddCommGroup N]
    [Module (MvPolynomial S k) N] {u : M →+ N} (h : Ω.IsTwist t u) {x y : M}
    (he : (cells Ω len).IsSolution v (u x + Ω.root t • u y)) :
    (cells Ω len).Negligible v (u x + Ω.root t • u y) := by
  have hlet : v.letter = c := by simp [letter, hv, Base.last]
  have h0 : Ω.entry c t = 0 := entry_eq_zero_of_mem hfor hv ht htc htp
  have h0' : Ω.entry t c = 0 := hfor.symm h0
  obtain ⟨β, lv, hβ, hl⟩ := v
  dsimp only at hv htp
  subst hv
  have hπ : (cells Ω len).π ⟨β, c :: l, hβ, hl⟩ = c := hlet
  -- a relation whose parts are fixed at `c`, in the ideal of a vertex below
  have key : ∀ {f : MvPolynomial S k} {A l₀ : List S} (hl₀ : Ω.IsPathFrom β l₀),
      c :: l = A ++ l₀ → f ∈ Ω.pathIdeal β l₀ → (∀ a ∈ A, Ω.refl a f = f) → c ∈ A →
      (∀ p q : MvPolynomial S k, Ω.oddPart t f * p + Ω.evenPart t f * q ∈ Ω.pathIdeal β l₀ →
        constCoeff k p = 0) →
      (cells Ω len).Negligible ⟨β, c :: l, hβ, hl⟩ (u x + Ω.root t • u y) := by
    intro f A l₀ hl₀ hA hf hfix hcA hkey
    obtain ⟨he0, ho0⟩ := Ω.refl_parts h0 h0' (hfix c hcA)
    refine Cells.negligible_of_far h (by rw [hπ]; exact h0) (w := (⟨β, l₀, hβ, hl₀⟩ : Vertex Ω len)) ?_
      (f := f) ?_ (by rw [hπ]; exact he0) (by rw [hπ]; exact ho0) hkey he
    · change Ω.pathIdeal β (c :: l) ≤ Ω.pathIdeal β l₀
      rw [hA]; exact pathIdeal_append
    · change f ∈ Ω.pathIdeal β (c :: l)
      rw [hA]; exact mem_pathIdeal_append hf hfix
  have hsuff : ∀ {A l' : List S}, c :: l = A ++ l' → Ω.IsPathFrom β l' := fun hA =>
    Weights.IsPathFrom.of_append (hA ▸ hl)
  by_cases hto : t ∈ c :: l ∨ t = β.top
  · -- `t` is the letter of a vertex below, with a step towards `c`
    obtain ⟨A, d, l₀, hA, hlast⟩ : ∃ A d l₀, c :: l = A ++ d :: l₀ ∧ β.last l₀ = t := by
      rcases hto with hmem | rfl
      · obtain ⟨A, l₀, hA⟩ := List.append_of_mem hmem
        rcases List.eq_nil_or_concat A with rfl | ⟨A, d, rfl⟩
        · exact absurd (List.cons.inj hA).1.symm htc
        · exact ⟨A, d, t :: l₀, by simp [hA], rfl⟩
      · exact ⟨(c :: l).dropLast, (c :: l).getLast (List.cons_ne_nil _ _), [],
          (List.dropLast_append_getLast _).symm, rfl⟩
    have hd := hsuff hA
    have hA0 : A ≠ [] := by
      rintro rfl
      obtain ⟨rfl, rfl⟩ := List.cons.inj hA
      exact htp hlast.symm
    let v₀ : Vertex Ω len := ⟨β, l₀, hβ, hd.2.2⟩
    let u₀ : Vertex Ω len := ⟨β, d :: l₀, hβ, hd⟩
    obtain ⟨f, hf, hfix, hlin⟩ :=
      IsTailStep.exists_witness (v := v₀) (w := u₀) hfor ⟨rfl, d, rfl⟩
    change linCoeff k d (Ω.oddPart (β.last l₀) f) ≠ 0 at hlin
    rw [hlast] at hlin
    have hnd : (A ++ d :: l₀ ++ β.letters).Nodup :=
      hA ▸ nodup_supp (⟨β, c :: l, hβ, hl⟩ : Vertex Ω len)
    have hfixA : ∀ a ∈ A ++ [d], Ω.refl a f = f := fun a ha => hfix a fun hm => by
      rw [show A ++ d :: l₀ ++ β.letters = (A ++ [d]) ++ (l₀ ++ β.letters) by simp] at hnd
      exact (List.nodup_append.1 hnd).2.2 a ha a hm rfl
    refine key hd hA ?_ (fun a ha => hfixA a (List.mem_append_left _ ha)) ?_ ?_
    · exact mem_pathIdeal_append (A := [d]) hf fun a ha => hfixA a (List.mem_append_right _ ha)
    · cases A with
      | nil => exact absurd rfl hA0
      | cons a A => rw [(List.cons.inj (hA.trans (List.cons_append ..))).1]; simp
    · intro p q hpq
      have hd' : d ≠ t := fun e => hd.1.1 (e.trans hlast.symm)
      have hεo : constCoeff k (Ω.oddPart t f) = 0 := by
        have h1 := Weights.linCoeff_pathIdeal hβ l₀ hf
        rw [hlast, ← Ω.constCoeff_demazure] at h1
        rw [Weights.oddPart, constCoeff_mul, h1, mul_zero]
      have hεf : constCoeff k f = 0 := Weights.constCoeff_pathIdeal hβ l₀ f hf
      have hlinf : linCoeff k d f = 0 := Ω.linCoeff_eq_zero_of_invariant (hfixA d (by simp))
      have he' := Ω.evenPart_add_root_mul_oddPart t f
      have hεe : constCoeff k (Ω.evenPart t f) = 0 := by
        rw [eq_sub_of_add_eq he', map_sub, constCoeff_mul, Ω.constCoeff_root, hεf, zero_mul,
          sub_zero]
      have hline : linCoeff k d (Ω.evenPart t f) = 0 := by
        rw [eq_sub_of_add_eq he', map_sub, linCoeff_mul, Ω.constCoeff_root, hεo, hlinf]
        ring
      have h2 := Weights.linCoeff_pathIdeal hβ (d :: l₀) hpq
      simp only [Base.last, map_add, linCoeff_mul, hεo, hεe, hline, zero_mul, add_zero,
        zero_add] at h2
      exact (mul_eq_zero.1 h2).resolve_left hlin
  · -- `t` is the partner of the base
    rw [not_or] at hto
    obtain ⟨hnot, htop⟩ := hto
    have hmem : t ∈ β.letters := (List.mem_append.1 ht).resolve_left hnot
    cases β with
    | root r => exact absurd (List.mem_singleton.1 hmem) htop
    | level s o n =>
      rcases List.mem_cons.1 hmem with rfl | hmem
      · exact absurd rfl htop
      obtain rfl := List.mem_singleton.1 hmem
      have hm := hβ.1
      have h1 := hβ.2.1
      have h2 := hβ.2.2
      obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
      refine key (A := c :: l) (l₀ := []) trivial (List.append_nil _).symm
        (Ω.pow_mem_levelIdeal (p + 1)) (fun a ha => ?_) (List.mem_cons_self ..) fun p' q hpq => ?_
      · rw [map_pow, Ω.refl_X_of_ne fun e => hnot (by rw [e]; exact ha)]
      · obtain ⟨hE, hO⟩ := Ω.parts_X_pow_mem hm.1 p
        have h3 := sub_mem hpq (Ω.edgeIdeal_le_levelIdeal (s := s) (o := t) (p + 1) (add_mem
          (Ideal.mul_mem_right p' _ hO) (Ideal.mul_mem_right q _ hE)))
        have h4 := (Ω.coeff_lineEval_levelIdeal hm.1 h3).1 p (by omega)
        simp only [sub_mul, add_sub_add_comm, sub_sub_cancel, map_add, map_mul,
          Ω.lineEval_C, map_pow, Ω.lineEval_nbrSum hm.1, Polynomial.coeff_add, mul_assoc] at h4
        simp only [← Polynomial.C_pow] at h4
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul'] at h4
        rw [if_pos le_rfl, if_neg (by omega), Nat.sub_self, (Ω.coeff_lineEval hm.1.ne p').1,
          mul_zero, mul_zero, add_zero] at h4
        have h5 := congrArg QuadraticAlgebra.re h4
        simp [hfor.pairSeq_ne_zero hm (p + 1) (by omega) h2] at h5
        refine h5.resolve_left ?_
        rw [show (⟨(2 : k)⁻¹, 0⟩ : QuadraticAlgebra k (-Ω.edgeConst s t) 0) =
            algebraMap k _ (2 : k)⁻¹ from rfl, ← map_pow, QuadraticAlgebra.algebraMap_re]
        exact pow_ne_zero _ (inv_ne_zero two_ne_zero)

end Vertex

end CellAction
