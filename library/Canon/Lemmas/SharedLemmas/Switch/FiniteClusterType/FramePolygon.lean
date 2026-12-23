import Canon.Lemmas.SharedLemmas.Switch.FiniteClusterType.ColumnFrame
import Canon.Lemmas.SharedLemmas.Switch.FiniteClusterType.Polygon

/-!
# The polygon of two positive columns of a frame

From a frame with two positive columns `k` and `l` there are two words in `k` and `l` along which
every mutation is at a positive column. When `0 < B k l` the long one starts with `k` and has
length `3`, `4` or `6` as `-B k l * B l k` is `1`, `2` or `3`, and the short one is `l, k`; when
`B k l = 0` the columns of the two mutations commute. The ends of the two words agree as soon as
their exchange matrices do, after exchanging `k` and `l` in the first case.

## Main declarations

* `SharedLemmas.ClusterType.Frame.polygon_upWord`: the two words.
* `SharedLemmas.ClusterType.Frame.polygon_columns`: their two ends have the same columns.
* `SharedLemmas.ClusterType.Frame.polygon_commute`: the square.
-/

open Cluster Finset QuantumGroup

namespace SharedLemmas.ClusterType

variable {ι : Type*} [DecidableEq ι]

/-- The mutation of a matrix together with a family of columns. -/
noncomputable def frameStep (p : Matrix ι ι ℤ × (ι → ι → ℤ)) (k : ι) :
    Matrix ι ι ℤ × (ι → ι → ℤ) :=
  (matrixMutation id p.1 k, columnMutation p.1 k p.2)

/-- Along the word every mutation is at a positive column. -/
def UpWord : List ι → Matrix ι ι ℤ × (ι → ι → ℤ) → Prop
  | [], _ => True
  | k :: w, p => 0 ≤ p.2 k ∧ UpWord w (frameStep p k)

variable [Fintype ι] {r : ι → ℕ} {C : CartanDatum ι}

/-- A frame reached from the frame `p₀` by mutations at `k` and `l`: the columns `k` and `l` have
the coordinates `(α, β)` and `(γ, δ)` on those of `p₀`, the other columns differ from those of
`p₀` by combinations of these two and keep their squares, and `b`, `b'` are the two entries. -/
structure PairState (r : ι → ℕ) (C : CartanDatum ι) (p₀ p : Matrix ι ι ℤ × (ι → ι → ℤ)) (k l : ι)
    (α β γ δ b b' : ℤ) : Prop where
  /-- The state is a frame. -/
  frame : Frame r C p.1 p.2
  /-- The first column. -/
  fst : p.2 k = α • p₀.2 k + β • p₀.2 l
  /-- The second column. -/
  snd : p.2 l = γ • p₀.2 k + δ • p₀.2 l
  /-- The entry at `(k, l)`. -/
  kl : p.1 k l = b
  /-- The entry at `(l, k)`. -/
  lk : p.1 l k = b'
  /-- The other columns. -/
  others : ∀ j, j ≠ k → j ≠ l → ∃ s t : ℤ, p.2 j = p₀.2 j + s • p₀.2 k + t • p₀.2 l
  /-- The squares of the other columns. -/
  squares : ∀ j, j ≠ k → j ≠ l →
    (rootForm C).form (p.2 j) (p.2 j) = (rootForm C).form (p₀.2 j) (p₀.2 j)

variable {p₀ p p' : Matrix ι ι ℤ × (ι → ι → ℤ)} {k l : ι} {α β γ δ b b' : ℤ}

/-- The two labels may be exchanged. -/
theorem PairState.symm (h : PairState r C p₀ p k l α β γ δ b b') :
    PairState r C p₀ p l k δ γ β α b' b where
  frame := h.frame
  fst := by rw [h.snd, add_comm]
  snd := by rw [h.fst, add_comm]
  kl := h.lk
  lk := h.kl
  others j hl hk := by
    obtain ⟨s, t, e⟩ := h.others j hk hl
    exact ⟨t, s, by rw [e]; abel⟩
  squares j hl hk := h.squares j hk hl

/-- The initial state. -/
theorem Frame.pairState (h : Frame r C p.1 p.2) (k l : ι) :
    PairState r C p p k l 1 0 0 1 (p.1 k l) (p.1 l k) where
  frame := h
  fst := by simp
  snd := by simp
  kl := rfl
  lk := rfl
  others j _ _ := ⟨0, 0, by simp⟩
  squares _ _ _ := rfl

/-- A mutation at the first label, at a non-negative combination of the first two columns. -/
theorem PairState.step (hC : C.IsFiniteType) (h : PairState r C p₀ p k l α β γ δ b b')
    (hr : r.Injective) (hkl : k ≠ l) (hk : 0 ≤ p₀.2 k) (hl : 0 ≤ p₀.2 l) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) :
    0 ≤ p.2 k ∧ PairState r C p₀ (frameStep p k) k l (-α) (-β) (γ + max b 0 * α)
      (δ + max b 0 * β) (-b) (-b') := by
  have hpos : 0 ≤ p.2 k := h.fst ▸ add_nonneg (smul_nonneg hα hk) (smul_nonneg hβ hl)
  have hne : ∀ j, j ≠ k → (frameStep p k).2 j = p.2 j + max (p.1 k j) 0 • p.2 k := fun j hj =>
    columnMutation_of_nonneg p.1 p.2 hpos hj
  refine ⟨hpos, h.frame.mutation hC hr k, ?_, ?_, ?_, ?_, fun j hjk hjl => ?_, fun j hjk hjl => ?_⟩
  · show columnMutation p.1 k p.2 k = _
    rw [columnMutation_self, h.fst, neg_smul, neg_smul, neg_add]
  · rw [hne l hkl.symm, h.kl, h.snd, h.fst, smul_add, smul_smul, smul_smul, add_smul, add_smul]
    abel
  · exact (matrixMutation_of_eq id p.1 k k l (Or.inl rfl)).trans (by rw [h.kl])
  · exact (matrixMutation_of_eq id p.1 k l k (Or.inr rfl)).trans (by rw [h.lk])
  · obtain ⟨s, t, e⟩ := h.others j hjk hjl
    refine ⟨s + max (p.1 k j) 0 * α, t + max (p.1 k j) 0 * β, ?_⟩
    rw [hne j hjk, e, h.fst, smul_add, smul_smul, smul_smul, add_smul, add_smul]
    abel
  · obtain ⟨key, hkey⟩ := exists_isRootKey hr hC
    rw [hne j hjk, (h.frame.root_moved hr hkey hpos hjk).2, h.squares j hjk hjl]

/-- The relabelling that exchanges the two labels. -/
theorem PairState.swap (h : PairState r C p₀ p k l α β γ δ b b') :
    PairState r C p₀ (p.1.submatrix (Equiv.swap k l) (Equiv.swap k l), p.2 ∘ Equiv.swap k l) k l
      γ δ α β b' b where
  frame := h.frame.perm _
  fst := by simp [h.snd]
  snd := by simp [h.fst]
  kl := by simp [h.lk]
  lk := by simp [h.kl]
  others j hk hl := by simpa [Equiv.swap_apply_of_ne_of_ne hk hl] using h.others j hk hl
  squares j hk hl := by simpa [Equiv.swap_apply_of_ne_of_ne hk hl] using h.squares j hk hl

/-- Two states with the same two columns and the same matrix are equal, the first entry being
non-zero. -/
theorem PairState.eq (h : PairState r C p₀ p k l (-1) 0 0 (-1) b b') {e e' : ℤ}
    (h' : PairState r C p₀ p' k l (-1) 0 0 (-1) e e') (h₀ : Frame r C p₀.1 p₀.2)
    (hb : p₀.1 k l ≠ 0) (hB : p.1 = p'.1) : p = p' := by
  refine Prod.ext hB (funext fun j => ?_)
  rcases eq_or_ne j k with rfl | hjk
  · rw [h.fst, h'.fst]
  rcases eq_or_ne j l with rfl | hjl
  · rw [h.snd, h'.snd]
  obtain ⟨s, t, e⟩ := h.others j hjk hjl
  obtain ⟨s', t', e'⟩ := h'.others j hjk hjl
  have hω : euler C r (p₀.2 k) (p₀.2 l) - euler C r (p₀.2 l) (p₀.2 k) ≠ 0 := fun h0 => by
    have := h₀.exchange k l
    rw [h0, mul_zero, mul_eq_zero] at this
    exact this.elim (form_self_pos (h₀.root k)).ne' (by exact_mod_cast hb)
  have h1 := h.frame.exchange j k
  have h2 := h'.frame.exchange j k
  have h3 := h.frame.exchange j l
  have h4 := h'.frame.exchange j l
  rw [hB, h.squares j hjk hjl, e, h.fst] at h1
  rw [h'.squares j hjk hjl, e', h'.fst] at h2
  rw [hB, h.squares j hjk hjl, e, h.snd] at h3
  rw [h'.squares j hjk hjl, e', h'.snd] at h4
  simp only [neg_smul, one_smul, zero_smul, zero_add, add_zero, map_neg, LinearMap.neg_apply,
    euler_add_smul, add_smul_euler] at h1 h2 h3 h4
  have ht : ((t - t' : ℤ) : ℚ) *
      (euler C r (p₀.2 k) (p₀.2 l) - euler C r (p₀.2 l) (p₀.2 k)) = 0 := by
    refine mul_left_cancel₀ (two_ne_zero (α := ℚ)) ?_
    push_cast
    linear_combination h2 - h1
  have hs : ((s - s' : ℤ) : ℚ) *
      (euler C r (p₀.2 k) (p₀.2 l) - euler C r (p₀.2 l) (p₀.2 k)) = 0 := by
    refine mul_left_cancel₀ (two_ne_zero (α := ℚ)) ?_
    push_cast
    linear_combination h3 - h4
  rw [e, e', sub_eq_zero.1 (Int.cast_eq_zero.1 ((mul_eq_zero.1 hs).resolve_right hω)),
    sub_eq_zero.1 (Int.cast_eq_zero.1 ((mul_eq_zero.1 ht).resolve_right hω))]

namespace Frame

variable {B : Matrix ι ι ℤ} {c : ι → ι → ℤ} (hC : C.IsFiniteType) (h : Frame r C B c)
  (hr : r.Injective) (hkl : k ≠ l) (hk : 0 ≤ c k) (hl : 0 ≤ c l)
include hC h hr hkl hk

/-- The product of the two entries at a pair of columns, one of them positive, is at least `-3`. -/
theorem entries_bound (hb : 0 < B k l) : 0 < -B l k ∧ -(B k l * B l k) ≤ 3 := by
  obtain ⟨key, hkey⟩ := exists_isRootKey hr hC
  have hFl := form_self_pos (h.root l)
  refine ⟨neg_pos.2 ((h.pos_iff k l).1 hb), ?_⟩
  rcases h.move_cases hr hkey hk hkl.symm with ⟨h0, -, -⟩ | ⟨-, h1, h2⟩
  · omega
  rw [max_eq_left hb.le] at h2
  have hne : B k l • c k + (2 : ℤ) • c l ≠ 0 := fun e => by
    have h0 := Fintype.linearIndependent_iff.1 h.indep (Pi.single k (B k l) + Pi.single l 2) (by
      simpa [add_smul, sum_add_distrib, Pi.single_apply, ite_smul] using e) l
    simp [hkl.symm] at h0
  have hpos :
      0 < (rootForm C).form (B k l • c k + (2 : ℤ) • c l) (B k l • c k + (2 : ℤ) • c l) := by
    rw [form_self]
    exact_mod_cast hC _ hne
  have hsk := h.exchange_skew k l
  have hkl' := euler_add_euler C hr (c k) (c l)
  have hlk' := (rootForm C).symm (c l) (c k)
  simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply] at hpos
  simp only [zsmul_eq_mul, hlk', ← hkl', h1] at hpos
  have h4 : 0 < (rootForm C).form (c l) (c l) * (4 + B k l * B l k : ℤ) := by
    push_cast at hpos ⊢
    linear_combination hpos - (B k l : ℚ) * hsk + 2 * (B k l : ℚ) * h2
  have h5 := Int.cast_pos.1 ((mul_pos_iff_of_pos_left hFl).1 h4)
  omega

include hl

/-- The short side of a polygon. -/
theorem pairState_short (hb : 0 ≤ B k l) (hb' : B l k ≤ 0) :
    UpWord [l, k] (B, c) ∧ PairState r C (B, c) (frameStep (frameStep (B, c) l) k) k l (-1) 0 0 (-1)
      (B k l) (B l k) := by
  obtain ⟨p1, s1⟩ :=
    (h.pairState k l (p := (B, c))).symm.step hC hr hkl.symm hl hk zero_le_one le_rfl
  simp only [max_eq_right hb', zero_mul, add_zero, neg_zero] at s1
  obtain ⟨p2, s2⟩ := s1.symm.step hC hr hkl hk hl zero_le_one le_rfl
  rw [max_eq_right (neg_nonpos.2 hb)] at s2
  refine ⟨⟨p1, p2, trivial⟩, ?_⟩
  simpa using s2

/-- The long side of a polygon. -/
theorem pairState_long (hb : 0 < B k l) :
    UpWord (polygonWord k l (polygonLength B k l)) (B, c) ∧
      ∃ b b', PairState r C (B, c)
        (((polygonWord k l (polygonLength B k l)).foldl frameStep (B, c)).1.submatrix
            (polygonPerm B k l) (polygonPerm B k l),
          ((polygonWord k l (polygonLength B k l)).foldl frameStep (B, c)).2 ∘ polygonPerm B k l)
        k l (-1) 0 0 (-1) b b' := by
  obtain ⟨hc, hprod⟩ := h.entries_bound hC hr hkl hk hb
  have hinit := h.pairState k l (p := (B, c))
  obtain ⟨p1, s1⟩ := hinit.step hC hr hkl hk hl zero_le_one le_rfl
  obtain ⟨p2, s2⟩ : 0 ≤ (frameStep (B, c) k).2 l ∧ PairState r C (B, c)
      (frameStep (frameStep (B, c) k) l) k l (-1 + -B l k * B k l) (-B l k) (-B k l) (-1)
      (B k l) (B l k) := by
    obtain ⟨p, s⟩ := s1.symm.step hC hr hkl.symm hl hk (by omega) (by omega)
    rw [max_eq_left hb.le, max_eq_left hc.le] at s
    exact ⟨p, by simpa using s.symm⟩
  rcases (by
    have h1 : B k l ≤ 3 := by nlinarith
    have h2 : -B l k ≤ 3 := by nlinarith
    have h3 : -3 ≤ B l k := by omega
    have h4 : B l k ≤ -1 := by omega
    generalize B k l = u at *
    generalize B l k = v at *
    interval_cases u <;> interval_cases v <;> omega :
    (B k l = 1 ∧ B l k = -1) ∨ (B k l = 1 ∧ B l k = -2) ∨ (B k l = 2 ∧ B l k = -1) ∨
      (B k l = 1 ∧ B l k = -3) ∨ (B k l = 3 ∧ B l k = -1)) with
    ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩
  · simp only [e, e'] at s2
    norm_num at s2
    obtain ⟨p3, s3⟩ := s2.step hC hr hkl hk hl (by norm_num) (by norm_num)
    norm_num at s3
    simp only [polygonLength, polygonPerm, e, e']
    norm_num
    exact ⟨⟨p1, p2, p3, trivial⟩, _, _, s3.swap⟩
  all_goals
    simp only [e, e'] at s2
    norm_num at s2
    obtain ⟨p3, s3⟩ := s2.step hC hr hkl hk hl (by norm_num) (by norm_num)
    norm_num at s3
    obtain ⟨p4, t4⟩ := s3.symm.step hC hr hkl.symm hl hk (by norm_num) (by norm_num)
    have s4 := t4.symm
    norm_num at s4
    simp only [polygonLength, polygonPerm, e, e']
    norm_num
  · exact ⟨⟨p1, p2, p3, p4, trivial⟩, _, _, by simpa [polygonWord] using s4⟩
  · exact ⟨⟨p1, p2, p3, p4, trivial⟩, _, _, by simpa [polygonWord] using s4⟩
  all_goals
    obtain ⟨p5, s5⟩ := s4.step hC hr hkl hk hl (by norm_num) (by norm_num)
    norm_num at s5
    obtain ⟨p6, t6⟩ := s5.symm.step hC hr hkl.symm hl hk (by norm_num) (by norm_num)
    have s6 := t6.symm
    norm_num at s6
    exact ⟨⟨p1, p2, p3, p4, p5, p6, trivial⟩, _, _, by simpa [polygonWord] using s6⟩

/-- Both sides of a polygon consist of mutations at positive columns. -/
theorem polygon_upWord (hb : 0 < B k l) :
    UpWord (polygonWord k l (polygonLength B k l)) (B, c) ∧ UpWord [l, k] (B, c) :=
  ⟨(h.pairState_long hC hr hkl hk hl hb).1,
    (h.pairState_short hC hr hkl hk hl hb.le ((h.pos_iff k l).1 hb).le).1⟩

/-- The two ends of a polygon have the same columns, up to the relabelling, when their matrices
agree up to it. -/
theorem polygon_columns (hb : 0 < B k l)
    (hB : ((polygonWord k l (polygonLength B k l)).foldl frameStep (B, c)).1.submatrix
        (polygonPerm B k l) (polygonPerm B k l) = ([l, k].foldl frameStep (B, c)).1) :
    ((polygonWord k l (polygonLength B k l)).foldl frameStep (B, c)).2 ∘ polygonPerm B k l =
      ([l, k].foldl frameStep (B, c)).2 := by
  obtain ⟨-, b, b', hlong⟩ := h.pairState_long hC hr hkl hk hl hb
  have hshort := (h.pairState_short hC hr hkl hk hl hb.le ((h.pos_iff k l).1 hb).le).2
  exact congrArg Prod.snd (hlong.eq hshort h hb.ne' hB)

omit [Fintype ι] hC h hr in
/-- The columns of mutations at two positive columns with no entry between them commute. -/
theorem polygon_commute (hb : B k l = 0) (hb' : B l k = 0) :
    UpWord [k, l] (B, c) ∧ UpWord [l, k] (B, c) ∧
      ([k, l].foldl frameStep (B, c)).2 = ([l, k].foldl frameStep (B, c)).2 := by
  have hcol : ∀ {a b : ι}, a ≠ b → B a b = 0 → B b a = 0 → 0 ≤ c a → 0 ≤ c b →
      0 ≤ (frameStep (B, c) a).2 b ∧ ∀ j, (frameStep (frameStep (B, c) a) b).2 j =
        if j = b then -c b else if j = a then -c a
        else c j + max (B a j) 0 • c a + max (B b j) 0 • c b := by
    intro a b hab h1 h2 ha hb'
    have hstep : (frameStep (B, c) a).2 b = c b := by
      show columnMutation B a c b = _
      rw [columnMutation_of_nonneg B c ha hab.symm, h1, max_self, zero_smul, add_zero]
    have hp : 0 ≤ (frameStep (B, c) a).2 b := hstep ▸ hb'
    refine ⟨hp, fun j => ?_⟩
    show columnMutation (frameStep (B, c) a).1 b (frameStep (B, c) a).2 j = _
    by_cases hjb : j = b
    · rw [hjb, columnMutation_self, hstep, if_pos rfl]
    rw [columnMutation_of_nonneg _ _ hp hjb, hstep, if_neg hjb]
    by_cases hja : j = a
    · subst hja
      simp [frameStep, matrixMutation_of_eq, columnMutation_self, h2]
    · simp [frameStep, matrixMutation_of_ne id B a b j hab.symm hja, h2,
        columnMutation_of_nonneg B c ha hja, hja]
  obtain ⟨u1, v1⟩ := hcol hkl hb hb' hk hl
  obtain ⟨u2, v2⟩ := hcol hkl.symm hb' hb hl hk
  refine ⟨⟨hk, u1, trivial⟩, ⟨hl, u2, trivial⟩, funext fun j => ?_⟩
  show (frameStep (frameStep (B, c) k) l).2 j = (frameStep (frameStep (B, c) l) k).2 j
  rw [v1, v2]
  rcases eq_or_ne j k with rfl | hjk
  · simp [hkl]
  rcases eq_or_ne j l with rfl | hjl
  · simp [hjk]
  · simp only [if_neg hjk, if_neg hjl]
    abel

end Frame

end SharedLemmas.ClusterType
