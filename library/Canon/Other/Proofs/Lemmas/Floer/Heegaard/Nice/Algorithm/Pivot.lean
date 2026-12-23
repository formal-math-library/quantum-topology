import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Algorithm.Chain
import Mathlib.Data.Set.Card

/-!
# Where the next move is made

The worst face is the farthest bad one of least badness; its pivot is an edge of it towards the
marked faces. Some other edge of it starts a chain of squares that leaves the face, which is
pushed along, or one that returns at the following edge, where one slides.
-/

open Function

noncomputable section

namespace Canon.Floer.Heegaard.SquareMap

variable {M : SquareMap}

/-- The dart `t` is on an edge of a farthest bad face of least badness, and the face beyond it is
nearer to the marked ones. -/
structure IsPivot (M : SquareMap) (t : M.Dart) : Prop where
  isBad : M.IsBad t
  dist_le : ∀ x, M.IsBad x → M.dist x ≤ M.dist t
  badness_le : ∀ x, M.IsBad x → M.dist x = M.dist t → M.badness t ≤ M.badness x
  dist_fB : M.dist (M.fB t) + 1 = M.dist t

theorem exists_isPivot (hcov : M.IsCovered) (h : ∃ x, M.IsBad x) : ∃ t, M.IsPivot t := by
  classical
  obtain ⟨x, hx, hmax⟩ := Set.exists_max_image {x | M.IsBad x} M.dist (Set.toFinite _) h
  obtain ⟨y, ⟨hy, hyd⟩, hmin⟩ := Set.exists_min_image {y | M.IsBad y ∧ M.dist y = M.dist x}
    M.badness (Set.toFinite _) ⟨x, hx, rfl⟩
  obtain ⟨t, hyt, htd⟩ := hcov.exists_dist_fB hy.1
  refine ⟨t, hyt.isBad_iff.1 hy, fun z hz => ?_, fun z hz hzd => ?_, ?_⟩
  · rw [hyt.dist_eq, hyd]; exact hmax z hz
  · rw [hyt.badness_eq]; exact hmin z ⟨hz, by rw [hzd, hyt.dist_eq, hyd]⟩
  · rw [hyt.dist_eq]; exact htd

/-- The `i`-th alpha edge of the face of `t`, counted from the beta edge of `t`, by the end
nearer to that edge. -/
def corner (M : SquareMap) (t : M.Dart) (i : ℕ) : M.Dart := M.rot^[i] (M.sB t)

section Corner

variable (t : M.Dart)

@[simp] theorem corner_zero : M.corner t 0 = M.sB t := rfl

theorem corner_half : M.corner t (M.half t) = M.sB t := by
  simpa [corner] using rot_iterate_half (M.sB t)

@[simp] theorem parity_corner (i : ℕ) : M.parity (M.corner t i) = !M.parity t := by
  simp [corner]

theorem sameFace_corner (i : ℕ) : M.SameFace t (M.corner t i) :=
  (sameFace_sB t).trans (sameFace_rot_iterate i _)

theorem sB_corner_succ (i : ℕ) : M.sB (M.corner t (i + 1)) = M.sA (M.corner t i) := by
  simp [corner, iterate_succ_apply', rot]

theorem sA_corner_last : M.sA (M.corner t (M.half t - 1)) = t := by
  rw [← sB_corner_succ, show M.half t - 1 + 1 = M.half t by have := half_pos t; omega,
    corner_half, M.sB_sB]

variable {t}

theorem corner_inj {i j : ℕ} (hi : i < M.half t) (hj : j < M.half t) :
    M.corner t i = M.corner t j ↔ i = j :=
  iterate_eq_iterate_iff_of_lt_minimalPeriod (by simpa [half] using hi.trans_eq (half_sB t).symm)
    (by simpa [half] using hj.trans_eq (half_sB t).symm)

theorem exists_corner {y : M.Dart} (hy : M.SameFace t y) :
    ∃ i < M.half t, y = M.corner t i ∨ y = M.sA (M.corner t i) := by
  obtain ⟨i, hi, h⟩ := sameFace_iff_exists.1 ((sameFace_sB t).symm.trans hy)
  exact ⟨i, by rwa [half_sB] at hi, h⟩

theorem exists_sA_corner {y : M.Dart} (hy : M.SameFace t y) (hp : M.parity y = M.parity t) :
    ∃ i < M.half t, y = M.sA (M.corner t i) := by
  obtain ⟨i, hi, rfl | rfl⟩ := exists_corner hy
  exacts [absurd hp (by simp), ⟨i, hi, rfl⟩]

theorem not_isPassable_corner (ht : M.IsBad t) {d : ℕ} (i : ℕ) :
    ¬ M.IsPassable d (M.corner t i) := fun h => by
  have h₁ := h.2.1
  rw [(sameFace_corner t i).half_eq] at h₁
  have := ht.2
  omega

theorem colour_corner {col : M.Dart → Bool} (hB : ∀ x, col (M.sB x) = col x) {j k : ℕ}
    (hjk : j < k)
    (hz : ∀ m < M.half t, col (M.sA (M.corner t m)) ≠ col (M.corner t m) ↔ m = j ∨ m = k) :
    ∀ m ≤ M.half t, col (M.corner t m) =
      if j < m ∧ m ≤ k then !col (M.sB t) else col (M.sB t) := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := hz m (by omega)
    rw [← sB_corner_succ, hB, ih (by omega)] at hstep
    generalize col (M.corner t (m + 1)) = a, col (M.sB t) = v at hstep ⊢
    rcases lt_trichotomy m j with h | rfl | h
    · have hne : ¬ (m = j ∨ m = k) := by omega
      simp [show ¬ j < m by omega, show ¬ j < m + 1 by omega, hne] at hstep ⊢
      exact hstep
    · simp [show m + 1 ≤ k by omega] at hstep ⊢
      cases a <;> simp_all
    · rcases lt_trichotomy m k with h' | rfl | h'
      · have hne : ¬ (m = j ∨ m = k) := by omega
        simp [h, show m ≤ k by omega, show j < m + 1 by omega, show m + 1 ≤ k by omega, hne]
          at hstep ⊢
        cases a <;> simp_all
      · simp [h] at hstep ⊢
        cases a <;> simp_all
      · have hne : ¬ (m = j ∨ m = k) := by omega
        simp [show ¬ m ≤ k by omega, show ¬ m + 1 ≤ k by omega, hne] at hstep ⊢
        exact hstep

end Corner

variable {t : M.Dart}

/-- If a chain leaves the face at edge `j` and returns at edge `k`, a chain from an edge between
them that returns does so between them. -/
theorem IsPlanar.returns_between (hpl : M.IsPlanar) (ht : M.IsBad t) {d j k N : ℕ}
    (hjk : j + 1 < k) (hk : k < M.half t) (hN : M.IsChain d (M.corner t j) N)
    (hend : M.fA (M.next^[N] (M.corner t j)) = M.sA (M.corner t k)) {i N' : ℕ}
    (hi : i < M.half t) (hN' : M.IsChain d (M.corner t (j + 1)) N')
    (hend' : M.fA (M.next^[N'] (M.corner t (j + 1))) = M.sA (M.corner t i)) :
    j ≤ i ∧ i < k := by
  set p := M.corner t j
  let z : Set M.Dart := {x | ∃ m ≤ N, x = M.next^[m] p ∨ x = M.sA (M.next^[m] p) ∨
    x = M.fA (M.next^[m] p) ∨ x = M.fA (M.sA (M.next^[m] p))}
  have hsA : ∀ x ∈ z, M.sA x ∈ z := by
    rintro x ⟨m, hm, rfl | rfl | rfl | rfl⟩ <;> refine ⟨m, hm, ?_⟩ <;> simp [M.sA_fA]
  have hfA : ∀ x ∈ z, M.fA x ∈ z := by
    rintro x ⟨m, hm, rfl | rfl | rfl | rfl⟩ <;> refine ⟨m, hm, ?_⟩ <;> simp
  have hpass : ∀ x ∈ z, ¬ M.IsPassable d x →
      x = p ∨ x = M.sA p ∨ x = M.corner t k ∨ x = M.sA (M.corner t k) := by
    rintro x ⟨m, hm, rfl | rfl | rfl | rfl⟩ hx
    · obtain - | m := m
      exacts [Or.inl rfl, absurd (hN.passable_succ (by omega)) hx]
    · obtain - | m := m
      exacts [Or.inr (Or.inl rfl),
        absurd ((sameFace_sA _).isPassable_iff.1 (hN.passable_succ (by omega))) hx]
    · rcases hm.lt_or_eq with h | rfl
      exacts [absurd (hN.passable m h) hx, Or.inr (Or.inr (Or.inr hend))]
    · rcases hm.lt_or_eq with h | rfl
      · rw [← M.sA_fA] at hx
        exact absurd ((sameFace_sA _).isPassable_iff.1 (hN.passable m h)) hx
      · exact Or.inr (Or.inr (Or.inl (by rw [← M.sA_fA, hend, M.sA_sA])))
  have hsB : ∀ x, M.IsPassable d x → x ∈ z → M.sB x ∈ z := by
    rintro x hx ⟨m, hm, rfl | rfl | rfl | rfl⟩
    · obtain - | m := m
      · exact absurd hx (not_isPassable_corner ht j)
      · exact ⟨m, by omega, by simp [iterate_succ_apply', next]⟩
    · obtain - | m := m
      · exact absurd ((sameFace_sA _).isPassable_iff.2 hx) (not_isPassable_corner ht j)
      · refine ⟨m, by omega, ?_⟩
        rw [← sA_sB_comm (hN.passable_succ (by omega)).2.1]
        simp [iterate_succ_apply', next, M.sA_fA]
    · have h : m < N := lt_of_le_of_ne hm fun e => hN.stop (e ▸ hx)
      exact ⟨m + 1, h, Or.inl (iterate_succ_apply' M.next m p).symm⟩
    · rw [← M.sA_fA] at hx ⊢
      have hx' := (sameFace_sA _).isPassable_iff.2 hx
      have h : m < N := lt_of_le_of_ne hm fun e => hN.stop (e ▸ hx')
      refine ⟨m + 1, h, Or.inr (Or.inl ?_)⟩
      rw [← sA_sB_comm hx'.2.1, iterate_succ_apply', next]
  have hzA : ∀ x, M.sA x ∈ z ↔ x ∈ z := fun x => ⟨fun h => by simpa using hsA _ h, hsA x⟩
  have hzf : ∀ x, M.fA x ∈ z ↔ x ∈ z := fun x => ⟨fun h => by simpa using hfA _ h, hfA x⟩
  have hp : p ∈ z := ⟨0, N.zero_le, Or.inl rfl⟩
  have hq : M.corner t k ∈ z := by
    rw [← hzA, ← hend]
    exact ⟨N, le_rfl, Or.inr (Or.inr (Or.inl rfl))⟩
  have hne : p ≠ M.corner t k := fun e => by
    have := (corner_inj (by omega) hk).1 e
    omega
  obtain ⟨col, hB, hA, hcol⟩ := hpl z hzA hzf fun x => by
    by_cases hx : ∃ y, M.SameFace x y ∧ y ∈ z
    swap
    · exact Or.inl ((Set.ncard_eq_zero (Set.toFinite _)).2
        (Set.eq_empty_iff_forall_notMem.2 fun y hy => hx ⟨y, hy⟩))
    obtain ⟨y, hxy, hy⟩ := hx
    right
    by_cases hyP : M.IsPassable d y
    · have hface : {w | M.SameFace x w ∧ w ∈ z} = {w | M.SameFace y w} := by
        ext w
        refine ⟨fun h => hxy.symm.trans h.1, fun h => ⟨hxy.trans h, ?_⟩⟩
        exact (SameFace.mem_of_closed (T := {w | M.SameFace y w ∧ w ∈ z}) (fun v hv =>
          ⟨⟨sameFace_sA_right.2 hv.1, hsA _ hv.2⟩,
            ⟨sameFace_sB_right.2 hv.1, hsB _ (hv.1.isPassable_iff.1 hyP) hv.2⟩⟩)
          h ⟨.refl _, hy⟩).2
      rw [hface, ncard_face, hyP.2.1]
    · have hty : M.SameFace t y := by
        rcases hpass y hy hyP with rfl | rfl | rfl | rfl
        exacts [sameFace_corner t j, sameFace_sA_right.2 (sameFace_corner t j),
          sameFace_corner t k, sameFace_sA_right.2 (sameFace_corner t k)]
      have hface : {w | M.SameFace x w ∧ w ∈ z} =
          {p, M.sA p, M.corner t k, M.sA (M.corner t k)} := by
        ext w
        refine ⟨fun h => ?_, fun h => ⟨hxy.trans (hty.symm.trans ?_), ?_⟩⟩
        · simpa using hpass w h.2 fun hw => hyP ((hxy.symm.trans h.1).isPassable_iff.2 hw)
        · rcases h with rfl | rfl | rfl | rfl
          exacts [sameFace_corner t j, sameFace_sA_right.2 (sameFace_corner t j),
            sameFace_corner t k, sameFace_sA_right.2 (sameFace_corner t k)]
        · rcases h with rfl | rfl | rfl | rfl
          exacts [hp, (hzA _).2 hp, hq, (hzA _).2 hq]
      have h₁ : p ≠ M.sA p := (M.sA_ne_self p).symm
      have h₂ : p ≠ M.sA (M.corner t k) := M.ne_of_parity (by simp [p])
      have h₃ : M.sA p ≠ M.corner t k := M.ne_of_parity (by simp [p])
      have h₄ : M.sA p ≠ M.sA (M.corner t k) := fun e => hne (M.sA_injective e)
      rw [hface, Set.ncard_insert_of_notMem (by simp [h₁, hne, h₂]),
        Set.ncard_insert_of_notMem (by simp [h₃, h₄]), Set.ncard_pair (M.sA_ne_self _).symm]
  have hc := colour_corner hB (show j < k by omega) fun m hm => by
    rw [← hcol]
    refine ⟨fun h => ?_, ?_⟩
    · rcases hpass _ h (not_isPassable_corner ht m) with e | e | e | e
      · exact Or.inl ((corner_inj hm (by omega)).1 e)
      · simpa [p] using congrArg M.parity e
      · exact Or.inr ((corner_inj hm hk).1 e)
      · simpa using congrArg M.parity e
    · rintro (rfl | rfl)
      exacts [hp, hq]
  have hq' : M.corner t (j + 1) ∉ z := fun h => by
    rcases hpass _ h (not_isPassable_corner ht _) with e | e | e | e
    · have := (corner_inj (by omega) (by omega)).1 e
      omega
    · simpa [p] using congrArg M.parity e
    · have := (corner_inj (by omega) hk).1 e
      omega
    · simpa using congrArg M.parity e
  have := hN'.col_eq hzf hsB hB hA hq'
  rw [hend', ← sB_corner_succ, hB, hc (i + 1) (by omega), hc (j + 1) (by omega)] at this
  by_contra hout
  simp [show j + 1 ≤ k by omega] at this
  exact hout this

/-- Some edge of the face of `t`, neither the first nor the last, starts a chain that leaves the
face, or some edge starts one that returns at the following edge. -/
theorem exists_finger_or_slide (hpl : M.IsPlanar) (ht : M.IsBad t) (d : ℕ) :
    (∃ j N, 0 < j ∧ j + 1 < M.half t ∧ M.IsChain d (M.corner t j) N ∧
        ¬ M.SameFace t (M.fA (M.next^[N] (M.corner t j)))) ∨
      ∃ j N, j + 1 < M.half t ∧ M.IsChain d (M.corner t j) N ∧
        M.fA (M.next^[N] (M.corner t j)) = M.sA (M.corner t (j + 1)) := by
  have hn : 2 < M.half t := ht.2
  have hret : ∀ {j N : ℕ}, M.SameFace t (M.fA (M.next^[N] (M.corner t j))) →
      ∃ i < M.half t, M.fA (M.next^[N] (M.corner t j)) = M.sA (M.corner t i) := fun h =>
    exists_sA_corner h (by simp)
  have hback : ∀ {a b N : ℕ}, M.IsChain d (M.corner t a) N →
      M.fA (M.next^[N] (M.corner t a)) = M.sA (M.corner t b) →
      M.IsChain d (M.corner t b) N ∧
        M.fA (M.next^[N] (M.corner t b)) = M.sA (M.corner t a) := fun {a b N} hN he => by
    have e : M.fA (M.sA (M.next^[N] (M.corner t a))) = M.corner t b := by
      rw [← M.sA_fA, he, M.sA_sA]
    refine ⟨e ▸ hN.reverse (not_isPassable_corner ht a), ?_⟩
    rw [← e, hN.next_iterate_reverse le_rfl, M.fA_fA, Nat.sub_self, iterate_zero_apply]
  have hself : ∀ {a N : ℕ}, M.IsChain d (M.corner t a) N →
      M.fA (M.next^[N] (M.corner t a)) ≠ M.sA (M.corner t a) := fun {a N} hN he =>
    hN.ne_reverse le_rfl N.zero_le (by rw [iterate_zero_apply, ← he, M.fA_fA])
  have main : ∀ g j k N, k ≤ j + g → 0 < j → j < k → k < M.half t →
      M.IsChain d (M.corner t j) N → M.fA (M.next^[N] (M.corner t j)) = M.sA (M.corner t k) →
      (∃ j N, 0 < j ∧ j + 1 < M.half t ∧ M.IsChain d (M.corner t j) N ∧
          ¬ M.SameFace t (M.fA (M.next^[N] (M.corner t j)))) ∨
        ∃ j N, j + 1 < M.half t ∧ M.IsChain d (M.corner t j) N ∧
          M.fA (M.next^[N] (M.corner t j)) = M.sA (M.corner t (j + 1)) := by
    intro g
    induction g with
    | zero => intros; omega
    | succ g ih =>
      intro j k N hg hj hjk hk hN he
      rcases (show j + 1 ≤ k from hjk).eq_or_lt with rfl | hlt
      · exact Or.inr ⟨j, N, hk, hN, he⟩
      obtain ⟨N', hN'⟩ := exists_isChain (not_isPassable_corner ht (d := d) (j + 1))
      by_cases hin : M.SameFace t (M.fA (M.next^[N'] (M.corner t (j + 1))))
      swap
      · exact Or.inl ⟨j + 1, N', by omega, by omega, hN', hin⟩
      obtain ⟨i, hi, he'⟩ := hret hin
      obtain ⟨hji, hik⟩ := hpl.returns_between ht hlt hk hN he hi hN' he'
      have h₁ : i ≠ j + 1 := fun e => hself hN' (e ▸ he')
      have h₂ : i ≠ j := fun e => by
        obtain ⟨hb, hbe⟩ := hback hN' (e ▸ he')
        obtain rfl := hb.unique hN
        have := (corner_inj (by omega) hk).1 (M.sA_injective (hbe.symm.trans he))
        omega
      exact ih (j + 1) i N' (by omega) (by omega) (by omega) hi hN' he'
  obtain ⟨N, hN⟩ := exists_isChain (not_isPassable_corner ht (d := d) 1)
  by_cases hin : M.SameFace t (M.fA (M.next^[N] (M.corner t 1)))
  swap
  · exact Or.inl ⟨1, N, one_pos, by omega, hN, hin⟩
  obtain ⟨k, hk, he⟩ := hret hin
  rcases k with - | k
  · obtain ⟨hb, hbe⟩ := hback hN he
    exact Or.inr ⟨0, N, by omega, hb, hbe⟩
  have : k + 1 ≠ 1 := fun e => hself hN (he.trans (by rw [e]))
  exact main (k + 1) 1 (k + 1) N (by omega) one_pos (by omega) hk hN he

end Canon.Floer.Heegaard.SquareMap

end
