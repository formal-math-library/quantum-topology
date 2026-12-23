import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Algorithm.Measure

/-!
# Pushing along a chain of squares

Pushing an edge across all the edges of a chain is a sequence of single fingers, each starting at
the tip of the one before.
-/

open Function

noncomputable section

namespace Canon.Floer.Heegaard.SquareMap

variable {M : SquareMap} {t : M.Dart} {n : ℕ}

theorem sameFace_alphaEnd {a : Fin (n + 1) → M.Dart} (i : Fin (n + 1)) (e f : Bool) :
    M.SameFace (if f then M.fA (a i) else a i) (alphaEnd a (i, e, f)) := by
  cases e <;> cases f <;> simp [alphaEnd, ← M.sA_fA, sameFace_sA_right, SameFace.refl]

theorem sameFace_betaEnd (e k : Bool) :
    M.SameFace (if k then M.fB t else t) (betaEnd t (e, k)) := by
  cases e <;> cases k <;> simp [betaEnd, ← M.sB_fB, sameFace_sB_right, SameFace.refl]

theorem sA_alphaEnd (a : Fin (n + 1) → M.Dart) (i : Fin (n + 1)) (e f : Bool) :
    M.sA (alphaEnd a (i, e, f)) = alphaEnd a (i, !e, f) := by
  cases e <;> cases f <;> simp [alphaEnd, M.sA_fA]

theorem sB_betaEnd (e k : Bool) : M.sB (betaEnd t (e, k)) = betaEnd t (!e, k) := by
  cases e <;> cases k <;> simp [betaEnd, M.sB_fB]

section Values

variable {a : Fin (n + 1) → M.Dart} (h : M.CanPush t a)

theorem push_sA_alphaEnd (i : Fin (n + 1)) (e f : Bool) :
    (M.push t a h).sA (.inl (alphaEnd a (i, e, f))) = .inr (i, e, f, false) := by
  simp [push, pushSA, h.alphaEnd_injective.extend_apply]

theorem push_sA_inl {x : M.Dart} (hx : ¬ ∃ q, alphaEnd a q = x) :
    (M.push t a h).sA (.inl x) = .inl (M.sA x) := by
  simp [push, pushSA, extend_apply' _ _ _ hx]

theorem push_sB_betaEnd (e k : Bool) :
    (M.push t a h).sB (.inl (betaEnd t (e, k))) = .inr (0, e, false, k) := by
  simp [push, pushSB, (betaEnd_injective t).extend_apply]

theorem push_sB_inl {x : M.Dart} (hx : ¬ ∃ q, betaEnd t q = x) :
    (M.push t a h).sB (.inl x) = .inl (M.sB x) := by
  simp [push, pushSB, extend_apply' _ _ _ hx]

theorem push_sA_inr_outer (i : Fin (n + 1)) (e f : Bool) :
    (M.push t a h).sA (.inr (i, e, f, false)) = .inl (alphaEnd a (i, e, f)) := rfl

theorem push_sA_inr_inner (i : Fin (n + 1)) (e f : Bool) :
    (M.push t a h).sA (.inr (i, e, f, true)) = .inr (i, !e, f, true) := rfl

theorem push_sB_zero (e k : Bool) :
    (M.push t a h).sB (.inr (0, e, false, k)) = .inl (betaEnd t (e, k)) := by
  simp [push, pushSB]

theorem push_sB_succ (i : Fin n) (e k : Bool) :
    (M.push t a h).sB (.inr (i.succ, e, false, k)) = .inr (i.castSucc, e, true, k) := by
  simp [push, pushSB]

theorem push_sB_castSucc (i : Fin n) (e k : Bool) :
    (M.push t a h).sB (.inr (i.castSucc, e, true, k)) = .inr (i.succ, e, false, k) := by
  simp [push, pushSB]

theorem push_sB_last (e k : Bool) :
    (M.push t a h).sB (.inr (Fin.last n, e, true, k)) = .inr (Fin.last n, !e, true, k) := by
  simp [push, pushSB]

theorem push_fB_inl (x : M.Dart) : (M.push t a h).fB (.inl x) = .inl (M.fB x) := rfl

end Values

theorem push_congr {a b : Fin (n + 1) → M.Dart} (e : a = b) (ha : M.CanPush t a)
    (hb : M.CanPush t b) : M.push t a ha = M.push t b hb := by
  subst e; rfl

theorem IsPivot.dist_fB_lt (ht : M.IsPivot t) : M.dist (M.fB t) < M.dist t := by
  have := ht.dist_fB
  omega

theorem IsPivot.not_isPassable (ht : M.IsPivot t) {d : ℕ} : ¬ M.IsPassable d t := fun h => by
  have h₁ := h.2.1
  have h₂ := ht.isBad.2
  omega

/-- A face that meets the edge of `t` is not passable. -/
theorem IsPivot.not_isPassable_betaEnd (ht : M.IsPivot t) (q : Bool × Bool) :
    ¬ M.IsPassable (M.dist t) (betaEnd t q) := by
  obtain ⟨e, k⟩ := q
  rw [← (sameFace_betaEnd e k).isPassable_iff]
  cases k
  · exact ht.not_isPassable
  · exact fun h => absurd h.2.2 ht.dist_fB_lt.not_ge

/-- The first `m + 1` edges of the chain from `p`. -/
def chainEdge (M : SquareMap) (p : M.Dart) (m : ℕ) (i : Fin (m + 1)) : M.Dart :=
  M.next^[(i : ℕ)] p

variable {d N m : ℕ} {p : M.Dart}

theorem IsChain.canPush (h : M.IsChain d p N) (hp : ¬ M.IsPassable d p) (hm : m ≤ N)
    (hpar : M.parity p = !M.parity t) (hpm : ¬ M.marked p) (ht : ¬ M.marked t) :
    M.CanPush t (M.chainEdge p m) where
  parity_eq i := by simp [chainEdge, hpar]
  separated i j hij := by
    refine ⟨fun e => ?_, h.ne_reverse (by omega) (by omega)⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · exact h.not_sameFace hp hlt (by omega)
        (by simp only [chainEdge] at e; rw [e]; exact .refl _)
    · exact h.not_sameFace hp hlt (by omega)
        (by simp only [chainEdge] at e; rw [e]; exact .refl _)
  not_marked := ht
  not_marked_near i := by
    obtain ⟨i, hi⟩ := i
    obtain - | i := i
    exacts [hpm, (h.passable_succ (by omega)).1]
  not_marked_far i := (h.passable _ (by simp only [Fin.val_castSucc]; omega)).1

/-- The darts after one more finger at the tip, as darts after a longer push. -/
def tipEquiv (α : Type*) (m : ℕ) :
    (α ⊕ Fin (m + 1) × Bool × Bool × Bool) ⊕ Fin 1 × Bool × Bool × Bool ≃
      α ⊕ Fin (m + 2) × Bool × Bool × Bool where
  toFun
    | .inl (.inl x) => .inl x
    | .inl (.inr (i, r)) => .inr (i.castSucc, r)
    | .inr (_, r) => .inr (Fin.last (m + 1), r)
  invFun
    | .inl x => .inl (.inl x)
    | .inr (i, r) => Fin.lastCases (.inr (0, r)) (fun i => .inl (.inr (i, r))) i
  left_inv := by
    rintro ((x | ⟨i, r⟩) | ⟨i, r⟩)
    · simp
    · simp
    · simp [Fin.fin_one_eq_zero i]
  right_inv := by
    rintro (x | ⟨i, r⟩)
    · simp
    · cases i using Fin.lastCases <;> simp

variable {j : ℕ}

/-- One more finger at the tip lengthens the push by one. -/
theorem IsPivot.step_push (ht : M.IsPivot t) (h : M.IsChain (M.dist t) (M.corner t j) N)
    (hm : m + 1 ≤ N) (ha : M.CanPush t (M.chainEdge (M.corner t j) m))
    (hb : M.CanPush t (M.chainEdge (M.corner t j) (m + 1))) :
    (M.push t _ ha).Step (M.push t _ hb) := by
  set p := M.corner t j
  set a := M.chainEdge p m
  set b := M.chainEdge p (m + 1)
  set P := M.push t a ha
  have hp : ¬ M.IsPassable (M.dist t) p := not_isPassable_corner ht.isBad j
  have hab : ∀ i e f, alphaEnd b (Fin.castSucc i, e, f) = alphaEnd a (i, e, f) := fun i e f => by
    cases e <;> cases f <;> rfl
  have hlast : b (Fin.last (m + 1)) = M.next (a (Fin.last m)) := iterate_succ_apply' M.next m p
  have hsq : M.IsPassable (M.dist t) (M.fA (a (Fin.last m))) := h.passable m (by omega)
  have hnb : ∀ x, M.SameFace (M.fA (a (Fin.last m))) x → ¬ ∃ q, betaEnd t q = x := by
    rintro x hx ⟨q, rfl⟩
    exact ht.not_isPassable_betaEnd q (hx.isPassable_iff.1 hsq)
  have hnew : ∀ e f, ¬ ∃ q, alphaEnd a q = alphaEnd b (Fin.last (m + 1), e, f) := by
    rintro e f ⟨⟨i, e', f'⟩, hq⟩
    rw [← hab] at hq
    exact (Fin.castSucc_lt_last i).ne (congrArg Prod.fst (hb.alphaEnd_injective hq))
  let u : P.Dart := .inr (Fin.last m, true, true, false)
  let v : P.Dart := .inl (b (Fin.last (m + 1)))
  have huv : P.SameFace u v := by
    have e₁ : P.sB u = .inr (Fin.last m, false, true, false) := push_sB_last ha _ _
    have e₂ : P.sA (P.sB u) = .inl (M.fA (a (Fin.last m))) := by rw [e₁]; rfl
    have e₃ : P.sB (P.sA (P.sB u)) = v := by
      rw [e₂, push_sB_inl ha (hnb _ (.refl _))]
      exact congrArg Sum.inl hlast.symm
    exact e₃ ▸ sameFace_sB_right.2 (sameFace_sA_right.2 (sameFace_sB u))
  have hu : ¬ P.marked u := hsq.1
  have hu' : ¬ P.SameFace u (P.fB u) := fun hs => by
    obtain ⟨e, he⟩ := hs.symm.mem_of_closed
      (T := {z : P.Dart | ∃ e, z = .inr (Fin.last m, e, true, true)})
      (by rintro - ⟨e, rfl⟩; exact ⟨⟨!e, rfl⟩, ⟨!e, push_sB_last ha e true⟩⟩) ⟨true, rfl⟩
    exact Bool.false_ne_true
      (congrArg (fun z : Fin _ × Bool × Bool × Bool => z.2.2.2) (Sum.inr_injective he))
  have hv' : ¬ P.SameFace u (P.fA v) := fun hs => by
    have hclosed := hs.mem_of_closed
      (T := {z : P.Dart | (∃ x, z = .inl x ∧ M.SameFace (M.fA (a (Fin.last m))) x) ∨
        ∃ e, z = .inr (Fin.last m, e, true, false)}) ?_ (Or.inr ⟨true, rfl⟩)
    · rcases hclosed with ⟨x, hx, hs'⟩ | ⟨e, he⟩
      · obtain rfl : x = M.fA (b (Fin.last (m + 1))) := (Sum.inl_injective hx).symm
        rcases (show m + 1 ≤ N from hm).lt_or_eq with hlt | rfl
        · refine h.not_sameFace hp (i := m + 1) (j := m + 2) (by omega) (by omega) ?_
          rw [iterate_succ_apply' M.next (m + 1), iterate_succ_apply' M.next m]
          rw [hlast] at hs'
          exact (sameFace_next _).symm.trans (hs'.trans (sameFace_next _))
        · exact h.stop (hs'.isPassable_iff.1 hsq)
      · exact absurd he Sum.inl_ne_inr
    · rintro z (⟨x, rfl, hx⟩ | ⟨e, rfl⟩)
      · refine ⟨?_, Or.inl ⟨_, push_sB_inl ha (hnb x hx), sameFace_sB_right.2 hx⟩⟩
        by_cases hr : ∃ q, alphaEnd a q = x
        swap
        · exact Or.inl ⟨_, push_sA_inl ha hr, sameFace_sA_right.2 hx⟩
        obtain ⟨⟨i, e, f⟩, rfl⟩ := hr
        have hs'' := hx.trans (sameFace_alphaEnd i e f).symm
        cases f
        · refine absurd ?_ (h.not_sameFace hp (i := (i : ℕ)) (j := m + 1) (by omega) hm)
          rw [iterate_succ_apply' M.next m]
          exact hs''.symm.trans (sameFace_next _)
        · cases i using Fin.lastCases with
          | last => exact Or.inr ⟨e, push_sA_alphaEnd ha _ _ _⟩
          | cast i =>
            refine absurd ?_ (h.not_sameFace hp (i := (i : ℕ) + 1) (j := m + 1) (by omega) hm)
            rw [iterate_succ_apply' M.next i, iterate_succ_apply' M.next m]
            exact (sameFace_next _).symm.trans (hs''.symm.trans (sameFace_next _))
      · refine ⟨Or.inl ⟨_, rfl, ?_⟩, Or.inr ⟨!e, push_sB_last ha e false⟩⟩
        simpa using sameFace_alphaEnd (a := a) (Fin.last m) e true
  have hpar : P.parity v = !P.parity u := by
    simp [P, u, v, push, hb.parity_eq]
  let hf : P.CanFinger u v := ⟨hpar, huv, hu, hu', hv'⟩
  refine Or.inl ⟨u, v, hf, ⟨?_⟩⟩
  have hA : ∀ e f, alphaEnd (fun _ : Fin 1 => v) (0, e, f) =
      (.inl (alphaEnd b (Fin.last (m + 1), e, f)) : P.Dart) := fun e f => by
    have hs : P.sA v = .inl (M.sA (b (Fin.last (m + 1)))) := push_sA_inl ha (hnew false false)
    cases e <;> cases f <;> simp only [alphaEnd, hs] <;> rfl
  have hB : ∀ e k, betaEnd u (e, k) = (.inr (Fin.last m, e, true, k) : P.Dart) := fun e k => by
    have hs : P.sB u = .inr (Fin.last m, false, true, false) := push_sB_last ha _ _
    cases e <;> cases k <;> simp only [betaEnd, hs] <;> rfl
  refine
    { toEquiv := tipEquiv M.Dart m
      map_sA := ?_
      map_sB := ?_
      map_fA := by rintro ((x | ⟨i, r⟩) | ⟨i, r⟩) <;> rfl
      map_fB := by rintro ((x | ⟨i, r⟩) | ⟨i, r⟩) <;> rfl
      map_marked := ?_ }
  · rintro (z | ⟨i, e, f, k⟩)
    · by_cases hz : ∃ q, alphaEnd (fun _ : Fin 1 => v) q = z
      · obtain ⟨⟨i, e, f⟩, rfl⟩ := hz
        rw [Fin.fin_one_eq_zero i]
        refine (congrArg _ (push_sA_alphaEnd hf.canPush 0 e f)).trans ?_
        rw [hA]
        exact (push_sA_alphaEnd hb _ e f).symm
      · refine (congrArg _ (push_sA_inl hf.canPush hz)).trans ?_
        rcases z with x | ⟨i, e, f, _ | _⟩
        · by_cases hx : ∃ q, alphaEnd a q = x
          · obtain ⟨⟨i, e, f⟩, rfl⟩ := hx
            refine (congrArg (tipEquiv M.Dart m) (congrArg Sum.inl
              (push_sA_alphaEnd ha i e f))).trans ?_
            rw [← hab]
            exact (push_sA_alphaEnd hb _ e f).symm
          · have hx' : ¬ ∃ q, alphaEnd b q = x := by
              rintro ⟨⟨i, e, f⟩, rfl⟩
              cases i using Fin.lastCases with
              | last => exact hz ⟨(0, e, f), hA e f⟩
              | cast i => exact hx ⟨(i, e, f), (hab i e f).symm⟩
            exact (congrArg (tipEquiv M.Dart m) (congrArg Sum.inl (push_sA_inl ha hx))).trans
              (push_sA_inl hb hx').symm
        · exact congrArg Sum.inl (hab i e f).symm
        · rfl
    · rw [Fin.fin_one_eq_zero i]
      cases k
      · refine congrArg (tipEquiv M.Dart m) (congrArg Sum.inl (hA e f)) |>.trans ?_
        rfl
      · rfl
  · rintro (z | ⟨i, e, f, k⟩)
    · by_cases hz : ∃ q, betaEnd u q = z
      · obtain ⟨⟨e, k⟩, rfl⟩ := hz
        refine (congrArg _ (push_sB_betaEnd hf.canPush e k)).trans ?_
        rw [hB]
        exact (push_sB_castSucc hb (Fin.last m) e k).symm
      · refine (congrArg _ (push_sB_inl hf.canPush hz)).trans ?_
        rcases z with x | ⟨i, e, _ | _, k⟩
        · by_cases hx : ∃ q, betaEnd t q = x
          · obtain ⟨⟨e, k⟩, rfl⟩ := hx
            exact (congrArg (tipEquiv M.Dart m) (congrArg Sum.inl
              (push_sB_betaEnd ha e k))).trans (push_sB_betaEnd hb e k).symm
          · exact (congrArg (tipEquiv M.Dart m) (congrArg Sum.inl (push_sB_inl ha hx))).trans
              (push_sB_inl hb hx).symm
        · cases i using Fin.cases with
          | zero =>
            exact (congrArg (tipEquiv M.Dart m) (congrArg Sum.inl (push_sB_zero ha e k))).trans
              (push_sB_zero hb e k).symm
          | succ i =>
            exact (congrArg (tipEquiv M.Dart m) (congrArg Sum.inl (push_sB_succ ha i e k))).trans
              ((push_sB_succ hb i.castSucc e k).symm)
        · cases i using Fin.lastCases with
          | last => exact absurd ⟨(e, k), hB e k⟩ hz
          | cast i =>
            exact (congrArg (tipEquiv M.Dart m) (congrArg Sum.inl
              (push_sB_castSucc ha i e k))).trans (push_sB_castSucc hb i.castSucc e k).symm
    · rw [Fin.fin_one_eq_zero i]
      cases f
      · refine (congrArg _ (push_sB_zero hf.canPush e k)).trans ?_
        rw [hB]
        exact (push_sB_succ hb (Fin.last m) e k).symm
      · exact (congrArg _ (push_sB_last hf.canPush e k)).trans
          (push_sB_last hb e k).symm
  · rintro ((x | ⟨i, e, f, k⟩) | ⟨i, e, f, k⟩)
    · rfl
    · cases f <;> cases k
      · rfl
      · exact and_congr_left' Fin.castSucc_eq_zero_iff
      · rfl
      · rfl
    · rw [Fin.fin_one_eq_zero i]
      cases f <;> cases k
      · rfl
      · exact iff_of_false (fun h => (Fin.last_pos' (n := m + 1)).ne h.1.symm) fun h => h.2.elim
      · rfl
      · rfl

/-- Pushing along a chain is a sequence of fingers. -/
theorem IsPivot.reflTransGen_push (ht : M.IsPivot t) (h : M.IsChain (M.dist t) (M.corner t j) N)
    (hne : ¬ M.SameFace t (M.fA (M.next^[N] (M.corner t j))))
    (ha : M.CanPush t (M.chainEdge (M.corner t j) N)) :
    Relation.ReflTransGen Step M (M.push t _ ha) := by
  set p := M.corner t j
  have hp : ¬ M.IsPassable (M.dist t) p := not_isPassable_corner ht.isBad j
  have htp : M.SameFace t p := sameFace_corner t j
  have hpm : ¬ M.marked p := fun hm => ht.isBad.1 (htp.marked_iff.2 hm)
  have hcp : ∀ k ≤ N, M.CanPush t (M.chainEdge p k) := fun k hk =>
    h.canPush hp hk (parity_corner t j) hpm ht.isBad.1
  suffices key : ∀ k (hk : k ≤ N), Relation.ReflTransGen Step M (M.push t _ (hcp k hk)) from
    key N le_rfl
  intro k
  induction k with
  | zero =>
    intro hk
    have hbeta : ¬ M.SameFace t (M.fB t) := fun hs => ht.dist_fB_lt.ne hs.dist_eq
    have halpha : ¬ M.SameFace t (M.fA p) := by
      rcases hk.lt_or_eq with hlt | rfl
      · exact fun hs => ht.not_isPassable (hs.isPassable_iff.2 (h.passable 0 hlt))
      · exact hne
    let hf : M.CanFinger t p := ⟨parity_corner t j, htp, ht.isBad.1, hbeta, halpha⟩
    refine .single (Or.inl ⟨t, p, hf, ⟨?_⟩⟩)
    rw [finger, push_congr (funext fun i : Fin 1 => ?_) hf.canPush (hcp 0 hk)]
    · exact ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        fun _ => .rfl⟩
    · rw [Fin.fin_one_eq_zero i]; rfl
  | succ k ih =>
    intro hk
    exact (ih (by omega)).tail (ht.step_push h hk _ _)

end Canon.Floer.Heegaard.SquareMap

end
