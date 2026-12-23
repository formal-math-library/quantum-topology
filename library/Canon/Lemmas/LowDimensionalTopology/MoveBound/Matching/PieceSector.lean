/-
The pieces of paths, sector by sector.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Beside

/-!
# Pieces of paths, sector by sector

A piece has only interior points.  A set of whole polygons off the boundary that holds the piece of
a path and has its frontier on the path is that piece.  For paths side by side the pieces are in
the same sector at all points of the paths or in opposite sectors at all of them.

## Main results

* `LowDimensionalTopology.Matching.Sheet.exists_inl_of_mem`: the points of a piece are interior.
* `LowDimensionalTopology.Matching.Sheet.mem_iff_of_notMem_range`: off the path a point is in or out.
* `LowDimensionalTopology.Matching.Sheet.Path.eq_of_frontier_subset`: **the piece is unique**.
* `LowDimensionalTopology.Matching.Sheet.Path.IsBeside.sector_iff`: same or opposite sectors.
-/

namespace LowDimensionalTopology.Matching.Sheet

open Equiv StateCircles FlagSurface NormalSurfaces.Knottedness

variable {n : ℕ} [NeZero n] {R : Rim n} {S : Sheet R} {m : ℕ}

/-- The points of a piece are interior points. -/
theorem exists_inl_of_mem {K : Set (R.Flag S.pts)}
    (hK : IsPiece S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts)
      S.isBorderedSurface.invol₂ K) {u : R.Flag S.pts} (hu : u ∈ K) :
    ∃ q, u.1.2.1 = .inl q := by
  obtain ⟨⟨k, p, b⟩, hp⟩ := u
  rcases p with q | ⟨s, l⟩
  · exact ⟨q, rfl⟩
  obtain ⟨x₀, hx₀, hx₀'⟩ := S.exists_boundary_flag s
  refine absurd hx₀' (hK.interior_of_circle hu (S.circle_of_pointOf_eq ?_))
  obtain ⟨⟨k', p', b'⟩, hp'⟩ := x₀
  simp only [Prod.mk.injEq] at hx₀
  obtain ⟨-, rfl, -⟩ := hx₀
  simp [Rim.startPt, pointOf_inr]

/-- A point off the path is in or out after every level and on both sides. -/
theorem mem_iff_of_notMem_range (P : S.Path m) {K : Set (R.Flag S.pts)}
    (h₁ : ∀ x, R.changeSide S.pts x ∈ K ↔ x ∈ K)
    (hsub : ∀ x, ¬ (x ∈ K ↔ R.changePolygon S.pts x ∈ K) → x ∈ P.flags)
    {q : Fin n × ℤ} (hq : q ∈ S.pts) (hP : ∀ i, P.pt i ≠ q) (k k' : ZMod n) (b b' : Bool) :
    S.flagAt q hq k b ∈ K ↔ S.flagAt q hq k' b' ∈ K := by
  have hturn : ∀ l c, S.flagAt q hq l c ∈ K ↔ S.flagAt q hq l (!c) ∈ K := fun l c => by
    have e : R.changePolygon S.pts (S.flagAt q hq l c) = S.flagAt q hq l (!c) :=
      Subtype.ext (by simp [flagAt, Rim.changePolygon_val, R.meets_inl])
    rw [← e]
    refine not_not.1 fun h => ?_
    obtain ⟨r, -, hr | hr⟩ := hsub _ h <;> exact hP _ (Sum.inl_injective hr).symm
  have hall : ∀ (l : ℕ) c, S.flagAt q hq (l : ZMod n) c ∈ K ↔ S.flagAt q hq 0 true ∈ K := by
    intro l
    induction l with
    | zero =>
      intro c
      cases c
      · rw [Nat.cast_zero, hturn, Bool.not_false]
      · rw [Nat.cast_zero]
    | succ l ih =>
      intro c
      have : S.flagAt q hq ((l + 1 : ℕ) : ZMod n) false ∈ K ↔ S.flagAt q hq 0 true ∈ K := by
        rw [Nat.cast_succ, ← changeSide_flagAt, h₁, ih]
      cases c
      · exact this
      · rw [← this, hturn _ false, Bool.not_false]
  rw [← ZMod.natCast_zmod_val k, ← ZMod.natCast_zmod_val k', hall, hall]

/-- **The piece of a path is unique**: a set of whole polygons off the boundary that holds it and
has its frontier on the path is that piece. -/
theorem Path.eq_of_frontier_subset (P : S.Path m) (hc : S.IsConnected) {X W : Set (R.Flag S.pts)}
    (hX : IsPiece S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts)
      S.isBorderedSurface.invol₂ X)
    (hfr : ∀ x, ¬ (x ∈ X ↔ R.changePolygon S.pts x ∈ X) ↔ x ∈ P.flags)
    (h₀ : ∀ x, S.changeEnd x ∈ W ↔ x ∈ W) (h₁ : ∀ x, R.changeSide S.pts x ∈ W ↔ x ∈ W)
    (hint : ∀ x ∈ W, R.changePolygon S.pts x ≠ x) (hXW : X ⊆ W)
    (hsub : ∀ x, ¬ (x ∈ W ↔ R.changePolygon S.pts x ∈ W) → x ∈ P.flags) : W = X := by
  have hsubX : ∀ x, ¬ (x ∈ X ↔ R.changePolygon S.pts x ∈ X) → x ∈ P.flags := fun x => (hfr x).1
  have hne : ∀ i, S.flagAt (P.pt i) (P.pt_mem i) (P.level i) true ∉ X →
      S.flagAt (P.pt i) (P.pt_mem i) (P.level i) false ∈ X := by
    intro i h
    by_contra h'
    have e : R.changePolygon S.pts (S.flagAt (P.pt i) (P.pt_mem i) (P.level i) true) =
        S.flagAt (P.pt i) (P.pt_mem i) (P.level i) false :=
      Subtype.ext (by simp [flagAt, Rim.changePolygon_val, R.meets_inl])
    exact (hfr _).2 ⟨i, rfl, Or.inl rfl⟩ (e ▸ iff_of_false h h')
  -- the flag outside the piece at each chord
  have hmove : ∀ i, ∀ b, S.flagAt (P.pt i) (P.pt_mem i) (P.level i) b ∉ X → ∀ b',
      S.flagAt (P.pt (i + 1)) (P.pt_mem _) (P.level (i + 1)) b' ∉ X →
      (S.flagAt (P.pt i) (P.pt_mem i) (P.level i) b ∈ W ↔
        S.flagAt (P.pt (i + 1)) (P.pt_mem _) (P.level (i + 1)) b' ∈ W) := by
    intro i b hb b' hb'
    have he : S.changeEnd (S.flagAt (P.pt i) (P.pt_mem i) (P.level i) b) =
        S.flagAt (P.pt (i + 1)) (P.pt_mem _) (P.level i) b :=
      Subtype.ext (by simp [flagAt, changeEnd_val, P.mate_pt])
    rw [← h₀, he]
    rw [← hX.mem₀, he] at hb
    -- both are after some level in the sector outside
    have key : ∀ k, ∀ c, S.flagAt (P.pt (i + 1)) (P.pt_mem _) k c ∉ X → ∃ j,
        S.flagAt (P.pt (i + 1)) (P.pt_mem _) j true ∉ X ∧
        (S.flagAt (P.pt (i + 1)) (P.pt_mem _) k c ∈ W ↔
          S.flagAt (P.pt (i + 1)) (P.pt_mem _) j true ∈ W) ∧
        (j = P.level i ∨ j = P.level (i + 1)) := by
      intro k c hkc
      have hk : ∃ k', ∀ K : Set (R.Flag S.pts), (∀ x, R.changeSide S.pts x ∈ K ↔ x ∈ K) →
          (S.flagAt (P.pt (i + 1)) (P.pt_mem _) k c ∈ K ↔
            S.flagAt (P.pt (i + 1)) (P.pt_mem _) k' true ∈ K) := by
        cases c
        · refine ⟨k - 1, fun K h => ?_⟩
          rw [← h (S.flagAt (P.pt (i + 1)) (P.pt_mem _) (k - 1) true), changeSide_flagAt,
            sub_add_cancel]
        · exact ⟨k, fun K _ => Iff.rfl⟩
      obtain ⟨k', hk'⟩ := hk
      obtain ⟨j, hj, hjK⟩ := P.exists_sector i k'
      refine ⟨P.level j, ?_, (hk' W h₁).trans (hjK W h₁ hsub), hj.imp (congrArg _) (congrArg _)⟩
      rwa [← hjK X hX.mem₁ hsubX, ← hk' X hX.mem₁]
    obtain ⟨j, hjX, hjW, hj⟩ := key _ _ hb
    obtain ⟨l, hlX, hlW, hl⟩ := key _ _ hb'
    rw [hjW, hlW]
    -- only one of the two sectors is outside
    have hflip := P.mem_next_iff hX hfr i
    rw [← hX.mem₀ (S.flagAt (P.pt i) _ _ _), show S.changeEnd
      (S.flagAt (P.pt i) (P.pt_mem i) (P.level i) true) =
        S.flagAt (P.pt (i + 1)) (P.pt_mem _) (P.level i) true from
      Subtype.ext (by simp [flagAt, changeEnd_val, P.mate_pt])] at hflip
    rcases hj with rfl | rfl <;> rcases hl with rfl | rfl
    · exact Iff.rfl
    · exact absurd (hflip.2 hjX) hlX
    · exact absurd (hflip.2 hlX) hjX
    · exact Iff.rfl
  by_contra hWX
  obtain ⟨w, hwW, hwX⟩ : ∃ w, w ∈ W ∧ w ∉ X := by
    by_contra h
    push Not at h
    exact hWX (Set.Subset.antisymm h hXW)
  let o : Fin (m + 2) → Prop := fun i => ∀ b,
    S.flagAt (P.pt i) (P.pt_mem i) (P.level i) b ∉ X →
      S.flagAt (P.pt i) (P.pt_mem i) (P.level i) b ∈ W
  have hout : ∀ i, ∃ b, S.flagAt (P.pt i) (P.pt_mem i) (P.level i) b ∉ X := fun i => by
    by_contra h
    push Not at h
    have e : R.changePolygon S.pts (S.flagAt (P.pt i) (P.pt_mem i) (P.level i) true) =
        S.flagAt (P.pt i) (P.pt_mem i) (P.level i) false :=
      Subtype.ext (by simp [flagAt, Rim.changePolygon_val, R.meets_inl])
    exact (hfr _).2 ⟨i, rfl, Or.inl rfl⟩ (e ▸ iff_of_true (h true) (h false))
  have ho : ∀ i, o i ↔ o (i + 1) := by
    intro i
    obtain ⟨b, hb⟩ := hout i
    obtain ⟨b', hb'⟩ := hout (i + 1)
    exact ⟨fun h c hc => (hmove i b hb c hc).1 (h b hb),
      fun h c hc => (hmove i c hc b' hb').2 (h b' hb')⟩
  have hall : ∀ i, o i ↔ o 0 := by
    refine Fin.induction Iff.rfl fun i ih => ?_
    rw [← Fin.coeSucc_eq_succ, ← ho, ih]
  -- the flags of the path outside the piece
  have hpath : ∀ x ∈ P.flags, x ∉ X → (x ∈ W ↔ o 0) := by
    rintro ⟨⟨k, p, b⟩, hp⟩ ⟨i, hk, hp'⟩ hxX
    dsimp only at hk hp'
    subst hk
    have hone : ∀ c, S.flagAt (P.pt i) (P.pt_mem i) (P.level i) c ∉ X →
        (S.flagAt (P.pt i) (P.pt_mem i) (P.level i) c ∈ W ↔ o i) := fun c hc =>
      ⟨fun h c' hc' => by
        obtain ⟨b', hb'⟩ := hout (i + 1)
        exact (hmove i c' hc' b' hb').2 ((hmove i c hc b' hb').1 h), fun h => h c hc⟩
    rw [← hall i]
    rcases hp' with rfl | rfl
    · exact hone b hxX
    · have e : S.changeEnd (S.flagAt (P.pt i) (P.pt_mem i) (P.level i) b) =
          ⟨(P.level i, .inl (P.pt (i + 1)), b), hp⟩ :=
        Subtype.ext (by simp [flagAt, changeEnd_val, P.mate_pt])
      rw [← e, h₀]
      rw [← e, hX.mem₀] at hxX
      exact hone b hxX
  have hclosed : ∀ T : Set (R.Flag S.pts), (∀ x, S.changeEnd x ∈ T ↔ x ∈ T) →
      (∀ x, R.changeSide S.pts x ∈ T ↔ x ∈ T) → (∀ x, x ∈ T ↔ R.changePolygon S.pts x ∈ T) →
      T ⊆ W → ∀ x, x ∉ T := by
    intro T t₀ t₁ t₂ hTW x hx
    obtain ⟨x₀, -, hx₀⟩ := S.exists_boundary_flag ⟨0, NeZero.pos n⟩
    have hle : flagSetoid S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts) ≤
        Setoid.ker (· ∈ T) := flagSetoid_le (fun y => propext (t₀ y).symm)
      (fun y => propext (t₁ y).symm) fun y => propext (t₂ y)
    exact hint x₀ (hTW ((Iff.of_eq (hle (hc x x₀))).1 hx)) hx₀
  by_cases h0 : o 0
  · refine hclosed W h₀ h₁ (fun x => not_not.1 fun hx => ?_) (fun _ h => h) w hwW
    have hxF := hsub x hx
    have hXfr := (hfr x).2 hxF
    have hrF : R.changePolygon S.pts x ∈ P.flags := (hfr _).1 (by
      rw [S.isBorderedSurface.invol₂]; exact fun e => hXfr e.symm)
    by_cases hxX : x ∈ X
    · exact hx (iff_of_true (hXW hxX)
        ((hpath _ hrF fun e => hXfr (iff_of_true hxX e)).2 h0))
    · exact hx (iff_of_true ((hpath x hxF hxX).2 h0)
        (hXW (by_contra fun e => hXfr (iff_of_false hxX e))))
  · refine hclosed (W \ X) (fun x => and_congr (h₀ x) (not_congr (hX.mem₀ x)))
      (fun x => and_congr (h₁ x) (not_congr (hX.mem₁ x))) (fun x => ?_) Set.sdiff_subset w
      ⟨hwW, hwX⟩
    by_cases hxF : x ∈ P.flags
    · have hrF : R.changePolygon S.pts x ∈ P.flags := (hfr _).1 (by
        rw [S.isBorderedSurface.invol₂]; exact fun e => (hfr x).2 hxF e.symm)
      exact iff_of_false (fun h => h0 ((hpath x hxF h.2).1 h.1))
        fun h => h0 ((hpath _ hrF h.2).1 h.1)
    · exact and_congr (not_not.1 fun e => hxF (hsub x e))
        (not_congr (not_not.1 fun e => hxF (hsubX x e)))

/-- The flags at the points of paths side by side have equally many changes of their pieces. -/
theorem Path.IsBeside.sector_iff {P Q : S.Path m} (h : P.IsBeside Q) {A B : Set (R.Flag S.pts)}
    (hA : IsPiece S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts)
      S.isBorderedSurface.invol₂ A)
    (hB : IsPiece S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts)
      S.isBorderedSurface.invol₂ B)
    (hAf : ∀ x, ¬ (x ∈ A ↔ R.changePolygon S.pts x ∈ A) ↔ x ∈ P.flags)
    (hBf : ∀ x, ¬ (x ∈ B ↔ R.changePolygon S.pts x ∈ B) ↔ x ∈ Q.flags)
    (i : Fin (m + 2)) (k : ZMod n) (b : Bool) :
    ((S.flagAt (P.pt i) (P.pt_mem i) k b ∈ A ↔ S.flagAt (Q.pt i) (Q.pt_mem i) k b ∈ B) ↔
      (S.flagAt (P.pt 0) (P.pt_mem 0) (P.level 0) true ∈ A ↔
        S.flagAt (Q.pt 0) (Q.pt_mem 0) (Q.level 0) true ∈ B)) := by
  have hsame : ∀ j, (S.flagAt (P.pt j) (P.pt_mem j) (P.level j) true ∈ A ↔
      S.flagAt (Q.pt j) (Q.pt_mem j) (Q.level j) true ∈ B) ↔
      (S.flagAt (P.pt 0) (P.pt_mem 0) (P.level 0) true ∈ A ↔
        S.flagAt (Q.pt 0) (Q.pt_mem 0) (Q.level 0) true ∈ B) := by
    refine Fin.induction Iff.rfl fun j ih => ?_
    rw [← Fin.coeSucc_eq_succ, P.mem_next_iff hA hAf, Q.mem_next_iff hB hBf, not_iff_not]
    exact ih
  rw [← hsame i]
  have hlogic : ∀ a a' c c' e e' : Prop, ((a' ↔ a) ↔ ¬ e) → ((c' ↔ c) ↔ ¬ e') → (e ↔ e') →
      ((a' ↔ c') ↔ (a ↔ c)) := by
    intro a a' c c' e e' h₁ h₂ h₃
    by_cases he : e <;> by_cases ha : a <;> by_cases hc : c <;>
      simp only [he, ha, hc, iff_true, iff_false, not_true, not_false_eq_true, true_iff,
        false_iff] at h₁ h₂ h₃ ⊢ <;> simp_all
  have htrue : ∀ u : ℕ, ((S.flagAt (P.pt i) (P.pt_mem i) (P.level i + (u : ℕ)) true ∈ A ↔
      S.flagAt (Q.pt i) (Q.pt_mem i) (P.level i + (u : ℕ)) true ∈ B) ↔
      (S.flagAt (P.pt i) (P.pt_mem i) (P.level i) true ∈ A ↔
        S.flagAt (Q.pt i) (Q.pt_mem i) (Q.level i) true ∈ B)) := by
    intro u
    induction u with
    | zero => rw [Nat.cast_zero, add_zero, h.level_eq]
    | succ u ih =>
      rw [← ih, Nat.cast_succ, ← add_assoc]
      have eP := P.mem_level_succ_iff hA hAf (P.level i + (u : ℕ)) (P.pt_mem i)
      have eQ := Q.mem_level_succ_iff hB hBf (P.level i + (u : ℕ)) (Q.pt_mem i)
      have hiff : (∃ l, P.level l = P.level i + (u : ℕ) + 1 ∧
          (P.pt l = P.pt i ∨ P.pt (l + 1) = P.pt i)) ↔
          ∃ l, Q.level l = P.level i + (u : ℕ) + 1 ∧ (Q.pt l = Q.pt i ∨ Q.pt (l + 1) = Q.pt i) := by
        simp only [P.pt_injective.eq_iff, Q.pt_injective.eq_iff, h.level_eq]
      exact hlogic _ _ _ _ _ _ eP eQ hiff
  have hk : ∀ k', (S.flagAt (P.pt i) (P.pt_mem i) k' true ∈ A ↔
      S.flagAt (Q.pt i) (Q.pt_mem i) k' true ∈ B) ↔
      (S.flagAt (P.pt i) (P.pt_mem i) (P.level i) true ∈ A ↔
        S.flagAt (Q.pt i) (Q.pt_mem i) (Q.level i) true ∈ B) := fun k' => by
    have := htrue (k' - P.level i).val
    rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
  cases b
  · have e : ∀ (q : Fin n × ℤ) (hq : q ∈ S.pts),
        S.flagAt q hq k false = R.changeSide S.pts (S.flagAt q hq (k - 1) true) := fun q hq => by
      rw [changeSide_flagAt, sub_add_cancel]
    rw [e _ (P.pt_mem i), e _ (Q.pt_mem i), hA.mem₁, hB.mem₁]
    exact hk _
  · exact hk k

end LowDimensionalTopology.Matching.Sheet
