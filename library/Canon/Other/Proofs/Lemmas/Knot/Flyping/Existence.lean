import Canon.Other.Proofs.Lemmas.Knot.Flyping.Sign
import Mathlib.Algebra.Field.ZMod

/-!
# Existence of potentials of the curves of a state

On a spherical frame weights on the curves of the upper or of the lower sphere, with a sign,
always have a potential: along each side of a cell it is a partial sum of the jumps, and the sums
of the jumps round each face vanish as the chords pair them with opposite signs.

## Main results

* `Canon.Flyping.State.exists_isTopPotential`, `Canon.Flyping.State.exists_isBottomPotential`
* `Canon.Flyping.State.exists_parity`: the parity, a sign, and its two potentials
-/

namespace Canon.Flyping

open Finset
open scoped Classical

variable {C : Type*} {F : Frame C}

namespace Frame

variable [Fintype C]

/-- Potentials on a spherical frame exist with values in any domain. -/
theorem exists_potential_of_isDomain (hF : F.IsSpherical) {R : Type*} [CommRing R] [IsDomain R]
    (f g : C × Bool → R) (hg : ∀ k, g (flip k) = -g k)
    (hblack : ∀ r, ∑ k with F.blackFace k = r, f k = 0)
    (hwhite : ∀ r, ∑ k with F.whiteFace k = r, (g (F.under.symm k) - f (F.under.symm k)) = 0) :
    ∃ φ : C × Bool → R, ∀ k, φ (F.under k) = φ k + f k ∧ φ (flip k) = φ k + g k := by
  let ι := algebraMap R (FractionRing R)
  have hι : Function.Injective ι := IsFractionRing.injective R _
  obtain ⟨φ, hφ⟩ := exists_potential hF (ι ∘ f) (ι ∘ g) (fun k => by
      rw [Function.comp_apply, Function.comp_apply, hg, map_neg])
    (fun r => by simpa [map_sum] using congrArg ι (hblack r))
    (fun r => by simpa [map_sum, map_sub] using congrArg ι (hwhite r))
  obtain ⟨k₀⟩ := hF.nonempty
  have hmem : ∀ k, φ k - φ k₀ ∈ ι.range := by
    intro k
    have key := eq_of_invariant hF (fun k => φ k - φ k₀ ∈ ι.range) (fun l => propext ?_)
      (fun l => propext ?_) k k₀
    · rw [key, sub_self]
      exact zero_mem _
    · rw [(hφ l).1, add_sub_right_comm]
      exact ι.range.add_mem_cancel_right ⟨f l, rfl⟩
    · rw [(hφ l).2, add_sub_right_comm]
      exact ι.range.add_mem_cancel_right ⟨g l, rfl⟩
  choose ψ hψ using hmem
  refine ⟨ψ, fun k => ⟨hι ?_, hι ?_⟩⟩
  · rw [map_add, hψ, hψ, (hφ k).1]
    simp only [Function.comp_apply]
    ring
  · rw [map_add, hψ, hψ, (hφ k).2]
    simp only [Function.comp_apply]
    ring

/-- A sum over the edges of a black face is not changed by going on one edge. -/
theorem sum_blackFace_under {R : Type*} [AddCommMonoid R] (a : C × Bool → R) (r : F.BlackFace) :
    ∑ k with F.blackFace k = r, a (F.under k) = ∑ k with F.blackFace k = r, a k :=
  Finset.sum_equiv F.under (fun k => by simp [blackFace_under]) fun k _ => rfl

end Frame

namespace State

variable [Fintype C] {S : State F} {R : Type*} [CommRing R]

/-- Values at the points of a black face that are opposite at the two ends of each chord sum to
zero, sorted by the edges and corners. -/
theorem sum_holeItem_eq_zero (w : S.HoleItem → R) (hw : ∀ p, w (S.holeMate p) = -w p)
    (r : F.BlackFace) :
    ∑ k with F.blackFace k = r, ((∑ l, w (.inl ⟨k, l⟩)) + ∑ j, w (.inr ⟨k, j⟩)) = 0 := by
  refine Eq.trans ?_ (Finset.sum_involution (s := {p | F.blackFace (S.holeCorner p) = r}) (f := w)
    (fun p _ => S.holeMate p) (fun p _ => by simp [hw]) (fun p _ _ => S.holeMate_ne p)
    (fun p hp => ?_) (fun p _ => S.holeMate_mate p))
  · rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sigma,
      Fintype.sum_sigma, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : F.blackFace k = r
    · rw [if_pos hk]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ => (if_pos hk).symm)
        (Finset.sum_congr rfl fun j _ => (if_pos hk).symm)
    · rw [if_neg hk]
      exact ((congrArg₂ (· + ·) (Finset.sum_eq_zero fun l _ => if_neg hk)
        (Finset.sum_eq_zero fun j _ => if_neg hk)).trans (add_zero 0)).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [← hp]
    exact (Quotient.sound (S.holeMate_same p)).symm

/-- Values at the points of a white face that are opposite at the two ends of each chord sum to
zero, sorted by the edges and corners. -/
theorem sum_faceItem_eq_zero (w : S.FaceItem → R) (hw : ∀ p, w (S.faceMate p) = -w p)
    (r : F.WhiteFace) :
    ∑ k with F.whiteFace k = r,
      ((∑ j, w (.inl ⟨F.under.symm k, j⟩)) + ∑ j, w (.inr ⟨k, j⟩)) = 0 := by
  refine Eq.trans ?_ (Finset.sum_involution (s := {p | F.whiteFace (S.faceCorner p) = r}) (f := w)
    (fun p _ => S.faceMate p) (fun p _ => by simp [hw]) (fun p _ _ => S.faceMate_ne p)
    (fun p hp => ?_) (fun p _ => S.faceMate_mate p))
  · conv_rhs => rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sigma,
      Fintype.sum_sigma, ← Equiv.sum_comp F.under.symm, ← Finset.sum_add_distrib]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Marks.faceCorner, F.under.apply_symm_apply]
    by_cases hk : F.whiteFace k = r
    · rw [if_pos hk]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ => (if_pos hk).symm)
        (Finset.sum_congr rfl fun j _ => (if_pos hk).symm)
    · rw [if_neg hk]
      exact ((congrArg₂ (· + ·) (Finset.sum_eq_zero fun l _ => if_neg hk)
        (Finset.sum_eq_zero fun j _ => if_neg hk)).trans (add_zero 0)).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [← hp]
    exact (Quotient.sound (S.faceMate_same p)).symm

variable [IsDomain R] {ε : S.Gap → R}

/-- **Potentials of the upper sphere.** Weights on its curves have a potential. -/
theorem exists_isTopPotential (hF : F.IsSpherical) (hε : S.IsSign ε) (x : S.TopPoint → R)
    (hx : ∀ a b, S.TopStep (.inl a) (.inl b) → x a = x b) :
    ∃ h, S.IsTopPotential ε x h := by
  let E : ∀ k : C × Bool, Fin (S.numEvents k.1 + 1) → R := fun k =>
    Fin.partialSum fun j => ε (.corner k j.castSucc) * x (.inl (.inr ⟨k, j⟩))
  let N : ∀ e : C × Bool, Fin (S.numEnds e + 1) → R := fun e =>
    Fin.partialSum fun j => ε (.whiteSide e j.castSucc) * x (.inl (.inl ⟨e, j⟩))
  let A : ∀ e : C × Bool, Fin (S.numLetters e + 1) → R := fun e =>
    Fin.partialSum fun l => ε (.blackSide e l.castSucc) * x (.inr ⟨e, l⟩)
  have key : ∀ e, S.listLength e ≠ 0 → ∀ (j : Fin (S.numEnds e + 1))
      (i : Fin (S.numLetters e + 1)), (j : ℕ) + (if S.band e.1 then 1 else 0) = i + 1 →
      A e (Fin.last _) - A e i = N e (Fin.last _) - N e j := by
    intro e he
    refine Fin.reverseInduction ?_ fun j ih => ?_
    · intro i hi
      have : i = Fin.last _ := Fin.ext (by
        simp only [Fin.val_last, S.numLetters_of_ne he, Marks.listLength] at hi ⊢
        omega)
      rw [this, sub_self, sub_self]
    · intro i hi
      simp only [Fin.val_castSucc] at hi
      have hj := j.isLt
      have hlt : (i : ℕ) < S.numLetters e := by
        simp only [S.numLetters_of_ne he, Marks.listLength]; omega
      have h1 := ih (⟨i, hlt⟩ : Fin (S.numLetters e)).succ
        (by simp only [Fin.val_succ]; omega)
      have hsign : ε (.blackSide e i) = ε (.whiteSide e j.castSucc) :=
        hε.region _ _ (.inr (.inr (.rung e i j.castSucc he (by simpa using hi))))
      have hl : (i : ℕ) + 1 < S.listLength e := by simp only [Marks.listLength]; omega
      have hlink := Marks.TopLink.rung (S := S.toMarks) ⟨e, ⟨i, hlt⟩⟩ hl
      rw [S.listPoint_eq_endpoint e _ j (by simp only; omega)] at hlink
      have hxe : x (.inr ⟨e, ⟨i, hlt⟩⟩) = x (.inl (.inl ⟨e, j⟩)) :=
        hx _ _ (.inr (.inl hlink))
      simp only [A, N, Fin.partialSum_succ, Fin.castSucc_mk] at h1 ⊢
      rw [hxe] at h1
      simp only [Fin.eta] at h1
      linear_combination h1 + x (.inl (.inl ⟨e, j⟩)) * hsign
  have hopen : ∀ e : C × Bool, S.band e.1 = false → ∃ q : S.TopPoint,
      S.firstPoint e = .inl q ∧ A e (Fin.last _) - N e (Fin.last _) =
        ε (.corner e 0) * x q := by
    intro e hb
    by_cases h0 : S.numEnds e = 0
    · have hL : S.listLength e = 0 := by rw [S.listLength_open hb, h0]
      have hl := S.numLetters_of_zero hL
      refine ⟨.inr ⟨e, ⟨0, by omega⟩⟩, dif_pos hL, ?_⟩
      have h1 : Fin.last (S.numLetters e) = (⟨0, by omega⟩ : Fin (S.numLetters e)).succ :=
        Fin.ext (by simp [hl])
      have h2 : Fin.last (S.numEnds e) = 0 := Fin.ext (by simp [h0])
      rw [h1, h2]
      simp only [A, N, Fin.partialSum_succ, Fin.partialSum_zero, Fin.castSucc_mk, Fin.zero_eta,
        zero_add, sub_zero]
      rw [hε.blackSide_zero]
    · have hL : S.listLength e ≠ 0 := by rw [S.listLength_open hb]; exact h0
      refine ⟨.inl (.inl ⟨e, ⟨0, by omega⟩⟩), ?_, ?_⟩
      · rw [Marks.firstPoint, dif_neg hL]
        exact S.listPoint_eq_endpoint e _ _ (by simp [hb])
      · have h1 := key e hL (⟨0, by omega⟩ : Fin (S.numEnds e)).succ 0 (by simp [hb])
        simp only [A, N, Fin.partialSum_succ, Fin.partialSum_zero, Fin.castSucc_mk, Fin.zero_eta,
          sub_zero, zero_add] at h1 ⊢
        rw [hε.whiteSide_zero, hε.corner_flip_open hb] at h1
        linear_combination h1
  have hg : ∀ k, A (Frame.flip k) (Fin.last _) - N (Frame.flip k) (Fin.last _) =
      -(A k (Fin.last _) - N k (Fin.last _)) := by
    rintro ⟨c, b⟩
    by_cases hb : S.band c = true
    · have h0 : ∀ e : C × Bool, S.band e.1 = true → A e (Fin.last _) - N e (Fin.last _) = 0 :=
        fun e he => by
          have h1 := key e (by rw [S.listLength_band he]; omega) 0 0 (by simp [he])
          simp only [A, N, Fin.partialSum_zero, sub_zero] at h1 ⊢
          exact sub_eq_zero.2 h1
      simp only [Frame.flip_apply]
      rw [h0 _ hb, h0 _ hb, neg_zero]
    · rw [Bool.not_eq_true] at hb
      simp only [Frame.flip_apply]
      obtain ⟨q, hq, hgq⟩ := hopen (c, !b) hb
      obtain ⟨q', hq', hgq'⟩ := hopen (c, b) hb
      have hacross := Marks.TopLink.across (S := S.toMarks) c hb
      have hqq : x q = x q' := by
        cases b <;> simp only [Bool.not_true, Bool.not_false] at hq <;> rw [hq, hq'] at hacross
        exacts [(hx _ _ (.inr (.inl hacross))).symm, hx _ _ (.inr (.inl hacross))]
      rw [hgq, hgq', hqq, hε.corner_flip_open (k := (c, b)) hb]
      ring
  have hblack : ∀ r, ∑ k with F.blackFace k = r,
      (A k (Fin.last _) - E (F.under k) (Fin.last _)) = 0 := by
    intro r
    have h := sum_holeItem_eq_zero (fun p => ε (S.holeBefore p) * x (S.holeTop p)) (fun p => by
      show ε _ * _ = -(ε _ * _)
      rw [hε.holeMate, hx (S.holeTop (S.holeMate p)) (S.holeTop p)
        (.inr (.inr ⟨S.holeMate p, rfl, by rw [S.holeMate_mate]⟩)), neg_mul]) r
    rw [Finset.sum_sub_distrib, Frame.sum_blackFace_under (fun k => E k (Fin.last _)),
      ← Finset.sum_sub_distrib, ← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [A, E, Marks.partialSum_last, Marks.holeBefore, Marks.holeTop, Sum.elim_inl,
      Sum.elim_inr, hε.corner_succ, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  have hwhite : ∀ r, ∑ k with F.whiteFace k = r,
      ((A (F.under.symm k) (Fin.last _) - N (F.under.symm k) (Fin.last _)) -
        (A (F.under.symm k) (Fin.last _) -
          E (F.under (F.under.symm k)) (Fin.last _))) = 0 := by
    intro r
    have h := sum_faceItem_eq_zero (fun p => ε (S.faceBefore p) * x (.inl p)) (fun p => by
      show ε _ * _ = -(ε _ * _)
      rw [hε.faceMate, hx (.inl (S.faceMate p)) (.inl p)
        (.inl ⟨S.faceMate p, rfl, by rw [S.faceMate_mate]⟩), neg_mul]) r
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [F.under.apply_symm_apply]
    simp only [E, N, Marks.partialSum_last, Marks.faceBefore, hε.whiteSide_succ, neg_mul,
      Finset.sum_neg_distrib]
    ring
  obtain ⟨φ, hφ⟩ := Frame.exists_potential_of_isDomain hF
    (fun e => A e (Fin.last _) - E (F.under e) (Fin.last _))
    (fun e => A e (Fin.last _) - N e (Fin.last _)) hg hblack hwhite
  refine ⟨fun g => match g with
    | .corner k i => φ k + E k i
    | .whiteSide e j => φ (e.1, !e.2) + N e j
    | .blackSide e i => φ e + A e i, ⟨hx, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro _ _ (k | k)
    · obtain ⟨h1, h2⟩ := hφ (F.under.symm k)
      rw [F.under.apply_symm_apply] at h1
      simp only [Frame.flip_apply] at h2
      simp only [h1, h2]
      ring
    · simp [E, N]
      exact Fin.partialSum_zero _
  · rintro _ _ (k | k)
    · simp [E, A]
    · simp only [(hφ k).1]
      ring
  · rintro _ _ (k | k | ⟨k, i, j, hk, hij⟩)
    · simp [A, N]
      exact Fin.partialSum_zero _
    · have h2 := (hφ k).2
      simp only [Frame.flip_apply] at h2
      simp only [h2]
      ring
    · have h2 := (hφ k).2
      simp only [Frame.flip_apply] at h2
      simp only [h2]
      linear_combination -key k hk j i hij
  · rintro (⟨e, j⟩ | ⟨k, j⟩)
    · simp only [Marks.faceAfter, Marks.faceBefore, N, Fin.partialSum_succ, hε.whiteSide_succ]
      ring
    · simp only [Marks.faceAfter, Marks.faceBefore, E, Fin.partialSum_succ]
      ring
  · rintro (⟨e, j⟩ | ⟨k, j⟩)
    · simp only [Marks.holeAfter, Marks.holeBefore, Marks.holeTop, Sum.elim_inl, A,
        Fin.partialSum_succ]
      ring
    · simp only [Marks.holeAfter, Marks.holeBefore, Marks.holeTop, Sum.elim_inr, E,
        Fin.partialSum_succ, hε.corner_succ]
      ring

/-- **Potentials of the lower sphere.** Weights on its curves have a potential. -/
theorem exists_isBottomPotential (hF : F.IsSpherical) (hε : S.IsSign ε) (x : S.Point → R)
    (hx : ∀ a b, S.BottomStep a b → x a = x b) : ∃ h, S.IsBottomPotential ε x h := by
  let β : C × Bool → R := fun e =>
    if hb : S.band e.1 = true then S.bandJump ε x ⟨e, hb⟩ else 0
  let E : ∀ k : C × Bool, Fin (S.numEvents k.1 + 1) → R := fun k =>
    Fin.partialSum fun j => -(ε (.corner k j.castSucc) * x (.inl (.inl (.inr ⟨k, j⟩))))
  let N : ∀ e : C × Bool, Fin (S.numEnds e + 1) → R := fun e =>
    Fin.partialSum fun j => -(ε (.whiteSide e j.castSucc) * x (.inl (.inl (.inl ⟨e, j⟩))))
  let A : ∀ e : C × Bool, Fin (S.numLetters e + 1) → R := fun e =>
    Fin.partialSum fun l => ε (.blackSide e l.castSucc) * x (.inl (.inr ⟨e, l⟩))
  have hstep : ∀ {a b}, S.BottomLink a b → x a = x b := fun h => hx _ _ (.inr (.inl h))
  have key : ∀ (e : C × Bool) (n : ℕ) (hn : n < S.numEnds e) (i : Fin (S.numLetters e + 1)),
      (i : ℕ) = n + (if S.band e.1 then 1 else 0) →
      N e (⟨n, hn⟩ : Fin (S.numEnds e)).castSucc = A e i - β e := by
    intro e n
    induction n with
    | zero =>
      intro hn i hi
      by_cases hb : S.band e.1 = true
      · rw [if_pos hb] at hi
        have hlt : 0 < S.numLetters e := by have := i.isLt; omega
        have hi' : i = (⟨0, hlt⟩ : Fin (S.numLetters e)).succ := Fin.ext (by simp [hi])
        have h0 : 0 < S.listLength e := by rw [S.listLength_band hb]; omega
        have hl := hstep (Marks.BottomLink.rung (S := S.toMarks) ⟨e, ⟨0, hlt⟩⟩ h0)
        rw [S.listPoint_eq_bandPoint e _ hb rfl] at hl
        rw [hi']
        simp only [A, N, β, dif_pos hb, bandJump, Fin.partialSum_succ, Fin.castSucc_mk,
          Fin.zero_eta, Fin.partialSum_zero, zero_add]
        rw [hl, hε.blackSide_zero, sub_self]
      · rw [if_neg hb] at hi
        rw [show i = 0 from Fin.ext (by simpa using hi)]
        simp [A, N, β, hb]
    | succ n ih =>
      intro hn i hi
      have hlen : n + (if S.band e.1 then 1 else 0) < S.listLength e := by
        simp only [Marks.listLength]; omega
      have hlt : n + (if S.band e.1 then 1 else 0) < S.numLetters e := by
        have := i.isLt; omega
      let l : Fin (S.numLetters e) := ⟨_, hlt⟩
      have hi' : i = l.succ := Fin.ext (by simp only [l, Fin.val_succ]; omega)
      have h1 := ih (by omega) l.castSucc (by simp [l])
      have hl := hstep (Marks.BottomLink.rung (S := S.toMarks) ⟨e, l⟩ hlen)
      rw [S.listPoint_eq_endpoint e _ ⟨n, by omega⟩ rfl] at hl
      have hsign : ε (.blackSide e l.castSucc) =
          -ε (.whiteSide e (⟨n, by omega⟩ : Fin (S.numEnds e)).castSucc) := by
        rw [← hε.whiteSide_succ]
        exact hε.region _ _ (.inr (.inr (.rung e l.castSucc _
          (by simp only [Marks.listLength]; omega)
          (by simp only [Fin.val_succ, Fin.val_castSucc, l]; omega))))
      rw [hi', show (⟨n + 1, hn⟩ : Fin (S.numEnds e)).castSucc =
        (⟨n, by omega⟩ : Fin (S.numEnds e)).succ from rfl]
      simp only [N, A, Fin.partialSum_succ, hl] at h1 ⊢
      rw [hsign]
      linear_combination h1
  have hlast : ∀ e, A e (Fin.last _) - β e - N e (Fin.last _) =
      -(ε (.corner (F.under e) (Fin.last _)) * x (S.lastPoint e)) := by
    intro e
    rw [← hε.whiteSide_last]
    by_cases h0 : S.numEnds e = 0
    · have h2 : Fin.last (S.numEnds e) = 0 := Fin.ext (by simp [h0])
      rw [h2]
      by_cases hb : S.band e.1 = true
      · have hL : S.listLength e = 1 := by rw [S.listLength_band hb, h0]
        have h1 : Fin.last (S.numLetters e) = 0 :=
          Fin.ext (by simp [S.numLetters_of_ne (show S.listLength e ≠ 0 by omega), hL])
        have hp : S.lastPoint e = .inr ⟨e, hb⟩ := by
          rw [Marks.lastPoint, dif_neg (by omega)]
          exact S.listPoint_eq_bandPoint e _ hb (by simp [hL])
        rw [h1, hp, hε.whiteSide_zero, hε.corner_flip_band hb]
        simp [A, N, β, hb, bandJump]
      · rw [Bool.not_eq_true] at hb
        have hL : S.listLength e = 0 := by rw [S.listLength_open hb, h0]
        have hl := S.numLetters_of_zero hL
        have h1 : Fin.last (S.numLetters e) = (⟨0, by omega⟩ : Fin (S.numLetters e)).succ :=
          Fin.ext (by simp [hl])
        have hp : S.lastPoint e = .inl (.inr ⟨e, ⟨0, by omega⟩⟩) := dif_pos hL
        have hsign := hε.region _ _ (.inr (.inr (.last e)))
        rw [h1, hε.blackSide_succ, h2] at hsign
        rw [h1, hp, ← hsign]
        simp only [A, N, β, hb, Bool.false_eq_true, dif_neg, not_false_eq_true, sub_zero,
          Fin.partialSum_succ, Fin.partialSum_zero, Fin.castSucc_mk, Fin.zero_eta, zero_add,
          neg_mul, neg_neg]
    · have hL : S.listLength e ≠ 0 := by simp only [Marks.listLength]; omega
      let j : Fin (S.numEnds e) := ⟨S.numEnds e - 1, by omega⟩
      have hj : Fin.last (S.numEnds e) = j.succ := Fin.ext (by simp [j]; omega)
      have hp : S.lastPoint e = .inl (.inl (.inl ⟨e, j⟩)) := by
        rw [Marks.lastPoint, dif_neg hL]
        exact S.listPoint_eq_endpoint e _ _ (by simp only [j, Marks.listLength]; omega)
      have h1 := key e _ j.isLt (Fin.last _)
        (by simp only [Fin.val_last, S.numLetters_of_ne hL, Marks.listLength, j]; omega)
      rw [hj, hp, hε.whiteSide_succ]
      simp only [N, Fin.partialSum_succ] at h1 ⊢
      linear_combination -h1
  let g : C × Bool → R := fun u =>
    -(ε (.corner u (Fin.last _)) * x (S.lastPoint (F.under.symm u))) + β u + E u (Fin.last _) -
      E (u.1, !u.2) (Fin.last _)
  have hg : ∀ u, g (Frame.flip u) = -g u := by
    suffices h : ∀ c, g (c, true) = -g (c, false) by
      rintro ⟨c, _ | _⟩
      exacts [h c, by rw [h c, neg_neg]; rfl]
    intro c
    change -(ε (.corner (c, true) (Fin.last _)) * x (S.lastPoint (F.under.symm (c, true)))) +
        β (c, true) + E (c, true) (Fin.last _) - E (c, false) (Fin.last _) =
      -(-(ε (.corner (c, false) (Fin.last _)) * x (S.lastPoint (F.under.symm (c, false)))) +
        β (c, false) + E (c, false) (Fin.last _) - E (c, true) (Fin.last _))
    by_cases hb : S.band c = true
    · have hn : Fin.last (S.numEvents c) = 0 := S.fin_eq_zero_of_band (k := (c, true)) hb _
      have hp : ∀ d, x (S.lastPoint (F.under.symm (c, d))) = x (.inr ⟨(c, d), hb⟩) :=
        fun d => hstep (.toBand (c, d) hb)
      simp only [hn, hp, β, dif_pos hb, bandJump, E, Fin.partialSum_zero]
      ring
    · rw [Bool.not_eq_true] at hb
      have hp := hstep (Marks.BottomLink.across (S := S.toMarks) c hb)
      simp only [β, hb, Bool.false_eq_true, dif_neg, not_false_eq_true]
      rw [hp, show ε (.corner (c, true) (Fin.last (S.numEvents c))) =
        -ε (.corner (c, false) (Fin.last (S.numEvents c))) from
          hε.corner_flip_open (k := (c, false)) hb _]
      ring
  let f : C × Bool → R := fun e => g e + N e (Fin.last _) - E (F.under e) (Fin.last _)
  have hblack : ∀ r, ∑ k with F.blackFace k = r, f k = 0 := by
    intro r
    have h := sum_holeItem_eq_zero (fun p => ε (S.holeBefore p) * x (.inl (S.holeBottom p)))
      (fun p => by
        show ε _ * _ = -(ε _ * _)
        rw [hε.holeMate, hx (.inl (S.holeBottom (S.holeMate p))) (.inl (S.holeBottom p))
          (.inr (.inr ⟨S.holeMate p, rfl, by rw [S.holeMate_mate]⟩)), neg_mul]) r
    have hf : ∀ e, f e = (g e - g (F.under e)) + (β (F.under e) - β e) +
        (A e (Fin.last _) - E ((F.under e).1, !(F.under e).2) (Fin.last _)) := fun e => by
      have h1 := hlast e
      simp only [f, g, F.under.symm_apply_apply]
      linear_combination -h1
    simp only [hf, Finset.sum_add_distrib, Finset.sum_sub_distrib, F.sum_blackFace_under g,
      F.sum_blackFace_under β, F.sum_blackFace_under (fun k => E (k.1, !k.2) (Fin.last _)),
      sub_self, zero_add]
    rw [← Finset.sum_sub_distrib, ← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [A, E, Marks.partialSum_last, Marks.holeBefore, Marks.holeBottom, Sum.elim_inl,
      Sum.elim_inr, Finset.sum_neg_distrib, sub_neg_eq_add]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    have hb := S.band_eq_false j
    rw [hε.corner_flip_open hb j.castSucc, hε.corner_succ k j]
    rfl
  have hwhite : ∀ r, ∑ k with F.whiteFace k = r,
      (g (F.under.symm k) - f (F.under.symm k)) = 0 := by
    intro r
    have h := sum_faceItem_eq_zero (fun p => ε (S.faceBefore p) * x (.inl (.inl p))) (fun p => by
      show ε _ * _ = -(ε _ * _)
      rw [hε.faceMate, hx (.inl (.inl (S.faceMate p))) (.inl (.inl p))
        (.inl ⟨S.faceMate p, rfl, by rw [S.faceMate_mate]⟩), neg_mul]) r
    rw [← neg_zero, ← h, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [f]
    rw [F.under.apply_symm_apply]
    simp only [E, N, Marks.partialSum_last, Marks.faceBefore, hε.whiteSide_succ, neg_mul,
      Finset.sum_neg_distrib]
    ring
  obtain ⟨φ, hφ⟩ := Frame.exists_potential_of_isDomain hF f g hg hblack hwhite
  simp only [Frame.flip_apply] at hφ
  refine ⟨fun p => match p with
    | .corner k i => φ k + E k i
    | .whiteSide e j => φ (e.1, !e.2) + N e j
    | .blackSide e i => φ (e.1, !e.2) - β e + A e i, ⟨hx, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro _ _ (k | k)
    · obtain ⟨h1, h2⟩ := hφ (F.under.symm k)
      simp only [f] at h1
      rw [F.under.apply_symm_apply] at h1
      simp only [h1, h2]
      ring
    · simp [E, N]
      exact Fin.partialSum_zero _
  · rintro _ _ (k | k)
    · simp [Marks.bottomHole, A, β]
      exact Fin.partialSum_zero _
    · obtain ⟨h1, h2⟩ := hφ k
      have h3 := (hφ (F.under k)).2
      have hg' := hlast k
      simp only [f, g, F.under.symm_apply_apply] at h1 h2 h3
      simp only [Marks.bottomHole, β, h2, h3, h1]
      simp only [β] at hg'
      linear_combination hg'
  · intro e j i hi
    have h1 := key e j j.isLt i hi
    simp only [Fin.eta] at h1
    linear_combination h1
  · rintro (⟨e, j⟩ | ⟨k, j⟩)
    · simp only [Marks.faceAfter, Marks.faceBefore, N, Fin.partialSum_succ, hε.whiteSide_succ]
      ring
    · simp only [Marks.faceAfter, Marks.faceBefore, E, Fin.partialSum_succ]
      ring
  · rintro (⟨e, j⟩ | ⟨k, j⟩)
    · simp only [Marks.bottomHole, Marks.holeAfter, Marks.holeBefore, Marks.holeBottom,
        Sum.elim_inl, A, Fin.partialSum_succ]
      ring
    · have hb := S.band_eq_false j
      simp only [Marks.bottomHole, Marks.holeAfter, Marks.holeBefore, Marks.holeBottom,
        Sum.elim_inr, E, Fin.partialSum_succ, hε.corner_succ k j,
        hε.corner_flip_open hb j.castSucc, hb, Bool.false_eq_true, dif_neg, not_false_eq_true,
        sub_zero]
      show _ = _ + -ε (.corner k j.castSucc) * x (.inl (.inl (.inr ⟨(k.1, !k.2), j⟩)))
      ring

omit [Fintype C] in
/-- The integer one half of one less a sign is, with that sign, the potential of all curves. -/
theorem isPotential_parity {σ : S.Gap → ℤ} (hσ : S.IsSign fun g => 1 - 2 * σ g) :
    S.IsTopPotential (fun g => 1 - 2 * σ g) 1 σ ∧
      S.IsBottomPotential (fun g => 1 - 2 * σ g) 1
        (fun g => match g with | .blackSide e i => σ (.blackSide e i) | g => 1 - σ g) := by
  have hreg : ∀ {g g'}, S.TopRegionStep g g' → σ g = σ g' := fun h => by
    have := hσ.region _ _ h
    omega
  refine ⟨⟨fun _ _ _ => rfl, fun g g' h => hreg (.inl (.inl h)),
    fun g g' h => hreg (.inr (.inl (.inl h))), fun g g' h => hreg (.inr (.inr h)), fun p => ?_,
    fun p => ?_⟩, ⟨fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have := hσ.face p
    simp only [Pi.one_apply, mul_one]
    omega
  · have := hσ.hole p
    simp only [Pi.one_apply, mul_one]
    omega
  · rintro _ _ (k | k)
    · exact congrArg (1 - ·) (hreg (.inl (.inl (.under k))))
    · exact congrArg (1 - ·) (hreg (.inl (.inl (.over k))))
  all_goals
    have hcorner : ∀ k i, S.bottomHole (S.bandJump (fun g => 1 - 2 * σ g) 1)
        (fun g => match g with | .blackSide e i => σ (.blackSide e i) | g => 1 - σ g)
        (.corner k i) = σ (.corner k i) := by
      intro k i
      simp only [Marks.bottomHole]
      split_ifs with hb
      · have h := hσ.corner_flip_band hb
        obtain rfl := S.fin_eq_zero_of_band hb i
        simp only [bandJump, Pi.one_apply, mul_one] at h ⊢
        omega
      · rw [Bool.not_eq_true] at hb
        have h := hσ.corner_flip_open hb i
        omega
  · rintro _ _ (k | k)
    · rw [hcorner]
      exact hreg (.inr (.inl (.inl (.over k))))
    · rw [hcorner]
      exact hreg (.inr (.inl (.inl (.under k))))
  · intro e j i hi
    have h := hσ.whiteSide_succ e j
    have := hreg (.inr (.inr (.rung e i j.succ
      (by have := j.isLt; simp only [Marks.listLength]; omega)
      (by simp only [Fin.val_succ]; omega))))
    simp only at h ⊢
    omega
  · intro p
    have h := hσ.face p
    rcases p with ⟨e, j⟩ | ⟨k, j⟩ <;>
      simp only [Marks.faceBefore, Marks.faceAfter, Pi.one_apply, mul_one] at h ⊢ <;> omega
  · intro p
    have h := hσ.hole p
    rcases p with ⟨e, j⟩ | ⟨k, j⟩
    · simp only [Marks.bottomHole, Marks.holeBefore, Marks.holeAfter, Pi.one_apply, mul_one] at h ⊢
      omega
    · simp only [Marks.holeBefore, Marks.holeAfter, hcorner, Pi.one_apply, mul_one] at h ⊢
      omega

/-- **The parity.** On a spherical frame a state whose chords do not cross has an integer sign. -/
theorem exists_parity (hF : F.IsSpherical) (hS : S.IsNonCrossing) :
    ∃ σ : S.Gap → ℤ, S.IsSign fun g => 1 - 2 * σ g := by
  have h1 : S.IsSign (1 : S.Gap → ZMod 2) :=
    ⟨fun _ _ _ => rfl, fun _ => show (1 : ZMod 2) = -1 by decide,
      fun _ => show (1 : ZMod 2) = -1 by decide, fun _ => mul_one _⟩
  obtain ⟨h, hh⟩ := exists_isTopPotential hF h1 1 fun _ _ _ => rfl
  refine ⟨fun g => (h g).val, ⟨fun g g' hg => by
      simp only [hh.eq_of_topRegionStep hS h1 hg],
    fun p => ?_, fun p => ?_, fun g => ?_⟩⟩
  · have key : ∀ a : ZMod 2, ((1 : ℤ) - 2 * ((a + 1).val : ℤ)) = -(1 - 2 * (a.val : ℤ)) := by
      decide
    simp only [hh.face, Pi.one_apply, one_mul]
    exact key _
  · have key : ∀ a : ZMod 2, ((1 : ℤ) - 2 * ((a + 1).val : ℤ)) = -(1 - 2 * (a.val : ℤ)) := by
      decide
    simp only [hh.hole, Pi.one_apply, one_mul]
    exact key _
  · have key : ∀ a : ZMod 2, ((1 : ℤ) - 2 * (a.val : ℤ)) * (1 - 2 * (a.val : ℤ)) = 1 := by
      decide
    exact key _

end State

end Canon.Flyping
