/-
Paths null in a complex split along a marked surface.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.SlideWalks

/-!
# Splitting homotopies of paths along a surface

A marking of the edges of a complex in which every face has an even number of marked edges stands
for a surface that crosses the marked edges once.  Its sides are walks of directed marked edges
through the faces.  Suppose that two walks with the same ends whose right sides are homotopic have
left sides within boundedly many moves off the surface.  If a path is within `A` moves of a path
off the surface, then its crossings are removed in adjacent pairs, each pair joined by a walk,
with boundedly many moves off the surface in all and boundedly long walks.

## Main definitions

* `LowDimensionalTopology.Tower.Reducible`: pairings of the crossings of a path.

## Main results

* `LowDimensionalTopology.Tower.reducible_of_movesWithin`: null paths split.
* `LowDimensionalTopology.Tower.movesWithin_off`: paths off the surface are null off it.
-/

namespace LowDimensionalTopology.Tower

variable {V : Type*}

/-- The crossings of a path are removed in adjacent pairs, down to a path within `B` moves of
`p₀` off the surface, the walks having `n` steps in all. -/
inductive Reducible (F : V → V → V → Prop) (X : V → V → Prop) (p₀ : List V) :
    ℕ → ℕ → List V → Prop
  | flat {n B : ℕ} {w : List V} (hw : IsFlat X w)
      (h : MovesWithin (offFaces F X) B w p₀) : Reducible F X p₀ n B w
  | pair {n k B j : ℕ} (u M v : List V) {a b c d : V} {L R : List V} (hab : X a b)
      (hcd : X c d) (hM : IsFlat X M) (hb : M.head? = some b) (hc : M.getLast? = some c)
      (hq : SlideWalk F X (a, b) (d, c) k L R) (hj : MovesWithin (offFaces F X) j M R)
      (h : Reducible F X p₀ n B (u ++ L ++ v)) :
      Reducible F X p₀ (n + k) (B + j) (u ++ a :: M ++ d :: v)

variable {F : V → V → V → Prop} {X : V → V → Prop} {p₀ : List V}

variable (hX : IsMarking F X)
include hX

namespace Reducible

variable {n n' B B' : ℕ} {w : List V}

omit hX in
/-- More may be allowed. -/
theorem mono (h : Reducible F X p₀ n B w) (hn : n ≤ n') (hB : B ≤ B') :
    Reducible F X p₀ n' B' w := by
  induction h generalizing n' B' with
  | flat hw h => exact .flat hw (h.mono hB)
  | @pair m k C j u M v a b c d L R hab hcd hM hb hc hq hj h ih =>
    have := Reducible.pair u M v hab hcd hM hb hc hq hj
      (ih (n' := n' - k) (B' := B' - j) (by omega) (by omega))
    rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at this

omit hX in
/-- The same path written differently. -/
theorem congr_list {w' : List V} (h : Reducible F X p₀ n B w) (e : w = w') :
    Reducible F X p₀ n B w' :=
  e ▸ h

/-- **A flat stretch replaced.** -/
theorem subst {u v P P' : List V} {j : ℕ} (h : Reducible F X p₀ n B (u ++ P ++ v))
    (hP : IsFlat X P) (hP' : IsFlat X P')
    (hj : MovesWithin (offFaces F X) j P P') :
    Reducible F X p₀ n (B + j) (u ++ P' ++ v) := by
  generalize hw : u ++ P ++ v = w at h
  induction h generalizing u v with
  | @flat m C w hfl hm =>
    subst hw
    refine .flat ?_ (((hj.congr u v).symm.trans hm).mono (Nat.add_comm j C).le)
    rw [IsFlat, List.append_assoc, List.isChain_append] at hfl ⊢
    refine ⟨hfl.1, ?_, ?_⟩
    · rw [List.isChain_append] at hfl ⊢
      exact ⟨hP', hfl.2.1.2.1, hX.getLast?_eq hj ▸ hfl.2.1.2.2⟩
    · have : (P' ++ v).head? = (P ++ v).head? := by
        rw [List.head?_append, List.head?_append, hj.head?_eq]
      exact this ▸ hfl.2.2
  | @pair m k C i U M W a b c d L R hab hcd hM hb hc hq hi h ih =>
    obtain ⟨M₀, rfl⟩ := exists_eq_cons hb
    obtain ⟨L₀, hL⟩ := exists_eq_cons (hq.ends).1
    have hw' : u ++ P ++ v = U ++ a :: b :: (M₀ ++ d :: W) := by simpa using hw
    rcases split_of_isFlat hab hP hw' with ⟨t, ht, ht'⟩ | ⟨t, ht, ht'⟩
    · -- before the first crossing
      have hout : u ++ P ++ (t ++ L₀ ++ W) = U ++ L ++ W := by
        rw [hL, ← List.append_assoc, ← List.append_assoc, ← ht']; simp
      have hlast : (u ++ P' ++ t).getLast? = some a := by
        have := congrArg List.getLast? ht'
        rw [List.getLast?_concat] at this
        rw [this, List.getLast?_append, List.getLast?_append, List.getLast?_append,
          List.getLast?_append, hX.getLast?_eq hj]
      obtain ⟨U', hU'⟩ := exists_eq_concat hlast
      have := Reducible.pair U' (b :: M₀) W hab hcd hM hb hc hq hi
        (B := C + j) (n := m) (by
          have h' := ih hout
          have e : u ++ P' ++ (t ++ L₀ ++ W) = U' ++ (a :: L₀) ++ W := by
            rw [show U' ++ (a :: L₀) = U' ++ [a] ++ L₀ by simp, ← hU']; simp
          exact hL ▸ e ▸ h')
      refine (this.mono le_rfl (by omega : C + j + i ≤ C + i + j)).congr_list ?_
      rw [ht, ← List.append_assoc (u ++ P'), hU']
      simp
    · obtain ⟨M₁, hM₁⟩ := exists_eq_concat hc
      have hw'' : t ++ P ++ v = M₁ ++ c :: d :: W := by
        rw [← ht', ← List.cons_append, hM₁]; simp
      rcases split_of_isFlat hcd hP hw'' with ⟨s, hs, hs'⟩ | ⟨s, hs, hs'⟩
      · -- between the two crossings
        rw [← hM₁] at hs'
        have hlast : (t ++ P' ++ s).getLast? = some c := by
          rw [← hc, hs', List.getLast?_append, List.getLast?_append, List.getLast?_append,
            List.getLast?_append, hX.getLast?_eq hj]
        have hhead : (t ++ P' ++ s).head? = some b := by
          rw [← hb, hs', List.head?_append, List.head?_append, List.head?_append,
            List.head?_append, hj.head?_eq]
        have hflat : IsFlat X (t ++ P' ++ s) := by
          rw [hs'] at hM
          rw [IsFlat, List.append_assoc, List.isChain_append] at hM ⊢
          refine ⟨hM.1, ?_, ?_⟩
          · rw [List.isChain_append] at hM ⊢
            exact ⟨hP', hM.2.1.2.1, hX.getLast?_eq hj ▸ hM.2.1.2.2⟩
          · have : (P' ++ s).head? = (P ++ s).head? := by
              rw [List.head?_append, List.head?_append, hj.head?_eq]
            exact this ▸ hM.2.2
        have := Reducible.pair U (t ++ P' ++ s) W hab hcd hflat hhead hlast hq
          ((hj.congr t s).symm.trans (hs' ▸ hi)) h
        refine (this.mono le_rfl (by omega : C + (j + i) ≤ C + i + j)).congr_list ?_
        simp [ht, hs]
      · -- after the second crossing
        obtain ⟨L₁, hL₁⟩ := exists_eq_concat (hq.ends).2.1
        have hout : U ++ L₁ ++ s ++ P ++ v = U ++ L ++ W := by
          rw [hL₁]; simp [hs']
        have hhead : (s ++ P' ++ v).head? = some d := by
          have := congrArg List.head? hs'
          simp only [List.head?_cons] at this
          rw [this, List.head?_append, List.head?_append, List.head?_append, List.head?_append,
            hj.head?_eq]
        obtain ⟨W', hW'⟩ := exists_eq_cons hhead
        have := Reducible.pair U (b :: M₀) W' hab hcd hM hb hc hq hi
          (B := C + j) (n := m) (by
            have h' := ih hout
            rw [hL₁]
            simpa [hW'] using h')
        refine (this.mono le_rfl (by omega : C + j + i ≤ C + i + j)).congr_list ?_
        rw [ht, hs, hM₁, ← hW']
        simp

/-- **Reversed paths.** -/
theorem reverse (h : Reducible F X p₀ n B w) :
    Reducible F X p₀.reverse n B w.reverse := by
  induction h with
  | flat hw h => exact .flat (hX.isFlat_reverse hw) (h.reverse fun _ _ _ => hX.offFaces_rev)
  | @pair m k C i U M W a b c d L R hab hcd hM hb hc hq hi h ih =>
    refine (Reducible.pair W.reverse M.reverse U.reverse (hX.symm hcd) (hX.symm hab)
      (hX.isFlat_reverse hM) (by simpa using hc) (by simpa using hb) (hq.reverse hX)
      (hi.reverse fun _ _ _ => hX.offFaces_rev) (by simpa using ih)).congr_list ?_
    simp

/-- **A crossing slid.** -/
theorem slide {u v : List V} {a b a' b' : V} (hs : IsSlide F X (a, b) (a', b'))
    (h : Reducible F X p₀ n B (u ++ a :: b :: v)) :
    Reducible F X p₀ (n + 1) (B + 2) (u ++ a :: a' :: b' :: b :: v) := by
  generalize hw : u ++ a :: b :: v = w at h
  induction h generalizing u v with
  | @flat m C w hfl hm =>
    subst hw
    exact absurd hs.1 hfl.not_cross
  | @pair m k C i U M W a₀ b₀ c d L R hab hcd hM hb hc hq hi h ih =>
    obtain ⟨M₀, rfl⟩ := exists_eq_cons hb
    have hside := hX.slide_side hs
    rcases split_of_cross
        (show u ++ a :: b :: v = U ++ a₀ :: b₀ :: (M₀ ++ d :: W) by simpa using hw)
      with ⟨rfl, rfl, rfl, rfl⟩ | ⟨t, ht, ht'⟩ | ⟨t, ht, ht'⟩
    · -- the first crossing
      obtain ⟨L₀, rfl⟩ := exists_eq_cons hq.ends.1
      have hM' : IsFlat X (b' :: b :: M₀) :=
        List.isChain_cons_cons.2 ⟨fun e => hside.2.1 (hX.symm e), hM⟩
      have hP : IsFlat X [a, a', a] := List.isChain_cons_cons.2 ⟨hside.1,
        List.isChain_cons_cons.2 ⟨fun e => hside.1 (hX.symm e), List.isChain_singleton a⟩⟩
      have h' := h.congr_list (show u ++ (a :: L₀) ++ W = u ++ [a] ++ (L₀ ++ W) by simp)
      have := Reducible.pair (u ++ [a]) (b' :: b :: M₀) W hs.2.1 hcd hM' rfl
        (by rw [← hc, List.getLast?_cons_cons]) (SlideWalk.cons (hX.slide_symm hs) hq)
        (by simpa using hi.congr [b'] [])
        ((h'.subst hX (List.isChain_singleton a) hP
          (hX.moves_back hside.1 hside.2.2.1).symm).congr_list (by simp))
      exact (this.congr_list (by simp)).mono (by omega) (by omega)
    · -- before the first crossing
      obtain ⟨L₀, rfl⟩ := exists_eq_cons hq.ends.1
      have hout : u ++ a :: b :: (t ++ L₀ ++ W) = U ++ (a₀ :: L₀) ++ W := by
        rw [show U ++ (a₀ :: L₀) = U ++ [a₀] ++ L₀ by simp, ht]; simp
      have hlast : (u ++ a :: a' :: b' :: b :: t).getLast? = some a₀ := by
        have e := congrArg List.getLast? ht
        rw [List.getLast?_concat] at e
        rw [e]; simp [List.getLast?_append, List.getLast?_cons]
      obtain ⟨U', hU'⟩ := exists_eq_concat hlast
      have := Reducible.pair U' (b₀ :: M₀) W hab hcd hM hb hc hq hi
        ((ih hout).congr_list (show u ++ a :: a' :: b' :: b :: (t ++ L₀ ++ W) =
          U' ++ (a₀ :: L₀) ++ W by
          rw [show U' ++ (a₀ :: L₀) = U' ++ [a₀] ++ L₀ by simp, ← hU']; simp))
      refine (this.mono (by omega) (by omega)).congr_list ?_
      rw [ht', show u ++ a :: a' :: b' :: b :: (t ++ b₀ :: (M₀ ++ d :: W)) =
        u ++ a :: a' :: b' :: b :: t ++ b₀ :: (M₀ ++ d :: W) by simp, hU']
      simp
    · obtain ⟨M₁, hM₁⟩ := exists_eq_concat hc
      obtain ⟨t', ht₁⟩ : ∃ t', b₀ :: t = t' ++ [a] := exists_eq_concat (by
        have e := congrArg List.getLast? ht
        rw [List.getLast?_concat] at e
        rw [e]; simp [List.getLast?_append, List.getLast?_cons])
      obtain rfl : u = U ++ a₀ :: t' := List.append_cancel_right (bs := [a]) (by
        rw [ht, ht₁]; simp)
      have hrest : t' ++ a :: b :: v = M₁ ++ c :: d :: W := by
        rw [show t' ++ a :: b :: v = t' ++ [a] ++ b :: v by simp, ← ht₁, List.cons_append, ← ht',
          ← List.cons_append, hM₁]
        simp
      rcases split_of_cross hrest with ⟨rfl, rfl, rfl, rfl⟩ | ⟨s, hs₁, -⟩ | ⟨s, hs₁, hs₂⟩
      · -- the second crossing
        obtain ⟨L₁, hL₁⟩ := exists_eq_concat hq.ends.2.1
        have hM' : IsFlat X (b₀ :: M₀ ++ [a']) := by
          refine List.IsChain.append hM (List.isChain_singleton a') fun x hx y hy => ?_
          rw [hc, Option.mem_def, Option.some.injEq] at hx
          rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          exact hx ▸ hy ▸ hside.1
        have hP : IsFlat X [b, b', b] := List.isChain_cons_cons.2 ⟨hside.2.1,
          List.isChain_cons_cons.2 ⟨fun e => hside.2.1 (hX.symm e), List.isChain_singleton b⟩⟩
        have h' := h.congr_list (show U ++ L ++ v = U ++ L₁ ++ [b] ++ v by rw [hL₁]; simp)
        have := Reducible.pair U (b₀ :: M₀ ++ [a']) (b :: v) hab hs.2.1 hM' rfl List.getLast?_concat
          (hq.snoc (hX.slide_swap hs)) (by simpa using hi.congr [] [a'])
          ((h'.subst hX (List.isChain_singleton b) hP
            (hX.moves_back hside.2.1 hside.2.2.2).symm).congr_list (by rw [hL₁]; simp))
        refine (this.congr_list ?_).mono (by omega) (by omega)
        rw [hM₁]; simp
      · -- inside
        refine absurd hs.1 (IsFlat.not_cross (u := t') (v := s) ?_)
        rwa [← hs₁, ← hM₁]
      · -- after the second crossing
        obtain ⟨L₁, rfl⟩ := exists_eq_concat hq.ends.2.1
        obtain ⟨s', hs'⟩ : ∃ s', d :: s = s' ++ [a] := exists_eq_concat (by
          have e := congrArg List.getLast? hs₁
          rw [List.getLast?_concat] at e
          rw [e]; simp [List.getLast?_append, List.getLast?_cons])
        have hout : U ++ L₁ ++ s' ++ a :: b :: v = U ++ (L₁ ++ [d]) ++ W := by
          rw [show U ++ L₁ ++ s' ++ a :: b :: v = U ++ L₁ ++ (s' ++ [a]) ++ b :: v by simp, ← hs',
            hs₂]
          simp
        have := Reducible.pair U (b₀ :: M₀) (s ++ a' :: b' :: b :: v) hab hcd hM hb hc hq hi
          ((ih hout).congr_list (by
            rw [show U ++ L₁ ++ s' ++ a :: a' :: b' :: b :: v =
              U ++ L₁ ++ (s' ++ [a]) ++ a' :: b' :: b :: v by simp, ← hs']
            simp))
        refine (this.mono (by omega) (by omega)).congr_list ?_
        rw [show U ++ a₀ :: t' ++ a :: a' :: b' :: b :: v =
          U ++ a₀ :: (t' ++ [a]) ++ a' :: b' :: b :: v by simp, hs₁, hM₁]
        simp

/-- A crossing slid along a walk leaves the two sides behind. -/
theorem slide_along {u v : List V} {p q : V × V} {k : ℕ} {L R : List V}
    (hq : SlideWalk F X p q k L R) (h : Reducible F X p₀ n B (u ++ p.1 :: p.2 :: v)) :
    Reducible F X p₀ (n + k) (B + 2 * k) (u ++ L ++ R.reverse ++ v) := by
  induction hq generalizing u v n B with
  | single a b _ => simpa using h
  | @cons a b p q k L R hs _ ih =>
    have := ih (u := u ++ [a]) (v := b :: v) ((h.slide hX hs).congr_list (by simp))
    refine (this.congr_list ?_).mono (by omega) (by omega)
    simp

/-- Two crossings of one face are cancelled when the second is the first of a pair. -/
theorem delete_next {k j : ℕ} {u M v : List V} {a b g c d : V} {L R : List V} (hab : X a b)
    (hbg : X b g) (hF : F a b g) (hM : IsFlat X M) (hb : M.head? = some g)
    (hq : SlideWalk F X (b, g) (d, c) k L R) (hj : MovesWithin (offFaces F X) j M R)
    (h : Reducible F X p₀ n B (u ++ a :: L ++ v)) :
    Reducible F X p₀ (n + k + 1) (B + j + 5 * k + 3) (u ++ a :: M ++ d :: v) := by
  obtain ⟨L₀, rfl⟩ := exists_eq_cons hq.ends.1
  obtain ⟨M₀, rfl⟩ := exists_eq_cons hb
  obtain ⟨R₀, rfl⟩ := exists_eq_cons hq.ends.2.2.1
  have hag : ¬ X a g := fun e => ((hX.even hF).1 e).1 hab hbg
  have hw := SlideWalk.cons (a := a) (b := b) (p := (g, b))
    ⟨hab, hX.symm hbg, .inr ⟨rfl, hX.rot hF⟩⟩ (hq.swap hX)
  have hflat := hq.isFlat hX
  have h₁ := (h.congr_list (show u ++ a :: (b :: L₀) ++ v = u ++ a :: b :: (L₀ ++ v) by simp))
    |>.slide_along hX hw
  have hP : IsFlat X ((b :: L₀).reverse ++ b :: L₀) := by
    refine List.IsChain.append (hX.isFlat_reverse hflat.1) hflat.1 fun x hx y hy => ?_
    rw [List.getLast?_reverse, List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    exact hx ▸ hy ▸ hX.irrefl b
  have h₂ := (h₁.congr_list (show u ++ a :: g :: R₀ ++ (b :: b :: L₀).reverse ++ (L₀ ++ v) =
    u ++ a :: g :: R₀ ++ ((b :: L₀).reverse ++ b :: L₀) ++ v by simp)).subst hX hP
      (List.isChain_singleton d) (hq.moves_back hX)
  have h₃ := (h₂.congr_list (show u ++ a :: g :: R₀ ++ [d] ++ v =
    u ++ (a :: g :: R₀) ++ (d :: v) by simp)).subst hX (P' := a :: g :: M₀)
      (List.isChain_cons_cons.2 ⟨hag, hflat.2⟩) (List.isChain_cons_cons.2 ⟨hag, hM⟩)
      (by simpa using (hj.congr [a] []).symm)
  exact (h₃.congr_list (by simp)).mono (by omega) (by omega)

/-- **Two crossings of one face cancelled.** -/
theorem delete {Φ : ℕ → ℕ} (hmono : Monotone Φ)
    (hfill : ∀ {p q : V × V} {k k' : ℕ} {L R L' R' : List V}, SlideWalk F X p q k L R →
      SlideWalk F X p q k' L' R' → (∃ i, MovesWithin F i R R') →
      MovesWithin (offFaces F X) (Φ (k + k')) L L')
    {u v : List V} {a b g : V} (hab : X a b) (hbg : X b g) (hF : F a b g)
    (h : Reducible F X p₀ n B (u ++ a :: b :: g :: v)) :
    Reducible F X p₀ (n + 1) (B + Φ (n + 1) + 5 * n + 3) (u ++ a :: g :: v) := by
  generalize hw : u ++ a :: b :: g :: v = w at h
  induction h generalizing u v with
  | @flat m C w hfl hm =>
    subst hw
    exact absurd hab hfl.not_cross
  | @pair m k C i U M W a₀ b₀ c d L R hab₀ hcd hM hb hc hq hi h ih =>
    obtain ⟨M₀, rfl⟩ := exists_eq_cons hb
    have hΦ : Φ (m + 1) ≤ Φ (m + k + 1) := hmono (by omega)
    have hag : ¬ X a g := fun e => ((hX.even hF).1 e).1 hab hbg
    rcases split_of_cross (show u ++ [a] ++ b :: g :: v = U ++ a₀ :: b₀ :: (M₀ ++ d :: W) by
      simpa using hw) with ⟨e₁, rfl, rfl, rfl⟩ | ⟨t, ht, ht'⟩ | ⟨t, ht, ht'⟩
    · -- the second is the first of a pair
      subst e₁
      have := delete_next hX (u := u) (v := W) hab hbg hF hM hb hq hi
        (h.congr_list (by simp))
      exact (this.congr_list (by simp)).mono (by omega) (by omega)
    · -- before the first crossing
      obtain ⟨L₀, rfl⟩ := exists_eq_cons hq.ends.1
      have hout : u ++ a :: b :: g :: (t ++ L₀ ++ W) = U ++ (a₀ :: L₀) ++ W := by
        rw [show U ++ (a₀ :: L₀) = U ++ [a₀] ++ L₀ by simp, ht]; simp
      have hlast : (u ++ a :: g :: t).getLast? = some a₀ := by
        have e := congrArg List.getLast? ht
        rw [List.getLast?_concat] at e
        rw [e]; simp [List.getLast?_append, List.getLast?_cons]
      obtain ⟨U', hU'⟩ := exists_eq_concat hlast
      have := Reducible.pair U' (b₀ :: M₀) W hab₀ hcd hM hb hc hq hi
        ((ih hout).congr_list (show u ++ a :: g :: (t ++ L₀ ++ W) =
          U' ++ (a₀ :: L₀) ++ W by
          rw [show U' ++ (a₀ :: L₀) = U' ++ [a₀] ++ L₀ by simp, ← hU']; simp))
      refine (this.mono (by omega) (by omega)).congr_list ?_
      rw [ht', show u ++ a :: g :: (t ++ b₀ :: (M₀ ++ d :: W)) =
        u ++ a :: g :: t ++ b₀ :: (M₀ ++ d :: W) by simp, hU']
      simp
    · rcases split_of_cross (show u ++ a :: b :: [] = U ++ a₀ :: b₀ :: t by simpa using ht) with
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨s, -, hs⟩ | ⟨s, hs₁, hs₂⟩
      · -- the two are a pair
        obtain rfl : M₀ = [] := by
          rcases M₀ with _ | ⟨x, M₁⟩
          · rfl
          · simp only [List.nil_append, List.cons_append, List.cons.injEq] at ht'
            exact absurd (ht'.1 ▸ hbg) (List.isChain_cons_cons.1 hM).1
        simp only [List.nil_append, List.cons.injEq] at ht'
        obtain ⟨rfl, rfl⟩ := ht'
        obtain rfl : b = c := by simpa using hc
        have hs : IsSlide F X (a, b) (d, b) := ⟨hab, hX.symm hbg, .inr ⟨rfl, hX.rot hF⟩⟩
        have hw' := SlideWalk.cons hs (SlideWalk.single d b (hX.symm hbg))
        have hfl : MovesWithin (offFaces F X) (Φ (k + 1)) L [a, d] :=
          hfill hq hw' ⟨i + 1, (hi.symm.imp fun _ _ _ h => h.1).trans
            (MovesWithin.of_move (.repeated [] [] b)).symm⟩
        have := h.subst hX (hq.isFlat hX).1 (hw'.isFlat hX).1 hfl
        have hk : Φ (k + 1) ≤ Φ (m + k + 1) := hmono (by omega)
        exact (this.congr_list (by simp)).mono (by omega) (by omega)
      · simp at hs
      · -- after the first crossing
        obtain ⟨M₁, hM₁⟩ := exists_eq_concat hc
        obtain ⟨t', ht₁⟩ : ∃ t', b₀ :: s = t' ++ [a] := exists_eq_concat (by
          have e := congrArg List.getLast? hs₁
          rw [List.getLast?_concat] at e
          rw [e]; simp [List.getLast?_append, List.getLast?_cons])
        obtain rfl : u = U ++ a₀ :: t' := List.append_cancel_right (bs := [a]) (by
          rw [hs₁, ht₁]; simp)
        have hrest : t' ++ a :: b :: g :: v = M₁ ++ c :: d :: W := by
          rw [show t' ++ a :: b :: g :: v = t' ++ [a] ++ [b] ++ g :: v by simp, ← ht₁,
            List.cons_append, List.cons_append, ← hs₂, ← ht', ← List.cons_append, hM₁]
          simp
        rcases split_of_cross hrest with ⟨rfl, rfl, rfl, rfl⟩ | ⟨z, hz₁, -⟩ | ⟨z, hz₁, hz₂⟩
        · -- the first is the second of a pair
          obtain ⟨L₁, rfl⟩ := exists_eq_concat hq.ends.2.1
          have hrev := delete_next hX (u := v.reverse) (v := U.reverse)
            (hX.symm hbg) (hX.symm hab) (hX.swap (hX.rot (hX.swap hF)))
            (hX.isFlat_reverse hM) (by rw [List.head?_reverse]; exact hc) (hq.reverse hX)
            (hi.reverse fun _ _ _ => hX.offFaces_rev)
            ((h.reverse hX).congr_list (by simp))
          have := hrev.reverse hX
          rw [List.reverse_reverse] at this
          refine (this.congr_list ?_).mono (by omega) (by omega)
          simp [hM₁]
        · refine absurd hab (IsFlat.not_cross (u := t') (v := z) ?_)
          rwa [← hz₁, ← hM₁]
        · obtain ⟨L₁, rfl⟩ := exists_eq_concat hq.ends.2.1
          obtain ⟨s', hs'⟩ : ∃ s', d :: z = s' ++ [a] := exists_eq_concat (by
            have e := congrArg List.getLast? hz₁
            rw [List.getLast?_concat] at e
            rw [e]; simp [List.getLast?_append, List.getLast?_cons])
          have hout : U ++ L₁ ++ s' ++ a :: b :: g :: v = U ++ (L₁ ++ [d]) ++ W := by
            rw [show U ++ L₁ ++ s' ++ a :: b :: g :: v =
              U ++ L₁ ++ (s' ++ [a]) ++ b :: g :: v by simp, ← hs', hz₂]
            simp
          have := Reducible.pair U (b₀ :: M₀) (z ++ g :: v) hab₀ hcd hM hb hc hq hi
            ((ih hout).congr_list (by
              rw [show U ++ L₁ ++ s' ++ a :: g :: v = U ++ L₁ ++ (s' ++ [a]) ++ g :: v by simp,
                ← hs']
              simp))
          refine (this.mono (by omega) (by omega)).congr_list ?_
          rw [show U ++ a₀ :: t' ++ a :: g :: v = U ++ a₀ :: (t' ++ [a]) ++ g :: v by simp, hz₁,
            hM₁]
          simp

/-- Two crossings of one face put in. -/
theorem insert {u v : List V} {a b g : V} (hab : X a b) (hbg : X b g) (hF : F a b g)
    (h : Reducible F X p₀ n B (u ++ a :: g :: v)) :
    Reducible F X p₀ (n + 1) (B + 1) (u ++ a :: b :: g :: v) := by
  have hs : IsSlide F X (a, b) (g, b) := ⟨hab, hX.symm hbg, .inr ⟨rfl, hX.rot hF⟩⟩
  exact (Reducible.pair u [b] v hab hbg (List.isChain_singleton b) rfl rfl
    (SlideWalk.cons hs (SlideWalk.single g b (hX.symm hbg)))
    (MovesWithin.of_move (.repeated [] [] b)).symm
    (h.congr_list (show u ++ a :: g :: v = u ++ [a, g] ++ v by simp))).congr_list (by simp)

end Reducible

omit hX in
/-- The moves of one face off the surface. -/
theorem moves_face {a b c : V} (h : offFaces F X a b c) :
    MovesWithin (offFaces F X) 1 [a, b, c] [a, c] :=
  .of_move (.face [] [] a b c h)

variable {Φ : ℕ → ℕ} (hmono : Monotone Φ)
  (hfill : ∀ {p q : V × V} {k k' : ℕ} {L R L' R' : List V}, SlideWalk F X p q k L R →
    SlideWalk F X p q k' L' R' → (∃ i, MovesWithin F i R R') →
    MovesWithin (offFaces F X) (Φ (k + k')) L L')
include hmono hfill

/-- One move keeps the crossings paired. -/
theorem Reducible.step {n B : ℕ} {w w' : List V} (hm : PathMove F w w' ∨ PathMove F w' w)
    (h : Reducible F X p₀ n B w') :
    Reducible F X p₀ (n + 1) (B + Φ (n + 1) + 5 * n + 6) w := by
  rcases hm with hm | hm <;> cases hm with
  | repeated u v a =>
    have h₁ : MovesWithin (offFaces F X) 1 [a, a] [a] := .of_move (.repeated [] [] a)
    have hf : IsFlat X [a, a] :=
      List.isChain_cons_cons.2 ⟨hX.irrefl a, List.isChain_singleton a⟩
    first
      | exact ((h.congr_list (show u ++ a :: v = u ++ [a] ++ v by simp)).subst hX
          (List.isChain_singleton a) hf h₁.symm |>.congr_list (by simp)).mono (by omega) (by omega)
      | exact ((h.congr_list (show u ++ a :: a :: v = u ++ [a, a] ++ v by simp)).subst hX
          hf (List.isChain_singleton a) h₁ |>.congr_list (by simp)).mono (by omega) (by omega)
  | face u v a b c hF =>
    have heven := hX.even hF
    have single : ∀ x : V, IsFlat X [x] := fun x => List.isChain_singleton x
    have two : ∀ {x y : V}, ¬ X x y → IsFlat X [x, y] := fun hxy =>
      List.isChain_cons_cons.2 ⟨hxy, single _⟩
    have three : ∀ {x y : V}, ¬ X x y → IsFlat X [x, y, x] := fun hxy =>
      List.isChain_cons_cons.2 ⟨hxy, two fun e => hxy (hX.symm e)⟩
    have dd : ∀ x : V, MovesWithin (offFaces F X) 1 [x, x] [x] := fun x =>
      .of_move (.repeated [] [] x)
    by_cases hab : X a b <;> by_cases hbc : X b c
    · first
        | exact (h.insert hX hab hbc hF).mono (by omega) (by omega)
        | exact (h.delete hX hmono hfill hab hbc hF).mono (by omega) (by omega)
    · have hac : X a c := by tauto
      have hFbc : b ≠ c → F c b c := fun _ => hX.rot (hX.dup (hX.rot (hX.swap (hX.rot hF))))
      have hcb : ¬ X c b := fun e => hbc (hX.symm e)
      first
        | exact ((((h.slide hX (a' := a) (b' := b) ⟨hac, hab, .inl ⟨rfl, hX.rot hF⟩⟩).congr_list
              (show u ++ a :: a :: b :: c :: v = u ++ [a, a] ++ b :: c :: v by simp)).subst hX
            (two (hX.irrefl a)) (single a) (dd a)).congr_list (by simp)).mono (by omega) (by omega)
        | have h₁ := ((h.slide hX (a' := a) (b' := c) ⟨hab, hac, .inl ⟨rfl, hF⟩⟩).congr_list
              (show u ++ a :: a :: c :: b :: c :: v = u ++ [a, a] ++ c :: b :: c :: v by
                simp)).subst
            hX (two (hX.irrefl a)) (single a) (dd a)
          have h₂ := (h₁.congr_list (show u ++ [a] ++ c :: b :: c :: v =
              u ++ [a] ++ [c, b, c] ++ v by simp)).subst hX (three hcb) (single c)
            (hX.moves_back hcb fun hne => hFbc hne.symm)
          exact (h₂.congr_list (by simp)).mono (by omega) (by omega)
    · have hac : X a c := by tauto
      have hFab : a ≠ b → F a b a := fun _ => hX.rot (hX.dup hF)
      first
        | exact ((((h.slide hX (a' := b) (b' := c) ⟨hac, hbc, .inr ⟨rfl, hF⟩⟩).congr_list
              (show u ++ a :: b :: c :: c :: v = u ++ [a, b] ++ [c, c] ++ v by simp)).subst hX
            (two (hX.irrefl c)) (single c) (dd c)).congr_list (by simp)).mono (by omega) (by omega)
        | have h₁ := ((h.congr_list (show u ++ a :: b :: c :: v = u ++ [a] ++ b :: c :: v by simp)
              |>.slide hX (a' := a) (b' := c) ⟨hbc, hac, .inr ⟨rfl, hX.swap hF⟩⟩).congr_list
              (show u ++ [a] ++ b :: a :: c :: c :: v = u ++ [a, b, a] ++ [c, c] ++ v by
                simp)).subst
            hX (two (hX.irrefl c)) (single c) (dd c)
          have h₂ := (h₁.congr_list (show u ++ [a, b, a] ++ [c] ++ v =
              u ++ [a, b, a] ++ (c :: v) by simp)).subst hX (three hab) (single a)
            (hX.moves_back hab hFab)
          exact (h₂.congr_list (by simp)).mono (by omega) (by omega)
    · have hac : ¬ X a c := hX.not_cross ⟨hF, hab, hbc⟩
      first
        | exact ((h.congr_list (show u ++ a :: c :: v = u ++ [a, c] ++ v by simp)).subst hX
            (two hac) (List.isChain_cons_cons.2 ⟨hab, two hbc⟩) (moves_face ⟨hF, hab, hbc⟩).symm
            |>.congr_list (by simp)).mono (by omega) (by omega)
        | exact ((h.congr_list (show u ++ a :: b :: c :: v = u ++ [a, b, c] ++ v by simp)).subst hX
            (List.isChain_cons_cons.2 ⟨hab, two hbc⟩) (two hac) (moves_face ⟨hF, hab, hbc⟩)
            |>.congr_list (by simp)).mono (by omega) (by omega)

/-- **Null paths split.**  A path within `A` moves of a flat path has its crossings paired by walks
of at most `A` steps in all, with at most `A * (Φ A + 5 A + 6)` moves off the surface. -/
theorem reducible_of_movesWithin {A : ℕ} {w : List V} (hp : IsFlat X p₀)
    (h : MovesWithin F A w p₀) : Reducible F X p₀ A (A * (Φ A + 5 * A + 6)) w := by
  induction h with
  | refl n w => exact (Reducible.flat hp (.refl 0 w)).mono (Nat.zero_le _) (Nat.zero_le _)
  | @head n w w' w'' hm _ ih =>
    refine (Reducible.step hX hmono hfill hm (ih hp)).mono le_rfl ?_
    have : Φ n ≤ Φ (n + 1) := hmono (Nat.le_succ n)
    have := Nat.mul_le_mul_left n (show Φ n + 5 * n + 6 ≤ Φ (n + 1) + 5 * (n + 1) + 6 by omega)
    have e := Nat.succ_mul n (Φ (n + 1) + 5 * (n + 1) + 6)
    rw [Nat.succ_eq_add_one] at e
    omega

/-- **Paths off the surface are null off it.** -/
theorem movesWithin_off {A : ℕ} {w : List V} (hw : IsFlat X w) (hp : IsFlat X p₀)
    (h : MovesWithin F A w p₀) :
    MovesWithin (offFaces F X) (A * (Φ A + 5 * A + 6)) w p₀ := by
  have hr := reducible_of_movesWithin hX hmono hfill hp h
  generalize A * (Φ A + 5 * A + 6) = B at hr ⊢
  cases hr with
  | flat _ h => exact h
  | pair u M v hab hcd hM hb hc hq hj h =>
    obtain ⟨M₀, rfl⟩ := exists_eq_cons hb
    exact absurd hab (IsFlat.not_cross (u := u) (v := M₀ ++ _ :: v) (by simpa using hw))


end LowDimensionalTopology.Tower
