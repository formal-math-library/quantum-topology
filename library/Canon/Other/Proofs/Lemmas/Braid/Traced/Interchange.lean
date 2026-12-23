import Canon.Other.Proofs.Lemmas.Braid.Traced.Curl
import Canon.Other.Proofs.Lemmas.Braid.Traced.FullTwist

/-!
# Distant operations on traced braids commute

Minima, maxima and crossings on the right pass minima, maxima and crossings on their left, and so
do the composites that stand for turned crossings. A maximum on the left and a minimum on the right
need the full twist of the open strands.
-/

namespace Canon.TracedBraid

open BraidGroup

variable {n p q r i j i' j' : ℕ}

/-- An operation that leads from `p` open strands to `q`. -/
structure IsOp (p q : ℕ) (F : (Σ n, BraidGroup n) → Σ n, BraidGroup n) : Prop where
  congr : ∀ {x y}, Equiv p x y → Equiv q (F x) (F y)
  le : ∀ {x : Σ n, BraidGroup n}, p ≤ x.1 → q ≤ (F x).1

theorem IsOp.comp {F G : (Σ n, BraidGroup n) → Σ n, BraidGroup n} (hG : IsOp q r G)
    (hF : IsOp p q F) : IsOp p r (G ∘ F) :=
  ⟨fun h => hG.congr (hF.congr h), fun h => hG.le (hF.le h)⟩

theorem isOp_id : IsOp p p fun x => x := ⟨fun h => h, fun h => h⟩

theorem isOp_cup (hi : i ≤ p) (hj : j ≤ p) : IsOp p (p + 1) (cup i j) :=
  ⟨fun h => h.cup hi hj, fun h => Nat.add_le_add_right h 1⟩

theorem isOp_cap (hp : 0 < p) : IsOp p (p - 1) (cap p i j) :=
  ⟨fun h => h.cap hp, fun h => (Nat.sub_le p 1).trans h⟩

theorem isOp_above (hi : i + 1 < p) (o : Bool) : IsOp p p (above i o) :=
  ⟨fun h => h.above hi o, fun h => h⟩

theorem isOp_below (hj : j + 1 < p) (o : Bool) : IsOp p p (below j o) :=
  ⟨fun h => h.below hj o, fun h => h⟩

/-- `F` after `G` is `G'` after `F'`, up to equivalence with `r` open strands. -/
def Swaps (p r : ℕ) (G F F' G' : (Σ n, BraidGroup n) → Σ n, BraidGroup n) : Prop :=
  ∀ n (β : BraidGroup n), p ≤ n → Equiv r (F (G ⟨n, β⟩)) (G' (F' ⟨n, β⟩))

/-- One operation passes two. -/
theorem Swaps.left {G₁ G₂ F F₁ F₂ G₁' G₂' : (Σ n, BraidGroup n) → Σ n, BraidGroup n} {q' r : ℕ}
    (h₁ : Swaps p q' G₁ F₁ F₂ G₁') (h₂ : Swaps q r G₂ F F₁ G₂') (hG : IsOp p q G₁)
    (hG' : IsOp q' r G₂') : Swaps p r (G₂ ∘ G₁) F F₂ (G₂' ∘ G₁') := fun n β hn =>
  (h₂ (G₁ ⟨n, β⟩).1 (G₁ ⟨n, β⟩).2 (hG.le hn)).trans (hG'.congr (h₁ n β hn))

/-- Two operations pass one. -/
theorem Swaps.right {G G₁ G₂ F₁ F₂ F₁' F₂' : (Σ n, BraidGroup n) → Σ n, BraidGroup n} {q' r : ℕ}
    (h₁ : Swaps p q G F₁ F₁' G₁) (h₂ : Swaps q' r G₁ F₂ F₂' G₂) (hF : IsOp q r F₂)
    (hF' : IsOp p q' F₁') : Swaps p r G (F₂ ∘ F₁) (F₂' ∘ F₁') G₂ := fun n β hn =>
  (hF.congr (h₁ n β hn)).trans (h₂ (F₁' ⟨n, β⟩).1 (F₁' ⟨n, β⟩).2 (hF'.le hn))

/-- The family `F`, which uses `a` downward and `b` upward ends and leaves `c` downward ones,
passes what stands on its left. -/
structure Passes (a b c : ℕ)
    (F : ℕ → ℕ → ℕ → (Σ n, BraidGroup n) → Σ n, BraidGroup n) : Prop where
  isOp : ∀ {p i j}, i + a ≤ p → j + b ≤ p → IsOp p (p + c - a) (F p i j)
  cup : ∀ {p i j i' j'}, i ≤ i' → j ≤ j' → i' + a ≤ p → j' + b ≤ p →
    Swaps p (p + 1 + c - a) (cup i j) (F (p + 1) (i' + 1) (j' + 1)) (F p i' j') (cup i j)
  cap : ∀ {p i j i' j'}, i ≤ i' → j ≤ j' → i' + 1 + a ≤ p → j' + 1 + b ≤ p →
    Swaps p (p - 1 + c - a) (cap p i j) (F (p - 1) i' j') (F p (i' + 1) (j' + 1))
      (cap (p + c - a) i j)
  above : ∀ {p i i' j'} (o : Bool), i + 2 ≤ i' → i' + a ≤ p → j' + b ≤ p →
    Swaps p (p + c - a) (above i o) (F p i' j') (F p i' j') (above i o)
  below : ∀ {p j i' j'} (o : Bool), j + 2 ≤ j' → i' + a ≤ p → j' + b ≤ p →
    Swaps p (p + c - a) (below j o) (F p i' j') (F p i' j') (below j o)

theorem path_mul_path_succ {a c : ℕ} (hac : a ≤ c) (hn : c + 1 ≤ n) {N : ℕ} (hN : n < N) :
    path N a n * path N (c + 1) n = path N c (n - 1) * path N a n := by
  have := path_mul_path (n := N) (a := a) (b := n) (c := c) (d := n - 1) hac (by omega) hN
  rwa [show n - 1 + 1 = n by omega] at this

theorem gen_mul_path_inv {l a b : ℕ} (ha : a ≤ l) (hl : l + 1 < b) (hb : b < n) :
    gen n (l + 1) * (path n a b)⁻¹ = (path n a b)⁻¹ * gen n l := by
  rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, path_mul_gen ha hl hb, mul_inv_cancel_right]

theorem letter_mul_path_inv {l a b : ℕ} (ha : a ≤ l) (hl : l + 1 < b) (hb : b < n) (o : Bool) :
    letter n (l + 1) o * (path n a b)⁻¹ = (path n a b)⁻¹ * letter n l o := by
  have h : SemiconjBy (path n a b)⁻¹ (gen n l) (gen n (l + 1)) :=
    (gen_mul_path_inv ha hl hb).symm
  cases o
  exacts [h.inv_right.eq.symm, h.eq.symm]

theorem path_mul_letter {l a b : ℕ} (ha : a ≤ l) (hl : l + 1 < b) (hb : b < n) (o : Bool) :
    path n a b * letter n (l + 1) o = letter n l o * path n a b := by
  have h : SemiconjBy (path n a b) (gen n (l + 1)) (gen n l) := path_mul_gen ha hl hb
  cases o
  exacts [h.inv_right.eq, h.eq]

theorem commute_letter_path {l a b : ℕ} (h : l + 2 ≤ a ∨ b + 1 ≤ l) (o : Bool) :
    Commute (letter n l o) (path n a b) := by
  cases o
  exacts [Commute.inv_left (commute_gen_path h), commute_gen_path h]

theorem passes_cup : Passes 0 0 1 fun _ i j => cup i j where
  isOp hi hj := isOp_cup hi hj
  cup {p i j i' j'} hi hj hi' hj' n β hn := by
    rw [cup_eq (show i ≤ n by omega) (show j ≤ n by omega),
      cup_eq (show i' + 1 ≤ n + 1 by omega) (show j' + 1 ≤ n + 1 by omega),
      cup_eq (show i' ≤ n by omega) (show j' ≤ n by omega),
      cup_eq (show i ≤ n + 1 by omega) (show j ≤ n + 1 by omega)]
    refine .mk_congr ?_
    simp only [map_mul, map_inv, widen_path (Or.inl (Nat.lt_succ_self n))]
    have key : ∀ a c, a ≤ c → c ≤ n → path (n + 1 + 1) a n * path (n + 1 + 1) (c + 1) (n + 1) =
        (gen (n + 1 + 1) n)⁻¹ * path (n + 1 + 1) c n * path (n + 1 + 1) a (n + 1) := by
      intro a c hac hc
      have := path_mul_path_succ (n := n + 1) (N := n + 1 + 1) hac (by omega) (by omega)
      rw [Nat.add_sub_cancel, path_succ (show a ≤ n by omega), mul_assoc] at this
      rw [mul_assoc, eq_inv_mul_iff_mul_eq, this, path_succ (show a ≤ n by omega)]
    have hX := (commute_gen_widen_widen (n := n) le_rfl β).eq
    set X := widen (widen β)
    calc _ = (path (n + 1 + 1) i n * path (n + 1 + 1) (i' + 1) (n + 1))⁻¹ * X *
          (path (n + 1 + 1) j n * path (n + 1 + 1) (j' + 1) (n + 1)) := by group
      _ = (path (n + 1 + 1) i (n + 1))⁻¹ * (path (n + 1 + 1) i' n)⁻¹ *
          (gen (n + 1 + 1) n * X) * (gen (n + 1 + 1) n)⁻¹ *
            (path (n + 1 + 1) j' n * path (n + 1 + 1) j (n + 1)) := by
        rw [key i i' hi (by omega), key j j' hj (by omega)]; group
      _ = _ := by rw [hX]; group
  cap {p i j i' j'} hi hj hi' hj' n β hn := by
    obtain ⟨p, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    have hZ := equiv_gen_gen_conj (q := p) hn (path n i p * β * (path n j p)⁻¹)
    have hU : ∀ a, Commute (path (n + 1) (p + 1) n) (path (n + 1) a p) := fun a => by
      have : ∀ b, b ≤ n → Commute (path (n + 1) (p + 1) b) (path (n + 1) a p) := by
        intro b hb
        induction b with
        | zero => exact Commute.one_left _
        | succ b ih =>
          rcases Nat.lt_or_ge b (p + 1) with h | h
          · simp [path_of_le (show b + 1 ≤ p + 1 by omega)]
          · rw [path_succ h]
            exact (commute_gen_path (Or.inr h)).mul_left (ih (by omega))
      exact this n le_rfl
    have hg : ∀ a, a ≤ p → path (n + 1) a n =
        path (n + 1) (p + 1) n * gen (n + 1) p * path (n + 1) a p := fun a ha => by
      rw [← path_mul_path_of_le (show a ≤ p + 1 by omega) (show p + 1 ≤ n from hn), path_succ ha,
        mul_assoc]
    have hS : path (n + 1) 0 p * shift 1 (add_comm 1 n).le (path n i p * β * (path n j p)⁻¹) *
        (path (n + 1) 0 p)⁻¹ = (gen (n + 1) p)⁻¹ * ((path (n + 1) (p + 1) n)⁻¹ *
          widen (path n i p * β * (path n j p)⁻¹) * path (n + 1) (p + 1) n) * gen (n + 1) p := by
      rw [shift_eq_conj, hg 0 (Nat.zero_le p)]
      group
    rw [hS] at hZ
    show Equiv (p + 1) (TracedBraid.cup i' j' (TracedBraid.cap (p + 1) i j ⟨n, β⟩))
      (TracedBraid.cap (p + 1 + 1) i j (TracedBraid.cup (i' + 1) (j' + 1) ⟨n, β⟩))
    simp only [TracedBraid.cap, Nat.add_sub_cancel]
    rw [cup_eq (show i' ≤ n by omega) (show j' ≤ n by omega),
      cup_eq (show i' + 1 ≤ n by omega) (show j' + 1 ≤ n by omega)]
    refine (Equiv.mk_congr ?_).trans ((hZ.symm.mul (isOpen_path (a := i') (Nat.lt_succ_self p)).inv
      (isOpen_path (a := j') (Nat.lt_succ_self p))).trans (.mk_congr ?_))
    · rw [hg i' (by omega), hg j' (by omega)]
      group
    · have key : ∀ a c, a ≤ c → c ≤ p → path (n + 1) a (p + 1) * (path (n + 1) (c + 1) n)⁻¹ =
          (path (n + 1) c p)⁻¹ * gen (n + 1) p * path (n + 1) a p *
            (path (n + 1) (p + 1) n)⁻¹ := by
        intro a c hac hc
        have h := path_mul_path (n := n + 1) (a := a) (b := p + 1) (c := c) (d := p) hac le_rfl
          (by omega)
        rw [← path_mul_path_of_le (show c + 1 ≤ p + 1 by omega) (show p + 1 ≤ n from hn),
          mul_inv_rev, ← mul_assoc, eq_comm, mul_assoc _ (gen _ _), ← path_succ (hac.trans hc)]
        rw [eq_comm, mul_left_inj, mul_inv_eq_iff_eq_mul, mul_assoc, h, inv_mul_cancel_left]
      simp only [map_mul, map_inv, widen_path (show p < n ∨ p ≤ i from Or.inl hn),
        widen_path (show p < n ∨ p ≤ j from Or.inl hn)]
      calc _ = (path (n + 1) i' p)⁻¹ * gen (n + 1) p * (path (n + 1) (p + 1) n)⁻¹ *
            (path (n + 1) i p * widen β * (path (n + 1) j p)⁻¹) * path (n + 1) (p + 1) n *
              (gen (n + 1) p)⁻¹ * path (n + 1) j' p := by group
        _ = (path (n + 1) i' p)⁻¹ * gen (n + 1) p * (path (n + 1) i p *
            (path (n + 1) (p + 1) n)⁻¹) * widen β * (path (n + 1) j p *
              (path (n + 1) (p + 1) n)⁻¹)⁻¹ * (gen (n + 1) p)⁻¹ * path (n + 1) j' p := by
          rw [← (hU i).inv_left.eq, ← (hU j).inv_left.eq]; group
        _ = (path (n + 1) i (p + 1) * (path (n + 1) (i' + 1) n)⁻¹) * widen β *
            (path (n + 1) j (p + 1) * (path (n + 1) (j' + 1) n)⁻¹)⁻¹ := by
          rw [key i i' hi (by omega), key j j' hj (by omega)]; group
        _ = _ := by group
  above {p i i' j'} o hi hi' hj' n β hn := by
    show Equiv (p + 1) (TracedBraid.cup i' j' ⟨n, letter n i o * β⟩) _
    rw [cup_eq (by omega) (by omega), cup_eq (show i' ≤ n by omega) (show j' ≤ n by omega)]
    refine .mk_congr ?_
    rw [map_mul, widen_letter (by omega), ← mul_assoc,
      (Commute.inv_right (commute_letter_path (Or.inl hi) o)).symm.eq]
    simp only [mul_assoc]
  below {p j i' j'} o hj hi' hj' n β hn := by
    show Equiv (p + 1) (TracedBraid.cup i' j' ⟨n, β * letter n j o⟩) _
    rw [cup_eq (by omega) (by omega), cup_eq (show i' ≤ n by omega) (show j' ≤ n by omega)]
    refine .mk_congr ?_
    simp only [map_mul, widen_letter (show j + 1 < n by omega), mul_assoc,
      (commute_letter_path (n := n + 1) (a := j') (b := n) (Or.inl hj) o).eq]

theorem passes_cap : Passes 1 1 0 cap where
  isOp {p i j} hi hj := by simpa using isOp_cap (i := i) (j := j) (show 0 < p by omega)
  cup {p i j i' j'} hi hj hi' hj' n β hn := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have e : p + 1 + 0 - 1 = p := by omega
    rw [e]
    rw [cup_eq (show i ≤ m + 1 by omega) (show j ≤ m + 1 by omega)]
    refine (cap_succ_equiv (p := p) (by omega) (by omega) hn _).trans ?_
    refine .trans ?_ ((((cap_equiv (show i' + 1 ≤ p by omega) (show j' + 1 ≤ p by omega) hn β).cup
      (i := i) (j := j) (by omega) (by omega)).symm).mono (show p ≤ p - 1 + 1 by omega))
    rw [Nat.add_sub_cancel, cup_eq (show i ≤ m + 1 by omega) (show j ≤ m + 1 by omega)]
    refine .mk_congr ?_
    have key : ∀ a c, a ≤ c → c ≤ m → path (m + 1 + 1) (c + 1) (m + 1) *
        (path (m + 1 + 1) a (m + 1))⁻¹ =
          (path (m + 1 + 1) a (m + 1))⁻¹ * path (m + 1 + 1) c m := by
      intro a c hac hc
      have := path_mul_path_succ (n := m + 1) (N := m + 1 + 1) hac (by omega) (by omega)
      rw [Nat.add_sub_cancel] at this
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, this, mul_inv_cancel_right]
    simp only [map_mul, map_inv, widen_path (Or.inl (Nat.lt_succ_self m))]
    calc _ = path (m + 1 + 1) (i' + 1) (m + 1) * (path (m + 1 + 1) i (m + 1))⁻¹ * widen β *
          (path (m + 1 + 1) (j' + 1) (m + 1) * (path (m + 1 + 1) j (m + 1))⁻¹)⁻¹ := by group
      _ = _ := by rw [key i i' hi (by omega), key j j' hj (by omega)]; group
  cap {p i j i' j'} hi hj hi' hj' n β hn := by
    obtain ⟨p, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
    show Equiv p ⟨n, path n i' p * (path n i (p + 1) * β * (path n j (p + 1))⁻¹) *
        (path n j' p)⁻¹⟩ ⟨n, path n i p * (path n (i' + 1) (p + 1) * β *
        (path n (j' + 1) (p + 1))⁻¹) * (path n j p)⁻¹⟩
    refine .trans (.mk_congr (γ := gen n p * (path n i p * (path n (i' + 1) (p + 1) * β *
      (path n (j' + 1) (p + 1))⁻¹) * (path n j p)⁻¹) * (gen n p)⁻¹) ?_) (equiv_conj p le_rfl _)
    have key : ∀ a c, a ≤ c → c ≤ p →
        gen n p * path n a p * path n (c + 1) (p + 1) = path n c p * path n a (p + 1) := by
      intro a c hac hc
      rw [← path_succ (hac.trans hc)]
      exact path_mul_path hac le_rfl (by omega)
    calc _ = path n i' p * path n i (p + 1) * β * (path n j' p * path n j (p + 1))⁻¹ := by group
      _ = _ := by rw [← key i i' hi (by omega), ← key j j' hj (by omega)]; group
  above {p i i' j'} o hi hi' hj' n β hn := by
    refine .mk_congr (?_ : path n i' (p - 1) * (letter n i o * β) * (path n j' (p - 1))⁻¹ =
      letter n i o * (path n i' (p - 1) * β * (path n j' (p - 1))⁻¹))
    rw [← mul_assoc, ← (commute_letter_path (Or.inl hi) o).eq]
    simp only [mul_assoc]
  below {p j i' j'} o hj hi' hj' n β hn := by
    refine .mk_congr (?_ : path n i' (p - 1) * (β * letter n j o) * (path n j' (p - 1))⁻¹ =
      path n i' (p - 1) * β * (path n j' (p - 1))⁻¹ * letter n j o)
    simp only [mul_assoc, (commute_letter_path (Or.inl hj) o).inv_right.eq]

theorem passes_above (o : Bool) : Passes 2 0 2 fun _ i _ => above i o where
  isOp {p i j} hi hj := by simpa using isOp_above (show i + 1 < p by omega) o
  cup {p i j i' j'} hi hj hi' hj' n β hn := by
    show Equiv _ _ (TracedBraid.cup i j ⟨n, letter n i' o * β⟩)
    rw [cup_eq (by omega) (by omega), cup_eq (show i ≤ n by omega) (show j ≤ n by omega)]
    refine .mk_congr ?_
    rw [map_mul, widen_letter (by omega), ← mul_assoc, ← mul_assoc,
      letter_mul_path_inv hi (by omega) (Nat.lt_succ_self n)]
    simp only [mul_assoc]
  cap {p i j i' j'} hi hj hi' hj' n β hn := by
    rw [show p + 2 - 2 = p by omega, show p - 1 + 2 - 2 = p - 1 by omega]
    refine .mk_congr (?_ : letter n i' o * (path n i (p - 1) * β * (path n j (p - 1))⁻¹) =
      path n i (p - 1) * (letter n (i' + 1) o * β) * (path n j (p - 1))⁻¹)
    rw [← mul_assoc (path n i (p - 1)), path_mul_letter hi (by omega) (by omega)]
    simp only [mul_assoc]
  above {p i i' j'} o' hi hi' hj' n β hn := by
    have h : Commute (letter n i' o) (letter n i o') := by
      cases o
      exacts [(commute_gen_letter (Or.inr hi) o').inv_left, commute_gen_letter (Or.inr hi) o']
    refine .mk_congr (?_ : letter n i' o * (letter n i o' * β) =
      letter n i o' * (letter n i' o * β))
    rw [← mul_assoc, h.eq, mul_assoc]
  below {p j i' j'} o' hj hi' hj' n β hn := by
    exact .mk_congr (mul_assoc _ _ _).symm

theorem passes_below (o : Bool) : Passes 0 2 0 fun _ _ j => below j o where
  isOp {p i j} hi hj := by simpa using isOp_below (show j + 1 < p by omega) o
  cup {p i j i' j'} hi hj hi' hj' n β hn := by
    show Equiv _ _ (TracedBraid.cup i j ⟨n, β * letter n j' o⟩)
    rw [cup_eq (by omega) (by omega), cup_eq (show i ≤ n by omega) (show j ≤ n by omega)]
    refine .mk_congr (?_ : (path (n + 1) i n)⁻¹ * widen β * path (n + 1) j n *
      letter (n + 1) (j' + 1) o = (path (n + 1) i n)⁻¹ * widen (β * letter n j' o) *
        path (n + 1) j n)
    rw [map_mul, widen_letter (by omega), mul_assoc,
      path_mul_letter hj (by omega) (Nat.lt_succ_self n)]
    simp only [mul_assoc]
  cap {p i j i' j'} hi hj hi' hj' n β hn := by
    rw [add_zero, Nat.sub_zero]
    refine .mk_congr (?_ : path n i (p - 1) * β * (path n j (p - 1))⁻¹ * letter n j' o =
      path n i (p - 1) * (β * letter n (j' + 1) o) * (path n j (p - 1))⁻¹)
    rw [mul_assoc (path n i (p - 1) * β), ← letter_mul_path_inv hj (by omega) (by omega)]
    simp only [mul_assoc]
  above {p i i' j'} o' hi hi' hj' n β hn := by
    exact .mk_congr (mul_assoc _ _ _)
  below {p j i' j'} o' hj hi' hj' n β hn := by
    have h : Commute (letter n j' o) (letter n j o') := by
      cases o
      exacts [(commute_gen_letter (Or.inr hj) o').inv_left, commute_gen_letter (Or.inr hj) o']
    refine .mk_congr (?_ : β * letter n j o' * letter n j' o = β * letter n j' o * letter n j o')
    rw [mul_assoc, mul_assoc, h.eq]

theorem passes_id (a b : ℕ) : Passes a b a fun _ _ _ x => x where
  isOp := by intros; simpa using isOp_id
  cup := by intros; intro n β hn; exact .refl _
  cap := by intros; intro n β hn; simpa using Equiv.refl _
  above := by intros; intro n β hn; exact .refl _
  below := by intros; intro n β hn; exact .refl _

/-- A minimum, a crossing of downward strands and a maximum, which turn a crossing. -/
def turned (u v : ℕ) (o : Bool) (p i j : ℕ) : (Σ n, BraidGroup n) → Σ n, BraidGroup n :=
  cap (p + 1) (i + v) (j + v) ∘ above i o ∘ cup (i + u) (j + u)

theorem isOp_turned {u v : ℕ} (hu : u ≤ 1) (hi : i < p) (hj : j < p) (o : Bool) :
    IsOp p p (turned u v o p i j) :=
  (isOp_cap (p := p + 1) (Nat.succ_pos p)).comp
    ((isOp_above (show i + 1 < p + 1 by omega) o).comp (isOp_cup (by omega) (by omega)))

theorem passes_turned {u v : ℕ} (h : u + v = 1) (o : Bool) : Passes 1 1 1 (turned u v o) where
  isOp {p i j} hi hj := by simpa using isOp_turned (v := v) (show u ≤ 1 by omega) hi hj o
  cup {p i j i' j'} hi hj hi' hj' := by
    rw [show p + 1 + 1 - 1 = p + 1 by omega, turned, show i' + 1 + u = i' + u + 1 by omega,
      show j' + 1 + u = j' + u + 1 by omega, show i' + 1 + v = i' + v + 1 by omega,
      show j' + 1 + v = j' + v + 1 by omega]
    exact ((passes_cup.cup (p := p) (i' := i' + u) (j' := j' + u) (show i ≤ i' + u by omega)
      (show j ≤ j' + u by omega) (by omega) (by omega)).right
        ((passes_above o).cup (p := p + 1) (i' := i') (j' := j) hi le_rfl
          (by omega) (by omega))
        (isOp_above (by omega) o) (isOp_cup (by omega) (by omega))).right
      (passes_cap.cup (p := p + 1) (i' := i' + v) (j' := j' + v) (show i ≤ i' + v by omega)
        (show j ≤ j' + v by omega) (by omega) (by omega))
      (by simpa using isOp_cap (p := p + 2) (i := i' + v + 1) (j := j' + v + 1) (by omega))
      ((isOp_above (by omega) o).comp (isOp_cup (by omega) (by omega)))
  cap {p i j i' j'} hi hj hi' hj' := by
    obtain ⟨p, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    rw [show p + 1 - 1 = p by omega, show p + 1 + 1 - 1 = p + 1 by omega,
      show p + 1 - 1 = p by omega, turned, turned]
    have h₁ := passes_cup.cap (p := p + 1) (i' := i' + u) (j' := j' + u) (show i ≤ i' + u by omega)
      (show j ≤ j' + u by omega) (by omega) (by omega)
    have h₂ := (passes_above o).cap (p := p + 2) (i := i) (j := j) (i' := i') (j' := j) hi le_rfl
      (by omega) (by omega)
    have h₃ := passes_cap.cap (p := p + 2) (i' := i' + v) (j' := j' + v) (show i ≤ i' + v by omega)
      (show j ≤ j' + v by omega) (by omega) (by omega)
    simp only [show i' + 1 + u = i' + u + 1 by omega, show j' + 1 + u = j' + u + 1 by omega,
      show i' + 1 + v = i' + v + 1 by omega, show j' + 1 + v = j' + v + 1 by omega]
    simp only [Nat.add_sub_cancel, add_zero, Nat.sub_zero] at h₁ h₂ h₃
    exact (h₁.right h₂ (isOp_above (by omega) o) (isOp_cup (by omega) (by omega))).right h₃
      (isOp_cap (by omega)) ((isOp_above (by omega) o).comp (isOp_cup (by omega) (by omega)))
  above {p i i' j'} o' hi hi' hj' := by
    rw [show p + 1 - 1 = p by omega]
    have h₁ := passes_cup.above (p := p) (i' := i' + u) (j' := j' + u) o'
      (show i + 2 ≤ i' + u by omega) (by omega) (by omega)
    have h₂ := (passes_above o).above (p := p + 1) (i := i) (i' := i') (j' := j') o' hi (by omega)
      (by omega)
    have h₃ := passes_cap.above (p := p + 1) (i' := i' + v) (j' := j' + v) o'
      (show i + 2 ≤ i' + v by omega) (by omega) (by omega)
    simp only [Nat.add_sub_cancel, add_zero, Nat.sub_zero] at h₁ h₂ h₃
    exact (h₁.right h₂ (isOp_above (by omega) o) (isOp_cup (by omega) (by omega))).right h₃
      (isOp_cap (by omega)) ((isOp_above (by omega) o).comp (isOp_cup (by omega) (by omega)))
  below {p j i' j'} o' hj hi' hj' := by
    rw [show p + 1 - 1 = p by omega]
    have h₁ := passes_cup.below (p := p) (i' := i' + u) (j' := j' + u) o'
      (show j + 2 ≤ j' + u by omega) (by omega) (by omega)
    have h₂ := (passes_above o).below (p := p + 1) (j := j) (i' := i') (j' := j') o' hj (by omega)
      (by omega)
    have h₃ := passes_cap.below (p := p + 1) (i' := i' + v) (j' := j' + v) o'
      (show j + 2 ≤ j' + v by omega) (by omega) (by omega)
    simp only [Nat.add_sub_cancel, add_zero, Nat.sub_zero] at h₁ h₂ h₃
    exact (h₁.right h₂ (isOp_above (by omega) o) (isOp_cup (by omega) (by omega))).right h₃
      (isOp_cap (by omega)) ((isOp_above (by omega) o).comp (isOp_cup (by omega) (by omega)))

/-- What passes minima, maxima and crossings passes a turned crossing. -/
theorem Passes.turned {a b c : ℕ} {F : ℕ → ℕ → ℕ → (Σ n, BraidGroup n) → Σ n, BraidGroup n}
    (hF : Passes a b c F) {u v : ℕ} (h : u + v = 1) (o : Bool) (hi : i < i') (hj : j < j')
    (hi' : i' + a ≤ p) (hj' : j' + b ≤ p) :
    Swaps p (p + c - a) (turned u v o p i j) (F p i' j') (F p i' j')
      (turned u v o (p + c - a) i j) := by
  have h₁ := hF.cup (p := p) (show i + u ≤ i' by omega) (show j + u ≤ j' by omega) hi' hj'
  have h₂ := hF.above (p := p + 1) (i' := i' + 1) (j' := j' + 1) o (show i + 2 ≤ i' + 1 by omega)
    (by omega) (by omega)
  have h₃ := hF.cap (p := p + 1) (show i + v ≤ i' by omega) (show j + v ≤ j' by omega)
    (by omega) (by omega)
  rw [Nat.add_sub_cancel, show p + 1 + c - a = p + c - a + 1 by omega] at h₃
  rw [show p + 1 + c - a = p + c - a + 1 by omega] at h₁ h₂
  exact (h₁.left h₂ (isOp_cup (by omega) (by omega)) (isOp_above (by omega) o)).left h₃
    ((isOp_above (by omega) o).comp (isOp_cup (by omega) (by omega)))
    (by simpa using isOp_cap (p := p + c - a + 1) (i := i + v) (j := j + v) (Nat.succ_pos _))

/-- The number of downward ends at an end with the given direction. -/
def downCount (a : Bool) : ℕ := cond a 0 1

/-- The number of upward ends at an end with the given direction. -/
def upCount (a : Bool) : ℕ := cond a 1 0

theorem passes_crossing (a b o : Bool) :
    Passes (downCount a + downCount b) (upCount a + upCount b) (downCount a + downCount b)
      fun p i j => crossing p i j a b o := by
  cases a <;> cases b <;> cases o
  exacts [passes_above false, passes_above true, passes_id 1 1,
    passes_turned (u := 0) (v := 1) rfl false, passes_turned (u := 1) (v := 0) rfl true,
    passes_id 1 1, passes_below false, passes_below true]

/-- What passes minima, maxima and crossings passes each crossing. -/
theorem Passes.crossing {a b c : ℕ} {F : ℕ → ℕ → ℕ → (Σ n, BraidGroup n) → Σ n, BraidGroup n}
    (hF : Passes a b c F) (x y o : Bool) (hi : i + (downCount x + downCount y) ≤ i')
    (hj : j + (upCount x + upCount y) ≤ j') (hi' : i' + a ≤ p) (hj' : j' + b ≤ p) :
    Swaps p (p + c - a) (crossing p i j x y o) (F p i' j') (F p i' j')
      (crossing (p + c - a) i j x y o) := by
  cases x <;> cases y <;> cases o
  exacts [hF.above false hi hi' hj', hF.above true hi hi' hj',
    fun _ _ _ => Equiv.refl _, hF.turned (u := 0) (v := 1) rfl false hi hj hi' hj',
    hF.turned (u := 1) (v := 0) rfl true hi hj hi' hj', fun _ _ _ => Equiv.refl _,
    hF.below false hj hi' hj', hF.below true hj hi' hj']

end Canon.TracedBraid
