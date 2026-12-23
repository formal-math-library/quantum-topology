/-
Tracking the curves of two normal systems whose numbers of points differ by a twist.
-/
import Canon.Lemmas.Surface.VertexSlide.TwistChainInsertion

/-!
# Tracking a twist around a loop edge

Let the side `a` of the face `h` of a triangulated surface be a loop at a vertex, with the
corners `q, σ q, …, σ^(m-1) q` between its two ends, as in `Surface.IsTwistRun`, and let two
cut normal curve systems have corner numbers `x` and `Surface.twistNumbers σ x q m h a`: the
second system is the first with its strands across the loop twisted once around the closed curve
which runs along the loop.

The curves of the two systems correspond one to one.  The curve of the second system which
belongs to a curve of the first has, run forwards or backwards, a cut structure with the pieces
of the first curve, in their order, and one turn around the closed curve, `m + 1` more pieces,
at every passage of the first curve across the loop: after a piece which starts on the loop,
and before a piece which ends on it.

## Main statements

* `Surface.IdealTriangulation.IsNormalSystem.exists_equiv_isCutStructure_of_twistNumbers`: the
  correspondence of the curves, with the cut structures of the twisted curves.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

open IdealRealization

variable {F E : Type*}

/-- In a triangle with no arc around the vertex `k`, the arc which starts on the side `k` ends
on the side `k + 1`. -/
theorem IsForcedPair.eq_add_one_of_zero {x : Fin 3 → ℕ} {k l : Fin 3} {r r' : ℕ}
    (hF : IsForcedPair (fun k => x k + x (k + 1)) k r l r') (h0 : x k = 0) : l = k + 1 := by
  rcases hF with ⟨e, -, -⟩ | ⟨-, -, h3⟩
  · exact e
  · simp only [add_one_add_one, add_two_add_one] at h3
    omega

/-- In a triangle with no arc around the vertex `a`, an arc ends on the side `a` exactly when it
starts on the side `a + 1`, at one of the first `x (a + 1)` points. -/
theorem IsForcedPair.eq_iff_of_zero {x : Fin 3 → ℕ} {a k l : Fin 3} {r r' : ℕ}
    (hF : IsForcedPair (fun k => x k + x (k + 1)) k r l r') (h0 : x a = 0)
    (hr : r < x k + x (k + 1)) : l = a ↔ k = a + 1 ∧ r < x (a + 1) := by
  rcases eq_or_eq_add_one_or_eq_add_two a k with rfl | rfl | rfl
  · have h1 := hF.eq_add_one_of_zero h0
    rw [h1]
    exact ⟨fun e => absurd e.symm (ne_add_one_fin_three k),
      fun e => absurd e.1 (ne_add_one_fin_three k)⟩
  · rcases hF with ⟨e, -, h3⟩ | ⟨e, -, h3⟩
    · simp only [add_one_add_one, add_one_add_two, add_two_add_one] at e h3
      rw [e]
      exact ⟨fun e' => absurd e'.symm (ne_add_two_fin_three a), fun e' => by omega⟩
    · simp only [add_one_add_one, add_one_add_two, add_two_add_one] at e h3
      exact ⟨fun _ => ⟨rfl, by omega⟩, fun _ => e⟩
  · rcases hF with ⟨e, -, h3⟩ | ⟨e, -, h3⟩
    · simp only [add_one_add_one, add_two_add_one, add_two_add_two] at e h3 hr
      omega
    · simp only [add_two_add_two] at e
      rw [e]
      exact ⟨fun e' => absurd e' (ne_add_one_fin_three a).symm,
        fun e' => absurd e'.1 (add_one_ne_add_two_fin_three a).symm⟩

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {lam : IdealTriangulation S F E}

/-- The side through which a piece of a cut closed curve leaves its face is the partner of the
side through which the next piece enters its face. -/
theorem IsCutStructure.eq_partner_succ {δ : ℝ → S} {M : ℕ} {t : ℤ → ℝ} {f : ℤ → F}
    {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ} (h : lam.IsCutStructure δ M t f a b y) (j : ℤ) :
    (f j, b j) = partner lam.side (f (j + 1)) (a (j + 1)) :=
  eq_partner lam.sideLeTwo (h.side_ne j) (h.side_eq j)

variable [ChartedSpace (EuclideanHalfSpace 2) S] {n n' : ℕ} {γ : Fin n → ℝ → S}
  {γ' : Fin n' → ℝ → S}
  {K : Fin n → ℕ} {T : Fin n → ℤ → ℝ} {G : Fin n → ℤ → F} {A B : Fin n → ℤ → Fin 3}
  {Y : Fin n → ℤ → ℝ → Fin 3 → ℝ}
  {K' : Fin n' → ℕ} {T' : Fin n' → ℤ → ℝ} {G' : Fin n' → ℤ → F} {A' B' : Fin n' → ℤ → Fin 3}
  {Y' : Fin n' → ℤ → ℝ → Fin 3 → ℝ}

/-- **Tracking a twist around a loop edge.**  Let `γ` and `γ'` be cut normal curve systems on a
triangulated surface without boundary sides, with corner numbers `x` and the corner numbers of
`x` twisted around the loop `a` of the face `h`, with `m ≥ 1` corners between the ends of the
loop.  Then the curves of the two systems correspond one to one, and the curve of `γ'` which
belongs to `γ i` has, run forwards or backwards, a cut structure of the following kind.  The
piece `κ` of `γ i` is its piece `J κ`: the same face, the same sides.  After a piece of `γ i`
which enters `h` through the loop come `m + 1` more pieces, around the corners
`σ^(m-1) q, …, q` and around the third corner of `h`; before a piece of `γ i` which leaves `h`
through the loop come `m + 1` more pieces, around the third corner of `h` and around the
corners `q, …, σ^(m-1) q`; there are no other pieces. -/
theorem IsNormalSystem.exists_equiv_isCutStructure_of_twistNumbers
    (hb : ∀ f k, ¬ IsBoundarySide lam.side f k) (hn : lam.IsNormalSystem γ)
    (hn' : lam.IsNormalSystem γ')
    (hcs : ∀ i, lam.IsCutStructure (γ i) (K i) (T i) (G i) (A i) (B i) (Y i))
    (hcs' : ∀ i, lam.IsCutStructure (γ' i) (K' i) (T' i) (G' i) (A' i) (B' i) (Y' i))
    {x : F → Fin 3 → ℕ} {q : F × Fin 3} {m : ℕ} {h : F} {a : Fin 3}
    (hx : ∀ g k, (lam.sideParams (⋃ i, range (γ i)) g k).ncard = x g k + x g (k + 1))
    (hrun : IsTwistRun (cornerPerm lam.sideLeTwo hb) x q m h a) (hm : 0 < m)
    (hx' : ∀ g k, (lam.sideParams (⋃ i, range (γ' i)) g k).ncard =
      twistNumbers (cornerPerm lam.sideLeTwo hb) x q m h a g k +
        twistNumbers (cornerPerm lam.sideLeTwo hb) x q m h a g (k + 1)) :
    ∃ τ : Fin n ≃ Fin n', ∀ i, ∃ (ε : ℝ) (t' : ℤ → ℝ) (f' : ℤ → F) (a' b' : ℤ → Fin 3)
      (y' : ℤ → ℝ → Fin 3 → ℝ) (J : ℤ → ℤ), (ε = 1 ∨ ε = -1) ∧
      lam.IsCutStructure (fun s => γ' (τ i) (ε * s)) (K' (τ i)) t' f' a' b' y' ∧ StrictMono J ∧
      (∀ κ, J (κ + K i) = J κ + K' (τ i)) ∧
      (∀ κ, f' (J κ) = G i κ ∧ a' (J κ) = A i κ ∧ b' (J κ) = B i κ) ∧
      (∀ κ, ¬ (G i κ = h ∧ A i κ = a) → ¬ (G i (κ + 1) = h ∧ B i (κ + 1) = a) →
        J (κ + 1) = J κ + 1) ∧
      (∀ κ, G i κ = h → A i κ = a → J (κ + 1) = J κ + 1 + (m + 1) ∧
        (∀ l : ℕ, l < m →
          f' (J κ + 1 + l) = ((cornerPerm lam.sideLeTwo hb ^ (m - 1 - l)) q).1 ∧
          a' (J κ + 1 + l) = ((cornerPerm lam.sideLeTwo hb ^ (m - 1 - l)) q).2 + 2 ∧
          b' (J κ + 1 + l) = ((cornerPerm lam.sideLeTwo hb ^ (m - 1 - l)) q).2) ∧
        f' (J κ + 1 + m) = h ∧ a' (J κ + 1 + m) = a + 2 ∧ b' (J κ + 1 + m) = a + 1) ∧
      ∀ κ, G i (κ + 1) = h → B i (κ + 1) = a → J (κ + 1) = J κ + 1 + (m + 1) ∧
        f' (J κ + 1) = h ∧ a' (J κ + 1) = a + 1 ∧ b' (J κ + 1) = a + 2 ∧
        ∀ l : ℕ, l < m →
          f' (J κ + 2 + l) = ((cornerPerm lam.sideLeTwo hb ^ l) q).1 ∧
          a' (J κ + 2 + l) = ((cornerPerm lam.sideLeTwo hb ^ l) q).2 ∧
          b' (J κ + 2 + l) = ((cornerPerm lam.sideLeTwo hb ^ l) q).2 + 2 := by
  classical
  have hNx : (fun g k => (lam.sideParams (⋃ i, range (γ i)) g k).ncard) =
      fun g k => x g k + x g (k + 1) := funext fun g => funext fun k => hx g k
  have hNx' : (fun g k => (lam.sideParams (⋃ i, range (γ' i)) g k).ncard) =
      fun g k => twistNumbers (cornerPerm lam.sideLeTwo hb) x q m h a g k +
        twistNumbers (cornerPerm lam.sideLeTwo hb) x q m h a g (k + 1) :=
    funext fun g => funext fun k => hx' g k
  have hI := hrun.isChainInsertion lam.sideLeTwo hb (add_eq_partner_of_ncard_eq hb hx)
  rw [← hNx, ← hNx'] at hI
  obtain ⟨τ, hτ⟩ := hn.exists_equiv_chain_partner hb hn' hcs hcs' hI
  refine ⟨τ, fun i => ?_⟩
  obtain ⟨ε, t', f', a', b', y', J', hε, h', hJM, hJ⟩ := hτ i
  have hc := hn.isCutCurveOf hcs i
  -- the pieces of the first curve in the face of the loop
  have hv : ∀ κ, (lam.cutState (⋃ i, range (γ i)) (T i) (G i) (A i) (Y i) κ).2.2 <
      x (G i κ) (A i κ) + x (G i κ) (A i κ + 1) := fun κ => by
    have h1 := hc.cutState_lt κ
    rw [hx] at h1
    exact h1
  have hF : ∀ κ, ∃ r', IsForcedPair (fun k => x (G i κ) k + x (G i κ) (k + 1)) (A i κ)
      (lam.cutState (⋃ i, range (γ i)) (T i) (G i) (A i) (Y i) κ).2.2 (B i κ) r' := fun κ => by
    have h1 := hc.forced κ
    simp only [hx] at h1
    exact ⟨_, h1⟩
  have hfp : ∀ κ, G i κ = h → A i κ = a → B i κ = a + 1 := fun κ hG hA => by
    obtain ⟨r', h1⟩ := hF κ
    rw [hG, hA] at h1
    exact h1.eq_add_one_of_zero hrun.zero
  have hbp : ∀ κ, G i κ = h → (B i κ = a ↔ A i κ = a + 1 ∧
      (lam.cutState (⋃ i, range (γ i)) (T i) (G i) (A i) (Y i) κ).2.2 < x h (a + 1)) :=
    fun κ hG => by
    obtain ⟨r', h1⟩ := hF κ
    have h2 := hv κ
    rw [hG] at h1 h2
    exact h1.eq_iff_of_zero hrun.zero h2
  have hO : ∀ κ, (G i κ, B i κ) = partner lam.side (G i (κ + 1)) (A i (κ + 1)) :=
    fun κ => (hcs i).eq_partner_succ κ
  have hN : ∀ j, (f' j, b' j) = partner lam.side (f' (j + 1)) (a' (j + 1)) :=
    fun j => h'.cut.eq_partner_succ j
  -- the numbers of pieces of the chains
  have hlen2 : ∀ κ, (G i κ = h ∧ A i κ = a) ∨ (G i κ = h ∧ B i κ = a) →
      twistLength x m h a (lam.cutState (⋃ i, range (γ i)) (T i) (G i) (A i) (Y i) κ) = m + 2 := by
    rintro κ (⟨hG, hA⟩ | ⟨hG, hB⟩)
    · exact if_pos (Or.inl (Prod.ext hG hA))
    · obtain ⟨hA, hr⟩ := (hbp κ hG).1 hB
      exact if_pos (Or.inr ⟨Prod.ext hG hA, hr⟩)
  have hlen1 : ∀ κ, ¬ (G i κ = h ∧ A i κ = a) → ¬ (G i κ = h ∧ B i κ = a) →
      twistLength x m h a (lam.cutState (⋃ i, range (γ i)) (T i) (G i) (A i) (Y i) κ) = 1 :=
    fun κ h1 h2 => twistLength_of_ne (fun e => h1 ⟨(Prod.mk.inj e).1, (Prod.mk.inj e).2⟩)
      fun e => not_lt.1 fun hr =>
        h2 ⟨(Prod.mk.inj e).1, (hbp κ (Prod.mk.inj e).1).2 ⟨(Prod.mk.inj e).2, hr⟩⟩
  have hstep2 : ∀ κ, (G i κ = h ∧ A i κ = a) ∨ (G i κ = h ∧ B i κ = a) →
      J' (κ + 1) = J' κ + (m + 2) := fun κ h1 => by
    rw [(hJ κ).1, hlen2 κ h1]
    push_cast
    ring
  have hstep1 : ∀ κ, ¬ (G i κ = h ∧ A i κ = a) → ¬ (G i κ = h ∧ B i κ = a) →
      J' (κ + 1) = J' κ + 1 := fun κ h1 h2 => by
    rw [(hJ κ).1, hlen1 κ h1 h2]
    push_cast
    ring
  -- the faces and the sides of the pieces of the second curve
  have he0 : ∀ κ, f' (J' κ) = G i κ ∧ a' (J' κ) = A i κ := fun κ => by
    have h1 := (hJ κ).2 0 (twistLength_pos _)
    rw [Nat.cast_zero, add_zero, twistChain_zero] at h1
    exact ⟨congrArg Prod.fst h1, congrArg (fun P : F × Fin 3 × ℕ => P.2.1) h1⟩
  have hefp : ∀ κ, G i κ = h → A i κ = a → ∀ l : ℕ, l ≤ m →
      f' (J' κ + 1 + l) = (partner lam.side ((cornerPerm lam.sideLeTwo hb ^ (m - l)) q).1
        ((cornerPerm lam.sideLeTwo hb ^ (m - l)) q).2).1 ∧
      a' (J' κ + 1 + l) = (partner lam.side ((cornerPerm lam.sideLeTwo hb ^ (m - l)) q).1
        ((cornerPerm lam.sideLeTwo hb ^ (m - l)) q).2).2 := fun κ hG hA l hl => by
    have h1 := (hJ κ).2 (l + 1) (by rw [hlen2 κ (Or.inl ⟨hG, hA⟩)]; omega)
    obtain ⟨r, e⟩ : ∃ r, lam.cutState (⋃ i, range (γ i)) (T i) (G i) (A i) (Y i) κ = (h, a, r) :=
      ⟨_, Prod.ext hG (Prod.ext hA rfl)⟩
    rw [e, twistChain_left_succ] at h1
    have e2 : J' κ + 1 + (l : ℤ) = J' κ + ((l + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [e2]
    exact ⟨congrArg Prod.fst h1, congrArg (fun P : F × Fin 3 × ℕ => P.2.1) h1⟩
  have hebp : ∀ κ, G i κ = h → B i κ = a → ∀ l : ℕ, l ≤ m →
      f' (J' κ + 1 + l) = ((cornerPerm lam.sideLeTwo hb ^ l) q).1 ∧
      a' (J' κ + 1 + l) = ((cornerPerm lam.sideLeTwo hb ^ l) q).2 := fun κ hG hB l hl => by
    obtain ⟨hA, hr⟩ := (hbp κ hG).1 hB
    have h1 := (hJ κ).2 (l + 1) (by rw [hlen2 κ (Or.inr ⟨hG, hB⟩)]; omega)
    obtain ⟨r, e⟩ :
        ∃ r, lam.cutState (⋃ i, range (γ i)) (T i) (G i) (A i) (Y i) κ = (h, a + 1, r) :=
      ⟨_, Prod.ext hG (Prod.ext hA rfl)⟩
    rw [e, twistChain_right_succ] at h1
    have e2 : J' κ + 1 + (l : ℤ) = J' κ + ((l + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [e2]
    exact ⟨congrArg Prod.fst h1, congrArg (fun P : F × Fin 3 × ℕ => P.2.1) h1⟩
  -- the corners of the run
  have hp0 : partner lam.side q.1 q.2 = (h, a + 2) := by
    have h1 := partner_cornerPerm lam.sideLeTwo hb (h, a)
    rwa [hrun.apply_left] at h1
  have hpS : ∀ k, partner lam.side ((cornerPerm lam.sideLeTwo hb ^ (k + 1)) q).1
      ((cornerPerm lam.sideLeTwo hb ^ (k + 1)) q).2 =
        (((cornerPerm lam.sideLeTwo hb ^ k) q).1, ((cornerPerm lam.sideLeTwo hb ^ k) q).2 + 2) :=
    fun k => by
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact partner_cornerPerm lam.sideLeTwo hb _
  have hface : ∀ k < m, ((cornerPerm lam.sideLeTwo hb ^ k) q).1 ≠ h := fun k hk e => by
    rcases eq_or_eq_add_one_or_eq_add_two a ((cornerPerm lam.sideLeTwo hb ^ k) q).2 with
      e2 | e2 | e2
    · exact hrun.pow_ne_left hk.le (Prod.ext e e2)
    · exact hrun.pow_ne_right hk (Prod.ext e e2)
    · exact hrun.apex k hk.le (Prod.ext e e2)
  -- the side through which the last piece of a chain leaves its face
  have hbJ : ∀ κ, b' (J' (κ + 1) - 1) = B i κ := fun κ => by
    have h1 := hN (J' (κ + 1) - 1)
    rw [sub_add_cancel, (he0 (κ + 1)).1, (he0 (κ + 1)).2, ← hO κ] at h1
    exact (Prod.mk.inj h1).2
  -- the piece after a piece which starts on the loop is not in the face of the loop
  have hnext : ∀ κ, G i κ = h → A i κ = a → G i (κ + 1) ≠ h := fun κ hG hA e => by
    have h1 := hO κ
    rw [hG, hfp κ hG hA] at h1
    have h2 := partner_partner lam.sideLeTwo hb (G i (κ + 1)) (A i (κ + 1))
    rw [← h1] at h2
    have h3 := hpS (m - 1)
    rw [Nat.sub_add_cancel hm, hrun.pow] at h3
    have h4 : ((cornerPerm lam.sideLeTwo hb ^ (m - 1)) q).1 = G i (κ + 1) :=
      (Prod.mk.inj (h3.symm.trans h2)).1
    exact hface (m - 1) (by omega) (h4.trans e)
  -- the index map
  obtain ⟨J, hJdef⟩ : ∃ J : ℤ → ℤ, ∀ κ, J κ = J' κ +
      if G i κ = h ∧ B i κ = a then (m : ℤ) + 1 else 0 := ⟨_, fun _ => rfl⟩
  have hJbp : ∀ κ, G i κ = h → B i κ = a → J κ = J' κ + (m + 1) := fun κ hG hB => by
    rw [hJdef, if_pos ⟨hG, hB⟩]
  have hJn : ∀ κ, ¬ (G i κ = h ∧ B i κ = a) → J κ = J' κ := fun κ h1 => by
    rw [hJdef, if_neg h1, add_zero]
  have hGper : ∀ κ, G i (κ + K i) = G i κ := fun κ => by
    have h1 := (hcs i).f_add_mul κ 1
    rwa [one_mul] at h1
  have hBper : ∀ κ, B i (κ + K i) = B i κ := fun κ => by
    have h1 := (hcs i).b_add_mul κ 1
    rwa [one_mul] at h1
  refine ⟨ε, t', f', a', b', y', J, hε, h'.cut, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the index map is strictly increasing
    refine strictMono_int_of_lt_succ fun κ => ?_
    have h0 := twistLength_pos (x := x) (m := m) (h := h) (a := a)
      (lam.cutState (⋃ i, range (γ i)) (T i) (G i) (A i) (Y i) κ)
    rw [hJdef κ, hJdef (κ + 1), (hJ κ).1]
    by_cases h1 : G i κ = h ∧ B i κ = a
    · rw [if_pos h1, hlen2 κ (Or.inr h1)]
      split_ifs <;> push_cast <;> omega
    · rw [if_neg h1]
      split_ifs <;> omega
  · -- its period
    intro κ
    rw [hJdef, hJdef, hJM, hGper, hBper]
    ring
  · -- the pieces of the first curve
    intro κ
    by_cases h1 : G i κ = h ∧ B i κ = a
    · obtain ⟨hG, hB⟩ := h1
      obtain ⟨hA, hr⟩ := (hbp κ hG).1 hB
      have h2 := hebp κ hG hB m le_rfl
      rw [hrun.pow] at h2
      have e : J κ = J' κ + 1 + m := by
        rw [hJbp κ hG hB]
        ring
      have e' : J κ = J' (κ + 1) - 1 := by
        rw [hJbp κ hG hB, hstep2 κ (Or.inr ⟨hG, hB⟩)]
        ring
      refine ⟨?_, ?_, ?_⟩
      · rw [e, hG]
        exact h2.1
      · rw [e, hA]
        exact h2.2
      · rw [e']
        exact hbJ κ
    · rw [hJn κ h1]
      refine ⟨(he0 κ).1, (he0 κ).2, ?_⟩
      by_cases h2 : G i κ = h ∧ A i κ = a
      · obtain ⟨hG, hA⟩ := h2
        have h3 := hefp κ hG hA 0 (Nat.zero_le _)
        rw [Nat.cast_zero, add_zero, Nat.sub_zero, hrun.pow] at h3
        have h4 := hN (J' κ)
        rw [h3.1, h3.2, partner_partner lam.sideLeTwo hb] at h4
        rw [hfp κ hG hA]
        exact (Prod.mk.inj h4).2
      · have e' : J' κ = J' (κ + 1) - 1 := by
          rw [hstep1 κ h2 h1]
          ring
        rw [e']
        exact hbJ κ
  · -- no passage
    intro κ h1 h2
    rw [hJn (κ + 1) h2]
    by_cases h3 : G i κ = h ∧ B i κ = a
    · rw [hJbp κ h3.1 h3.2, hstep2 κ (Or.inr h3)]
      ring
    · rw [hJn κ h3, hstep1 κ h1 h3]
  · -- a piece which starts on the loop
    intro κ hG hA
    have hnb : ¬ (G i κ = h ∧ B i κ = a) := fun e =>
      ne_add_one_fin_three a (e.2.symm.trans (hfp κ hG hA))
    have hnb' : ¬ (G i (κ + 1) = h ∧ B i (κ + 1) = a) := fun e => hnext κ hG hA e.1
    have eJ : J κ = J' κ := hJn κ hnb
    have eJ' : J (κ + 1) = J' κ + (m + 2) := by
      rw [hJn (κ + 1) hnb', hstep2 κ (Or.inl ⟨hG, hA⟩)]
    refine ⟨by rw [eJ', eJ]; ring, fun l hl => ?_, ?_⟩
    · have h1 := hefp κ hG hA l hl.le
      have e1 : m - l = m - 1 - l + 1 := by omega
      rw [e1, hpS] at h1
      have h2 := hefp κ hG hA (l + 1) (by omega)
      have e2 : J' κ + 1 + ((l + 1 : ℕ) : ℤ) = J' κ + 1 + l + 1 := by
        push_cast
        ring
      rw [e2] at h2
      have h3 := hN (J' κ + 1 + l)
      rw [h2.1, h2.2, partner_partner lam.sideLeTwo hb] at h3
      have e3 : m - (l + 1) = m - 1 - l := by omega
      rw [e3] at h3
      rw [eJ]
      exact ⟨h1.1, h1.2, (Prod.mk.inj h3).2⟩
    · have h1 := hefp κ hG hA m le_rfl
      rw [Nat.sub_self, pow_zero, Equiv.Perm.one_apply, hp0] at h1
      have e' : J' κ + 1 + (m : ℤ) = J' (κ + 1) - 1 := by
        rw [hstep2 κ (Or.inl ⟨hG, hA⟩)]
        ring
      rw [eJ]
      refine ⟨h1.1, h1.2, ?_⟩
      rw [e', hbJ κ]
      exact hfp κ hG hA
  · -- a piece which ends on the loop
    intro κ hG hB
    obtain ⟨hA, hr⟩ := (hbp (κ + 1) hG).1 hB
    have hnf : ¬ (G i κ = h ∧ A i κ = a) := fun e => hnext κ e.1 e.2 hG
    have e1 : J κ + 1 = J' (κ + 1) := by
      by_cases h3 : G i κ = h ∧ B i κ = a
      · rw [hJbp κ h3.1 h3.2, hstep2 κ (Or.inr h3)]
        ring
      · rw [hJn κ h3, hstep1 κ hnf h3]
    refine ⟨by rw [hJbp (κ + 1) hG hB, ← e1], ?_, ?_, ?_, fun l hl => ?_⟩
    · rw [e1, (he0 (κ + 1)).1, hG]
    · rw [e1, (he0 (κ + 1)).2, hA]
    · have h1 := hebp (κ + 1) hG hB 0 (Nat.zero_le _)
      rw [Nat.cast_zero, add_zero, pow_zero, Equiv.Perm.one_apply] at h1
      have h2 := hN (J' (κ + 1))
      rw [h1.1, h1.2, hp0] at h2
      rw [e1]
      exact (Prod.mk.inj h2).2
    · have e2 : J κ + 2 + (l : ℤ) = J' (κ + 1) + 1 + l := by
        rw [← e1]
        ring
      have h1 := hebp (κ + 1) hG hB l hl.le
      have h2 := hebp (κ + 1) hG hB (l + 1) (by omega)
      have e3 : J' (κ + 1) + 1 + ((l + 1 : ℕ) : ℤ) = J' (κ + 1) + 1 + l + 1 := by
        push_cast
        ring
      rw [e3] at h2
      have h3 := hN (J' (κ + 1) + 1 + l)
      rw [h2.1, h2.2, hpS] at h3
      rw [e2]
      exact ⟨h1.1, h1.2, (Prod.mk.inj h3).2⟩

end IdealTriangulation

end Surface
