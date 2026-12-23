import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.PlatWordMoves
import Mathlib.Algebra.Group.Semiconj.Basic

/-!
# The alternating form of a plat of four strands

The crossings `σ₀` and `σ₁⁻¹` of the first two pairs of positions alternate, and so do `σ₀⁻¹` and
`σ₁`. A plat of four strands on the first three positions has an alternating form: a letter of
the wrong sign before an alternating word either cancels or leaves behind a half twist of three
strands, which changes all the signs of the word and exchanges the two kinds of minima.

## Main results

* `Canon.SlicedTangle.exists_alternating_platBottom`
* `Canon.SlicedTangle.exists_reduced_alternating`
-/

namespace Canon.SlicedTangle

open BraidGroup

/-- The letter of an alternating word of the hand `s` on the middle pair of positions when `m`
holds and on the left pair otherwise. -/
def alternatingLetter (s m : Bool) : Fin (4 - 1) × Bool := if m then (1, !s) else (0, s)

/-- The alternating word of the hand `s` with the pairs of positions `ms`. -/
def alternatingWord (s : Bool) (ms : List Bool) : BraidWord 4 := ms.map (alternatingLetter s)

/-- The half twist of the first three of four strands. -/
private def twist : BraidGroup 4 := σ 0 * σ 1 * σ 0

private theorem twist_eq : twist = σ 1 * σ 0 * σ 1 := σ_braid rfl

private def letterBraid (s m : Bool) : BraidGroup 4 := ofWord [alternatingLetter s m]

private theorem letterBraid_eq (s m : Bool) : letterBraid s m =
    bif m then (bif s then (σ 1)⁻¹ else σ 1) else (bif s then σ 0 else (σ 0)⁻¹) := by
  cases s <;> cases m <;> simp [letterBraid, alternatingLetter, ofWord]

private theorem letterBraid_not_mul (s m : Bool) :
    letterBraid (!s) m * letterBraid s m = 1 := by
  cases s <;> cases m <;> simp [letterBraid_eq]

private theorem twist_semiconj (s m : Bool) :
    SemiconjBy twist (letterBraid s m) (letterBraid (!s) (!m)) := by
  have h₀ : SemiconjBy twist (σ 0) (σ 1) := by
    show twist * σ 0 = σ 1 * twist
    conv_lhs => rw [twist_eq]
    simp only [twist, mul_assoc]
  have h₁ : SemiconjBy twist (σ 1) (σ 0) := by
    show twist * σ 1 = σ 0 * twist
    conv_rhs => rw [twist_eq]
    simp only [twist, mul_assoc]
  cases s <;> cases m <;> simp [letterBraid_eq, h₀, h₁]

private theorem ofWord_alternatingWord_cons (s m : Bool) (ms : List Bool) :
    ofWord (alternatingWord s (m :: ms)) = letterBraid s m * ofWord (alternatingWord s ms) :=
  ofWord_append [alternatingLetter s m] (alternatingWord s ms)

private theorem ofWord_alternatingWord_concat (s m : Bool) (ms : List Bool) :
    ofWord (alternatingWord s (ms ++ [m])) = ofWord (alternatingWord s ms) * letterBraid s m := by
  rw [alternatingWord, List.map_append]
  exact ofWord_append _ _

private theorem semiconj_alternatingWord {x : BraidGroup 4}
    (hx : ∀ s m, SemiconjBy x (letterBraid s m) (letterBraid (!s) (!m))) (s : Bool) :
    ∀ ms : List Bool, x * ofWord (alternatingWord s ms) =
      ofWord (alternatingWord (!s) (ms.map not)) * x
  | [] => (mul_one x).trans (one_mul x).symm
  | m :: ms => by
    rw [List.map_cons, ofWord_alternatingWord_cons, ofWord_alternatingWord_cons, ← mul_assoc,
      (hx s m).eq, mul_assoc, semiconj_alternatingWord hx s ms, mul_assoc]

private theorem platBottomEquiv_twist (b : Bool) : PlatBottomEquiv (twist, b) (1, !b) := by
  cases b
  · have h := ((platBottomEquiv_swap_nested false).mul_left (σ 1 * σ 0)).symm
    simp only [cond_false, mul_inv_cancel_right] at h
    rw [← twist_eq] at h
    exact h.trans (platBottomEquiv_kink true)
  · have h := (platBottomEquiv_swap_nested true).mul_left (σ 0 * σ 1)
    simp only [cond_true, mul_inv_cancel_right] at h
    exact h.trans (platBottomEquiv_kink false)

private theorem platBottomEquiv_twist_inv (b : Bool) :
    PlatBottomEquiv (twist⁻¹, b) (1, !b) := by
  simpa using ((platBottomEquiv_twist !b).mul_left twist⁻¹).symm

/-- A letter of one hand, the other letter of the other hand: the product is a letter of the
first hand and a half twist of three strands or its inverse. -/
private theorem letterBraid_mul (t m : Bool) :
    ∃ x ∈ [twist, twist⁻¹],
      letterBraid t m * letterBraid (!t) (!m) = letterBraid t (!m) * x := by
  refine ⟨letterBraid (!t) (!m) * (letterBraid t m * letterBraid (!t) (!m)), ?_, ?_⟩
  · have hb : σ 1 * σ 0 * σ 1 = (σ 0 * σ 1 * σ 0 : BraidGroup 4) := twist_eq.symm
    have hb' : (σ 1)⁻¹ * (σ 0)⁻¹ * (σ 1)⁻¹ = ((σ 0)⁻¹ * (σ 1)⁻¹ * (σ 0)⁻¹ : BraidGroup 4) := by
      simpa [mul_inv_rev, ← mul_assoc] using congrArg (·⁻¹) hb
    cases t <;> cases m <;> simp [letterBraid_eq, twist, ← mul_assoc, hb, hb']
  · have := letterBraid_not_mul (!t) (!m)
    rw [Bool.not_not] at this
    rw [← mul_assoc, this, one_mul]

private theorem exists_alternating_mul (t m s : Bool) (b : Bool) (ms : List Bool) :
    ∃ s' ms' b', PlatBottomEquiv (letterBraid t m * ofWord (alternatingWord s ms), b)
      (ofWord (alternatingWord s' ms'), b') := by
  by_cases hts : t = s
  · subst hts
    exact ⟨t, m :: ms, b, by rw [ofWord_alternatingWord_cons]; exact .refl _⟩
  obtain rfl : s = !t := by cases s <;> cases t <;> simp_all
  rcases ms with _ | ⟨m', ms⟩
  · exact ⟨t, [m], b, by rw [ofWord_alternatingWord_cons]; exact .refl _⟩
  rw [ofWord_alternatingWord_cons, ← mul_assoc]
  by_cases hm : m' = m
  · subst hm
    have := letterBraid_not_mul (!t) m'
    rw [Bool.not_not] at this
    exact ⟨!t, ms, b, by rw [this, one_mul]; exact .refl _⟩
  obtain rfl : m' = !m := by cases m <;> cases m' <;> simp_all
  obtain ⟨x, hx, e⟩ := letterBraid_mul t m
  refine ⟨t, (!m) :: ms.map not, !b, ?_⟩
  have hx' : (∀ r n, SemiconjBy x (letterBraid r n) (letterBraid (!r) (!n))) ∧
      PlatBottomEquiv (x, b) (1, !b) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨twist_semiconj, platBottomEquiv_twist b⟩
    · refine ⟨fun r n => ?_, platBottomEquiv_twist_inv b⟩
      simpa using (twist_semiconj (!r) (!n)).inv_symm_left
  rw [e, mul_assoc, semiconj_alternatingWord hx'.1, Bool.not_not,
    ofWord_alternatingWord_cons, ← mul_assoc]
  simpa using hx'.2.mul_left (letterBraid t (!m) * ofWord (alternatingWord t (ms.map not)))

/-- Every word on the first three of four positions draws the bottom of an alternating plat. -/
theorem exists_alternating_platBottom (b : Bool) : ∀ w : BraidWord 4, (∀ l ∈ w, l.1 ≠ 2) →
    ∃ s ms b', PlatBottomEquiv (ofWord w, b) (ofWord (alternatingWord s ms), b')
  | [], _ => ⟨true, [], b, .refl _⟩
  | (i, o) :: w, hw => by
    obtain ⟨s, ms, b', h⟩ := exists_alternating_platBottom b w fun l hl => hw l (by simp [hl])
    obtain ⟨t, m, e⟩ : ∃ t m, (i, o) = alternatingLetter t m := by
      have := hw (i, o) (by simp)
      clear h hw
      revert i o
      decide
    obtain ⟨s', ms', b'', h'⟩ := exists_alternating_mul t m s b' ms
    refine ⟨s', ms', b'', .trans ?_ h'⟩
    rw [show (i, o) :: w = [alternatingLetter t m] ++ w by simp [e], ofWord_append]
    exact h.mul_left _

variable {K : Knot}

/-- A plat in alternating form has a reduced one: empty, or on nested minima with at least two
letters, the first and the last on the left pair of positions. -/
theorem exists_reduced_alternating (s : Bool) : ∀ (n : ℕ) (ms : List Bool) (b : Bool),
    ms.length = n → IsPlatOf K (ofWord (alternatingWord s ms)) b →
    ∃ (ms' : List Bool) (b' : Bool), IsPlatOf K (ofWord (alternatingWord s ms')) b' ∧
      (ms' = [] ∨ b' = true ∧ ∃ ns, ms' = false :: (ns ++ [false])) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ms b hn hK
  subst hn
  rcases ms.eq_nil_or_concat with rfl | ⟨init, x, rfl⟩
  · exact ⟨[], b, hK, .inl rfl⟩
  have hlast : ∀ (c : Bool) (h : Bool), kinkLetter h = (alternatingLetter s c).1 →
      IsPlatOf K (ofWord (alternatingWord s (init ++ [c]))) h →
      IsPlatOf K (ofWord (alternatingWord s init)) h := fun c h hc hK => by
    rw [ofWord_alternatingWord_concat, letterBraid_eq] at hK
    have hk := platBottomEquiv_kink h K (ofWord (alternatingWord s init))
    have hk' := (platBottomEquiv_kink h K (ofWord (alternatingWord s init) *
      (σ (kinkLetter h))⁻¹))
    cases c <;> cases s <;> cases h <;> simp_all [alternatingLetter, kinkLetter]
  have short : ∀ h, IsPlatOf K (ofWord (alternatingWord s init)) h →
      ∃ (ms' : List Bool) (b' : Bool), IsPlatOf K (ofWord (alternatingWord s ms')) b' ∧
        (ms' = [] ∨ b' = true ∧ ∃ ns, ms' = false :: (ns ++ [false])) := fun h hh =>
    ih _ (by simp) init h rfl hh
  rw [List.concat_eq_append] at hK
  -- over side by side minima the last letter is a kink or turns into one on nested minima
  obtain ⟨h, hh⟩ | hK' : (∃ h, IsPlatOf K (ofWord (alternatingWord s init)) h) ∨
      IsPlatOf K (ofWord (alternatingWord s (init ++ [false]))) true := by
    cases x <;> cases b
    · exact .inl ⟨_, hlast false false rfl hK⟩
    · exact .inr hK
    · right
      rw [ofWord_alternatingWord_concat] at hK ⊢
      have := (platBottomEquiv_swap_nested s K (ofWord (alternatingWord s init))).2
      cases s <;> simp [letterBraid_eq] at hK this ⊢ <;> exact this hK
    · exact .inl ⟨_, hlast true true rfl hK⟩
  · exact short h hh
  rcases init with _ | ⟨y, ns⟩
  · -- a single crossing is a kink
    have : IsPlatOf K (letterBraid s true) false := by
      have := (platBottomEquiv_swap_nested s K 1).1 (by
        cases s <;> simpa [alternatingWord, alternatingLetter, ofWord] using hK')
      cases s <;> simpa [letterBraid_eq] using this
    refine ⟨[], false, ?_, .inl rfl⟩
    refine isPlatOf_top_kink (!s) false ?_
    cases s <;> simpa [letterBraid_eq, alternatingWord, ofWord] using this
  cases y
  · exact ⟨_, true, hK', .inr ⟨rfl, ns, rfl⟩⟩
  · refine ih (ns ++ [false]).length (by simp) _ true rfl (isPlatOf_top_kink (!s) true ?_)
    rw [List.cons_append, ofWord_alternatingWord_cons] at hK'
    cases s <;> simpa [letterBraid_eq] using hK'

end Canon.SlicedTangle
