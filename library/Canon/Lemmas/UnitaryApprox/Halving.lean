import Canon.Lemmas.UnitaryApprox.Greedy
import Mathlib.Data.Nat.Size

/-!
# Greedy descent with halved levels

The families of words of the levels of the greedy scheme (`UnitaryApprox.famH`): the level `0`
is a given family, and the word of the level `j + 1` is found by greedy steps whose moves are
the commutator words of the levels `j - j / 2` and `j / 2`. The scales of these two levels
multiply to the scale of the level `j`, so every level consists of steps of the right size
(`UnitaryApprox.famH_near`), and the lengths of the words are bounded by
`ℓ₀ * (4 K) ^ Nat.size j`, a polynomial in `j` (`UnitaryApprox.length_famH_le`). Commutators of
the level `j` with the level `0` would give the same scales with words of length `(4 K) ^ j`.
-/

namespace UnitaryApprox

variable {α β : Type*} [LinearOrder β] {I : Type*}

/-- The families of words of the levels, by halving. The level `0` is `base`. The word of the
level `j + 1` with the index `c` is found from the empty word by `K` greedy steps with the
numeric function `ndR (j + 1) c`; the moves are the commutator words of the words of the level
`j - j / 2` with the words of the level `j / 2`, one for every index of the list `idx`. -/
def famH (iw : List α → List α) (idx : List I) (l r : I → I) (base : I → List α)
    (ndR : ℕ → I → List α → β) (K : ℕ) : ℕ → I → List α
  | 0 => base
  | j + 1 => fun c => (greedyStep (ndR (j + 1) c)
      (idx.map fun c' => commWord iw (famH iw idx l r base ndR K (j - j / 2) (l c'))
        (famH iw idx l r base ndR K (j / 2) (r c'))))^[K] []
decreasing_by all_goals omega

/-- The halved level `0` is the family `base`. -/
theorem famH_zero (iw : List α → List α) (idx : List I) (l r : I → I) (base : I → List α)
    (ndR : ℕ → I → List α → β) (K : ℕ) : famH iw idx l r base ndR K 0 = base := by
  rw [famH]

/-- The word of the halved level `j + 1`: `K` greedy steps from the empty word, the moves being
the commutator words of the levels `j - j / 2` and `j / 2`. -/
theorem famH_succ (iw : List α → List α) (idx : List I) (l r : I → I) (base : I → List α)
    (ndR : ℕ → I → List α → β) (K j : ℕ) (c : I) :
    famH iw idx l r base ndR K (j + 1) c = (greedyStep (ndR (j + 1) c)
      (idx.map fun c' => commWord iw (famH iw idx l r base ndR K (j - j / 2) (l c'))
        (famH iw idx l r base ndR K (j / 2) (r c'))))^[K] [] := by
  rw [famH]

/-- The number of binary digits of a positive number is one more than that of its half. -/
theorem size_succ_eq (n : ℕ) : Nat.size (n + 1) = Nat.size ((n + 1) / 2) + 1 := by
  have h := Nat.size_bit (b := (n + 1).bodd) (n := (n + 1).div2)
    (by rw [Nat.bit_bodd_div2]; omega)
  rwa [Nat.bit_bodd_div2, Nat.div2_val] at h

/-- The arithmetic of the lengths of the halving levels. -/
theorem mul_two_mul_add_size_le (ℓ₀ K j : ℕ) :
    K * (2 * (ℓ₀ * (4 * K) ^ Nat.size (j - j / 2)) + 2 * (ℓ₀ * (4 * K) ^ Nat.size (j / 2))) ≤
      ℓ₀ * (4 * K) ^ Nat.size (j + 1) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · have e : j - j / 2 = (j + 1) / 2 := by omega
    have h1 : (4 * K) ^ Nat.size (j / 2) ≤ (4 * K) ^ Nat.size ((j + 1) / 2) :=
      Nat.pow_le_pow_right (by omega) (Nat.size_le_size (by omega))
    rw [e, size_succ_eq]
    calc K * (2 * (ℓ₀ * (4 * K) ^ Nat.size ((j + 1) / 2)) +
          2 * (ℓ₀ * (4 * K) ^ Nat.size (j / 2)))
        ≤ K * (4 * (ℓ₀ * (4 * K) ^ Nat.size ((j + 1) / 2))) :=
          Nat.mul_le_mul_left _ (by
            have := Nat.mul_le_mul_left ℓ₀ h1
            omega)
      _ = ℓ₀ * (4 * K) ^ (Nat.size ((j + 1) / 2) + 1) := by rw [pow_succ]; ring

/-- The words of the halving level `j` have length at most `ℓ₀ (4 K) ^ Nat.size j`, when the
words of the level `0` have length at most `ℓ₀`. -/
theorem length_famH_le {iw : List α → List α} (hiw : ∀ w, (iw w).length = w.length)
    (idx : List I) (l r : I → I) {base : I → List α} {ℓ₀ : ℕ} (hb : ∀ c, (base c).length ≤ ℓ₀)
    (ndR : ℕ → I → List α → β) (K j : ℕ) (c : I) :
    (famH iw idx l r base ndR K j c).length ≤ ℓ₀ * (4 * K) ^ Nat.size j := by
  induction j using Nat.strong_induction_on generalizing c with
  | _ j ih =>
    cases j with
    | zero => simpa [famH_zero] using hb c
    | succ j =>
      have hm : ∀ g ∈ idx.map (fun c' =>
          commWord iw (famH iw idx l r base ndR K (j - j / 2) (l c'))
            (famH iw idx l r base ndR K (j / 2) (r c'))),
          g.length ≤ 2 * (ℓ₀ * (4 * K) ^ Nat.size (j - j / 2)) +
            2 * (ℓ₀ * (4 * K) ^ Nat.size (j / 2)) := by
        intro g hg
        obtain ⟨c', -, rfl⟩ := List.mem_map.1 hg
        rw [length_commWord hiw]
        have h1 := ih (j - j / 2) (by omega) (l c')
        have h2 := ih (j / 2) (by omega) (r c')
        omega
      have h := length_iterate_greedyStep_le (ndR (j + 1) c) hm [] K
      rw [List.length_nil, Nat.zero_add] at h
      rw [famH_succ]
      exact h.trans (mul_two_mul_add_size_le ℓ₀ K j)

/-! ### Convergence in a group with a left-invariant distance -/

section Group

variable {S : Type*} [Group S] {D : S → S → ℝ} {ρ : List α → S}

/-- **The halving levels stay accurate.** In a group with a left-invariant distance `D` and a
subgroup `H`, let `P u c g` and `P' u c g` be two ways of saying that `g` is a step of size `u`
in the direction `c`, such that: steps in the sense `P` lie in `H`; a family of steps in the
sense `P'` of size `u` in all directions brings every element `Δ` of `H` with
`a u ≤ D Δ 1 ≤ r₀` closer to `1` by `s u` (`hmove`); the commutator of steps in the sense `P`
of sizes `u`, `v` in the directions `l c`, `r c` is a step in the sense `P'` of size `2 u v` in
the direction `c` (`hcomm`); and an element of `H` at distance at most `η t` from the exact
rotation `rot c t` is a step in the sense `P` of size `2 t` (`hrot`). If the words of the
level `0` are steps of size `2 t`, the numeric functions follow the distances to the rotations
`rot c (t θ ^ j)` up to `ε t θ ^ j` on the words of length at most `ℓ₀ (4 K) ^ Nat.size j`, and
the constants satisfy the four inequalities, then the words of the halving level `j` are steps
of size `2 t θ ^ j`. -/
theorem famH_near (hD : ∀ a x y, D (a * x) (a * y) = D x y)
    (hρ : ∀ v w, ρ (v ++ w) = ρ v * ρ w) (hρ1 : ρ [] = 1)
    {iw : List α → List α} (hiw : ∀ w, ρ (iw w) = (ρ w)⁻¹)
    (hiwl : ∀ w, (iw w).length = w.length) (H : Subgroup S) {P P' : ℝ → I → S → Prop}
    (hPH : ∀ u c g, P u c g → g ∈ H) {a s r₀ : ℝ} (ha : 0 ≤ a)
    (hmove : ∀ u, 0 < u → ∀ g : I → S, (∀ c, P' u c (g c)) → ∀ Δ ∈ H, a * u ≤ D Δ 1 →
      D Δ 1 ≤ r₀ → ∃ c, D Δ (g c) ≤ D Δ 1 - s * u)
    {l r : I → I} {u₀ : ℝ}
    (hcomm : ∀ u v c x y, 0 < u → u ≤ u₀ → 0 < v → v ≤ u₀ → P u (l c) x → P v (r c) y →
      P' (2 * u * v) c (x * y * x⁻¹ * y⁻¹))
    {rot : I → ℝ → S} {η t₀ : ℝ} (hrotH : ∀ c t, rot c t ∈ H)
    (hrot : ∀ c t g, g ∈ H → 0 < t → t ≤ t₀ → D (rot c t) g ≤ η * t → P (2 * t) c g)
    (hrot1 : ∀ c t, 0 < t → t ≤ t₀ → D (rot c t) 1 ≤ 3 * t)
    {idx : List I} (hidx : ∀ c, c ∈ idx) {base : I → List α} {ℓ₀ : ℕ}
    (hbl : ∀ c, (base c).length ≤ ℓ₀) {t θ ε : ℝ} (ht : 0 < t) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hε : 0 ≤ ε) (htu : 2 * t ≤ u₀) (htt : t ≤ t₀) (hbase : ∀ c, P (2 * t) c (ρ (base c)))
    {ndR : ℕ → I → List α → β} {eR : ℕ → I → List α → ℝ} {K : ℕ}
    (heR : ∀ j c v w, ndR j c v ≤ ndR j c w → eR j c v ≤ eR j c w)
    (hδR : ∀ j c (w : List α), w.length ≤ ℓ₀ * (4 * K) ^ Nat.size j →
      |eR j c w - D (rot c (t * θ ^ j)) (ρ w)| ≤ ε * (t * θ ^ j))
    (h1 : ε * θ ≤ 2 * s * t) (h2 : (3 + 2 * ε) * t ≤ r₀) (h3 : (3 + 2 * ε) * θ < 4 * K * s * t)
    (h4 : 8 * a * t + 2 * ε * θ ≤ η * θ) (j : ℕ) (c : I) :
    P (2 * (t * θ ^ j)) c (ρ (famH iw idx l r base ndR K j c)) := by
  induction j using Nat.strong_induction_on generalizing c with
  | _ j ih =>
  cases j with
  | zero => simpa [famH_zero] using hbase c
  | succ j =>
    set tj := t * θ ^ j with htj
    have htj0 : 0 < tj := by positivity
    have hpow : ∀ i : ℕ, t * θ ^ i ≤ t := fun i => by
      have : θ ^ i ≤ 1 := pow_le_one₀ hθ.le hθ1
      nlinarith
    have htjt : tj ≤ t := hpow j
    have htj1 : t * θ ^ (j + 1) = tj * θ := by rw [htj, pow_succ]; ring
    have htj10 : 0 < tj * θ := by positivity
    have htj1t : tj * θ ≤ t := by nlinarith
    set ta := t * θ ^ (j - j / 2) with hta
    set tb := t * θ ^ (j / 2) with htb
    have hta0 : 0 < ta := by positivity
    have htb0 : 0 < tb := by positivity
    have htab : ta * tb = tj * t := by
      rw [hta, htb, htj]
      have e : j = (j - j / 2) + j / 2 := by omega
      conv_rhs => rw [e, pow_add]
      ring
    set m : I → List α := fun c' =>
      commWord iw (famH iw idx l r base ndR K (j - j / 2) (l c'))
        (famH iw idx l r base ndR K (j / 2) (r c')) with hm
    have em : ∀ c', ρ (m c') = ρ (famH iw idx l r base ndR K (j - j / 2) (l c')) *
        ρ (famH iw idx l r base ndR K (j / 2) (r c')) *
        (ρ (famH iw idx l r base ndR K (j - j / 2) (l c')))⁻¹ *
        (ρ (famH iw idx l r base ndR K (j / 2) (r c')))⁻¹ := by
      intro c'
      simp only [hm, commWord, hρ, hiw]
    have hρm : ∀ c', P' (2 * (2 * tj) * (2 * t)) c' (ρ (m c')) := by
      intro c'
      have e : 2 * (2 * tj) * (2 * t) = 2 * (2 * ta) * (2 * tb) := by
        have : 2 * (2 * ta) * (2 * tb) = 8 * (ta * tb) := by ring
        rw [this, htab]; ring
      rw [em, e]
      exact hcomm _ _ c' _ _ (by positivity) (by linarith [hpow (j - j / 2)]) (by positivity)
        (by linarith [hpow (j / 2)]) (ih (j - j / 2) (by omega) (l c'))
        (ih (j / 2) (by omega) (r c'))
    have hmH : ∀ c', ρ (m c') ∈ H := by
      intro c'
      rw [em]
      have hx := hPH _ _ _ (ih (j - j / 2) (by omega) (l c'))
      have hy := hPH _ _ _ (ih (j / 2) (by omega) (r c'))
      exact H.mul_mem (H.mul_mem (H.mul_mem hx hy) (H.inv_mem hx)) (H.inv_mem hy)
    have hfam : famH iw idx l r base ndR K (j + 1) c =
        (greedyStep (ndR (j + 1) c) (idx.map m))^[K] [] := famH_succ ..
    have hQ : ∀ W, ρ W ∈ H → ∀ g ∈ idx.map m, ρ (W ++ g) ∈ H := by
      intro W hW g hg
      obtain ⟨c', -, rfl⟩ := List.mem_map.1 hg
      rw [hρ]
      exact H.mul_mem hW (hmH c')
    have hQ0 : ρ ([] : List α) ∈ H := by rw [hρ1]; exact H.one_mem
    rw [hfam, htj1]
    refine hrot c _ _ (iterate_greedyStep_invariant (ndR (j + 1) c) hQ hQ0 K) htj10
      (htj1t.trans htt) ?_
    have hu' : 0 < 2 * (2 * tj) * (2 * t) := by positivity
    have key := lt_of_iterate_greedyStep (d := fun W => D (rot c (tj * θ)) (ρ W))
      (e := eR (j + 1) c) (nd := ndR (j + 1) c) (moves := idx.map m) (Q := fun W => ρ W ∈ H)
      (δ := ε * (tj * θ)) (σ := s * (2 * (2 * tj) * (2 * t)))
      (τ := a * (2 * (2 * tj) * (2 * t))) (r := r₀)
      (ℓ := 2 * (ℓ₀ * (4 * K) ^ Nat.size (j - j / 2)) + 2 * (ℓ₀ * (4 * K) ^ Nat.size (j / 2)))
      (N := ℓ₀ * (4 * K) ^ Nat.size (j + 1)) (heR (j + 1) c)
      (fun w hw => by simpa only [htj1] using hδR (j + 1) c w hw) ?_ hQ ?_ (by positivity) ?_ []
      hQ0 K ?_ ?_ ?_
    · refine key.le.trans ?_
      have : a * (2 * (2 * tj) * (2 * t)) + 2 * (ε * (tj * θ)) =
          tj * (8 * a * t + 2 * ε * θ) := by ring
      rw [this]
      calc tj * (8 * a * t + 2 * ε * θ) ≤ tj * (η * θ) := mul_le_mul_of_nonneg_left h4 htj0.le
        _ = η * (tj * θ) := by ring
    · intro g hg
      obtain ⟨c', -, rfl⟩ := List.mem_map.1 hg
      rw [hm, length_commWord hiwl]
      have e1 := length_famH_le hiwl idx l r hbl ndR K (j - j / 2) (l c')
      have e2 := length_famH_le hiwl idx l r hbl ndR K (j / 2) (r c')
      omega
    · intro W hW hτ hr
      obtain ⟨c', hc'⟩ := hmove _ hu' (fun c' => ρ (m c')) hρm ((ρ W)⁻¹ * rot c (tj * θ))
        (H.mul_mem (H.inv_mem hW) (hrotH c _))
        (by rw [← dist_eq_dist_one hD]; exact hτ) (by rw [← dist_eq_dist_one hD]; exact hr)
      refine ⟨m c', List.mem_map.2 ⟨c', hidx c', rfl⟩, ?_⟩
      rw [← dist_eq_dist_one hD, ← dist_append_eq hD hρ] at hc'
      exact hc'
    · have : 4 * (ε * (tj * θ)) = (4 * tj) * (ε * θ) := by ring
      rw [this]
      calc (4 * tj) * (ε * θ) ≤ (4 * tj) * (2 * s * t) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = s * (2 * (2 * tj) * (2 * t)) := by ring
    · rw [List.length_nil, Nat.zero_add]
      exact mul_two_mul_add_size_le ℓ₀ K j
    · show D (rot c (tj * θ)) (ρ []) + 2 * (ε * (tj * θ)) ≤ r₀
      rw [hρ1]
      have e1 := hrot1 c (tj * θ) htj10 (htj1t.trans htt)
      have e2 : (3 + 2 * ε) * (tj * θ) ≤ (3 + 2 * ε) * t :=
        mul_le_mul_of_nonneg_left htj1t (by positivity)
      linarith
    · show D (rot c (tj * θ)) (ρ []) + 2 * (ε * (tj * θ)) < K * (s * (2 * (2 * tj) * (2 * t)) / 2)
      rw [hρ1]
      have e1 := hrot1 c (tj * θ) htj10 (htj1t.trans htt)
      have e2 : tj * ((3 + 2 * ε) * θ) < tj * (4 * K * s * t) := mul_lt_mul_of_pos_left h3 htj0
      have e3 : (K : ℝ) * (s * (2 * (2 * tj) * (2 * t)) / 2) = tj * (4 * K * s * t) := by ring
      rw [e3]
      linarith

end Group

end UnitaryApprox
