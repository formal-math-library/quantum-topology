/-
Breaks in layered stacks of sheets over a lattice window, and staircases in the lattice.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.EuclideanWindow.Chain
import Mathlib.Tactic.LinearCombination

/-!
# Breaks and staircases

Nearby sheets of one stack that are separated by a break are few (`card_image_bad_le`), a gap
without breaks carries a period along a path (`propagate_period`), and a lattice vector has a
periodic staircase that avoids a small set of parallel lines (`exists_staircase_avoiding`).
-/

namespace LowDimensionalTopology.EuclideanWindow

open Relation Finset

/-! ### Bad points and periods -/

/-- Classes of separated points: if two nearby points with the same key have the same value of `ψ`,
then `ψ` takes at most `q * q` values on each key in a window of half side `A` about `c`. -/
theorem card_image_le_of_separated {κ τ : Type*} [DecidableEq τ] (S : Finset (ℤ × ℤ))
    (key : ℤ × ℤ → κ) (T : Finset κ) (ψ : ℤ × ℤ → τ) {A r : ℤ} {c : ℤ × ℤ} {q : ℕ} (hr : 0 ≤ r)
    (hq : 2 * A + 1 ≤ (q : ℤ) * (r + 1)) (hS : ∀ z ∈ S, z - c ∈ box A) (hT : ∀ z ∈ S, key z ∈ T)
    (hsep : ∀ z ∈ S, ∀ z' ∈ S, key z = key z' → Near r z z' → ψ z = ψ z') :
    (S.image ψ).card ≤ T.card * (q * q) := by
  classical
  set cell : ℤ → ℕ := fun x => ((x + A) / (r + 1)).toNat with hcell
  set Θ : ℤ × ℤ → κ × ℕ × ℕ := fun z => (key z, cell (z.1 - c.1), cell (z.2 - c.2)) with hΘ
  have hpre : ∀ y ∈ S.image ψ, ∃ z ∈ S, ψ z = y := fun y hy => by simpa using hy
  choose! sel hsel hselψ using hpre
  have hcard : (T ×ˢ (Finset.range q ×ˢ Finset.range q)).card = T.card * (q * q) := by simp
  rw [← hcard]
  have hlt : ∀ x : ℤ, |x| ≤ A → cell x < q := by
    intro x hx
    rw [abs_le] at hx
    have h1 : (x + A) / (r + 1) < (q : ℤ) := by
      rw [Int.ediv_lt_iff_lt_mul (by omega)]
      linarith
    have h2 : 0 ≤ (x + A) / (r + 1) := Int.ediv_nonneg (by omega) (by omega)
    simp only [hcell]
    omega
  have hclose : ∀ x y : ℤ, |x| ≤ A → |y| ≤ A → cell x = cell y → |y - x| ≤ r := by
    intro x y hx hy h
    rw [abs_le] at hx hy
    have h2 : 0 ≤ (x + A) / (r + 1) := Int.ediv_nonneg (by omega) (by omega)
    have h3 : 0 ≤ (y + A) / (r + 1) := Int.ediv_nonneg (by omega) (by omega)
    have e : (x + A) / (r + 1) = (y + A) / (r + 1) := by simp only [hcell] at h; omega
    have hxm := Int.mul_ediv_add_emod (x + A) (r + 1)
    have hym := Int.mul_ediv_add_emod (y + A) (r + 1)
    have := Int.emod_nonneg (x + A) (show r + 1 ≠ 0 by omega)
    have := Int.emod_nonneg (y + A) (show r + 1 ≠ 0 by omega)
    have := Int.emod_lt_of_pos (x + A) (show 0 < r + 1 by omega)
    have := Int.emod_lt_of_pos (y + A) (show 0 < r + 1 by omega)
    rw [e] at hxm
    rw [abs_le]
    constructor <;> linarith
  refine Finset.card_le_card_of_injOn (fun y => Θ (sel y)) ?_ ?_
  · intro y hy
    have hz := mem_box.1 (hS _ (hsel y hy))
    simp only [Prod.fst_sub, Prod.snd_sub] at hz
    simp [hΘ, hT _ (hsel y hy), hlt _ hz.1, hlt _ hz.2]
  · intro y hy y' hy' he
    have hz := mem_box.1 (hS _ (hsel y hy))
    have hz' := mem_box.1 (hS _ (hsel y' hy'))
    simp only [hΘ, Prod.mk.injEq] at he
    rw [← hselψ y hy, ← hselψ y' hy']
    exact hsep _ (hsel y hy) _ (hsel y' hy') he.1
      ⟨by simpa using hclose _ _ hz.1 hz'.1 he.2.1, by simpa using hclose _ _ hz.2 hz'.2 he.2.2⟩

section Bad

variable {P : Type*} [Fintype P] (p : ℤ × ℤ → P) (i : ℤ × ℤ → ℤ) (Br : Finset (P × ℤ))

/-- The interval of sheets of length `d` above the sheet of `z` contains no break. -/
def Clean (z : ℤ × ℤ) (d : ℤ) : Prop :=
  ∀ j, i z ≤ j → j < i z + d → (p z, j) ∉ Br

omit [Fintype P] in
/-- An interval without breaks has all its shorter initial intervals without breaks. -/
theorem Clean.mono {z : ℤ × ℤ} {d d' : ℤ} (h : Clean p i Br z d) (hd : d' ≤ d) :
    Clean p i Br z d' :=
  fun j hj hj' => h j hj (by omega)

/-- If every candidate successor of each point of `S` has a break below it, and nearby points of
`S` in one stack with different values of `ψ` are candidates for each other, then `ψ` takes at most
`(#P + #Br) * q ^ 2` values on `S`. -/
theorem card_image_bad_le {τ : Type*} [DecidableEq τ] (S : Finset (ℤ × ℤ)) (ψ : ℤ × ℤ → τ)
    (C : ℤ × ℤ → ℤ × ℤ → Prop) {A A' r : ℤ} {c : ℤ × ℤ} {q : ℕ} (hr : 0 ≤ r)
    (hq : 2 * A + 1 ≤ (q : ℤ) * (r + 1)) (hS : ∀ z ∈ S, z - c ∈ box A)
    (hCbox : ∀ z s, C z s → s ∈ box A')
    (hC : ∀ z ∈ S, ∀ z' ∈ S, Near r z z' → ψ z ≠ ψ z' → p z = p z' → i z ≤ i z' → C z z')
    (hbad : ∀ z ∈ S, ∀ s, C z s → ¬ Clean p i Br z (i s - i z)) :
    (S.image ψ).card ≤ (Fintype.card P + Br.card) * (q * q) := by
  classical
  have hkey : ∀ z ∈ S, ∃ κ : P ⊕ P × ℤ, κ ∈ (Finset.univ : Finset P).disjSum Br ∧
      (κ = Sum.inl (p z) ∧ (∀ s, ¬ C z s) ∨
        ∃ j, κ = Sum.inr (p z, j) ∧ i z ≤ j ∧ ∀ s, C z s → j < i s) := by
    intro z hz
    by_cases h : ∃ s, C z s
    · obtain ⟨s, hs⟩ := h
      obtain ⟨s₀, hs₀, hmin⟩ := Finset.exists_min_image ((box A').filter (C z)) i
        ⟨s, Finset.mem_filter.2 ⟨hCbox z s hs, hs⟩⟩
      have hnc := hbad z hz s₀ (Finset.mem_filter.1 hs₀).2
      simp only [Clean] at hnc
      push Not at hnc
      obtain ⟨j, hj, hj', hjBr⟩ := hnc
      refine ⟨Sum.inr (p z, j), by simp [hjBr], Or.inr ⟨j, rfl, hj, fun s' hs' => ?_⟩⟩
      have := hmin s' (Finset.mem_filter.2 ⟨hCbox z s' hs', hs'⟩)
      omega
    · exact ⟨Sum.inl (p z), by simp, Or.inl ⟨rfl, fun s hs => h ⟨s, hs⟩⟩⟩
  have hcard : ((Finset.univ : Finset P).disjSum Br).card = Fintype.card P + Br.card := by simp
  rw [← hcard]
  have hkey' : ∀ z, ∃ κ : P ⊕ P × ℤ, z ∈ S → κ ∈ (Finset.univ : Finset P).disjSum Br ∧
      (κ = Sum.inl (p z) ∧ (∀ s, ¬ C z s) ∨
        ∃ j, κ = Sum.inr (p z, j) ∧ i z ≤ j ∧ ∀ s, C z s → j < i s) := fun z =>
    if h : z ∈ S then (hkey z h).imp fun κ hκ _ => hκ
    else ⟨Sum.inl (p z), fun h' => absurd h' h⟩
  choose key hkey using hkey'
  refine card_image_le_of_separated S key _ ψ hr hq hS (fun z hz => (hkey z hz).1) ?_
  have main : ∀ z ∈ S, ∀ z' ∈ S, key z = key z' → Near r z z' → i z ≤ i z' → ψ z = ψ z' := by
    intro z hz z' hz' he hn hle
    by_contra hne
    rcases (hkey z hz).2 with ⟨h1, hno⟩ | ⟨j, h1, hj, hup⟩ <;>
      rcases (hkey z' hz').2 with ⟨h2, -⟩ | ⟨j', h2, hj', -⟩ <;>
      rw [h1, h2] at he
    · exact hno z' (hC z hz z' hz' hn hne (Sum.inl.inj he) hle)
    · exact Sum.inl_ne_inr he
    · exact Sum.inr_ne_inl he
    · obtain ⟨hp, hjj⟩ := Prod.ext_iff.1 (Sum.inr.inj he)
      simp only at hp hjj
      have := hup z' (hC z hz z' hz' hn hne hp hle)
      omega
  intro z hz z' hz' he hn
  rcases le_total (i z) (i z') with h | h
  · exact main z hz z' hz' he hn h
  · refine (main z' hz' z hz he.symm ⟨?_, ?_⟩ h).symm
    · rw [abs_sub_comm]; exact hn.1
    · rw [abs_sub_comm]; exact hn.2

end Bad

section Propagation

variable {P : Type*} {p : ℤ × ℤ → P} {i : ℤ × ℤ → ℤ} {Br : Finset (P × ℤ)}

/-- A period between two sheets persists along a path whose points have no breaks in the gap. -/
theorem propagate_period {R : ℤ}
    (hshift : ∀ z z' e, Adj z (z + e) → z ∈ box R → z' ∈ box R → z + e ∈ box R →
      z' + e ∈ box R → p z = p z' → i z ≤ i z' → Clean p i Br z (i z' - i z) →
      p (z + e) = p (z' + e) ∧ i (z' + e) - i (z + e) = i z' - i z)
    {A r : ℤ} (hR : A + |r| ≤ R) {X : Set (ℤ × ℤ)} {z₀ w : ℤ × ℤ} {d : ℤ}
    (hX : ∀ q ∈ X, q ∈ box A ∧ Clean p i Br q d) (hw : w ∈ box r) (hd : 0 ≤ d)
    (hp : p (z₀ + w) = p z₀) (hi : i (z₀ + w) - i z₀ = d) {q : ℤ × ℤ} (hq : Reach X z₀ q) :
    p (q + w) = p q ∧ i (q + w) - i q = d := by
  have hAR : A ≤ R := by have := abs_nonneg r; omega
  have hAr : A + r ≤ R := by have := le_abs_self r; omega
  induction hq with
  | refl => exact ⟨hp, hi⟩
  | @tail q q' _ hqq ih =>
    obtain ⟨hadj, hqX, hq'X⟩ := hqq
    have hq'e : q + (q' - q) = q' := by abel
    have hqb := (hX q hqX).1
    have hq'b := (hX q' hq'X).1
    have h2 : q + w + (q' - q) = q' + w := by abel
    have := hshift q (q + w) (q' - q) (by rwa [hq'e]) (box_mono hAR hqb)
      (add_mem_box hqb hw hAr) (by rw [hq'e]; exact box_mono hAR hq'b)
      (by rw [h2]; exact add_mem_box hq'b hw hAr) ih.1.symm (by omega)
      ((hX q hqX).2.mono p i Br (by omega))
    rw [hq'e, h2] at this
    exact ⟨this.1.symm, by omega⟩

end Propagation

/-! ### A staircase along a vector -/

/-- The numbers of steps along the two axes after `k` steps of the staircase towards a vector with
coordinates of absolute values `a` and `b`. -/
def stairs (a b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 =>
    if a = 0 ∨ a * (stairs a b k).2 < b * (stairs a b k).1 then
      ((stairs a b k).1, (stairs a b k).2 + 1)
    else ((stairs a b k).1 + 1, (stairs a b k).2)

/-- The staircase makes `k` steps in all and stays within `max a b` of the line through the
origin and `(a, b)`. -/
theorem stairs_spec (a b k : ℕ) : (stairs a b k).1 + (stairs a b k).2 = k ∧
    a * (stairs a b k).2 ≤ b * (stairs a b k).1 + a ∧
    b * (stairs a b k).1 ≤ a * (stairs a b k).2 + b ∧
    (a = 0 → (stairs a b k).1 = 0) ∧
    (0 < a → a * (stairs a b k).2 < b * (stairs a b k).1 + a) := by
  induction k with
  | zero => simp [stairs]
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    simp only [stairs]
    by_cases hc : a = 0 ∨ a * (stairs a b k).2 < b * (stairs a b k).1
    · simp only [if_pos hc]
      refine ⟨by omega, ?_, ?_, h4, ?_⟩
      · rcases hc with hc | hc
        · simp [hc]
        · rw [Nat.mul_succ]; omega
      · rcases hc with hc | hc
        · simp [h4 hc]
        · rw [Nat.mul_succ]; omega
      · intro ha
        rcases hc with hc | hc
        · omega
        · rw [Nat.mul_succ]; omega
    · simp only [if_neg hc]
      push Not at hc
      refine ⟨by omega, ?_, ?_, fun ha => absurd ha hc.1, fun ha => ?_⟩
      · rw [Nat.mul_succ]; omega
      · rw [Nat.mul_succ]; omega
      · have := h5 ha
        rw [Nat.mul_succ]
        omega

/-- After `a + b` steps the staircase is at `(a, b)`. -/
theorem stairs_length (a b : ℕ) : stairs a b (a + b) = (a, b) := by
  obtain ⟨h1, -, h3, h4, h5⟩ := stairs_spec a b (a + b)
  rcases Nat.eq_zero_or_pos a with ha | ha
  · exact Prod.ext (by rw [h4 ha, ha]) (by have := h4 ha; simp only at *; omega)
  · have h5' := h5 ha
    generalize stairs a b (a + b) = s at *
    obtain ⟨x, y⟩ := s
    simp only at *
    have e1 : (a : ℤ) * y - b * x = (a + b) * (y - b) := by
      have : (x : ℤ) = a + b - y := by omega
      rw [this]; ring
    have l1 : (a : ℤ) * y < b * x + a := by exact_mod_cast h5'
    have l2 : (b : ℤ) * x ≤ a * y + b := by exact_mod_cast h3
    have u1 : (y : ℤ) - b < 1 := by
      by_contra hc
      nlinarith
    have u2 : -1 < (y : ℤ) - b := by
      by_contra hc
      nlinarith
    exact Prod.ext (by simp only; omega) (by simp only; omega)

/-- The staircase is periodic. -/
theorem stairs_add (a b k : ℕ) :
    stairs a b (a + b + k) = (a + (stairs a b k).1, b + (stairs a b k).2) := by
  induction k with
  | zero => simp [stairs, stairs_length]
  | succ k ih =>
    have hiff : (a * (b + (stairs a b k).2) < b * (a + (stairs a b k).1)) =
        (a * (stairs a b k).2 < b * (stairs a b k).1) := by
      rw [mul_add, mul_add, mul_comm b a, Nat.add_lt_add_iff_left]
    rw [← add_assoc]
    simp only [stairs, ih, hiff]
    split_ifs <;> simp [add_assoc]

/-- The staircase moves in one direction only. -/
theorem stairs_mono (a b : ℕ) {k l : ℕ} (h : k ≤ l) :
    (stairs a b k).1 ≤ (stairs a b l).1 ∧ (stairs a b k).2 ≤ (stairs a b l).2 := by
  induction h with
  | refl => simp
  | @step m _ ih =>
    simp only [stairs]
    split_ifs <;> omega

/-- A point moves by one step of the staircase to an adjacent point. -/
theorem adj_stairs (a b k : ℕ) {sx sy : ℤ} (hx : sx = 1 ∨ sx = -1) (hy : sy = 1 ∨ sy = -1)
    (c : ℤ × ℤ) :
    Adj (c + (sx * (stairs a b k).1, sy * (stairs a b k).2))
      (c + (sx * (stairs a b (k + 1)).1, sy * (stairs a b (k + 1)).2)) := by
  generalize hs : stairs a b k = s
  have hor : stairs a b (k + 1) = (s.1, s.2 + 1) ∨ stairs a b (k + 1) = (s.1 + 1, s.2) := by
    rw [stairs, hs]
    split_ifs <;> simp
  rcases hor with h | h <;> rw [h] <;> simp only [Adj, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    Nat.cast_add, Nat.cast_one]
  · rcases hy with rfl | rfl <;> omega
  · rcases hx with rfl | rfl <;> omega

/-- For `v ≠ 0` and a small set `T` of integers there is a point `a` on one of the axes through
`(x₀, y₀)` and a staircase through `a` with period `v` along which `det (v, ·)` avoids `T`. -/
theorem exists_staircase_avoiding {h : ℕ} {v : ℤ × ℤ} (hv : v ∈ box (h : ℤ)) (hv0 : v ≠ 0)
    {x₀ y₀ : ℤ} (hx₀ : |x₀| ≤ (h : ℤ)) (hy₀ : |y₀| ≤ (h : ℤ)) (T : Finset ℤ)
    (hT : T.card ≤ h) :
    ∃ a : ℤ × ℤ, (∃ t, |t| ≤ (h : ℤ) ∧ (a = (t, y₀) ∨ a = (x₀, t))) ∧
      ∃ n, ∃ f : ℕ → ℤ × ℤ, f n = a ∧ (∀ k, f (n + k) = f k + v) ∧
        (∀ k, Adj (f k) (f (k + 1))) ∧
        (∀ k ≤ 3 * n, f k ∈ box (3 * (h : ℤ)) ∧
          f k - (v.1 / 2, v.2 / 2) ∈ box ((5 * (h : ℤ) + 2) / 2)) ∧
        ∀ k, v.1 * (f k).2 - v.2 * (f k).1 ∉ T := by
  -- the axis that is most transversal to `v`
  set axis : ℤ → ℤ × ℤ := fun t => if |v.1| ≤ |v.2| then (t, y₀) else (x₀, t) with haxis
  set D : ℤ := if |v.1| ≤ |v.2| then -v.2 else v.1 with hD
  set c₀ : ℤ := v.1 * (axis 0).2 - v.2 * (axis 0).1 with hc₀
  have hline : ∀ t, v.1 * (axis t).2 - v.2 * (axis t).1 = c₀ + D * t := by
    intro t
    simp only [hc₀, hD, haxis]
    split_ifs <;> ring
  have hDabs : |v.1| ≤ |D| ∧ |v.2| ≤ |D| := by
    rw [hD]
    split_ifs with hle
    · simp [abs_neg, hle]
    · simp [le_of_lt (not_le.1 hle)]
  have hD0 : D ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hDabs
    exact hv0 (Prod.ext (abs_eq_zero.1 (le_antisymm hDabs.1 (abs_nonneg _)))
      (abs_eq_zero.1 (le_antisymm hDabs.2 (abs_nonneg _))))
  set sx : ℤ := if v.1 < 0 then -1 else 1 with hsx
  set sy : ℤ := if v.2 < 0 then -1 else 1 with hsy
  -- a value of `det (v, ·)` rules out the two places of the axis within a half-open interval
  set X := T.biUnion fun b =>
    if 0 < sx * sy * D then
      Finset.Icc (sx * sy * (b - c₀) / |D|) (sx * sy * (b - c₀) / |D| + 1)
    else Finset.Icc (-(sx * sy * (b - c₀) / |D|) - 1) (-(sx * sy * (b - c₀) / |D|)) with hX
  have hXcard : X.card ≤ 2 * h := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ 2 ?_).trans ?_)
    · intro b _; split_ifs <;> rw [Int.card_Icc] <;> omega
    · rw [smul_eq_mul]; omega
  obtain ⟨t, ht, htX⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := X) (t := Finset.Icc (-(h : ℤ)) h) (by rw [Int.card_Icc]; omega)
  rw [Finset.mem_Icc] at ht
  set a := axis t with ha
  have hv1 : v.1 = sx * v.1.natAbs := by rw [hsx]; split_ifs <;> omega
  have hv2 : v.2 = sy * v.2.natAbs := by rw [hsy]; split_ifs <;> omega
  have hsx1 : sx = 1 ∨ sx = -1 := by rw [hsx]; split_ifs <;> simp
  have hsy1 : sy = 1 ∨ sy = -1 := by rw [hsy]; split_ifs <;> simp
  set f : ℕ → ℤ × ℤ := fun k => a - v + (sx * (stairs v.1.natAbs v.2.natAbs k).1,
    sy * (stairs v.1.natAbs v.2.natAbs k).2) with hf
  refine ⟨a, ⟨t, abs_le.2 ht, ?_⟩, v.1.natAbs + v.2.natAbs, f, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ha, haxis]
    split_ifs <;> simp
  · simp only [hf, stairs_length]
    rw [← hv1, ← hv2]
    simp
  · intro k
    simp only [hf, stairs_add]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Nat.cast_add]
    · linear_combination -hv1
    · linear_combination -hv2
  · exact fun k => adj_stairs _ _ k hsx1 hsy1 _
  · intro k hk
    have hm := stairs_mono v.1.natAbs v.2.natAbs hk
    rw [show 3 * (v.1.natAbs + v.2.natAbs) = (v.1.natAbs + v.2.natAbs) +
      ((v.1.natAbs + v.2.natAbs) + (v.1.natAbs + v.2.natAbs)) by ring, stairs_add, stairs_add,
      stairs_length] at hm
    simp only at hm
    rw [mem_box] at hv
    rw [mem_box, mem_box]
    simp only [hf, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    have hab : |a.1| ≤ (h : ℤ) ∧ |a.2| ≤ (h : ℤ) := by
      simp only [ha, haxis]
      split_ifs <;> simp [abs_le.2 ht, hx₀, hy₀]
    simp only [abs_le] at hv hab ⊢
    generalize stairs v.1.natAbs v.2.natAbs k = q at hm
    rcases hsx1 with hs | hs <;> rcases hsy1 with hs' | hs' <;>
      simp only [hs, hs', one_mul, neg_one_mul] at hv1 hv2 ⊢ <;> omega
  · intro k hb
    apply htX
    refine Finset.mem_biUnion.2 ⟨_, hb, ?_⟩
    obtain ⟨-, -, h3, h4, h5⟩ := stairs_spec v.1.natAbs v.2.natAbs k
    set q := stairs v.1.natAbs v.2.natAbs k
    set b := v.1 * (f k).2 - v.2 * (f k).1 with hbdef
    have hs2 : sx * sy * (sx * sy) = 1 := by
      rcases hsx1 with hs | hs <;> rcases hsy1 with hs' | hs' <;> simp [hs, hs']
    have e1 : sx * sy * (b - c₀) - sx * sy * D * t =
        (v.1.natAbs : ℤ) * q.2 - (v.2.natAbs : ℤ) * q.1 := by
      have := hline t
      rw [← ha] at this
      simp only [hbdef, hf, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
      linear_combination (sx * sy) * this + (sx * sy * sy * (q.2 : ℤ)) * hv1
        - (sx * sy * sx * (q.1 : ℤ)) * hv2
        + ((v.1.natAbs : ℤ) * q.2 - (v.2.natAbs : ℤ) * q.1) * hs2
    have hlow : -|D| ≤ (v.1.natAbs : ℤ) * q.2 - (v.2.natAbs : ℤ) * q.1 := by
      have l3 : (v.2.natAbs : ℤ) * q.1 ≤ (v.1.natAbs : ℤ) * q.2 + v.2.natAbs := by
        exact_mod_cast h3
      have : (v.2.natAbs : ℤ) ≤ |D| := by rw [Int.natCast_natAbs]; exact hDabs.2
      linarith
    have hhigh : (v.1.natAbs : ℤ) * q.2 - (v.2.natAbs : ℤ) * q.1 < |D| := by
      rcases Nat.eq_zero_or_pos v.1.natAbs with h0 | h0
      · simp [h0, h4 h0, hD0]
      · have l5 : (v.1.natAbs : ℤ) * q.2 < (v.2.natAbs : ℤ) * q.1 + v.1.natAbs := by
          exact_mod_cast h5 h0
        have : (v.1.natAbs : ℤ) ≤ |D| := by rw [Int.natCast_natAbs]; exact hDabs.1
        linarith
    rw [← e1] at hlow hhigh
    have hG : sx * sy * D = |D| ∨ sx * sy * D = -|D| := by
      rcases abs_choice D with e | e <;>
        rcases hsx1 with hs | hs <;> rcases hsy1 with hs' | hs' <;> simp [hs, hs', e]
    have hDpos : 0 < |D| := abs_pos.2 hD0
    have hdiv := Int.mul_ediv_add_emod (sx * sy * (b - c₀)) |D|
    have h0 := Int.emod_nonneg (sx * sy * (b - c₀)) hDpos.ne'
    have h1 := Int.emod_lt_of_pos (sx * sy * (b - c₀)) hDpos
    generalize sx * sy * (b - c₀) / |D| = Q at hdiv ⊢
    generalize sx * sy * (b - c₀) % |D| = ρ at hdiv h0 h1
    generalize sx * sy * D = G at hlow hhigh hG ⊢
    rcases hG with rfl | rfl
    · rw [if_pos hDpos, Finset.mem_Icc]
      have a₁ : |D| * -1 < |D| * (t - Q) := by linarith
      have a₂ : |D| * (t - Q) < |D| * 2 := by linarith
      have := lt_of_mul_lt_mul_left a₁ hDpos.le
      have := lt_of_mul_lt_mul_left a₂ hDpos.le
      omega
    · rw [if_neg (by linarith), Finset.mem_Icc]
      have a₁ : |D| * -2 < |D| * (t + Q) := by linarith
      have a₂ : |D| * (t + Q) < |D| * 1 := by linarith
      have := lt_of_mul_lt_mul_left a₁ hDpos.le
      have := lt_of_mul_lt_mul_left a₂ hDpos.le
      omega

/-- Along an interval all of whose points lie in `S`, any two points are joined in `S`. -/
theorem reach_of_segment {S : Set (ℤ × ℤ)} {A : ℤ} (g : ℤ → ℤ × ℤ)
    (hS : ∀ x, |x| ≤ A → g x ∈ S) (hg : ∀ x, Adj (g x) (g (x + 1))) {x y : ℤ} (hx : |x| ≤ A)
    (hy : |y| ≤ A) : Reach S (g x) (g y) := by
  have key : ∀ {x y : ℤ}, |x| ≤ A → |y| ≤ A → x ≤ y → Reach S (g x) (g y) := by
    intro x y hx hy hxy
    rw [abs_le] at hx hy
    have := reach_of_sequence (S := S) (fun k : ℕ => g (x + k)) (y - x).toNat
      (fun k hk => hS _ (abs_le.2 ⟨by omega, by omega⟩))
      (fun k _ => by
        show Adj (g (x + (k : ℤ))) (g (x + ((k + 1 : ℕ) : ℤ)))
        rw [show x + ((k + 1 : ℕ) : ℤ) = x + k + 1 by omega]
        exact hg _)
      (y - x).toNat le_rfl
    simp only [Nat.cast_zero, add_zero] at this
    rwa [show x + (((y - x).toNat : ℕ) : ℤ) = y by omega] at this
  rcases le_total x y with hle | hle
  · exact key hx hy hle
  · exact (key hy hx hle).symm

end LowDimensionalTopology.EuclideanWindow
