/-
Reduction of a vector by moves of a symplectic family.
-/
import Canon.Lemmas.StableMappingClass.TorelliAbelianisation.PlaneSpan
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-!
# Every plane has its value in the span

The moves of a symplectic family that keep `SpansPlanes` reduce the coordinates of a vector by
Euclid's algorithm until one is left.  Hence the value of every plane lies in the span.

## Main results

* `StableMappingClass.TorelliAbelianisation.PlaneLaw.mem_of_spansPlanes`
-/

noncomputable section

namespace StableMappingClass.TorelliAbelianisation

variable {ι H V : Type*} [AddCommGroup H] [Module ℤ H] [AddCommGroup V]
  {ω : LinearMap.BilinForm ℤ H} {X : H → H → V}

/-- The sum of the absolute values of the pairings of `x` with a family. -/
def pairingNorm [Fintype ι] (ω : LinearMap.BilinForm ℤ H) (e f : ι → H) (x : H) : ℕ :=
  ∑ i, ((ω x (e i)).natAbs + (ω x (f i)).natAbs)

/-- A symplectic family, spanning into `M`, that agrees with `e`, `f` outside `s`. -/
structure Reachable (M : AddSubgroup V) (ω : LinearMap.BilinForm ℤ H) (X : H → H → V)
    (s : Set ι) (e f e' f' : ι → H) : Prop where
  family : IsSymplecticFamily ω e' f'
  spans : SpansPlanes M ω X e' f'
  off : ∀ k ∉ s, e' k = e k ∧ f' k = f k

namespace PlaneLaw

variable [Fintype ι] [DecidableEq ι] (hX : PlaneLaw ω X) {e f e' f' : ι → H} {M : AddSubgroup V}
  (hth : ∀ i j : ι, ∃ k, i ≠ k ∧ j ≠ k) {s : Set ι}

include hX hth

omit [Fintype ι] in
/-- A quarter turn inside `s` stays reachable and exchanges the two pairings. -/
theorem reachable_turn (h : Reachable M ω X s e f e' f') {i : ι} (hi : i ∈ s) :
    Reachable M ω X s e f (Function.update e' i (f' i)) (Function.update f' i (-e' i)) where
  family := h.family.turn hX.isAlt i
  spans := hX.spansPlanes_turn hth h.family h.spans i (h.family.turn hX.isAlt i)
  off k hk := by
    have hki : k ≠ i := fun e => hk (e ▸ hi)
    simpa [hki] using h.off k hk

/-- Quarter turns of one pair change neither the norm nor the other pairs, and bring either
pairing of that pair to the second place, or to the first, with either sign. -/
theorem exists_turns (h : Reachable M ω X s e f e' f') {i : ι} (hi : i ∈ s) (x : H) :
    let Q : (ι → H) → (ι → H) → Prop := fun e'' f'' => Reachable M ω X s e f e'' f'' ∧
      pairingNorm ω e'' f'' x = pairingNorm ω e' f' x ∧ ∀ k ≠ i, e'' k = e' k ∧ f'' k = f' k
    (∃ e'' f'', Q e'' f'' ∧ ω x (e'' i) = ω x (f' i) ∧ ω x (f'' i) = -ω x (e' i)) ∧
    (∃ e'' f'', Q e'' f'' ∧ ω x (e'' i) = -ω x (e' i) ∧ ω x (f'' i) = -ω x (f' i)) ∧
      ∃ e'' f'', Q e'' f'' ∧ ω x (e'' i) = -ω x (f' i) ∧ ω x (f'' i) = ω x (e' i) := by
  intro Q
  have step : ∀ {a b : ι → H}, Q a b → ∃ a' b', Q a' b' ∧ ω x (a' i) = ω x (b i) ∧
      ω x (b' i) = -ω x (a i) := by
    intro a b ⟨hr, hn, ho⟩
    refine ⟨_, _, ⟨hX.reachable_turn hth hr hi, hn ▸ ?_, fun k hk => by simpa [hk] using ho k hk⟩,
      by simp, by simp⟩
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases eq_or_ne k i with rfl | hk
    · simp [add_comm]
    · simp [hk]
  obtain ⟨a, b, h1, ha, hb⟩ := step (a := e') (b := f') ⟨h, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  obtain ⟨a', b', h2, ha', hb'⟩ := step h1
  obtain ⟨a'', b'', h3, ha'', hb''⟩ := step h2
  exact ⟨⟨a, b, h1, ha, hb⟩, ⟨a', b', h2, by rw [ha', hb], by rw [hb', ha]⟩,
    ⟨a'', b'', h3, by rw [ha'', hb', ha], by rw [hb'', ha', hb, neg_neg]⟩⟩

/-- Euclid's step in one pair. -/
theorem exists_lt_of_both (h : Reachable M ω X s e f e' f') {i : ι} (hi : i ∈ s) (x : H)
    (he : ω x (e' i) ≠ 0) (hf : ω x (f' i) ≠ 0) :
    ∃ e'' f'', Reachable M ω X s e f e'' f'' ∧
      pairingNorm ω e'' f'' x < pairingNorm ω e' f' x := by
  obtain ⟨a, b, ⟨hr, hn, -⟩, hle, ha⟩ : ∃ a b, (Reachable M ω X s e f a b ∧
      pairingNorm ω a b x = pairingNorm ω e' f' x ∧ ∀ k ≠ i, a k = e' k ∧ b k = f' k) ∧
      (ω x (a i)).natAbs ≤ (ω x (b i)).natAbs ∧ ω x (a i) ≠ 0 := by
    rcases le_total (ω x (e' i)).natAbs (ω x (f' i)).natAbs with hle | hle
    · exact ⟨e', f', ⟨h, rfl, fun _ _ => ⟨rfl, rfl⟩⟩, hle, he⟩
    · obtain ⟨⟨a, b, hq, ha, hb⟩, -⟩ := hX.exists_turns hth h hi x
      exact ⟨a, b, hq, by rw [ha, hb, Int.natAbs_neg]; exact hle, by rwa [ha]⟩
  rw [← hn]
  obtain ⟨t, ht, hlt⟩ : ∃ t : ℤ, (t = 1 ∨ t = -1) ∧
      (ω x (b i) + t * ω x (a i)).natAbs < (ω x (b i)).natAbs := by
    by_cases hs : 0 ≤ ω x (a i) ↔ 0 ≤ ω x (b i)
    · exact ⟨-1, .inr rfl, by omega⟩
    · exact ⟨1, .inl rfl, by omega⟩
  have hu : b i + t • a i = b i + a i ∨ b i + t • a i = b i + -a i := by
    rcases ht with rfl | rfl
    · left
      rw [one_zsmul]
    · right
      rw [neg_one_zsmul]
  refine ⟨a, Function.update b i (b i + t • a i), ⟨hr.family.shear hX.isAlt i t,
    hX.spansPlanes_shear hth hr.family hr.spans i hu (hr.family.shear hX.isAlt i t),
    fun k hk => ?_⟩, ?_⟩
  · have hki : k ≠ i := fun e => hk (e ▸ hi)
    simpa [hki] using hr.off k hk
  · refine Finset.sum_lt_sum (fun k _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · rcases eq_or_ne k i with rfl | hk
      · simpa using hlt.le
      · simp [hk]
    · simpa using hlt

/-- Euclid's step between two pairs with one pairing each. -/
theorem exists_lt_of_two (h : Reachable M ω X s e f e' f') {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (hij : i ≠ j) (x : H)
    (hi1 : ω x (e' i) = 0 ∨ ω x (f' i) = 0) (hj1 : ω x (e' j) = 0 ∨ ω x (f' j) = 0)
    (hi2 : ω x (e' i) ≠ 0 ∨ ω x (f' i) ≠ 0) (hj2 : ω x (e' j) ≠ 0 ∨ ω x (f' j) ≠ 0) :
    ∃ e'' f'', Reachable M ω X s e f e'' f'' ∧
      pairingNorm ω e'' f'' x < pairingNorm ω e' f' x := by
  wlog hle : (ω x (e' j)).natAbs + (ω x (f' j)).natAbs ≤
      (ω x (e' i)).natAbs + (ω x (f' i)).natAbs generalizing i j
  · exact this hj hi hij.symm hj1 hi1 hj2 hi2 (by omega)
  obtain ⟨a, b, ⟨hr, hn, ho⟩, hai, hbi⟩ : ∃ a b, (Reachable M ω X s e f a b ∧
      pairingNorm ω a b x = pairingNorm ω e' f' x ∧ ∀ k ≠ i, a k = e' k ∧ b k = f' k) ∧
      ω x (a i) = 0 ∧ (ω x (b i)).natAbs = (ω x (e' i)).natAbs + (ω x (f' i)).natAbs := by
    rcases hi1 with h0 | h0
    · exact ⟨e', f', ⟨h, rfl, fun _ _ => ⟨rfl, rfl⟩⟩, h0, by simp [h0]⟩
    · obtain ⟨⟨a, b, hq, ha, hb⟩, -⟩ := hX.exists_turns hth h hi x
      exact ⟨a, b, hq, by rw [ha, h0], by simp [hb, h0]⟩
  obtain ⟨hej, hfj⟩ := ho j hij.symm
  obtain ⟨c, d, ⟨hr', hn', ho'⟩, hdj, hlt⟩ : ∃ c d, (Reachable M ω X s e f c d ∧
      pairingNorm ω c d x = pairingNorm ω a b x ∧ ∀ k ≠ j, c k = a k ∧ d k = b k) ∧
      ω x (d j) = 0 ∧ (ω x (b i) + -ω x (c j)).natAbs < (ω x (b i)).natAbs := by
    obtain ⟨⟨a1, b1, hq1, ha1, hb1⟩, ⟨a2, b2, hq2, ha2, hb2⟩, a3, b3, hq3, ha3, hb3⟩ :=
      hX.exists_turns hth hr hj x
    simp only [hej, hfj] at ha1 hb1 ha2 hb2 ha3 hb3
    rcases hj1 with h0 | h0
    · have hne := hj2.resolve_left (not_not.2 h0)
      by_cases hs : 0 ≤ ω x (f' j) ↔ 0 ≤ ω x (b i)
      · exact ⟨a1, b1, hq1, by simp [hb1, h0], by omega⟩
      · exact ⟨a3, b3, hq3, by simp [hb3, h0], by omega⟩
    · have hne := hj2.resolve_right (not_not.2 h0)
      by_cases hs : 0 ≤ ω x (e' j) ↔ 0 ≤ ω x (b i)
      · exact ⟨a, b, ⟨hr, rfl, fun _ _ => ⟨rfl, rfl⟩⟩, by rwa [hfj], by rw [hej]; omega⟩
      · exact ⟨a2, b2, hq2, by simp [hb2, h0], by omega⟩
  obtain ⟨hci, hdi⟩ := ho' i hij
  rw [← hn, ← hn']
  refine ⟨c, _, ⟨hr'.family.mix hX.isAlt hij, hX.spansPlanes_mix hth hr'.family hr'.spans
    (hr'.family.mix hX.isAlt hij) hij (by simp [hij]) (by simp)
    (fun k hki hkj => by simp [hki, hkj]), fun k hk => ?_⟩, ?_⟩
  · have hki : k ≠ i := fun e => hk (e ▸ hi)
    have hkj : k ≠ j := fun e => hk (e ▸ hj)
    simpa [hki, hkj] using hr'.off k hk
  · refine Finset.sum_lt_sum (fun k _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · rcases eq_or_ne k j with rfl | hkj
      · simp [hci, hai, hdj]
      · rcases eq_or_ne k i with rfl | hki
        · simpa [hij, hdi] using hlt.le
        · simp [hki, hkj]
    · simpa [hij, hdi] using hlt

/-- A vector has at most one nonzero pairing inside `s` for some reachable family. -/
theorem exists_reduced (hf : IsSymplecticFamily ω e f) (hM : SpansPlanes M ω X e f) (s : Set ι)
    (x : H) : ∃ e' f', Reachable M ω X s e f e' f' ∧
      (∀ k ∈ s, ω x (e' k) = 0 ∨ ω x (f' k) = 0) ∧
      ∀ k ∈ s, ∀ l ∈ s, k ≠ l → (ω x (e' k) ≠ 0 ∨ ω x (f' k) ≠ 0) →
        ω x (e' l) = 0 ∧ ω x (f' l) = 0 := by
  classical
  have hex : ∃ n e' f', Reachable M ω X s e f e' f' ∧ pairingNorm ω e' f' x = n :=
    ⟨_, e, f, ⟨hf, hM, fun _ _ => ⟨rfl, rfl⟩⟩, rfl⟩
  obtain ⟨e', f', hr, hn⟩ := Nat.find_spec hex
  have hmin : ∀ e'' f'', Reachable M ω X s e f e'' f'' →
      ¬ pairingNorm ω e'' f'' x < pairingNorm ω e' f' x := fun e'' f'' h hlt =>
    Nat.find_min hex (hn ▸ hlt) ⟨e'', f'', h, rfl⟩
  have h1 : ∀ k ∈ s, ω x (e' k) = 0 ∨ ω x (f' k) = 0 := fun k hk => by
    by_contra hne
    push Not at hne
    obtain ⟨e'', f'', h, hlt⟩ := hX.exists_lt_of_both hth hr hk x hne.1 hne.2
    exact hmin _ _ h hlt
  refine ⟨e', f', hr, h1, fun k hk l hl hkl hne => ?_⟩
  by_contra hl'
  obtain ⟨e'', f'', h, hlt⟩ := hX.exists_lt_of_two hth hr hk hl hkl x (h1 k hk) (h1 l hl) hne
    (not_and_or.1 hl')
  exact hmin _ _ h hlt

omit hth in
omit [Fintype ι] [DecidableEq ι] in
/-- Adding multiples of the first vector does not change the value of a plane. -/
theorem plane_add_zsmul {a b : H} (h : ω a b = 1) (k : ℤ) : X a (b + k • a) = X a b := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_zsmul, one_zsmul, ← add_assoc,
      hX.shear _ _ (by simp [h, hX.isAlt.self_eq_zero]), ih]
  | pred n ih =>
    have e : b + (-(n : ℤ) - 1) • a + a = b + -(n : ℤ) • a := by
      rw [sub_zsmul, one_zsmul]
      abel
    rw [← hX.shear a (b + (-(n : ℤ) - 1) • a) (by simp [h, hX.isAlt.self_eq_zero]), e, ih]

omit hth in
omit [Fintype ι] [DecidableEq ι] in
/-- The value of a plane sheared by multiples of a member of an orthogonal pair. -/
theorem plane_add_zsmul_orth {a b c d p q : H} (F : SixFrame ω a b c d p q) (ha : X a b ∈ M)
    (hg : pairValue ω X a c ∈ M) (k : ℤ) : X a (b + k • c) ∈ M := by
  have v := F.values hX.isAlt
  induction k using Int.induction_on with
  | zero => simpa using ha
  | succ n ih =>
    have e : b + ((n : ℤ) + 1) • c = b + (n : ℤ) • c + c := by
      rw [add_zsmul, one_zsmul, add_assoc]
    have h := hX.pairValue_eq F.framePair (b' := b + (n : ℤ) • c) (by simp [v]) (by simp [v])
    rw [e, show X a (b + (n : ℤ) • c + c) = pairValue ω X a c + X a (b + (n : ℤ) • c) by
      rw [h, add_assoc (X a (b + (n : ℤ) • c + c)), hX.add_self, add_zero]]
    exact M.add_mem hg ih
  | pred n ih =>
    have e : b + (-(n : ℤ) - 1) • c + c = b + -(n : ℤ) • c := by
      rw [sub_zsmul, one_zsmul]
      abel
    have h := hX.pairValue_eq F.framePair (b' := b + (-(n : ℤ) - 1) • c) (by simp [v]) (by simp [v])
    rw [e] at h
    rw [show X a (b + (-(n : ℤ) - 1) • c) = X a (b + -(n : ℤ) • c) + pairValue ω X a c by
      rw [h, ← add_assoc, hX.add_self, zero_add]]
    exact M.add_mem ih hg

/-- The value of every plane lies in a subgroup that spans the planes of one family. -/
theorem mem_of_spansPlanes (hf : IsSymplecticFamily ω e f) (hM : SpansPlanes M ω X e f) {a b : H}
    (hab : ω a b = 1) : X a b ∈ M := by
  have hω := hX.isAlt
  obtain ⟨e₁, f₁, h₁, hone, hsingle⟩ := hX.exists_reduced hth hf hM Set.univ a
  obtain ⟨i, hi⟩ : ∃ i, ω a (e₁ i) ≠ 0 ∨ ω a (f₁ i) ≠ 0 := by
    by_contra h
    push Not at h
    have := h₁.family.complete a h
    simp [this] at hab
  obtain ⟨e₂, f₂, ⟨h₂, -, ho₂⟩, hzero⟩ : ∃ e₂ f₂, (Reachable M ω X Set.univ e f e₂ f₂ ∧
      pairingNorm ω e₂ f₂ a = pairingNorm ω e₁ f₁ a ∧
        ∀ k ≠ i, e₂ k = e₁ k ∧ f₂ k = f₁ k) ∧ ω a (e₂ i) = 0 := by
    rcases hone i trivial with h | h
    · exact ⟨e₁, f₁, ⟨h₁, rfl, fun _ _ => ⟨rfl, rfl⟩⟩, h⟩
    · obtain ⟨⟨a', b', hq, ha, -⟩, -⟩ := hX.exists_turns hth h₁ (Set.mem_univ i) a
      exact ⟨a', b', hq, by rw [ha, h]⟩
  obtain ⟨n, han⟩ : ∃ n : ℤ, a = n • e₂ i := by
    refine ⟨ω a (f₂ i), sub_eq_zero.1 (h₂.family.complete _ fun k => ?_)⟩
    rcases eq_or_ne k i with rfl | hk
    · simp [hzero, h₂.family.self, hω.self_eq_zero]
    · obtain ⟨h1, h2⟩ := hsingle i trivial k trivial hk.symm hi
      rw [← (ho₂ k hk).1] at h1
      rw [← (ho₂ k hk).2] at h2
      simp [h1, h2, h₂.family.left_left, h₂.family.left_right i k hk.symm]
  obtain ⟨e₃, f₃, h₃, ha⟩ : ∃ e₃ f₃, Reachable M ω X Set.univ e f e₃ f₃ ∧ a = e₃ i := by
    have hn : n * ω (e₂ i) b = 1 := by simpa [han] using hab
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hn with hn1 | hn1
    · exact ⟨e₂, f₂, h₂, by simp [han, hn1]⟩
    · exact ⟨_, _, hX.reachable_turn hth (hX.reachable_turn hth h₂ (Set.mem_univ i))
        (Set.mem_univ i), by simp [han, hn1]⟩
  subst ha
  set w := b - f₃ i - ω b (f₃ i) • e₃ i with hw
  obtain ⟨e₄, f₄, h₄, hone', hsingle'⟩ :=
    hX.exists_reduced hth h₃.family h₃.spans {i}ᶜ w
  obtain ⟨he, hfi⟩ := h₄.off i (by simp)
  have hsr := h₃.family.right_left hω
  have hb1 : ω b (e₃ i) = -1 := by rw [← hω.neg_eq, hab]
  have hwi : ω w (e₄ i) = 0 ∧ ω w (f₄ i) = 0 := by
    simp [hw, he, hfi, hb1, hsr.1, h₃.family.self, hω.self_eq_zero]
  have key : X (e₄ i) (f₄ i + w) ∈ M := by
    by_cases hall : ∀ k, ω w (e₄ k) = 0 ∧ ω w (f₄ k) = 0
    · rw [h₄.family.complete w hall, add_zero]
      exact h₄.spans.plane i
    · push Not at hall
      obtain ⟨k, hk⟩ := hall
      have hki : k ≠ i := by
        rintro rfl
        exact hk hwi.1 hwi.2
      have hne : ω w (e₄ k) ≠ 0 ∨ ω w (f₄ k) ≠ 0 :=
        (em (ω w (e₄ k) = 0)).elim (fun h => .inr (hk h)) .inl
      obtain ⟨l, c, hc, hwc⟩ : ∃ (l : ℤ) (c : H), (c = e₄ k ∨ c = f₄ k) ∧ w = l • c := by
        rcases hone' k hki with h | h
        · refine ⟨ω w (f₄ k), e₄ k, .inl rfl, sub_eq_zero.1 (h₄.family.complete _ fun m => ?_)⟩
          rcases eq_or_ne m k with rfl | hmk
          · simp [h, h₄.family.self, hω.self_eq_zero]
          · rcases eq_or_ne m i with rfl | hmi
            · simp [hwi, h₄.family.left_left, h₄.family.left_right k m hki]
            · simp [hsingle' k hki m hmi hmk.symm hne, h₄.family.left_left,
                h₄.family.left_right k m hmk.symm]
        · refine ⟨-ω w (e₄ k), f₄ k, .inr rfl, sub_eq_zero.1 (h₄.family.complete _ fun m => ?_)⟩
          have hsr' := h₄.family.right_left hω
          rcases eq_or_ne m k with rfl | hmk
          · simp [h, hsr'.1, hω.self_eq_zero]
          · rcases eq_or_ne m i with rfl | hmi
            · simp [hwi, h₄.family.right_right, hsr'.2 k m hki]
            · simp [hsingle' k hki m hmi hmk.symm hne, h₄.family.right_right,
                hsr'.2 k m hmk.symm]
      obtain ⟨m, him, hkm⟩ := hth i k
      obtain ⟨d, F'⟩ := h₄.family.exists_sixFrame hω hc hki hkm him
      rw [hwc]
      exact hX.plane_add_zsmul_orth (F'.swap hω) (h₄.spans.plane i)
        (hX.pairValue_mem hth h₄.family h₄.spans hki.symm (.inl rfl) hc) l
  rw [he, hfi] at key
  have hb : b = f₃ i + w + ω b (f₃ i) • e₃ i := by rw [hw]; abel
  rw [hb, hX.plane_add_zsmul (by simp [hw, hab, h₃.family.self, hω.self_eq_zero])]
  exact key

end PlaneLaw

end StableMappingClass.TorelliAbelianisation
