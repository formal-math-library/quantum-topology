import Canon.Other.Proofs.Lemmas.FiniteType.LieWeight.Contraction

/-!
# The sign of rearranging homogeneous elements

Two rankings of the same homogeneous elements differ by the Koszul signs of the pairs which they
order differently. This sign is multiplicative, and it can be computed block by block.
-/

namespace Canon.FiniteType

variable {R : Type*} [CommRing R] {α β γ δ : Type*}

theorem koszulSign_add_left (i j k : ZMod 2) :
    koszulSign R (i + j) k = koszulSign R i k * koszulSign R j k := by
  rcases zmod_two_eq i with rfl | rfl <;> rcases zmod_two_eq j with rfl | rfl <;>
    rcases zmod_two_eq k with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 from rfl]

theorem koszulSign_add_right (i j k : ZMod 2) :
    koszulSign R i (j + k) = koszulSign R i j * koszulSign R i k := by
  rw [koszulSign_comm, koszulSign_add_left, koszulSign_comm j, koszulSign_comm k]

theorem koszulSign_sum_left (S : Finset α) (f : α → ZMod 2) (k : ZMod 2) :
    koszulSign R (∑ x ∈ S, f x) k = ∏ x ∈ S, koszulSign R (f x) k := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, koszulSign_add_left, ih]

theorem koszulSign_sum_right (S : Finset α) (k : ZMod 2) (f : α → ZMod 2) :
    koszulSign R k (∑ x ∈ S, f x) = ∏ x ∈ S, koszulSign R k (f x) := by
  rw [koszulSign_comm, koszulSign_sum_left]
  exact Finset.prod_congr rfl fun x _ => koszulSign_comm _ _

/-- A double product only depends on the products over the two orders of each pair and on the
diagonal. -/
theorem prod_prod_eq_of_pair {M : Type*} [CommMonoid M] (S : Finset α) {f g : α → α → M}
    (hne : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → f a b * f b a = g a b * g b a)
    (hd : ∀ a ∈ S, f a a = g a a) :
    ∏ a ∈ S, ∏ b ∈ S, f a b = ∏ a ∈ S, ∏ b ∈ S, g a b := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    have h : ∀ h : α → α → M, ∏ x ∈ insert a S, ∏ y ∈ insert a S, h x y =
        h a a * (∏ x ∈ S, h a x * h x a) * ∏ x ∈ S, ∏ y ∈ S, h x y := fun h => by
      simp only [Finset.prod_insert ha, Finset.prod_mul_distrib]
      ac_rfl
    rw [h f, h g, ih (fun x hx y hy => hne x (Finset.mem_insert_of_mem hx) y
        (Finset.mem_insert_of_mem hy)) fun x hx => hd x (Finset.mem_insert_of_mem hx),
      hd a (Finset.mem_insert_self a S), Finset.prod_congr rfl fun x hx => hne a
        (Finset.mem_insert_self a S) x (Finset.mem_insert_of_mem hx) fun e => ha (e ▸ hx)]

variable [Fintype α] [LinearOrder β] [LinearOrder γ] [LinearOrder δ]

/-- The Koszul sign of rearranging homogeneous elements with parities `s` from the order given by
`π` to the order given by `π'`: one sign for each pair that is ordered differently. -/
def orderSign (R : Type*) [CommRing R] (π : α → β) (π' : α → γ) (s : α → ZMod 2) : R :=
  ∏ x, ∏ y, if π x < π y ∧ π' y < π' x then koszulSign R (s x) (s y) else 1

@[simp] theorem orderSign_self (π : α → β) (s : α → ZMod 2) : orderSign R π π s = 1 :=
  Finset.prod_eq_one fun _ _ => Finset.prod_eq_one fun _ _ =>
    if_neg fun h => lt_asymm h.1 h.2

theorem orderSign_comm (π : α → β) (π' : α → γ) (s : α → ZMod 2) :
    orderSign R π π' s = orderSign R π' π s := by
  rw [orderSign, Finset.prod_comm]
  exact Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun y _ =>
    if_congr and_comm (koszulSign_comm _ _) rfl

theorem orderSign_mul_self (π : α → β) (π' : α → γ) (s : α → ZMod 2) :
    orderSign R π π' s * orderSign R π π' s = 1 := by
  simp only [orderSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun x _ => Finset.prod_eq_one fun y _ => ?_
  split_ifs
  · exact koszulSign_mul_self _ _
  · exact one_mul _

theorem orderSign_comp {α' : Type*} [Fintype α'] (e : α' ≃ α) (π : α → β) (π' : α → γ)
    (s : α → ZMod 2) : orderSign R (π ∘ e) (π' ∘ e) (s ∘ e) = orderSign R π π' s := by
  unfold orderSign
  rw [← e.prod_comp]
  exact Finset.prod_congr rfl fun x _ => e.prod_comp fun y =>
    if π (e x) < π y ∧ π' y < π' (e x) then koszulSign R (s (e x)) (s y) else 1

/-- The sign of rearranging is multiplicative. -/
theorem orderSign_mul {π : α → β} {π' : α → γ} {π'' : α → δ} (h : Function.Injective π)
    (h' : Function.Injective π') (h'' : Function.Injective π'') (s : α → ZMod 2) :
    orderSign R π π' s * orderSign R π' π'' s = orderSign R π π'' s := by
  simp only [orderSign, ← Finset.prod_mul_distrib]
  refine prod_prod_eq_of_pair Finset.univ (fun a _ b _ hab => ?_) fun a _ => by simp
  have hk := koszulSign_mul_self (R := R) (s a) (s b)
  rw [koszulSign_comm (s b) (s a)]
  rcases lt_or_gt_of_ne (h.ne hab) with h₁ | h₁ <;>
    rcases lt_or_gt_of_ne (h'.ne hab) with h₂ | h₂ <;>
    rcases lt_or_gt_of_ne (h''.ne hab) with h₃ | h₃ <;>
    simp [h₁, h₂, h₃, h₁.not_gt, h₂.not_gt, h₃.not_gt, hk]

/-- The sign of rearranging whole blocks, with rearrangements inside the blocks: blocks `x` and `y`
are ordered by `ρ` and `ρ'`. -/
theorem orderSign_blocks {ι : Type*} [Fintype ι] [DecidableEq ι] {β' γ' : Type*} [LinearOrder β']
    [LinearOrder γ'] {π : α → β} {π' : α → γ} (bl : α → ι) (ρ : ι → β') (ρ' : ι → γ')
    (hπ : ∀ x y, bl x ≠ bl y → (π x < π y ↔ ρ (bl x) < ρ (bl y)))
    (hπ' : ∀ x y, bl x ≠ bl y → (π' x < π' y ↔ ρ' (bl x) < ρ' (bl y))) (s : α → ZMod 2) :
    orderSign R π π' s =
      orderSign R ρ ρ' (fun b => ∑ x with bl x = b, s x) *
        ∏ b, ∏ x with bl x = b, ∏ y with bl y = b,
          if π x < π y ∧ π' y < π' x then koszulSign R (s x) (s y) else 1 := by
  have h : ∀ b : ι, ∀ x : α, bl x = b →
      (∏ y, if π x < π y ∧ π' y < π' x then koszulSign R (s x) (s y) else 1) =
        (∏ b', if ρ b < ρ b' ∧ ρ' b' < ρ' b
            then koszulSign R (s x) (∑ y with bl y = b', s y) else 1) *
          ∏ y with bl y = b, if π x < π y ∧ π' y < π' x then koszulSign R (s x) (s y) else 1 := by
    rintro _ x rfl
    rw [← Finset.prod_fiberwise Finset.univ bl,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ (bl x)), mul_comm]
    congr 1
    rw [← Finset.prod_erase (a := bl x) Finset.univ (by simp)]
    refine Finset.prod_congr rfl fun b' hb' => ?_
    have hne : b' ≠ bl x := Finset.ne_of_mem_erase hb'
    rw [Finset.prod_congr rfl (g := fun y => if ρ (bl x) < ρ b' ∧ ρ' b' < ρ' (bl x)
      then koszulSign R (s x) (s y) else 1) fun y hy => if_congr (by
        obtain rfl := (Finset.mem_filter.1 hy).2
        exact and_congr (hπ x y hne.symm) (hπ' y x hne)) rfl rfl]
    split_ifs
    · exact (koszulSign_sum_right _ _ _).symm
    · exact Finset.prod_const_one
  have h' : ∀ b : ι, ∏ x with bl x = b,
      (∏ y, if π x < π y ∧ π' y < π' x then koszulSign R (s x) (s y) else 1) =
        (∏ b', if ρ b < ρ b' ∧ ρ' b' < ρ' b
            then koszulSign R (∑ x with bl x = b, s x) (∑ y with bl y = b', s y) else 1) *
          ∏ x with bl x = b, ∏ y with bl y = b,
            if π x < π y ∧ π' y < π' x then koszulSign R (s x) (s y) else 1 := by
    intro b
    rw [Finset.prod_congr rfl fun x hx => h b x (Finset.mem_filter.1 hx).2,
      Finset.prod_mul_distrib, Finset.prod_comm]
    congr 1
    refine Finset.prod_congr rfl fun b' _ => ?_
    split_ifs
    · exact (koszulSign_sum_left _ _ _).symm
    · exact Finset.prod_const_one
  calc orderSign R π π' s
      = ∏ b, ∏ x with bl x = b,
          (∏ y, if π x < π y ∧ π' y < π' x then koszulSign R (s x) (s y) else 1) :=
        (Finset.prod_fiberwise Finset.univ bl _).symm
    _ = _ := by rw [Finset.prod_congr rfl fun b _ => h' b, Finset.prod_mul_distrib]; rfl

/-- When both rankings agree inside the blocks, only the rearrangement of the blocks gives a
sign. -/
theorem orderSign_blocks_of_agree {ι : Type*} [Fintype ι] [DecidableEq ι] {β' γ' : Type*}
    [LinearOrder β'] [LinearOrder γ'] {π : α → β} {π' : α → γ} (bl : α → ι) (ρ : ι → β')
    (ρ' : ι → γ') (hπ : ∀ x y, bl x ≠ bl y → (π x < π y ↔ ρ (bl x) < ρ (bl y)))
    (hπ' : ∀ x y, bl x ≠ bl y → (π' x < π' y ↔ ρ' (bl x) < ρ' (bl y)))
    (hsame : ∀ x y, bl x = bl y → π x < π y → π' x < π' y) (s : α → ZMod 2) :
    orderSign R π π' s = orderSign R ρ ρ' (fun b => ∑ x with bl x = b, s x) := by
  rw [orderSign_blocks bl ρ ρ' hπ hπ' s, Finset.prod_eq_one, mul_one]
  intro b _
  refine Finset.prod_eq_one fun x hx => Finset.prod_eq_one fun y hy => if_neg fun h => ?_
  exact lt_asymm h.2 (hsame x y ((Finset.mem_filter.1 hx).2.trans
    (Finset.mem_filter.1 hy).2.symm) h.1)

/-- Blocks of even total parity move freely. -/
theorem orderSign_eq_one_of_blocks {ι : Type*} [Fintype ι] [DecidableEq ι] {β' γ' : Type*}
    [LinearOrder β'] [LinearOrder γ'] {ρ : ι → β'} {ρ' : ι → γ'} {S : ι → ZMod 2} (b₀ : ι)
    (hS : ∀ b ≠ b₀, S b = 0) : orderSign R ρ ρ' S = 1 := by
  refine Finset.prod_eq_one fun x _ => Finset.prod_eq_one fun y _ => ?_
  split_ifs with h
  · rcases eq_or_ne x b₀ with rfl | hx
    · rw [hS y fun e => by simp [e] at h, koszulSign_zero_right]
    · rw [hS x hx, koszulSign_zero_left]
  · rfl

/-- The sign only depends on the two orders. -/
theorem orderSign_congr {β₁ γ₁ : Type*} [LinearOrder β₁] [LinearOrder γ₁] {π : α → β} {π' : α → γ}
    {π₁ : α → β₁} {π₁' : α → γ₁} (h : ∀ x y, π x < π y ↔ π₁ x < π₁ y)
    (h' : ∀ x y, π' x < π' y ↔ π₁' x < π₁' y) (s : α → ZMod 2) :
    orderSign R π π' s = orderSign R π₁ π₁' s :=
  Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun y _ =>
    if_congr (and_congr (h x y) (h' y x)) rfl rfl

/-- The pairs inside one block, as a sign of rearranging that block. -/
theorem prod_fiber_eq_orderSign {ι : Type*} [DecidableEq ι] {η : Type*} [Fintype η] (bl : α → ι)
    (b : ι) (φ : η → α) (hφ : Function.Injective φ) (hb : ∀ x, bl x = b ↔ ∃ y, φ y = x)
    (π : α → β) (π' : α → γ) (s : α → ZMod 2) :
    (∏ x with bl x = b, ∏ y with bl y = b,
      if π x < π y ∧ π' y < π' x then koszulSign R (s x) (s y) else 1) =
      orderSign R (π ∘ φ) (π' ∘ φ) (s ∘ φ) := by
  classical
  have h : Finset.univ.filter (fun x => bl x = b) = Finset.univ.image φ := by
    ext x
    simp [hb]
  simp only [h, Finset.prod_image hφ.injOn]
  rfl

/-- Exchanging two neighbours costs the sign of the two. -/
theorem orderSign_swap [DecidableEq α] {π : α → β} {a c : α}
    (hac : π a < π c) (hbetween : ∀ z, ¬(π a < π z ∧ π z < π c)) (s : α → ZMod 2) :
    orderSign R π (π ∘ Equiv.swap a c) s = koszulSign R (s a) (s c) := by
  have hne : a ≠ c := fun h => by simp [h] at hac
  have key : ∀ x y, π x < π y ∧ π (Equiv.swap a c y) < π (Equiv.swap a c x) → x = a ∧ y = c := by
    rintro x y ⟨h₁, h₂⟩
    by_cases hxa : x = a
    · subst hxa
      by_cases hyc : y = c
      · exact ⟨rfl, hyc⟩
      · have hya : y ≠ x := fun e => by simp [e] at h₁
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hya hyc] at h₂
        exact absurd ⟨h₁, h₂⟩ (hbetween y)
    · by_cases hxc : x = c
      · subst hxc
        have hya : y ≠ a := fun e => lt_asymm hac (e ▸ h₁)
        have hyx : y ≠ x := fun e => by simp [e] at h₁
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hya hyx] at h₂
        exact absurd (h₁.trans h₂) hac.not_gt
      · rw [Equiv.swap_apply_of_ne_of_ne hxa hxc] at h₂
        by_cases hya : y = a
        · subst hya
          rw [Equiv.swap_apply_left] at h₂
          exact absurd (h₂.trans h₁) hac.not_gt
        · by_cases hyc : y = c
          · subst hyc
            rw [Equiv.swap_apply_right] at h₂
            exact absurd ⟨h₂, h₁⟩ (hbetween x)
          · rw [Equiv.swap_apply_of_ne_of_ne hya hyc] at h₂
            exact absurd h₂ h₁.not_gt
  rw [orderSign, Finset.prod_eq_single a, Finset.prod_eq_single c]
  · simp [hac]
  · exact fun y _ hy => if_neg fun h => hy (key a y h).2
  · simp
  · exact fun x _ hx => Finset.prod_eq_one fun y _ => if_neg fun h => hx (key x y h).1
  · simp

end Canon.FiniteType
