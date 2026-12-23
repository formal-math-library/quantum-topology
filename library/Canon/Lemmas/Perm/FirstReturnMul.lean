import Canon.Lemmas.Perm.FirstReturn

/-!
# Cycles of a permutation times one supported on a subset

Let `f` be a first-return map of `W` along an injection `ι : Y → X` and let `g` be a permutation of
`X` that fixes every point outside the image and restricts to `g'`.  Then `f * g'` is a first-return
map of `W * g`, so the cycles of `W * g` are those of `f * g'` and the cycles of `W` that miss the
image.

* `Equiv.Perm.card_cycles_mul_of_first_return`: this count of cycles.
-/

namespace Equiv.Perm

variable {X Y : Type*} [Finite X]

/-- A class of points of one cycle misses the values of a map exactly when no power of the
permutation takes its points to a value. -/
theorem forall_mk_ne_iff (W : Perm X) (ι : Y → X) (x : X) :
    (∀ y, Quotient.mk (SameCycle.setoid W) x ≠ Quotient.mk (SameCycle.setoid W) (ι y)) ↔
      ∀ i : ℕ, (W ^ i) x ∉ Set.range ι := by
  constructor
  · rintro h i ⟨y, hy⟩
    refine h y (Quotient.sound (show W.SameCycle x (ι y) from ?_))
    rw [hy]
    exact sameCycle_pow_right.2 (SameCycle.refl _ _)
  · intro h y hy
    obtain ⟨i, hi⟩ := (show W.SameCycle x (ι y) from Quotient.exact hy).exists_nat_pow_eq
    exact h i ⟨y, hi.symm⟩

omit [Finite X] in
/-- A permutation that is the identity outside a set changes nothing on a cycle missing the
set. -/
theorem mul_pow_apply_of_forall_notMem (W g : Perm X) (S : Set X) (hg : ∀ x, x ∉ S → g x = x)
    (x : X) (h : ∀ i : ℕ, (W ^ i) x ∉ S) (i : ℕ) : ((W * g) ^ i) x = (W ^ i) x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', mul_apply, ih, mul_apply, hg _ (h i), pow_succ', mul_apply]

/-- Let `f` be a first-return map of `W` along the injection `ι`, and let `g` fix the points
outside the image of `ι` and restrict to `g'`.  The cycles of `W * g` are as many as those of
`f * g'` and the cycles of `W` that miss the image together. -/
theorem card_cycles_mul_of_first_return (W g : Perm X) (f g' : Perm Y) (ι : Y → X)
    (hι : Function.Injective ι) (hg : ∀ x, x ∉ Set.range ι → g x = x)
    (hg' : ∀ y, g (ι y) = ι (g' y))
    (hfr : ∀ y, ∃ n : ℕ, 0 < n ∧ (W ^ n) (ι y) = ι (f y) ∧
      ∀ i : ℕ, 0 < i → i < n → (W ^ i) (ι y) ∉ Set.range ι) :
    Nat.card (Quotient (SameCycle.setoid (W * g))) =
      Nat.card (Quotient (SameCycle.setoid (f * g'))) +
        Nat.card {q : Quotient (SameCycle.setoid W) //
          ∀ y, q ≠ Quotient.mk (SameCycle.setoid W) (ι y)} := by
  have : Finite Y := Finite.of_injective ι hι
  have hfr' : ∀ y, ∃ n : ℕ, 0 < n ∧ ((W * g) ^ n) (ι y) = ι ((f * g') y) ∧
      ∀ i : ℕ, 0 < i → i < n → ((W * g) ^ i) (ι y) ∉ Set.range ι := by
    intro y
    obtain ⟨n, hn0, hn, hlt⟩ := hfr (g' y)
    have key : ∀ i : ℕ, i < n → ((W * g) ^ (i + 1)) (ι y) = (W ^ (i + 1)) (ι (g' y)) := by
      intro i
      induction i with
      | zero => intro; simp [hg']
      | succ i ih =>
        intro hi
        rw [pow_succ', mul_apply, ih (by omega), mul_apply,
          hg _ (hlt _ (Nat.succ_pos i) (by omega)), pow_succ' W (i + 1), mul_apply]
    refine ⟨n, hn0, ?_, fun i hi0 hin => ?_⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [key m (by omega), hn, mul_apply]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [key j (by omega)]
      exact hlt _ hi0 hin
  have hsame : ∀ a b, (f * g').SameCycle a b ↔ (W * g).SameCycle (ι a) (ι b) := by
    refine fun a b => ⟨fun h => ?_, sameCycle_of_first_return _ _ ι hι hfr' a b⟩
    refine SameCycle.rel_of_forall_rel_apply (r := fun a b => (W * g).SameCycle (ι a) (ι b))
      ⟨fun a => SameCycle.refl _ _, fun h => h.symm, fun h h' => h.trans h'⟩ (fun c => ?_) h
    obtain ⟨n, -, hn, -⟩ := hfr' c
    rw [← hn]
    exact sameCycle_pow_right.2 (SameCycle.refl _ _)
  have hH : ∀ x, (∀ i : ℕ, ((W * g) ^ i) x ∉ Set.range ι) →
      ∀ i : ℕ, (W ^ i) x = ((W * g) ^ i) x := by
    intro x h i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', mul_apply, ih, pow_succ' (W * g), mul_apply, mul_apply, hg _ (h i)]
  rw [Setoid.card_quotient_eq_add_card_not_range (SameCycle.setoid (W * g))
    (SameCycle.setoid (f * g')) ι hsame, add_right_inj]
  have hW : ∀ q : {q : Quotient (SameCycle.setoid W) //
      ∀ y, q ≠ Quotient.mk (SameCycle.setoid W) (ι y)}, ∀ i : ℕ, (W ^ i) q.1.out ∉ Set.range ι :=
    fun q => (forall_mk_ne_iff W ι _).1 (by rw [Quotient.out_eq]; exact q.2)
  have hout : ∀ q : {q : Quotient (SameCycle.setoid W) //
      ∀ y, q ≠ Quotient.mk (SameCycle.setoid W) (ι y)},
      ∀ y, Quotient.mk (SameCycle.setoid (W * g)) q.1.out ≠
        Quotient.mk (SameCycle.setoid (W * g)) (ι y) := fun q =>
    (forall_mk_ne_iff (W * g) ι _).2 fun i => by
      rw [mul_pow_apply_of_forall_notMem W g _ hg _ (hW q)]
      exact hW q i
  symm
  refine Nat.card_eq_of_bijective (fun q => ⟨_, hout q⟩) ⟨?_, ?_⟩
  · intro p q h
    obtain ⟨i, hi⟩ := (show (W * g).SameCycle p.1.out q.1.out from
      Quotient.exact (congrArg Subtype.val h)).exists_nat_pow_eq
    rw [mul_pow_apply_of_forall_notMem W g _ hg _ (hW p)] at hi
    apply Subtype.ext
    rw [← Quotient.out_eq p.1, ← Quotient.out_eq q.1, ← hi]
    exact Quotient.sound (show W.SameCycle _ _ from sameCycle_pow_right.2 (SameCycle.refl _ _))
  · rintro ⟨q, hq⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    have hx := (forall_mk_ne_iff (W * g) ι x).1 hq
    have hx' : ∀ y, Quotient.mk (SameCycle.setoid W) x ≠
        Quotient.mk (SameCycle.setoid W) (ι y) :=
      (forall_mk_ne_iff W ι x).2 fun i => by rw [hH x hx i]; exact hx i
    refine ⟨⟨_, hx'⟩, Subtype.ext (Quotient.sound (show (W * g).SameCycle _ _ from ?_))⟩
    obtain ⟨i, hi⟩ := (show W.SameCycle x (Quotient.mk (SameCycle.setoid W) x).out from
      (Quotient.mk_out (s := SameCycle.setoid W) x).symm).exists_nat_pow_eq
    rw [hH x hx i] at hi
    show (W * g).SameCycle (Quotient.mk (SameCycle.setoid W) x).out x
    rw [← hi]
    exact (sameCycle_pow_right.2 (SameCycle.refl _ _)).symm

end Equiv.Perm
