/-
Sums of functions over the characters of three lines on a torus.
-/
import Canon.Lemmas.Walker.CorrectionSum.Slide
import Canon.Lemmas.Walker.CorrectionSum.TurnSquares
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.GroupTheory.Index

/-!
# Sums over three lines of characters

Two characters `α`, `β` of a commutative group `A` with finite kernels and a one-parameter subgroup
on which both turn forwards are given, together with an element `ε` of order two with `α ε = -1`.
Functions on the elements over `α = 1`, over `β = 1` and over `α β = 1` that agree under sliding
have sums that add up.  If they agree up to the area swept by the slide, the sums differ by a
multiple of the difference of the orders of the two kernels.

## Main results

* `ComparisonTheorems.Walker.SlideData.card_ker_mul`: the orders of the kernels are in the ratio of the
  rates at which `β` and `α` turn.
* `ComparisonTheorems.Walker.SlideData.finsum_add_finsum`: sums of functions that agree under sliding.
* `ComparisonTheorems.Walker.SlideData.finsum_add_finsum_eq`: sums of functions that agree up to areas.
-/

open Real Set

noncomputable section

namespace ComparisonTheorems.Walker

variable {A : Type*} [CommGroup A]

/-- The order of the kernel of a character that turns at the rate `p` along a one-parameter
subgroup `E` with image `T`. -/
theorem card_ker_eq_orderOf_mul_index {γ : A →* Circle} {E : Multiplicative ℝ →* A} {p : ℝ}
    (hp : 0 < p) (hγ : ∀ t, γ (E (.ofAdd t)) = Circle.exp (2 * π * (p * t))) :
    Nat.card γ.ker = orderOf (E (.ofAdd (1 / p))) * E.range.index := by
  have h1 : E (.ofAdd (1 / p)) ∈ γ.ker := by
    rw [MonoidHom.mem_ker, hγ, mul_one_div_cancel hp.ne', mul_one, Circle.exp_two_pi]
  have htop : γ.ker ⊔ E.range = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have h2 : x * (E (.ofAdd (turn (γ x) / p)))⁻¹ ∈ γ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hγ, mul_div_cancel₀ _ hp.ne', exp_turn,
        mul_inv_cancel]
    have h3 : E (.ofAdd (turn (γ x) / p)) ∈ E.range := ⟨_, rfl⟩
    simpa using Subgroup.mul_mem_sup h2 h3
  have hz : E.range.subgroupOf γ.ker = Subgroup.zpowers ⟨_, h1⟩ := by
    ext ⟨x, hx⟩
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨t, rfl⟩ := Multiplicative.ofAdd.surjective t
      rw [MonoidHom.mem_ker, hγ, Circle.exp_eq_one] at hx
      obtain ⟨n, hn⟩ := hx
      have hn : p * t = n := mul_left_cancel₀ two_pi_pos.ne' (by linarith)
      refine ⟨n, Subtype.ext ?_⟩
      rw [SubgroupClass.coe_zpow, ← map_zpow, ← ofAdd_zsmul, zsmul_eq_mul, ← hn,
        mul_one_div, mul_div_cancel_left₀ _ hp.ne']
    · rintro ⟨n, hn⟩
      exact ⟨.ofAdd (1 / p) ^ n, by rw [map_zpow]; exact congrArg Subtype.val hn⟩
  rw [← Subgroup.relIndex_top_right, ← htop, Subgroup.relIndex_sup_right,
    ← Subgroup.card_mul_index (E.range.subgroupOf γ.ker), hz, Nat.card_zpowers,
    Subgroup.orderOf_mk, ← hz, Subgroup.relIndex]

/-- The order of an element of a one-parameter subgroup along which a character turns at the
rate `q`. -/
theorem orderOf_mul_le {γ : A →* Circle} {E : Multiplicative ℝ →* A} {p q : ℝ} (hp : 0 < p)
    (hq : 0 < q) (hγ : ∀ t, γ (E (.ofAdd t)) = Circle.exp (2 * π * (q * t)))
    (h : 0 < orderOf (E (.ofAdd (1 / p)))) :
    orderOf (E (.ofAdd (1 / q))) * p ≤ orderOf (E (.ofAdd (1 / p))) * q := by
  set m := orderOf (E (.ofAdd (1 / p)))
  have h1 : E (.ofAdd (m / p)) = 1 := by
    rw [← pow_orderOf_eq_one (E (.ofAdd (1 / p))), ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul,
      mul_one_div]
  have h2 := hγ (m / p)
  rw [h1, map_one, eq_comm, Circle.exp_eq_one] at h2
  obtain ⟨k, hk⟩ := h2
  have hk : q * (m / p) = k := mul_left_cancel₀ two_pi_pos.ne' (by linarith)
  have hk0 : 0 < k := by
    have : (0 : ℝ) < m := by exact_mod_cast h
    exact_mod_cast hk ▸ (by positivity : 0 < q * (m / p))
  lift k to ℕ using hk0.le
  have h3 : E (.ofAdd (1 / q)) ^ k = 1 := by
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, ← h1]
    congr 2
    rw [mul_one_div, div_eq_iff hq.ne', mul_comm, hk, Int.cast_natCast]
  have h4 : (orderOf (E (.ofAdd (1 / q))) : ℝ) ≤ k := by
    exact_mod_cast orderOf_le_of_pow_eq_one (by exact_mod_cast hk0) h3
  rw [Int.cast_natCast] at hk
  rw [← hk] at h4
  calc _ ≤ q * (m / p) * p := mul_le_mul_of_nonneg_right h4 hp.le
    _ = m * q := by field_simp

namespace SlideData

variable {α β : A →* Circle} {E : ℝ → A} {p q : ℝ} {ε : A} (h : SlideData α β E p q ε)
include h

/-- The numbers of elements over `α = 1` and over `β = 1` are in the ratio of the rates. -/
theorem card_ker_mul [Finite α.ker] [Finite β.ker] :
    (Nat.card β.ker : ℝ) * p = Nat.card α.ker * q := by
  let e : Multiplicative ℝ →* A :=
    { toFun := fun t => E t.toAdd, map_one' := h.zero, map_mul' := fun s t => h.add _ _ }
  have ha := card_ker_eq_orderOf_mul_index (E := e) h.left_pos h.left
  have hb := card_ker_eq_orderOf_mul_index (E := e) h.right_pos h.right
  have ha0 := Nat.pos_of_mul_pos_right (ha ▸ Nat.card_pos (α := α.ker))
  have hb0 := Nat.pos_of_mul_pos_right (hb ▸ Nat.card_pos (α := β.ker))
  have h1 := orderOf_mul_le (E := e) h.left_pos h.right_pos h.right ha0
  have h2 := orderOf_mul_le (E := e) h.right_pos h.left_pos h.left hb0
  rw [ha, hb, Nat.cast_mul, Nat.cast_mul, mul_right_comm, le_antisymm h1 h2, mul_right_comm]

/-- There are finitely many elements over `α β = 1` if there are finitely many over `α = 1` and over
`β = 1`. -/
theorem finite_mul_eq_one [Finite α.ker] [Finite β.ker] : {χ | α χ * β χ = 1}.Finite := by
  have h1 := h.bijOn_right.finite_iff_finite.2 (toFinite (β.ker : Set A))
  have h2 := h.bijOn_left.finite_iff_finite.2 (toFinite (α.ker : Set A))
  exact (h1.union h2).subset fun χ hχ => (em _).imp (⟨hχ, ·⟩) (⟨hχ, ·⟩)

/-- A sum over `α β = 1` cut into sums over `β = 1` and over `α = 1`. -/
theorem finsum_add_finsum [Finite α.ker] [Finite β.ker] {M : Type*} [AddCommMonoid M]
    {f g k : A → M}
    (hg : ∀ χ, α χ * β χ = 1 → turn (α χ) ∈ Ioc (-(q / (2 * (p + q)))) (q / (2 * (p + q))) →
      g (χ * E (turn (α χ) / q)) = f χ)
    (hk : ∀ χ, α χ * β χ = 1 → turn (α χ) ∉ Ioc (-(q / (2 * (p + q)))) (q / (2 * (p + q))) →
      k (χ * E (-(turn (-α χ) / p)) * ε) = f χ) :
    ∑ᶠ χ ∈ {χ | β χ = 1}, g χ + ∑ᶠ χ ∈ {χ | α χ = 1}, k χ = ∑ᶠ χ ∈ {χ | α χ * β χ = 1}, f χ := by
  rw [← finsum_mem_inter_add_sdiff {χ | turn (α χ) ∈ Ioc (-(q / (2 * (p + q)))) (q / (2 * (p + q)))}
      h.finite_mul_eq_one]
  exact congrArg₂ _ (finsum_mem_eq_of_bijOn _ h.bijOn_right fun χ hχ => (hg χ hχ.1 hχ.2).symm).symm
    (finsum_mem_eq_of_bijOn _ h.bijOn_left fun χ hχ => (hk χ hχ.1 hχ.2).symm).symm

/-- The numbers of values of `β` over `α = 1` and of `α` over `β = 1` are in the ratio of the
rates. -/
theorem card_range_mul [Finite α.ker] [Finite β.ker] :
    (Nat.card (α.comp β.ker.subtype).range : ℝ) * p =
      Nat.card (β.comp α.ker.subtype).range * q := by
  have h1 : ∀ γ δ : A →* Circle, Nat.card (γ.ker ⊓ δ.ker : Subgroup A) *
      Nat.card (γ.comp δ.ker.subtype).range = Nat.card δ.ker := fun γ δ => by
    rw [MonoidHom.range_comp, Subgroup.range_subtype, ← Subgroup.relIndex_ker,
      ← Subgroup.inf_relIndex_right, ← Subgroup.relIndex_bot_left,
      Subgroup.relIndex_mul_relIndex _ _ _ bot_le inf_le_right, Subgroup.relIndex_bot_left]
  have h2 := h.card_ker_mul
  rw [← h1 α β, ← h1 β α, inf_comm] at h2
  have : Finite (β.ker ⊓ α.ker : Subgroup A) :=
    Finite.of_injective _ (Subgroup.inclusion_injective (inf_le_left : β.ker ⊓ α.ker ≤ β.ker))
  have h3 : (Nat.card (β.ker ⊓ α.ker : Subgroup A) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.card_pos.ne'
  push_cast at h2
  exact mul_left_cancel₀ h3 (by linarith)

/-- The squares of the turns over `β = 1` and over `α = -1`. -/
theorem sum_turn_sq_sub [Fintype α.ker] [Fintype β.ker] :
    q * ∑ ψ : β.ker, turn (α ψ) ^ 2 - p * ∑ ψ : α.ker, turn (-β (ψ * ε)) ^ 2 =
      (p + q) * (Nat.card β.ker - Nat.card α.ker) / 12 := by
  have hp := h.left_pos
  have hq := h.right_pos
  have h1 := h.card_ker_mul
  have h2 := h.card_range_mul
  have hε : β ε = 1 ∨ β ε = -1 := by
    have h3 : β ε * β ε = 1 := by rw [← map_mul, h.sq, map_one]
    have h4 : (β ε : ℂ) * β ε = 1 := by simpa using congrArg Subtype.val h3
    exact (mul_self_eq_one_iff.1 h4).imp (fun h => Circle.ext (by simpa using h)) fun h =>
      Circle.ext (by simpa using h)
  have ha := card_range_pos (β.comp α.ker.subtype)
  have hb := card_range_pos (α.comp β.ker.subtype)
  simp only [Nat.card_eq_fintype_card (α := α.ker), Nat.card_eq_fintype_card (α := β.ker)] at h1 ⊢
  have key : ∀ κ : ℝ, ∑ ψ : β.ker, turn (α ψ) ^ 2 = Fintype.card β.ker *
        (1 + κ / (Nat.card (α.comp β.ker.subtype).range : ℝ) ^ 2) / 12 →
      ∑ ψ : α.ker, turn (-β (ψ * ε)) ^ 2 = Fintype.card α.ker *
        (1 + κ / (Nat.card (β.comp α.ker.subtype).range : ℝ) ^ 2) / 12 →
      q * ∑ ψ : β.ker, turn (α ψ) ^ 2 - p * ∑ ψ : α.ker, turn (-β (ψ * ε)) ^ 2 =
        (p + q) * (Fintype.card β.ker - Fintype.card α.ker) / 12 := fun κ h3 h4 => by
    have ha' : (0 : ℝ) < Nat.card (β.comp α.ker.subtype).range := by exact_mod_cast ha
    rw [h3, h4, eq_div_of_mul_eq hp.ne' h1, eq_div_of_mul_eq hp.ne' h2]
    field_simp
    ring
  by_cases hδ : ∃ ψ : β.ker, α ψ = -1
  · obtain ⟨δ, hδ⟩ := hδ
    refine key 2 (sum_turn_sq_of_mem (α.comp β.ker.subtype) hδ) ?_
    rcases hε with h3 | h3
    · simp only [map_mul, h3, mul_one]
      exact sum_turn_neg_sq (β.comp α.ker.subtype)
    · simp only [map_mul, h3, mul_neg_one, neg_neg]
      have h4 : (δ : A) * ε ∈ α.ker := by
        rw [MonoidHom.mem_ker, map_mul, hδ, h.left_eps, neg_mul_neg, mul_one]
      refine sum_turn_sq_of_mem (β.comp α.ker.subtype) (ψ₀ := ⟨_, h4⟩) ?_
      simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, map_mul, h3, mul_neg_one, neg_inj]
      exact δ.2
  · push Not at hδ
    have h3 := hε.resolve_left fun h3 => hδ ⟨ε, h3⟩ h.left_eps
    refine key (-1) ((sum_turn_sq_of_forall_ne (α.comp β.ker.subtype) hδ).trans ?_) ?_
    · ring
    · simp only [map_mul, h3, mul_neg_one, neg_neg]
      refine (sum_turn_sq_of_forall_ne (β.comp α.ker.subtype)
        fun ψ hψ => hδ ⟨ψ * ε, ?_⟩ ?_).trans ?_
      · rw [MonoidHom.mem_ker, map_mul, h3, show β ψ = -1 from hψ, neg_mul_neg, mul_one]
      · rw [map_mul, ψ.2, h.left_eps, one_mul]
      · ring

omit h in
/-- The inverse of an element over `α β = 1` lies over `α β = 1`. -/
theorem map_inv_mul_map_inv {χ : A} (hχ : α χ * β χ = 1) : α χ⁻¹ * β χ⁻¹ = 1 := by
  rw [map_inv, map_inv, ← mul_inv, hχ, inv_one]

/-- An odd function has sum zero over the elements over `α β = 1`. -/
theorem finsum_eq_zero_of_odd [Finite α.ker] [Finite β.ker] {e : A → ℝ}
    (he : ∀ χ, e χ⁻¹ = -e χ) : ∑ᶠ χ ∈ {χ | α χ * β χ = 1}, e χ = 0 := by
  have h1 : ∑ᶠ χ ∈ {χ | α χ * β χ = 1}, -e χ = ∑ᶠ χ ∈ {χ | α χ * β χ = 1}, e χ :=
    finsum_mem_eq_of_bijOn (·⁻¹) (InvOn.bijOn (f' := (·⁻¹)) ⟨fun χ _ => inv_inv χ,
      fun χ _ => inv_inv χ⟩ (fun _ => map_inv_mul_map_inv) fun _ => map_inv_mul_map_inv)
      fun χ _ => (he χ).symm
  rw [finsum_mem_neg_distrib _ h.finite_mul_eq_one] at h1
  linarith

/-- **Sums over three lines.**  Functions on the elements over `α = 1`, `β = 1` and `α β = 1` that
differ by the given quadratic terms under sliding have sums that differ by a multiple of the
difference of the numbers of elements.  For an element that slides to `α = -1`, `β = 1`, it is
enough that the sum of the two relations holds. -/
theorem finsum_add_finsum_eq [Finite α.ker] [Finite β.ker] {f g k : A → ℝ} (σ : ℝ)
    (hf : ∀ χ, α χ * β χ = 1 → f χ⁻¹ = f χ) (hg : ∀ χ, β χ = 1 → g χ⁻¹ = g χ)
    (hk : ∀ χ, α χ = 1 → k χ⁻¹ = k χ)
    (hfg : ∀ χ, α χ * β χ = 1 → 0 ≤ turn (α χ) → turn (α χ) < q / (2 * (p + q)) →
      g (χ * E (turn (α χ) / q)) = f χ + σ * turn (α χ) ^ 2 * ((p + q) / q))
    (hfk : ∀ χ, α χ * β χ = 1 → q / (2 * (p + q)) < turn (α χ) →
      k (χ * E ((1 / 2 - turn (α χ)) / p) * ε) =
        f χ - σ * (1 / 2 - turn (α χ)) ^ 2 * ((p + q) / p))
    (hv : ∀ χ, α χ * β χ = 1 → turn (α χ) = q / (2 * (p + q)) →
      g (χ * E (1 / (2 * (p + q)))) + k (χ * E (1 / (2 * (p + q))) * ε) =
        2 * f χ + σ * (q - p) / (4 * (p + q))) :
    ∑ᶠ χ ∈ {χ | β χ = 1}, g χ + ∑ᶠ χ ∈ {χ | α χ = 1}, k χ =
      ∑ᶠ χ ∈ {χ | α χ * β χ = 1}, f χ + σ * (Nat.card β.ker - Nat.card α.ker) / 12 := by
  have hp := h.left_pos
  have hq := h.right_pos
  have hx : 0 < q / (2 * (p + q)) := by positivity
  have hx2 : q / (2 * (p + q)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    linarith
  have hxq : q / (2 * (p + q)) / q = 1 / (2 * (p + q)) := by field_simp
  have hneg : ∀ χ, turn (α χ) < 1 / 2 → turn (α χ⁻¹) = -turn (α χ) := fun χ h1 => by
    rw [map_inv, turn_inv fun h => ?_]
    rw [h, turn_neg_one] at h1
    linarith
  -- the errors of the two relations at the vertex
  let G : A → ℝ := fun χ => g (χ * E (1 / (2 * (p + q)))) - f χ - σ * q / (4 * (p + q))
  let e : A → ℝ := fun χ => if turn (α χ) = q / (2 * (p + q)) then G χ else
    if turn (α χ) = -(q / (2 * (p + q))) then -G χ⁻¹ else 0
  have he : ∀ χ, e χ⁻¹ = -e χ := fun χ => by
    rcases (turn_le_half (α χ)).lt_or_eq with h1 | h1
    · simp only [e, hneg χ h1]
      rcases eq_or_ne (turn (α χ)) (q / (2 * (p + q))) with h2 | h2
      · rw [h2, if_neg (by linarith), if_pos rfl, if_pos rfl, inv_inv]
      rcases eq_or_ne (turn (α χ)) (-(q / (2 * (p + q)))) with h3 | h3
      · rw [h3, neg_neg, if_pos rfl, if_neg (by linarith), if_pos rfl, neg_neg]
      · rw [if_neg fun h => h3 (by linarith), if_neg fun h => h2 (by linarith), if_neg h2,
          if_neg h3, neg_zero]
    · have h2 : turn (α χ⁻¹) = 1 / 2 := by
        rw [map_inv, turn_injective (h1.trans turn_neg_one.symm), inv_neg, inv_one, turn_neg_one]
      simp only [e, h1, h2]
      rw [if_neg hx2.ne', if_neg (by linarith), if_neg hx2.ne', if_neg (by linarith), neg_zero]
  have key := h.finsum_add_finsum (f := fun χ => f χ + e χ)
    (g := fun χ => g χ - σ * (q / (p + q)) * turn (α χ) ^ 2)
    (k := fun χ => k χ + σ * (p / (p + q)) * turn (-β (χ * ε)) ^ 2) ?_ ?_
  · have := Fintype.ofFinite α.ker
    have := Fintype.ofFinite β.ker
    have h1 := h.sum_turn_sq_sub
    have h2 : ∀ (δ : A →* Circle) [Fintype δ.ker] (F : A → ℝ),
        ∑ᶠ χ ∈ {χ | δ χ = 1}, F χ = ∑ ψ : δ.ker, F ψ := fun δ _ F => by
      rw [← finsum_eq_sum_of_fintype]
      exact (finsum_set_coe_eq_finsum_mem (δ.ker : Set A)).symm
    rw [finsum_mem_add_distrib h.finite_mul_eq_one, h.finsum_eq_zero_of_odd he, add_zero] at key
    rw [← key, h2, h2, h2, h2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    field_simp
    linear_combination 12 * σ * h1
  · intro χ h1 h2
    rw [h.turn_slide_right h2]
    rcases h2.2.lt_or_eq with h3 | h3
    · have h4 : e χ = 0 := by
        simp only [e]
        rw [if_neg h3.ne, if_neg h2.1.ne']
      rw [h4, add_zero]
      rcases le_or_gt 0 (turn (α χ)) with h5 | h5
      · rw [hfg χ h1 h5 h3]
        field_simp
        ring
      · have h6 := hfg χ⁻¹ (map_inv_mul_map_inv h1)
        rw [hneg χ (by linarith), neg_div, h.neg, ← mul_inv, hg _ (h.bijOn_right.mapsTo ⟨h1, h2⟩),
          hf χ h1] at h6
        rw [h6 (by linarith) (by linarith [h2.1])]
        field_simp
        ring
    · have h4 : e χ = G χ := if_pos h3
      simp only [h4, h3, hxq, G]
      field_simp
      ring
  · intro χ h1 h2
    have h3 := (notMem_Ioc_iff hp hq χ).1 h2
    rw [← turn_inv_sq (-β _), h.turn_slide_left h1 h3]
    have h5 := turn_neg (α χ)
    rcases lt_or_ge 0 (turn (α χ)) with h4 | h4
    · rw [if_pos h4] at h5
      have h6 : q / (2 * (p + q)) < turn (α χ) := by
        by_contra h6
        exact h2 ⟨by linarith, by linarith⟩
      have h7 : e χ = 0 := by
        simp only [e]
        rw [if_neg h6.ne', if_neg (by linarith)]
      have h8 := hfk χ h1 h6
      rw [show 1 / 2 - turn (α χ) = -turn (-α χ) by linarith, neg_div] at h8
      rw [h8, h7]
      field_simp
      ring
    · rw [if_neg h4.not_gt] at h5
      have h9 : χ⁻¹ * E (turn (-α χ) / p) * ε = (χ * E (-(turn (-α χ) / p)) * ε)⁻¹ := by
        rw [h.neg, mul_inv, mul_inv, inv_inv, ← eq_inv_of_mul_eq_one_left h.sq]
      have h6 : turn (α χ) ≤ -(q / (2 * (p + q))) := by
        by_contra h6
        exact h2 ⟨by linarith, by linarith⟩
      rcases h6.lt_or_eq with h7 | h7
      · have h8 := hfk χ⁻¹ (map_inv_mul_map_inv h1)
        rw [hneg χ (by linarith), show 1 / 2 - -turn (α χ) = turn (-α χ) by linarith, h9,
          hk _ (h.bijOn_left.mapsTo ⟨h1, h2⟩), hf χ h1] at h8
        have h10 : e χ = 0 := by
          simp only [e]
          rw [if_neg (by linarith), if_neg h7.ne]
        rw [h8 (by linarith), h10]
        field_simp
        ring
      · have h8 := hv χ⁻¹ (map_inv_mul_map_inv h1) (by rw [hneg χ (by linarith), h7, neg_neg])
        have h10 : turn (-α χ) = p / (2 * (p + q)) := by
          rw [h5, h7]
          field_simp
          ring
        have h11 : e χ = -G χ⁻¹ := by
          simp only [e]
          rw [if_neg (by linarith), if_pos h7]
        rw [← show turn (-α χ) / p = 1 / (2 * (p + q)) by rw [h10]; field_simp, h9,
          hk _ (h.bijOn_left.mapsTo ⟨h1, h2⟩), ← eq_sub_iff_add_eq'] at h8
        simp only [h8, h11, G, hf χ h1]
        rw [h10, show p / (2 * (p + q)) / p = 1 / (2 * (p + q)) by field_simp]
        field_simp
        ring

end SlideData

end ComparisonTheorems.Walker

end
