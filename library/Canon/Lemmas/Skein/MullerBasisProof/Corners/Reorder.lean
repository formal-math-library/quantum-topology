/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Lead.HalfDiscExchange

/-!
# Changing the order of the heights of the ends of vertical bands

Two families of vertical bands over the same pairwise disjoint arcs, with the same states,
differ in the stated skein module by a power of `r` as long as no two ends which they order
differently have the state `+` on the earlier and `-` on the later one in the direction of the
boundary: these are the height exchanges without a correction term.  The power is read off the
pairs of ends in negative order.

The positions of the ends on each boundary component are given by a real function `pos` such
that any two ends lie in a chart at the boundary in which the one of greater position comes
later.

## Main statements

* `Skein.negativeOrderExponent`: the sum over the pairs of ends in negative order of `-2` for
  equal and `2` for different states.
* `Skein.StatedSkein.mk_verticalBand_reorder`: the change of the order of the heights.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {m : ℕ} (γ : Fin m → ℝ → S) (pos : Fin m × Bool → ℝ)

/-- Two ends on one boundary component, the first after the second in the direction of the
boundary and lower: a pair in negative order. -/
def IsNegativePair (H : Fin m × Bool → ℝ) (x : (Fin m × Bool) × (Fin m × Bool)) : Prop :=
  connectedComponentIn ((𝓡∂ 2).boundary S) (γ x.1.1 (endParam x.1.2)) =
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ x.2.1 (endParam x.2.2)) ∧
    pos x.2 < pos x.1 ∧ H x.1 < H x.2

open scoped Classical in
/-- The exponent of the heights `H` of the ends: the sum over the pairs in negative order of
`-2` when the two states agree and of `2` when they differ. -/
def negativeOrderExponent (σ : Fin m → Bool → ℤˣ) (H : Fin m × Bool → ℝ) : ℤ :=
  ∑ x ∈ Finset.univ.filter (IsNegativePair γ pos H),
    if σ x.1.1 x.1.2 = σ x.2.1 x.2.2 then -2 else 2

variable {γ pos}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The exponent depends only on the orders of the heights on the boundary components. -/
theorem negativeOrderExponent_congr (σ : Fin m → Bool → ℤˣ) {H H' : Fin m × Bool → ℝ}
    (hord : ∀ p q : Fin m × Bool,
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ p.1 (endParam p.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ q.1 (endParam q.2)) →
      (H p < H q ↔ H' p < H' q)) :
    negativeOrderExponent γ pos σ H = negativeOrderExponent γ pos σ H' := by
  unfold negativeOrderExponent
  refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsNegativePair]
  exact and_congr_right fun e => and_congr_right fun _ => hord x.1 x.2 e

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- When the order of the ends `a`, `b` alone changes, `a` being after `b` and lower for `H`,
the exponent changes by the weight of this pair. -/
theorem negativeOrderExponent_eq_add (σ : Fin m → Bool → ℤˣ) {H H' : Fin m × Bool → ℝ}
    {a b : Fin m × Bool} (hab : IsNegativePair γ pos H (a, b)) (h' : ¬ H' a < H' b)
    (hord : ∀ p q : Fin m × Bool,
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ p.1 (endParam p.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ q.1 (endParam q.2)) →
      (p, q) ≠ (a, b) → (p, q) ≠ (b, a) → (H p < H q ↔ H' p < H' q)) :
    negativeOrderExponent γ pos σ H =
      (if σ a.1 a.2 = σ b.1 b.2 then -2 else 2) + negativeOrderExponent γ pos σ H' := by
  classical
  unfold negativeOrderExponent
  have key : Finset.univ.filter (IsNegativePair γ pos H) =
      insert (a, b) (Finset.univ.filter (IsNegativePair γ pos H')) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hx : x = (a, b)
    · simp [hx, hab]
    simp only [hx, false_or]
    by_cases hx' : x = (b, a)
    · subst hx'
      exact iff_of_false (fun h => lt_asymm h.2.1 hab.2.1) (fun h => lt_asymm h.2.1 hab.2.1)
    exact and_congr_right fun e => and_congr_right fun _ => hord x.1 x.2 e hx hx'
  rw [key, Finset.sum_insert fun hmem => h' (Finset.mem_filter.1 hmem).2.2.2]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Among the pairs of ends which two height functions order differently there is one which is
consecutive for the first. -/
private theorem exists_consecutive_discordant {H H' : Fin m × Bool → ℝ}
    (hH' : ∀ p q : Fin m × Bool, p ≠ q →
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ p.1 (endParam p.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ q.1 (endParam q.2)) → H' p ≠ H' q)
    {p q : Fin m × Bool}
    (hpq : connectedComponentIn ((𝓡∂ 2).boundary S) (γ p.1 (endParam p.2)) =
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ q.1 (endParam q.2)))
    (hlt : H p < H q) (hgt : H' q < H' p) :
    ∃ a b : Fin m × Bool,
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ a.1 (endParam a.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ b.1 (endParam b.2)) ∧
      H a < H b ∧ H' b < H' a ∧ ∀ c : Fin m × Bool,
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ c.1 (endParam c.2)) =
          connectedComponentIn ((𝓡∂ 2).boundary S) (γ a.1 (endParam a.2)) →
        ¬(H a < H c ∧ H c < H b) := by
  obtain ⟨⟨a, b⟩, ⟨hab, hlt', hgt'⟩, hmin⟩ := Set.exists_min_image
    {x : (Fin m × Bool) × (Fin m × Bool) |
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ x.1.1 (endParam x.1.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ x.2.1 (endParam x.2.2)) ∧
      H x.1 < H x.2 ∧ H' x.2 < H' x.1}
    (fun x => {c : Fin m × Bool | H x.1 < H c ∧ H c < H x.2}.ncard) (Set.toFinite _)
    ⟨(p, q), hpq, hlt, hgt⟩
  refine ⟨a, b, hab, hlt', hgt', fun c hc hbet => ?_⟩
  have hlt1 : {d : Fin m × Bool | H a < H d ∧ H d < H c}.ncard <
      {d : Fin m × Bool | H a < H d ∧ H d < H b}.ncard :=
    Set.ncard_lt_ncard ⟨fun d hd => ⟨hd.1, hd.2.trans hbet.2⟩,
      fun hsub => lt_irrefl _ (hsub hbet).2⟩ (Set.toFinite _)
  have hlt2 : {d : Fin m × Bool | H c < H d ∧ H d < H b}.ncard <
      {d : Fin m × Bool | H a < H d ∧ H d < H b}.ncard :=
    Set.ncard_lt_ncard ⟨fun d hd => ⟨hbet.1.trans hd.1, hd.2⟩,
      fun hsub => lt_irrefl _ (hsub hbet).1⟩ (Set.toFinite _)
  have hca : c ≠ a := fun e => lt_irrefl _ (e ▸ hbet.1)
  rcases lt_or_gt_of_ne (hH' c a hca hc) with h | h
  · exact absurd (hmin (a, c) ⟨hc.symm, hbet.1, h⟩) (not_le.2 hlt1)
  · exact absurd (hmin (c, b) ⟨hc.trans hab, hbet.2, hgt'.trans h⟩) (not_le.2 hlt2)

/-- **Changing the order of the heights of the ends.**  Let the vertical bands over pairwise
disjoint regular arcs with transversal ends be stated tangles for the heights `η`, `ρ` and
`η'`, `ρ'`, and let `pos` give the positions of the ends along the boundary.  If no two ends
which `η` and `η'` order differently have the state `+` on the earlier and `-` on the later,
the two classes differ by the power of `r` given by the difference of the exponents. -/
theorem StatedSkein.mk_verticalBand_reorder [T2Space S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (R : Type*) [CommRing R] (r : Rˣ)
    (hγ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ j) (Icc 0 1))
    (hγ' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ j) (Icc 0 1) t ≠ 0)
    (hinj : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, γ j t = γ j' t' → j = j' ∧ t = t')
    (htr : ∀ p : Fin m × Bool, IsTransverseEnd (γ p.1) (endParam p.2))
    (hne : ∀ p q : Fin m × Bool, p ≠ q →
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ p.1 (endParam p.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ q.1 (endParam q.2)) → pos p ≠ pos q)
    (hpos : ∀ p q : Fin m × Bool,
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ p.1 (endParam p.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ q.1 (endParam q.2)) → pos q < pos p →
      ∃ ψ : EuclideanHalfSpace 2 → S, IsOrientedHalfDisc o ψ ∧
        γ p.1 (endParam p.2) = ψ (halfPlanePt 0 (-1)) ∧
        γ q.1 (endParam q.2) = ψ (halfPlanePt 0 1))
    {η η' : Fin m → ℝ → ℝ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hη : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1)) (hη' : ∀ j, ContDiffOn ℝ ∞ (η' j) (Icc 0 1))
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (γ j) (η j) ρ)
    (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (γ j) (η' j) ρ')
    (σ : Fin m → Bool → ℤˣ)
    (hallow : ∀ p q : Fin m × Bool,
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ p.1 (endParam p.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ q.1 (endParam q.2)) → pos q < pos p →
      σ q.1 q.2 = 1 → σ p.1 p.2 = -1 →
      (η p.1 (endParam p.2) < η q.1 (endParam q.2) ↔
        η' p.1 (endParam p.2) < η' q.1 (endParam q.2))) :
    StatedSkein.mk o R r (StatedTangle.ofParam h σ) =
      ((r ^ (negativeOrderExponent γ pos σ (fun p => η p.1 (endParam p.2)) -
          negativeOrderExponent γ pos σ fun p => η' p.1 (endParam p.2)) : Rˣ) : R) •
        StatedSkein.mk o R r (StatedTangle.ofParam h' σ) := by
  classical
  -- the measure: the pairs which the two height functions order differently
  induction hd : {x : (Fin m × Bool) × (Fin m × Bool) |
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ x.1.1 (endParam x.1.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ x.2.1 (endParam x.2.2)) ∧
      η x.1.1 (endParam x.1.2) < η x.2.1 (endParam x.2.2) ∧
      η' x.2.1 (endParam x.2.2) < η' x.1.1 (endParam x.1.2)}.ncard
    using Nat.strong_induction_on generalizing η ρ with
  | _ d ih =>
  set κ : Fin m × Bool → Set S := fun p =>
    connectedComponentIn ((𝓡∂ 2).boundary S) (γ p.1 (endParam p.2)) with hκ
  set H : Fin m × Bool → ℝ := fun p => η p.1 (endParam p.2) with hH
  set H' : Fin m × Bool → ℝ := fun p => η' p.1 (endParam p.2) with hH'
  have hgap : ∀ p q, p ≠ q → κ p = κ q → 2 * ρ < |H p - H q| := fun p q hpq e =>
    h.two_mul_lt_abs_sub_of_verticalBand hρ hpq e
  have hHne : ∀ p q, p ≠ q → κ p = κ q → H p ≠ H q := fun p q hpq e heq => by
    have := hgap p q hpq e
    rw [heq, sub_self, abs_zero] at this
    linarith
  have hH'ne : ∀ p q, p ≠ q → κ p = κ q → H' p ≠ H' q := fun p q hpq e heq => by
    have h1 : 2 * ρ' < |H' p - H' q| := h'.two_mul_lt_abs_sub_of_verticalBand hρ' hpq e
    rw [heq, sub_self, abs_zero] at h1
    linarith
  by_cases hex : ∃ p q, κ p = κ q ∧ H p < H q ∧ H' q < H' p
  swap
  · -- the orders agree: the tangles are isotopic
    have hord : ∀ p q, κ p = κ q → (H p < H q ↔ H' p < H' q) := by
      intro p q e
      rcases eq_or_ne p q with rfl | hpq
      · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
      constructor <;> intro hlt
      · exact ((hH'ne p q hpq e).lt_or_gt).resolve_right fun hgt => hex ⟨p, q, e, hlt, hgt⟩
      · exact ((hHne p q hpq e).lt_or_gt).resolve_right fun hgt => hex ⟨q, p, e.symm, hgt, hlt⟩
    have hE : negativeOrderExponent γ pos σ H = negativeOrderExponent γ pos σ H' :=
      negativeOrderExponent_congr σ hord
    rw [hE, sub_self, zpow_zero, Units.val_one, one_smul]
    exact StatedSkein.mk_eq_of_isotopic (isotopicB_ofParam_verticalBand_of_order hρ hρ' hγ hγ'
      hη hη' hinj h h' hord σ)
  obtain ⟨p, q, hpq, hlt, hgt⟩ := hex
  obtain ⟨a, b, hab, hlt, hgt, hcons⟩ := exists_consecutive_discordant hH'ne hpq hlt hgt
  have hne' : a ≠ b := fun e => lt_irrefl _ (e ▸ hlt)
  -- the heights with the values at `a` and `b` exchanged
  set η₁ : Fin m → ℝ → ℝ := fun j t =>
    (1 - t) * H (Equiv.swap a b (j, false)) + t * H (Equiv.swap a b (j, true)) with hη₁def
  have hη₁ : ∀ j, ContDiffOn ℝ ∞ (η₁ j) (Icc 0 1) := fun j => by
    rw [hη₁def]
    fun_prop
  have hH₁ : ∀ p, η₁ p.1 (endParam p.2) = H (Equiv.swap a b p) := by
    rintro ⟨j, _ | _⟩ <;> simp [hη₁def, endParam]
  have hκs : ∀ p, κ (Equiv.swap a b p) = κ p := by
    intro p
    rcases eq_or_ne p a with rfl | hpa
    · rw [Equiv.swap_apply_left]; exact hab.symm
    rcases eq_or_ne p b with rfl | hpb
    · rw [Equiv.swap_apply_right]; exact hab
    rw [Equiv.swap_apply_of_ne_of_ne hpa hpb]
  have h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (γ j) (η₁ j) ρ := by
    refine isTangleParam_verticalBand_of_ends hρ hγ hγ' hη₁ hinj
      (fun j t ht => h.verticalBand_mem_boundary_iff j ht) h.verticalBand_end_mem
      fun p q hpq e => ?_
    rw [hH₁, hH₁]
    exact hgap _ _ ((Equiv.swap a b).injective.ne hpq) ((hκs p).trans (e.trans (hκs q).symm))
  -- the other pairs keep their order
  have hord₁ : ∀ p q, κ p = κ q → (p, q) ≠ (a, b) → (p, q) ≠ (b, a) →
      (H p < H q ↔ H (Equiv.swap a b p) < H (Equiv.swap a b q)) := by
    have hout : ∀ c, κ c = κ a → c ≠ a → c ≠ b →
        (H a < H c ↔ H b < H c) ∧ (H c < H a ↔ H c < H b) := by
      intro c hc hca hcb
      have h1 := hcons c hc
      have h2 := hHne c a hca hc
      have h3 := hHne c b hcb (hc.trans hab)
      refine ⟨⟨fun hl => ?_, fun hl => hlt.trans hl⟩, ⟨fun hl => hl.trans hlt, fun hl => ?_⟩⟩
      · exact h3.lt_or_gt.resolve_left fun hl' => h1 ⟨hl, hl'⟩
      · exact h2.lt_or_gt.resolve_right fun hl' => h1 ⟨hl', hl⟩
    intro p q e n1 n2
    rcases eq_or_ne p q with rfl | hpq
    · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    by_cases hpa : p = a
    · subst hpa
      have hqb : q ≠ b := fun e' => n1 (by rw [e'])
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hpq.symm hqb]
      exact (hout q e.symm hpq.symm hqb).1
    by_cases hpb : p = b
    · subst hpb
      have hqa : q ≠ a := fun e' => n2 (by rw [e'])
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hqa hpq.symm]
      exact (hout q (e.symm.trans hab.symm) hqa hpq.symm).1.symm
    rw [Equiv.swap_apply_of_ne_of_ne hpa hpb]
    by_cases hqa : q = a
    · subst hqa
      rw [Equiv.swap_apply_left]
      exact (hout p e hpa hpb).2
    by_cases hqb : q = b
    · subst hqb
      rw [Equiv.swap_apply_right]
      exact (hout p (e.trans hab.symm) hpa hpb).2.symm
    rw [Equiv.swap_apply_of_ne_of_ne hqa hqb]
  -- the class and the exponent change by the same power
  have hstep : StatedSkein.mk o R r (StatedTangle.ofParam h σ) =
      ((r ^ (negativeOrderExponent γ pos σ H -
          negativeOrderExponent γ pos σ fun p => η₁ p.1 (endParam p.2)) : Rˣ) : R) •
        StatedSkein.mk o R r (StatedTangle.ofParam h₁ σ) := by
    have hH₁' : (fun p => η₁ p.1 (endParam p.2)) = fun p => H (Equiv.swap a b p) :=
      funext hH₁
    rw [hH₁']
    rcases lt_or_gt_of_ne (hne a b hne' hab) with hpab | hpab
    · -- `b` comes after `a`
      obtain ⟨ψ, hψ, hb', ha'⟩ := hpos b a hab.symm hpab
      have hst : ¬(σ a.1 a.2 = 1 ∧ σ b.1 b.2 = -1) := fun hs =>
        lt_asymm hlt ((hallow b a hab.symm hpab hs.1 hs.2).2 hgt)
      have hcons' : ∀ c : Fin m × Bool, κ c = κ b →
          ¬(η₁ b.1 (endParam b.2) < η₁ c.1 (endParam c.2) ∧
            η₁ c.1 (endParam c.2) < η₁ a.1 (endParam a.2)) := by
        intro c hc
        rw [hH₁, hH₁, hH₁, Equiv.swap_apply_right, Equiv.swap_apply_left]
        rcases eq_or_ne c a with rfl | hca
        · rw [Equiv.swap_apply_left]; exact fun hh => lt_irrefl _ hh.2
        rcases eq_or_ne c b with rfl | hcb
        · rw [Equiv.swap_apply_right]; exact fun hh => lt_irrefl _ hh.1
        rw [Equiv.swap_apply_of_ne_of_ne hca hcb]
        exact hcons c (hc.trans hab.symm)
      obtain ⟨he, hd', -⟩ := StatedSkein.mk_verticalBand_heightExchange o R r hρ hρ hγ hγ' hη₁ hη
        hinj h₁ h σ hne'.symm hψ hb' ha' (htr b) (htr a)
        (by rw [hH₁, hH₁, Equiv.swap_apply_right, Equiv.swap_apply_left]; exact hlt)
        hcons' (fun p q _ => by rw [hH₁, hH₁, Equiv.swap_comm b a])
      have hE := negativeOrderExponent_eq_add (γ := γ) (pos := pos) σ
        (H := fun p => H (Equiv.swap a b p)) (H' := H) (a := b) (b := a)
        ⟨hab.symm, hpab, by simpa using hlt⟩ (not_lt.2 hlt.le)
        (fun p q e n1 n2 => (hord₁ p q e n2 n1).symm)
      have key : StatedSkein.mk o R r (StatedTangle.ofParam h₁ σ) =
          ((r ^ (if σ b.1 b.2 = σ a.1 a.2 then -2 else 2 : ℤ) : Rˣ) : R) •
            StatedSkein.mk o R r (StatedTangle.ofParam h σ) := by
        split_ifs with hs
        · rw [he hs, zpow_neg]; norm_num [zpow_ofNat]
        · rcases Int.units_eq_one_or (σ b.1 b.2) with hb1 | hb1 <;>
            rcases Int.units_eq_one_or (σ a.1 a.2) with ha1 | ha1
          · exact absurd (hb1.trans ha1.symm) hs
          · rw [hd' hb1 ha1]; norm_num [zpow_ofNat]
          · exact absurd ⟨ha1, hb1⟩ hst
          · exact absurd (hb1.trans ha1.symm) hs
      rw [hE, key, smul_smul, ← Units.val_mul, ← zpow_add]
      ring_nf
      simp
    · -- `a` comes after `b`
      obtain ⟨ψ, hψ, ha', hb'⟩ := hpos a b hab hpab
      have hst : ¬(σ b.1 b.2 = 1 ∧ σ a.1 a.2 = -1) := fun hs =>
        lt_asymm hgt ((hallow a b hab hpab hs.1 hs.2).1 hlt)
      obtain ⟨he, hd', -⟩ := StatedSkein.mk_verticalBand_heightExchange o R r hρ hρ hγ hγ' hη hη₁
        hinj h h₁ σ hne' hψ ha' hb' (htr a) (htr b) hlt hcons
        (fun p q _ => by rw [hH₁, hH₁, Equiv.swap_apply_self, Equiv.swap_apply_self])
      have hE := negativeOrderExponent_eq_add (γ := γ) (pos := pos) σ
        (H := H) (H' := fun p => H (Equiv.swap a b p)) (a := a) (b := b)
        ⟨hab, hpab, hlt⟩ (by simpa using hlt.le) hord₁
      rw [hE]
      simp only [add_sub_cancel_right]
      split_ifs with hs
      · rw [he hs, zpow_neg]; norm_num [zpow_ofNat]
      · rcases Int.units_eq_one_or (σ a.1 a.2) with ha1 | ha1 <;>
          rcases Int.units_eq_one_or (σ b.1 b.2) with hb1 | hb1
        · exact absurd (ha1.trans hb1.symm) hs
        · rw [hd' ha1 hb1]; norm_num [zpow_ofNat]
        · exact absurd ⟨hb1, ha1⟩ hst
        · exact absurd (ha1.trans hb1.symm) hs
  -- fewer pairs are ordered differently
  have hfewer : {x : (Fin m × Bool) × (Fin m × Bool) | κ x.1 = κ x.2 ∧
      η₁ x.1.1 (endParam x.1.2) < η₁ x.2.1 (endParam x.2.2) ∧ H' x.2 < H' x.1}.ncard < d := by
    rw [← hd]
    refine Set.ncard_lt_ncard ⟨fun x hx => ?_, fun hsub => ?_⟩ (Set.toFinite _)
    · obtain ⟨e, hl, hg⟩ := hx
      rw [hH₁, hH₁] at hl
      have n1 : x ≠ (a, b) := by
        rintro rfl
        rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at hl
        exact lt_asymm hlt hl
      have n2 : x ≠ (b, a) := by
        rintro rfl
        exact lt_asymm hgt hg
      exact ⟨e, (hord₁ x.1 x.2 e n1 n2).2 hl, hg⟩
    · have := (hsub (show (a, b) ∈ _ from ⟨hab, hlt, hgt⟩)).2.1
      rw [hH₁, hH₁, Equiv.swap_apply_left, Equiv.swap_apply_right] at this
      exact lt_asymm hlt this
  have hallow₁ : ∀ p q, κ p = κ q → pos q < pos p → σ q.1 q.2 = 1 → σ p.1 p.2 = -1 →
      (η₁ p.1 (endParam p.2) < η₁ q.1 (endParam q.2) ↔ H' p < H' q) := by
    intro p q e hp hq1 hp1
    rw [hH₁, hH₁, ← hord₁ p q e ?_ ?_]
    · exact hallow p q e hp hq1 hp1
    · intro hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
      exact lt_asymm hgt ((hallow p q e hp hq1 hp1).1 hlt)
    · intro hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
      exact lt_asymm hlt ((hallow p q e hp hq1 hp1).2 hgt)
  rw [hstep, ih _ hfewer hρ hη₁ h₁ hallow₁ rfl, smul_smul, ← Units.val_mul, ← zpow_add,
    sub_add_sub_cancel]

end Skein
