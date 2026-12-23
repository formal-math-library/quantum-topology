/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FundamentalGroup.SegValue
import Canon.Lemmas.Skein.PieceGluing

/-!
# Necklaces of pieces: values along the cores

A band which is the band of a chain of pieces (`Skein.PieceGluing.bandMap`) runs through the
pieces of a cycle of the permutation `ν` one after the other.  This file records what this means
for a curve in a space attached to the band along its core which only depends on the germ of
the band and is unchanged when the band is run through at another constant speed, such as the
frames of the band in a parallelized manifold: along the part of the core which lies in a piece,
the curve of the band is that of the piece.  The value of a homomorphism from the fundamental
group of the space to a commutative group on a period of the curve
(`FundamentalGroup.segValue`) is therefore the product of its values on the pieces of the chain,
and, for all the bands of a necklace of pieces, the product of its values on all the pieces.

## Main results

* `Skein.PieceGluing.eventually_eq_piece`: near a point of its core whose parameter lies in the
  closed interval of the `k`-th piece, the band is the `k`-th piece, run through at constant
  speed.
* `Skein.PieceGluing.eqOn_piece`: a quantity along the core which is covariant under such
  changes is, on the closed interval of the `k`-th piece, that of the piece.
* `Skein.PieceGluing.segValue_eq_prod_range`: the value on a period of a curve along the core of
  the band of a chain is the product of the values on the pieces of the chain.
* `Skein.PieceGluing.prod_prod_range_minimalPeriod`: a product over the pieces, cycle by cycle.
* `Skein.PieceGluing.prod_segValue_eq_prod`: the product of the values on the bands of a
  necklace is the product of the values on the pieces.
-/

open Set Function

open scoped Topology

noncomputable section

namespace Skein

namespace PieceGluing

variable {V : Type*} {P : Type*} {R : P → ℝ × ℝ → V} {ℓ : P → ℝ} (ν : Equiv.Perm P)

/-- Near a point `(s, 0)` of its core whose parameter `Λ s` lies in the closed interval of the
`k`-th piece of the chain, a band which is the band of the chain on the closed strip is the
`k`-th piece, run through at the speed `Λ`, the length of the chain. -/
theorem eventually_eq_piece {ρ : ℝ} (hρ : 0 < ρ) {m : ℝ} (hm0 : 0 < m) (hm : ∀ p, m ≤ ℓ p)
    (hjoin : ∀ p x t, |x| < ρ → |t| ≤ 1 → R (ν p) (x, t) = R p (ℓ p + x, t)) (p₀ : P)
    (hK : 0 < minimalPeriod ν p₀) {β : ℝ × ℝ → V}
    (hβ : ∀ s t, |t| ≤ 1 → β (s, t) = bandMap R ℓ ν p₀ (s, t)) (k : ℕ) {s : ℝ}
    (hs1 : offset ℓ ν p₀ k ≤ offset ℓ ν p₀ (minimalPeriod ν p₀) * s)
    (hs2 : offset ℓ ν p₀ (minimalPeriod ν p₀) * s ≤ offset ℓ ν p₀ (k + 1)) :
    ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), β q =
      R (ν^[k] p₀) (-offset ℓ ν p₀ k + offset ℓ ν p₀ (minimalPeriod ν p₀) * q.1, q.2) := by
  have hℓ : ∀ p, 0 < ℓ p := fun p => hm0.trans_le (hm p)
  have hper := isPeriodicPt_minimalPeriod ν p₀
  set K := minimalPeriod ν p₀ with hKdef
  set Λ := offset ℓ ν p₀ K with hΛdef
  have hΛ : 0 < Λ := by
    have := offset_strictMono ν hℓ p₀ hK
    rwa [offset_zero] at this
  have hs0 : 0 ≤ s := by
    have h0 := offset_nonneg ν hℓ p₀ k
    by_contra hneg
    rw [not_le] at hneg
    nlinarith
  have hz : (((-1 : ℤ) : ℤ) : ℝ) < s := by
    push_cast
    linarith
  have h1 : offset ℓ ν p₀ (k + K) ≤ Λ * (s - ((-1 : ℤ) : ℝ)) := by
    rw [offset_add_of_isPeriodicPt ν hper]
    push_cast
    linarith
  have h2 : Λ * (s - ((-1 : ℤ) : ℝ)) ≤ offset ℓ ν p₀ (k + K + 1) := by
    rw [add_right_comm, offset_add_of_isPeriodicPt ν hper]
    push_cast
    linarith
  have hev := eventually_bandMap_eq (R := R) ν hρ hm0 hm hjoin p₀ hK hz h1 h2
  have hfst : Filter.Tendsto Prod.fst (𝓝 ((s, 0) : ℝ × ℝ)) (𝓝 s) := continuous_fst.tendsto _
  have hsnd : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, 0), |q.2| ≤ 1 := by
    have hU : (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
      prod_mem_nhds Filter.univ_mem (Icc_mem_nhds (by norm_num) (by norm_num))
    filter_upwards [hU] with q hq
    exact abs_le.2 hq.2
  filter_upwards [hfst.eventually hev, hsnd] with q hq hq2
  rw [hβ q.1 q.2 hq2, hq q.2 hq2, iterate_add_apply, hper.eq,
    offset_add_of_isPeriodicPt ν hper]
  congr 2
  push_cast
  ring

variable {S : Type*}

/-- A quantity `F` along the core of a band which is the band of a chain of pieces on the closed
strip, and quantities `G p` along the cores of the pieces, such that `F s = G p (a + w s)`
whenever the band is the piece `R p` near `(s, 0)` after the change `x = a + w s`, `w > 0`, of
the lengthwise parameter: on the closed interval of the `k`-th piece of the chain, `F` is the
quantity of that piece. -/
theorem eqOn_piece {ρ : ℝ} (hρ : 0 < ρ) {m : ℝ} (hm0 : 0 < m) (hm : ∀ p, m ≤ ℓ p)
    (hjoin : ∀ p x t, |x| < ρ → |t| ≤ 1 → R (ν p) (x, t) = R p (ℓ p + x, t)) (p₀ : P)
    (hK : 0 < minimalPeriod ν p₀) {β : ℝ × ℝ → V}
    (hβ : ∀ s t, |t| ≤ 1 → β (s, t) = bandMap R ℓ ν p₀ (s, t)) {F : ℝ → S} {G : P → ℝ → S}
    (hFG : ∀ (p : P) (a w s : ℝ), 0 < w →
      (∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), β q = R p (a + w * q.1, q.2)) → F s = G p (a + w * s))
    (k : ℕ) :
    EqOn F (fun s => G (ν^[k] p₀)
        (-offset ℓ ν p₀ k + offset ℓ ν p₀ (minimalPeriod ν p₀) * s))
      (Icc (offset ℓ ν p₀ k / offset ℓ ν p₀ (minimalPeriod ν p₀))
        (offset ℓ ν p₀ (k + 1) / offset ℓ ν p₀ (minimalPeriod ν p₀))) := by
  have hℓ : ∀ p, 0 < ℓ p := fun p => hm0.trans_le (hm p)
  have hΛ : 0 < offset ℓ ν p₀ (minimalPeriod ν p₀) := by
    have := offset_strictMono ν hℓ p₀ hK
    rwa [offset_zero] at this
  intro s hs
  have hs1 : offset ℓ ν p₀ k ≤ offset ℓ ν p₀ (minimalPeriod ν p₀) * s := by
    have := (div_le_iff₀ hΛ).1 hs.1
    linarith
  have hs2 : offset ℓ ν p₀ (minimalPeriod ν p₀) * s ≤ offset ℓ ν p₀ (k + 1) := by
    have := (le_div_iff₀ hΛ).1 hs.2
    linarith
  exact hFG _ _ _ s hΛ (eventually_eq_piece ν hρ hm0 hm hjoin p₀ hK hβ k hs1 hs2)

section SegValue

open FundamentalGroup

variable [TopologicalSpace S] {A : Type*} [CommGroup A] {x₀ : S}
  {φ : FundamentalGroup S x₀ →* A} {η : ∀ y : S, Path x₀ y}

/-- **The value on the core of the band of a chain of pieces.**  Let `F` be a curve along the
core of a band which is the band of a chain of pieces on the closed strip, continuous on a
period, and let `G p` be curves along the cores of the pieces, such that `F s = G p (a + w s)`
whenever the band is the piece `R p` near `(s, 0)` after the change `x = a + w s`, `w > 0`, of
the lengthwise parameter.  The value of a homomorphism from the fundamental group to a
commutative group on a period of `F` is the product of its values on the segments of the curves
of the pieces of the chain. -/
theorem segValue_eq_prod_range {ρ : ℝ} (hρ : 0 < ρ) {m : ℝ} (hm0 : 0 < m) (hm : ∀ p, m ≤ ℓ p)
    (hjoin : ∀ p x t, |x| < ρ → |t| ≤ 1 → R (ν p) (x, t) = R p (ℓ p + x, t)) (p₀ : P)
    (hK : 0 < minimalPeriod ν p₀) {β : ℝ × ℝ → V}
    (hβ : ∀ s t, |t| ≤ 1 → β (s, t) = bandMap R ℓ ν p₀ (s, t)) {F : ℝ → S} {G : P → ℝ → S}
    (hFG : ∀ (p : P) (a w s : ℝ), 0 < w →
      (∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), β q = R p (a + w * q.1, q.2)) → F s = G p (a + w * s))
    (hF : ContinuousOn F (Icc 0 1)) :
    segValue φ η F 0 1 = ∏ k ∈ Finset.range (minimalPeriod ν p₀),
      segValue φ η (G (ν^[k] p₀)) 0 (ℓ (ν^[k] p₀)) := by
  have hℓ : ∀ p, 0 < ℓ p := fun p => hm0.trans_le (hm p)
  have hmono := offset_strictMono ν hℓ p₀
  have hpiece := eqOn_piece ν hρ hm0 hm hjoin p₀ hK hβ hFG
  set K := minimalPeriod ν p₀ with hKdef
  set Λ := offset ℓ ν p₀ K with hΛdef
  have hΛ : 0 < Λ := by
    have := hmono hK
    rwa [offset_zero] at this
  have hle : ∀ k, offset ℓ ν p₀ k / Λ ≤ offset ℓ ν p₀ (k + 1) / Λ := fun k =>
    div_le_div_of_nonneg_right (hmono (Nat.lt_succ_self k)).le hΛ.le
  have ha0 : offset ℓ ν p₀ 0 / Λ = 0 := by rw [offset_zero, zero_div]
  have haK : offset ℓ ν p₀ K / Λ = 1 := div_self hΛ.ne'
  have hmem : ∀ k, k ≤ K → offset ℓ ν p₀ k / Λ ∈ Icc (0 : ℝ) 1 := fun k hk =>
    ⟨div_nonneg (offset_nonneg ν hℓ p₀ k) hΛ.le,
      (div_le_one hΛ).2 (hmono.monotone hk)⟩
  have e1 : ∀ k, -offset ℓ ν p₀ k + Λ * (offset ℓ ν p₀ k / Λ) = 0 := by
    intro k
    field_simp
    ring
  have e2 : ∀ k, -offset ℓ ν p₀ k + Λ * (offset ℓ ν p₀ (k + 1) / Λ) = ℓ (ν^[k] p₀) := by
    intro k
    rw [offset_succ]
    field_simp
    ring
  -- the rule of Chasles along the subdivision
  have hchasles : ∀ j, j ≤ K → segValue φ η F 0 (offset ℓ ν p₀ j / Λ) =
      ∏ k ∈ Finset.range j, segValue φ η F (offset ℓ ν p₀ k / Λ) (offset ℓ ν p₀ (k + 1) / Λ) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [ha0, segValue_self, Finset.prod_range_zero]
    | succ j ih =>
      intro hj
      rw [Finset.prod_range_succ, ← ih (Nat.le_of_succ_le hj)]
      exact (segValue_mul_segValue ordConnected_Icc hF (left_mem_Icc.2 zero_le_one)
        (hmem j (Nat.le_of_succ_le hj)) (hmem (j + 1) hj)).symm
  have h1 := hchasles K le_rfl
  rw [haK] at h1
  rw [h1]
  refine Finset.prod_congr rfl fun k hk => ?_
  have hk : k < K := Finset.mem_range.1 hk
  -- the curve of the `k`-th piece is continuous on its segment
  have hG : ContinuousOn (G (ν^[k] p₀)) (Icc 0 (ℓ (ν^[k] p₀))) := by
    have hmaps : MapsTo (fun x : ℝ => (offset ℓ ν p₀ k + x) / Λ) (Icc 0 (ℓ (ν^[k] p₀)))
        (Icc (offset ℓ ν p₀ k / Λ) (offset ℓ ν p₀ (k + 1) / Λ)) := by
      intro x hx
      rw [offset_succ]
      exact ⟨div_le_div_of_nonneg_right (by linarith [hx.1]) hΛ.le,
        div_le_div_of_nonneg_right (by linarith [hx.2]) hΛ.le⟩
    have hsub : Icc (offset ℓ ν p₀ k / Λ) (offset ℓ ν p₀ (k + 1) / Λ) ⊆ Icc (0 : ℝ) 1 :=
      Icc_subset_Icc (hmem k hk.le).1 (hmem (k + 1) hk).2
    have hc : ContinuousOn (fun x : ℝ => F ((offset ℓ ν p₀ k + x) / Λ))
        (Icc 0 (ℓ (ν^[k] p₀))) :=
      hF.comp (by fun_prop) fun x hx => hsub (hmaps hx)
    refine hc.congr fun x hx => ?_
    have h2 : F ((offset ℓ ν p₀ k + x) / Λ) =
        G (ν^[k] p₀) (-offset ℓ ν p₀ k + Λ * ((offset ℓ ν p₀ k + x) / Λ)) :=
      hpiece k (hmaps hx)
    have h4 : -offset ℓ ν p₀ k + Λ * ((offset ℓ ν p₀ k + x) / Λ) = x := by
      field_simp
      ring
    rw [h4] at h2
    exact h2.symm
  have hθ : MapsTo (fun s : ℝ => -offset ℓ ν p₀ k + Λ * s)
      (uIcc (offset ℓ ν p₀ k / Λ) (offset ℓ ν p₀ (k + 1) / Λ)) (Icc 0 (ℓ (ν^[k] p₀))) := by
    intro s hs
    rw [uIcc_of_le (hle k)] at hs
    have hs1 := (div_le_iff₀ hΛ).1 hs.1
    have hs2 := (le_div_iff₀ hΛ).1 hs.2
    rw [offset_succ] at hs2
    exact ⟨by linarith, by linarith⟩
  have h3 : segValue φ η F (offset ℓ ν p₀ k / Λ) (offset ℓ ν p₀ (k + 1) / Λ) =
      segValue φ η (G (ν^[k] p₀) ∘ fun s : ℝ => -offset ℓ ν p₀ k + Λ * s)
        (offset ℓ ν p₀ k / Λ) (offset ℓ ν p₀ (k + 1) / Λ) := by
    refine segValue_congr ?_
    rw [uIcc_of_le (hle k)]
    exact hpiece k
  rw [h3, segValue_comp ordConnected_Icc hG (by fun_prop) hθ, e1, e2]

end SegValue

/-- A product over all the pieces, taken cycle by cycle: for points `rep i`, one in each cycle of
a permutation `ν` of a finite type, the product over `i` of the products of `f` along the cycle
of `rep i` is the product of `f` over the whole type. -/
theorem prod_prod_range_minimalPeriod [Fintype P] {M : Type*} [CommMonoid M] {n : ℕ}
    (rep : Fin n → P) (hrep1 : ∀ p, ∃ j k, ν^[k] (rep j) = p)
    (hrep2 : ∀ j j' k k', ν^[k] (rep j) = ν^[k'] (rep j') → j = j') (f : P → M) :
    ∏ i, ∏ k ∈ Finset.range (minimalPeriod ν (rep i)), f (ν^[k] (rep i)) = ∏ p, f p := by
  rw [Finset.prod_sigma']
  refine Finset.prod_bij (fun x _ => ν^[x.2] (rep x.1)) (fun _ _ => Finset.mem_univ _) ?_ ?_
    (fun _ _ => rfl)
  · rintro ⟨i, k⟩ hx ⟨i', k'⟩ hx' h
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and] at hx hx'
    obtain rfl := hrep2 _ _ _ _ h
    obtain rfl := (iterate_eq_iterate_iff_of_lt_minimalPeriod hx hx').1 h
    rfl
  · intro p _
    obtain ⟨j, k, rfl⟩ := hrep1 p
    exact ⟨⟨j, k % minimalPeriod ν (rep j)⟩,
      by simpa using Nat.mod_lt _ (minimalPeriod_pos ν (rep j)), iterate_mod_minimalPeriod_eq⟩

section SegValue

open FundamentalGroup

variable [TopologicalSpace S] {A : Type*} [CommGroup A] {x₀ : S}
  {φ : FundamentalGroup S x₀ →* A} {η : ∀ y : S, Path x₀ y}

/-- **The values on the cores of a necklace of pieces.**  Let finitely many pieces `R p`, of
lengths `ℓ p`, each continued by the piece `R (ν p)`, be given, with bands `b i` which are the
bands of the chains of pieces starting at points `rep i`, one in each cycle of `ν`.  Let `F i` be
curves along the cores of the bands, continuous on a period, and `G p` curves along the cores
of the pieces, such that `F i s = G p (a + w s)` whenever the band `b i` is the piece `R p` near
`(s, 0)` after the change `x = a + w s`, `w > 0`, of the lengthwise parameter.  The product over
the bands of the values of a homomorphism from the fundamental group to a commutative group on
the periods of the curves `F i` is the product over the pieces of its values on the segments of
the curves `G p`. -/
theorem prod_segValue_eq_prod [Fintype P] {ρ : ℝ} (hρ : 0 < ρ) (hℓ : ∀ p, 0 < ℓ p)
    (hjoin : ∀ p x t, |x| < ρ → |t| ≤ 1 → R (ν p) (x, t) = R p (ℓ p + x, t)) {n : ℕ}
    (rep : Fin n → P) (hrep1 : ∀ p, ∃ j k, ν^[k] (rep j) = p)
    (hrep2 : ∀ j j' k k', ν^[k] (rep j) = ν^[k'] (rep j') → j = j') {b : Fin n → ℝ × ℝ → V}
    (hb : ∀ i s t, |t| ≤ 1 → b i (s, t) = bandMap R ℓ ν (rep i) (s, t)) {F : Fin n → ℝ → S}
    {G : P → ℝ → S}
    (hFG : ∀ (i : Fin n) (p : P) (a w s : ℝ), 0 < w →
      (∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), b i q = R p (a + w * q.1, q.2)) → F i s = G p (a + w * s))
    (hF : ∀ i, ContinuousOn (F i) (Icc 0 1)) :
    ∏ i, segValue φ η (F i) 0 1 = ∏ p, segValue φ η (G p) 0 (ℓ p) := by
  classical
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ p, m ≤ ℓ p := by
    rcases isEmpty_or_nonempty P with hP | hP
    · exact ⟨1, one_pos, fun p => isEmptyElim p⟩
    · obtain ⟨p₁, -, hp₁⟩ := Finset.exists_min_image Finset.univ ℓ Finset.univ_nonempty
      exact ⟨ℓ p₁, hℓ p₁, fun p => hp₁ p (Finset.mem_univ p)⟩
  rw [← prod_prod_range_minimalPeriod ν rep hrep1 hrep2 fun p => segValue φ η (G p) 0 (ℓ p)]
  exact Finset.prod_congr rfl fun i _ =>
    segValue_eq_prod_range ν hρ hm0 hm hjoin (rep i) (minimalPeriod_pos ν (rep i)) (hb i)
      (hFG i) (hF i)

end SegValue

end PieceGluing

end Skein
