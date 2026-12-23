/-
A square root frame at a ramification point and the functionals of the modes.
-/
import Canon.Lemmas.TopologicalRecursion.DeckInvolution
import Canon.Lemmas.TopologicalRecursion.ResidueCalculus
import Canon.Lemmas.TopologicalRecursion.Local.ModePolynomial

/-!
# Square root frames

A frame at a ramification point `a` is a coordinate `ρ` with `dx = κ ρ dρ`, together with its
inverse `τ`.  The functional of the mode `j` is `(2 j + 1)!!` times the Taylor coefficient of
order `2 j + 1` in `ρ`, and that of the moved mode `d` is `∑ m ≤ d, r m` times the functional of
`d - m`.  The even part of the differential of a test function is the sum of the functionals times
the modes of negative index.

## Main definitions

* `TopologicalRecursion.Local.IsLocalFrame`, `TopologicalRecursion.Local.pull`.
* `TopologicalRecursion.Local.modeTest`, `TopologicalRecursion.Local.movedTest`.
* `TopologicalRecursion.Local.IsUnitarySeries`, `TopologicalRecursion.Local.HasModes`.

## Main results

* `TopologicalRecursion.Local.IsLocalFrame.isApprox_evenPart_pull_deriv`: test functions.
* `TopologicalRecursion.Local.IsLocalFrame.isApprox_valueDiff`: the dilaton.
* `TopologicalRecursion.Local.IsLocalFrame.residue_mul_movedTest`: residues.
-/

noncomputable section

namespace TopologicalRecursion.Local

open Filter
open scoped Topology

/-- A coordinate `ρ` at `a` with `dx = κ ρ dρ` and inverse `τ`, for a curve with `dy a ≠ 0`. -/
structure IsLocalFrame (dx dy σ : ℂ → ℂ) (a : ℂ) (ρ τ : ℂ → ℂ) (κ : ℂ) : Prop where
  deck : IsDeckInvolution dx a σ
  analyticAt_dy : AnalyticAt ℂ dy a
  dy_ne : dy a ≠ 0
  analyticAt_coord : AnalyticAt ℂ ρ a
  coord_self : ρ a = 0
  analyticAt_inv : AnalyticAt ℂ τ 0
  inv_zero : τ 0 = a
  inv_coord : ∀ᶠ z in 𝓝 a, τ (ρ z) = z
  coord_inv : ∀ᶠ ζ in 𝓝 0, ρ (τ ζ) = ζ
  scale_ne : κ ≠ 0
  dx_eq : ∀ᶠ z in 𝓝 a, dx z = κ * ρ z * deriv ρ z

/-- The density in `ζ` of the differential `u dz` at `z = τ ζ`. -/
def pull (τ u : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  u (τ ζ) * deriv τ ζ

/-- The even part of a function. -/
def evenPart (f : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  (f ζ + f (-ζ)) / 2

/-- The functional of the mode `j`. -/
def modeTest (τ : ℂ → ℂ) (j : ℕ) (e : ℂ → ℂ) : ℂ :=
  modeNum j * taylorCoeff 0 (2 * j + 1) (e ∘ τ)

/-- The functional of the moved mode `d`. -/
def movedTest (r : ℕ → ℂ) (τ : ℂ → ℂ) (d : ℕ) (e : ℂ → ℂ) : ℂ :=
  ∑ m ∈ Finset.range (d + 1), r m * modeTest τ (d - m) e

/-- The series `R` satisfies `R (z) R (-z) = 1`. -/
def IsUnitarySeries (r : ℕ → ℂ) : Prop :=
  ∀ M : ℕ, ∑ m ∈ Finset.range (M + 1), (-1) ^ m * r m * r (M - m) = if M = 0 then 1 else 0

/-- The differentials of the moved functionals at points have the expansions of the moved modes:
the odd part is holomorphic and the even part is approximated to every order. -/
structure HasModes (r : ℕ → ℂ) (τ : ℂ → ℂ) : Prop where
  odd : ∀ d, ∃ o, AnalyticAt ℂ o 0 ∧ ∀ᶠ ζ in 𝓝[≠] (0 : ℂ),
    pull τ (fun p => movedTest r τ d (pointTest p)) ζ -
      pull τ (fun p => movedTest r τ d (pointTest p)) (-ζ) = o ζ
  even : ∀ d L Λ : ℕ, L + 2 * d + 2 ≤ 2 * Λ →
    IsApprox L (evenPart (pull τ fun p => movedTest r τ d (pointTest p))) (modePoly r Λ d)

theorem modeNum_mul (J : ℕ) :
    modeNum J * modeNum (-1 - J) * (-1) ^ J = 2 * (J : ℂ) + 1 := by
  have hne : ∏ p ∈ Finset.range J, (2 * (p : ℂ) + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun p _ => by exact_mod_cast Nat.succ_ne_zero (2 * p)
  have hsign : ((-1 : ℂ) ^ J) * (-1) ^ J = 1 := by
    rw [← pow_add, Even.neg_one_pow ⟨J, rfl⟩]
  rw [modeNum, modeNum, if_pos (by omega), if_neg (by omega),
    show (-1 - (-1 - (J : ℤ))).toNat = J by omega, Int.toNat_natCast, Finset.prod_range_succ]
  field_simp
  linear_combination (2 * (J : ℂ) + 1) * hsign

/-- The Taylor coefficients of a derivative. -/
theorem taylorCoeff_deriv (a : ℂ) (k : ℕ) (f : ℂ → ℂ) :
    taylorCoeff a k (deriv f) = ((k : ℂ) + 1) * taylorCoeff a (k + 1) f := by
  rw [taylorCoeff, taylorCoeff, iteratedDeriv_succ', Nat.factorial_succ]
  push_cast
  field_simp

/-- The even part of an analytic germ, to an even order. -/
theorem exists_evenPart_eq_sum {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (N : ℕ) :
    ∃ h, AnalyticAt ℂ h 0 ∧ ∀ ζ, evenPart f ζ =
      (∑ J ∈ Finset.range N, taylorCoeff 0 (2 * J) f * ζ ^ (2 * J)) + ζ ^ (2 * N) * h ζ := by
  obtain ⟨h, hh, he⟩ := exists_eq_sum_taylorCoeff hf (2 * N)
  have hneg : AnalyticAt ℂ (fun ζ => h (-ζ)) 0 :=
    AnalyticAt.fun_comp (by rwa [neg_zero]) analyticAt_id.neg
  refine ⟨fun ζ => (h ζ + h (-ζ)) / 2, (hh.fun_add hneg).fun_div analyticAt_const two_ne_zero,
    fun ζ => ?_⟩
  have hsum : ∀ M : ℕ, (∑ k ∈ Finset.range (2 * M), taylorCoeff 0 k f * ζ ^ k) +
      ∑ k ∈ Finset.range (2 * M), taylorCoeff 0 k f * (-ζ) ^ k =
      2 * ∑ J ∈ Finset.range M, taylorCoeff 0 (2 * J) f * ζ ^ (2 * J) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring]
      simp only [Finset.sum_range_succ]
      rw [mul_add, ← ih, pow_succ, pow_succ, Even.neg_pow (even_two_mul M)]
      ring
  rw [evenPart, he ζ, he (-ζ)]
  simp only [sub_zero]
  rw [Even.neg_pow (even_two_mul N)]
  linear_combination (hsum N) / 2

/-- Cancelling the series by its inverse. -/
theorem sum_movedTest {r : ℕ → ℂ} (hr : IsUnitarySeries r) (τ : ℂ → ℂ) (J : ℕ) (e : ℂ → ℂ) :
    ∑ m ∈ Finset.range (J + 1), (-1) ^ m * r m * movedTest r τ (J - m) e = modeTest τ J e := by
  classical
  have key : ∑ m ∈ Finset.range (J + 1), (-1) ^ m * r m * movedTest r τ (J - m) e =
      ∑ M ∈ Finset.range (J + 1),
        (∑ m ∈ Finset.range (M + 1), (-1) ^ m * r m * r (M - m)) * modeTest τ (J - M) e := by
    simp only [movedTest, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun p _ => (⟨p.1 + p.2, p.1⟩ : (_ : ℕ) × ℕ))
      (fun q _ => (⟨q.2, q.1 - q.2⟩ : (_ : ℕ) × ℕ)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
      omega
    · intro p _
      simp
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      simp [Nat.add_sub_cancel' (by omega : q.2 ≤ q.1)]
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      rw [Nat.add_sub_cancel_left, show J - p.1 - p.2 = J - (p.1 + p.2) by omega]
      ring
  rw [key, Finset.sum_eq_single 0 (fun M _ hM => by rw [hr M, if_neg hM, zero_mul])
    (by simp), hr 0, if_pos rfl, one_mul, Nat.sub_zero]

variable {dx dy σ : ℂ → ℂ} {a κ : ℂ} {ρ τ : ℂ → ℂ} {r : ℕ → ℂ}

namespace IsLocalFrame

variable (hF : IsLocalFrame dx dy σ a ρ τ κ)
include hF

theorem tendsto_inv : Tendsto τ (𝓝 0) (𝓝 a) := by
  have := hF.analyticAt_inv.continuousAt.tendsto
  rwa [hF.inv_zero] at this

theorem tendsto_coord : Tendsto ρ (𝓝 a) (𝓝 0) := by
  have := hF.analyticAt_coord.continuousAt.tendsto
  rwa [hF.coord_self] at this

theorem eventually_deriv_mul : ∀ᶠ ζ in 𝓝 0, deriv ρ (τ ζ) * deriv τ ζ = 1 := by
  filter_upwards [hF.coord_inv.eventually_nhds, hF.analyticAt_inv.eventually_analyticAt,
    hF.tendsto_inv.eventually hF.analyticAt_coord.eventually_analyticAt] with ζ h h1 h2
  exact ((h2.differentiableAt.hasDerivAt.comp ζ h1.differentiableAt.hasDerivAt).congr_of_eventuallyEq
    (EventuallyEq.symm h)).unique (hasDerivAt_id ζ)

theorem deriv_coord_ne : deriv ρ a ≠ 0 := by
  intro h
  have h1 := hF.eventually_deriv_mul.self_of_nhds
  rw [hF.inv_zero, h, zero_mul] at h1
  exact zero_ne_one h1

theorem deriv_inv_ne : deriv τ 0 ≠ 0 := by
  intro h
  have h1 := hF.eventually_deriv_mul.self_of_nhds
  rw [h, mul_zero] at h1
  exact zero_ne_one h1

theorem tendsto_inv_ne : Tendsto τ (𝓝[≠] 0) (𝓝[≠] a) := by
  refine tendsto_nhdsWithin_iff.2 ⟨hF.tendsto_inv.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hF.coord_inv, self_mem_nhdsWithin] with ζ h
    (hζ : ζ ≠ 0) (he : τ ζ = a)
  exact hζ (by rw [← h, he, hF.coord_self])

theorem tendsto_coord_ne : Tendsto ρ (𝓝[≠] a) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨hF.tendsto_coord.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hF.inv_coord, self_mem_nhdsWithin] with z h
    (hz : z ≠ a) (he : ρ z = 0)
  exact hz (by rw [← h, he, hF.inv_zero])

/-- In the frame the conjugation is the change of sign. -/
theorem eventually_coord_deck : ∀ᶠ z in 𝓝 a, ρ (σ z) = -ρ z := by
  have hd := hF.deriv_coord_ne
  have hρ : AnalyticAt ℂ (fun z => ρ z / deriv ρ a) a := hF.analyticAt_coord.fun_div analyticAt_const hd
  have h1 : deriv (fun z => ρ z / deriv ρ a) a = 1 := by
    rw [deriv_div_const, div_self hd]
  have hdx : ∀ᶠ z in 𝓝 a,
      dx z = κ * deriv ρ a ^ 2 * (ρ z / deriv ρ a) * deriv (fun z => ρ z / deriv ρ a) z := by
    filter_upwards [hF.dx_eq] with z hz
    rw [hz, deriv_div_const]
    field_simp
  have hc := hF.deck.eventually_coordinate hρ (by simp [hF.coord_self]) h1
    (mul_ne_zero hF.scale_ne (pow_ne_zero 2 hd)) hdx
  filter_upwards [hc] with z hz
  field_simp at hz
  exact hz

theorem eventually_deck_inv : ∀ᶠ ζ in 𝓝 0, σ (τ ζ) = τ (-ζ) := by
  have hlim : Tendsto (fun z => σ z) (𝓝 a) (𝓝 a) := by
    have := hF.deck.2.1.continuousAt.tendsto
    rwa [hF.deck.1] at this
  filter_upwards [hF.tendsto_inv.eventually hF.eventually_coord_deck,
    hF.tendsto_inv.eventually (hlim.eventually hF.inv_coord), hF.coord_inv] with ζ h1 h2 h3
  rw [← h2, h1, h3]

theorem eventually_deriv_deck :
    ∀ᶠ ζ in 𝓝 0, deriv σ (τ ζ) * deriv τ ζ = -deriv τ (-ζ) := by
  have hneg : Tendsto (fun ζ : ℂ => -ζ) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℂ))
  filter_upwards [hF.eventually_deck_inv.eventually_nhds,
    hF.analyticAt_inv.eventually_analyticAt,
    hneg.eventually hF.analyticAt_inv.eventually_analyticAt,
    hF.tendsto_inv.eventually hF.deck.2.1.eventually_analyticAt] with ζ h h1 h2 h3
  have e1 := h3.differentiableAt.hasDerivAt.comp ζ h1.differentiableAt.hasDerivAt
  have e2 := h2.differentiableAt.hasDerivAt.comp ζ (hasDerivAt_neg ζ)
  rw [mul_neg_one] at e2
  exact e1.unique (e2.congr_of_eventuallyEq h)

theorem analyticAt_comp_inv {e : ℂ → ℂ} (he : AnalyticAt ℂ e a) :
    AnalyticAt ℂ (e ∘ τ) 0 :=
  AnalyticAt.comp (by rwa [hF.inv_zero]) hF.analyticAt_inv

/-- The pull-back of the differential of a function. -/
theorem pull_deriv_eventuallyEq {e : ℂ → ℂ} (he : AnalyticAt ℂ e a) :
    pull τ (deriv e) =ᶠ[𝓝 0] deriv (e ∘ τ) := by
  filter_upwards [hF.tendsto_inv.eventually he.eventually_analyticAt,
    hF.analyticAt_inv.eventually_analyticAt] with ζ h1 h2
  exact (h1.differentiableAt.hasDerivAt.comp ζ h2.differentiableAt.hasDerivAt).deriv.symm

theorem evenPart_pull_deriv_eventuallyEq {e : ℂ → ℂ} (he : AnalyticAt ℂ e a) :
    evenPart (pull τ (deriv e)) =ᶠ[𝓝 0] evenPart (deriv (e ∘ τ)) := by
  have hneg : Tendsto (fun ζ : ℂ => -ζ) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℂ))
  filter_upwards [hF.pull_deriv_eventuallyEq he,
    hneg.eventually (hF.pull_deriv_eventuallyEq he)] with ζ h1 h2
  simp only [evenPart, h1, h2]

/-- **The differential of a test function** is the sum of the moved functionals times the modes
of negative index. -/
theorem isApprox_evenPart_pull_deriv (hr : IsUnitarySeries r) {e : ℂ → ℂ}
    (he : AnalyticAt ℂ e a) {L N : ℕ} (hL : L ≤ 2 * N) :
    IsApprox L (evenPart (pull τ (deriv e))) fun ζ => ∑ d ∈ Finset.range N,
      (-1) ^ d * movedTest r τ d e * modePoly r N (-1 - d) ζ := by
  classical
  obtain ⟨h, hh, hev⟩ := exists_evenPart_eq_sum (hF.analyticAt_comp_inv he).deriv N
  set box := Finset.range N ×ˢ Finset.range N
  set T : ℕ × ℕ → ℂ := fun p =>
    (-1) ^ p.1 * movedTest r τ p.1 e * (r p.2 * modeNum (-1 - (p.1 + p.2 : ℕ))) with hT
  have hcoef : ∀ J ∈ Finset.range N, taylorCoeff 0 (2 * J) (deriv (e ∘ τ)) =
      ∑ p ∈ box with p.1 + p.2 = J, T p := by
    intro J hJ
    have e1 : ∑ p ∈ box with p.1 + p.2 = J, T p = ∑ m ∈ Finset.range (J + 1),
        (-1) ^ (J - m) * movedTest r τ (J - m) e * (r m * modeNum (-1 - J)) := by
      refine Finset.sum_bij' (fun p _ => p.2) (fun m _ => (J - m, m)) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, box, Finset.mem_product, Finset.mem_range] at hp ⊢
        omega
      · intro m hm
        have := Finset.mem_range.1 hJ
        simp only [Finset.mem_filter, box, Finset.mem_product, Finset.mem_range] at hm ⊢
        omega
      · intro p hp
        simp only [Finset.mem_filter] at hp
        refine Prod.ext ?_ rfl
        simp only
        omega
      · intro m hm
        rfl
      · intro p hp
        simp only [Finset.mem_filter] at hp
        simp only [hT, show J - p.2 = p.1 by omega, hp.2]
    have e2 : ∀ m ∈ Finset.range (J + 1),
        (-1) ^ (J - m) * movedTest r τ (J - m) e * (r m * modeNum (-1 - J)) =
          (-1) ^ J * modeNum (-1 - J) * ((-1) ^ m * r m * movedTest r τ (J - m) e) := by
      intro m hm
      have hmJ : m ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      have : ((-1 : ℂ) ^ (J - m)) = (-1) ^ J * (-1) ^ m := by
        rw [← pow_add, show J + m = J - m + 2 * m by omega, pow_add, pow_mul, neg_one_sq, one_pow,
          mul_one]
      rw [this]
      ring
    rw [e1, Finset.sum_congr rfl e2, ← Finset.mul_sum, sum_movedTest hr τ J e,
      taylorCoeff_deriv, modeTest]
    have hnum := modeNum_mul J
    push_cast
    linear_combination -(taylorCoeff 0 (2 * J + 1) (e ∘ τ)) * hnum
  refine ⟨fun ζ => ζ ^ (2 * N - L) * (h ζ - ∑ p ∈ box with N ≤ p.1 + p.2,
      T p * ζ ^ (2 * (p.1 + p.2) - 2 * N)),
    (analyticAt_id.pow _).fun_mul (hh.fun_sub (Finset.analyticAt_fun_sum _ fun p _ =>
      analyticAt_const.fun_mul (analyticAt_id.pow _))), ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hF.evenPart_pull_deriv_eventuallyEq he),
    self_mem_nhdsWithin] with ζ hζe (hζ : ζ ≠ 0)
  rw [hζe, hev ζ, Finset.sum_congr rfl fun J hJ => by rw [hcoef J hJ, Finset.sum_mul]]
  have hpoly : ∑ d ∈ Finset.range N, (-1) ^ d * movedTest r τ d e * modePoly r N (-1 - d) ζ =
      ∑ p ∈ box, T p * ζ ^ (2 * (p.1 + p.2)) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [modePoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show 2 * ((m : ℤ) - (-1 - (d : ℤ))) - 2 = ((2 * (d + m) : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, show (-1 : ℤ) - (d : ℤ) - (m : ℕ) = -1 - ((d + m : ℕ) : ℤ) by push_cast; ring]
    simp only [hT]
    ring
  have hlow : ∑ J ∈ Finset.range N, ∑ p ∈ box with p.1 + p.2 = J, T p * ζ ^ (2 * J) =
      ∑ p ∈ box with p.1 + p.2 < N, T p * ζ ^ (2 * (p.1 + p.2)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range N) (g := fun p : ℕ × ℕ => p.1 + p.2)
      (fun p hp => Finset.mem_range.2 (Finset.mem_filter.1 hp).2)]
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [Finset.filter_filter]
    refine Finset.sum_congr (Finset.filter_congr fun p _ => ?_) fun p hp => ?_
    · exact ⟨fun h => ⟨h ▸ Finset.mem_range.1 hJ, h⟩, fun h => h.2⟩
    · simp only [Finset.mem_filter] at hp
      rw [hp.2.2]
  have hhigh : ζ ^ (2 * N) * ∑ p ∈ box with N ≤ p.1 + p.2,
        T p * ζ ^ (2 * (p.1 + p.2) - 2 * N) =
      ∑ p ∈ box with N ≤ p.1 + p.2, T p * ζ ^ (2 * (p.1 + p.2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp2 := (Finset.mem_filter.1 hp).2
    rw [mul_left_comm, ← pow_add, show 2 * N + (2 * (p.1 + p.2) - 2 * N) = 2 * (p.1 + p.2) by omega]
  have hsplit := Finset.sum_filter_add_sum_filter_not box (fun p => p.1 + p.2 < N)
    fun p => T p * ζ ^ (2 * (p.1 + p.2))
  simp only [not_lt] at hsplit
  have hpow : ζ ^ L * ζ ^ (2 * N - L) = ζ ^ (2 * N) := by
    rw [← pow_add, show L + (2 * N - L) = 2 * N by omega]
  rw [hlow, hpoly, ← hsplit, ← mul_assoc, hpow, mul_sub, hhigh]
  ring

/-- **The dilaton**: `(y - y ∘ σ) ζ` in the frame. -/
theorem isApprox_valueDiff {lam : ℂ}
    (hy : ∀ J : ℕ, lam * κ * taylorCoeff 0 (2 * J) (pull τ dy) = r J * modeNum (-1 - J))
    {L N : ℕ} (hL : L ≤ 2 * N) :
    IsApprox L (fun ζ => lam * κ * (valueDiff dy (τ ζ) (τ (-ζ)) * ζ))
      fun ζ => -2 * modePoly r N (-2) ζ := by
  obtain ⟨G, hG, hG', hGe⟩ := exists_valueDiff_eq_sub hF.analyticAt_dy
  have hneg : Tendsto (fun ζ : ℂ => -ζ) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℂ))
  have hf : AnalyticAt ℂ (G ∘ τ) 0 := hF.analyticAt_comp_inv hG
  have hd : deriv (G ∘ τ) =ᶠ[𝓝 0] pull τ dy := by
    filter_upwards [hF.pull_deriv_eventuallyEq hG, hF.tendsto_inv.eventually hG'] with ζ h1 h2
    rw [← h1, pull, pull, h2]
  obtain ⟨h, hh, hev⟩ := exists_eq_sum_taylorCoeff hf (2 * N + 1)
  have hnegh : AnalyticAt ℂ (fun ζ => h (-ζ)) 0 :=
    AnalyticAt.fun_comp (by rwa [neg_zero]) analyticAt_id.neg
  have hcoef : ∀ J : ℕ, lam * κ * taylorCoeff 0 (2 * J + 1) (G ∘ τ) =
      -(r J * modeNum (-2 - J)) := by
    intro J
    have h1 := hy J
    rw [← taylorCoeff_congr hd, taylorCoeff_deriv] at h1
    have h2 : modeNum (-1 - (J : ℤ)) = -((2 * (J : ℂ) + 1) * modeNum (-2 - J)) := by
      have hne : ∏ p ∈ Finset.range J, (2 * (p : ℂ) + 1) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun p _ => by exact_mod_cast Nat.succ_ne_zero (2 * p)
      have hJ : (2 * (J : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * J)
      rw [modeNum, modeNum, if_neg (by omega), if_neg (by omega),
        show (-1 - (-1 - (J : ℤ))).toNat = J by omega,
        show (-1 - (-2 - (J : ℤ))).toNat = J + 1 by omega, Finset.prod_range_succ, pow_succ]
      field_simp
    rw [h2] at h1
    push_cast at h1
    have hJ : (2 * (J : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * J)
    refine mul_left_cancel₀ hJ ?_
    linear_combination h1
  refine ⟨fun ζ => lam * κ * (ζ ^ (2 * N + 2 - L) * (h ζ + h (-ζ))),
    analyticAt_const.fun_mul ((analyticAt_id.pow _).fun_mul (hh.fun_add hnegh)), ?_⟩
  have hlim : Tendsto (fun ζ => (τ ζ, τ (-ζ))) (𝓝 0) (𝓝 (a, a)) :=
    hF.tendsto_inv.prodMk_nhds (hF.tendsto_inv.comp hneg)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hlim.eventually hGe), self_mem_nhdsWithin]
    with ζ hζ (hζ0 : ζ ≠ 0)
  have e1 := hev ζ
  have e2 := hev (-ζ)
  simp only [Function.comp_apply, sub_zero] at e1 e2
  rw [hζ, e1, e2]
  have hsum : ∀ M : ℕ, (∑ k ∈ Finset.range (2 * M + 1), taylorCoeff 0 k (G ∘ τ) * ζ ^ k) -
      ∑ k ∈ Finset.range (2 * M + 1), taylorCoeff 0 k (G ∘ τ) * (-ζ) ^ k =
      2 * ∑ J ∈ Finset.range M, taylorCoeff 0 (2 * J + 1) (G ∘ τ) * ζ ^ (2 * J + 1) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) + 1 = 2 * M + 1 + 1 + 1 by ring]
      simp only [Finset.sum_range_succ]
      rw [mul_add, ← ih]
      simp only [pow_succ, Even.neg_pow (even_two_mul M), Finset.sum_range_succ]
      ring
  have hpoly : -2 * modePoly r N (-2) ζ =
      2 * ∑ J ∈ Finset.range N, lam * κ * taylorCoeff 0 (2 * J + 1) (G ∘ τ) * ζ ^ (2 * J + 1) *
        ζ := by
    rw [modePoly, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hcoef, show 2 * ((J : ℤ) - -2) - 2 = ((2 * J + 1 + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, pow_succ]
    ring
  have hpow : ζ ^ L * ζ ^ (2 * N + 2 - L) = ζ ^ (2 * N + 1) * ζ := by
    rw [← pow_add, ← pow_succ, show L + (2 * N + 2 - L) = 2 * N + 1 + 1 by omega]
  have hodd : (-ζ) ^ (2 * N + 1) = -(ζ ^ (2 * N + 1)) := Odd.neg_pow (odd_two_mul_add_one N) ζ
  have hfac : ∑ J ∈ Finset.range N,
        lam * κ * taylorCoeff 0 (2 * J + 1) (G ∘ τ) * ζ ^ (2 * J + 1) * ζ =
      lam * κ * (∑ J ∈ Finset.range N, taylorCoeff 0 (2 * J + 1) (G ∘ τ) * ζ ^ (2 * J + 1)) * ζ := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun J _ => by ring
  rw [hpoly, hfac, hodd]
  linear_combination lam * κ * ζ * hsum N - lam * κ * (h ζ + h (-ζ)) * hpow

/-- A residue against a differential with the expansion of the moved mode `d` is the moved
functional `d`. -/
theorem residue_mul_of_mode {u : ℂ → ℂ} {d : ℕ} {e : ℂ → ℂ} (he : AnalyticAt ℂ e a)
    (hmer : MeromorphicAt u a)
    (hodd : ∃ o, AnalyticAt ℂ o 0 ∧ ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), pull τ u ζ - pull τ u (-ζ) = o ζ)
    (heven : IsApprox 0 (evenPart (pull τ u)) (modePoly r (d + 1) d)) :
    residue (fun z => e z * u z) a = movedTest r τ d e := by
  classical
  have hf : MeromorphicAt (fun z => e z * u z) a := he.meromorphicAt.fun_mul hmer
  rw [← residue_comp_mul_deriv hF.analyticAt_inv hF.inv_zero hF.deriv_inv_ne hf]
  obtain ⟨o, ho, hoe⟩ := hodd
  obtain ⟨h, hh, hhe⟩ := heven
  set E : ℂ → ℂ := e ∘ τ with hE
  have hEan : AnalyticAt ℂ E 0 := hF.analyticAt_comp_inv he
  have hrest : AnalyticAt ℂ (fun ζ => E ζ * (h ζ + o ζ / 2)) 0 :=
    hEan.fun_mul (hh.fun_add (ho.fun_div analyticAt_const two_ne_zero))
  have hterm : ∀ m : ℕ, MeromorphicAt (fun ζ => E ζ * ζ ^ (2 * ((m : ℤ) - d) - 2)) 0 :=
    fun m => hEan.meromorphicAt.fun_mul ((MeromorphicAt.id 0).fun_zpow _)
  have hev : (fun ζ => e (τ ζ) * u (τ ζ) * deriv τ ζ) =ᶠ[𝓝[≠] 0] fun ζ =>
      (∑ m ∈ Finset.range (d + 1),
        r m * modeNum ((d : ℤ) - m) * (E ζ * ζ ^ (2 * ((m : ℤ) - d) - 2))) +
        E ζ * (h ζ + o ζ / 2) := by
    filter_upwards [hoe, hhe] with ζ h1 h2
    simp only [evenPart, pow_zero, one_mul] at h2
    have hg : u (τ ζ) * deriv τ ζ = modePoly r (d + 1) d ζ + h ζ + o ζ / 2 := by
      rw [← h2, ← h1]
      simp only [pull]
      ring
    have hsum : ∑ m ∈ Finset.range (d + 1),
        r m * modeNum ((d : ℤ) - m) * (E ζ * ζ ^ (2 * ((m : ℤ) - d) - 2)) =
        E ζ * modePoly r (d + 1) d ζ := by
      rw [modePoly, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [hsum, show e (τ ζ) = E ζ from rfl, mul_assoc, hg]
    ring
  rw [residue_congr hev, residue_add (MeromorphicAt.fun_sum fun m _ =>
    (MeromorphicAt.const _ 0).fun_mul (hterm m)) hrest.meromorphicAt,
    residue_eq_zero_of_analyticAt hrest, add_zero,
    residue_sum _ fun m _ => (MeromorphicAt.const _ 0).fun_mul (hterm m), movedTest]
  refine Finset.sum_congr rfl fun m hm' => ?_
  have hmd : m ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm')
  rw [residue_const_mul (hterm m), modeTest, show ((d - m : ℕ) : ℤ) = (d : ℤ) - m by omega,
    ← mul_assoc]
  congr 1
  have h2 := residue_div_pow hEan (2 * (d - m) + 1)
  rw [taylorCoeff, ← h2]
  refine residue_congr (Eventually.of_forall fun ζ => ?_)
  simp only [sub_zero]
  rw [show 2 * ((m : ℤ) - d) - 2 = -(((2 * (d - m) + 1 + 1 : ℕ)) : ℤ) by omega, zpow_neg,
    zpow_natCast, div_eq_mul_inv]

/-- A residue against the differential of a moved functional is that functional. -/
theorem residue_mul_movedTest (hm : HasModes r τ) (d : ℕ) {e : ℂ → ℂ} (he : AnalyticAt ℂ e a)
    (hmer : MeromorphicAt (fun z => movedTest r τ d (pointTest z)) a) :
    residue (fun z => e z * movedTest r τ d (pointTest z)) a = movedTest r τ d e :=
  hF.residue_mul_of_mode he hmer (hm.odd d) (hm.even d 0 (d + 1) (by omega))

end IsLocalFrame

end TopologicalRecursion.Local
