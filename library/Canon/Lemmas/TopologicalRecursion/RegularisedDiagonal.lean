/-
The bidifferential at conjugate points and the Schwarzian derivatives at a ramification point.
-/
import Canon.Lemmas.TopologicalRecursion.DeckInvolution
import Canon.Lemmas.TopologicalRecursion.Expansion
import Canon.Lemmas.TopologicalRecursion.Schwarzian

/-!
# The regularised diagonal at a ramification point

At a simple zero `a` of `dx` with conjugation `σ` the quantity
`-2 S(x) + S(σ) + 12 σ' / (z - σ z)²`, with `S` the Schwarzian derivative, has a double zero: in
the coordinate `τ` with `x = x a + c τ² / 2` the double poles cancel, the constant terms are both
multiples of the Schwarzian derivative of `τ` at `a`, and the rest is even in `τ`.

## Main result

* `TopologicalRecursion.IsDeckInvolution.exists_regularised_eq`: the double zero.
-/

noncomputable section

namespace TopologicalRecursion

open Filter
open scoped Topology

/-- An analytic even function that vanishes at `0` has a double zero there. -/
theorem exists_eq_sq_mul_of_even {B : ℂ → ℂ} (hB : AnalyticAt ℂ B 0) (h0 : B 0 = 0)
    (heven : ∀ u, B (-u) = B u) : ∃ r, AnalyticAt ℂ r 0 ∧ ∀ u, B u = u ^ 2 * r u := by
  obtain ⟨r, hr, he⟩ := exists_eq_sum_taylorCoeff hB 2
  refine ⟨r, hr, fun u => ?_⟩
  have h1 : deriv B 0 = 0 := by
    have h := deriv_comp_neg (f := B) (x := 0)
    rw [funext heven, neg_zero] at h
    linear_combination h / 2
  rw [he u]
  simp [Finset.sum_range_succ, taylorCoeff, h0, h1]

variable {dx σ τ φ : ℂ → ℂ} {a : ℂ}

/-- The Schwarzian derivative of `x` in a square root coordinate. -/
theorem schwarzianOf_eq_of_coordinate {c : ℂ} {z : ℂ} (hc : c ≠ 0) (hτ : AnalyticAt ℂ τ z)
    (he : ∀ᶠ w in 𝓝 z, dx w = c * τ w * deriv τ w) (h0 : τ z ≠ 0) (h1 : deriv τ z ≠ 0) :
    schwarzianOf dx z = schwarzianOf (deriv τ) z - 3 / 2 * (deriv τ z / τ z) ^ 2 := by
  have hd : ∀ {F : ℂ → ℂ} {w : ℂ}, AnalyticAt ℂ F w → HasDerivAt F (deriv F w) w :=
    fun h => h.differentiableAt.hasDerivAt
  have e1 : deriv dx =ᶠ[𝓝 z] fun w => c * (deriv τ w ^ 2 + τ w * deriv (deriv τ) w) := by
    filter_upwards [hτ.eventually_analyticAt.eventually_nhds,
      he.eventually_nhds] with w hw hew
    rw [Filter.EventuallyEq.deriv_eq hew]
    refine ((((hd hw.self_of_nhds).const_mul c).fun_mul (hd hw.self_of_nhds.deriv)).congr_deriv
      ?_).deriv
    ring
  have e2 : deriv (deriv dx) z =
      c * (3 * deriv τ z * deriv (deriv τ) z + τ z * deriv (deriv (deriv τ)) z) := by
    rw [Filter.EventuallyEq.deriv_eq e1]
    refine (((((hd hτ.deriv).fun_pow 2).fun_add
      ((hd hτ).fun_mul (hd hτ.deriv.deriv))).const_mul c).congr_deriv ?_).deriv
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  rw [schwarzianOf, schwarzianOf, e2, e1.self_of_nhds, he.self_of_nhds]
  field_simp
  ring

/-- The Schwarzian derivative of a conjugation in terms of that of a square root coordinate. -/
theorem schwarzianOf_deriv_eq_of_coordinate {z : ℂ} (hσ : AnalyticAt ℂ σ z)
    (hτσ : AnalyticAt ℂ τ (σ z))
    (he : ∀ᶠ w in 𝓝 z, τ (σ w) = -τ w) (h1 : deriv τ z ≠ 0) :
    schwarzianOf (deriv σ) z =
      schwarzianOf (deriv τ) z - schwarzianOf (deriv τ) (σ z) * deriv σ z ^ 2 := by
  obtain ⟨a1, a2, a3⟩ := deriv_three_of_eventuallyEq hτσ hσ he
  have n1 : deriv (fun w => -τ w) = fun w => -deriv τ w := funext fun w => deriv.neg
  have n2 : deriv (fun w => -deriv τ w) = fun w => -deriv (deriv τ) w := funext fun w => deriv.neg
  have n3 : deriv (fun w => -deriv (deriv τ) w) = fun w => -deriv (deriv (deriv τ)) w :=
    funext fun w => deriv.neg
  simp only [n1, n2, n3] at a1 a2 a3
  have s1 : deriv σ z ≠ 0 := fun h => h1 (by rw [h, mul_zero] at a1; exact neg_eq_zero.1 a1.symm)
  have t1 : deriv τ (σ z) ≠ 0 := fun h =>
    h1 (by rw [h, zero_mul] at a1; exact neg_eq_zero.1 a1.symm)
  have b1 : deriv τ z = -(deriv τ (σ z) * deriv σ z) := by linear_combination a1
  have b2 : deriv (deriv τ) z = -(deriv (deriv τ) (σ z) * deriv σ z ^ 2 +
      deriv τ (σ z) * deriv (deriv σ) z) := by linear_combination a2
  have b3 : deriv (deriv (deriv τ)) z = -(deriv (deriv (deriv τ)) (σ z) * deriv σ z ^ 3 +
      3 * deriv (deriv τ) (σ z) * deriv σ z * deriv (deriv σ) z +
      deriv τ (σ z) * deriv (deriv (deriv σ)) z) := by linear_combination a3
  simp only [schwarzianOf, b1, b2, b3]
  field_simp
  ring

/-- In a coordinate `u` the regularised diagonal is an even function vanishing at `0`. -/
theorem exists_regularised_coordinate_eq (hτ : AnalyticAt ℂ τ a)
    (hτ1 : deriv τ a = 1) (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = a) (hφ1 : deriv φ 0 = 1)
    (hr : ∀ᶠ u in 𝓝 0, τ (φ u) = u) :
    ∃ r, AnalyticAt ℂ r 0 ∧ ∀ᶠ u in 𝓝[≠] 0,
      3 / u ^ 2 - schwarzianOf (deriv τ) (φ u) / deriv τ (φ u) ^ 2 -
          schwarzianOf (deriv τ) (φ (-u)) / deriv τ (φ (-u)) ^ 2 -
          12 * (deriv φ u * deriv φ (-u)) / (φ u - φ (-u)) ^ 2 = u ^ 2 * r u := by
  set p₂ := taylorCoeff 0 2 φ with hp₂
  set p₃ := taylorCoeff 0 3 φ with hp₃
  obtain ⟨r, hran, hexp⟩ := exists_eq_sum_taylorCoeff hφ 4
  have hexp' : ∀ u, φ u = a + u + p₂ * u ^ 2 + p₃ * u ^ 3 + u ^ 4 * r u := fun u => by
    have h1 : taylorCoeff 0 1 φ = 1 := by simp [taylorCoeff, hφ1]
    rw [hexp u]
    simp [Finset.sum_range_succ, taylorCoeff_zero, hφ0, h1, hp₂, hp₃]
  set e : ℂ → ℂ := fun u => 4 * r u + u * deriv r u with hedef
  have hean : AnalyticAt ℂ e 0 :=
    (analyticAt_const.mul hran).add (analyticAt_id.mul hran.deriv)
  have hder : ∀ᶠ u in 𝓝 0,
      deriv φ u = 1 + 2 * p₂ * u + 3 * p₃ * u ^ 2 + u ^ 3 * e u := by
    filter_upwards [hran.eventually_analyticAt] with u hu
    have h : HasDerivAt (fun w => a + w + p₂ * w ^ 2 + p₃ * w ^ 3 + w ^ 4 * r w)
        (1 + p₂ * ((2 : ℕ) * u ^ 1 * 1) + p₃ * ((3 : ℕ) * u ^ 2 * 1) +
          ((4 : ℕ) * u ^ 3 * 1 * r u + u ^ 4 * deriv r u)) u :=
      ((((hasDerivAt_id u).const_add a).fun_add
        (((hasDerivAt_id u).fun_pow 2).const_mul p₂)).fun_add
        (((hasDerivAt_id u).fun_pow 3).const_mul p₃)).fun_add
        (((hasDerivAt_id u).fun_pow 4).fun_mul hu.differentiableAt.hasDerivAt)
    rw [(h.congr_of_eventuallyEq (Eventually.of_forall hexp')).deriv, hedef]
    push_cast
    ring
  set D : ℂ → ℂ := fun u => 1 + p₃ * u ^ 2 + u ^ 3 * ((r u - r (-u)) / 2) with hDdef
  set M : ℂ → ℂ := fun u => 4 * p₂ ^ 2 - 4 * p₃ + 2 * u * ((r u - r (-u)) / 2) +
    u ^ 2 * (p₃ + u * ((r u - r (-u)) / 2)) ^ 2 - 9 * p₃ ^ 2 * u ^ 2 -
    u * ((1 + 3 * p₃ * u ^ 2) * (e u - e (-u)) - 2 * p₂ * u * (e u + e (-u))) +
    u ^ 4 * (e u * e (-u)) with hMdef
  set h : ℂ → ℂ := fun u => schwarzianOf (deriv τ) (φ u) / deriv τ (φ u) ^ 2 with hhdef
  set B : ℂ → ℂ := fun u => 3 * M u / D u ^ 2 - h u - h (-u) with hBdef
  have hneg : ∀ {F : ℂ → ℂ}, AnalyticAt ℂ F 0 → AnalyticAt ℂ (fun u => F (-u)) 0 := fun hF =>
    AnalyticAt.fun_comp (by rwa [neg_zero]) analyticAt_id.neg
  have ho := (hran.fun_sub (hneg hran)).div (analyticAt_const (v := (2 : ℂ))) two_ne_zero
  have hu : AnalyticAt ℂ (fun u : ℂ => u) 0 := analyticAt_id
  have hk : ∀ k : ℂ, AnalyticAt ℂ (fun _ : ℂ => k) 0 := fun _ => analyticAt_const
  have hD : AnalyticAt ℂ D 0 :=
    ((hk 1).fun_add ((hk p₃).fun_mul (hu.fun_pow 2))).fun_add ((hu.fun_pow 3).fun_mul ho)
  have hM : AnalyticAt ℂ M 0 :=
    (((((hk _).fun_add (((hk 2).fun_mul hu).fun_mul ho)).fun_add
      ((hu.fun_pow 2).fun_mul (((hk p₃).fun_add (hu.fun_mul ho)).fun_pow 2))).fun_sub
      ((hk _).fun_mul (hu.fun_pow 2))).fun_sub
      (hu.fun_mul ((((hk 1).fun_add ((hk _).fun_mul (hu.fun_pow 2))).fun_mul
        (hean.fun_sub (hneg hean))).fun_sub
          (((hk _).fun_mul hu).fun_mul (hean.fun_add (hneg hean)))))).fun_add
      ((hu.fun_pow 4).fun_mul (hean.fun_mul (hneg hean)))
  have hτ' : deriv τ (φ 0) ≠ 0 := by rw [hφ0, hτ1]; exact one_ne_zero
  have hτφ : AnalyticAt ℂ τ (φ 0) := hφ0 ▸ hτ
  have hh : AnalyticAt ℂ h 0 := by
    refine AnalyticAt.fun_comp (g := fun w => schwarzianOf (deriv τ) w / deriv τ w ^ 2) ?_ hφ
    have := hτφ.deriv
    have := hτφ.deriv.deriv
    have := hτφ.deriv.deriv.deriv
    unfold schwarzianOf
    fun_prop (disch := simp [hτ'])
  have hB : AnalyticAt ℂ B 0 := by
    simp only [hBdef]
    exact ((((analyticAt_const.mul hM).div (hD.pow 2) (by simp [hDdef])).sub hh).sub (hneg hh))
  obtain ⟨a1, a2, a3⟩ := deriv_three_of_eventuallyEq (f := τ) (g := φ) (h := id) hτφ hφ hr
  have hid : deriv (id : ℂ → ℂ) = fun _ => 1 := deriv_id'
  simp only [hid, deriv_const', hφ0, hτ1, hφ1, deriv_const] at a1 a2 a3
  have hp2 : deriv (deriv φ) 0 = 2 * p₂ := by
    rw [hp₂]
    simp [taylorCoeff, iteratedDeriv_succ, iteratedDeriv_zero, Nat.factorial]
    ring
  have hp3 : deriv (deriv (deriv φ)) 0 = 6 * p₃ := by
    rw [hp₃]
    simp [taylorCoeff, iteratedDeriv_succ, iteratedDeriv_zero, Nat.factorial]
    ring
  have hB0 : B 0 = 0 := by
    have h2 : deriv (deriv τ) a = -(2 * p₂) := by linear_combination a2 - hp2
    have h3 : deriv (deriv (deriv τ)) a = 12 * p₂ ^ 2 - 6 * p₃ := by
      linear_combination a3 - 3 * deriv (deriv φ) 0 * h2 + 6 * p₂ * hp2 - hp3
    simp [hBdef, hMdef, hDdef, hhdef, schwarzianOf, hφ0, hτ1, h2, h3]
    ring
  have heven : ∀ u, B (-u) = B u := fun u => by
    simp only [hBdef, hMdef, hDdef, neg_neg]
    ring
  obtain ⟨s, hs, hBs⟩ := exists_eq_sq_mul_of_even hB hB0 heven
  refine ⟨s, hs, ?_⟩
  have hlim : Tendsto (fun u : ℂ => -u) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℂ))
  have hD0 : ∀ᶠ u in 𝓝 0, D u ≠ 0 := hD.continuousAt.eventually_ne (by simp [hDdef])
  filter_upwards [mem_nhdsWithin_of_mem_nhds hder,
    mem_nhdsWithin_of_mem_nhds (hlim.eventually hder), mem_nhdsWithin_of_mem_nhds hD0,
    self_mem_nhdsWithin] with u e1 e2 e3 (e4 : u ≠ 0)
  have hdiff : φ u - φ (-u) = 2 * u * D u := by
    rw [hexp' u, hexp' (-u), hDdef]
    ring
  have hprod : deriv φ u * deriv φ (-u) = D u ^ 2 - u ^ 2 * M u := by
    rw [e1, e2, hDdef, hMdef]
    ring
  rw [← hBs, hdiff, hprod]
  show 3 / u ^ 2 - h u - h (-u) - _ = 3 * M u / D u ^ 2 - h u - h (-u)
  field_simp
  ring

/-- **The double zero of the regularised diagonal** at a ramification point. -/
theorem IsDeckInvolution.exists_regularised_eq (hσ : IsDeckInvolution dx a σ)
    (hdx : AnalyticAt ℂ dx a) (h0 : dx a = 0) (h1 : deriv dx a ≠ 0) :
    ∃ r, AnalyticAt ℂ r a ∧ ∀ᶠ z in 𝓝[≠] a,
      -2 * schwarzianOf dx z + schwarzianOf (deriv σ) z + 12 * deriv σ z / (z - σ z) ^ 2 =
        (z - a) ^ 2 * r z := by
  obtain ⟨τ, hτ, hτ0, hτ1, he⟩ := exists_squareRootCoordinate hdx h0 h1
  obtain ⟨φ, hφ, hφ0, hφ1, hl, hr⟩ := exists_localInverse hτ (by simp [hτ1])
  rw [hτ0] at hφ hφ0 hr hφ1
  rw [hτ1, inv_one] at hφ1
  obtain ⟨s, hs, hser⟩ := exists_regularised_coordinate_eq hτ hτ1 hφ hφ0 hφ1 hr
  have hc := hσ.eventually_coordinate hτ hτ0 hτ1 h1 he
  have hlim : Tendsto σ (𝓝 a) (𝓝 a) := by
    have := hσ.2.1.continuousAt.tendsto
    rwa [hσ.1] at this
  have hτlim : Tendsto τ (𝓝 a) (𝓝 0) := by
    have := hτ.continuousAt.tendsto
    rwa [hτ0] at this
  have hne : ∀ᶠ z in 𝓝[≠] a, τ z ≠ 0 := by
    have h : HasDerivAt τ 1 a := hτ1 ▸ hτ.differentiableAt.hasDerivAt
    exact h.eventually_ne one_ne_zero
  have hτp : Tendsto τ (𝓝[≠] a) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hτlim.mono_left nhdsWithin_le_nhds, hne⟩
  have hd1 : ∀ᶠ z in 𝓝 a, deriv τ z ≠ 0 := hτ.deriv.continuousAt.eventually_ne (by simp [hτ1])
  have hinv : ∀ᶠ z in 𝓝 a, deriv φ (τ z) * deriv τ z = 1 := by
    filter_upwards [hl.eventually_nhds, hτ.eventually_analyticAt,
      hτlim.eventually hφ.eventually_analyticAt] with z hlz hz hz'
    have h := ((hz'.differentiableAt.hasDerivAt.comp z
      hz.differentiableAt.hasDerivAt).congr_of_eventuallyEq (EventuallyEq.symm hlz))
    exact h.unique (hasDerivAt_id z)
  refine ⟨fun z => deriv τ z ^ 2 * dslope τ a z ^ 2 * s (τ z),
    ((hτ.deriv.pow 2).mul ((analyticAt_dslope_self hτ).pow 2)).mul
      (AnalyticAt.fun_comp (by rwa [hτ0]) hτ), ?_⟩
  filter_upwards [hτp.eventually hser, hne, mem_nhdsWithin_of_mem_nhds hl,
    mem_nhdsWithin_of_mem_nhds (hlim.eventually hl), mem_nhdsWithin_of_mem_nhds hd1,
    mem_nhdsWithin_of_mem_nhds (hlim.eventually hd1),
    mem_nhdsWithin_of_mem_nhds hc.eventually_nhds,
    mem_nhdsWithin_of_mem_nhds he.eventually_nhds,
    mem_nhdsWithin_of_mem_nhds hτ.eventually_analyticAt,
    mem_nhdsWithin_of_mem_nhds (hlim.eventually hτ.eventually_analyticAt),
    mem_nhdsWithin_of_mem_nhds hσ.2.1.eventually_analyticAt,
    mem_nhdsWithin_of_mem_nhds hinv, mem_nhdsWithin_of_mem_nhds (hlim.eventually hinv)]
    with z hz hz0 hlz hlσ hdz hdσ hcz hez haz haσ hsz hiz hiσ
  have hτσ : τ (σ z) = -τ z := hcz.self_of_nhds
  rw [hτσ] at hlσ hiσ
  rw [hlz, hlσ] at hz
  have hsd : deriv σ z = -(deriv τ z / deriv τ (σ z)) := by
    obtain ⟨a1, -⟩ := deriv_three_of_eventuallyEq haσ hsz hcz
    rw [deriv.fun_neg] at a1
    field_simp
    linear_combination a1
  have hz' : τ z = (z - a) * dslope τ a z := by
    rw [← smul_eq_mul, sub_smul_dslope, hτ0, sub_zero]
  have hφ' : deriv φ (τ z) = (deriv τ z)⁻¹ := eq_inv_of_mul_eq_one_left hiz
  have hφ'' : deriv φ (-τ z) = (deriv τ (σ z))⁻¹ := eq_inv_of_mul_eq_one_left hiσ
  rw [hφ', hφ''] at hz
  rw [schwarzianOf_eq_of_coordinate h1 haz hez hz0 hdz,
    schwarzianOf_deriv_eq_of_coordinate hsz haσ hcz hdz,
    show (z - a) ^ 2 * (deriv τ z ^ 2 * dslope τ a z ^ 2 * s (τ z)) =
      deriv τ z ^ 2 * (τ z ^ 2 * s (τ z)) by rw [hz']; ring, ← hz, hsd]
  field_simp
  ring

end TopologicalRecursion
