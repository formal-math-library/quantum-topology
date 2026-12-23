import Canon.Other.Proofs.Lemmas.KnotPolynomial.AlexanderConwayIdentity
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignPin

/-!
# The sign of a torsion from an auxiliary component

The torsion off a link and an auxiliary component `U` linking every component once is, at generic
points, one sign times a monomial times the Alexander–Conway function of the larger link. Near
`t = 1` on the line of `U` the real torsion fixes that sign; cutting along `U` and the relation of
Torres then give the sign-refined torsion off the link.

## Main results

* `Canon.BasedChainComplex.eq_of_generic`: the generic formula holds wherever the torsion is
  defined.
* `Canon.BasedChainComplex.sign_mul_eq_of_generic`: the sign.
* `Canon.BasedChainComplex.sign_mul_torsion_eq_of_auxiliary`: the sign-refined torsion off the
  link.
-/

noncomputable section

open Complex Filter Topology

namespace Canon.BasedChainComplex

variable {m : ℕ} {T f : (Fin m → ℂ) → ℂ} {Acy : (Fin m → ℂ) → Prop} {ε : ℤˣ} {v : Fin m → ℤ}

/-- A formula that holds at the points with no coordinate one holds wherever both sides are
defined and continuous. -/
theorem eq_of_generic (hf : Continuous f) (hopen : ∀ u₀, Acy u₀ → ∀ᶠ u in 𝓝 u₀, Acy u)
    (hT : ∀ u₀, Acy u₀ → ContinuousAt T u₀)
    (hgen : ∀ u, (∀ i, exp (2 * u i) ≠ 1) → Acy u →
      T u = ((ε : ℤ) : ℂ) * exp (∑ i, (v i : ℂ) * u i) * f u)
    {u₀ : Fin m → ℂ} (h₀ : Acy u₀) :
    T u₀ = ((ε : ℤ) : ℂ) * exp (∑ i, (v i : ℂ) * u₀ i) * f u₀ := by
  set G : Set (Fin m → ℂ) := {u | ∀ j, exp (u j) ≠ exp (-u j)}
  have : (𝓝[G] u₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (dense_exp_ne_exp_neg m u₀)
  refine tendsto_nhds_unique ((hT u₀ h₀).mono_left (nhdsWithin_le_nhds (s := G))) ?_
  have hc : Continuous fun u => ((ε : ℤ) : ℂ) * exp (∑ i, (v i : ℂ) * u i) * f u := by fun_prop
  refine ((hc.tendsto u₀).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (hopen u₀ h₀), self_mem_nhdsWithin] with u hu hG
  refine (hgen u (fun i h => hG i ?_) hu).symm
  rwa [two_mul, exp_add, mul_eq_one_iff_eq_inv₀ (exp_ne_zero _), ← exp_neg] at h

/-- The sign of the real torsion times the generic sign, when the last variable is that of a
component linking the `n` others once and `t₀` is the sign-refined real torsion. -/
theorem sign_mul_eq_of_generic {n : ℕ} (hn : n ≠ 0) {T f : (Fin (n + 1) → ℂ) → ℂ}
    {Acy : (Fin (n + 1) → ℂ) → Prop} {ε : ℤˣ} {v : Fin (n + 1) → ℤ} (hf : Continuous f)
    (hopen : ∀ u₀, Acy u₀ → ∀ᶠ u in 𝓝 u₀, Acy u) (hT : ∀ u₀, Acy u₀ → ContinuousAt T u₀)
    (hgen : ∀ u, (∀ i, exp (2 * u i) ≠ 1) → Acy u →
      T u = ((ε : ℤ) : ℂ) * exp (∑ i, (v i : ℂ) * u i) * f u)
    {t₀ : ℝ} (hlim : ∀ᶠ x in 𝓝[>] (0 : ℝ), Acy (Pi.single (Fin.last n) ((x / 2 : ℝ) : ℂ)) ∧
      ∃ t : ℝ, T (Pi.single (Fin.last n) ((x / 2 : ℝ) : ℂ)) = t ∧ 0 < -(-1 : ℝ) ^ n * t₀ * t)
    {g : ℂ → ℂ} (hg : Continuous g) (hg₀ : g 0 = 1)
    (hline : ∀ u, f (Pi.single (Fin.last n) u) = (exp u - exp (-u)) ^ (n - 1) * g u) :
    (SignType.sign t₀ : ℤ) * (ε : ℤ) = (-1) ^ (n + 1) := by
  refine sign_mul_eq_of_line (k := (v (Fin.last n) : ℝ) / 2)
    (τ := fun x => (T (Pi.single (Fin.last n) ((x / 2 : ℝ) : ℂ))).re)
    (F := fun x => (f (Pi.single (Fin.last n) ((x / 2 : ℝ) : ℂ))).re)
    (G := fun x => (g ((x / 2 : ℝ) : ℂ)).re) ?_ ?_ (Eventually.of_forall fun x => ?_) ?_ ?_
  · filter_upwards [hlim] with x ⟨_, t, ht, hpos⟩
    rwa [ht, ofReal_re]
  · filter_upwards [hlim] with x ⟨hA, _⟩
    have hsum : ∑ i, (v i : ℂ) * (Pi.single (Fin.last n) ((x / 2 : ℝ) : ℂ) : Fin (n + 1) → ℂ) i =
        (((v (Fin.last n) : ℝ) / 2 * x : ℝ) : ℂ) := by
      simp [Pi.single_apply]
      ring
    rw [eq_of_generic hf hopen hT hgen hA, hsum, ← ofReal_exp, ← ofReal_intCast, ← ofReal_mul,
      re_ofReal_mul]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp only [hline, Nat.succ_eq_add_one, add_tsub_cancel_right]
    rw [← ofReal_neg, ← ofReal_exp, ← ofReal_exp, ← ofReal_sub, ← ofReal_pow, re_ofReal_mul,
      pow_succ]
    ring
  · fun_prop
  · simp [hg₀]

/-- The sign-refined torsion off the link from the cut along the auxiliary component: `sQ'`, `τQ'`
belong to the complex off the link and the component, `sU`, `τU` to the component, `f₀` is the
function of the link. -/
theorem sign_mul_torsion_eq_of_auxiliary {n : ℕ} {T f : (Fin (n + 1) → ℂ) → ℂ}
    {Acy : (Fin (n + 1) → ℂ) → Prop} {ε : ℤˣ} {v : Fin (n + 1) → ℤ} (hf : Continuous f)
    (hopen : ∀ u₀, Acy u₀ → ∀ᶠ u in 𝓝 u₀, Acy u) (hT : ∀ u₀, Acy u₀ → ContinuousAt T u₀)
    (hgen : ∀ u, (∀ i, exp (2 * u i) ≠ 1) → Acy u →
      T u = ((ε : ℤ) : ℂ) * exp (∑ i, (v i : ℂ) * u i) * f u)
    {s' : ℤ} (hs : s' * (ε : ℤ) = (-1) ^ (n + 1)) {w : Fin n → ℂ}
    (hA : Acy (Fin.snoc w 0 : Fin (n + 1) → ℂ)) {sQ τQ sU τU a f₀ : ℂ}
    (hcut : sQ * τQ = sU * τU * ((s' : ℂ) * T (Fin.snoc w 0)))
    (hU : sU * τU = -exp a / (exp (2 * ∑ i, w i) - 1))
    (htorres : f (Fin.snoc w 0) = (exp (∑ i, w i) - exp (-∑ i, w i)) * f₀)
    (hN : exp (2 * ∑ i, w i) ≠ 1) :
    sQ * τQ = (-1) ^ n * exp (a + ∑ i, (v i.castSucc : ℂ) * w i - ∑ i, w i) * f₀ := by
  have hs' : (s' : ℂ) * ((ε : ℤ) : ℂ) = (-1) ^ (n + 1) := by exact_mod_cast hs
  have hsum : ∑ i, (v i : ℂ) * (Fin.snoc w 0 : Fin (n + 1) → ℂ) i =
      ∑ i, (v i.castSucc : ℂ) * w i := by
    simp [Fin.sum_univ_castSucc]
  rw [hcut, hU, eq_of_generic hf hopen hT hgen hA, hsum, htorres, ← mul_assoc (s' : ℂ),
    ← mul_assoc (s' : ℂ), hs', pow_succ, sub_eq_add_neg (a + _), exp_add, exp_add,
    show exp (∑ i, w i) - exp (-∑ i, w i) =
      exp (-∑ i, w i) * (exp (2 * ∑ i, w i) - 1) by rw [mul_sub, ← exp_add]; ring_nf]
  have := sub_ne_zero.2 hN
  field_simp

end Canon.BasedChainComplex

end
