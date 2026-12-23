/-
The constant `η ⟨ω⟩_{U₊}` of the SO(3) theory at an odd level: its value and its square.
-/
import Canon.Lemmas.WRT.KappaSquare
import Canon.Lemmas.WRT.TracePresentation
import Canon.WRT.TQFT

/-!
# The constant `κ = η ⟨ω⟩_{U₊}` at an odd level

Let `r ≥ 3` be odd.  The constant `WRT.kappa r A = η ⟨ω⟩_{U₊}` of the `SO(3)` theory at a
primitive `2r`-th root of unity `A`, the constant `η` times the Kauffman bracket of the unknot
with framing `1` coloured by the Kirby colour, is a Gauss sum.  At `A = exp(π i / r)` it is
`exp(-(3/r + (r+1)/4) π i)`, and at every primitive `2r`-th root of unity its square is
`A ^ (-6 - r (r + 1) / 2)`.

## Main results

* `WRT.kappa_sq`: `κ² = A ^ (-6 - r (r + 1) / 2)` at every primitive `2r`-th root of unity `A`.
* `WRT.kappa_pow_four_mul`, `WRT.kappa_ne_zero`: `κ ^ (4 r) = 1`, so `κ ≠ 0`.
* `WRT.kappa_three_of_coe_eq`, `WRT.eta_three_of_coe_eq`: `κ = 1` and `η = 1` at `r = 3` and
  `A = exp(π i / 3)`.
* `WRT.pairDiagramValue_three_of_coe_eq`, `WRT.eq_one_of_isPairValue_three`: there the surgery
  formula gives `1` on every diagram, and `1` is the only value of a manifold with the empty link.
* `WRT.eq_one_of_isExtendedValue_three`: so `1` is the only value there of a closed extended
  3-manifold with the empty link, whatever its weight is.
-/

namespace WRT

open Finset Complex Real Polynomial

/-- For `r ≥ 3` odd and a primitive `2r`-th root of unity `A`, the square of the constant
`κ = η ⟨ω⟩_{U₊}` is `A ^ (-6 - r (r + 1) / 2)`. -/
theorem kappa_sq {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * r)) :
    kappa r A ^ 2 = ((A : ℂ) ^ (6 + r * (r + 1) / 2))⁻¹ :=
  eq_inv_of_mul_eq_one_left (kappa_sq_mul_pow hr h3 A hA)

/-- For `r ≥ 3` odd and a primitive `2r`-th root of unity `A`, the constant `κ = η ⟨ω⟩_{U₊}` is
a `4r`-th root of unity. -/
theorem kappa_pow_four_mul {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * r)) : kappa r A ^ (4 * r) = 1 := by
  rw [show 4 * r = 2 * (2 * r) by ring, pow_mul, kappa_sq hr h3 A hA, inv_pow, ← pow_mul,
    mul_comm, pow_mul, hA.pow_eq_one, one_pow, inv_one]

/-- For `r ≥ 3` odd and a primitive `2r`-th root of unity `A`, the constant `κ = η ⟨ω⟩_{U₊}` is
not zero. -/
theorem kappa_ne_zero {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * r)) : kappa r A ≠ 0 := by
  intro h
  have h2 := kappa_sq_mul_pow hr h3 A hA
  rw [h] at h2
  simp at h2

/-- At `r = 3` and `A = exp(π i / 3)` the constant `κ = η ⟨ω⟩_{U₊}` is `1`. -/
theorem kappa_three_of_coe_eq (A : ℂˣ) (hA : (A : ℂ) = cexp (π * I / (3 : ℕ))) :
    kappa 3 A = 1 := by
  rw [kappa_of_coe_eq (by decide) le_rfl A hA,
    show -((3 / ((3 : ℕ) : ℂ) + (((3 : ℕ) : ℂ) + 1) / 4) * π * I)
      = ((-1 : ℤ) : ℂ) * (2 * π * I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]

/-- The only colour of the Kirby colour at `p = 3` is `0`, so the colour is `1`, whatever the
number of full twists. -/
theorem twistedColor_levelColours_three {R : Type*} [CommRing R] (A : Rˣ) (k : ℤ) :
    twistedColor A (levelColours 3) k = 1 := by
  have h : levelColours 3 = {0} := by
    rw [levelColours_of_odd (by decide)]
    decide
  simp [h, twistedColor, twistFactor]

/-- At `r = 3` and `A = exp(π i / 3)` the constant `η` is `1`. -/
theorem eta_three_of_coe_eq (A : ℂˣ) (hA : (A : ℂ) = cexp (π * I / (3 : ℕ))) : eta 3 A = 1 := by
  have h := kappa_three_of_coe_eq A hA
  unfold kappa colouredStabilizer at h
  rwa [twistedColor_levelColours_three, eval_one, mul_one] at h

/-- At `r = 3` and `A = exp(π i / 3)` the surgery formula gives `1` on every framed diagram all of
whose components are surgery components: the theory is trivial. -/
theorem pairDiagramValue_three_of_coe_eq (A : ℂˣ) (hA : (A : ℂ) = cexp (π * I / (3 : ℕ)))
    (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ) :
    pairDiagramValue 3 A D o f (fun _ => true) = 1 := by
  unfold pairDiagramValue
  simp only [if_true, twistedColor_levelColours_three, eta_three_of_coe_eq A hA,
    kappa_three_of_coe_eq A hA, one_pow, one_zpow, one_mul]
  exact LinkPoly.multiBracketAt_one A D

section Empty

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [IsManifold I ∞ M] [T2Space M] {oM : Manifold.Orientation I M}

/-- A framed diagram that presents a manifold with the empty link has surgery components
only. -/
theorem eq_true_of_isPairDiagram_empty {D : Diagram.PD} {o : D.Orientation}
    {f : D.Component → ℤ} {c : D.Component → Bool}
    (h : IsPairDiagram D o f c M oM (∅ : Skein.FramedLink I M)) : c = fun _ => true := by
  obtain ⟨k, l, L, T, e, g, -, -, hc, -, hΛ⟩ := h
  obtain rfl : l = 0 := by
    by_contra hl
    have hmem : g (T (Fin.natAdd k ⟨0, Nat.pos_of_ne_zero hl⟩) (0, ((0 : ℝ) : ℂ))) ∈
        g '' Skein.bandSet fun (j : Fin l) (q : ℝ × ℝ) =>
          T (Fin.natAdd k j) (q.1, (q.2 : ℂ)) :=
      Set.mem_image_of_mem g ⟨⟨0, Nat.pos_of_ne_zero hl⟩, 0, 0, by simp, rfl⟩
    rw [← hΛ] at hmem
    exact hmem
  exact funext fun a => (hc a).2 ⟨e a, rfl⟩

/-- At `r = 3` and `A = exp(π i / 3)` every value of the invariant of a 3-manifold with the empty
link is `1`. -/
theorem eq_one_of_isPairValue_three (A : ℂˣ) (hA : (A : ℂ) = cexp (π * Complex.I / (3 : ℕ)))
    {v : ℂ}
    (hv : IsPairValue 3 A M oM (∅ : Skein.FramedLink I M) v) : v = 1 := by
  obtain ⟨D, o, f, c, hD, rfl⟩ := hv
  rw [eq_true_of_isPairDiagram_empty hD]
  exact pairDiagramValue_three_of_coe_eq A hA D o f

end Empty

open BordismB in
/-- At `r = 3` and `A = exp(π i / 3)` every value of the invariant of a closed extended
3-manifold with the empty link is `1`, whatever the weight is. -/
theorem eq_one_of_isExtendedValue_three (A : ℂˣ) (hA : (A : ℂ) = cexp (π * Complex.I / (3 : ℕ)))
    {E E' : ExtendedSurface} {X : ExtendedBordismB E E'} {v : ℂ}
    (hv : IsExtendedValue 3 A X ∅ v) : v = 1 := by
  obtain ⟨-, -, n, U, w, -, -, -, hval, rfl⟩ := hv
  have hw : ∀ i, w i = 1 := fun i => by
    obtain ⟨oU, Λ, -, hΛ, hp⟩ := hval i
    obtain rfl : Λ = ∅ := Skein.FramedLink.ext (by
      rw [hΛ, Skein.FramedLink.coe_empty, Skein.FramedLink.coe_empty, Set.preimage_empty])
    exact eq_one_of_isPairValue_three A hA hp
  rw [kappa_three_of_coe_eq A hA, one_zpow, one_mul]
  exact Finset.prod_eq_one fun i _ => hw i

end WRT
