/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Knot.RotationIsotopy

/-!
# The quotient of a rotation invariant link of any period

Off the axis two points have one image under `(z, h) ↦ (z ^ q, h)` only if a power of a rotation
of exact order `q` carries one to the other.  Hence the projection onto a quotient by a rotation of
any period has the orbits of components as its fibres.  The quotient exists for every period: one
divides by the rotations of prime order one after the other.

## Main results

* `StandardForms.PeriodicCongruence.exists_iterate_rotZ_eq`: the fibres of `(z, h) ↦ (z ^ q, h)`.
* `StandardForms.PeriodicCongruence.exists_projection`: the projection onto a quotient.
* `StandardForms.PeriodicCongruence.isRotationInvariant_quotient`: the quotient by a part of the
  period is invariant under the rest.
* `StandardForms.PeriodicCongruence.exists_quotient`: the quotient exists.
* `StandardForms.PeriodicCongruence.equivalent_of_isRotationQuotient`: it is unique up to isotopy and
  the numbering of its components.
-/

open scoped Manifold ContDiff
open Knot

namespace StandardForms.PeriodicCongruence

/-- The rotation by `2π / q` has exact order `q`. -/
theorem isPrimitiveRoot_exp_two_pi_div {q : ℕ} (hq : q ≠ 0) :
    IsPrimitiveRoot (Complex.exp ((2 * Real.pi / q : ℝ) * Complex.I)) q := by
  convert Complex.isPrimitiveRoot_exp q hq using 2
  push_cast
  ring

variable {n m : ℕ} {θ : ℝ}

/-- Off the axis, points with one image downstairs differ by a power of a rotation of exact
order `q`. -/
theorem exists_iterate_rotZ_eq {q : ℕ} (hq : q ≠ 0)
    (hζ : IsPrimitiveRoot (Complex.exp (θ * Complex.I)) q) {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : horiz x ≠ 0) (h : axisPow q x = axisPow q y) : ∃ l < q, (rotZ θ)^[l] x = y := by
  have h1 := congrArg horiz h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [horiz_axisPow, axisPow_apply_two] at h1 h2
  have : NeZero q := ⟨hq⟩
  obtain ⟨l, hl, hl'⟩ := hζ.eq_pow_of_pow_eq_one (ξ := horiz y / horiz x)
    (by rw [div_pow, ← h1, div_self (pow_ne_zero _ hx)])
  obtain ⟨g1, g2⟩ := horiz_rotZ_iterate θ l x
  exact ⟨l, hl, eq_of_horiz_eq (by rw [g1, hl', div_mul_cancel₀ _ hx]) (g2.trans h2)⟩

/-- The powers `(z, h) ↦ (z ^ a, h)` compose by multiplying the exponents. -/
theorem axisPow_axisPow (a b : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    axisPow a (axisPow b x) = axisPow (b * a) x :=
  eq_of_horiz_eq (by simp only [horiz_axisPow, pow_mul]) (by simp only [axisPow_apply_two])

/-- The map `(z, h) ↦ (z ^ a, h)` carries the rotation of order `a b` to that of order `b`. -/
theorem axisPow_rotZ_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (x : EuclideanSpace ℝ (Fin 3)) :
    axisPow a (rotZ (2 * Real.pi / (a * b : ℕ)) x) = rotZ (2 * Real.pi / b) (axisPow a x) := by
  refine eq_of_horiz_eq ?_ ?_
  · rw [horiz_axisPow, horiz_rotZ, horiz_rotZ, horiz_axisPow, mul_pow, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    field_simp
  · rw [axisPow_apply_two, rotZ_apply_two, rotZ_apply_two, axisPow_apply_two]

/-- A link of period `a b` has period `a`. -/
theorem isRotationInvariant_of_mul {a b : ℕ} (ha : 1 < a)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hL : L.IsRotationInvariant (a * b)) :
    L.IsRotationInvariant a := by
  obtain ⟨π, φ, hsym, hφ, hpos, hper⟩ := hL.exists_symmetry
  choose Φ hΦ hΦpos _ _ hΦsym using exists_iterate_symmetry hsym hφ hpos hper b
  have hb : b ≠ 0 := fun h => by simpa [h] using Nat.zero_lt_of_lt hL.1
  refine Link.isRotationInvariant_of_symmetry ha L
    (fun i t => (horiz_ne_zero_iff _).2 (hL.2.1 i t)) (π := π ^ b) (φ := Φ) (fun i t => ?_)
    (fun i => (hΦ i).differentiable (by simp)) hΦpos
  rw [← Equiv.Perm.iterate_eq_pow, ← hΦsym]
  obtain ⟨h1, h2⟩ := horiz_rotZ_iterate (2 * Real.pi / (a * b : ℕ)) b (L i t)
  refine eq_of_horiz_eq ?_ (by rw [h2, rotZ_apply_two])
  rw [h1, horiz_rotZ, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  field_simp

/-- **The projection onto a quotient.**  The fibres of the components are the orbits of the
permutation of the components. -/
theorem exists_projection {q : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hL : L.IsRotationQuotient q L')
    {π : Equiv.Perm (Fin n)} {φ : Fin n → ℝ → ℝ}
    (hsym : ∀ i t, Knot.rotZ (2 * Real.pi / q) (L i t) = L (π i) (φ i t))
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) :
    ∃ (κ : Fin n → Fin m) (ψ : Fin n → ℝ → ℝ),
      Function.Surjective κ ∧ (∀ i, κ (π i) = κ i) ∧
      (∀ i j, κ i = κ j → ∃ e, (⇑π)^[e] i = j) ∧
      (∀ i t, axisPow q (L i t) = L' (κ i) (ψ i t)) ∧
      ∀ i, ContDiff ℝ ∞ (ψ i) ∧ (∀ t, 0 < deriv (ψ i) t) ∧ Function.Surjective (ψ i) ∧
        ∃ N : ℤ, ∀ t, ψ i (t + 2 * Real.pi) = ψ i t + N * (2 * Real.pi) := by
  obtain ⟨hinv, hcar, hdir⟩ := hL
  simp only [axisPower_eq_axisPow] at hdir
  have hmem : ∀ i t, ∃ j s, axisPow q (L i t) = L' j s := fun i t => by
    have h : axisPow q (L i t) ∈ L'.carrier :=
      hcar ▸ ⟨L i t, Set.mem_iUnion.2 ⟨i, t, rfl⟩, axisPower_eq_axisPow q _⟩
    obtain ⟨j, s, hs⟩ := Set.mem_iUnion.1 h
    exact ⟨j, s, hs.symm⟩
  have hlift := fun i => L'.exists_forward_lift (γ := fun t => axisPow q (L i t))
    ((contDiff_axisPow q).comp (L.contDiff i))
    (fun t => congrArg (axisPow q) (L.periodic i t)) (fun t => by
      obtain ⟨j, s, hs⟩ := hmem i t
      exact ⟨j, s, hs, hdir i t j s hs⟩)
  choose κ ψ N hN0 hψ hψpos hψper hq using hlift
  have hsurj : ∀ i, Function.Surjective (ψ i) := fun i =>
    surjective_of_add_period (hψ i).continuous (hN0 i).ne' (hψper i)
  have hq0 : q ≠ 0 := (Nat.zero_lt_of_lt hinv.1).ne'
  have hζ := isPrimitiveRoot_exp_two_pi_div hq0
  refine ⟨κ, ψ, fun c => ?_, fun i => ?_, fun i j hij => ?_, hq, fun i =>
    ⟨hψ i, hψpos i, hsurj i, N i, by exact_mod_cast hψper i⟩⟩
  · obtain ⟨x, hx, hxe⟩ : L' c 0 ∈ axisPower q '' L.carrier :=
      hcar ▸ Set.mem_iUnion.2 ⟨c, 0, rfl⟩
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
    rw [axisPower_eq_axisPow, hq] at hxe
    exact ⟨i, (L'.injective hxe).1⟩
  · refine (L'.injective (?_ : L' (κ (π i)) (ψ (π i) (φ i 0)) = L' (κ i) (ψ i 0))).1
    rw [← hq, ← hq, ← hsym]
    simpa using axisPow_rotZ_iterate hζ.pow_eq_one 1 (L i 0)
  · obtain ⟨t, ht⟩ := hsurj i (ψ j 0)
    obtain ⟨e, -, he⟩ := exists_iterate_rotZ_eq hq0 hζ ((horiz_ne_zero_iff _).2 (hinv.2.1 i t))
      (show axisPow q (L i t) = axisPow q (L j 0) by rw [hq, hq, hij, ht])
    obtain ⟨Φ, -, -, -, -, hΦ⟩ := exists_iterate_symmetry hsym hφ hpos hper e i
    rw [hΦ] at he
    exact ⟨e, (L.injective he).1⟩

/-- The quotient by the rotation of order `a` of a link of period `a b` has period `b`. -/
theorem isRotationInvariant_quotient {a b : ℕ} (hb : 1 < b)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : L.IsRotationInvariant (a * b)) (hq : L.IsRotationQuotient a L₁) :
    L₁.IsRotationInvariant b := by
  obtain ⟨π, φ, hsym, hφ, hpos, hper⟩ := hL.exists_symmetry
  obtain ⟨π', φ', hsym', hφ', hpos', hper'⟩ := hq.1.exists_symmetry
  obtain ⟨κ, ψ, hκ, -, -, hqe, hψ⟩ := exists_projection hq hsym' hφ' hpos' hper'
  have ha : a ≠ 0 := (Nat.zero_lt_of_lt hq.1.1).ne'
  have hd : ∀ i t, HasDerivAt (fun u => L₁ (κ i) (ψ i u))
      (deriv (ψ i) t • deriv (L₁ (κ i)) (ψ i t)) t := fun i t =>
    ((L₁.contDiff (κ i)).differentiable (by simp) _).hasDerivAt.scomp t
      ((hψ i).1.differentiable (by simp) t).hasDerivAt
  refine ⟨hb, fun c y => ?_, fun c y => ?_⟩
  · obtain ⟨i, rfl⟩ := hκ c
    obtain ⟨t, rfl⟩ := (hψ i).2.2.1 y
    rw [← horiz_ne_zero_iff, ← hqe, horiz_axisPow]
    exact pow_ne_zero _ ((horiz_ne_zero_iff _).2 (hL.2.1 i t))
  · obtain ⟨i, rfl⟩ := hκ c
    obtain ⟨t, rfl⟩ := (hψ i).2.2.1 y
    have hturn : ∀ u, axisTurnBy b (L₁ (κ i) (ψ i u)) = L₁ (κ (π i)) (ψ (π i) (φ i u)) :=
      fun u => by rw [← hqe, axisTurnBy_eq_rotZ, ← axisPow_rotZ_mul ha (by omega), hsym, hqe]
    refine ⟨κ (π i), ψ (π i) (φ i t), hturn t,
      deriv (ψ (π i)) (φ i t) * deriv (φ i) t / deriv (ψ i) t,
      div_pos (mul_pos ((hψ _).2.1 _) (hpos i t)) ((hψ i).2.1 t), ?_⟩
    have h1 : HasDerivAt (fun u => axisTurnBy b (L₁ (κ i) (ψ i u)))
        (deriv (φ i) t • deriv (ψ (π i)) (φ i t) • deriv (L₁ (κ (π i))) (ψ (π i) (φ i t))) t :=
      funext hturn ▸ (hd (π i) (φ i t)).scomp t ((hφ i).differentiable (by simp) t).hasDerivAt
    have h2 : HasDerivAt (fun x => axisTurnBy b (L₁ (κ i) x))
        (rotZ (2 * Real.pi / b) (deriv (L₁ (κ i)) (ψ i t))) (ψ i t) := by
      simp only [axisTurnBy_eq_rotZ]
      exact (rotZ (2 * Real.pi / b)).hasFDerivAt.comp_hasDerivAt (ψ i t)
        ((L₁.contDiff (κ i)).differentiable (by simp) _).hasDerivAt
    have h3 := (h2.scomp t ((hψ i).1.differentiable (by simp) t).hasDerivAt).unique h1
    rw [← h2.deriv] at h3
    rw [← inv_smul_smul₀ ((hψ i).2.1 t).ne' (deriv (fun x => axisTurnBy b (L₁ (κ i) x)) (ψ i t)),
      h3, smul_smul, smul_smul]
    congr 1
    ring

/-- **The quotient exists**, for every period. -/
theorem exists_quotient {q : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : L.IsRotationInvariant q) :
    ∃ (m : ℕ) (L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m), L.IsRotationQuotient q L' := by
  induction q using Nat.strong_induction_on generalizing n with
  | _ q ih =>
  have hp := Nat.minFac_prime hL.1.ne'
  obtain ⟨b, hb⟩ := q.minFac_dvd
  obtain ⟨a, ha⟩ : ∃ a, q.minFac = a := ⟨_, rfl⟩
  rw [ha] at hp hb
  subst hb
  have hb0 : b ≠ 0 := fun h => by simpa [h] using Nat.zero_lt_of_lt hL.1
  rcases (Nat.one_le_iff_ne_zero.2 hb0).eq_or_lt with rfl | hb1
  · rw [mul_one] at hL ⊢
    exact hL.exists_quotient hp
  obtain ⟨k, L₁, hq₁⟩ := (isRotationInvariant_of_mul hp.one_lt hL).exists_quotient hp
  obtain ⟨m, L', hq'⟩ := ih b (lt_mul_left (by omega) hp.one_lt)
    (isRotationInvariant_quotient hb1 hL hq₁)
  obtain ⟨π, φ, hsym, hφ, hpos, hper⟩ := hq₁.1.exists_symmetry
  obtain ⟨κ, ψ, hκ, -, -, hqe, hψ⟩ := exists_projection hq₁ hsym hφ hpos hper
  obtain ⟨π', φ', hsym', hφ', hpos', hper'⟩ := hq'.1.exists_symmetry
  obtain ⟨κ', ψ', hκ', -, -, hqe', hψ'⟩ := exists_projection hq' hsym' hφ' hpos' hper'
  refine ⟨m, L', Link.isRotationQuotient_of_projection hL (κ := κ' ∘ κ)
    (ψ := fun i => ψ' (κ i) ∘ ψ i) (hκ'.comp hκ)
    (fun i t => by rw [← axisPow_axisPow, hqe, hqe']; rfl)
    (fun i => ((hψ' _).1.comp (hψ i).1).differentiable (by simp)) (fun i t => ?_)
    fun i => (hψ' _).2.2.1.comp (hψ i).2.2.1⟩
  rw [deriv_comp t ((hψ' _).1.differentiable (by simp) _) ((hψ i).1.differentiable (by simp) t)]
  exact mul_pos ((hψ' _).2.1 _) ((hψ i).2.1 t)

/-- **The quotient is unique** up to isotopy and the numbering of its components. -/
theorem equivalent_of_isRotationQuotient {q : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {L' L'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (h' : L.IsRotationQuotient q L')
    (h'' : L.IsRotationQuotient q L'') : L'.Equivalent L'' := by
  refine Link.equivalent_of_carrier_eq L' L'' (h'.2.1.trans h''.2.1.symm) fun i => ?_
  obtain ⟨x, hx, hx'⟩ := h''.2.1.subset (L''.apply_mem_carrier i 0)
  obtain ⟨a, u, rfl⟩ := Link.mem_carrier.1 hx
  obtain ⟨j, t, ht⟩ := Link.mem_carrier.1 (h'.2.1.symm.subset ⟨_, hx, rfl⟩)
  obtain ⟨r, hr, hd⟩ := h''.2.2 a u i 0 hx'
  obtain ⟨r', hr', hd'⟩ := h'.2.2 a u j t ht.symm
  exact ⟨j, 0, t, hx'.symm.trans ht.symm, r⁻¹ * r', mul_pos (inv_pos.2 hr) hr', by
    rw [mul_smul, ← hd', hd, inv_smul_smul₀ hr.ne']⟩

end StandardForms.PeriodicCongruence
