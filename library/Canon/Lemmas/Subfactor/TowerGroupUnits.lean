import Canon.Lemmas.Subfactor.JonesTowerBasis
import Canon.Lemmas.Subfactor.TowerExpectation

/-!
# A Jones tower over a crossed product by a finite group

Let `T`, `e`, `tr` be a Jones tower whose first step is a crossed product by a finite group `Q`:
unitaries `lam g` of `T 1` normalise `T 0`, multiply as the group elements up to `T 0`, are
orthogonal over `T 0` and span `T 1` over it, and only the scalars of `T 1` commute with `T 0`.
Then the projections `p g = lam g * e 1 * star (lam g)` span `(T 0)' ∩ T 2`, which is therefore
commutative, while the elements `∑ r, p r * e 2 * p (r * x)` of `(T 1)' ∩ T 3` multiply as the
elements `x` of the group do, up to `τ = tr (e 1)`.

So the lattice of relative commutants sees the functions on the group at `(0, 2)` and the group
algebra at `(1, 3)`: for a group that is not commutative it is not isomorphic to the lattice one
step up.

## Main results

* `Subfactor.Tower.mul_comm_of_mem_relativeCommutant_of_units`: `(T 0)' ∩ T 2` is commutative.
* `Subfactor.Tower.exists_mul_ne_mul_of_units`: `(T 1)' ∩ T 3` is not commutative when `Q` is not.
-/

namespace Subfactor

namespace Tower

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  {Q : Type*} {lam : Q → B}

section Projections

variable (h : IsAlgebraicJonesTower T e tr) (hmem : ∀ g, lam g ∈ T 1)
  (hinv : ∀ g, lam g * star (lam g) = 1) (hinv' : ∀ g, star (lam g) * lam g = 1)
  (hnorm : ∀ g, ∀ n ∈ T 0, star (lam g) * n * lam g ∈ T 0)

include h hmem

/-- The projection `lam g * e 1 * star (lam g)` lies in `T 2`. -/
theorem unit_mul_e_mul_star_mem (g : Q) : lam g * e 1 * star (lam g) ∈ T 2 :=
  mul_mem (mul_mem (h.mono 1 (hmem g)) (h.e_mem 0)) (h.mono 1 (star_mem (hmem g)))

include hinv in
/-- The expectation of `lam g * e 1 * star (lam g)` onto `T 1` is `τ`. -/
theorem cexp_unit_mul_e_mul_star (g : Q) :
    cexp T tr 1 (lam g * e 1 * star (lam g)) = tr (e 1) • (1 : B) := by
  rw [cexp_mul_e_mul h (hmem g) (star_mem (hmem g)), hinv]

include hinv hnorm in
/-- The projection `lam g * e 1 * star (lam g)` commutes with `T 0`. -/
theorem unit_mul_e_mul_star_mem_relativeCommutant (g : Q) :
    lam g * e 1 * star (lam g) ∈ relativeCommutant (T 0) (T 2) := by
  refine mem_relativeCommutant_iff.2 ⟨unit_mul_e_mul_star_mem h hmem g, fun n hn => ?_⟩
  have h1 : n * lam g = lam g * (star (lam g) * n * lam g) := by
    rw [← mul_assoc, ← mul_assoc, hinv, one_mul]
  have h2 : star (lam g) * n * lam g * star (lam g) = star (lam g) * n := by
    rw [mul_assoc, hinv, mul_one]
  calc n * (lam g * e 1 * star (lam g))
      = lam g * ((star (lam g) * n * lam g) * e 1) * star (lam g) := by
        rw [← mul_assoc, ← mul_assoc, h1]
        simp only [mul_assoc]
    _ = lam g * (e 1 * (star (lam g) * n * lam g)) * star (lam g) := by
        rw [h.e_commute 0 (hnorm g n hn)]
    _ = lam g * e 1 * (star (lam g) * n * lam g * star (lam g)) := by simp only [mul_assoc]
    _ = lam g * e 1 * star (lam g) * n := by rw [h2]; simp only [mul_assoc]

omit hmem in
include hinv' in
/-- The projections `lam g * e 1 * star (lam g)` are idempotent. -/
theorem unit_mul_e_mul_star_mul_self (g : Q) :
    lam g * e 1 * star (lam g) * (lam g * e 1 * star (lam g)) =
      lam g * e 1 * star (lam g) := by
  calc lam g * e 1 * star (lam g) * (lam g * e 1 * star (lam g))
      = lam g * (e 1 * (star (lam g) * lam g) * e 1) * star (lam g) := by simp only [mul_assoc]
    _ = lam g * e 1 * star (lam g) := by rw [hinv', mul_one, h.e_mul_self 0]

/-- If two of the unitaries are orthogonal over `T 0`, so are their projections. -/
theorem unit_mul_e_mul_star_mul_of_ne {g g' : Q}
    (horth : cexp T tr 0 (star (lam g) * lam g') = 0) :
    lam g * e 1 * star (lam g) * (lam g' * e 1 * star (lam g')) = 0 := by
  calc lam g * e 1 * star (lam g) * (lam g' * e 1 * star (lam g'))
      = lam g * (e 1 * (star (lam g) * lam g') * e 1) * star (lam g') := by
        simp only [mul_assoc]
    _ = 0 := by
        rw [e_mul_mul_e_eq_cexp h (k := 0) (mul_mem (star_mem (hmem g)) (hmem g')), horth,
          zero_mul, mul_zero, zero_mul]

end Projections

variable [Fintype Q]

/-- **The relative commutant `(T 0)' ∩ T 2` of a crossed product is commutative.** If unitaries
`lam g` of `T 1` normalise `T 0`, are orthogonal over it and span `T 1` over it, and only the
scalars of `T 1` commute with `T 0`, then `(T 0)' ∩ T 2` is spanned by the projections
`lam g * e 1 * star (lam g)`, and its elements commute with each other. -/
theorem mul_comm_of_mem_relativeCommutant_of_units (h : IsAlgebraicJonesTower T e tr)
    (hmem : ∀ g, lam g ∈ T 1) (hinv : ∀ g, lam g * star (lam g) = 1)
    (hinv' : ∀ g, star (lam g) * lam g = 1)
    (hnorm : ∀ g, ∀ n ∈ T 0, star (lam g) * n * lam g ∈ T 0)
    (horth : ∀ g g', g ≠ g' → cexp T tr 0 (star (lam g) * lam g') = 0)
    (hspan : ∀ m ∈ T 1, ∃ a : Q → B, (∀ g, a g ∈ T 0) ∧ m = ∑ g, lam g * a g)
    (hirr : relativeCommutant (T 0) (T 1) = ⊥) {x y : B}
    (hx : x ∈ relativeCommutant (T 0) (T 2)) (hy : y ∈ relativeCommutant (T 0) (T 2)) :
    x * y = y * x := by
  classical
  -- every element of `T 2` is a combination of the `lam g * n * e 1 * star (lam g')`
  have key : ∀ z ∈ T 2, ∃ n : Q → Q → B, (∀ g g', n g g' ∈ T 0) ∧
      z = ∑ g, ∑ g', lam g * n g g' * e 1 * star (lam g') := by
    intro z hz
    have hz' : z ∈ Submodule.span ℂ
        {w : B | ∃ u ∈ T (0 + 1), ∃ v ∈ T (0 + 1), w = u * e (0 + 1) * v} := by
      rw [h.span_eq 0]
      exact hz
    induction hz' using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u, hu, v, hv, rfl⟩ := hw
      obtain ⟨a, ha, rfl⟩ := hspan u hu
      obtain ⟨b, hb, hvb⟩ := hspan (star v) (star_mem hv)
      have hv' : v = ∑ g', star (b g') * star (lam g') := by
        rw [← star_star v, hvb, star_sum]
        simp only [star_mul]
      refine ⟨fun g g' => a g * star (b g'), fun g g' => mul_mem (ha g) (star_mem (hb g')), ?_⟩
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [hv', Finset.mul_sum]
      refine Finset.sum_congr rfl fun g' _ => ?_
      have hc := h.e_commute 0 (star_mem (hb g'))
      calc lam g * a g * e (0 + 1) * (star (b g') * star (lam g'))
          = lam g * a g * (e 1 * star (b g')) * star (lam g') := by simp only [mul_assoc]
        _ = lam g * (a g * star (b g')) * e 1 * star (lam g') := by
            rw [hc]
            simp only [mul_assoc]
    | zero =>
      exact ⟨fun _ _ => 0, fun _ _ => zero_mem _, by simp⟩
    | add u v hu' hv' hu hv =>
      have huT : u ∈ T 2 := by
        have h1 : u ∈ (T (0 + 2)).toSubalgebra.toSubmodule := h.span_eq 0 ▸ hu'
        exact h1
      have hvT : v ∈ T 2 := by
        have h1 : v ∈ (T (0 + 2)).toSubalgebra.toSubmodule := h.span_eq 0 ▸ hv'
        exact h1
      obtain ⟨n, hn, hun⟩ := hu huT
      obtain ⟨m, hm, hvm⟩ := hv hvT
      refine ⟨fun g g' => n g g' + m g g', fun g g' => add_mem (hn g g') (hm g g'), ?_⟩
      rw [hun, hvm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun g' _ => by simp only [mul_add, add_mul]
    | smul c u hu' hu =>
      have huT : u ∈ T 2 := by
        have h1 : u ∈ (T (0 + 2)).toSubalgebra.toSubmodule := h.span_eq 0 ▸ hu'
        exact h1
      obtain ⟨n, hn, hun⟩ := hu huT
      refine ⟨fun g g' => c • n g g', fun g g' => (T 0).smul_mem (hn g g') c, ?_⟩
      rw [hun, Finset.smul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun g' _ => by
        simp only [mul_smul_comm, smul_mul_assoc]
  -- hence every element of `(T 0)' ∩ T 2` is a combination of the projections
  have hdiag : ∀ z ∈ relativeCommutant (T 0) (T 2), ∃ c : Q → ℂ,
      z = ∑ g, c g • (lam g * e 1 * star (lam g)) := by
    intro z hz
    obtain ⟨n, hn, hzn⟩ := key z (mem_relativeCommutant_iff.1 hz).1
    -- the corners of `z`
    have hcorner : ∀ g g', (lam g * e 1 * star (lam g)) * z * (lam g' * e 1 * star (lam g')) =
        lam g * n g g' * e 1 * star (lam g') := by
      intro g g'
      rw [hzn, Finset.mul_sum, Finset.sum_mul]
      refine (Finset.sum_eq_single g (fun k _ hk => ?_)
        (fun hg => absurd (Finset.mem_univ g) hg)).trans ?_
      · rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_eq_zero fun l _ => ?_
        have h0 : e 1 * (star (lam g) * lam k * n k l) * e 1 = 0 := by
          rw [e_mul_mul_e_eq_cexp h (k := 0)
            (mul_mem (mul_mem (star_mem (hmem g)) (hmem k)) (h.mono 0 (hn k l))),
            cexp_mul_right h (hn k l) (mul_mem (star_mem (hmem g)) (hmem k)),
            horth g k (Ne.symm hk), zero_mul, zero_mul]
        calc lam g * e 1 * star (lam g) * (lam k * n k l * e 1 * star (lam l)) *
              (lam g' * e 1 * star (lam g'))
            = lam g * (e 1 * (star (lam g) * lam k * n k l) * e 1) * star (lam l) *
                (lam g' * e 1 * star (lam g')) := by simp only [mul_assoc]
          _ = 0 := by rw [h0, mul_zero, zero_mul, zero_mul]
      · rw [Finset.mul_sum, Finset.sum_mul]
        refine (Finset.sum_eq_single g' (fun l _ hl => ?_)
          (fun hg => absurd (Finset.mem_univ g') hg)).trans ?_
        · have h0 : e 1 * (star (lam l) * lam g') * e 1 = 0 := by
            rw [e_mul_mul_e_eq_cexp h (k := 0) (mul_mem (star_mem (hmem l)) (hmem g')),
              horth l g' hl, zero_mul]
          calc lam g * e 1 * star (lam g) * (lam g * n g l * e 1 * star (lam l)) *
                (lam g' * e 1 * star (lam g'))
              = lam g * e 1 * star (lam g) * (lam g * n g l) *
                  (e 1 * (star (lam l) * lam g') * e 1) * star (lam g') := by
                simp only [mul_assoc]
            _ = 0 := by rw [h0, mul_zero, zero_mul]
        · calc lam g * e 1 * star (lam g) * (lam g * n g g' * e 1 * star (lam g')) *
                (lam g' * e 1 * star (lam g'))
              = lam g * (e 1 * ((star (lam g) * lam g) * n g g') * e 1) *
                  (star (lam g') * lam g') * (e 1 * star (lam g')) := by
                simp only [mul_assoc]
            _ = lam g * (n g g' * e 1) * (e 1 * star (lam g')) := by
                rw [hinv', hinv', one_mul, mul_one, h.e_mul_mul_e_of_mem 0 (hn g g')]
            _ = lam g * n g g' * (e 1 * e 1) * star (lam g') := by simp only [mul_assoc]
            _ = lam g * n g g' * e 1 * star (lam g') := by rw [h.e_mul_self 0]
    -- a corner commutes with `T 0`, so it is a multiple of the projection or vanishes
    have hscal : ∀ g g', ∃ c : ℂ, lam g * n g g' * star (lam g') = c • (1 : B) := by
      intro g g'
      set w := lam g * n g g' * star (lam g') with hw
      have hwT : w ∈ T 1 := mul_mem (mul_mem (hmem g) (h.mono 0 (hn g g'))) (star_mem (hmem g'))
      have hwc : w ∈ relativeCommutant (T 0) (T 1) := by
        refine mem_relativeCommutant_iff.2 ⟨hwT, fun m hm => ?_⟩
        have hpg := (mem_relativeCommutant_iff.1
          (unit_mul_e_mul_star_mem_relativeCommutant h hmem hinv hnorm g)).2 m hm
        have hpg' := (mem_relativeCommutant_iff.1
          (unit_mul_e_mul_star_mem_relativeCommutant h hmem hinv hnorm g')).2 m hm
        have hzc := (mem_relativeCommutant_iff.1 hz).2 m hm
        have hc : m * (lam g * n g g' * e 1 * star (lam g')) =
            lam g * n g g' * e 1 * star (lam g') * m := by
          rw [← hcorner g g']
          generalize lam g * e 1 * star (lam g) = p at hpg ⊢
          generalize lam g' * e 1 * star (lam g') = q at hpg' ⊢
          rw [← mul_assoc, ← mul_assoc, hpg, mul_assoc p m z, hzc, ← mul_assoc,
            mul_assoc (p * z) m q, hpg', ← mul_assoc]
        have h2 : star (lam g) * m * lam g * n g g' * e 1 =
            n g g' * (star (lam g') * m * lam g') * e 1 := by
          calc star (lam g) * m * lam g * n g g' * e 1
              = star (lam g) * (m * (lam g * n g g' * e 1 * star (lam g'))) * lam g' := by
                simp only [mul_assoc, hinv', mul_one]
            _ = star (lam g) * (lam g * n g g' * e 1 * star (lam g') * m) * lam g' := by
                rw [hc]
            _ = (star (lam g) * lam g) * n g g' * (e 1 * (star (lam g') * m * lam g')) := by
                simp only [mul_assoc]
            _ = n g g' * (star (lam g') * m * lam g') * e 1 := by
                rw [hinv', one_mul, h.e_commute 0 (hnorm g' m hm)]
                simp only [mul_assoc]
        have h3 : star (lam g) * m * lam g * n g g' = n g g' * (star (lam g') * m * lam g') := by
          refine sub_eq_zero.1 (h.eq_zero_of_mul_e 0 (sub_mem ?_ ?_) ?_)
          · exact h.mono 0 (mul_mem (hnorm g m hm) (hn g g'))
          · exact h.mono 0 (mul_mem (hn g g') (hnorm g' m hm))
          · rw [sub_mul, h2, sub_self]
        calc m * w = lam g * (star (lam g) * m * lam g * n g g') * star (lam g') := by
              rw [hw]
              simp only [← mul_assoc, hinv, one_mul]
          _ = lam g * (n g g' * (star (lam g') * m * lam g')) * star (lam g') := by rw [h3]
          _ = w * m * (lam g' * star (lam g')) := by
              rw [hw]
              simp only [mul_assoc]
          _ = w * m := by rw [hinv, mul_one]
      rw [hirr, StarSubalgebra.mem_bot] at hwc
      obtain ⟨c, hc⟩ := hwc
      exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]⟩
    choose c hc using fun g => hscal g g
    refine ⟨c, ?_⟩
    rw [hzn]
    refine Finset.sum_congr rfl fun g _ => ?_
    refine (Finset.sum_eq_single g (fun g' _ hgg' => ?_)
      (fun hg => absurd (Finset.mem_univ g) hg)).trans ?_
    · obtain ⟨d, hd⟩ := hscal g g'
      have h1 : n g g' = d • (star (lam g) * lam g') := by
        have h2 := congrArg (fun v => star (lam g) * v * lam g') hd
        simp only [← mul_assoc, hinv', one_mul] at h2
        rw [mul_assoc, hinv', mul_one] at h2
        rw [h2, mul_smul_comm, smul_mul_assoc, mul_one]
      have h2 : cexp T tr 0 (n g g') = n g g' :=
        cexp_eq h (h.mono 0 (hn g g')) (hn g g') fun _ _ => rfl
      rw [h1, cexp_smul h d (mul_mem (star_mem (hmem g)) (hmem g')), horth g g' (Ne.symm hgg'),
        smul_zero, ← h1] at h2
      rw [← h2, mul_zero, zero_mul, zero_mul]
    · have h1 : lam g * n g g = c g • lam g := by
        have h2 := congrArg (fun v => v * lam g) (hc g)
        simp only [smul_mul_assoc, one_mul] at h2
        rwa [mul_assoc (lam g * n g g), hinv', mul_one] at h2
      rw [h1, smul_mul_assoc, smul_mul_assoc]
  have hmul : ∀ c d : Q → ℂ,
      (∑ g, c g • (lam g * e 1 * star (lam g))) * (∑ g, d g • (lam g * e 1 * star (lam g))) =
        ∑ g, (c g * d g) • (lam g * e 1 * star (lam g)) := by
    intro c d
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_eq_single g (fun g' _ hg' => ?_)
      (fun hg => absurd (Finset.mem_univ g) hg)).trans ?_
    · rw [smul_mul_smul_comm, unit_mul_e_mul_star_mul_of_ne h hmem (horth g g' (Ne.symm hg')),
        smul_zero]
    · rw [smul_mul_smul_comm, unit_mul_e_mul_star_mul_self h hinv']
  obtain ⟨c, rfl⟩ := hdiag x hx
  obtain ⟨d, rfl⟩ := hdiag y hy
  rw [hmul, hmul]
  simp only [mul_comm]

/-- **The relative commutant `(T 1)' ∩ T 3` of a crossed product by a group that is not
commutative is not commutative.** With `p g = lam g * e 1 * star (lam g)` the elements
`u x = ∑ r, p r * e 2 * p (r * x)` commute with `T 1` and satisfy `u x * u y = τ • u (x * y)`,
and `u x ≠ u y` for `x ≠ y`. -/
theorem exists_mul_ne_mul_of_units [Group Q] (h : IsAlgebraicJonesTower T e tr)
    (hmem : ∀ g, lam g ∈ T 1) (hinv : ∀ g, lam g * star (lam g) = 1)
    (hinv' : ∀ g, star (lam g) * lam g = 1)
    (hnorm : ∀ g, ∀ n ∈ T 0, star (lam g) * n * lam g ∈ T 0)
    (hmul : ∀ g g', star (lam (g * g')) * (lam g * lam g') ∈ T 0)
    (horth : ∀ g g', g ≠ g' → cexp T tr 0 (star (lam g) * lam g') = 0)
    (hspan : ∀ m ∈ T 1, ∃ a : Q → B, (∀ g, a g ∈ T 0) ∧ m = ∑ g, lam g * a g)
    (hQ : ∃ x y : Q, x * y ≠ y * x) :
    ∃ u v : B, u ∈ relativeCommutant (T 1) (T 3) ∧ v ∈ relativeCommutant (T 1) (T 3) ∧
      u * v ≠ v * u := by
  classical
  obtain ⟨a₀, b₀, hab⟩ := hQ
  let p : Q → B := fun g => lam g * e 1 * star (lam g)
  let u : Q → B := fun x => ∑ r, p r * e 2 * p (r * x)
  have hp2 : ∀ g, p g ∈ T 2 := fun g => unit_mul_e_mul_star_mem h hmem g
  have hp0 : ∀ g, ∀ n ∈ T 0, n * p g = p g * n := fun g =>
    (mem_relativeCommutant_iff.1
      (unit_mul_e_mul_star_mem_relativeCommutant h hmem hinv hnorm g)).2
  have hpp : ∀ g g', g ≠ g' → p g * p g' = 0 := fun g g' hgg =>
    unit_mul_e_mul_star_mul_of_ne h hmem (horth g g' hgg)
  have hpself : ∀ g, p g * p g = p g := fun g => unit_mul_e_mul_star_mul_self h hinv' g
  have hpcexp : ∀ g, cexp T tr 1 (p g) = tr (e 1) • (1 : B) := fun g =>
    cexp_unit_mul_e_mul_star h hmem hinv g
  -- the unitaries permute the projections
  have hlp : ∀ g r, lam g * p r = p (g * r) * lam g := by
    intro g r
    set k := star (lam (g * r)) * (lam g * lam r) with hk
    have hkk : k * star k = 1 := by
      calc k * star k = star (lam (g * r)) * (lam g * (lam r * star (lam r)) * star (lam g)) *
            lam (g * r) := by
            rw [hk]
            simp only [star_mul, star_star, mul_assoc]
        _ = 1 := by rw [hinv, mul_one, hinv, mul_one, hinv']
    have hgr : lam g * lam r = lam (g * r) * k := by
      rw [hk, ← mul_assoc, hinv, one_mul]
    have hgr' : star (lam r) = star k * star (lam (g * r)) * lam g := by
      have h1 := congrArg (fun v => star v * lam g) hgr
      simp only [star_mul] at h1
      rw [mul_assoc, hinv', mul_one] at h1
      exact h1
    calc lam g * p r = (lam g * lam r) * e 1 * star (lam r) := by
          show lam g * (lam r * e 1 * star (lam r)) = _
          simp only [mul_assoc]
      _ = lam (g * r) * (k * e 1) * (star k * star (lam (g * r)) * lam g) := by
          rw [hgr, hgr']
          simp only [mul_assoc]
      _ = lam (g * r) * (e 1 * (k * star k)) * star (lam (g * r)) * lam g := by
          rw [show k * e 1 = e 1 * k from (h.e_commute 0 (hmul g r)).symm]
          simp only [mul_assoc]
      _ = p (g * r) * lam g := by rw [hkk, mul_one]
  have hu : ∀ x, u x ∈ relativeCommutant (T 1) (T 3) := by
    intro x
    refine mem_relativeCommutant_iff.2 ⟨sum_mem fun r _ =>
      mul_mem (mul_mem (h.mono 2 (hp2 r)) (h.e_mem 1)) (h.mono 2 (hp2 _)), fun m hm => ?_⟩
    obtain ⟨a, ha, rfl⟩ := hspan m hm
    have hea : ∀ g, e 2 * a g = a g * e 2 := fun g => h.e_commute 1 (h.mono 0 (ha g))
    have hlu : ∀ g, lam g * u x = u x * lam g := by
      intro g
      show lam g * (∑ r, p r * e 2 * p (r * x)) = (∑ r, p r * e 2 * p (r * x)) * lam g
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun r => ?_
      show lam g * (p r * e 2 * p (r * x)) = p (g * r) * e 2 * p (g * r * x) * lam g
      have he : lam g * e 2 = e 2 * lam g := (h.e_commute 1 (hmem g)).symm
      calc lam g * (p r * e 2 * p (r * x)) = lam g * p r * e 2 * p (r * x) := by
            simp only [mul_assoc]
        _ = p (g * r) * (lam g * e 2) * p (r * x) := by
            rw [hlp, mul_assoc (p (g * r)) (lam g)]
        _ = p (g * r) * e 2 * (lam g * p (r * x)) := by
            rw [he]
            simp only [mul_assoc]
        _ = p (g * r) * e 2 * p (g * r * x) * lam g := by
            rw [hlp, ← mul_assoc g r x]
            simp only [mul_assoc]
    have hau : ∀ g, a g * u x = u x * a g := by
      intro g
      show a g * (∑ r, p r * e 2 * p (r * x)) = (∑ r, p r * e 2 * p (r * x)) * a g
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      calc a g * (p r * e 2 * p (r * x)) = a g * p r * e 2 * p (r * x) := by
            simp only [mul_assoc]
        _ = p r * (a g * e 2) * p (r * x) := by
            rw [hp0 r _ (ha g), mul_assoc (p r) (a g)]
        _ = p r * e 2 * (a g * p (r * x)) := by
            rw [← hea g]
            simp only [mul_assoc]
        _ = p r * e 2 * p (r * x) * a g := by
            rw [hp0 (r * x) _ (ha g)]
            simp only [mul_assoc]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [mul_assoc, hau g, ← mul_assoc, hlu g, mul_assoc]
  have hprod : ∀ x y, u x * u y = tr (e 1) • u (x * y) := by
    intro x y
    show (∑ r, p r * e 2 * p (r * x)) * (∑ r, p r * e 2 * p (r * y)) =
      tr (e 1) • ∑ r, p r * e 2 * p (r * (x * y))
    rw [Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_eq_single (r * x) (fun s _ hs => ?_)
      (fun hr => absurd (Finset.mem_univ _) hr)).trans ?_
    · calc p r * e 2 * p (r * x) * (p s * e 2 * p (s * y))
          = p r * e 2 * (p (r * x) * p s) * e 2 * p (s * y) := by simp only [mul_assoc]
        _ = 0 := by rw [hpp _ _ (Ne.symm hs), mul_zero, zero_mul, zero_mul]
    · calc p r * e 2 * p (r * x) * (p (r * x) * e 2 * p (r * x * y))
          = p r * (e 2 * (p (r * x) * p (r * x)) * e 2) * p (r * x * y) := by
            simp only [mul_assoc]
        _ = p r * (tr (e 1) • e 2) * p (r * x * y) := by
            rw [hpself, e_mul_mul_e_eq_cexp h (k := 1) (hp2 _), hpcexp, smul_mul_assoc, one_mul]
        _ = tr (e 1) • (p r * e 2 * p (r * (x * y))) := by
            rw [mul_smul_comm, smul_mul_assoc, mul_assoc r x y]
  refine ⟨u a₀, u b₀, hu a₀, hu b₀, fun heq => ?_⟩
  rw [hprod, hprod] at heq
  have hne : u (a₀ * b₀) = u (b₀ * a₀) := smul_right_injective B h.tau_ne_zero heq
  -- the corner `p 1 * e 2 * p z` of `u z`
  have hcorner : ∀ z w, p 1 * u z * p w = if w = z then p 1 * e 2 * p z else 0 := by
    intro z w
    show p 1 * (∑ r, p r * e 2 * p (r * z)) * p w = _
    rw [Finset.mul_sum, Finset.sum_mul]
    refine (Finset.sum_eq_single 1 (fun r _ hr => ?_)
      (fun hr => absurd (Finset.mem_univ _) hr)).trans ?_
    · calc p 1 * (p r * e 2 * p (r * z)) * p w = p 1 * p r * e 2 * p (r * z) * p w := by
            simp only [mul_assoc]
        _ = 0 := by rw [hpp _ _ (Ne.symm hr), zero_mul, zero_mul, zero_mul]
    · have h1 : p 1 * (p 1 * e 2 * p (1 * z)) * p w = p 1 * e 2 * (p z * p w) := by
        rw [one_mul]
        calc p 1 * (p 1 * e 2 * p z) * p w = p 1 * p 1 * e 2 * (p z * p w) := by
              simp only [mul_assoc]
          _ = p 1 * e 2 * (p z * p w) := by rw [hpself]
      rw [h1]
      split_ifs with hwz
      · rw [hwz, hpself]
      · rw [hpp _ _ (Ne.symm hwz), mul_zero]
  have h0 : p 1 * e 2 * p (a₀ * b₀) = 0 := by
    have h1 := hcorner (a₀ * b₀) (a₀ * b₀)
    rw [hne, hcorner, if_neg hab, if_pos rfl] at h1
    exact h1.symm
  have h2 : tr (e 1) • (p 1 * e 2 * p 1) = 0 := by
    calc tr (e 1) • (p 1 * e 2 * p 1)
        = p 1 * (e 2 * (p (a₀ * b₀) * p (a₀ * b₀)) * e 2) * p 1 := by
          rw [hpself, e_mul_mul_e_eq_cexp h (k := 1) (hp2 _), hpcexp, smul_mul_assoc, one_mul,
            mul_smul_comm, smul_mul_assoc]
      _ = (p 1 * e 2 * p (a₀ * b₀)) * (p (a₀ * b₀) * e 2 * p 1) := by simp only [mul_assoc]
      _ = 0 := by rw [h0, zero_mul]
  rw [smul_eq_zero, or_iff_right h.tau_ne_zero] at h2
  have h3 := congrArg tr h2
  rw [h.tr_mul_comm 3 _ (mul_mem (h.mono 2 (hp2 1)) (h.e_mem 1)) _ (h.mono 2 (hp2 1)),
    ← mul_assoc, hpself, h.markov 1 _ (hp2 1), ← tr_cexp h (hp2 1), hpcexp, map_smul, h.tr_one,
    smul_eq_mul, mul_one, map_zero] at h3
  exact mul_ne_zero h.tau_ne_zero h.tau_ne_zero h3

end Tower

end Subfactor
