import Canon.Lemmas.SmallIndexSubfactors.TwistedCorner.Basic

/-!
# Twisted corners from two trivial corners

An idempotent `p` commuting with a simple central subalgebra `N`, with both corners equal to
copies of `N` and a partial isometry `v` from `1 - p` into `p`, gives a twisted corner, as soon as a
trace and a bimodule map onto the scalars at `p` and `1 - p` say that `p` is the larger corner.

## Main results

* `SmallIndexSubfactors.exists_twistedCorner`
-/

namespace SmallIndexSubfactors

universe u

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}

/-- An element of `N` with vanishing product with a nonzero idempotent commuting with `N` is
zero. -/
theorem eq_of_mul_eq_mul (hsimple : IsSimpleRing N) {p : M}
    (hcomm : ∀ a : N, (a : M) * p = p * a) (hp0 : p ≠ 0) {a b : N}
    (hab : (a : M) * p = b * p) : a = b := by
  by_contra hne
  obtain ⟨k, x, y, hxy⟩ := exists_sum_mul_mul_eq_one (sub_ne_zero.2 hne)
  apply hp0
  have h1 := congrArg (fun z : N => (z : M) * p) hxy
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, OneMemClass.coe_one, one_mul,
    AddSubgroupClass.coe_sub, Finset.sum_mul] at h1
  rw [← h1]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [mul_assoc _ (y i : M) p, hcomm, mul_assoc (x i : M), ← mul_assoc _ p, sub_mul, hab, sub_self,
    zero_mul, mul_zero]

/-- **Two trivial corners make a twisted corner.** -/
theorem exists_twistedCorner (hsimple : IsSimpleRing N)
    (hcentral : ∀ a : N, (∀ b : N, a * b = b * a) → ∃ z : ℂ, a = z • 1) {p v w : M}
    (hpp : p * p = p) (hcomm : ∀ a : N, (a : M) * p = p * a) (hwv : w * v = 1 - p)
    (hpv : p * v = v) (hvq : v * (1 - p) = v) (hwp : w * p = w) (hpw : p * w = 0)
    (hcornP : ∀ x, p * x * p = x → ∃ a : N, x = a * p)
    (hcornQ : ∀ x, (1 - p) * x * (1 - p) = x → ∃ a : N, x = a * (1 - p))
    {E : M →ₗ[ℂ] M} (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x) {tr : M →ₗ[ℂ] ℂ}
    (htrc : ∀ x y, tr (x * y) = tr (y * x)) (htr1 : tr 1 = 1) (htrE : ∀ x, tr (E x) = tr x)
    {t : ℝ} (ht : 1 / 2 < t) (ht1 : t < 1) (hEP : E p = (t : ℂ) • 1)
    (hEQ : E (1 - p) = ((1 - t : ℝ) : ℂ) • 1) :
    ∃ D : TwistedCorner N, D.p = p := by
  have htrmul : ∀ (a : N) (z : M) (c : ℂ), E z = c • 1 → tr ((a : M) * z) = c * tr a :=
    fun a z c hz => by
      rw [← htrE, hEl _ a.2, hz, mul_smul_comm, mul_one, map_smul, smul_eq_mul]
  have hp0 : p ≠ 0 := fun h => by
    have h1 := htrE p
    rw [hEP, h, map_smul, htr1, map_zero, smul_eq_mul, mul_one] at h1
    have : t = 0 := by exact_mod_cast h1
    linarith
  have hp1 : p ≠ 1 := fun h => by
    have h1 := htrE (1 - p)
    rw [hEQ, h, sub_self, map_smul, htr1, map_zero, smul_eq_mul, mul_one] at h1
    have : (1 - t : ℝ) = 0 := by exact_mod_cast h1
    linarith
  have hcommQ : ∀ a : N, (a : M) * (1 - p) = (1 - p) * a := fun a => by
    rw [mul_sub, sub_mul, mul_one, one_mul, hcomm]
  have hvp : v * p = 0 := by rw [← hvq, mul_assoc, sub_mul, one_mul, hpp, sub_self, mul_zero]
  have hqw : (1 - p) * w = w := by rw [sub_mul, one_mul, hpw, sub_zero]
  have hqq : (1 - p) * (1 - p) = 1 - p := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hpp, sub_self, sub_zero]
  have hinj := @eq_of_mul_eq_mul _ _ _ N hsimple p hcomm hp0
  choose θ hθ using fun a : N => hcornP (v * a * w)
    (by simp only [← mul_assoc, hpv]; simp only [mul_assoc, hwp])
  have hvw : v * w = (θ 1 : M) * p := by rw [← hθ, OneMemClass.coe_one, mul_one]
  have hvmul : ∀ a : N, v * (a : M) = (θ a : M) * v := fun a => by
    rw [← hpv, ← mul_assoc (θ a : M), ← hθ, hpv, mul_assoc (v * (a : M)), hwv, mul_assoc, hcommQ,
      ← mul_assoc, hvq]
  have hmulw : ∀ a : N, (a : M) * w = w * (θ a : M) := fun a => by
    conv_rhs => rw [← hwp, mul_assoc, ← hcomm, ← hθ, ← mul_assoc, ← mul_assoc, hwv, ← hcommQ,
      mul_assoc, hqw]
  have hθadd : ∀ a b, θ (a + b) = θ a + θ b := fun a b => hinj (by
    rw [← hθ, AddMemClass.coe_add, AddMemClass.coe_add, add_mul _ _ p, ← hθ, ← hθ, mul_add,
      add_mul])
  have hθsmul : ∀ (c : ℂ) a, θ (c • a) = c • θ a := fun c a => hinj (by
    rw [← hθ, SetLike.val_smul, SetLike.val_smul, smul_mul_assoc, ← hθ, mul_smul_comm,
      smul_mul_assoc])
  refine ⟨
    { p := p
      v := v
      vs := w
      θ := { toFun := θ, map_add' := hθadd, map_smul' := hθsmul }
      tr := tr.comp N.val.toLinearMap
      ratio := (1 - t) / t
      ratio_pos := div_pos (by linarith) (by linarith)
      ratio_lt := by rw [div_lt_one (by linarith : (0 : ℝ) < t)]; linarith
      simple := hsimple
      central := hcentral
      p_ne_one := hp1
      p_idem := hpp
      p_comm := hcomm
      θ_mul := fun a b => hinj (by
        show (θ (a * b) : M) * p = ((θ a * θ b : N) : M) * p
        rw [← hθ, MulMemClass.coe_mul, MulMemClass.coe_mul, mul_assoc (θ a : M), ← hθ,
          ← mul_assoc (θ a : M), ← mul_assoc (θ a : M), ← hvmul]
        simp only [mul_assoc])
      vs_v := hwv
      v_vs := hvw
      p_v := hpv
      v_p := hvp
      vs_p := hwp
      p_vs := hpw
      v_mul := hvmul
      mul_vs := hmulw
      decomp := fun x => ?_
      surj := fun a ha => ?_
      tr_comm := fun a b => ?_
      tr_one := htr1
      tr_θ := fun a => ?_ }, rfl⟩
  · obtain ⟨a, ha⟩ := hcornP (p * x * p) (by
      simp only [← mul_assoc, hpp]; simp only [mul_assoc, hpp])
    obtain ⟨b, hb⟩ := hcornP (p * x * w) (by
      simp only [← mul_assoc, hpp]; simp only [mul_assoc, hwp])
    obtain ⟨c, hc⟩ := hcornP (v * x * p) (by
      simp only [← mul_assoc, hpv]; simp only [mul_assoc, hpp])
    obtain ⟨d, hd⟩ := hcornQ ((1 - p) * x * (1 - p)) (by
      simp only [← mul_assoc, hqq]; simp only [mul_assoc, hqq])
    refine ⟨a, b, c, d, ?_⟩
    have e1 : p * x * (1 - p) = (b : M) * v := by
      rw [← hwv, ← mul_assoc, hb, mul_assoc, hpv]
    have e2 : (1 - p) * x * p = w * (c : M) := by
      rw [← hwv, mul_assoc w v x, mul_assoc w (v * x) p, hc, hcomm, ← mul_assoc, hwp]
    rw [← ha, ← hd, ← e1, ← e2]
    simp only [mul_sub, sub_mul, mul_one, one_mul]
    abel
  · obtain ⟨c, hc⟩ := hcornQ (w * a * v) (by
      simp only [← mul_assoc, hqw]; simp only [mul_assoc, hvq])
    refine ⟨c, hinj ?_⟩
    show (θ c : M) * p = _
    rw [← hθ]
    calc v * (c : M) * w = v * (w * a * v) * w := by
          rw [hc, mul_assoc v ((c : M) * (1 - p)) w, mul_assoc (c : M), hqw, ← mul_assoc]
      _ = v * w * (a : M) * (v * w) := by simp only [mul_assoc]
      _ = (θ 1 : M) * (a : M) * (θ 1 : M) * p := by
          simp only [hvw, mul_assoc]
          rw [← mul_assoc p (a : M), ← hcomm a, mul_assoc (a : M) p, ← mul_assoc p (θ 1 : M),
            ← hcomm, mul_assoc (θ 1 : M) p p, hpp]
      _ = (a : M) * p := congrArg (· * p) (congrArg Subtype.val ha)
  · show tr ((a * b : N) : M) = tr ((b * a : N) : M)
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, htrc]
  · show tr (θ a : M) = _ * tr (a : M)
    have h1 := htrmul (θ a) p _ hEP
    rw [← hθ, htrc, ← mul_assoc, hwv, ← hcommQ, htrmul a _ _ hEQ] at h1
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff ht0, mul_comm (tr (θ a))]
    exact h1.symm

end SmallIndexSubfactors
