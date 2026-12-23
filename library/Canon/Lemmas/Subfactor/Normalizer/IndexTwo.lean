import Canon.Lemmas.Subfactor.Normalizer.OnSpace
import Canon.Lemmas.VonNeumann.UnitarySqrt

/-!
# Subfactors of index two

An irreducible subfactor `N` of index two in `M` is normalised by a symmetry `s` of `M`, and
`M = N + N s`: the factor `M` is the crossed product of `N` by an involution. The projection
`1 - e₁` gives a normalising unitary, and a square root of its square corrects it.

## Main results

* `Subfactor.Normalizer.tr_e_one_eq`: the trace of the Jones projection.
* `Subfactor.Normalizer.exists_symmetry_of_jonesIndex_eq_two`: the symmetry.
-/

namespace Subfactor.Normalizer

open Tower VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- The trace of the Jones projection is the inverse of the index. -/
theorem tr_e_one_eq {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} (hJ : IsJonesTower N M T e tr)
    {c : ℝ} (hc : 0 ≤ c) (h : jonesIndex N M = ENNReal.ofReal c) : tr (e 1) = ((c⁻¹ : ℝ) : ℂ) := by
  obtain ⟨r, hr, hr'⟩ := hJ.isAlgebraic.exists_tau_pos
  have e := hJ.jonesIndex_eq
  rw [h, hr', Complex.ofReal_re, ENNReal.ofReal_eq_ofReal_iff hc (inv_nonneg.2 hr.le)] at e
  rw [hr', e, inv_inv]

/-- **Subfactors of index two.** An irreducible subfactor of index two has a symmetry that
normalises it and spans a complement over it. -/
theorem exists_symmetry_of_jonesIndex_eq_two (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hirr : IsIrreducible N M) (hidx : jonesIndex N M = 2) :
    ∃ s ∈ M, star s = s ∧ s * s = 1 ∧ (∀ x ∈ N, s * x * s ∈ N) ∧
      (∀ x ∈ M, ∃ a ∈ N, ∃ b ∈ N, x = a + b * s) ∧
      ∀ a ∈ N, ∀ b ∈ N, a + b * s = 0 → a = 0 ∧ b = 0 := by
  obtain ⟨L, e, tr, hJ, rfl, rfl, hfac, htr⟩ :=
    exists_isJonesTower_toStarSubalgebra_of_jonesIndex_ne_top hN hM hirr.1
      (by rw [hidx]; exact ENNReal.ofNat_ne_top)
  have h := hJ.isAlgebraic
  have hτ : tr (e 1) = ((2⁻¹ : ℝ) : ℂ) := tr_e_one_eq hJ zero_le_two (by rw [hidx]; simp)
  have he : e 1 ∈ relativeCommutant (L 0).toStarSubalgebra (L 2).toStarSubalgebra := by
    simpa [proj] using
      (isNormalizing_one (T := fun k => (L k).toStarSubalgebra)).proj_mem_relativeCommutant h
  have hp : IsStarProjection (1 - e 1) := (h.e_isStarProjection 0).one_sub
  obtain ⟨m, hm, hme⟩ := exists_isNormalizing_of_tr_eq h (hfac 2).1 (htr 2) hirr (p := 1 - e 1)
    (sub_mem (one_mem _) he) hp
    (by rw [map_sub, h.tr_one, hτ]; push_cast; norm_num)
  have hirr' := exists_eq_smul_one_of_commute hirr
  have hme' : m * e 1 * star m = 1 - e 1 := hme
  -- the square of `m` lies in `N`, and `m` is orthogonal to `N`
  have hmm : m * m ∈ L 0 := by
    refine (h.mem_iff_commute_e 0 (mul_mem hm.mem hm.mem)).2 ?_
    have e1 : e 1 * m = m - m * e 1 := by
      rw [eq_sub_iff_add_eq', ← eq_sub_iff_add_eq, ← one_sub_mul, ← hme', mul_assoc, hm.isometry,
        mul_one]
    rw [zero_add, ← mul_assoc, e1, sub_mul, mul_assoc m (e 1), e1, mul_sub, sub_sub_cancel,
      mul_assoc]
  have hm0 : cexp (fun k => (L k).toStarSubalgebra) tr 0 m = 0 := by
    have := isNormalizing_one.star_mul_mem_or_cexp_eq_zero h hirr' hm
    rw [star_one, one_mul] at this
    refine this.resolve_left fun hmem => h.e_ne_zero 0 ?_
    rw [← h.e_commute 0 hmem, mul_assoc, hm.coisometry, mul_one] at hme'
    have e1 := congrArg (e 1 * ·) hme'
    simpa only [zero_add, mul_sub, mul_one, h.e_mul_self 0, sub_self] using e1
  -- the correction by a square root
  obtain ⟨b, hb, hb', hbb, hbT⟩ := exists_unitary_sqrt (v := star (m * m))
    (by rw [star_star, star_mul, mul_assoc, ← mul_assoc m (star m), hm.coisometry, one_mul,
      hm.coisometry])
    (by rw [star_star, star_mul, mul_assoc, ← mul_assoc (star m) m, hm.isometry, one_mul,
      hm.isometry])
  have hbN : b ∈ L 0 := (mem_iff_forall_commutant _).2 fun y hy =>
    hbT y ((mem_iff_forall_commutant _).1 (star_mem hmm) y hy)
  have hbm : m * b = b * m := hbT m (by
    rw [Commute, SemiconjBy, star_mul, ← mul_assoc, hm.coisometry, one_mul, mul_assoc, hm.isometry,
      mul_one])
  have hss : b * m * (b * m) = 1 := by
    rw [mul_assoc, ← mul_assoc m, hbm, mul_assoc, ← mul_assoc b, hbb, star_mul, mul_assoc,
      ← mul_assoc (star m) m, hm.isometry, one_mul, hm.isometry]
  have hsu : star (b * m) * (b * m) = 1 := by
    rw [star_mul, mul_assoc, ← mul_assoc (star b), hb, one_mul, hm.isometry]
  have hs : star (b * m) = b * m := by
    rw [← mul_one (star (b * m)), ← hss, ← mul_assoc, hsu, one_mul]
  have hsN : ∀ x ∈ L 0, b * m * x * (b * m) ∈ L 0 := fun x hx => by
    have e : b * m * x * (b * m) = b * (m * x * star m) * star b := by
      nth_rw 2 [← hs]
      rw [star_mul]
      simp only [mul_assoc]
    rw [e]
    refine mul_mem (mul_mem hbN ?_) (star_mem hbN)
    have := (hm.inv h hirr').conj_mem x hx
    rwa [star_star] at this
  refine ⟨b * m, mul_mem (h.mono 0 hbN) hm.mem, hs, hss, hsN, fun x hx => ?_,
    fun a ha c hc hac => ?_⟩
  · have hmx : star m * x ∈ L 1 := mul_mem (star_mem hm.mem) hx
    have hE := cexp_mem (fun k => (L k).toStarSubalgebra) tr 0 (star m * x)
    have hEx := cexp_mem (fun k => (L k).toStarSubalgebra) tr 0 x
    refine ⟨_, hEx, _,
      mul_mem (by simpa using (hm.inv h hirr').conj_mem _ hE) (star_mem hbN), ?_⟩
    rw [mul_assoc (m * _ * star m), ← mul_assoc (star b), hb, one_mul, mul_assoc _ (star m),
      hm.isometry, mul_one]
    refine sub_eq_zero.1 (h.eq_zero_of_mul_e 0 (sub_mem hx (add_mem
      (h.mono 0 hEx) (mul_mem hm.mem (h.mono 0 hE)))) ?_)
    rw [sub_mul, add_mul, mul_assoc m, ← e_mul_mul_e_eq_cexp h hx, ← e_mul_mul_e_eq_cexp h hmx]
    have e1 : m * (e 1 * (star m * x) * e 1) = (1 - e 1) * x * e 1 := by
      rw [← hme']
      simp only [mul_assoc]
    rw [zero_add, e1, ← add_mul, ← add_mul, add_sub_cancel, one_mul, sub_self]
  · have hbm0 : cexp (fun k => (L k).toStarSubalgebra) tr 0 (c * (b * m)) = 0 := by
      rw [← mul_assoc, cexp_mul_left h (mul_mem hc hbN) hm.mem, hm0, mul_zero]
    have ha0 : a = 0 := by
      have e1 : c * (b * m) = -a := eq_neg_of_add_eq_zero_right hac
      rwa [e1, cexp_eq h (h.mono 0 (neg_mem ha)) (neg_mem ha) fun _ _ => rfl, neg_eq_zero] at hbm0
    refine ⟨ha0, ?_⟩
    rw [ha0, zero_add] at hac
    rw [← mul_one c, ← hss, ← mul_assoc, hac, zero_mul]

end Subfactor.Normalizer
