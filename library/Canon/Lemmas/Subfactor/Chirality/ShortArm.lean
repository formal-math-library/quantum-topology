import Canon.Lemmas.LambdaLattice.Shift
import Canon.Lemmas.LambdaLattice.SmallModulus
import Canon.Lemmas.LambdaLattice.TemperleyLieb
import Canon.Lemmas.Subfactor.Gap.ChainTwo

/-!
# The first levels of a standard lattice of modulus less than two

The weight `d ^ k * tr p` of a non-zero projection `p` of `A 0 k` is at least one, so a projection
of weight less than two has a one-dimensional corner. Hence, for `d < 2`, if `A 0 2` has dimension
three, then `A 0 3` has dimension at most ten: what lies outside the ideal of `e 2` has the weight
`d ^ 3 - 3 d < 2`.

## Main results

* `LambdaLattice.IsStandard.exists_corner_eq_smul`: projections of weight less than two.
* `LambdaLattice.IsStandard.finrank_alg_three_le`: `dim A 0 3 ≤ 10` if `dim A 0 2 = 3`.
-/

open Module

namespace LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- A projection of `A 0 k` of weight less than two is minimal or zero. -/
theorem IsStandard.exists_corner_eq_smul (hst : L.IsStandard) {k : ℕ} {h : 𝔄}
    (hh : h ∈ L.alg 0 k) (hp : IsStarProjection h) (hw : L.modulus ^ k * (L.tr h).re < 2)
    {z : 𝔄} (hz : z ∈ L.alg 0 k) : ∃ c : ℂ, h * z * h = c • h := by
  rcases eq_or_ne h 0 with rfl | h0
  · exact ⟨0, by simp⟩
  have := L.alg_finite 0 k
  obtain ⟨p, hpmin, hhp⟩ := L.exists_isMinimalProjection_mul_eq (L.alg 0 k) hh hp h0
  obtain ⟨hpB, hpp, hp0, hmin⟩ := hpmin
  by_cases hph : p = h
  · subst hph
    exact hmin z hz
  exfalso
  have hph' : p * h = p := by
    have := congrArg star hhp
    rwa [star_mul, hpp.isSelfAdjoint.star_eq, hp.isSelfAdjoint.star_eq] at this
  have hr : IsStarProjection (h - p) := hpp.sub_of_mul_eq_left hp hph'
  have h1 := hst.one_le_modulus_pow_mul_tr hpB hpp hp0
  have h2 := hst.one_le_modulus_pow_mul_tr (sub_mem hh hpB) hr (sub_ne_zero.2 (Ne.symm hph))
  rw [map_sub, Complex.sub_re, mul_sub] at h2
  linarith

/-- When `A 0 1` is `ℂ`, the expectation onto it is the trace. -/
theorem cond_zero_one_eq (h01 : L.alg 0 1 = ⊥) (z : 𝔄) : L.cond 0 1 z = L.tr z • (1 : 𝔄) := by
  have hm := L.cond_mem 0 1 z
  rw [h01, StarSubalgebra.mem_bot] at hm
  obtain ⟨c, hc⟩ := hm
  have h2 := L.tr_cond 0 1 z
  rw [← hc, L.tr_algebraMap] at h2
  rw [← hc, h2, Algebra.algebraMap_eq_smul_one]

/-- When `A 0 2` has dimension three and `A 0 1` is `ℂ`, it is spanned by `e 1` and two orthogonal
projections. -/
theorem exists_three_projections (h01 : L.alg 0 1 = ⊥) (h2 : finrank ℂ (L.alg 0 2) = 3) :
    ∃ p q : 𝔄, p ∈ L.alg 0 2 ∧ q ∈ L.alg 0 2 ∧ IsStarProjection p ∧ IsStarProjection q ∧
      p ≠ 0 ∧ q ≠ 0 ∧ p * q = 0 ∧ p + q = 1 - L.e 1 ∧
      ∀ z ∈ L.alg 0 2, z ∈ Submodule.span ℂ (Set.range ![L.e 1, p, q]) := by
  have := L.alg_finite 0 2
  have he := L.e_mem_alg_zero (k := 2) (j := 1) le_rfl le_rfl
  have hep := L.e_isStarProjection 1 le_rfl
  have h12 : L.alg 1 2 = ⊥ := by
    have hfin := L.alg_finite 1 2
    have h := (L.finrank_alg_succ 0 1 (Nat.zero_le 1)).symm
    rw [h01] at h
    have hnt : Nontrivial 𝔄 := nontrivial_of_ne (1 : 𝔄) 0 fun h => by
      have := L.tr_one
      rw [h, map_zero] at this
      exact zero_ne_one this
    have hle : (⊥ : StarSubalgebra ℂ 𝔄).toSubalgebra.toSubmodule ≤
        (L.alg 1 2).toSubalgebra.toSubmodule := fun z hz => (bot_le : ⊥ ≤ L.alg 1 2) hz
    exact (StarSubalgebra.toSubalgebra_injective (Subalgebra.toSubmodule_injective
      (Submodule.eq_of_le_of_finrank_le hle h.le))).symm
  have hright : ∀ z ∈ L.alg 0 2, ∃ c : ℂ, z * L.e 1 = c • L.e 1 := fun z hz => by
    obtain ⟨a, ha, hae⟩ := L.exists_mem_mul_e_eq' (i := 0) (m := 1) le_rfl hz
    rw [h12, StarSubalgebra.mem_bot] at ha
    obtain ⟨c, rfl⟩ := ha
    rw [Nat.zero_add] at hae
    exact ⟨c, by rw [← hae, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]⟩
  have hleft : ∀ z ∈ L.alg 0 2, ∃ c : ℂ, L.e 1 * z = c • L.e 1 := fun z hz => by
    obtain ⟨c, hc⟩ := hright _ (star_mem hz)
    refine ⟨star c, ?_⟩
    have := congrArg star hc
    rwa [star_mul, star_star, star_smul, hep.isSelfAdjoint.star_eq] at this
  set f := 1 - L.e 1 with hf
  have hfm : f ∈ L.alg 0 2 := sub_mem (one_mem _) he
  have hfp : IsStarProjection f := hep.one_sub
  -- three elements do not fit into two dimensions
  have hnot : ¬ ∀ z ∈ L.alg 0 2, ∃ c : ℂ, f * z * f = c • f := by
    intro h
    have hle : (L.alg 0 2).toSubalgebra.toSubmodule ≤
        Submodule.span ℂ (Set.range ![L.e 1, f]) := by
      intro z hz
      obtain ⟨c, hc⟩ := h z hz
      obtain ⟨a, ha⟩ := hright z hz
      obtain ⟨b, hb⟩ := hleft z hz
      have hz' : z = (a + b - a) • L.e 1 + c • f := by
        have h3 : L.e 1 * z * L.e 1 = a • L.e 1 := by
          rw [mul_assoc, ha, mul_smul_comm, hep.isIdempotentElem.eq]
        rw [← hc, hf, sub_mul, sub_mul, one_mul, mul_sub, mul_sub, mul_one, mul_one, h3, ha, hb,
          add_sub_cancel_left]
        abel
      rw [hz']
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    have := FiniteDimensional.span_of_finite ℂ (Set.finite_range ![L.e 1, f])
    have h3 := (Submodule.finrank_mono hle).trans (finrank_range_le_card ![L.e 1, f])
    rw [Fintype.card_fin] at h3
    change finrank ℂ (L.alg 0 2) ≤ 2 at h3
    omega
  have hf0 : f ≠ 0 := fun h => hnot fun z _ => ⟨0, by simp [h]⟩
  obtain ⟨p, ⟨hpB, hpp, hp0, hmin⟩, hfp'⟩ :=
    L.exists_isMinimalProjection_mul_eq (L.alg 0 2) hfm hfp hf0
  have hpf : p * f = p := by
    have := congrArg star hfp'
    rwa [star_mul, hpp.isSelfAdjoint.star_eq, hfp.isSelfAdjoint.star_eq] at this
  have hne : p ≠ f := fun h => hnot fun z hz => h ▸ hmin z hz
  have hqp : IsStarProjection (f - p) := hpp.sub_of_mul_eq_left hfp hpf
  have hq0 : f - p ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hpe : p * L.e 1 = 0 := by
    rw [← hpf, mul_assoc, hf, sub_mul, one_mul, hep.isIdempotentElem.eq, sub_self, mul_zero]
  have hpq : p * (f - p) = 0 := by rw [mul_sub, hpf, hpp.isIdempotentElem.eq, sub_self]
  refine ⟨p, f - p, hpB, sub_mem hfm hpB, hpp, hqp, hp0, hq0, hpq, add_sub_cancel p f, ?_⟩
  have hqe : (f - p) * L.e 1 = 0 := by
    rw [sub_mul, hpe, sub_zero, hf, sub_mul, one_mul, hep.isIdempotentElem.eq, sub_self]
  have hep' : L.e 1 * p = 0 := by
    have := congrArg star hpe
    rwa [star_mul, hep.isSelfAdjoint.star_eq, hpp.isSelfAdjoint.star_eq, star_zero] at this
  have heq' : L.e 1 * (f - p) = 0 := by
    have := congrArg star hqe
    rwa [star_mul, hep.isSelfAdjoint.star_eq, hqp.isSelfAdjoint.star_eq, star_zero] at this
  have hqp' : (f - p) * p = 0 := by
    rw [sub_mul, hfp', hpp.isIdempotentElem.eq, sub_self]
  have he0 : L.e 1 ≠ 0 := fun h => by
    have h3 := L.tr_mul_e (j := 1) le_rfl (one_mem (L.alg 0 1))
    rw [h, one_mul, map_zero, L.tr_one, mul_one] at h3
    exact pow_ne_zero 2 (inv_ne_zero (Complex.ofReal_ne_zero.2 L.modulus_pos.ne')) h3.symm
  have hli : LinearIndependent ℂ ![L.e 1, p, f - p] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hg
    have e0 := congrArg (fun u => u * L.e 1) hg
    have e1 := congrArg (fun u => u * p) hg
    have e2 := congrArg (fun u => u * (f - p)) hg
    simp only [add_mul, smul_mul_assoc, hep.isIdempotentElem.eq, hpe, hqe, smul_zero, add_zero,
      zero_mul] at e0
    simp only [add_mul, smul_mul_assoc, hpp.isIdempotentElem.eq, hep', hqp', smul_zero, add_zero,
      zero_add, zero_mul] at e1
    simp only [add_mul, smul_mul_assoc, hqp.isIdempotentElem.eq, heq', hpq, smul_zero, zero_add,
      zero_mul] at e2
    intro i
    fin_cases i
    · exact (smul_eq_zero.1 e0).resolve_right he0
    · exact (smul_eq_zero.1 e1).resolve_right hp0
    · exact (smul_eq_zero.1 e2).resolve_right hq0
  have hle : Submodule.span ℂ (Set.range ![L.e 1, p, f - p]) ≤
      (L.alg 0 2).toSubalgebra.toSubmodule := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [he, hpB, sub_mem hfm hpB]
  have heq := Submodule.eq_of_le_of_finrank_le hle (by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
    exact h2.le)
  exact fun z hz => heq.ge hz

/-- The part of a projection of `A 0 2` in the ideal of `e 2`, and what is left. -/
theorem exists_top_part (h01 : L.alg 0 1 = ⊥) {p : 𝔄} (hp : p ∈ L.alg 0 2)
    (hpp : IsStarProjection p) (hp0 : p ≠ 0) :
    ∃ c : ℂ, p - c • (p * L.e 2 * p) ∈ L.alg 0 3 ∧ IsStarProjection (p - c • (p * L.e 2 * p)) ∧
      L.tr (p - c • (p * L.e 2 * p)) = L.tr p - (L.modulus : ℂ)⁻¹ ^ 2 := by
  obtain ⟨t, ht, htr⟩ := L.exists_tr_eq_pos hpp hp0
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have hep := L.e_isStarProjection 2 (by omega)
  have hpm : p ∈ L.alg 0 3 := L.alg_mono _ _ _ _ le_rfl (by omega) hp
  have hepe : L.e 2 * p * L.e 2 = (t : ℂ) • L.e 2 := by
    rw [L.e_mul_mul_e 0 2 (by omega) p hp, cond_zero_one_eq h01, smul_mul_assoc, one_mul, htr]
  set g := (t : ℂ)⁻¹ • (p * L.e 2 * p) with hg
  have hsq : p * L.e 2 * p * (p * L.e 2 * p) = (t : ℂ) • (p * L.e 2 * p) :=
    calc p * L.e 2 * p * (p * L.e 2 * p) = p * (L.e 2 * (p * p) * L.e 2) * p := by
          simp only [mul_assoc]
      _ = _ := by rw [hpp.isIdempotentElem.eq, hepe, mul_smul_comm, smul_mul_assoc]
  have hgp : IsStarProjection g := by
    refine ⟨?_, ?_⟩
    · show g * g = g
      rw [hg, smul_mul_smul_comm, hsq, smul_smul, mul_assoc, inv_mul_cancel₀ htc, mul_one]
    · rw [IsSelfAdjoint, hg, star_smul, star_mul, star_mul, hpp.isSelfAdjoint.star_eq,
        hep.isSelfAdjoint.star_eq, Complex.star_def, map_inv₀, Complex.conj_ofReal, mul_assoc]
  have hgp' : g * p = g := by
    rw [hg, smul_mul_assoc, mul_assoc, hpp.isIdempotentElem.eq]
  refine ⟨(t : ℂ)⁻¹, sub_mem hpm (StarSubalgebra.smul_mem _ (mul_mem (mul_mem hpm
    (L.e_mem_alg_zero (by omega) le_rfl)) hpm) _), hgp.sub_of_mul_eq_left hpp hgp', ?_⟩
  rw [map_sub, map_smul, L.tr_mul_comm, ← mul_assoc, hpp.isIdempotentElem.eq,
    L.tr_mul_e (by omega) hp, htr, smul_eq_mul]
  field_simp

/-- **The third level of a short arm.** Below modulus two, if `A 0 2` has dimension three, then
`A 0 3` has dimension at most ten. -/
theorem IsStandard.finrank_alg_three_le (hst : L.IsStandard) (hlt : L.modulus < 2)
    (h2 : finrank ℂ (L.alg 0 2) = 3) : finrank ℂ (L.alg 0 3) ≤ 10 := by
  have h01 := hst.alg_zero_one_eq_bot hlt
  obtain ⟨p, q, hp, hq, hpp, hqp, hp0, hq0, hpq, hsum, hspan⟩ := exists_three_projections h01 h2
  obtain ⟨c, hhp, hhpp, hptr⟩ := exists_top_part h01 hp hpp hp0
  obtain ⟨c', hhq, hhqp, hqtr⟩ := exists_top_part h01 hq hqp hq0
  set h₁ := p - c • (p * L.e 2 * p) with hh₁
  set h₂ := q - c' • (q * L.e 2 * q) with hh₂
  set b : Fin 3 → 𝔄 := ![L.e 1, p, q] with hb
  set I : Submodule ℂ 𝔄 :=
    Submodule.span ℂ (Set.range fun ij : Fin 3 × Fin 3 => b ij.1 * L.e 2 * b ij.2) with hI
  have hgen : ∀ x ∈ L.alg 0 2, ∀ y ∈ L.alg 0 2, x * L.e 2 * y ∈ I := by
    intro x hx y hy
    obtain ⟨u, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hspan x hx)
    obtain ⟨v, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hspan y hy)
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(_, _), rfl⟩))
  have hbmem : ∀ i, b i ∈ L.alg 0 2 := by
    intro i
    fin_cases i
    exacts [L.e_mem_alg_zero le_rfl le_rfl, hp, hq]
  have hl : ∀ z ∈ L.alg 0 3, ∀ w ∈ I, z * w ∈ I := by
    intro z hz w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨i, j⟩, rfl⟩ := hw
      obtain ⟨y, hy, hye⟩ := L.exists_mem_mul_e_eq (i := 0) (j := 2) (by omega)
        (mul_mem hz (L.alg_mono 0 2 0 3 le_rfl (by omega) (hbmem i)))
      rw [show z * (b i * L.e 2 * b j) = z * b i * L.e 2 * b j by simp only [mul_assoc], ← hye]
      exact hgen y hy _ (hbmem j)
    | zero => rw [mul_zero]; exact zero_mem _
    | add u v _ _ hu hv => rw [mul_add]; exact add_mem hu hv
    | smul r u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu
  have hstar : ∀ w ∈ I, star w ∈ I := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨i, j⟩, rfl⟩ := hw
      rw [star_mul, star_mul, (L.e_isStarProjection 2 (by omega)).isSelfAdjoint.star_eq,
        ← mul_assoc]
      exact hgen _ (star_mem (hbmem j)) _ (star_mem (hbmem i))
    | zero => rw [star_zero]; exact zero_mem _
    | add u v _ _ hu hv => rw [star_add]; exact add_mem hu hv
    | smul r u _ hu => rw [star_smul]; exact Submodule.smul_mem _ _ hu
  have hr : ∀ z ∈ L.alg 0 3, ∀ w ∈ I, w * z ∈ I := fun z hz w hw => by
    have := hstar _ (hl _ (star_mem hz) _ (hstar w hw))
    rwa [star_mul, star_star, star_star] at this
  have hpq' : p * h₂ = 0 ∧ h₁ * q = 0 := by
    refine ⟨?_, ?_⟩
    · rw [hh₂, mul_sub, mul_smul_comm, ← mul_assoc, ← mul_assoc, hpq, zero_mul, zero_mul,
        smul_zero, sub_zero]
    · rw [hh₁, sub_mul, smul_mul_assoc, mul_assoc, hpq, mul_zero, smul_zero, sub_zero]
  have h12 : h₁ * h₂ = 0 := by
    rw [hh₁, sub_mul, hpq'.1, smul_mul_assoc, mul_assoc, hpq'.1, mul_zero, smul_zero, sub_zero]
  set h := h₁ + h₂ with hh
  have hhproj : IsStarProjection h := hhpp.add hhqp h12
  have hhm : h ∈ L.alg 0 3 := add_mem hhp hhq
  have hcompl : 1 - h ∈ I := by
    have he12 : L.e 1 = (L.modulus : ℂ) ^ 2 • (L.e 1 * L.e 2 * L.e 1) := by
      rw [L.e_mul_e_succ_mul_e 1 le_rfl, smul_smul, ← mul_pow,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 L.modulus_pos.ne'), one_pow, one_smul]
    have : 1 - h = L.e 1 + c • (p * L.e 2 * p) + c' • (q * L.e 2 * q) := by
      rw [hh, hh₁, hh₂, show (1 : 𝔄) = L.e 1 + (p + q) by rw [hsum, add_sub_cancel]]
      abel
    rw [this, he12]
    exact add_mem (add_mem (Submodule.smul_mem _ _ (hgen _ (hbmem 0) _ (hbmem 0)))
      (Submodule.smul_mem _ _ (hgen p hp p hp))) (Submodule.smul_mem _ _ (hgen q hq q hq))
  have hw : L.modulus ^ 3 * (L.tr h).re < 2 := by
    have hd := L.modulus_pos
    have htrh : L.tr h = ((1 - 3 * L.modulus⁻¹ ^ 2 : ℝ) : ℂ) := by
      have h1 : L.tr p + L.tr q = 1 - (L.modulus : ℂ)⁻¹ ^ 2 := by
        rw [← map_add, hsum, map_sub, L.tr_one]
        congr 1
        have := L.tr_mul_e (j := 1) le_rfl (one_mem (L.alg 0 1))
        rwa [one_mul, L.tr_one, mul_one] at this
      rw [hh, map_add, hptr, hqtr]
      push_cast
      linear_combination h1
    rw [htrh, Complex.ofReal_re]
    have e : L.modulus ^ 3 * (1 - 3 * L.modulus⁻¹ ^ 2) = L.modulus ^ 3 - 3 * L.modulus := by
      field_simp
    rw [e]
    nlinarith [mul_pos (sub_pos.2 hlt) (pow_pos (add_pos hd one_pos) 2)]
  have hle : (L.alg 0 3).toSubalgebra.toSubmodule ≤ I ⊔ Submodule.span ℂ {h} := by
    intro z hz
    obtain ⟨r, hr'⟩ := hst.exists_corner_eq_smul hhm hhproj hw hz
    have hz' : z = ((1 - h) * z + h * z * (1 - h)) + h * z * h := by noncomm_ring
    rw [hz']
    refine Submodule.add_mem_sup (add_mem (hr z hz _ hcompl) (hl _ (mul_mem hhm hz) _ hcompl)) ?_
    rw [hr']
    exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self h)
  have hfinI : FiniteDimensional ℂ I := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have h9 : finrank ℂ I ≤ 9 := by
    refine (finrank_range_le_card _).trans (le_of_eq ?_)
    simp
  have h1' : finrank ℂ (Submodule.span ℂ {h}) ≤ 1 := by
    simpa using finrank_span_le_card (R := ℂ) ({h} : Set 𝔄)
  have h3 := (Submodule.finrank_mono hle).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  change finrank ℂ (L.alg 0 3) ≤ _ at h3
  omega

end LambdaLattice
