import Canon.Lemmas.LambdaLattice.Shift
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.Atoms
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# A five-dimensional commutative two-step algebra at index five

If the algebra `A i (i + 2)` of a λ-lattice of index five is commutative of dimension five and
`A i (i + 1)` is trivial, its five atoms have trace `1 / 5` and the elements `5 p e (i + 2) p'` are
matrix units of the whole of `A i (i + 3)`.

## Main results

* `SmallIndexSubfactors.exists_matrixUnits`: the isomorphism with five-by-five matrices.
* `SmallIndexSubfactors.one_mem_span_of_matrixUnits`: the row is generated from there on.
-/

open Module Matrix

namespace SmallIndexSubfactors

open LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- At index five the parameter `λ` is `1 / 5`. -/
theorem inv_modulus_sq_eq_five (hd : L.modulus ^ 2 = 5) :
    (L.modulus : ℂ)⁻¹ ^ 2 = (5 : ℂ)⁻¹ := by
  rw [L.inv_modulus_sq_eq_ofReal, inv_pow, hd]
  norm_num

/-- An atom of a commutative five-dimensional `A i (i + 2)` has trace `1 / 5`, and
`5 p e (i + 2) p = p`. -/
theorem tr_atom_and_mul_e_mul (hd : L.modulus ^ 2 = 5) {i : ℕ} (h1 : L.alg i (i + 1) = ⊥)
    {p : Fin 5 → 𝔄} (hp : ∀ g, IsMinimalProjection (L.alg i (i + 2)) (p g))
    (hsum : ∑ g, p g = 1) (g : Fin 5) :
    L.tr (p g) = (5 : ℂ)⁻¹ ∧ (5 : ℂ) • (p g * L.e (i + 2) * p g) = p g := by
  have he := L.e_isStarProjection (i + 2) (by omega)
  choose t ht0 ht using fun g => L.exists_tr_eq_pos (hp g).2.1 (hp g).2.2.1
  have hepe : ∀ g, L.e (i + 2) * p g * L.e (i + 2) = (t g : ℂ) • L.e (i + 2) := fun g => by
    rw [L.e_mul_mul_e i (i + 2) (by omega) _ (hp g).1, show i + 2 - 1 = i + 1 by omega]
    obtain ⟨c, hc⟩ := StarSubalgebra.mem_bot.1 (h1 ▸ L.cond_mem i (i + 1) (p g))
    have := L.tr_cond i (i + 1) (p g)
    rw [← hc, L.tr_algebraMap, ht g] at this
    rw [← hc, this, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hres : ∀ g, IsStarProjection (p g - ((t g)⁻¹ : ℂ) • (p g * L.e (i + 2) * p g)) ∧
      L.tr (p g - ((t g)⁻¹ : ℂ) • (p g * L.e (i + 2) * p g)) = ((t g - 5⁻¹ : ℝ) : ℂ) := by
    intro g
    have hps := (hp g).2.1.isSelfAdjoint.star_eq
    have hpp := (hp g).2.1.isIdempotentElem.eq
    have hne : (t g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ht0 g).ne'
    set q := p g * L.e (i + 2) * p g with hq
    have hpq : p g * q = q := by rw [hq, ← mul_assoc, ← mul_assoc, hpp]
    have hqp : q * p g = q := by rw [hq, mul_assoc, hpp]
    have hqq : q * q = (t g : ℂ) • q := by
      calc q * q = p g * (L.e (i + 2) * (p g * p g) * L.e (i + 2)) * p g := by
            rw [hq]; simp only [mul_assoc]
        _ = (t g : ℂ) • q := by rw [hpp, hepe, mul_smul_comm, smul_mul_assoc]
    have hsq : star q = q := by
      rw [hq, star_mul, star_mul, hps, he.isSelfAdjoint.star_eq, mul_assoc]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change (p g - ((t g)⁻¹ : ℂ) • q) * (p g - ((t g)⁻¹ : ℂ) • q) = _
      rw [sub_mul, mul_sub, mul_sub, hpp, mul_smul_comm, hpq, smul_mul_assoc, hqp,
        smul_mul_smul_comm, hqq, smul_smul, mul_assoc, inv_mul_cancel₀ hne, mul_one, sub_self,
        sub_zero]
    · change star (p g - ((t g)⁻¹ : ℂ) • q) = _
      rw [star_sub, star_smul, hps, hsq, Complex.star_def, map_inv₀, Complex.conj_ofReal]
    · rw [map_sub, map_smul, ht, hq, L.tr_mul_comm, ← mul_assoc, hpp,
        L.tr_mul_e (by omega) (L.alg_mono _ _ _ _ (Nat.zero_le _) le_rfl (hp g).1), ht,
        inv_modulus_sq_eq_five hd, smul_eq_mul]
      field_simp
      push_cast
      ring
  have hge : ∀ g, 0 ≤ t g - 5⁻¹ := fun g => by
    obtain ⟨r, hr, hr'⟩ := L.exists_tr_eq_of_isStarProjection (hres g).1
    rw [(hres g).2, Complex.ofReal_inj] at hr'
    rw [hr']; exact hr
  have htot : ∑ g, (t g - 5⁻¹) = 0 := by
    have : ((∑ g, t g : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Complex.ofReal_one, ← L.tr_one, ← hsum, map_sum]
      exact Finset.sum_congr rfl fun g _ => (ht g).symm
    rw [Finset.sum_sub_distrib, Complex.ofReal_inj.1 this, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    norm_num
  have htg : t g = 5⁻¹ :=
    sub_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun g _ => hge g).1 htot g (Finset.mem_univ g))
  have hzero : p g - ((t g)⁻¹ : ℂ) • (p g * L.e (i + 2) * p g) = 0 := by
    refine L.eq_zero_of_tr_star_mul_self ?_
    rw [(hres g).1.isSelfAdjoint.star_eq, (hres g).1.isIdempotentElem.eq, (hres g).2, htg,
      sub_self, Complex.ofReal_zero]
  refine ⟨by rw [ht, htg]; norm_num, ?_⟩
  rw [htg] at hzero
  rw [eq_comm, ← sub_eq_zero]
  simpa using hzero

/-- **Matrix units.** The isomorphism of `A i (i + 3)` with five-by-five matrices: `A i (i + 2)`
is the diagonal, `e (i + 2)` the matrix with all entries `1 / 5`, the trace the normalised
trace. -/
theorem exists_matrixUnits (hd : L.modulus ^ 2 = 5) {i : ℕ} (h1 : L.alg i (i + 1) = ⊥)
    (hcomm : ∀ x ∈ L.alg i (i + 2), ∀ y ∈ L.alg i (i + 2), x * y = y * x)
    (hdim : finrank ℂ (L.alg i (i + 2)) = 5) :
    ∃ ι : Matrix (Fin 5) (Fin 5) ℂ →⋆ₐ[ℂ] 𝔄,
      (∀ x, x ∈ L.alg i (i + 3) ↔ ∃ M, ι M = x) ∧
      (∀ x, x ∈ L.alg i (i + 2) ↔ ∃ v, ι (diagonal v) = x) ∧
      ι (of fun _ _ => (5 : ℂ)⁻¹) = L.e (i + 2) ∧ ∀ M, L.tr (ι M) = (5 : ℂ)⁻¹ * M.trace := by
  have := L.alg_finite i (i + 2)
  obtain ⟨p, hp, horth, hsum, hspan⟩ := exists_atoms L (L.alg i (i + 2)) hcomm hdim
  have hatom := fun g => tr_atom_and_mul_e_mul hd h1 hp hsum g
  have he := L.e_isStarProjection (i + 2) (by omega)
  set e := L.e (i + 2) with hedef
  have hps : ∀ g, star (p g) = p g := fun g => (hp g).2.1.isSelfAdjoint.star_eq
  have hpp : ∀ g h, p g * p h = if g = h then p g else 0 := fun g h => by
    rcases eq_or_ne g h with rfl | hgh
    · rw [if_pos rfl, (hp g).2.1.isIdempotentElem.eq]
    · rw [if_neg hgh, horth g h hgh]
  have hsand : ∀ z ∈ L.alg i (i + 3), ∃ c : ℂ, e * z * e = c • e := fun z hz => by
    obtain ⟨a, ha, hae⟩ := L.exists_mem_mul_e_eq (j := i + 2) (by omega) hz
    obtain ⟨c, hc⟩ := StarSubalgebra.mem_bot.1 (h1 ▸ L.cond_mem i (i + 1) a)
    refine ⟨c, ?_⟩
    rw [mul_assoc, ← hae, ← mul_assoc, hedef, L.e_mul_mul_e i (i + 2) (by omega) a ha,
      show i + 2 - 1 = i + 1 by omega, ← hc, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul]
  have hepe : ∀ g, e * p g * e = (5 : ℂ)⁻¹ • e := fun g => by
    obtain ⟨c, hc⟩ := StarSubalgebra.mem_bot.1 (h1 ▸ L.cond_mem i (i + 1) (p g))
    have := L.tr_cond i (i + 1) (p g)
    rw [← hc, L.tr_algebraMap, (hatom g).1] at this
    rw [hedef, L.e_mul_mul_e i (i + 2) (by omega) _ (hp g).1, show i + 2 - 1 = i + 1 by omega,
      ← hc, this, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  set E : Fin 5 → Fin 5 → 𝔄 := fun g h => (5 : ℂ) • (p g * e * p h) with hE
  have hmul : ∀ g h k l, E g h * E k l = if h = k then E g l else 0 := fun g h k l => by
    have : E g h * E k l = (5 : ℂ) • (5 : ℂ) • (p g * (e * (p h * p k) * e) * p l) := by
      simp only [hE, smul_mul_assoc, mul_smul_comm, mul_assoc]
    rw [this, hpp]
    split_ifs
    · rw [hepe, mul_smul_comm, smul_mul_assoc, smul_smul (5 : ℂ) (5 : ℂ)⁻¹,
        mul_inv_cancel₀ (by norm_num), one_smul]
    · rw [mul_zero, zero_mul, mul_zero, zero_mul, smul_zero, smul_zero]
  have hdiag : ∀ g, E g g = p g := fun g => (hatom g).2
  have hstar : ∀ g h, star (E g h) = E h g := fun g h => by
    simp only [hE, star_smul, star_mul, hps, he.isSelfAdjoint.star_eq, mul_assoc, Complex.star_def,
      map_ofNat]
  let F : Matrix (Fin 5) (Fin 5) ℂ →ₗ[ℂ] 𝔄 :=
    { toFun := fun M => ∑ g, ∑ h, M g h • E g h
      map_add' := fun M N => by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hFapp : ∀ M, F M = ∑ g, ∑ h, M g h • E g h := fun _ => rfl
  have hFdiag : ∀ v, F (diagonal v) = ∑ g, v g • p g := fun v => by
    rw [hFapp]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_eq_single g (fun h _ hgh => by rw [diagonal_apply_ne _ hgh.symm, zero_smul])
      (fun h => absurd (Finset.mem_univ g) h), diagonal_apply_eq, hdiag]
  have hF1 : F 1 = 1 := by rw [← diagonal_one, hFdiag, ← hsum]; simp only [one_smul]
  have hFmul : ∀ M N, F (M * N) = F M * F N := fun M N => by
    have hrow : ∀ g h, E g h * F N = ∑ l, N h l • E g l := fun g h => by
      rw [hFapp, Finset.mul_sum, Finset.sum_eq_single h]
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [mul_smul_comm, hmul, if_pos rfl]
      · intro k _ hk
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun l _ => by rw [mul_smul_comm, hmul, if_neg hk.symm, smul_zero]
      · exact fun hh => absurd (Finset.mem_univ h) hh
    rw [hFapp, hFapp M]
    simp only [Finset.sum_mul, smul_mul_assoc, hrow, Finset.smul_sum, smul_smul, Matrix.mul_apply,
      Finset.sum_smul]
    exact Finset.sum_congr rfl fun g _ => Finset.sum_comm
  have hFstar : ∀ M, F (star M) = star (F M) := fun M => by
    rw [hFapp, hFapp, Finset.sum_comm]
    simp only [star_sum, star_smul, hstar, Matrix.star_apply]
  let ι : Matrix (Fin 5) (Fin 5) ℂ →⋆ₐ[ℂ] 𝔄 :=
    { AlgHom.ofLinearMap F hF1 hFmul with map_star' := hFstar }
  have hι : ∀ M, ι M = F M := fun _ => rfl
  have hEmem : ∀ g h, E g h ∈ L.alg i (i + 3) := fun g h =>
    (L.alg i (i + 3)).smul_mem (mul_mem (mul_mem (L.alg_mono _ _ _ _ le_rfl (by omega) (hp g).1)
      (L.alg_mono _ _ _ _ (by omega) le_rfl (L.e_mem (i + 2) (by omega))))
      (L.alg_mono _ _ _ _ le_rfl (by omega) (hp h).1)) _
  refine ⟨ι, fun x => ⟨fun hx => ?_, ?_⟩, fun x => ⟨fun hx => ?_, ?_⟩, ?_, fun M => ?_⟩
  · have key : ∀ g h, ∃ c : ℂ, p g * x * p h = c • E g h := fun g h => by
      obtain ⟨c, hc⟩ := hsand (p g * x * p h) (mul_mem (mul_mem
        (L.alg_mono _ _ _ _ le_rfl (by omega) (hp g).1) hx)
        (L.alg_mono _ _ _ _ le_rfl (by omega) (hp h).1))
      refine ⟨5 * c, ?_⟩
      calc p g * x * p h = E g g * x * E h h := by rw [hdiag, hdiag]
        _ = (5 : ℂ) • (5 : ℂ) • (p g * (e * (p g * x * p h) * e) * p h) := by
          simp only [hE, smul_mul_assoc, mul_smul_comm, mul_assoc]
        _ = (5 * c) • E g h := by
          rw [hc, mul_smul_comm, smul_mul_assoc]
          simp only [hE, smul_smul]
          congr 1
          ring
    choose c hc using key
    refine ⟨of c, ?_⟩
    rw [hι, hFapp]
    simp only [Matrix.of_apply, ← hc]
    simp only [← Finset.mul_sum, hsum, mul_one, ← Finset.sum_mul, one_mul]
  · rintro ⟨M, rfl⟩
    rw [hι, hFapp]
    exact sum_mem fun g _ => sum_mem fun h _ => (L.alg i (i + 3)).smul_mem (hEmem g h) _
  · obtain ⟨v, rfl⟩ := hspan x hx
    exact ⟨v, (hι _).trans (hFdiag v)⟩
  · rintro ⟨v, rfl⟩
    rw [hι, hFdiag]
    exact sum_mem fun g _ => (L.alg i (i + 2)).smul_mem (hp g).1 _
  · rw [hι, hFapp]
    simp only [Matrix.of_apply, hE, smul_smul]
    rw [show (5 : ℂ)⁻¹ * 5 = 1 by norm_num]
    simp only [one_smul, ← Finset.mul_sum, hsum, mul_one, ← Finset.sum_mul, one_mul]
  · have htr : ∀ g h, L.tr (E g h) = if g = h then (5 : ℂ)⁻¹ else 0 := fun g h => by
      rcases eq_or_ne g h with rfl | hgh
      · rw [if_pos rfl, hdiag, (hatom g).1]
      · rw [if_neg hgh]
        simp only [hE, map_smul]
        rw [L.tr_mul_comm, ← mul_assoc, horth h g hgh.symm, zero_mul, map_zero, smul_zero]
    rw [hι, hFapp, Matrix.trace, Finset.mul_sum]
    simp only [map_sum, map_smul, htr, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Matrix.diag_apply]
    exact Finset.sum_congr rfl fun g _ => mul_comm _ _

/-- The unit is a combination of sandwiches of `e (i + 2)`. -/
theorem one_mem_span_of_matrixUnits (hd : L.modulus ^ 2 = 5) {i : ℕ}
    (h1 : L.alg i (i + 1) = ⊥)
    (hcomm : ∀ x ∈ L.alg i (i + 2), ∀ y ∈ L.alg i (i + 2), x * y = y * x)
    (hdim : finrank ℂ (L.alg i (i + 2)) = 5) :
    (1 : 𝔄) ∈ Submodule.span ℂ
      {a | ∃ x ∈ L.alg i (i + 2 + 1), ∃ y ∈ L.alg i (i + 2 + 1), a = x * L.e (i + 2) * y} := by
  have := L.alg_finite i (i + 2)
  obtain ⟨p, hp, -, hsum, -⟩ := exists_atoms L (L.alg i (i + 2)) hcomm hdim
  rw [← hsum]
  refine sum_mem fun g _ => ?_
  rw [← (tr_atom_and_mul_e_mul hd h1 hp hsum g).2]
  have hm : p g ∈ L.alg i (i + 2 + 1) := L.alg_mono _ _ _ _ le_rfl (by omega) (hp g).1
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hm, _, hm, rfl⟩)

end SmallIndexSubfactors
