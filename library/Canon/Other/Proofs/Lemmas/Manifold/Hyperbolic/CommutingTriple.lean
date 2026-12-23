import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CommutingPair
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEightRigidity
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.TorusKnotComplement
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Three commuting elements in a uniformizing group

Two independent commuting elements are parabolic with one fixed point, so three of them would be
translations of the horosphere independent over the integers, which cannot be discrete.

## Main results

* `Canon.IsUniformizingGroup.not_independent_commuting_triple`
* `Canon.not_isHyperbolicThreeManifold_of_loops`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3

namespace UpperHalfSpace3

/-- A matrix that commutes up to sign with the translation by one is a translation up to sign. -/
theorem exists_eq_translationMatrix_of_commute {B : SL(2, ℂ)}
    (h : Commute (toIsometryEquiv B) (toIsometryEquiv (translationMatrix 1))) :
    ∃ w : ℂ, toIsometryEquiv B = toIsometryEquiv (translationMatrix w) := by
  have hT : (translationMatrix 1) 0 0 + (translationMatrix 1) 1 1 ≠ 0 := by
    simp [translationMatrix_coe]
  have hc := mul_comm_of_trace_ne_zero hT (mul_eq_or_eq_neg_of_commute h)
  have e00 := congrArg (fun M : SL(2, ℂ) => M 0 0) hc
  have e01 := congrArg (fun M : SL(2, ℂ) => M 0 1) hc
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    translationMatrix_coe] at e00 e01
  have hdet := B.det_coe
  rw [Matrix.det_fin_two] at hdet
  have h11 : B 1 1 = B 0 0 := by linear_combination -e01
  rw [h11, e00, mul_zero, sub_zero] at hdet
  rcases mul_self_eq_one_iff.1 hdet with hu | hu
  · refine ⟨B 0 1, congrArg toIsometryEquiv ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [translationMatrix_coe, h11, e00, hu]
  · refine ⟨-B 0 1, (toIsometryEquiv_neg B).symm.trans (congrArg toIsometryEquiv ?_)⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [translationMatrix_coe, h11, e00, hu]

/-- Translation by an integer combination of two vectors is the product of the powers. -/
theorem toIsometryEquiv_translationMatrix_add (v w : ℂ) (m n : ℤ) :
    toIsometryEquiv (translationMatrix (m * v + n * w)) =
      toIsometryEquiv (translationMatrix v) ^ m * toIsometryEquiv (translationMatrix w) ^ n := by
  let T : Multiplicative ℂ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :=
    MonoidHom.mk' (fun v => toIsometryEquiv (translationMatrix v.toAdd)) fun a b =>
      (congrArg toIsometryEquiv (translationMatrix_add _ _)).trans (map_mul _ _ _)
  have := map_mul T (Multiplicative.ofAdd v ^ m) (Multiplicative.ofAdd w ^ n)
  rw [map_zpow, map_zpow] at this
  simpa [T] using this

end UpperHalfSpace3

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {X : Type*} [TopologicalSpace X]

/-- No element of a uniformizing group commutes with two others so that the three are
independent. -/
theorem IsUniformizingGroup.not_independent_commuting_triple (h : IsUniformizingGroup Γ X)
    {a b c : Γ} (hab : Commute a b) (hac : Commute a c)
    (hind : ∀ i j k : ℤ, a ^ i * b ^ j * c ^ k = 1 → i = 0 ∧ j = 0 ∧ k = 0) : False := by
  have hind' : ∀ i j k : ℤ, (a : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) ^ i * b.1 ^ j * c.1 ^ k = 1 →
      i = 0 ∧ j = 0 ∧ k = 0 := fun i j k he => hind i j k (Subtype.ext (by simpa using he))
  obtain ⟨A, hA⟩ := exists_sq_eq_toIsometryEquiv a.1
  obtain ⟨B, hB⟩ := exists_sq_eq_toIsometryEquiv b.1
  obtain ⟨C, hC⟩ := exists_sq_eq_toIsometryEquiv c.1
  have hAB : Commute (toIsometryEquiv A) (toIsometryEquiv B) :=
    hA ▸ hB ▸ (hab.map Γ.subtype).pow_pow 2 2
  have hAC : Commute (toIsometryEquiv A) (toIsometryEquiv C) :=
    hA ▸ hC ▸ (hac.map Γ.subtype).pow_pow 2 2
  have hAΓ : toIsometryEquiv A ∈ Γ := hA ▸ Γ.pow_mem a.2 2
  have hBΓ : toIsometryEquiv B ∈ Γ := hB ▸ Γ.pow_mem b.2 2
  have htr : (A 0 0 + A 1 1) ^ 2 = 4 :=
    h.trace_sq_eq_four_of_commute hAΓ hBΓ hAB fun m n he => by
      have := hind' (2 * m) (-(2 * n)) 0 (by
        rw [zpow_neg, zpow_mul, zpow_mul, zpow_zero, mul_one, zpow_two, zpow_two, ← sq, ← sq,
          hA, hB, he, mul_inv_cancel])
      omega
  have hA1 : toIsometryEquiv A ≠ 1 := fun h1 => by
    have := hind' 2 0 0 (by rw [zpow_two, ← sq, hA, h1]; simp)
    omega
  -- conjugate `A` to the translation by one
  obtain ⟨g, hg⟩ : ∃ g : SL(2, ℂ),
      toIsometryEquiv (g * A * g⁻¹) = toIsometryEquiv (translationMatrix 1) := by
    rcases mul_self_eq_mul_self_iff.1 (show (A 0 0 + A 1 1) * (A 0 0 + A 1 1) = 2 * 2 by
      linear_combination htr) with h2 | h2
    · obtain ⟨g, hg⟩ := exists_conj_eq_translationMatrix h2
        fun h1 => hA1 (by rw [h1, map_one])
      exact ⟨g, by rw [hg]⟩
    · obtain ⟨g, hg⟩ := exists_conj_eq_translationMatrix (A := -A)
        (by simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]; linear_combination -h2)
        fun h1 => hA1 (by rw [← toIsometryEquiv_neg, h1, map_one])
      exact ⟨g, by rw [← hg, map_mul, map_mul, map_mul, map_mul, toIsometryEquiv_neg]⟩
  set G := toIsometryEquiv g with hG
  have hconj : ∀ D : SL(2, ℂ), toIsometryEquiv (g * D * g⁻¹) = MulAut.conj G (toIsometryEquiv D) :=
    fun D => by simp [map_mul, map_inv, hG]
  obtain ⟨v, hv⟩ := exists_eq_translationMatrix_of_commute (B := g * B * g⁻¹) <| by
    rw [← hg, hconj, hconj]
    exact hAB.symm.map (MulAut.conj G).toMonoidHom
  obtain ⟨w, hw⟩ := exists_eq_translationMatrix_of_commute (B := g * C * g⁻¹) <| by
    rw [← hg, hconj, hconj]
    exact hAC.symm.map (MulAut.conj G).toMonoidHom
  rw [hconj] at hg hv hw
  -- the translations in the group
  let e : ℤ × ℤ × ℤ → Γ := fun t => (a ^ 2) ^ t.1 * (b ^ 2) ^ t.2.1 * (c ^ 2) ^ t.2.2
  have he : ∀ t, MulAut.conj G (e t).1 =
      toIsometryEquiv (translationMatrix (t.1 + t.2.1 * v + t.2.2 * w)) := fun t => by
    simp only [e, Subgroup.coe_mul, Subgroup.coe_zpow, Subgroup.coe_pow, map_mul, map_zpow, hA,
      hB, hC, hg, hv, hw]
    rw [show (t.1 : ℂ) + t.2.1 * v + t.2.2 * w =
        (1 : ℤ) * ((t.1 : ℂ) * 1 + t.2.1 * v) + t.2.2 * w by push_cast; ring,
      toIsometryEquiv_translationMatrix_add, zpow_one, toIsometryEquiv_translationMatrix_add]
  have heinj : Function.Injective e := fun s t hst => by
    have hw' : (s.1 : ℂ) + s.2.1 * v + s.2.2 * w = t.1 + t.2.1 * v + t.2.2 * w := by
      have h' := (he s).symm.trans ((congrArg (fun γ : Γ => MulAut.conj G γ.1) hst).trans (he t))
      have := congrArg (fun f : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3 => (f default).base) h'
      simpa [toIsometryEquiv_apply, translationMatrix_smul_base, default] using this
    have h0 : e (s - t) = 1 := Subtype.ext ((MulAut.conj G).injective (by
      rw [he, OneMemClass.coe_one, map_one, ← map_one toIsometryEquiv]
      congr 1
      rw [show ((s - t).1 : ℂ) + (s - t).2.1 * v + (s - t).2.2 * w = 0 by
        simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub]; linear_combination hw']
      ext i j
      fin_cases i <;> fin_cases j <;> simp [translationMatrix_coe]))
    have := hind (2 * (s - t).1) (2 * (s - t).2.1) (2 * (s - t).2.2) (by
      rw [← h0]; simp [e, zpow_mul])
    exact Prod.ext (by simp at this; omega)
      (Prod.ext (by simp at this; omega) (by simp at this; omega))
  -- infinitely many of them move a point by a bounded amount
  obtain ⟨x, hx0, hx⟩ : ∃ x : Fin 3 → ℝ, x ≠ 0 ∧
      (x 0 : ℂ) + x 1 * v + x 2 * w = 0 := by
    let L : (Fin 3 → ℝ) →ₗ[ℝ] ℂ :=
      { toFun := fun x => x 0 + x 1 * v + x 2 * w
        map_add' := fun x y => by simp; ring
        map_smul' := fun r x => by simp; ring }
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := L) (by simp [Complex.finrank_real_complex]))
    exact ⟨x, hx0, hx⟩
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra hh
    push Not at hh
    exact hx0 (funext hh)
  let y : ℕ → Fin 3 → ℤ := fun n j => ⌊n * (x j / x i)⌋
  let t : ℕ → ℤ × ℤ × ℤ := fun n => (y n 0, y n 1, y n 2)
  have htinj : Function.Injective t := fun m n hmn => by
    obtain ⟨h0, h1, h2⟩ : y m 0 = y n 0 ∧ y m 1 = y n 1 ∧ y m 2 = y n 2 := by
      simpa [t] using hmn
    have : y m i = y n i := by fin_cases i <;> assumption
    simpa [y, div_self hi] using this
  set R := 1 + ‖v‖ + ‖w‖ with hR
  have hbound : ∀ n, ‖((t n).1 : ℂ) + (t n).2.1 * v + (t n).2.2 * w‖ ≤ R := fun n => by
    have hf : ∀ r : ℝ, ‖((⌊r⌋ : ℤ) : ℂ) - r‖ ≤ 1 := fun r => by
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_le]
      exact ⟨by linarith [Int.lt_floor_add_one r], by linarith [Int.floor_le r]⟩
    have hz : ((n * (x 0 / x i) : ℝ) : ℂ) + (n * (x 1 / x i) : ℝ) * v +
        (n * (x 2 / x i) : ℝ) * w = 0 := by
      push_cast
      linear_combination ((n : ℂ) / x i) * hx
    have key : ((t n).1 : ℂ) + (t n).2.1 * v + (t n).2.2 * w =
        ((⌊(n * (x 0 / x i) : ℝ)⌋ : ℂ) - (n * (x 0 / x i) : ℝ)) +
        ((⌊(n * (x 1 / x i) : ℝ)⌋ : ℂ) - (n * (x 1 / x i) : ℝ)) * v +
        ((⌊(n * (x 2 / x i) : ℝ)⌋ : ℂ) - (n * (x 2 / x i) : ℝ)) * w := by
      linear_combination hz
    rw [key, hR]
    refine (norm_add₃_le).trans (add_le_add_three (hf _) ?_ ?_) <;>
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hf _)
  have := h.properlyDiscontinuous
  set p := G.symm (default : UpperHalfSpace3) with hp
  have hfin : {γ : Γ | γ • p ∈ Metric.closedBall p (1 + R ^ 2 / 2)}.Finite := by
    refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) (K := {p})
      (L := Metric.closedBall p (1 + R ^ 2 / 2)) isCompact_singleton
      (isCompact_closedBall _ _)).subset fun γ hγ => ?_
    exact ⟨γ • p, ⟨p, rfl, rfl⟩, hγ⟩
  refine (infinite_range_of_injective (heinj.comp htinj)) (hfin.subset ?_)
  rintro _ ⟨n, rfl⟩
  change dist ((e (t n)).1 p) p ≤ 1 + R ^ 2 / 2
  rw [← G.dist_eq, show G p = default from G.apply_symm_apply _,
    show G ((e (t n)).1 p) = (MulAut.conj G (e (t n)).1) default from rfl, he]
  refine ((Real.self_le_sinh_iff.2 dist_nonneg).trans (Real.sinh_lt_cosh _).le).trans ?_
  rw [cosh_dist, sq_dist_toEuclidean, toIsometryEquiv_apply, translationMatrix_smul_base,
    translationMatrix_smul_height]
  have hb := pow_le_pow_left₀ (norm_nonneg _) (hbound n) 2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hb
  simp only [default, Complex.zero_re, Complex.zero_im, zero_add, sub_zero, sub_self,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_one]
  linarith

/-- A space is not hyperbolic when a loop commutes with two others so that the images of the three
in some group are independent. -/
theorem not_isHyperbolicThreeManifold_of_loops {x : X} {H : Type*} [Group H]
    (F : FundamentalGroup X x →* H) {a b c : FundamentalGroup X x} (hab : Commute a b)
    (hac : Commute a c)
    (hind : ∀ i j k : ℤ, F a ^ i * F b ^ j * F c ^ k = 1 → i = 0 ∧ j = 0 ∧ k = 0) :
    ¬IsHyperbolicThreeManifold X := by
  rintro ⟨Γ, hΓ⟩
  obtain ⟨φ⟩ := hΓ.nonempty_homeomorph
  have := hΓ.properlyDiscontinuous
  have := UpperHalfSpace3.simplyConnectedSpace
  have : IsCancelSMul Γ UpperHalfSpace3 :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 hΓ.eq_one_of_smul_eq
  have hq := (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    (G := Γ) (E := UpperHalfSpace3)).homeomorph_comp φ.symm
  obtain ⟨p, hp⟩ := hq.surjective x
  set e₀ : (φ.symm ∘ Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3)) ⁻¹' {x} := ⟨p, hp⟩
  set Φ := hq.fundamentalGroupToMulOpposite e₀
  have hΦ : Function.Injective Φ := hq.fundamentalGroupToMulOpposite_injective e₀
  have hrev : ∀ {s t : FundamentalGroup X x}, Commute s t →
      Commute (Φ s).unop (Φ t).unop := fun {s t} hst => by
    have := congrArg MulOpposite.unop (hst.map Φ).eq
    simpa [Commute, SemiconjBy] using this.symm
  refine hΓ.not_independent_commuting_triple (hrev hac) (hrev hab) fun i k j hh => ?_
  have h1 : b ^ j * c ^ k * a ^ i = 1 := by
    apply hΦ
    apply MulOpposite.unop_injective
    rw [map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_one]
    simpa [mul_assoc] using hh
  have hcomm : Commute (a ^ i) (b ^ j * c ^ k) :=
    (hab.zpow_zpow i j).mul_right (hac.zpow_zpow i k)
  have h2 := congrArg F (hcomm.eq.trans h1)
  rw [← mul_assoc, map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_one] at h2
  obtain ⟨hi, hj, hk⟩ := hind i j k h2
  exact ⟨hi, hk, hj⟩

end Canon

end
