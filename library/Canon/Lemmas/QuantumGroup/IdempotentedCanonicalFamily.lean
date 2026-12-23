/-
Almost orthonormal generating families inside the canonical basis of the idempotented quantum
group.
-/
import Canon.Lemmas.QuantumGroup.IdempotentedBarIntegral
import Canon.Lemmas.QuantumGroup.IdempotentedLeadingTerm
import Canon.Lemmas.QuantumGroup.LusztigCanonicalBasis.Existence
import Canon.Lemmas.QuantumGroup.LusztigCanonicalBasis.Uniqueness
import Canon.Lemmas.QuantumGroup.Positivity.Basis.Norm
import Canon.Lemmas.KLR.Gamma.Defs
import Canon.QuantumGroup.IdempotentedCanonical

/-!
# Generating families inside the canonical basis of `U̇`

A generating family of the integral form consisting of elements of the canonical basis that is
almost orthonormal is the whole canonical basis: by almost orthonormality every element of the
basis is plus or minus a member, and the leading terms exclude the sign.

* `QuantumGroup.AUdot.add_ne_zero_of_mem_canonicalBasis`: no two elements of the canonical
  basis are opposite.
* `QuantumGroup.AUdot.exists_eq_of_mem_canonicalBasis`: the family exhausts the basis.
-/

open scoped RatFunc TensorProduct
open Crystal (regularAtZero evalZero)

namespace QuantumGroup.AUdot

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- No two elements of the canonical basis of `U̇` are opposite. -/
theorem add_ne_zero_of_mem_canonicalBasis {lam mu : X} {β γ : Hom C α h lam mu}
    (hβ : β ∈ canonicalBasis C α h lam mu) (hγ : γ ∈ canonicalBasis C α h lam mu) :
    β + γ ≠ 0 := by
  classical
  intro h0
  obtain ⟨hα, -, -, n, n', x, y, -, hy, hbx, hby, hβ'⟩ := hβ
  obtain ⟨-, -, -, m, m', u, v, -, hv, hbu, hbv, hγ'⟩ := hγ
  have key : β.1.1 + γ.1.1 = 0 := congrArg (fun z : Hom C α h lam mu => z.1.1) h0
  have t1 := Udot.TensorRep.toTensor_sub_tmul_mem_lowSpan C α h hα lam hy hβ'
  have t2 := Udot.TensorRep.toTensor_sub_tmul_mem_lowSpan C α h hα lam hv hγ'
  have hmono : ∀ {a b : ℕ}, a ≤ b →
      Udot.TensorRep.lowSpan C a ≤ Udot.TensorRep.lowSpan C b := fun hab => by
    refine Submodule.span_mono ?_
    rintro _ ⟨a', w, hw, rfl⟩
    exact ⟨a', w, hw.trans_le hab, rfl⟩
  have hlong : ∀ {a b : ℕ} {p q r s : FreeAlgebra (RatFunc ℚ) I}, b < a →
      q ∈ Submodule.span (RatFunc ℚ) {t | ∃ w : List I, w.length = a ∧ t = LusztigFree.word w} →
      s ∈ Submodule.span (RatFunc ℚ) {t | ∃ w : List I, w.length = b ∧ t = LusztigFree.word w} →
      LusztigAlgebraB.mk C p ∈ LusztigAlgebraB.canonicalBasis C →
      LusztigAlgebraB.mk C q ∈ LusztigAlgebraB.canonicalBasis C →
      LusztigAlgebraB.mk C p ⊗ₜ[RatFunc ℚ] LusztigAlgebraB.mk C q +
        LusztigAlgebraB.mk C r ⊗ₜ[RatFunc ℚ] LusztigAlgebraB.mk C s ∉
        Udot.TensorRep.lowSpan C a := by
    intro a b p q r s hab hq hs hp hq' hmem
    have hlow : LusztigAlgebraB.mk C r ⊗ₜ[RatFunc ℚ] LusztigAlgebraB.mk C s ∈
        Udot.TensorRep.lowSpan C a :=
      Udot.TensorRep.tmul_mk_mem_lowSpan C _ (by
        refine Submodule.span_mono ?_ hs
        rintro _ ⟨w, hw, rfl⟩
        exact ⟨w, hw.trans_lt hab, rfl⟩)
    have h1 := Udot.TensorRep.tensorForm_eq_zero_of_mem_lowSpan C (LusztigAlgebraB.mk C p) hq
      (sub_mem hmem hlow)
    rw [add_sub_cancel_right, Udot.TensorRep.tensorForm_tmul] at h1
    exact (mul_eq_zero.1 h1).elim (LusztigAlgebraB.form_self_ne_zero_of_mem_canonicalBasis C hp)
      (LusztigAlgebraB.form_self_ne_zero_of_mem_canonicalBasis C hq')
  have hsum : LusztigAlgebraB.mk C x ⊗ₜ[RatFunc ℚ] LusztigAlgebraB.mk C y +
      LusztigAlgebraB.mk C u ⊗ₜ[RatFunc ℚ] LusztigAlgebraB.mk C v ∈
      Udot.TensorRep.lowSpan C (max n' m') := by
    have h1 := neg_mem (add_mem (hmono (le_max_left n' m') t1) (hmono (le_max_right n' m') t2))
    rw [sub_add_sub_comm, ← map_add, key, map_zero, zero_sub, neg_neg] at h1
    exact h1
  rcases lt_trichotomy n' m' with hlt | rfl | hlt
  · rw [max_eq_right hlt.le, add_comm] at hsum
    exact hlong hlt hv hy hbu hbv hsum
  · rw [max_self] at hsum
    have h1 := Udot.TensorRep.tensorForm_eq_zero_of_mem_lowSpan C (LusztigAlgebraB.mk C x) hy hsum
    rw [map_add, Udot.TensorRep.tensorForm_tmul, Udot.TensorRep.tensorForm_tmul] at h1
    have hval : ∀ {b b' : LusztigAlgebraB C}, b ∈ LusztigAlgebraB.canonicalBasis C →
        b' ∈ LusztigAlgebraB.canonicalBasis C → LusztigAlgebraB.form C b b' ∈ regularAtZero ∧
          (evalZero (LusztigAlgebraB.form C b b') = if b = b' then 1 else 0) := fun hb hb' =>
      (LusztigAlgebraB.isCanonicalBasisUpToSign_canonicalBasis C).2.2.2.mem_regularAtZero_and_evalZero
        hb hb'
    obtain ⟨rx, ex⟩ := hval hbx hbx
    obtain ⟨ry, ey⟩ := hval hby hby
    obtain ⟨rxu, exu⟩ := hval hbx hbu
    obtain ⟨ryv, eyv⟩ := hval hby hbv
    have h2 := congrArg evalZero h1
    rw [Crystal.evalZero_add (mul_mem rx ry) (mul_mem rxu ryv), Crystal.evalZero_mul rx ry,
      Crystal.evalZero_mul rxu ryv, ex, ey, exu, eyv, Crystal.evalZero_zero] at h2
    revert h2
    simp only [if_true]
    split_ifs <;> norm_num
  · rw [max_eq_left hlt.le] at hsum
    exact hlong hlt hy hv hbx hby hsum

/-- An almost orthonormal family of elements of the canonical basis that generates the integral
form is the whole canonical basis. -/
theorem exists_eq_of_mem_canonicalBasis {lam mu : X} {ι : Type*} {v : ι → Hom C α h lam mu}
    (hv : ∀ i, v i ∈ canonicalBasis C α h lam mu)
    (hspan : Submodule.span (LaurentPolynomial ℤ) (Set.range v) = ⊤)
    {G : ι → ι → PowerSeries ℚ}
    (hG : ∀ i j, algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
      (Udot.form C α h lam mu (v i).1 (v j).1) = HahnSeries.ofPowerSeries ℤ ℚ (G i j))
    (hoff : ∀ i j, i ≠ j → PowerSeries.constantCoeff (G i j) = 0)
    (hdiag : ∀ i, PowerSeries.constantCoeff (G i i) = 1)
    {β : Hom C α h lam mu} (hβ : β ∈ canonicalBasis C α h lam mu) : ∃ i, β = v i := by
  classical
  have hmem : β ∈ Submodule.span (LaurentPolynomial ℤ) (Set.range v) :=
    hspan ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hmem
  let ev := UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate
  let x : ι →₀ RatFunc ℚ := c.mapRange ev (map_zero ev)
  let w : ι → Udot.Hom C α h lam mu := fun i => (v i).1
  let incl : Hom C α h lam mu →+ Udot.Hom C α h lam mu :=
    { toFun := fun z => z.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let L := Finsupp.linearCombination (RatFunc ℚ) w
  have hx : incl β = L x := by
    rw [← hc, Finsupp.linearCombination_apply, map_finsuppSum]
    exact (Finsupp.sum_mapRange_index (h := fun i a => a • w i)
      fun i => zero_smul (RatFunc ℚ) (w i)).symm
  let pf : ι → ι → LaurentSeries ℚ := fun i j => HahnSeries.ofPowerSeries ℤ ℚ (G i j)
  have hpair : ∀ y z : ι →₀ RatFunc ℚ, PositivityRoute.bilinExtend pf y z =
      algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (Udot.form C α h lam mu (L y) (L z)) := by
    intro y z
    induction y using Finsupp.induction_linear with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | single i a =>
      induction z using Finsupp.induction_linear with
      | zero => simp only [map_zero]
      | add a b ha hb => simp only [map_add, ha, hb]
      | single j b =>
        simp only [L, PositivityRoute.bilinExtend_single, Finsupp.linearCombination_single,
          map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def]
        show _ = _ * (_ * algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
          (Udot.form C α h lam mu (v i).1 (v j).1))
        simp only [pf, ← hG i j, Algebra.algebraMap_self, RingHom.id_apply]
        ring
  have hinj : ∀ y : ι →₀ RatFunc ℚ, L y = 0 → y = 0 := fun y hy =>
    PositivityRoute.eq_zero_of_bilinExtend_self hoff (fun i => (hdiag i).ge)
      (by rw [hpair, hy, map_zero, map_zero])
  have hbar : ∀ i, ratFuncBar (x i) = x i := by
    have h1 : L (x.mapRange ratFuncBar (map_zero ratFuncBar)) = incl β := by
      refine Eq.trans ?_ hβ.2.1
      show _ = Udot.bar C α h lam mu (incl β)
      rw [hx, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
        map_finsuppSum, Finsupp.sum_mapRange_index (h := fun i a => a • w i)
        (fun i => zero_smul (RatFunc ℚ) (w i))]
      refine Finsupp.sum_congr fun i _ => ?_
      rw [LinearMap.map_smulₛₗ]
      exact congrArg (ratFuncBar (x i) • ·) (hv i).2.1.symm
    have h2 := hinj (x.mapRange ratFuncBar (map_zero ratFuncBar) - x)
      (by rw [map_sub, h1, hx, sub_self])
    intro i
    have h3 := congrArg (fun f : ι →₀ RatFunc ℚ => f i) h2
    simpa [sub_eq_zero] using h3
  have hint : ∀ i, x i ∈ laurentSubalgebra ℤ ℚ := by
    intro i
    simp only [x, Finsupp.mapRange_apply]
    induction c i using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | C_mul_T n a =>
      rw [map_mul]
      refine mul_mem ?_ ?_
      · simp [ev, UdotOver.laurentEval, intCast_mem]
      · have h1 := (KLRAlgebra.laurentEquiv (LaurentPolynomial.T n)).2
        rw [KLRAlgebra.coe_laurentEquiv_T] at h1
        simpa [ev, UdotOver.laurentEval, Udot.indeterminate] using h1
  obtain ⟨p, hp⟩ := hβ.2.2.1
  obtain ⟨hn, hn1⟩ := mem_regularAtZero_and_evalZero_of_expansion True (p := p)
    (a := Udot.form C α h lam mu β.1 β.1) (by simpa using hp)
  obtain ⟨i, hi | hi⟩ := PositivityRoute.exists_eq_single_of_norm_one hoff
    (fun i => (hdiag i).ge) hint hbar hn (by simpa using hn1) (by rw [hpair, ← hx]; rfl)
  · refine ⟨i, Subtype.ext ?_⟩
    show incl β = w i
    rw [hx, hi, Finsupp.linearCombination_single, one_smul]
  · refine absurd (Subtype.ext ?_) (add_ne_zero_of_mem_canonicalBasis C α h hβ (hv i))
    show incl β + w i = 0
    rw [hx, hi, Finsupp.linearCombination_single, neg_one_smul, neg_add_cancel]

end QuantumGroup.AUdot
