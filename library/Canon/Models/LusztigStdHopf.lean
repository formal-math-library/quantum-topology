import Canon.Models.QuantumSl2.LusztigHopf
import Canon.Models.QuantumSl2.QuasiRMatrixComm
import Mathlib.RingTheory.HopfAlgebra.GroupLike


noncomputable section
open QuantumGroup UqSl2 TensorProduct Finset

namespace LusztigStdHopf

universe u

variable {k : Type u} [Field k] {q : kˣ} (hq : (q : k) ^ 2 ≠ 1)
  (hfac : ∀ n, balancedFactorial q n ≠ 0)

theorem gen_K_eq_pow (i : Fin 1) (n : ℕ) :
    LusztigAt.gen k sl2Cartan sl2Sym q (.K i) n =
      LusztigAt.gen k sl2Cartan sl2Sym q (.K i) 1 ^ n := by
  have : lusztigGen k sl2Cartan sl2Sym (.K i) n = lusztigGen k sl2Cartan sl2Sym (.K i) 1 ^ n :=
    Subtype.ext (by simp [lusztigGen, Uvrat.dividedPower])
  rw [LusztigAt.gen, LusztigAt.gen, this, map_pow]

theorem gen_Kinv_eq_pow (i : Fin 1) (n : ℕ) :
    LusztigAt.gen k sl2Cartan sl2Sym q (.Kinv i) n =
      LusztigAt.gen k sl2Cartan sl2Sym q (.Kinv i) 1 ^ n := by
  have : lusztigGen k sl2Cartan sl2Sym (.Kinv i) n =
      lusztigGen k sl2Cartan sl2Sym (.Kinv i) 1 ^ n :=
    Subtype.ext (by simp [lusztigGen, Uvrat.dividedPower])
  rw [LusztigAt.gen, LusztigAt.gen, this, map_pow]

theorem K_pow_mul_divE (a b : ℕ) :
    (gen .K ^ b * divE q a : U q) = (q : k) ^ (2 * a * b) • (divE q a * gen .K ^ b) := by
  induction b with
  | zero => simp only [pow_zero, mul_zero, one_smul, one_mul, mul_one]
  | succ b ih =>
    rw [pow_succ, mul_assoc, K_mul_divE, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc,
      smul_smul, mul_assoc (divE q a), ← pow_succ, ← pow_add]
    congr 2; ring

theorem Kinv_pow_mul_divF (a b : ℕ) :
    (gen .Kinv ^ b * divF q a : U q) = (q : k) ^ (2 * a * b) • (divF q a * gen .Kinv ^ b) := by
  induction b with
  | zero => simp only [pow_zero, mul_zero, one_smul, one_mul, mul_one]
  | succ b ih =>
    rw [pow_succ, mul_assoc, QuasiRMatrixComm.Kinv_mul_divF, mul_smul_comm, ← mul_assoc, ih,
      smul_mul_assoc, smul_smul, mul_assoc (divF q a), ← pow_succ, ← pow_add]
    congr 2; ring

include hq hfac in
theorem lusztig_K_pow_mul_E (i : Fin 1) (a b : ℕ) :
    LusztigAt.gen k sl2Cartan sl2Sym q (.K i) 1 ^ b * LusztigAt.gen k sl2Cartan sl2Sym q (.E i) a =
      (q : k) ^ (2 * a * b) •
        (LusztigAt.gen k sl2Cartan sl2Sym q (.E i) a *
          LusztigAt.gen k sl2Cartan sl2Sym q (.K i) 1 ^ b) := by
  apply (lusztigEquiv hq hfac).injective
  simp only [map_mul, map_pow, map_smul, lusztigEquiv_gen, lTarget_E]
  simp only [lTarget, pow_one]
  exact K_pow_mul_divE a b

include hq hfac in
theorem lusztig_Kinv_pow_mul_F (i : Fin 1) (a b : ℕ) :
    LusztigAt.gen k sl2Cartan sl2Sym q (.Kinv i) 1 ^ b *
        LusztigAt.gen k sl2Cartan sl2Sym q (.F i) a =
      (q : k) ^ (2 * a * b) • (LusztigAt.gen k sl2Cartan sl2Sym q (.F i) a *
        LusztigAt.gen k sl2Cartan sl2Sym q (.Kinv i) 1 ^ b) := by
  apply (lusztigEquiv hq hfac).injective
  simp only [map_mul, map_pow, map_smul, lusztigEquiv_gen, lTarget_F]
  simp only [lTarget, pow_one]
  exact Kinv_pow_mul_divF a b

theorem inv_pow_mul_sq_pow (m : ℕ) : (q : k)⁻¹ ^ m * (q : k) ^ (2 * m) = (q : k) ^ m := by
  have h0 : (q : k) ≠ 0 := q.ne_zero
  rw [two_mul, pow_add, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ h0), one_mul]

theorem algebra_eq :
    (@Bialgebra.toAlgebra k (LusztigAt k sl2Cartan sl2Sym q) _ _
      (lusztigHopf hq hfac).toBialgebra : Algebra k (LusztigAt k sl2Cartan sl2Sym q)) =
      RingQuot.instAlgebra _ := rfl

theorem counit_gen (g : QuantumGroup.Gen (Fin 1)) (n : ℕ) :
    letI := lusztigHopf hq hfac
    Coalgebra.counit (R := k) (LusztigAt.gen k sl2Cartan sl2Sym q g n) =
      match g with | .E _ => 0 ^ n | .F _ => 0 ^ n | .K _ => 1 | .Kinv _ => 1 := by
  rw [lusztig_counit, LusztigAt.gen, QuantumGroup.counit, RingQuot.liftAlgHom_mkAlgHom_apply]
  change RatFunc.eval (RingHom.id k) (q : k)
    (ratCounit k sl2Cartan sl2Sym (Uvrat.dividedPower k sl2Cartan sl2Sym g n)) = _
  rcases g with i | i | i | i <;> cases n <;>
    simp [Uvrat.dividedPower, balancedFactorial, ratCounit, UqAt.gen]

theorem isGroupLikeElem_K (i : Fin 1) :
    letI := lusztigHopf hq hfac
    IsGroupLikeElem k (LusztigAt.gen k sl2Cartan sl2Sym q (.K i) 1) := by
  let _ := lusztigHopf hq hfac
  obtain rfl := Subsingleton.elim i 0
  refine ⟨by simpa using counit_gen hq hfac (.K 0) 1, ?_⟩
  have := lusztig_comul hq hfac (gen .K)
  rw [lusztigEquiv_symm_gen, comulL_K] at this
  simpa [lusztigEquiv_symm_gen, toLGen] using this

theorem comul_E (i : Fin 1) (r : ℕ) :
    letI := lusztigHopf hq hfac
    Coalgebra.comul (R := k) (LusztigAt.gen k sl2Cartan sl2Sym q (.E i) r) =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal r, (((q ^ sl2Sym i) ^ (p.1 * p.2) : kˣ) : k) •
      ((LusztigAt.gen k sl2Cartan sl2Sym q (.E i) p.1 *
          LusztigAt.gen k sl2Cartan sl2Sym q (.K i) p.2) ⊗ₜ[k]
        LusztigAt.gen k sl2Cartan sl2Sym q (.E i) p.2) := by
  rw [lusztig_comul_E hq hfac i r, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.fst_swap, Prod.snd_swap, lusztig_K_pow_mul_E hq hfac, gen_K_eq_pow i p.2,
    smul_tmul', smul_smul, mul_assoc 2 p.1 p.2, mul_comm p.2 p.1,
    inv_pow_mul_sq_pow]
  simp [sl2Sym, smul_tmul']

theorem comul_F (i : Fin 1) (r : ℕ) :
    letI := lusztigHopf hq hfac
    Coalgebra.comul (R := k) (LusztigAt.gen k sl2Cartan sl2Sym q (.F i) r) =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal r, (((q ^ sl2Sym i) ^ (p.1 * p.2) : kˣ) : k) •
      (LusztigAt.gen k sl2Cartan sl2Sym q (.F i) p.2 ⊗ₜ[k]
        (LusztigAt.gen k sl2Cartan sl2Sym q (.F i) p.1 *
          LusztigAt.gen k sl2Cartan sl2Sym q (.Kinv i) p.2)) := by
  rw [lusztig_comul_F hq hfac i r, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.fst_swap, Prod.snd_swap, lusztig_Kinv_pow_mul_F hq hfac, gen_Kinv_eq_pow i p.2,
    tmul_smul, smul_smul, mul_assoc 2 p.1 p.2, mul_comm p.2 p.1,
    inv_pow_mul_sq_pow]
  simp [sl2Sym]

theorem counit_E (i : Fin 1) (r : ℕ) :
    letI := lusztigHopf hq hfac
    0 < r → Coalgebra.counit (R := k) (LusztigAt.gen k sl2Cartan sl2Sym q (.E i) r) = 0 :=
  fun hr => by simpa [zero_pow hr.ne'] using counit_gen hq hfac (.E i) r

theorem counit_F (i : Fin 1) (r : ℕ) :
    letI := lusztigHopf hq hfac
    0 < r → Coalgebra.counit (R := k) (LusztigAt.gen k sl2Cartan sl2Sym q (.F i) r) = 0 :=
  fun hr => by simpa [zero_pow hr.ne'] using counit_gen hq hfac (.F i) r

theorem tmul_ne_zero {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {x : V} {y : W} (hx : x ≠ 0) (hy : y ≠ 0) : x ⊗ₜ[k] y ≠ 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k V
  let c := Module.Basis.ofVectorSpace k W
  obtain ⟨i, hi⟩ : ∃ i, b.repr x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (b.repr.injective (by ext i; simp [h]))
  obtain ⟨j, hj⟩ : ∃ j, c.repr y j ≠ 0 := by
    by_contra h
    push Not at h
    exact hy (c.repr.injective (by ext j; simp [h]))
  intro h
  have := congrArg (fun t => (b.tensorProduct c).repr t (i, j)) h
  simp only [Module.Basis.tensorProduct_repr_tmul_apply, map_zero, Finsupp.coe_zero,
    Pi.zero_apply, smul_eq_mul] at this
  exact mul_ne_zero hj hi this

include hq hfac in
theorem lusztig_K_mul_Kinv (i : Fin 1) :
    LusztigAt.gen k sl2Cartan sl2Sym q (.K i) 1 * LusztigAt.gen k sl2Cartan sl2Sym q (.Kinv i) 1 =
      1 := by
  apply (lusztigEquiv hq hfac).injective
  simp only [map_mul, map_one, lusztigEquiv_gen, lTarget, pow_one]
  exact K_mul_Kinv

include hq hfac in
theorem lusztig_E_ne_zero (i : Fin 1) : LusztigAt.gen k sl2Cartan sl2Sym q (.E i) 1 ≠ 0 := by
  intro h
  have h1 := congrArg (lusztigEquiv hq hfac) h
  rw [lusztigEquiv_gen, lTarget_E, map_zero] at h1
  have hn : qFact q 1 ≠ 0 := by rw [← balancedFactorial_eq_qFact]; exact hfac 1
  exact divE_ne_zero hq hn h1

include hq hfac in
theorem lusztig_E_mul_K_ne_zero (i : Fin 1) :
    LusztigAt.gen k sl2Cartan sl2Sym q (.E i) 1 * LusztigAt.gen k sl2Cartan sl2Sym q (.K i) 1 ≠
      0 := by
  intro h
  apply lusztig_E_ne_zero hq hfac i
  calc LusztigAt.gen k sl2Cartan sl2Sym q (.E i) 1
      = LusztigAt.gen k sl2Cartan sl2Sym q (.E i) 1 * LusztigAt.gen k sl2Cartan sl2Sym q (.K i) 1 *
          LusztigAt.gen k sl2Cartan sl2Sym q (.Kinv i) 1 := by
        rw [mul_assoc, lusztig_K_mul_Kinv hq hfac, mul_one]
    _ = 0 := by rw [h, zero_mul]

theorem comul_E_ne (i : Fin 1) :
    letI := lusztigHopf hq hfac
    Coalgebra.comul (R := k) (LusztigAt.gen k sl2Cartan sl2Sym q (.E i) 1) ≠
      LusztigAt.gen k sl2Cartan sl2Sym q (.E i) 1 ⊗ₜ[k] 1 := by
  let _ := lusztigHopf hq hfac
  intro h
  have h1 := Coalgebra.rTensor_counit_comul (R := k)
    (LusztigAt.gen k sl2Cartan sl2Sym q (.E i) 1)
  rw [h, LinearMap.rTensor_tmul, counit_E hq hfac i 1 one_pos, zero_tmul] at h1
  have h2 := congrArg (TensorProduct.lid k (LusztigAt k sl2Cartan sl2Sym q)) h1
  rw [map_zero, TensorProduct.lid_tmul, one_smul] at h2
  exact lusztig_E_ne_zero hq hfac i h2.symm

theorem comul_E_two_ne_undeformed (hq1 : (q : k) ≠ 1) (i : Fin 1) :
    letI := lusztigHopf hq hfac
    Coalgebra.comul (R := k) (LusztigAt.gen k sl2Cartan sl2Sym q (.E i) 2) ≠
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal 2,
        (LusztigAt.gen k sl2Cartan sl2Sym q (.E i) p.1 *
          LusztigAt.gen k sl2Cartan sl2Sym q (.K i) p.2) ⊗ₜ[k]
          LusztigAt.gen k sl2Cartan sl2Sym q (.E i) p.2 := by
  intro h
  rw [comul_E hq hfac i 2] at h
  simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    zero_add, mul_zero, zero_mul, pow_zero, Units.val_one, one_smul, mul_one] at h
  have hc : (((q ^ sl2Sym i) ^ 1 : kˣ) : k) = q := by simp [sl2Sym]
  have h3 := add_right_cancel (add_left_cancel h)
  rw [hc] at h3
  have hX : ((q : k) - 1) • (LusztigAt.gen k sl2Cartan sl2Sym q (.E i) 1 *
      LusztigAt.gen k sl2Cartan sl2Sym q (.K i) 1) ≠ 0 := by
    intro h0
    apply lusztig_E_mul_K_ne_zero hq hfac i
    have := congrArg (fun x : LusztigAt k sl2Cartan sl2Sym q => ((q : k) - 1)⁻¹ • x) h0
    simpa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hq1)] using this
  exact tmul_ne_zero (k := k) hX (lusztig_E_ne_zero hq hfac i)
    (by rw [sub_smul, one_smul, sub_tmul, ← smul_tmul', h3, sub_self])

theorem antipode_K (i : Fin 1) :
    letI := lusztigHopf hq hfac
    HopfAlgebra.antipode k (LusztigAt.gen k sl2Cartan sl2Sym q (.K i) 1) =
      LusztigAt.gen k sl2Cartan sl2Sym q (.Kinv i) 1 :=
  letI := lusztigHopf hq hfac
  left_inv_eq_right_inv (isGroupLikeElem_K hq hfac i).antipode_mul_cancel
    (lusztig_K_mul_Kinv hq hfac i)

theorem gen_zero (g : QuantumGroup.Gen (Fin 1)) :
    LusztigAt.gen k sl2Cartan sl2Sym q g 0 = 1 := by
  have : lusztigGen k sl2Cartan sl2Sym g 0 = 1 := Subtype.ext <| by
    rcases g with i | i | i | i <;>
      simp [lusztigGen, Uvrat.dividedPower, balancedFactorial]
  rw [LusztigAt.gen, this, map_one]

theorem comul_E_one (i : Fin 1) :
    letI := lusztigHopf hq hfac
    Coalgebra.comul (R := k) (LusztigAt.gen k sl2Cartan sl2Sym q (.E i) 1) =
      LusztigAt.gen k sl2Cartan sl2Sym q (.E i) 1 ⊗ₜ[k] 1 +
        LusztigAt.gen k sl2Cartan sl2Sym q (.K i) 1 ⊗ₜ[k]
          LusztigAt.gen k sl2Cartan sl2Sym q (.E i) 1 := by
  rw [lusztig_comul_E hq hfac i 1]
  simp [Finset.Nat.antidiagonal_succ, gen_zero]

theorem antipode_E (i : Fin 1) :
    letI := lusztigHopf hq hfac
    HopfAlgebra.antipode k (LusztigAt.gen k sl2Cartan sl2Sym q (.E i) 1) =
      -(LusztigAt.gen k sl2Cartan sl2Sym q (.Kinv i) 1 *
        LusztigAt.gen k sl2Cartan sl2Sym q (.E i) 1) := by
  let _ := lusztigHopf hq hfac
  have h := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := k)
    (LusztigAt.gen k sl2Cartan sl2Sym q (.E i) 1)
  rw [comul_E_one hq hfac i, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, map_add,
    LinearMap.mul'_apply, LinearMap.mul'_apply, mul_one, antipode_K hq hfac i,
    counit_E hq hfac i 1 one_pos, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

include hq hfac in
theorem lusztig_Kinv_mul_E_ne (i : Fin 1) :
    LusztigAt.gen k sl2Cartan sl2Sym q (.Kinv i) 1 * LusztigAt.gen k sl2Cartan sl2Sym q (.E i) 1 ≠
      LusztigAt.gen k sl2Cartan sl2Sym q (.E i) 1 *
        LusztigAt.gen k sl2Cartan sl2Sym q (.Kinv i) 1 := by
  intro h
  have h1 := congrArg (LusztigAt.gen k sl2Cartan sl2Sym q (.K i) 1 * ·) h
  have hKE := lusztig_K_pow_mul_E hq hfac i 1 1
  simp only [pow_one, mul_one] at hKE h1
  rw [← mul_assoc, lusztig_K_mul_Kinv hq hfac i, one_mul, ← mul_assoc, hKE, smul_mul_assoc,
    mul_assoc, lusztig_K_mul_Kinv hq hfac i, mul_one] at h1
  have h2 : ((q : k) ^ 2 - 1) • LusztigAt.gen k sl2Cartan sl2Sym q (.E i) 1 = 0 := by
    rw [sub_smul, one_smul, ← h1, sub_self]
  apply lusztig_E_ne_zero hq hfac i
  rw [← one_smul k (LusztigAt.gen k sl2Cartan sl2Sym q (.E i) 1),
    ← inv_mul_cancel₀ (sub_ne_zero.2 hq), ← smul_smul, h2, smul_zero]

theorem antipode_E_ne (i : Fin 1) :
    letI := lusztigHopf hq hfac
    HopfAlgebra.antipode k (LusztigAt.gen k sl2Cartan sl2Sym q (.E i) 1) ≠
      -(LusztigAt.gen k sl2Cartan sl2Sym q (.E i) 1 *
        LusztigAt.gen k sl2Cartan sl2Sym q (.Kinv i) 1) := by
  let _ := lusztigHopf hq hfac
  rw [antipode_E hq hfac i, Ne, neg_inj]
  exact lusztig_Kinv_mul_E_ne hq hfac i

include hq hfac in
theorem lusztig_K_ne_Kinv (i : Fin 1) :
    LusztigAt.gen k sl2Cartan sl2Sym q (.K i) 1 ≠
      LusztigAt.gen k sl2Cartan sl2Sym q (.Kinv i) 1 := by
  intro h
  have h1 := congrArg (lusztigEquiv hq hfac) h
  simp only [lusztigEquiv_gen, lTarget, pow_one] at h1
  have e1 : pbwBasis hq (0, 1, 0) = gen .K := by simp [pbwBasis_apply, pbw, Kunit]
  have e2 : pbwBasis hq (0, -1, 0) = gen .Kinv := by simp [pbwBasis_apply, pbw, Kunit]
  have h2 := congrArg (fun σ : ℕ × ℤ × ℕ => σ.2.1)
    ((pbwBasis hq).injective (e1.trans (h1.trans e2.symm)))
  simp only at h2
  omega

abbrev sawinHopf : HopfAlgebra k (LusztigAt k sl2Cartan sl2Sym q) :=
  HopfTransport.transportHopfAlgebra (lusztigEquiv hq hfac).symm

theorem sawin_comul_E (i : Fin 1) :
    letI := sawinHopf hq hfac
    Coalgebra.comul (R := k) (LusztigAt.gen k sl2Cartan sl2Sym q (.E i) 1) =
      LusztigAt.gen k sl2Cartan sl2Sym q (.E i) 1 ⊗ₜ[k]
          LusztigAt.gen k sl2Cartan sl2Sym q (.K i) 1 +
        1 ⊗ₜ[k] LusztigAt.gen k sl2Cartan sl2Sym q (.E i) 1 := by
  obtain rfl := Subsingleton.elim i 0
  have hE : LusztigAt.gen k sl2Cartan sl2Sym q (.E 0) 1 = (lusztigEquiv hq hfac).symm (gen .E) :=
    (lusztigEquiv_symm_gen hq hfac .E).symm
  rw [hE, HopfTransport.transport_comul_apply, comul_gen]
  simp [comulGen, lusztigEquiv_symm_gen, toLGen]

theorem sawin_antipode_E (i : Fin 1) :
    letI := sawinHopf hq hfac
    HopfAlgebra.antipode k (LusztigAt.gen k sl2Cartan sl2Sym q (.E i) 1) =
      -(LusztigAt.gen k sl2Cartan sl2Sym q (.E i) 1 *
        LusztigAt.gen k sl2Cartan sl2Sym q (.Kinv i) 1) := by
  obtain rfl := Subsingleton.elim i 0
  have hE : LusztigAt.gen k sl2Cartan sl2Sym q (.E 0) 1 = (lusztigEquiv hq hfac).symm (gen .E) :=
    (lusztigEquiv_symm_gen hq hfac .E).symm
  rw [hE, HopfTransport.transport_antipode_apply, antipode_gen]
  simp [antipodeGen, lusztigEquiv_symm_gen, toLGen]

theorem sawin_comul_E_ne (i : Fin 1) :
    letI := sawinHopf hq hfac
    Coalgebra.comul (R := k) (LusztigAt.gen k sl2Cartan sl2Sym q (.E i) 1) ≠
      LusztigAt.gen k sl2Cartan sl2Sym q (.E i) 1 ⊗ₜ[k] 1 +
        LusztigAt.gen k sl2Cartan sl2Sym q (.K i) 1 ⊗ₜ[k]
          LusztigAt.gen k sl2Cartan sl2Sym q (.E i) 1 := by
  let _ := sawinHopf hq hfac
  intro h
  rw [sawin_comul_E hq hfac i] at h
  have h1 := congrArg (LinearMap.mul' k (LusztigAt k sl2Cartan sl2Sym q)) h
  simp only [map_add, LinearMap.mul'_apply, mul_one, one_mul, add_comm _
    (LusztigAt.gen k sl2Cartan sl2Sym q (.E i) 1), add_right_inj] at h1
  have hKE := lusztig_K_pow_mul_E hq hfac i 1 1
  simp only [pow_one, mul_one] at hKE
  rw [hKE] at h1
  have h2 : ((q : k) ^ 2 - 1) • (LusztigAt.gen k sl2Cartan sl2Sym q (.E i) 1 *
      LusztigAt.gen k sl2Cartan sl2Sym q (.K i) 1) = 0 := by
    rw [sub_smul, one_smul, ← h1, sub_self]
  apply lusztig_E_mul_K_ne_zero hq hfac i
  rw [← one_smul k (LusztigAt.gen k sl2Cartan sl2Sym q (.E i) 1 *
      LusztigAt.gen k sl2Cartan sl2Sym q (.K i) 1),
    ← inv_mul_cancel₀ (sub_ne_zero.2 hq), ← smul_smul, h2, smul_zero]

end LusztigStdHopf
