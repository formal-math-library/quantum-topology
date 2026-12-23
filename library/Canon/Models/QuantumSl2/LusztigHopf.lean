import Canon.Models.QuantumSl2.LusztigIso
import Canon.Models.QuantumSl2.QuasiRMatrix
import Canon.Models.QuantumSl2.Transport


noncomputable section
open FreeAlgebra QuantumGroup TensorProduct Finset

namespace UqSl2
universe u
variable {k : Type u} [Field k]

section QFact

theorem balancedInt_natCast (q : kˣ) (n : ℕ) :
    balancedInt q (n : ℤ) = ∑ j ∈ Finset.range n, (q : k) ^ ((n : ℤ) - 1 - 2 * j) := by
  rcases n with _ | n
  · simp [balancedInt]
  · have h1 : ((n : ℤ) + 1).natAbs = n + 1 := by omega
    simp [balancedInt, Units.val_zpow_eq_zpow_val, h1]

theorem qInt_eq_balancedInt (q : kˣ) (n : ℕ) : qInt q n = balancedInt q (n : ℤ) := by
  have hq : (q : k) ≠ 0 := q.ne_zero
  induction n with
  | zero => simp [qInt, balancedInt]
  | succ n ih =>
    rw [qInt, ih, balancedInt_natCast, balancedInt_natCast, Finset.sum_range_succ',
      Finset.mul_sum, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← zpow_neg_one, ← zpow_add₀ hq]
      congr 1; push_cast; ring
    · rw [← zpow_natCast]; congr 1; push_cast; ring

theorem balancedFactorial_eq_qFact (q : kˣ) (n : ℕ) : balancedFactorial q n = qFact q n := by
  induction n with
  | zero => simp [balancedFactorial, qFact]
  | succ n ih =>
    rw [balancedFactorial, Finset.prod_range_succ, ← balancedFactorial, ih, qFact, mul_comm,
      qInt_eq_balancedInt]
    push_cast; rfl

theorem balancedFactorial_ne_zero {q : kˣ} (h : ∀ m : ℕ, 0 < m → (q : k) ^ m ≠ 1) (n : ℕ) :
    balancedFactorial q n ≠ 0 := by
  rw [balancedFactorial_eq_qFact]; exact qFact_ne_zero h n

end QFact

section Omega
variable (q : kˣ)

def omegaGen : Gen → Gen
  | .E => .F
  | .F => .E
  | .K => .Kinv
  | .Kinv => .K

def omega : U q →ₐ[k] U q :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun g => gen (omegaGen g), by
    intro x y h
    cases h with
    | K_Kinv => simp [omegaGen, Kinv_mul_K]
    | Kinv_K => simp [omegaGen, K_mul_Kinv]
    | K_E => simpa [omegaGen] using Kinv_mul_F (q := q)
    | K_F =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, omegaGen]
      rw [E_mul_Kinv, smul_smul, qm2_mul_q2, one_smul]
    | E_F =>
      simp only [map_mul, map_smul, map_sub, FreeAlgebra.lift_ι_apply, omegaGen]
      rw [← neg_sub (gen .E * gen .F), smul_neg, E_F_comm, neg_sub]⟩

theorem omega_gen (g : Gen) : omega q (gen g) = gen (omegaGen g) := by
  simp [omega]

theorem omega_omega : (omega q).comp (omega q) = AlgHom.id k (U q) :=
  algHom_ext fun g => by cases g <;> simp [omega_gen, omegaGen]

def omegaEquiv : U q ≃ₐ[k] U q :=
  AlgEquiv.ofAlgHom (omega q) (omega q) (omega_omega q) (omega_omega q)

theorem omegaEquiv_apply (x : U q) : omegaEquiv q x = omega q x := rfl

theorem omega_comul :
    (Algebra.TensorProduct.map (omega q) (omega q)).comp ((comulAlgHom q).comp (omega q)) =
      comulL q :=
  algHom_ext fun g => by
    cases g <;> simp [omega_gen, omegaGen, comulAlgHom, comulGen, comulL, add_comm]

end Omega

section Hopf
variable {q : kˣ} (hq : (q : k) ^ 2 ≠ 1) (hfac : ∀ n, balancedFactorial q n ≠ 0)

def hopfEquiv : U q ≃ₐ[k] LusztigAt k sl2Cartan sl2Sym q :=
  (omegaEquiv q).trans (lusztigEquiv hq hfac).symm

abbrev lusztigHopf : HopfAlgebra k (LusztigAt k sl2Cartan sl2Sym q) :=
  HopfTransport.transportHopfAlgebra (hopfEquiv hq hfac)

theorem lusztigEquiv_symm_gen (g : Gen) :
    (lusztigEquiv hq hfac).symm (gen g) = LusztigAt.gen k sl2Cartan sl2Sym q (toLGen g) 1 :=
  uToL_gen q g

theorem lusztigEquiv_gen (g : QuantumGroup.Gen (Fin 1)) (n : ℕ) :
    lusztigEquiv hq hfac (LusztigAt.gen k sl2Cartan sl2Sym q g n) = lTarget q g n :=
  lusztigToU_gen hq hfac g n

theorem hopfEquiv_gen (g : Gen) : hopfEquiv hq hfac (gen g) =
    LusztigAt.gen k sl2Cartan sl2Sym q (toLGen (omegaGen g)) 1 := by
  simp only [hopfEquiv, AlgEquiv.trans_apply, omegaEquiv_apply, omega_gen]
  exact lusztigEquiv_symm_gen hq hfac _

theorem lusztig_comul (x : U q) :
    letI := lusztigHopf hq hfac
    Coalgebra.comul (R := k) ((lusztigEquiv hq hfac).symm x) =
      Algebra.TensorProduct.map (lusztigEquiv hq hfac).symm.toAlgHom
        (lusztigEquiv hq hfac).symm.toAlgHom (comulL q x) := by
  have hx : (lusztigEquiv hq hfac).symm x = hopfEquiv hq hfac (omega q x) := by
    simp only [hopfEquiv, AlgEquiv.trans_apply]
    congr 1
    exact (congrArg (fun φ : U q →ₐ[k] U q => φ x) (omega_omega q)).symm
  have key : ∀ t : U q ⊗[k] U q, map (hopfEquiv hq hfac).toLinearMap
      (hopfEquiv hq hfac).toLinearMap t = Algebra.TensorProduct.map
        (lusztigEquiv hq hfac).symm.toAlgHom (lusztigEquiv hq hfac).symm.toAlgHom
          (Algebra.TensorProduct.map (omega q) (omega q) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [hopfEquiv, omegaEquiv_apply]
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [hx, HopfTransport.transport_comul_apply, key, ← omega_comul q]
  rfl

theorem lusztig_counit (x : LusztigAt k sl2Cartan sl2Sym q) :
    letI := lusztigHopf hq hfac
    Coalgebra.counit (R := k) x = QuantumGroup.counit k sl2Cartan sl2Sym q x := by
  let _ := lusztigHopf hq hfac
  obtain ⟨y, rfl⟩ := (hopfEquiv hq hfac).surjective x
  rw [HopfTransport.transport_counit_apply]
  have h : (Bialgebra.counitAlgHom k (U q)) =
      (QuantumGroup.counit k sl2Cartan sl2Sym q).comp (hopfEquiv hq hfac).toAlgHom := by
    apply algHom_ext
    intro g
    show Bialgebra.counitAlgHom k (U q) (gen g) =
      QuantumGroup.counit k sl2Cartan sl2Sym q (hopfEquiv hq hfac (gen g))
    rw [hopfEquiv_gen, LusztigAt.gen, QuantumGroup.counit, RingQuot.liftAlgHom_mkAlgHom_apply]
    change _ = RatFunc.eval (RingHom.id k) (q : k)
      (ratCounit k sl2Cartan sl2Sym (Uvrat.dividedPower k sl2Cartan sl2Sym _ 1))
    cases g <;> simp [omegaGen, toLGen, Uvrat.dividedPower, balancedFactorial, balancedInt,
      ratCounit, UqAt.gen, counit_gen, counitGen]
  simpa using congrArg (fun φ : U q →ₐ[k] k => φ y) h

theorem lTarget_E (i : Fin 1) (n : ℕ) : lTarget q (.E i) n = divE q n := by
  rw [lTarget, divE, balancedFactorial_eq_qFact]

theorem lTarget_F (i : Fin 1) (n : ℕ) : lTarget q (.F i) n = divF q n := by
  rw [lTarget, divF, balancedFactorial_eq_qFact]

theorem lusztigEquiv_symm_divE (i : Fin 1) (n : ℕ) :
    (lusztigEquiv hq hfac).symm (divE q n) = LusztigAt.gen k sl2Cartan sl2Sym q (.E i) n := by
  rw [AlgEquiv.symm_apply_eq, lusztigEquiv_gen, lTarget_E]

theorem lusztigEquiv_symm_divF (i : Fin 1) (n : ℕ) :
    (lusztigEquiv hq hfac).symm (divF q n) = LusztigAt.gen k sl2Cartan sl2Sym q (.F i) n := by
  rw [AlgEquiv.symm_apply_eq, lusztigEquiv_gen, lTarget_F]

include hq hfac in
theorem lusztig_algHom_ext {B : Type*} [Semiring B] [Algebra k B]
    {f f' : LusztigAt k sl2Cartan sl2Sym q →ₐ[k] B}
    (h : ∀ g : Gen, f (LusztigAt.gen k sl2Cartan sl2Sym q (toLGen g) 1) =
      f' (LusztigAt.gen k sl2Cartan sl2Sym q (toLGen g) 1)) : f = f' := by
  have h1 : f.comp (uToL q) = f'.comp (uToL q) :=
    algHom_ext fun g => by rw [AlgHom.comp_apply, AlgHom.comp_apply, uToL_gen]; exact h g
  refine AlgHom.ext fun x => ?_
  have h2 := congrArg (fun φ => φ (lusztigToU hq hfac x)) h1
  have h3 : uToL q (lusztigToU hq hfac x) = x :=
    congrArg (fun φ => φ x) (uToL_lusztigToU hq hfac)
  simpa only [AlgHom.comp_apply, h3] using h2

theorem comulL_divE {n : ℕ} (hn : qFact q n ≠ 0) :
    comulL q (divE q n) = ∑ p ∈ antidiagonal n,
      (q : k)⁻¹ ^ (p.1 * p.2) • ((gen .K ^ p.1 * divE q p.2) ⊗ₜ[k] divE q p.1) := by
  change Algebra.TensorProduct.comm k (U q) (U q) (Coalgebra.comul (R := k) (divE q n)) = _
  rw [comul_divE hn]
  simp [map_sum, map_smul]

theorem comulL_divF {n : ℕ} (hn : qFact q n ≠ 0) :
    comulL q (divF q n) = ∑ p ∈ antidiagonal n,
      (q : k)⁻¹ ^ (p.1 * p.2) • (divF q p.1 ⊗ₜ[k] (gen .Kinv ^ p.1 * divF q p.2)) := by
  change Algebra.TensorProduct.comm k (U q) (U q) (Coalgebra.comul (R := k) (divF q n)) = _
  rw [comul_divF hn]
  simp [map_sum, map_smul]

theorem lusztig_comul_E (i : Fin 1) (n : ℕ) :
    letI := lusztigHopf hq hfac
    Coalgebra.comul (R := k) (LusztigAt.gen k sl2Cartan sl2Sym q (.E i) n) =
      ∑ p ∈ antidiagonal n, (q : k)⁻¹ ^ (p.1 * p.2) •
        ((LusztigAt.gen k sl2Cartan sl2Sym q (.K i) 1 ^ p.1 *
          LusztigAt.gen k sl2Cartan sl2Sym q (.E i) p.2) ⊗ₜ[k]
            LusztigAt.gen k sl2Cartan sl2Sym q (.E i) p.1) := by
  obtain rfl := Subsingleton.elim i 0
  have hn : qFact q n ≠ 0 := by rw [← balancedFactorial_eq_qFact]; exact hfac n
  rw [← lusztigEquiv_symm_divE hq hfac 0 n, lusztig_comul, comulL_divE hn]
  simp only [map_sum, map_smul, Algebra.TensorProduct.map_tmul, map_mul, map_pow,
    AlgEquiv.coe_toAlgHom, lusztigEquiv_symm_divE hq hfac 0, lusztigEquiv_symm_gen, toLGen]

theorem lusztig_comul_F (i : Fin 1) (n : ℕ) :
    letI := lusztigHopf hq hfac
    Coalgebra.comul (R := k) (LusztigAt.gen k sl2Cartan sl2Sym q (.F i) n) =
      ∑ p ∈ antidiagonal n, (q : k)⁻¹ ^ (p.1 * p.2) •
        (LusztigAt.gen k sl2Cartan sl2Sym q (.F i) p.1 ⊗ₜ[k]
          (LusztigAt.gen k sl2Cartan sl2Sym q (.Kinv i) 1 ^ p.1 *
            LusztigAt.gen k sl2Cartan sl2Sym q (.F i) p.2)) := by
  obtain rfl := Subsingleton.elim i 0
  have hn : qFact q n ≠ 0 := by rw [← balancedFactorial_eq_qFact]; exact hfac n
  rw [← lusztigEquiv_symm_divF hq hfac 0 n, lusztig_comul, comulL_divF hn]
  simp only [map_sum, map_smul, Algebra.TensorProduct.map_tmul, map_mul, map_pow,
    AlgEquiv.coe_toAlgHom, lusztigEquiv_symm_divF hq hfac 0, lusztigEquiv_symm_gen, toLGen]

end Hopf

section Generic

theorem genericSq_pow_ne_one {m : ℕ} (hm : 0 < m) :
    (((genericUnit ^ 2 : (RatFunc ℚ)ˣ)) : RatFunc ℚ) ^ m ≠ 1 := by
  rw [Units.val_pow_eq_pow_val, ← pow_mul]
  exact genericUnit_pow_ne_one (by omega)

theorem genericSq_sq_ne_one : (((genericUnit ^ 2 : (RatFunc ℚ)ˣ)) : RatFunc ℚ) ^ 2 ≠ 1 :=
  genericSq_pow_ne_one two_pos

theorem genericSq_bf_ne_zero (n : ℕ) : balancedFactorial (genericUnit ^ (2 : ℕ)) n ≠ 0 :=
  balancedFactorial_ne_zero (fun _ hm => genericSq_pow_ne_one hm) n

end Generic

end UqSl2
