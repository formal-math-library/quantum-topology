import Canon.Models.QuantumSl2.LusztigT
import Canon.Models.QuantumSl2.Bridge
import Canon.RepresentationTheory.QuantumGroup.PBW


noncomputable section

open QuantumGroup

namespace UqSl2

universe u

variable {k : Type u} [Field k] {q : kˣ}

open LibraryPresentation HopfTransport

variable (q) in
def lusztigTUqsl2 : Uqsl2 q ≃ₐ[k] Uqsl2 q :=
  (equivUqsl2 q).symm.trans ((lusztigT q).trans (equivUqsl2 q))

theorem lusztigTUqsl2_apply (x : Uqsl2 q) :
    lusztigTUqsl2 q x = equivUqsl2 q (lusztigT q ((equivUqsl2 q).symm x)) := rfl

@[simp] theorem lusztigTUqsl2_E :
    lusztigTUqsl2 q (lgen q (.E ())) = -(lgen q (.F ()) * lgen q (.K ())) := by
  rw [lusztigTUqsl2_apply, equivUqsl2_symm_lgen]; simp [ofGen, equivUqsl2_gen, toGen]

@[simp] theorem lusztigTUqsl2_F :
    lusztigTUqsl2 q (lgen q (.F ())) = -(lgen q (.Kinv ()) * lgen q (.E ())) := by
  rw [lusztigTUqsl2_apply, equivUqsl2_symm_lgen]; simp [ofGen, equivUqsl2_gen, toGen]

@[simp] theorem lusztigTUqsl2_K : lusztigTUqsl2 q (lgen q (.K ())) = lgen q (.Kinv ()) := by
  rw [lusztigTUqsl2_apply, equivUqsl2_symm_lgen]; simp [ofGen, equivUqsl2_gen, toGen]

@[simp] theorem lusztigTUqsl2_Kinv : lusztigTUqsl2 q (lgen q (.Kinv ())) = lgen q (.K ()) := by
  rw [lusztigTUqsl2_apply, equivUqsl2_symm_lgen]; simp [ofGen, equivUqsl2_gen, toGen]

variable (q) in
def lCartan : Multiplicative ℤ →* (Uqsl2 q)ˣ :=
  zpowersHom _ (lKunit q)

theorem lCartan_apply (n : ℤ) : lCartan q (Multiplicative.ofAdd n) = lKunit q ^ n := rfl

namespace PBWIndexed

theorem pbwMonomialNeg_one (x : Uqsl2 q) (n : Fin 1 → ℕ) :
    pbwMonomialNeg (fun _ : Fin 1 => x) n = x ^ n 0 := by
  simp only [pbwMonomialNeg, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one]
  exact congrArg (fun i => x ^ i) (congrArg n (Subsingleton.elim _ _))

theorem pbwMonomialPos_one (x : Uqsl2 q) (m : Fin 1 → ℕ) :
    pbwMonomialPos (fun _ : Fin 1 => x) m = x ^ m 0 := by
  simp only [pbwMonomialPos, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one]

theorem cartanMonomial_lCartan (j : Unit → ℤ) :
    cartanMonomial (lCartan q) (fun _ : Unit => (1 : ℤ)) j =
      ((lKunit q ^ j () : _ˣ) : Uqsl2 q) := by
  simp [cartanMonomial, lCartan_apply]

theorem K_mul_F_pow (n : ℕ) : lgen q (.K ()) * lgen q (.F ()) ^ n =
    ((q ^ (-2 * (n : ℤ)) : kˣ) : k) • (lgen q (.F ()) ^ n * lgen q (.K ())) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, l_K_F, mul_smul_comm, smul_smul,
      ← Units.val_mul, ← zpow_add, ← mul_assoc]
    congr 3
    push_cast; ring

end PBWIndexed

open PBWIndexed

theorem lgen_E_mul_F_ne (hq : (q : k) ^ 2 ≠ 1) :
    lgen q (.E ()) * lgen q (.F ()) ≠ lgen q (.F ()) * lgen q (.E ()) := by
  intro h
  have hK : lgen q (.K ()) = lgen q (.Kinv ()) := by
    rw [← sub_eq_zero, ← l_E_F (q := q), h, sub_self, smul_zero]
  have h1 : pbwBasisUqsl2 hq (0, 1, 0) = lgen q (.K ()) := by
    simp [pbwBasisUqsl2_apply, lKunit]
  have h2 : pbwBasisUqsl2 hq (0, -1, 0) = lgen q (.Kinv ()) := by
    simp [pbwBasisUqsl2_apply, lKunit]
  have := (pbwBasisUqsl2 hq).injective (h1.trans (hK.trans h2.symm))
  simp at this

def ratX : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

theorem ratX_sq_ne_one : ((ratX : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2 ≠ 1 := by
  intro h
  have h' : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ 2) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) 1 := by
    rw [map_pow, RatFunc.algebraMap_X, map_one]; exact h
  have := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective ℚ h')
  simp at this

end UqSl2
