/-
The presentations of the Drinfeld double of the quantum Borel algebra of `sl₂` and of its reduced
quotient: relations and universal properties.
-/
import Canon.QuantumGroup.SlTwoDouble
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# The presentations of `D_qB` and of `Ũ_q sl₂`

The relations between the generators of `QuantumGroup.SlTwoDouble.quantumSlTwo.Double q` and of
its quotient `QuantumGroup.SlTwoDouble.quantumSlTwo.Reduced q`, the centrality of
`H_∂ = K^{-1/2} L^{-1/2}`, and the universal properties of the two algebras.

## Main definitions and results

In the namespace `QuantumGroup.SlTwoDouble.quantumSlTwo`:

* `lift`: the algebra map out of `D_qB` that six elements satisfying the relations define.
* `boundary_central`: `H_∂` commutes with every element of `D_qB`.
* `Reduced.lift`: the algebra map out of `Ũ_q sl₂` that elements `e`, `f`, `s`, `s'` with
  `s s' = 1 = s' s`, `e s = q⁻¹ s e`, `f s = q s f` and `e f - f e = (q - q⁻¹)⁻¹ (s² - s'²)`
  define; it sends `K^{1/2}` to `s`.
* `Reduced.algHom_ext`: two algebra maps out of `Ũ_q sl₂` agreeing on `E`, `F` and `K^{1/2}`
  are equal.
-/

universe u v

namespace QuantumGroup

namespace SlTwoDouble

namespace quantumSlTwo

variable {R : Type u} [CommRing R] (q : Rˣ) [Invertible ((q : R) - ((q⁻¹ : Rˣ) : R))]

section General

variable {B : Type v} [Ring B] [Algebra R B]

/-- If `b` is a two-sided inverse of `a` and `x a = c a x` for a unit `c`, then
`x b = c⁻¹ b x`. -/
theorem mul_inv_of_mul_eq_smul (c : Rˣ) {x a b : B} (hab : a * b = 1) (hba : b * a = 1)
    (h : x * a = (c : R) • (a * x)) : x * b = ((c⁻¹ : Rˣ) : R) • (b * x) := by
  have h' : b * x = (c : R) • (x * b) := by
    calc b * x = b * (x * a) * b := by rw [mul_assoc, mul_assoc, hab, mul_one]
      _ = (c : R) • (b * a * x * b) := by
          rw [h, mul_smul_comm, smul_mul_assoc, mul_assoc b a x]
      _ = (c : R) • (x * b) := by rw [hba, one_mul]
  rw [h', smul_smul, Units.inv_mul, one_smul]

end General

/-- The quotient map onto `D_qB` is surjective. -/
theorem mk_surjective : Function.Surjective (mk q) :=
  RingQuot.mkAlgHom_surjective R (rel q)

/-- The quotient map identifies the two sides of each defining relation. -/
theorem mk_rel {a b : FreeAlgebra R (Fin 6)} (h : rel q a b) : mk q a = mk q b :=
  RingQuot.mkAlgHom_rel R h

/-! ### The relations of `D_qB` -/

/-- `E K^{1/2} = q⁻¹ K^{1/2} E` in `D_qB`. -/
theorem E_mul_Khalf : E q * Khalf q = ((q⁻¹ : Rˣ) : R) • (Khalf q * E q) := by
  simpa [E, Khalf] using mk_rel q (Or.inl ⟨rfl, rfl⟩)

/-- `E L^{1/2} = q L^{1/2} E` in `D_qB`. -/
theorem E_mul_Lhalf : E q * Lhalf q = (q : R) • (Lhalf q * E q) := by
  simpa [E, Lhalf] using mk_rel q (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- `F K^{1/2} = q K^{1/2} F` in `D_qB`. -/
theorem F_mul_Khalf : F q * Khalf q = (q : R) • (Khalf q * F q) := by
  simpa [F, Khalf] using mk_rel q (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

/-- `F L^{1/2} = q⁻¹ L^{1/2} F` in `D_qB`. -/
theorem F_mul_Lhalf : F q * Lhalf q = ((q⁻¹ : Rˣ) : R) • (Lhalf q * F q) := by
  simpa [F, Lhalf] using mk_rel q (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))

/-- The classes of any two of the letters `K^{1/2}`, `K^{-1/2}`, `L^{1/2}`, `L^{-1/2}`, the
letters `0`, `1`, `2`, `3`, commute in `D_qB`. -/
theorem mk_ι_mul_comm {i j : Fin 6} (hi : i < 4) (hj : j < 4) :
    mk q (FreeAlgebra.ι R i) * mk q (FreeAlgebra.ι R j) =
      mk q (FreeAlgebra.ι R j) * mk q (FreeAlgebra.ι R i) := by
  simpa using mk_rel q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hi, hj, rfl, rfl⟩)))))

/-- `K^{1/2} K^{-1/2} = 1` in `D_qB`. -/
theorem Khalf_mul_KhalfInv : Khalf q * KhalfInv q = 1 := by
  simpa [Khalf, KhalfInv] using
    mk_rel q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))

/-- `K^{-1/2} K^{1/2} = 1` in `D_qB`. -/
theorem KhalfInv_mul_Khalf : KhalfInv q * Khalf q = 1 :=
  (mk_ι_mul_comm q (by decide) (by decide)).trans (Khalf_mul_KhalfInv q)

/-- `L^{1/2} L^{-1/2} = 1` in `D_qB`. -/
theorem Lhalf_mul_LhalfInv : Lhalf q * LhalfInv q = 1 := by
  simpa [Lhalf, LhalfInv] using
    mk_rel q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))

/-- `L^{-1/2} L^{1/2} = 1` in `D_qB`. -/
theorem LhalfInv_mul_Lhalf : LhalfInv q * Lhalf q = 1 :=
  (mk_ι_mul_comm q (by decide) (by decide)).trans (Lhalf_mul_LhalfInv q)

/-- `E F - F E = (q - q⁻¹)⁻¹ (K - L)` in `D_qB`, with `K = (K^{1/2})²` and `L = (L^{1/2})²`. -/
theorem E_mul_F_sub_F_mul_E :
    E q * F q - F q * E q =
      ⅟((q : R) - ((q⁻¹ : Rˣ) : R)) • (Khalf q ^ 2 - Lhalf q ^ 2) := by
  simpa [E, F, Khalf, Lhalf] using
    mk_rel q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))))

/-- `E K^{-1/2} = q K^{-1/2} E` in `D_qB`. -/
theorem E_mul_KhalfInv : E q * KhalfInv q = (q : R) • (KhalfInv q * E q) := by
  simpa using mul_inv_of_mul_eq_smul q⁻¹ (Khalf_mul_KhalfInv q) (KhalfInv_mul_Khalf q)
    (E_mul_Khalf q)

/-- `E L^{-1/2} = q⁻¹ L^{-1/2} E` in `D_qB`. -/
theorem E_mul_LhalfInv : E q * LhalfInv q = ((q⁻¹ : Rˣ) : R) • (LhalfInv q * E q) :=
  mul_inv_of_mul_eq_smul q (Lhalf_mul_LhalfInv q) (LhalfInv_mul_Lhalf q) (E_mul_Lhalf q)

/-- `F K^{-1/2} = q⁻¹ K^{-1/2} F` in `D_qB`. -/
theorem F_mul_KhalfInv : F q * KhalfInv q = ((q⁻¹ : Rˣ) : R) • (KhalfInv q * F q) :=
  mul_inv_of_mul_eq_smul q (Khalf_mul_KhalfInv q) (KhalfInv_mul_Khalf q) (F_mul_Khalf q)

/-- `F L^{-1/2} = q L^{-1/2} F` in `D_qB`. -/
theorem F_mul_LhalfInv : F q * LhalfInv q = (q : R) • (LhalfInv q * F q) := by
  simpa using mul_inv_of_mul_eq_smul q⁻¹ (Lhalf_mul_LhalfInv q) (LhalfInv_mul_Lhalf q)
    (F_mul_Lhalf q)

/-! ### The central element `H_∂` -/

/-- `H_∂ = K^{-1/2} L^{-1/2}` commutes with `E`. -/
theorem boundary_commute_E : Commute (boundary q) (E q) := by
  have h : E q * boundary q = boundary q * E q := by
    rw [boundary, ← mul_assoc, E_mul_KhalfInv, smul_mul_assoc, mul_assoc, E_mul_LhalfInv,
      mul_smul_comm, smul_smul, Units.mul_inv, one_smul, mul_assoc]
  exact h.symm

/-- `H_∂ = K^{-1/2} L^{-1/2}` commutes with `F`. -/
theorem boundary_commute_F : Commute (boundary q) (F q) := by
  have h : F q * boundary q = boundary q * F q := by
    rw [boundary, ← mul_assoc, F_mul_KhalfInv, smul_mul_assoc, mul_assoc, F_mul_LhalfInv,
      mul_smul_comm, smul_smul, Units.inv_mul, one_smul, mul_assoc]
  exact h.symm

/-- `H_∂ = K^{-1/2} L^{-1/2}` commutes with the classes of the letters `K^{1/2}`, `K^{-1/2}`,
`L^{1/2}`, `L^{-1/2}`. -/
theorem boundary_commute_mk_ι {i : Fin 6} (hi : i < 4) :
    Commute (boundary q) (mk q (FreeAlgebra.ι R i)) := by
  change KhalfInv q * LhalfInv q * mk q (FreeAlgebra.ι R i) =
    mk q (FreeAlgebra.ι R i) * (KhalfInv q * LhalfInv q)
  rw [mul_assoc, LhalfInv, mk_ι_mul_comm q (i := 3) (by decide) hi, ← mul_assoc, KhalfInv,
    mk_ι_mul_comm q (i := 1) (by decide) hi, mul_assoc]

/-- `H_∂ = K^{-1/2} L^{-1/2}` is a central element of `D_qB`. -/
theorem boundary_central (x : Double q) : Commute (boundary q) x := by
  obtain ⟨y, rfl⟩ := mk_surjective q x
  induction y using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right r _
  | grade1 i =>
    fin_cases i
    · exact boundary_commute_mk_ι q (by decide)
    · exact boundary_commute_mk_ι q (by decide)
    · exact boundary_commute_mk_ι q (by decide)
    · exact boundary_commute_mk_ι q (by decide)
    · exact boundary_commute_E q
    · exact boundary_commute_F q
  | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
  | add a b ha hb => rw [map_add]; exact ha.add_right hb

/-! ### The universal property of `D_qB` -/

section lift

variable {B : Type v} [Ring B] [Algebra R B]

/-- Two invertible elements `s`, `t` that commute, and their inverses `s'`, `t'`: any two of the
four commute. -/
theorem commute_of_inverses {s s' t t' : B} (hs : s * s' = 1) (hs' : s' * s = 1)
    (ht : t * t' = 1) (ht' : t' * t = 1) (hst : s * t = t * s) (i j : Fin 4) :
    ![s, s', t, t'] i * ![s, s', t, t'] j = ![s, s', t, t'] j * ![s, s', t, t'] i := by
  have huv : Commute ((⟨s, s', hs, hs'⟩ : Bˣ) : B) ((⟨t, t', ht, ht'⟩ : Bˣ) : B) := hst
  have h₁ : s * t' = t' * s := huv.units_inv_right
  have h₂ : s' * t = t * s' := huv.units_inv_left
  have h₃ : s' * t' = t' * s' := huv.units_inv_left.units_inv_right
  fin_cases i <;> fin_cases j
  · rfl
  · exact hs.trans hs'.symm
  · exact hst
  · exact h₁
  · exact hs'.trans hs.symm
  · rfl
  · exact h₂
  · exact h₃
  · exact hst.symm
  · exact h₂.symm
  · rfl
  · exact ht.trans ht'.symm
  · exact h₁.symm
  · exact h₃.symm
  · exact ht'.trans ht.symm
  · rfl

/-- The universal property of `D_qB`: elements `s`, `s'`, `t`, `t'`, `e`, `f` of an `R`-algebra
that satisfy the defining relations, `s'` and `t'` being two-sided inverses of `s` and `t`, are
the images of `K^{1/2}`, `K^{-1/2}`, `L^{1/2}`, `L^{-1/2}`, `E`, `F` under an algebra map. -/
noncomputable def lift (s s' t t' e f : B) (hs : s * s' = 1) (hs' : s' * s = 1)
    (ht : t * t' = 1) (ht' : t' * t = 1) (hst : s * t = t * s)
    (h₁ : e * s = ((q⁻¹ : Rˣ) : R) • (s * e)) (h₂ : e * t = (q : R) • (t * e))
    (h₃ : f * s = (q : R) • (s * f)) (h₄ : f * t = ((q⁻¹ : Rˣ) : R) • (t * f))
    (h₅ : e * f - f * e = ⅟((q : R) - ((q⁻¹ : Rˣ) : R)) • (s ^ 2 - t ^ 2)) :
    Double q →ₐ[R] B :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R ![s, s', t, t', e, f], by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, j, hi, hj, rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simpa using h₁
    · simpa using h₂
    · simpa using h₃
    · simpa using h₄
    · have key : ∀ (i : Fin 6) (hi : i < 4),
          ![s, s', t, t', e, f] i = ![s, s', t, t'] ⟨i, hi⟩ := by
        intro i hi
        fin_cases i
        · rfl
        · rfl
        · rfl
        · rfl
        · exact absurd hi (by decide)
        · exact absurd hi (by decide)
      rw [map_mul, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, key i hi,
        key j hj]
      exact commute_of_inverses hs hs' ht ht' hst _ _
    · simpa using hs
    · simpa using ht
    · simpa using h₅⟩

variable (s s' t t' e f : B) (hs : s * s' = 1) (hs' : s' * s = 1)
  (ht : t * t' = 1) (ht' : t' * t = 1) (hst : s * t = t * s)
  (h₁ : e * s = ((q⁻¹ : Rˣ) : R) • (s * e)) (h₂ : e * t = (q : R) • (t * e))
  (h₃ : f * s = (q : R) • (s * f)) (h₄ : f * t = ((q⁻¹ : Rˣ) : R) • (t * f))
  (h₅ : e * f - f * e = ⅟((q : R) - ((q⁻¹ : Rˣ) : R)) • (s ^ 2 - t ^ 2))

/-- The lift, on the class of an element of the free algebra. -/
theorem lift_mk (x : FreeAlgebra R (Fin 6)) :
    lift q s s' t t' e f hs hs' ht ht' hst h₁ h₂ h₃ h₄ h₅ (mk q x) =
      FreeAlgebra.lift R ![s, s', t, t', e, f] x :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ x

/-- The lift sends `K^{1/2}` to `s`. -/
@[simp]
theorem lift_Khalf : lift q s s' t t' e f hs hs' ht ht' hst h₁ h₂ h₃ h₄ h₅ (Khalf q) = s := by
  simp [Khalf, lift_mk]

/-- The lift sends `K^{-1/2}` to `s'`. -/
@[simp]
theorem lift_KhalfInv :
    lift q s s' t t' e f hs hs' ht ht' hst h₁ h₂ h₃ h₄ h₅ (KhalfInv q) = s' := by
  simp [KhalfInv, lift_mk]

/-- The lift sends `L^{1/2}` to `t`. -/
@[simp]
theorem lift_Lhalf : lift q s s' t t' e f hs hs' ht ht' hst h₁ h₂ h₃ h₄ h₅ (Lhalf q) = t := by
  simp [Lhalf, lift_mk]

/-- The lift sends `L^{-1/2}` to `t'`. -/
@[simp]
theorem lift_LhalfInv :
    lift q s s' t t' e f hs hs' ht ht' hst h₁ h₂ h₃ h₄ h₅ (LhalfInv q) = t' := by
  simp [LhalfInv, lift_mk]

/-- The lift sends `E` to `e`. -/
@[simp]
theorem lift_E : lift q s s' t t' e f hs hs' ht ht' hst h₁ h₂ h₃ h₄ h₅ (E q) = e := by
  simp [E, lift_mk]

/-- The lift sends `F` to `f`. -/
@[simp]
theorem lift_F : lift q s s' t t' e f hs hs' ht ht' hst h₁ h₂ h₃ h₄ h₅ (F q) = f := by
  simp [F, lift_mk]

variable {q} in
/-- Two algebra maps out of `D_qB` that agree on the six generators are equal. -/
theorem algHom_ext {φ ψ : Double q →ₐ[R] B} (hK : φ (Khalf q) = ψ (Khalf q))
    (hK' : φ (KhalfInv q) = ψ (KhalfInv q)) (hL : φ (Lhalf q) = ψ (Lhalf q))
    (hL' : φ (LhalfInv q) = ψ (LhalfInv q)) (hE : φ (E q) = ψ (E q))
    (hF : φ (F q) = ψ (F q)) : φ = ψ := by
  apply RingQuot.ringQuot_ext' R (s := rel q)
  apply FreeAlgebra.hom_ext
  funext i
  fin_cases i
  · exact hK
  · exact hK'
  · exact hL
  · exact hL'
  · exact hE
  · exact hF

end lift

namespace Reduced

/-- The quotient map onto `Ũ_q sl₂` is surjective. -/
theorem mk_surjective : Function.Surjective (mk q) :=
  RingQuot.mkAlgHom_surjective R _

/-- `H_∂ = 1` in `Ũ_q sl₂`. -/
theorem mk_boundary : mk q (boundary q) = 1 := by
  rw [← map_one (mk q)]
  exact RingQuot.mkAlgHom_rel R ⟨rfl, rfl⟩

/-! ### The relations of `Ũ_q sl₂` -/

/-- `K^{1/2} K^{-1/2} = 1` in `Ũ_q sl₂`. -/
theorem Khalf_mul_KhalfInv : Khalf q * KhalfInv q = 1 := by
  rw [Khalf, KhalfInv, ← map_mul, quantumSlTwo.Khalf_mul_KhalfInv, map_one]

/-- `K^{-1/2} K^{1/2} = 1` in `Ũ_q sl₂`. -/
theorem KhalfInv_mul_Khalf : KhalfInv q * Khalf q = 1 := by
  rw [Khalf, KhalfInv, ← map_mul, quantumSlTwo.KhalfInv_mul_Khalf, map_one]

/-- `L^{-1/2} = K^{1/2}` in `Ũ_q sl₂`. -/
theorem mk_LhalfInv : mk q (LhalfInv q) = Khalf q := by
  have h : KhalfInv q * mk q (LhalfInv q) = 1 := by
    rw [KhalfInv, ← map_mul]
    exact mk_boundary q
  calc mk q (LhalfInv q) = Khalf q * (KhalfInv q * mk q (LhalfInv q)) := by
        rw [← mul_assoc, Khalf_mul_KhalfInv, one_mul]
    _ = Khalf q := by rw [h, mul_one]

/-- `L^{1/2} = K^{-1/2}` in `Ũ_q sl₂`. -/
theorem mk_Lhalf : mk q (Lhalf q) = KhalfInv q := by
  have h : mk q (Lhalf q) * mk q (LhalfInv q) = 1 := by
    rw [← map_mul, quantumSlTwo.Lhalf_mul_LhalfInv, map_one]
  calc mk q (Lhalf q) = mk q (Lhalf q) * (Khalf q * KhalfInv q) := by
        rw [Khalf_mul_KhalfInv, mul_one]
    _ = KhalfInv q := by rw [← mul_assoc, ← mk_LhalfInv, h, one_mul]

/-- `E K^{1/2} = q⁻¹ K^{1/2} E` in `Ũ_q sl₂`. -/
theorem E_mul_Khalf : E q * Khalf q = ((q⁻¹ : Rˣ) : R) • (Khalf q * E q) := by
  rw [E, Khalf, ← map_mul, quantumSlTwo.E_mul_Khalf, map_smul, map_mul]

/-- `F K^{1/2} = q K^{1/2} F` in `Ũ_q sl₂`. -/
theorem F_mul_Khalf : F q * Khalf q = (q : R) • (Khalf q * F q) := by
  rw [F, Khalf, ← map_mul, quantumSlTwo.F_mul_Khalf, map_smul, map_mul]

/-- `E K^{-1/2} = q K^{-1/2} E` in `Ũ_q sl₂`. -/
theorem E_mul_KhalfInv : E q * KhalfInv q = (q : R) • (KhalfInv q * E q) := by
  rw [E, KhalfInv, ← map_mul, quantumSlTwo.E_mul_KhalfInv, map_smul, map_mul]

/-- `F K^{-1/2} = q⁻¹ K^{-1/2} F` in `Ũ_q sl₂`. -/
theorem F_mul_KhalfInv : F q * KhalfInv q = ((q⁻¹ : Rˣ) : R) • (KhalfInv q * F q) := by
  rw [F, KhalfInv, ← map_mul, quantumSlTwo.F_mul_KhalfInv, map_smul, map_mul]

/-- `K K⁻¹ = 1` in `Ũ_q sl₂`, for `K = (K^{1/2})²` and `K⁻¹ = (K^{-1/2})²`. -/
theorem K_mul_Kinv : Khalf q ^ 2 * KhalfInv q ^ 2 = 1 := by
  rw [pow_two, pow_two, mul_assoc, ← mul_assoc (Khalf q) (KhalfInv q), Khalf_mul_KhalfInv,
    one_mul, Khalf_mul_KhalfInv]

/-- `K⁻¹ K = 1` in `Ũ_q sl₂`, for `K = (K^{1/2})²` and `K⁻¹ = (K^{-1/2})²`. -/
theorem Kinv_mul_K : KhalfInv q ^ 2 * Khalf q ^ 2 = 1 := by
  rw [pow_two, pow_two, mul_assoc, ← mul_assoc (KhalfInv q) (Khalf q), KhalfInv_mul_Khalf,
    one_mul, KhalfInv_mul_Khalf]

/-- `E K = q⁻² K E` in `Ũ_q sl₂`, for `K = (K^{1/2})²`. -/
theorem E_mul_K : E q * Khalf q ^ 2 = ((q⁻¹ : Rˣ) : R) ^ 2 • (Khalf q ^ 2 * E q) := by
  rw [pow_two, ← mul_assoc, E_mul_Khalf, smul_mul_assoc, mul_assoc, E_mul_Khalf, mul_smul_comm,
    smul_smul, ← mul_assoc, ← pow_two, ← pow_two]

/-- `K E = q² E K` in `Ũ_q sl₂`, for `K = (K^{1/2})²`. -/
theorem K_mul_E : Khalf q ^ 2 * E q = (q : R) ^ 2 • (E q * Khalf q ^ 2) := by
  rw [E_mul_K, smul_smul, ← mul_pow, Units.mul_inv, one_pow, one_smul]

/-- `F K = q² K F` in `Ũ_q sl₂`, for `K = (K^{1/2})²`. -/
theorem F_mul_K : F q * Khalf q ^ 2 = (q : R) ^ 2 • (Khalf q ^ 2 * F q) := by
  rw [pow_two, ← mul_assoc, F_mul_Khalf, smul_mul_assoc, mul_assoc, F_mul_Khalf, mul_smul_comm,
    smul_smul, ← mul_assoc, ← pow_two, ← pow_two]

/-- `K F = q⁻² F K` in `Ũ_q sl₂`, for `K = (K^{1/2})²`. -/
theorem K_mul_F : Khalf q ^ 2 * F q = ((q⁻¹ : Rˣ) : R) ^ 2 • (F q * Khalf q ^ 2) := by
  rw [F_mul_K, smul_smul, ← mul_pow, Units.inv_mul, one_pow, one_smul]

/-- `E F - F E = (q - q⁻¹)⁻¹ (K - K⁻¹)` in `Ũ_q sl₂`, for `K = (K^{1/2})²` and
`K⁻¹ = (K^{-1/2})²`. -/
theorem E_mul_F_sub_F_mul_E :
    E q * F q - F q * E q =
      ⅟((q : R) - ((q⁻¹ : Rˣ) : R)) • (Khalf q ^ 2 - KhalfInv q ^ 2) := by
  rw [← mk_Lhalf, E, F, Khalf, ← map_mul, ← map_mul, ← map_sub, ← map_pow, ← map_pow,
    ← map_sub, ← map_smul, quantumSlTwo.E_mul_F_sub_F_mul_E]

/-! ### The universal property of `Ũ_q sl₂` -/

section lift

variable {B : Type v} [Ring B] [Algebra R B]

/-- The universal property of `Ũ_q sl₂`: elements `e`, `f`, `s`, `s'` of an `R`-algebra with
`s s' = 1 = s' s`, `e s = q⁻¹ s e`, `f s = q s f` and `e f - f e = (q - q⁻¹)⁻¹ (s² - s'²)` are
the images of `E`, `F`, `K^{1/2}`, `K^{-1/2}` under an algebra map. -/
noncomputable def lift (e f s s' : B) (h₁ : s * s' = 1) (h₂ : s' * s = 1)
    (h₃ : e * s = ((q⁻¹ : Rˣ) : R) • (s * e)) (h₄ : f * s = (q : R) • (s * f))
    (h₅ : e * f - f * e = ⅟((q : R) - ((q⁻¹ : Rˣ) : R)) • (s ^ 2 - s' ^ 2)) :
    Reduced q →ₐ[R] B :=
  RingQuot.liftAlgHom R ⟨quantumSlTwo.lift q s s' s' s e f h₁ h₂ h₂ h₁ (h₁.trans h₂.symm) h₃
    (by simpa using mul_inv_of_mul_eq_smul q⁻¹ h₁ h₂ h₃) h₄
    (mul_inv_of_mul_eq_smul q h₁ h₂ h₄) h₅, by
    rintro a b ⟨rfl, rfl⟩
    rw [boundary, map_mul, map_one, quantumSlTwo.lift_KhalfInv, quantumSlTwo.lift_LhalfInv]
    exact h₂⟩

variable (e f s s' : B) (h₁ : s * s' = 1) (h₂ : s' * s = 1)
  (h₃ : e * s = ((q⁻¹ : Rˣ) : R) • (s * e)) (h₄ : f * s = (q : R) • (s * f))
  (h₅ : e * f - f * e = ⅟((q : R) - ((q⁻¹ : Rˣ) : R)) • (s ^ 2 - s' ^ 2))

/-- The lift, on the class of an element of `D_qB`. -/
theorem lift_mk (x : Double q) :
    lift q e f s s' h₁ h₂ h₃ h₄ h₅ (mk q x) =
      quantumSlTwo.lift q s s' s' s e f h₁ h₂ h₂ h₁ (h₁.trans h₂.symm) h₃
        (by simpa using mul_inv_of_mul_eq_smul q⁻¹ h₁ h₂ h₃) h₄
        (mul_inv_of_mul_eq_smul q h₁ h₂ h₄) h₅ x :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ x

/-- The lift sends `E` to `e`. -/
@[simp]
theorem lift_E : lift q e f s s' h₁ h₂ h₃ h₄ h₅ (E q) = e := by
  rw [E, lift_mk, quantumSlTwo.lift_E]

/-- The lift sends `F` to `f`. -/
@[simp]
theorem lift_F : lift q e f s s' h₁ h₂ h₃ h₄ h₅ (F q) = f := by
  rw [F, lift_mk, quantumSlTwo.lift_F]

/-- The lift sends `K^{1/2}` to `s`. -/
@[simp]
theorem lift_Khalf : lift q e f s s' h₁ h₂ h₃ h₄ h₅ (Khalf q) = s := by
  rw [Khalf, lift_mk, quantumSlTwo.lift_Khalf]

/-- The lift sends `K^{-1/2}` to `s'`. -/
@[simp]
theorem lift_KhalfInv : lift q e f s s' h₁ h₂ h₃ h₄ h₅ (KhalfInv q) = s' := by
  rw [KhalfInv, lift_mk, quantumSlTwo.lift_KhalfInv]

variable {q} in
/-- Two algebra maps out of `Ũ_q sl₂` that agree on `E`, `F` and `K^{1/2}` are equal. -/
theorem algHom_ext {φ ψ : Reduced q →ₐ[R] B} (hE : φ (E q) = ψ (E q))
    (hF : φ (F q) = ψ (F q)) (hK : φ (Khalf q) = ψ (Khalf q)) : φ = ψ := by
  have hKinv : φ (KhalfInv q) = ψ (KhalfInv q) := by
    calc φ (KhalfInv q) = φ (KhalfInv q) * (ψ (Khalf q) * ψ (KhalfInv q)) := by
          rw [← map_mul, Khalf_mul_KhalfInv, map_one, mul_one]
      _ = φ (KhalfInv q) * φ (Khalf q) * ψ (KhalfInv q) := by rw [hK, mul_assoc]
      _ = ψ (KhalfInv q) := by rw [← map_mul, KhalfInv_mul_Khalf, map_one, one_mul]
  apply RingQuot.ringQuot_ext' R
  refine quantumSlTwo.algHom_ext hK hKinv ?_ ?_ hE hF
  · change φ (mk q (Lhalf q)) = ψ (mk q (Lhalf q))
    rw [mk_Lhalf]
    exact hKinv
  · change φ (mk q (LhalfInv q)) = ψ (mk q (LhalfInv q))
    rw [mk_LhalfInv]
    exact hK

end lift

end Reduced

end quantumSlTwo

end SlTwoDouble

end QuantumGroup
