import Canon.Lemmas.MainEquivalence.Koszul.CochainOrder
import Canon.Lemmas.MainEquivalence.Koszul.PolynomialModule
import Canon.Lemmas.MainEquivalence.Koszul.PolynomialVariable
import Mathlib.Algebra.Module.Rat
import Mathlib.Data.Finsupp.Fin

/-!
# Polynomials and locally nilpotent elements

Let elements `s_i` of a ring act locally nilpotently on the cohomology of a Koszul complex over a
module `M`. Then the operators `s_i + ∂/∂t_i` may be added to the complex over `M[t_i]`.
-/

noncomputable section

namespace MvPolynomialModule

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] {d : ℕ}

variable (A M d) in
/-- The polynomials without the first variable. -/
def consZero : MvPolynomialModule (Fin d) M →ₗ[A] MvPolynomialModule (Fin (d + 1)) M :=
  Finsupp.lmapDomain M A (Finsupp.cons 0)

variable (A M d) in
/-- The value of a polynomial at zero for the first variable. -/
def atZero : MvPolynomialModule (Fin (d + 1)) M →ₗ[A] MvPolynomialModule (Fin d) M :=
  Finsupp.lsum A fun a => if a 0 = 0 then Finsupp.lsingle a.tail else 0

variable (A M d) in
/-- The integral with respect to the first variable. -/
def int [Module ℚ M] : Module.End A (MvPolynomialModule (Fin (d + 1)) M) :=
  Finsupp.lsum A fun a => (a 0 + 1 : ℚ)⁻¹ • Finsupp.lsingle (a + Finsupp.single 0 1)

@[simp]
theorem consZero_single (a : Fin d →₀ ℕ) (m : M) :
    consZero A M d (Finsupp.single a m) = Finsupp.single (a.cons 0) m :=
  Finsupp.mapDomain_single

@[simp]
theorem atZero_single (a : Fin (d + 1) →₀ ℕ) (m : M) :
    atZero A M d (Finsupp.single a m) = if a 0 = 0 then Finsupp.single a.tail m else 0 := by
  simp only [atZero, Finsupp.lsum_single]
  split_ifs <;> simp

@[simp]
theorem int_single [Module ℚ M] (a : Fin (d + 1) →₀ ℕ) (m : M) :
    int A M d (Finsupp.single a m) =
      Finsupp.single (a + Finsupp.single 0 1) ((a 0 + 1 : ℚ)⁻¹ • m) := by
  simp [int]

theorem atZero_consZero (x : MvPolynomialModule (Fin d) M) :
    atZero A M d (consZero A M d x) = x :=
  LinearMap.congr_fun (f := atZero A M d ∘ₗ consZero A M d) (g := .id)
    (Finsupp.lhom_ext fun a m => by simp) x

theorem atZero_int [Module ℚ M] (x : MvPolynomialModule (Fin (d + 1)) M) :
    atZero A M d (int A M d x) = 0 :=
  LinearMap.congr_fun (f := atZero A M d ∘ₗ int A M d) (g := 0)
    (Finsupp.lhom_ext fun a m => by simp) x

theorem der_consZero (x : MvPolynomialModule (Fin d) M) :
    der A M 0 (consZero A M d x) = 0 :=
  LinearMap.congr_fun (f := der A M 0 ∘ₗ consZero A M d) (g := 0)
    (Finsupp.lhom_ext fun a m => by simp) x

theorem der_int [Module ℚ M] (x : MvPolynomialModule (Fin (d + 1)) M) :
    der A M 0 (int A M d x) = x :=
  LinearMap.congr_fun (f := der A M 0 ∘ₗ int A M d) (g := .id) (Finsupp.lhom_ext fun a m => by
    have h1 : (a 0 + 1) • (a 0 + 1 : ℚ)⁻¹ • m = m := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_succ, mul_inv_cancel₀ (by positivity),
        one_smul]
    simp [h1]) x

theorem int_der_add [Module ℚ M] (x : MvPolynomialModule (Fin (d + 1)) M) :
    int A M d (der A M 0 x) + consZero A M d (atZero A M d x) = x := by
  refine LinearMap.congr_fun (f := int A M d ∘ₗ der A M 0 + consZero A M d ∘ₗ atZero A M d)
    (g := .id) (Finsupp.lhom_ext fun a m => ?_) x
  by_cases ha : a 0 = 0
  · have h1 : a.tail.cons 0 = a := by rw [← ha, Finsupp.cons_tail]
    simp [ha, h1]
  · have h1 : a - Finsupp.single 0 1 + Finsupp.single 0 1 = a :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 ha))
    have h2 : ((a 0 - 1 : ℕ) + 1 : ℚ) = a 0 := by
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 ha)]
    have h3 : ((a 0 : ℚ)⁻¹) • a 0 • m = m := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 ha), one_smul]
    simp [ha, h1, h2, h3]

theorem exists_der_pow_eq_zero {ι : Type*} (i : ι) (x : MvPolynomialModule ι M) :
    ∃ k, (der A M i ^ k) x = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hy
    refine ⟨k + l, ?_⟩
    rw [map_add, pow_add, Module.End.mul_apply _ _ y, hl, map_zero, ← pow_add, add_comm k l,
      pow_add, Module.End.mul_apply, hk, map_zero, add_zero]
  | single a m =>
    refine ⟨a i + 1, ?_⟩
    induction h : a i generalizing a m with
    | zero => simp [h]
    | succ k ih => rw [pow_succ, Module.End.mul_apply, der_single, ih _ _ (by simp [h])]

variable [Module ℚ M]

variable (A M d) in
/-- The endomorphisms that come from one of the polynomials without the first variable. -/
structure Extends (F : Module.End A (MvPolynomialModule (Fin (d + 1)) M))
    (G : Module.End A (MvPolynomialModule (Fin d) M)) : Prop where
  atZero : atZero A M d ∘ₗ F = G ∘ₗ atZero A M d
  consZero : consZero A M d ∘ₗ G = F ∘ₗ consZero A M d
  der : der A M 0 ∘ₗ F = F ∘ₗ der A M 0
  int : int A M d ∘ₗ F = F ∘ₗ int A M d

theorem extends_coeffs (g : Module.End A M) : Extends A M d (coeffs g) (coeffs g) where
  atZero := Finsupp.lhom_ext fun a m => by
    simp only [LinearMap.comp_apply, coeffs_single, atZero_single]
    split_ifs <;> simp
  consZero := Finsupp.lhom_ext fun a m => by simp
  der := (commute_coeffs_der g 0).symm.eq
  int := Finsupp.lhom_ext fun a m => by simp [map_rat_smul]

theorem extends_der (i : Fin d) : Extends A M d (der A M i.succ) (der A M i) where
  atZero := Finsupp.lhom_ext fun a m => by
    have h1 : (a - Finsupp.single i.succ 1).tail = a.tail - Finsupp.single i 1 := by
      ext j
      simp [Finsupp.tail_apply, Finsupp.single_apply]
    have h2 : (a - Finsupp.single i.succ 1 : Fin (d + 1) →₀ ℕ) 0 = a 0 := by simp
    rw [LinearMap.comp_apply, LinearMap.comp_apply, der_single, atZero_single, atZero_single, h1,
      h2]
    split_ifs
    · rw [der_single, Finsupp.tail_apply]
    · rw [map_zero]
  consZero := Finsupp.lhom_ext fun a m => by
    have h1 : (a - Finsupp.single i 1).cons 0 = a.cons 0 - Finsupp.single i.succ 1 := by
      ext j
      induction j using Fin.cases <;> simp [Finsupp.single_apply]
    simp [h1]
  der := (commute_der 0 i.succ).eq
  int := Finsupp.lhom_ext fun a m => by
    have h1 : a - Finsupp.single i.succ 1 + Finsupp.single 0 1 =
        a + Finsupp.single 0 1 - Finsupp.single i.succ 1 := by
      ext j
      induction j using Fin.cases <;> simp [Finsupp.single_apply]
    have h2 : (a - Finsupp.single i.succ 1 : Fin (d + 1) →₀ ℕ) 0 = a 0 := by simp
    have h3 : (a + Finsupp.single 0 1 : Fin (d + 1) →₀ ℕ) i.succ = a i.succ := by simp
    rw [LinearMap.comp_apply, LinearMap.comp_apply, der_single, int_single, int_single, der_single,
      h1, h2, h3, smul_comm]

theorem Extends.add {F F' : Module.End A (MvPolynomialModule (Fin (d + 1)) M)}
    {G G' : Module.End A (MvPolynomialModule (Fin d) M)} (h : Extends A M d F G)
    (h' : Extends A M d F' G') : Extends A M d (F + F') (G + G') where
  atZero := by rw [LinearMap.comp_add, h.atZero, h'.atZero, LinearMap.add_comp]
  consZero := by rw [LinearMap.comp_add, h.consZero, h'.consZero, LinearMap.add_comp]
  der := by rw [LinearMap.comp_add, h.der, h'.der, LinearMap.add_comp]
  int := by rw [LinearMap.comp_add, h.int, h'.int, LinearMap.add_comp]

end MvPolynomialModule

namespace Koszul

open MvPolynomialModule

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] [Module ℚ M] {n d : ℕ}

/-- **Locally nilpotent elements.** -/
theorem nonempty_cohomologyEquiv_polynomial (g : Fin n → Module.End A M) (s : Fin d → A)
    (hs : ∀ i l, ∀ x : Cohomology g l, ∃ k, s i ^ k • x = 0) (l : ℤ) :
    Nonempty (Cohomology (Fin.append (fun i => coeffs (algebraMap A _ (s i)) + der A M i)
      fun i => coeffs (g i)) l ≃ₗ[A] Cohomology g l) := by
  induction d generalizing l with
  | zero =>
    let e : Fin n ≃ Fin (0 + n) := finCongr (by omega)
    have h1 : (Fin.append (fun i => coeffs (algebraMap A _ (s i)) + der A M i)
        fun i => coeffs (g i)) ∘ e = fun i => coeffs (g i) := funext fun i => by
      have h2 : e i = Fin.natAdd 0 i := Fin.ext (Nat.zero_add _).symm
      rw [Function.comp_apply, h2, Fin.append_right]
    refine ⟨cohomologyReorder e _ l ≪≫ₗ ?_⟩
    rw [h1]
    exact cohomologyCongr (Finsupp.uniqueLinearEquiv A M 0) (fun i x => coeffs_apply _ _ _) l
  | succ d ih =>
    let f := Fin.append (fun i => coeffs (algebraMap A _ (s i)) + der A M i) fun i => coeffs (g i)
    let f' := Fin.append (fun i : Fin d => coeffs (algebraMap A _ (s i.succ)) + der A M i)
      fun i => coeffs (g i)
    let e : Fin (d + n + 1) ≃ Fin (d + 1 + n) := finCongr (by omega)
    have hf (i : Fin (d + n)) : Extends A M d (f (e i.succ)) (f' i) := by
      induction i using Fin.addCases with
      | left i =>
        have h1 : e (Fin.castAdd n i).succ = Fin.castAdd n i.succ := rfl
        simp only [f, f', h1, Fin.append_left]
        exact (extends_coeffs _).add (extends_der i)
      | right i =>
        have h1 : e (Fin.natAdd d i).succ = Fin.natAdd (d + 1) i :=
          Fin.ext (by simp [e]; omega)
        simp only [f, f', h1, Fin.append_right]
        exact extends_coeffs _
    have h1 (i : Fin (d + n)) (x) : atZero A M d ((f ∘ e) i.succ x) = f' i (atZero A M d x) :=
      LinearMap.congr_fun (hf i).atZero x
    have h2 (i : Fin (d + n)) (x) : consZero A M d (f' i x) = (f ∘ e) i.succ (consZero A M d x) :=
      LinearMap.congr_fun (hf i).consZero x
    have h3 (i : Fin (d + n)) (x) : der A M 0 ((f ∘ e) i.succ x) = (f ∘ e) i.succ (der A M 0 x) :=
      LinearMap.congr_fun (hf i).der x
    have h4 (i : Fin (d + n)) (x) : int A M d ((f ∘ e) i.succ x) = (f ∘ e) i.succ (int A M d x) :=
      LinearMap.congr_fun (hf i).int x
    have key : Nonempty (Cohomology (f ∘ e) l ≃ₗ[A] Cohomology f' l) := by
      refine nonempty_cohomologyEquiv_of_variable (s := s 0) (fun x => ?_) h1 h2 h3 h4
        atZero_consZero atZero_int der_consZero der_int int_der_add (exists_der_pow_eq_zero 0)
        (fun l x => ?_) l
      · have h5 : (f ∘ e) 0 = coeffs (algebraMap A _ (s 0)) + der A M 0 :=
          Fin.append_left _ _ (0 : Fin (d + 1))
        rw [h5, LinearMap.add_apply]
        exact congrArg (· + _) (Finsupp.ext fun a => coeffs_apply _ _ _)
      · obtain ⟨e₁⟩ := ih (fun i => s i.succ) (fun i => hs i.succ) l
        obtain ⟨k, hk⟩ := hs 0 l (e₁ x)
        exact ⟨k, e₁.injective (by rw [map_smul, hk, map_zero])⟩
    obtain ⟨e₁⟩ := ih (fun i => s i.succ) (fun i => hs i.succ) l
    obtain ⟨e₂⟩ := key
    exact ⟨cohomologyReorder e f l ≪≫ₗ e₂ ≪≫ₗ e₁⟩

end Koszul

end
