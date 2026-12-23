import Canon.Lemmas.StatementNotions.WebsterWilliamson.GradedEndomorphisms
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Inductions

/-!
# Polynomials in endomorphisms of positive degree

Criteria for an algebra map from a polynomial ring to be injective or surjective, by induction on
the number of variables.  The target is the algebra of endomorphisms of all degrees of an object
that has no endomorphisms of negative degree.
-/

open CategoryTheory DirectSum

noncomputable section

namespace StatementNotions.WebsterWilliamson

attribute [local instance] endGRing endGAlgebra

open scoped IsMulCommutative in
/-- Commuting elements of an algebra are the values of an algebra map on the variables. -/
theorem exists_algHom_of_commute {k σ A : Type*} [CommRing k] [Ring A] [Algebra k A] {c : σ → A}
    (h : ∀ i j, Commute (c i) (c j)) : ∃ φ : MvPolynomial σ k →ₐ[k] A, ∀ i, φ (.X i) = c i := by
  have := Algebra.isMulCommutative_adjoin k (s := Set.range c)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact h i j)
  exact ⟨(Algebra.adjoin k (Set.range c)).val.comp
    (MvPolynomial.aeval fun i ↦ ⟨c i, Algebra.subset_adjoin ⟨i, rfl⟩⟩), fun i ↦ by simp⟩

/-- A polynomial without the first variable. -/
theorem finSuccEquiv_rename_succ {k : Type*} [CommRing k] {N : ℕ} (f : MvPolynomial (Fin N) k) :
    MvPolynomial.finSuccEquiv k N (MvPolynomial.rename Fin.succ f) = Polynomial.C f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [MvPolynomial.finSuccEquiv_apply]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf, MvPolynomial.finSuccEquiv_X_succ]

/-- An algebra map on polynomials is injective if it is so modulo a variable that is no zero
divisor. -/
theorem injective_of_quotient {k A B : Type*} [CommRing k] [Ring A] [Ring B] [Algebra k A]
    [Algebra k B] {N : ℕ} {φ : MvPolynomial (Fin (N + 1)) k →ₐ[k] A} {q : A →ₐ[k] B}
    (hq : Function.Injective fun f ↦ q (φ (MvPolynomial.rename Fin.succ f))) (h₀ : q (φ (.X 0)) = 0)
    (h : ∀ a, φ (.X 0) * a = 0 → a = 0) : Function.Injective φ := by
  let ψ := MvPolynomial.finSuccEquiv k N
  have key (f : MvPolynomial (Fin (N + 1)) k) (hf : φ f = 0) :
      (ψ f).coeff 0 = 0 ∧ φ (ψ.symm (ψ f).divX) = 0 := by
    have hF : .X 0 * ψ.symm (ψ f).divX + MvPolynomial.rename Fin.succ ((ψ f).coeff 0) = f := by
      apply ψ.injective
      rw [map_add, map_mul, finSuccEquiv_rename_succ, MvPolynomial.finSuccEquiv_X_zero,
        AlgEquiv.apply_symm_apply, Polynomial.X_mul_divX_add]
    rw [← hF, map_add, map_mul] at hf
    have hf₀ : (ψ f).coeff 0 = 0 := by
      apply hq
      have := congrArg q hf
      rw [map_add, map_mul, h₀, zero_mul, zero_add, map_zero] at this
      simp [this]
    rw [hf₀, map_zero, map_zero, add_zero] at hf
    exact ⟨hf₀, h _ hf⟩
  have hc (n : ℕ) (f : MvPolynomial (Fin (N + 1)) k) (hf : φ f = 0) : (ψ f).coeff n = 0 := by
    induction n generalizing f with
    | zero => exact (key f hf).1
    | succ n ih =>
      rw [← Polynomial.coeff_divX, ← ψ.apply_symm_apply (ψ f).divX]
      exact ih _ (key f hf).2
  refine (injective_iff_map_eq_zero φ).2 fun f hf ↦ ψ.injective ?_
  rw [map_zero]
  exact Polynomial.ext fun n ↦ hc n f hf

/-- The values of a family indexed by one element commute. -/
theorem commute_of_subsingleton {ι A : Type*} [Mul A] [Subsingleton ι] (f : ι → A) (i j : ι) :
    Commute (f i) (f j) := by
  rw [Subsingleton.elim i j]

/-- Two elements that commute up to scalars commute if they do so after suitable maps. -/
theorem commute_of_algHom {k A B : Type*} [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    {x y : A} {s t : k} (h : x * y = y * (s • x + t • y)) (e : MvPolynomial (Fin 1) k ≃ₐ[k] B)
    {f g : A →ₐ[k] B} (hf : f x = 0) (hf' : f y = e (.X 0)) (hg : g x = e (.X 0))
    (hg' : g y = e (.X 0)) : Commute x y := by
  have he (r : k) (hr : e (.X 0) * r • e (.X 0) = 0) : r = 0 := by
    rw [← map_smul, ← map_mul, map_eq_zero_iff e e.injective] at hr
    simpa using congrArg (MvPolynomial.aeval fun _ ↦ (1 : k)) hr
  have ht : t = 0 := he t (by
    have := congrArg f h
    rw [map_mul, hf, zero_mul, map_mul, map_add, map_smul, map_smul, hf, hf'] at this
    simpa using this.symm)
  have hs : s - 1 = 0 := he _ (by
    have := congrArg g h
    rw [ht, zero_smul, add_zero, map_mul, map_mul, map_smul, hg, hg'] at this
    rw [sub_smul, one_smul, mul_sub, this, sub_self])
  rw [Commute, SemiconjBy, h, ht, sub_eq_zero.1 hs, zero_smul, add_zero, one_smul]

section Graded

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] {X : C}

/-- The components of a product with a homogeneous element. -/
theorem directSum_mul_apply {l m n : ℤ} (h : l + m = n) (c : ShiftedHom X X l)
    (a : ⨁ n : ℤ, ShiftedHom X X n) :
    (DirectSum.of (fun n ↦ ShiftedHom X X n) l c * a) n = (a m).comp c h := by
  subst h
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp [mul_add, ha, hb]
  | of j b =>
    rw [DirectSum.of_mul_of]
    obtain rfl | hj := eq_or_ne j m
    · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
      rfl
    · rw [DirectSum.of_eq_of_ne _ _ _ (by lia), DirectSum.of_eq_of_ne _ _ _ (by lia)]
      simp

/-- An algebra generated by homogeneous elements is homogeneous. -/
theorem of_apply_mem_range {k σ : Type*} [CommRing k] [Linear k C]
    [∀ n : ℤ, (shiftFunctor C n).Linear k] {d : ℤ} {c : σ → ShiftedHom X X d}
    {φ : MvPolynomial σ k →ₐ[k] ⨁ n : ℤ, ShiftedHom X X n}
    (hφ : ∀ i, φ (.X i) = DirectSum.of (fun n ↦ ShiftedHom X X n) d (c i)) (f : MvPolynomial σ k)
    (n : ℤ) : DirectSum.of (fun n ↦ ShiftedHom X X n) n (φ f n) ∈ φ.range := by
  induction f using MvPolynomial.induction_on generalizing n with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, DirectSum.algebraMap_apply]
    obtain rfl | hn := eq_or_ne n 0
    · rw [DirectSum.of_eq_same, ← DirectSum.algebraMap_apply]
      exact φ.range.algebraMap_mem r
    · rw [DirectSum.of_eq_of_ne _ _ _ hn, map_zero]
      exact zero_mem _
  | add f g hf hg =>
    rw [map_add, DirectSum.add_apply, map_add]
    exact add_mem (hf n) (hg n)
  | mul_X f i hf =>
    have h : DirectSum.of (fun n ↦ ShiftedHom X X n) n (φ (f * .X i) n) =
        φ (.X i) * DirectSum.of (fun n ↦ ShiftedHom X X n) (n - d) (φ f (n - d)) := by
      rw [mul_comm, map_mul, hφ, directSum_mul_apply (add_sub_cancel d n), directSum_of_comp]
    exact h ▸ mul_mem (AlgHom.mem_range_self _ _) (hf _)

/-- An algebra map on polynomials is surjective if it is so modulo the image of a variable of
positive degree. -/
theorem surjective_of_quotient {k σ B : Type*} [CommRing k] [Linear k C]
    [∀ n : ℤ, (shiftFunctor C n).Linear k] [Ring B] [Algebra k B]
    (hC : ∀ n : ℤ, n < 0 → ∀ a : ShiftedHom X X n, a = 0) {c : σ → ShiftedHom X X (2 : ℤ)}
    {φ : MvPolynomial σ k →ₐ[k] ⨁ n : ℤ, ShiftedHom X X n}
    (hφ : ∀ i, φ (.X i) = DirectSum.of (fun n ↦ ShiftedHom X X n) 2 (c i))
    {q : (⨁ n : ℤ, ShiftedHom X X n) →ₐ[k] B} (hq : ∀ a, ∃ f, q (φ f) = q a) (i : σ)
    (hc : ∀ a, q a = 0 → ∀ n : ℤ, ∃ d : ShiftedHom X X (n - 2),
      a n = d.comp (c i) (add_sub_cancel 2 n)) : Function.Surjective φ := by
  have key (m : ℕ) (n : ℤ) (hn : n < m) (a : ShiftedHom X X n) :
      DirectSum.of (fun n ↦ ShiftedHom X X n) n a ∈ φ.range := by
    induction m generalizing n with
    | zero =>
      rw [hC n hn a, map_zero]
      exact zero_mem _
    | succ m ih =>
      obtain ⟨f, hf⟩ := hq (DirectSum.of (fun n ↦ ShiftedHom X X n) n a)
      obtain ⟨d, hd⟩ := hc (DirectSum.of (fun n ↦ ShiftedHom X X n) n a - φ f)
        (by rw [map_sub, hf, sub_self]) n
      have ha : DirectSum.of (fun n ↦ ShiftedHom X X n) n a =
          φ (.X i) * DirectSum.of (fun n ↦ ShiftedHom X X n) (n - 2) d +
            DirectSum.of (fun n ↦ ShiftedHom X X n) n (φ f n) := by
        rw [hφ, ← directSum_of_comp (add_sub_cancel 2 n), ← hd, DirectSum.sub_apply,
          DirectSum.of_eq_same, map_sub, sub_add_cancel]
      rw [ha]
      exact add_mem (mul_mem (AlgHom.mem_range_self φ (.X i)) (ih _ (by lia) d))
        (of_apply_mem_range hφ f n)
  intro a
  have ha : a ∈ φ.range := by
    induction a using DirectSum.induction_on with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | of n a => exact key (n + 1).toNat n (by lia) a
  exact ha

variable {D : Type*} [Category* D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] {k : Type*} [CommRing k] [Linear k C] [Linear k D]
  [∀ n : ℤ, (shiftFunctor C n).Linear k] [∀ n : ℤ, (shiftFunctor D n).Linear k]

/-- The components of the image of an endomorphism under a functor. -/
theorem transportHom_apply (F : C ⥤ D) [F.CommShift ℤ] [F.Additive] [F.Linear k] {Y : D}
    (e : F.obj X ≅ Y) (a : ⨁ n : ℤ, ShiftedHom X X n) (n : ℤ) :
    transportHom k F e a n = transport F e (a n) := by
  induction a using DirectSum.induction_on with
  | zero => exact (transportLinear k F e n).map_zero.symm
  | add a b ha hb =>
    rw [map_add, DirectSum.add_apply, ha, hb]
    exact ((transportLinear k F e n).map_add _ _).symm
  | of m a =>
    rw [transportHom_of]
    obtain rfl | h := eq_or_ne n m
    · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ h, DirectSum.of_eq_of_ne _ _ _ h]
      exact (transportLinear k F e n).map_zero.symm

end Graded

end StatementNotions.WebsterWilliamson
