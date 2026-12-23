import Canon.RingTheory.ModuleOrder
import Canon.Lemmas.RingTheory.ModuleOrder
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Orders of modules, ring isomorphisms and the zero module

An isomorphism of rings `σ : R ≃+* S` together with a `σ`-semilinear additive isomorphism from an
`R`-module `M` to an `S`-module `N` carries the presentation matrices of `M` to those of `N`, by
applying `σ` to the entries. Hence it carries the orders of `M` to the orders of `N`. With the
identity of `R` this says that linearly equivalent modules have the same orders.

A module with one element is presented by the empty matrix, so its orders are the units.

Over the integral Laurent polynomials, a module that is infinite cyclic as an abelian group and on
which `T` acts trivially is the quotient of the ring by the ideal of `T - 1`, so `T - 1` is an
order of it.
-/

namespace Module

variable {R S M N : Type*} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N]

/-- A presentation matrix of `M` over `R` becomes one of `N` over `S` when a ring isomorphism
`σ : R ≃+* S` is applied to its entries, for every additive isomorphism `e : M ≃+ N` that is
semilinear with respect to `σ`. -/
theorem IsPresentationMatrix.map_ringEquiv (σ : R ≃+* S) (e : M ≃+ N)
    (he : ∀ (a : R) (x : M), e (a • x) = σ a • e x) {s r : ℕ} {P : Matrix (Fin s) (Fin r) R}
    (hP : IsPresentationMatrix R M P) : IsPresentationMatrix S N (P.map σ) := by
  obtain ⟨p, hp, hker⟩ := hP
  refine ⟨{ toFun := fun v => e (p (fun i => σ.symm (v i)))
            map_add' := fun v w => ?_
            map_smul' := fun b v => ?_ }, ?_, ?_⟩
  · have : (fun i => σ.symm ((v + w) i)) = (fun i => σ.symm (v i)) + fun i => σ.symm (w i) := by
      ext i; simp
    rw [this, map_add, map_add]
  · have : (fun i => σ.symm ((b • v) i)) = σ.symm b • fun i => σ.symm (v i) := by
      ext i; simp
    rw [this, map_smul, he]
    simp
  · intro y
    obtain ⟨v, hv⟩ := hp (e.symm y)
    refine ⟨fun i => σ (v i), ?_⟩
    simp [hv]
  · ext v
    simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mem_range,
      Matrix.mulVecLin_apply]
    rw [EmbeddingLike.map_eq_zero_iff, ← LinearMap.mem_ker, hker]
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨fun j => σ (w j), ?_⟩
      ext i
      have h2 := RingHom.map_mulVec (σ : R →+* S) P w i
      simp only [RingEquiv.coe_toRingHom] at h2
      rw [congrFun hw i, RingEquiv.apply_symm_apply] at h2
      rw [h2]
      rfl
    · rintro ⟨w, hw⟩
      refine ⟨fun j => σ.symm (w j), ?_⟩
      ext i
      have h2 := RingHom.map_mulVec (σ : R →+* S) P (fun j => σ.symm (w j)) i
      simp only [RingEquiv.coe_toRingHom] at h2
      have h3 : ((fun x => σ x) ∘ fun j => σ.symm (w j)) = w := by
        ext j; simp
      apply σ.injective
      rw [RingEquiv.apply_symm_apply, ← hw, h2]
      exact congrFun (congrArg _ h3) i

/-- Divisibility of all maximal minors of all presentation matrices is carried along a ring
isomorphism `σ : R ≃+* S` and a `σ`-semilinear additive isomorphism of modules. -/
theorem DvdMinors.map_ringEquiv (σ : R ≃+* S) (e : M ≃+ N)
    (he : ∀ (a : R) (x : M), e (a • x) = σ a • e x) {d : R} (hd : DvdMinors R M d) :
    DvdMinors S N (σ d) := by
  intro s r P hP c
  have he' : ∀ (b : S) (y : N), e.symm (b • y) = σ.symm b • e.symm y := by
    intro b y
    apply e.injective
    rw [he]
    simp
  have hP' := hP.map_ringEquiv σ.symm e.symm he'
  have h := hd s r _ hP' c
  have h2 : ((P.map σ.symm).submatrix id c).det = σ.symm (P.submatrix id c).det := by
    rw [← RingEquiv.coe_toRingHom, RingHom.map_det]
    rfl
  rw [h2] at h
  have h3 := map_dvd σ h
  rwa [RingEquiv.apply_symm_apply] at h3

/-- Orders of modules are carried along a ring isomorphism `σ : R ≃+* S` and a `σ`-semilinear
additive isomorphism of modules. -/
theorem IsOrderB.map_ringEquiv (σ : R ≃+* S) (e : M ≃+ N)
    (he : ∀ (a : R) (x : M), e (a • x) = σ a • e x) {d : R} (hd : IsOrderB R M d) :
    IsOrderB S N (σ d) := by
  have he' : ∀ (b : S) (y : N), e.symm (b • y) = σ.symm b • e.symm y := by
    intro b y
    apply e.injective
    rw [he]
    simp
  refine ⟨hd.1.map_ringEquiv σ e he, fun c hc => ?_⟩
  have h := hd.2 _ (hc.map_ringEquiv σ.symm e.symm he')
  have h3 := map_dvd σ h
  rwa [RingEquiv.apply_symm_apply] at h3

/-- An element `d` is an order of `M` exactly when `σ d` is an order of `N`, for a ring
isomorphism `σ : R ≃+* S` and a `σ`-semilinear additive isomorphism `e : M ≃+ N`. -/
theorem isOrder_ringEquiv_iff (σ : R ≃+* S) (e : M ≃+ N)
    (he : ∀ (a : R) (x : M), e (a • x) = σ a • e x) {d : R} :
    IsOrderB S N (σ d) ↔ IsOrderB R M d := by
  refine ⟨fun h => ?_, fun h => h.map_ringEquiv σ e he⟩
  have he' : ∀ (b : S) (y : N), e.symm (b • y) = σ.symm b • e.symm y := by
    intro b y
    apply e.injective
    rw [he]
    simp
  have h2 := h.map_ringEquiv σ.symm e.symm he'
  rwa [RingEquiv.symm_apply_apply] at h2

/-- Linearly equivalent modules have the same orders. -/
theorem IsOrderB.map_linearEquiv {M' : Type*} [AddCommGroup M'] [Module R M'] (e : M ≃ₗ[R] M')
    {d : R} (hd : IsOrderB R M d) : IsOrderB R M' d :=
  hd.map_ringEquiv (RingEquiv.refl R) e.toAddEquiv fun a x => by simp

/-- The element `1` is an order of every module with one element. -/
theorem IsOrderB.one_of_subsingleton [Subsingleton M] : IsOrderB R M 1 := by
  refine ⟨fun _ _ _ _ _ => one_dvd _, fun c hc => ?_⟩
  have hP : IsPresentationMatrix R M (0 : Matrix (Fin 0) (Fin 0) R) :=
    ⟨0, fun y => ⟨0, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
  have h := hc 0 0 0 hP (Function.Embedding.refl _)
  rwa [Matrix.det_fin_zero] at h

/-- Every order of a module with one element is a unit. -/
theorem IsOrderB.isUnit_of_subsingleton [Subsingleton M] {d : R} (hd : IsOrderB R M d) :
    IsUnit d := by
  have hP : IsPresentationMatrix R M (0 : Matrix (Fin 0) (Fin 0) R) :=
    ⟨0, fun y => ⟨0, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
  have h := hd.1 0 0 0 hP (Function.Embedding.refl _)
  rw [Matrix.det_fin_zero] at h
  exact isUnit_of_dvd_one h

/-- The orders of a module with one element are exactly the units. -/
theorem isOrder_iff_isUnit_of_subsingleton [Subsingleton M] {d : R} :
    IsOrderB R M d ↔ IsUnit d := by
  refine ⟨fun h => h.isUnit_of_subsingleton, fun h => ⟨fun _ _ _ _ _ => h.dvd, fun c hc => ?_⟩⟩
  have h1 : c ∣ 1 := IsOrderB.one_of_subsingleton.2 c hc
  exact h1.trans (one_dvd d)

section Laurent

open LaurentPolynomial

/-- Modulo `T - 1` every monomial `T ^ n` of the integral Laurent polynomials is `1`. -/
theorem mk_T_eq_one_of_span_T_sub_one (n : ℤ) :
    Ideal.Quotient.mk (Ideal.span {(T 1 - 1 : ℤ[T;T⁻¹])}) (T n) = 1 := by
  have h1 : Ideal.Quotient.mk (Ideal.span {(T 1 - 1 : ℤ[T;T⁻¹])}) (T 1) = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  induction n using Int.induction_on with
  | zero => rw [T_zero, map_one]
  | succ n ih => rw [T_add, map_mul, ih, h1, one_mul]
  | pred n ih =>
    have h2 : (T (-(n : ℤ) - 1) : ℤ[T;T⁻¹]) * T 1 = T (-(n : ℤ)) := by
      rw [← T_add]; congr 1; ring
    rw [← h2, map_mul, h1, mul_one] at ih
    exact ih

/-- Modulo `T - 1` an integral Laurent polynomial is the constant given by its value at
`T = 1`, the sum of its coefficients. -/
theorem mk_eq_mk_C_eval₂_one (f : ℤ[T;T⁻¹]) :
    Ideal.Quotient.mk (Ideal.span {(T 1 - 1 : ℤ[T;T⁻¹])}) f =
      Ideal.Quotient.mk _ (C (eval₂ (RingHom.id ℤ) 1 f)) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, map_add, map_add, map_add]
  | C_mul_T n a =>
    rw [map_mul, mk_T_eq_one_of_span_T_sub_one, mul_one, map_mul, eval₂_C, eval₂_T, one_zpow,
      Units.val_one, mul_one, RingHom.id_apply]

/-- A module over the integral Laurent polynomials that is infinite cyclic as an abelian group,
generated by an element fixed by `T`, has order `T - 1`: it is the quotient of the ring by the
ideal of `T - 1`. -/
theorem isOrder_T_sub_one_of_cyclic {A : Type*} [AddCommGroup A] [Module ℤ[T;T⁻¹] A] (a : A)
    (hT : (T 1 : ℤ[T;T⁻¹]) • a = a) (hspan : ∀ x : A, ∃ n : ℤ, x = n • a)
    (hfree : ∀ n : ℤ, n • a = 0 → n = 0) : IsOrderB ℤ[T;T⁻¹] A (T 1 - 1) := by
  have hle : Ideal.span {(T 1 - 1 : ℤ[T;T⁻¹])} ≤
      LinearMap.ker (LinearMap.toSpanSingleton ℤ[T;T⁻¹] A a) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    change (T 1 - 1 : ℤ[T;T⁻¹]) • a = 0
    rw [sub_smul, hT, one_smul, sub_self]
  let F : (ℤ[T;T⁻¹] ⧸ Ideal.span {(T 1 - 1 : ℤ[T;T⁻¹])}) →ₗ[ℤ[T;T⁻¹]] A :=
    Submodule.liftQ _ (LinearMap.toSpanSingleton ℤ[T;T⁻¹] A a) hle
  have hF : ∀ f : ℤ[T;T⁻¹], F (Ideal.Quotient.mk _ f) = f • a := fun f => rfl
  have hC : ∀ n : ℤ, (C n : ℤ[T;T⁻¹]) • a = n • a := by
    intro n
    rw [← Int.cast_smul_eq_zsmul ℤ[T;T⁻¹] n a]
    congr 1
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [mk_eq_mk_C_eval₂_one] at hy ⊢
    rw [hF, hC] at hy
    rw [hfree _ hy, map_zero, map_zero]
  have hsurj : Function.Surjective F := by
    intro x
    obtain ⟨n, rfl⟩ := hspan x
    exact ⟨Ideal.Quotient.mk _ (C n), by rw [hF, hC]⟩
  exact (isOrder_quotient_span_singleton (T 1 - 1 : ℤ[T;T⁻¹])).map_linearEquiv
    (LinearEquiv.ofBijective F ⟨hinj, hsurj⟩)

end Laurent

end Module
