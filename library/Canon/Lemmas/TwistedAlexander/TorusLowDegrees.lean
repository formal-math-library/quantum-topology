/-
The homology of `ℤ³` with coefficients `R[t^{±1}]` in degrees zero and one.
-/
import Canon.Lemmas.TwistedAlexander.Torus

/-!
# The homology of `ℤ³` with coefficients `R[t^{±1}]` in degrees zero and one

Let `G` be a commutative group, `ψ : G → ℤ` a homomorphism with `ψ(z) = 1` whose kernel `K` is
free abelian of finite rank (`TwistedAlexanderB.HasCyclicSeries`), and let `φ : G → ℤ` be
trivial on `K`, with `1 - t^{φ(z)}` not a zero divisor of `R[t^{±1}]`.  The homology of `K` with
trivial coefficients `R[t^{±1}]` has no torsion, so the Wang sequence breaks up: in every degree
`n`, the homology of `G` with coefficients `R[t^{±1}]`, on which `g` acts as multiplication by
`t^{φ(g)}`, is the quotient of `Hₙ(K; R[t^{±1}])` by `1 - t^{φ(z)}`
(`TwistedAlexanderB.exists_surjective_of_hasCyclicSeries_ker`).

The zeroth homology `H₀(K; R[t^{±1}])` is `R[t^{±1}]`
(`TwistedAlexanderB.nonempty_H0_equiv_one`), and for `K` of rank two the first homology
`H₁(K; R[t^{±1}])` is free of rank two
(`TwistedAlexanderB.nonempty_H1_equiv_of_hasCyclicSeries_two`).  So for `G = ℤ³`, the
fundamental group of the 3-torus, and `φ(a, b, c) = d a`, the zeroth homology is
`R[t^{±1}] / (1 - t^d)` (`TwistedAlexanderB.homology_int_cube_zero`) and the first homology is
the sum of two copies of it (`TwistedAlexanderB.homology_int_cube_one`): the twisted Alexander
polynomials of degree zero and one are `1 - t^d` and `(1 - t^d)²`.
-/

open scoped LaurentPolynomial

open LaurentPolynomial CategoryTheory

noncomputable section

namespace TwistedAlexanderB

variable (R : Type) [CommRing R]

/-- The zeroth homology of any group with coefficients `R[t^{±1}]` and trivial action is
`R[t^{±1}]`. -/
theorem nonempty_H0_equiv_one (G : Type) [Group G] :
    Nonempty (groupHomology (Rep.of (weightRep (R := R) (1 : G →* Multiplicative ℤ))) 0
      ≃ₗ[R[T;T⁻¹]] R[T;T⁻¹]) := by
  have h : ∀ g : G, (LinearMap.id : R[T;T⁻¹] →ₗ[R[T;T⁻¹]] R[T;T⁻¹]) ∘ₗ
      (Rep.of (weightRep (R := R) (1 : G →* Multiplicative ℤ))).ρ g = LinearMap.id := fun g =>
    LinearMap.ext fun a => by
      change weightRep (R := R) (1 : G →* Multiplicative ℤ) g a = a
      rw [weightRep_apply, MonoidHom.one_apply, toAdd_one, T_zero, one_mul]
  refine ⟨LinearEquiv.ofBijective (groupHomology.H0Lift _ LinearMap.id h)
    ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_,
      groupHomology.H0Lift_surjective _ _ h Function.surjective_id⟩⟩
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (groupHomology.H0π _)).1 inferInstance x
  rw [groupHomology.H0Lift_H0π] at hx
  obtain rfl : a = 0 := hx
  exact map_zero _

/-- Let `ψ(z) = 1`, let the kernel `K` of `ψ` have a series of length `r` and let `φ` be
trivial on `K`, with `1 - t^{φ(z)}` not a zero divisor.  Then in every degree `n` the homology
of `G` with coefficients `R[t^{±1}]`, on which `g` acts as multiplication by `t^{φ(g)}`, is the
quotient of the homology of `K` with trivial coefficients `R[t^{±1}]` by `1 - t^{φ(z)}`: there
is a surjective linear map whose kernel consists of the multiples of `1 - t^{φ(z)}`. -/
theorem exists_surjective_of_hasCyclicSeries_ker {G : Type} [CommGroup G]
    (φ ψ : G →* Multiplicative ℤ) {z : G} (hz : ψ z = Multiplicative.ofAdd 1) (r : ℕ)
    (hS : HasCyclicSeries r ψ.ker) (hφ : φ.comp ψ.ker.subtype = 1)
    (hc : ∀ a : R[T;T⁻¹], (1 - T (φ z).toAdd) * a = 0 → a = 0) (n : ℕ) :
    ∃ j : groupHomology (Rep.of (weightRep (R := R) (1 : ψ.ker →* Multiplicative ℤ))) n
        →ₗ[R[T;T⁻¹]] groupHomology (Rep.of (weightRep (R := R) φ)) n,
      Function.Surjective j ∧
        ∀ y, j y = 0 ↔ ∃ y', y = (1 - T (φ z).toAdd : R[T;T⁻¹]) • y' := by
  obtain ⟨-, -, iht⟩ := homology_of_hasCyclicSeries R r ψ.ker hS
  obtain ⟨j, b, hj0, hj, hb, hb'⟩ := exists_wang (R := R) φ ψ hz 1 hφ
  refine ⟨j n, ?_, hj n⟩
  cases n with
  | zero => exact hj0
  | succ m =>
    exact fun x => (hb m x).1 (iht _ hc m (b m x) ((hb' m (b m x)).1 ⟨x, rfl⟩))

/-- The first homology with trivial coefficients `R[t^{±1}]` of a commutative group with a
series of length two is free of rank two. -/
theorem nonempty_H1_equiv_of_hasCyclicSeries_two (K : Type) [CommGroup K]
    (hK : HasCyclicSeries 2 K) :
    Nonempty (groupHomology (Rep.of (weightRep (R := R) (1 : K →* Multiplicative ℤ))) 1
      ≃ₗ[R[T;T⁻¹]] (Fin 2 → R[T;T⁻¹])) := by
  obtain ⟨ψ, z, hz, hS⟩ := hK
  obtain ⟨-, ⟨e₁⟩, -⟩ := homology_of_hasCyclicSeries R 1 ψ.ker hS
  obtain ⟨e₀⟩ := nonempty_H0_equiv_one R ψ.ker
  obtain ⟨j, b, -, hj, hb, hb'⟩ := exists_wang (R := R) (1 : K →* Multiplicative ℤ) ψ hz 1
    (MonoidHom.one_comp _)
  have hc0 : (1 - T ((1 : K →* Multiplicative ℤ) z).toAdd : R[T;T⁻¹]) = 0 := by
    rw [MonoidHom.one_apply, toAdd_one, T_zero, sub_self]
  have hjinj : ∀ y, j 1 y = 0 → y = 0 := fun y h => by
    obtain ⟨y', rfl⟩ := (hj 1 y).1 h
    rw [hc0, zero_smul]
  obtain ⟨x₀, hx₀⟩ := (hb' 0 (e₀.symm 1)).2 (by rw [hc0, zero_smul])
  let Φ : (Fin 2 → R[T;T⁻¹]) →ₗ[R[T;T⁻¹]]
      groupHomology (Rep.of (weightRep (R := R) (1 : K →* Multiplicative ℤ))) 1 :=
    ((j 1) ∘ₗ e₁.symm.toLinearMap) ∘ₗ LinearMap.proj 0 +
      (LinearMap.toSpanSingleton R[T;T⁻¹] _ x₀) ∘ₗ LinearMap.proj 1
  have hΦ : ∀ v, Φ v = j 1 (e₁.symm (v 0)) + v 1 • x₀ := fun v => rfl
  have hbΦ : ∀ v, e₀ (b 0 (Φ v)) = v 1 := fun v => by
    rw [hΦ, map_add, (hb 0 _).2 ⟨_, rfl⟩, zero_add, map_smul, hx₀, map_smul,
      LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  refine ⟨(LinearEquiv.ofBijective Φ ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_,
    fun x => ?_⟩).symm⟩
  · have h1 : v 1 = 0 := by rw [← hbΦ v, hv, map_zero, map_zero]
    have h0 : v 0 = 0 := by
      rw [hΦ, h1, zero_smul, add_zero] at hv
      exact e₁.symm.injective ((hjinj _ hv).trans (map_zero _).symm)
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · obtain ⟨y, hy⟩ := (hb 0 (x - e₀ (b 0 x) • x₀)).1 (by
      rw [map_sub, map_smul, hx₀, ← map_smul, smul_eq_mul, mul_one,
        LinearEquiv.symm_apply_apply, sub_self])
    refine ⟨![e₁ y, e₀ (b 0 x)], ?_⟩
    rw [hΦ]
    change j 1 (e₁.symm (e₁ y)) + e₀ (b 0 x) • x₀ = x
    rw [LinearEquiv.symm_apply_apply, hy, sub_add_cancel]

/-- A surjective linear map from a free module of rank `s` whose kernel consists of the
multiples of `c` induces an isomorphism from the sum of `s` copies of `R / (c)`. -/
theorem nonempty_pi_quotient_equiv_of_surjective {A M N : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] [AddCommGroup N] [Module A N] {s : ℕ} (e : M ≃ₗ[A] (Fin s → A)) (c : A)
    (j : M →ₗ[A] N) (hj : Function.Surjective j) (hker : ∀ y, j y = 0 ↔ ∃ y', y = c • y') :
    Nonempty (N ≃ₗ[A] (Fin s → A ⧸ Ideal.span {c})) := by
  let f : (Fin s → A) →ₗ[A] N := j ∘ₗ e.symm.toLinearMap
  let q : (Fin s → A) →ₗ[A] (Fin s → A ⧸ Ideal.span {c}) :=
    LinearMap.pi fun i => (Submodule.mkQ (Ideal.span {c})) ∘ₗ LinearMap.proj i
  have hf : Function.Surjective f := hj.comp e.symm.surjective
  have hq : Function.Surjective q := fun w => by
    choose v hv using fun i => Submodule.mkQ_surjective (Ideal.span {c}) (w i)
    exact ⟨v, funext hv⟩
  have hkerf : LinearMap.ker f = LinearMap.ker q := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change j (e.symm v) = 0 ↔ q v = 0
    rw [hker]
    constructor
    · rintro ⟨y', hy'⟩
      funext i
      change Submodule.mkQ (Ideal.span {c}) (v i) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
      refine ⟨e y' i, ?_⟩
      rw [← smul_eq_mul, ← Pi.smul_apply, ← map_smul, ← hy', LinearEquiv.apply_symm_apply]
    · intro h
      have h' : ∀ i, c ∣ v i := fun i => by
        have hi : Submodule.mkQ (Ideal.span {c}) (v i) = 0 := congrFun h i
        rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
          Ideal.mem_span_singleton] at hi
      choose w hw using h'
      refine ⟨e.symm w, ?_⟩
      rw [← map_smul]
      exact congrArg e.symm (funext fun i => (hw i).trans (smul_eq_mul c (w i)).symm)
  exact ⟨(LinearMap.quotKerEquivOfSurjective f hf).symm.trans
    ((Submodule.quotEquivOfEq _ _ hkerf).trans (LinearMap.quotKerEquivOfSurjective q hq))⟩

/-- In every degree `n`, the homology of `ℤ³` with coefficients `R[t^{±1}]`, on which
`(a, b, c)` acts as multiplication by `t^{d a}`, is the quotient by `1 - t^d` of the homology
with trivial coefficients `R[t^{±1}]` of the kernel `ℤ²` of the first coordinate, if `1 - t^d`
is not a zero divisor. -/
theorem exists_surjective_int_cube (d : ℤ) (hc : ∀ a : R[T;T⁻¹], (1 - T d) * a = 0 → a = 0)
    (n : ℕ) :
    ∃ j : groupHomology (Rep.of (weightRep (R := R)
          (1 : (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ × Multiplicative ℤ)).ker →*
            Multiplicative ℤ))) n →ₗ[R[T;T⁻¹]]
        groupHomology (Rep.of (weightRep (R := R) ((zpowGroupHom d).comp
          (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ × Multiplicative ℤ))))) n,
      Function.Surjective j ∧ ∀ y, j y = 0 ↔ ∃ y', y = (1 - T d : R[T;T⁻¹]) • y' := by
  have hz : (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ × Multiplicative ℤ))
      (Multiplicative.ofAdd 1, 1) = Multiplicative.ofAdd 1 := rfl
  have hd : (((zpowGroupHom d).comp
      (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ × Multiplicative ℤ)))
      (Multiplicative.ofAdd 1, 1)).toAdd = d := by
    simp
  obtain ⟨j, hj, hker⟩ := exists_surjective_of_hasCyclicSeries_ker R ((zpowGroupHom d).comp
      (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ × Multiplicative ℤ)))
    (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ × Multiplicative ℤ)) hz 2
    hasCyclicSeries_ker_fst_int_cube
    (MonoidHom.ext fun x => by
      have hx : (x : Multiplicative ℤ × Multiplicative ℤ × Multiplicative ℤ).1 = 1 := x.2
      simp [hx])
    (by rw [hd]; exact hc) n
  rw [hd] at hker
  exact ⟨j, hj, hker⟩

/-- The zeroth homology of `ℤ³` with coefficients `R[t^{±1}]`, on which `(a, b, c)` acts as
multiplication by `t^{d a}`, is `R[t^{±1}] / (1 - t^d)`, if `1 - t^d` is not a zero divisor. -/
theorem homology_int_cube_zero (d : ℤ) (hc : ∀ a : R[T;T⁻¹], (1 - T d) * a = 0 → a = 0) :
    Nonempty (groupHomology (Rep.of (weightRep (R := R) ((zpowGroupHom d).comp
        (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ × Multiplicative ℤ))))) 0
      ≃ₗ[R[T;T⁻¹]] R[T;T⁻¹] ⧸ Ideal.span {(1 - T d : R[T;T⁻¹])}) := by
  obtain ⟨j, hj, hker⟩ := exists_surjective_int_cube R d hc 0
  obtain ⟨e⟩ := nonempty_H0_equiv_one R
    (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ × Multiplicative ℤ)).ker
  obtain ⟨e'⟩ := nonempty_pi_quotient_equiv_of_surjective
    (e.trans (LinearEquiv.funUnique (Fin 1) R[T;T⁻¹] R[T;T⁻¹]).symm) _ j hj hker
  exact ⟨e'.trans (LinearEquiv.funUnique (Fin 1) R[T;T⁻¹] _)⟩

/-- The first homology of `ℤ³` with coefficients `R[t^{±1}]`, on which `(a, b, c)` acts as
multiplication by `t^{d a}`, is the sum of two copies of `R[t^{±1}] / (1 - t^d)`, if `1 - t^d`
is not a zero divisor. -/
theorem homology_int_cube_one (d : ℤ) (hc : ∀ a : R[T;T⁻¹], (1 - T d) * a = 0 → a = 0) :
    Nonempty (groupHomology (Rep.of (weightRep (R := R) ((zpowGroupHom d).comp
        (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ × Multiplicative ℤ))))) 1
      ≃ₗ[R[T;T⁻¹]] (Fin 2 → R[T;T⁻¹] ⧸ Ideal.span {(1 - T d : R[T;T⁻¹])})) := by
  obtain ⟨j, hj, hker⟩ := exists_surjective_int_cube R d hc 1
  obtain ⟨e⟩ := nonempty_H1_equiv_of_hasCyclicSeries_two R _ hasCyclicSeries_ker_fst_int_cube
  exact nonempty_pi_quotient_equiv_of_surjective e _ j hj hker

end TwistedAlexanderB
