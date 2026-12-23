import Canon.Other.Proofs.Lemmas.Algebra.TraceSector
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.FreeAlgebra

/-!
# Sectors of two families of operators with equal traces of products

Let two families of operators, indexed alike, have equal traces of all products of their members,
and let one polynomial in them be an idempotent in both, such that the compressions of the second
family by it are all endomorphisms of its range. Then parametrisations of the two ranges differ by
an isomorphism, which intertwines every pair of operators that the parametrisations carry to the
same member.

## Main results

* `Canon.TraceSector.trace_lift_eq`: equal traces of products give equal traces of polynomials.
* `Canon.TraceSector.exists_linearEquiv_of_words`: the isomorphism.
* `Canon.TraceSector.exists_linearEquiv_of_fixed`: the same, with fixed vectors and a dimension
  count in the first family.
* `Canon.TraceSector.exists_linearEquiv_of_preserved`: the same for subspaces kept by operators.
-/

noncomputable section

open LinearMap

namespace Canon.TraceSector

variable {K : Type*} [Field K] {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂]
  [Module K M₂] {κ : Type*} {f₁ : κ → Module.End K M₁} {f₂ : κ → Module.End K M₂}

/-- The basis of words evaluates to the products. -/
theorem lift_basisFreeMonoid {A : Type*} [Semiring A] [Algebra K A] (f : κ → A) (w : FreeMonoid κ) :
    FreeAlgebra.lift K f (FreeAlgebra.basisFreeMonoid K κ w) = (w.toList.map f).prod := by
  induction w using FreeMonoid.recOn with
  | one => simp [FreeAlgebra.basisFreeMonoid, ← MonoidAlgebra.one_def]
  | of_mul x w ih =>
    simp [FreeAlgebra.basisFreeMonoid, FreeAlgebra.equivMonoidAlgebraFreeMonoid] at ih ⊢
    rw [ih]

/-- Equal traces of all products of the members give equal traces of all polynomials in them. -/
theorem trace_lift_eq
    (h : ∀ w : List κ, LinearMap.trace K M₁ (w.map f₁).prod = LinearMap.trace K M₂ (w.map f₂).prod)
    (a : FreeAlgebra K κ) :
    LinearMap.trace K M₁ (FreeAlgebra.lift K f₁ a) =
      LinearMap.trace K M₂ (FreeAlgebra.lift K f₂ a) := by
  refine LinearMap.congr_fun
    (f := LinearMap.trace K M₁ ∘ₗ (FreeAlgebra.lift K f₁).toLinearMap)
    (g := LinearMap.trace K M₂ ∘ₗ (FreeAlgebra.lift K f₂).toLinearMap)
    ((FreeAlgebra.basisFreeMonoid K κ).ext fun w => ?_) a
  simpa [lift_basisFreeMonoid] using h w.toList

variable [CharZero K] [FiniteDimensional K M₁] [FiniteDimensional K M₂]
  {X₁ X₂ : Type*} [AddCommGroup X₁] [Module K X₁] [AddCommGroup X₂] [Module K X₂]

/-- Parametrised ranges of an idempotent polynomial in two families with equal traces of products
are isomorphic, intertwining the operators carried to the same members, when the compressions of
the second family are all endomorphisms of its range. -/
theorem exists_linearEquiv_of_words
    (h : ∀ w : List κ, LinearMap.trace K M₁ (w.map f₁).prod = LinearMap.trace K M₂ (w.map f₂).prod)
    {e : FreeAlgebra K κ} {e₁ : Module.End K M₁} {e₂ : Module.End K M₂}
    (he₁ : FreeAlgebra.lift K f₁ e = e₁) (he₂ : FreeAlgebra.lift K f₂ e = e₂)
    (hi₁ : IsIdempotentElem e₁) (hi₂ : IsIdempotentElem e₂)
    (hfull : ∀ g : Module.End K M₂, ∃ a, ∀ x ∈ range e₂,
      e₂ (FreeAlgebra.lift K f₂ a x) = e₂ (g x))
    {Ψ₁ : X₁ →ₗ[K] M₁} {Ψ₂ : X₂ →ₗ[K] M₂} (hinj₁ : Function.Injective Ψ₁)
    (hinj₂ : Function.Injective Ψ₂) (hr₁ : range Ψ₁ = range e₁) (hr₂ : range Ψ₂ = range e₂) :
    ∃ T : X₂ ≃ₗ[K] X₁, ∀ (a : FreeAlgebra K κ) (b₁ : Module.End K X₁) (b₂ : Module.End K X₂),
      (∀ x, FreeAlgebra.lift K f₁ a (Ψ₁ x) = Ψ₁ (b₁ x)) →
      (∀ x, FreeAlgebra.lift K f₂ a (Ψ₂ x) = Ψ₂ (b₂ x)) → ∀ x, T (b₂ x) = b₁ (T x) := by
  subst he₁ he₂
  obtain ⟨T, hT⟩ := exists_linearEquiv (trace_lift_eq h) hi₁ hi₂ fun g => by
    obtain ⟨a, ha⟩ := hfull ((range _).subtype ∘ₗ g ∘ₗ
      (LinearMap.codRestrict _ (FreeAlgebra.lift K f₂ e) fun _ => mem_range_self _ _))
    refine ⟨a, LinearMap.ext fun x => Subtype.ext ((ha x x.2).trans ?_)⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, apply_of_mem hi₂]
    congr 2
    exact Subtype.ext (apply_of_mem hi₂ x)
  let E₁ := (LinearEquiv.ofInjective Ψ₁ hinj₁).trans (LinearEquiv.ofEq _ _ hr₁)
  let E₂ := (LinearEquiv.ofInjective Ψ₂ hinj₂).trans (LinearEquiv.ofEq _ _ hr₂)
  refine ⟨E₂.trans (T.trans E₁.symm), fun a b₁ b₂ h₁ h₂ x => E₁.injective ?_⟩
  have key₁ : ∀ y, compress (FreeAlgebra.lift K f₁) e a (E₁ y) = E₁ (b₁ y) := fun y => by
    refine Subtype.ext ?_
    rw [coe_compress, show ((E₁ y : range _) : M₁) = Ψ₁ y from rfl, h₁]
    exact apply_of_mem hi₁ (E₁ (b₁ y))
  have key₂ : ∀ y, compress (FreeAlgebra.lift K f₂) e a (E₂ y) = E₂ (b₂ y) := fun y => by
    refine Subtype.ext ?_
    rw [coe_compress, show ((E₂ y : range _) : M₂) = Ψ₂ y from rfl, h₂]
    exact apply_of_mem hi₂ (E₂ (b₂ y))
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, ← key₁, ← key₂, hT]

omit [CharZero K] in
/-- An element `x` with `x ^ 2 - x` nilpotent has a polynomial in it that is idempotent, fixes
what `x` fixes and is `x` when `x` is idempotent. -/
theorem exists_polynomial_isIdempotentElem {A : Type*} [Ring A] [Algebra K A] {x : A}
    (h : IsNilpotent (x * x - x)) :
    ∃ p : Polynomial K, IsIdempotentElem (Polynomial.aeval x p) ∧ p.eval 1 = 1 ∧ p.eval 0 = 0 := by
  obtain ⟨k, hk⟩ := h
  have hk' : Polynomial.aeval x ((Polynomial.X ^ 2 - Polynomial.X : Polynomial K) ^ (k + 1)) = 0 := by
    simp [pow_succ, hk]
  set P : Polynomial K := 1 - (1 - Polynomial.X ^ (k + 1)) ^ (k + 1) with hP
  have hdvd : (Polynomial.X ^ 2 - Polynomial.X : Polynomial K) ^ (k + 1) ∣ P * P - P := by
    have h1 : (Polynomial.X : Polynomial K) ^ (k + 1) ∣ P := by
      have := sub_dvd_pow_sub_pow (1 : Polynomial K) (1 - Polynomial.X ^ (k + 1)) (k + 1)
      simpa [hP] using this
    have h2 : ((1 : Polynomial K) - Polynomial.X) ^ (k + 1) ∣
        (1 - Polynomial.X ^ (k + 1)) ^ (k + 1) :=
      pow_dvd_pow_of_dvd (by simpa using sub_dvd_pow_sub_pow 1 (Polynomial.X : Polynomial K) (k + 1)) _
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    refine ⟨-((-1) ^ (k + 1) * a * b), ?_⟩
    have : P * P - P = -(P * (1 - Polynomial.X ^ (k + 1)) ^ (k + 1)) := by rw [hP]; ring
    rw [this, hb, ha, show (Polynomial.X ^ 2 - Polynomial.X : Polynomial K) =
      -1 * (Polynomial.X * (1 - Polynomial.X)) by ring, mul_pow, mul_pow]
    ring_nf
    simp [pow_mul']
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨P, ?_, by simp [hP], by simp [hP]⟩
  rw [IsIdempotentElem, ← sub_eq_zero, ← map_mul, ← map_sub, hc, map_mul, hk', zero_mul]

/-- If in the second family an idempotent polynomial has full compressions on the image of an
embedding, and in the first it fixes a subspace mapping onto a space of the dimension of the
embedded one, the two spaces are isomorphic, intertwining the operators carried to the same
polynomial. -/
theorem exists_linearEquiv_of_fixed
    (h : ∀ w : List κ, LinearMap.trace K M₁ (w.map f₁).prod = LinearMap.trace K M₂ (w.map f₂).prod)
    {e : FreeAlgebra K κ} (hi : IsIdempotentElem (FreeAlgebra.lift K f₂ e))
    {Ψ : X₂ →ₗ[K] M₂} (hinj : Function.Injective Ψ)
    (hr : range Ψ = range (FreeAlgebra.lift K f₂ e))
    (hfull : ∀ g : Module.End K X₂, ∃ a, ∀ x,
      FreeAlgebra.lift K f₂ a (Ψ x) = Ψ (g x))
    {N : Submodule K M₁} (hfix : ∀ x ∈ N, FreeAlgebra.lift K f₁ e x = x) {T : N →ₗ[K] X₁}
    (hT : Function.Surjective T) (hdim : Module.finrank K X₁ = Module.finrank K X₂) :
    ∃ Θ : X₂ ≃ₗ[K] X₁, ∀ (a : FreeAlgebra K κ) (b₁ : Module.End K X₁) (b₂ : Module.End K X₂),
      (∀ x : N, ∃ hx : FreeAlgebra.lift K f₁ a x ∈ N, T ⟨_, hx⟩ = b₁ (T x)) →
      (∀ x, FreeAlgebra.lift K f₂ a (Ψ x) = Ψ (b₂ x)) → ∀ x, Θ (b₂ x) = b₁ (Θ x) := by
  set ρ₁ := FreeAlgebra.lift K f₁
  set ρ₂ := FreeAlgebra.lift K f₂
  obtain ⟨k, hk⟩ : IsNilpotent (ρ₁ e * ρ₁ e - ρ₁ e) :=
    isNilpotent_of_trace_pow_eq_zero _ fun k hk => by
      rw [← map_mul, ← map_sub, ← map_pow, trace_lift_eq h, map_pow, map_sub, map_mul, hi.eq,
        sub_self, zero_pow hk.ne', map_zero]
  obtain ⟨p, hp, hp1, hp0⟩ := exists_polynomial_isIdempotentElem (K := K) ⟨k, hk⟩
  set e' := Polynomial.aeval e p
  have h₁ : ρ₁ e' = Polynomial.aeval (ρ₁ e) p := (Polynomial.aeval_algHom_apply ρ₁ e p).symm
  have h₂ : ρ₂ e' = ρ₂ e := by
    rw [← Polynomial.aeval_algHom_apply ρ₂ e p]
    have key : ∀ q : Polynomial K, Polynomial.aeval (ρ₂ e) q * ρ₂ e = q.eval 1 • ρ₂ e := fun q => by
      induction q using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add, add_mul, ha, hb, Polynomial.eval_add, add_smul]
      | monomial n c =>
        rcases n with - | n
        · simp [Algebra.smul_def]
        · rw [Polynomial.aeval_monomial, hi.pow_succ_eq, mul_assoc, hi.eq, Algebra.smul_def]
          simp
    obtain ⟨q, rfl⟩ : Polynomial.X ∣ p := Polynomial.X_dvd_iff.2
      (by rw [Polynomial.coeff_zero_eq_eval_zero, hp0])
    rw [mul_comm Polynomial.X q, map_mul, Polynomial.aeval_X, key]
    rw [show q.eval 1 = 1 by simpa using hp1, one_smul]
  have hfix' : ∀ x ∈ N, ρ₁ e' x = x := fun x hx => by
    rw [h₁, Module.End.aeval_apply_of_mem_apply_eq_smul (μ := (1 : K)) (by simp [hfix x hx]), hp1,
      one_smul]
  have hrank : Module.finrank K (range (ρ₁ e')) = Module.finrank K X₂ := by
    have := trace_lift_eq h e'
    rw [(IsIdempotentElem.isProj_range _ (h₁ ▸ hp : IsIdempotentElem (ρ₁ e'))).trace,
      (IsIdempotentElem.isProj_range _ (h₂ ▸ hi : IsIdempotentElem (ρ₂ e'))).trace] at this
    rw [Nat.cast_inj.1 this, h₂, ← hr, finrank_range_of_inj hinj]
  have hle : N ≤ range (ρ₁ e') := fun x hx => ⟨x, hfix' x hx⟩
  have : Module.finrank K X₁ ≤ Module.finrank K N := finrank_le_finrank_of_surjective hT
  have hN : N = range (ρ₁ e') := Submodule.eq_of_le_of_finrank_le hle (by omega)
  have hN' : Module.finrank K N = Module.finrank K (range (ρ₁ e')) := by rw [hN]
  have : Module.Finite K X₁ := Module.Finite.of_surjective T hT
  have hbij : Function.Bijective T :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).2 hT, hT⟩
  let E := LinearEquiv.ofBijective T hbij
  obtain ⟨Θ, hΘ⟩ := exists_linearEquiv_of_words h (e := e') (e₁ := ρ₁ e') (e₂ := ρ₂ e') rfl rfl
    (h₁ ▸ hp) (h₂ ▸ hi) (fun g => by
      let E₂ := LinearEquiv.ofInjective Ψ hinj
      obtain ⟨a, ha⟩ := hfull (E₂.symm.toLinearMap ∘ₗ
        LinearMap.codRestrict (range Ψ) (ρ₂ e ∘ₗ g ∘ₗ Ψ)
          (fun x => hr.symm ▸ mem_range_self (ρ₂ e) (g (Ψ x))))
      refine ⟨a, fun x hx => ?_⟩
      rw [h₂, ← hr] at hx
      obtain ⟨y, rfl⟩ := hx
      rw [h₂, ha]
      have hc := congrArg Subtype.val (E₂.apply_symm_apply
        (LinearMap.codRestrict (range Ψ) (ρ₂ e ∘ₗ g ∘ₗ Ψ)
          (fun x => hr.symm ▸ mem_range_self (ρ₂ e) (g (Ψ x))) y))
      refine Eq.trans (congrArg (ρ₂ e) hc) ?_
      change (ρ₂ e * ρ₂ e) (g (Ψ y)) = _
      rw [hi.eq])
    (Ψ₁ := N.subtype ∘ₗ E.symm.toLinearMap) (N.injective_subtype.comp E.symm.injective) hinj
    (by rw [range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype, hN])
    (hr.trans (congrArg range h₂.symm))
  refine ⟨Θ, fun a b₁ b₂ ha₁ ha₂ => hΘ a b₁ b₂ (fun x => ?_) ha₂⟩
  obtain ⟨hx, e₀⟩ := ha₁ (E.symm x)
  change ρ₁ a (E.symm x : M₁) = (E.symm (b₁ x) : M₁)
  rw [show T (E.symm x) = x from E.apply_symm_apply x] at e₀
  exact congrArg Subtype.val ((E.eq_symm_apply).2 e₀ : (⟨_, hx⟩ : N) = E.symm (b₁ x))

/-- For subspaces of two spaces, of which an embedding and a surjection carry given members to
given operators, the isomorphism intertwines these operators. -/
theorem exists_linearEquiv_of_preserved {A₁ A₂ : Type*} [AddCommGroup A₁] [Module K A₁] [AddCommGroup A₂]
    [Module K A₂] {S₁ : Submodule K A₁} {S₂ : Submodule K A₂}
    (h : ∀ w : List κ, LinearMap.trace K M₁ (w.map f₁).prod = LinearMap.trace K M₂ (w.map f₂).prod)
    {e : FreeAlgebra K κ} (hi : IsIdempotentElem (FreeAlgebra.lift K f₂ e))
    {Ψ : S₂ →ₗ[K] M₂} (hinj : Function.Injective Ψ)
    (hr : range Ψ = range (FreeAlgebra.lift K f₂ e))
    (hfull : ∀ g : Module.End K S₂, ∃ a, ∀ x, FreeAlgebra.lift K f₂ a (Ψ x) = Ψ (g x))
    {N : Submodule K M₁} (hfix : ∀ x ∈ N, FreeAlgebra.lift K f₁ e x = x) {T : N →ₗ[K] S₁}
    (hT : Function.Surjective T) (hdim : Module.finrank K S₁ = Module.finrank K S₂) {J : Type*}
    (a : J → FreeAlgebra K κ) (p₁ : J → Module.End K A₁) (p₂ : J → Module.End K A₂)
    (h₁ : ∀ j (x : N), ∃ hx : FreeAlgebra.lift K f₁ (a j) x ∈ N,
      (T ⟨_, hx⟩ : A₁) = p₁ j (T x))
    (h₂ : ∀ j (x : S₂), ∃ hx : p₂ j x ∈ S₂,
      FreeAlgebra.lift K f₂ (a j) (Ψ x) = Ψ ⟨_, hx⟩) :
    ∃ Θ : S₂ ≃ₗ[K] S₁, ∀ j (x : S₂), ∃ hx : p₂ j x ∈ S₂, (Θ ⟨_, hx⟩ : A₁) = p₁ j (Θ x) := by
  obtain ⟨Θ, hΘ⟩ := exists_linearEquiv_of_fixed h hi hinj hr hfull hfix hT hdim
  choose m₂ e₂ using h₂
  have m₁ : ∀ j, ∀ x ∈ S₁, p₁ j x ∈ S₁ := fun j x hx => by
    obtain ⟨y, hy⟩ := hT ⟨x, hx⟩
    obtain ⟨hy', e'⟩ := h₁ j y
    rw [hy] at e'
    exact e' ▸ (T _).2
  refine ⟨Θ, fun j x => ⟨m₂ j x, congrArg Subtype.val (hΘ (a j) ((p₁ j).restrict (m₁ j))
    ((p₂ j).restrict fun x hx => m₂ j ⟨x, hx⟩) (fun y => ?_) (fun y => e₂ j y) x)⟩⟩
  obtain ⟨hy, e'⟩ := h₁ j y
  exact ⟨hy, Subtype.ext e'⟩

end Canon.TraceSector

end
