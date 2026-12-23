import Canon.Lemmas.Skein.QuantumTorus
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Logarithms of commuting monomials of a quantum torus

Let `κ i` be exponents of a quantum torus whose monomials commute, part of a basis of the lattice.
The torus acts faithfully on a space of functions on which the functions of the logarithms
`H i` of these monomials act too: the monomial `e (κ i)` is the function `q ^ H i`, and a monomial
`e a` shifts the value of `H i` by the exponent of its commutation with `e (κ i)`.

## Main result

* `StatementNotions.exists_logarithm_module`: this module.
-/

namespace StatementNotions

open Skein

variable {k : Type*} [Field k] {v : kˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}
  {J : Type*} [Fintype J] {W : Type*} [AddCommGroup W]

section Module

variable (v ω) (κ : J → Λ) (m : Λ →+ J → ℤ) (s : Λ →+ W) (ℓ : J → W →+ ℤ)

/-- The part of an exponent along the `κ i`. -/
def alongPart : Λ →+ Λ where
  toFun a := ∑ i, m a i • κ i
  map_zero' := by simp
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]

/-- The exponent of the parameter in the action of a monomial. -/
def actionExponent (a : Λ) (p : Λ × W) : ℤ :=
  -ω (alongPart κ m a) (a - alongPart κ m a) + 2 * ∑ i, m a i * ℓ i p.2 +
    ω (a - alongPart κ m a) (p.1 - (a - alongPart κ m a))

/-- The action of a monomial on functions of an exponent and the values of the logarithms. -/
noncomputable def monomialAction (a : Λ) : Module.End k (Λ × W → k) where
  toFun f p := ((v ^ actionExponent ω κ m ℓ a p : kˣ) : k) *
    f (p.1 - (a - alongPart κ m a), p.2 - s a)
  map_add' f g := by
    ext p
    simp [mul_add]
  map_smul' c f := by
    ext p
    simp [mul_left_comm]

/-- The action of a function of the logarithms. -/
def functionAction : (W → k) →ₐ[k] Module.End k (Λ × W → k) where
  toFun g :=
    { toFun := fun f p => g p.2 * f p
      map_add' := fun f f' => by
        ext p
        simp [mul_add]
      map_smul' := fun c f => by
        ext p
        simp [mul_left_comm] }
  map_one' := by
    ext f p
    simp
  map_mul' g g' := by
    ext f p
    simp [mul_assoc]
  map_zero' := by
    ext f p
    simp
  map_add' g g' := by
    ext f p
    simp [add_mul]
  commutes' c := by
    ext f p
    simp [Algebra.algebraMap_eq_smul_one]

end Module

variable {κ : J → Λ} {m : Λ →+ J → ℤ} {s : Λ →+ W} {ℓ : J → W →+ ℤ}

/-- The form on an exponent and a part along the `κ i`, through the logarithms. -/
theorem sum_mul_logarithm_shift (hℓ : ∀ i a, ℓ i (s a) = ω (κ i) a) (a b : Λ) :
    ∑ i, m a i * ℓ i (s b) = ω (alongPart κ m a) b := by
  simp [alongPart, hℓ, map_sum, AddMonoidHom.finsetSum_apply]

/-- The actions of monomials multiply as the monomials. -/
theorem monomialAction_mul (hω : ∀ a b, ω b a = -ω a b) (hκ : ∀ i j, ω (κ i) (κ j) = 0)
    (hℓ : ∀ i a, ℓ i (s a) = ω (κ i) a) (a b : Λ) :
    monomialAction v ω κ m s ℓ a * monomialAction v ω κ m s ℓ b =
      ((v ^ ω a b : kˣ) : k) • monomialAction v ω κ m s ℓ (a + b) := by
  ext f p
  have h0 : ∀ x y : Λ, ω (alongPart κ m x) (alongPart κ m y) = 0 := fun x y => by
    simp [alongPart, map_sum, AddMonoidHom.finsetSum_apply, hκ]
  have hself : ∀ x : Λ, ω x x = 0 := fun x => by have := hω x x; omega
  have hL := sum_mul_logarithm_shift (m := m) hℓ b a
  have he : actionExponent ω κ m ℓ a p + actionExponent ω κ m ℓ b
      (p.1 - (a - alongPart κ m a), p.2 - s a) = ω a b + actionExponent ω κ m ℓ (a + b) p := by
    simp only [actionExponent, map_add, map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply,
      Pi.add_apply, add_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hL, h0, hself]
    have := hω a b
    have := hω a (alongPart κ m b)
    have := hω b (alongPart κ m a)
    have := hω (alongPart κ m a) (alongPart κ m b)
    have := h0 a b
    have := hω a (alongPart κ m a)
    have := hω b (alongPart κ m b)
    omega
  simp only [Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  show _ * (_ * f _) = _ * (_ * f _)
  rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, he]
  congr 2
  simp only [map_add, Prod.mk.injEq]
  constructor <;> abel

omit [AddCommGroup W] in
/-- The action of the functions of the logarithms is faithful. -/
theorem functionAction_injective :
    Function.Injective (functionAction (k := k) (Λ := Λ) (W := W)) := fun g g' h => by
  ext w
  have := congrFun (DFunLike.congr_fun h (1 : Λ × W → k)) (0, w)
  rwa [show functionAction g (1 : Λ × W → k) (0, w) = g w from mul_one _,
    show functionAction g' (1 : Λ × W → k) (0, w) = g' w from mul_one _] at this

/-- A monomial passes a function of the logarithms at the price of a shift of their values. -/
theorem functionAction_mul_monomialAction (g : W → k) (a : Λ) :
    functionAction g * monomialAction v ω κ m s ℓ a =
      monomialAction v ω κ m s ℓ a * functionAction fun w => g (w + s a) := by
  ext f p
  show g p.2 * (_ * f _) = _ * (g (p.2 - s a + s a) * f _)
  rw [sub_add_cancel, mul_left_comm]

/-- The monomials of the `κ i` act as the exponentials of their logarithms. -/
theorem monomialAction_apply_self [DecidableEq J] (hm : ∀ i, m (κ i) = Pi.single i 1)
    (hs : ∀ i, s (κ i) = 0) (i : J) :
    monomialAction v ω κ m s ℓ (κ i) =
      functionAction fun w => (((v ^ 2) ^ ℓ i w : kˣ) : k) := by
  have h : alongPart κ m (κ i) = κ i := by
    simp [alongPart, hm, Pi.single_apply]
  ext f p
  show ((v ^ actionExponent ω κ m ℓ (κ i) p : kˣ) : k) * f (p.1 - (κ i - alongPart κ m (κ i)),
    p.2 - s (κ i)) = _ * f p
  have he : actionExponent ω κ m ℓ (κ i) p = 2 * ℓ i p.2 := by
    rw [actionExponent, h, sub_self]
    simp [hm, Pi.single_apply]
  rw [h, hs, sub_self, sub_zero, sub_zero, he, zpow_mul]
  rfl

/-- An element of the torus that acts as zero is zero. -/
theorem eq_zero_of_monomialAction (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1)
    (hs : ∀ i, s (κ i) = 0) (hsep : ∀ c : J → ℤ, (∀ w, ∑ i, c i * ℓ i w = 0) → c = 0) {c : Λ →₀ k}
    (h : ∑ a ∈ c.support, c a • monomialAction v ω κ m s ℓ a = 0) : c = 0 := by
  classical
  have hinj : ∀ c : J → ℤ, (∀ w, v ^ (2 * ∑ i, c i * ℓ i w) = 1) → c = 0 := fun c hc => by
    refine hsep c fun w => ?_
    by_contra h0
    obtain ⟨j, hj⟩ := Int.eq_nat_or_neg (2 * ∑ i, c i * ℓ i w)
    have hj0 : 0 < j := by omega
    have h1 := hc w
    have h2 : v ^ j = 1 := by
      rcases hj with hj | hj <;> rw [hj] at h1
      · rwa [zpow_natCast] at h1
      · rwa [zpow_neg, zpow_natCast, inv_eq_one] at h1
    exact hv j hj0 (by rw [← Units.val_pow_eq_pow_val, h2, Units.val_one])
  let χ : (J → ℤ) → Multiplicative W →* k := fun c =>
    { toFun := fun w => ((v ^ (2 * ∑ i, c i * ℓ i w.toAdd) : kˣ) : k)
      map_one' := by simp
      map_mul' := fun w w' => by
        rw [← Units.val_mul, ← zpow_add, toAdd_mul]
        simp [mul_add, Finset.sum_add_distrib] }
  ext a₀
  have hli := (linearIndependent_monoidHom (Multiplicative W) k).comp
    (fun a : {a : Λ // a - alongPart κ m a = a₀ - alongPart κ m a₀} => χ (m a)) fun a b hab => by
      have hm : m a = m b := by
        rw [← sub_eq_zero]
        refine hinj _ fun w => ?_
        have := DFunLike.congr_fun hab (Multiplicative.ofAdd w)
        have hw : v ^ (2 * ∑ i, m a i * ℓ i w) = v ^ (2 * ∑ i, m b i * ℓ i w) := Units.ext this
        simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]
        rw [zpow_sub, hw, mul_inv_cancel]
      have hK : alongPart κ m a = alongPart κ m b := by
        show ∑ i, m a i • κ i = ∑ i, m b i • κ i
        rw [hm]
      exact Subtype.ext (by have := a.2.trans b.2.symm; rwa [hK, sub_left_inj] at this)
  rw [Finsupp.zero_apply]
  by_contra h0
  refine h0 ?_
  have hz : c a₀ * ((v ^ (-ω (alongPart κ m a₀) (a₀ - alongPart κ m a₀)) : kˣ) : k) = 0 := by
    refine linearIndependent_iff'.1 hli
      (c.support.subtype fun a => a - alongPart κ m a = a₀ - alongPart κ m a₀)
      (fun a => c a * ((v ^ (-ω (alongPart κ m a) (a₀ - alongPart κ m a₀)) : kˣ) : k)) ?_
      ⟨a₀, rfl⟩ (by simpa using h0)
    funext w
    have h1 := congrFun (DFunLike.congr_fun h
      (Pi.single (0, w.toAdd - s a₀) 1 : Λ × W → k)) (a₀ - alongPart κ m a₀, w.toAdd)
    rw [LinearMap.sum_apply, Finset.sum_apply] at h1
    rw [Finset.sum_apply]
    refine (Finset.sum_subtype_eq_sum_filter (s := c.support)
      (p := fun a => a - alongPart κ m a = a₀ - alongPart κ m a₀)
      (f := fun a => ((c a * ((v ^ (-ω (alongPart κ m a) (a₀ - alongPart κ m a₀)) : kˣ) : k)) •
        (χ (m a) : Multiplicative W → k)) w)).trans (Eq.trans ?_ h1)
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    show _ = c a * (((v ^ actionExponent ω κ m ℓ a _ : kˣ) : k) * _)
    split_ifs with ha
    · have hsa : s a = s a₀ := by
        have hK : ∀ x, s (alongPart κ m x) = 0 := fun x => by simp [alongPart, hs]
        have := congrArg s ha
        rwa [map_sub, map_sub, hK, hK, sub_zero, sub_zero] at this
      rw [ha, hsa, sub_self, Pi.single_eq_same, mul_one, actionExponent, ha, sub_self, map_zero,
        add_zero, zpow_add, Units.val_mul, ← mul_assoc]
      rfl
    · rw [Pi.single_eq_of_ne, mul_zero, mul_zero]
      intro h0
      exact ha (sub_eq_zero.1 (congrArg Prod.fst h0)).symm
  exact (mul_eq_zero.1 hz).resolve_right (Units.ne_zero _)

/-- **Logarithms of commuting monomials.** Let the `κ i` be exponents whose monomials commute, with
coordinates `m` on the lattice, let `s` be the shift of the values of the logarithms by an exponent
and let these values separate the combinations of the `κ i`. Then, for a parameter that is no root
of unity, the quantum torus acts faithfully on a space on which the functions of the logarithms act
faithfully, with the expected commutation rule, such that the monomial of `κ i` is the exponential
of its logarithm. -/
theorem exists_logarithm_module [DecidableEq J] (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1)
    (hω : ∀ a b, ω b a = -ω a b) (hκ : ∀ i j, ω (κ i) (κ j) = 0)
    (hm : ∀ i, m (κ i) = Pi.single i 1) (hs : ∀ i, s (κ i) = 0)
    (hℓ : ∀ i a, ℓ i (s a) = ω (κ i) a)
    (hsep : ∀ c : J → ℤ, (∀ w, ∑ i, c i * ℓ i w = 0) → c = 0) :
    ∃ (T : QuantumTorus k v ω →ₐ[k] Module.End k (Λ × W → k))
      (F : (W → k) →ₐ[k] Module.End k (Λ × W → k)), Function.Injective T ∧ Function.Injective F ∧
      (∀ g a, F g * T (QuantumTorus.e v ω a) =
        T (QuantumTorus.e v ω a) * F fun w => g (w + s a)) ∧
      ∀ i, T (QuantumTorus.e v ω (κ i)) = F fun w => (((v ^ 2) ^ ℓ i w : kˣ) : k) := by
  refine ⟨QuantumTorus.lift (monomialAction v ω κ m s ℓ) (monomialAction_mul hω hκ hℓ) ?_,
    functionAction, ?_, functionAction_injective, fun g a => ?_, fun i => ?_⟩
  · ext f p
    show ((v ^ actionExponent ω κ m ℓ 0 p : kˣ) : k) * f (p.1 - (0 - alongPart κ m 0),
      p.2 - s 0) = f p
    simp [actionExponent]
  · refine (injective_iff_map_eq_zero _).2 fun x hx => (QuantumTorus.basis v ω).repr.injective ?_
    rw [map_zero]
    refine eq_zero_of_monomialAction (ω := ω) (m := m) hv hs hsep ?_
    rw [← hx]
    conv_rhs => rw [← (QuantumTorus.basis v ω).linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [map_smul, QuantumTorus.basis_apply, QuantumTorus.lift_e]
  · rw [QuantumTorus.lift_e]
    exact functionAction_mul_monomialAction g a
  · rw [QuantumTorus.lift_e]
    exact monomialAction_apply_self hm hs i

end StatementNotions
