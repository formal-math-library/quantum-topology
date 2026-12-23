/-
The Frobenius homomorphism of quantum tori, and the centre of the symmetric part of the rank two
quantum torus at a root of unity.
-/
import Canon.Lemmas.Skein.TwistedCenter
import Canon.Lemmas.Skein.QuantumTorus
import Canon.Lemmas.Skein.QuantumTorusRankTwo
import Mathlib.GroupTheory.OrderOfElement

/-!
# The Frobenius homomorphism of quantum tori

For a unit `ζ` and a natural number `N`, the generators `e (N • a)` of the quantum torus at the
parameter `ζ` multiply like the generators `e a` of the quantum torus at the parameter
`ζ ^ N ^ 2`.  This gives the Frobenius homomorphism `Skein.QuantumTorus.frobenius`, which commutes
with the involutions `sigma` and so restricts to the symmetric parts
(`Skein.QuantumTorus.frobeniusSymmetric`).  When multiplication by `N` is injective on the
lattice it is injective, and its image consists of the elements whose coordinates vanish outside
the multiples of `N`.

In a twisted group algebra over a domain, with a skew form `ω`, an element which commutes with
all the symmetric elements `e b + e (-b)` has no coordinate at an index `a` with
`q ^ (2 ω a b) ≠ 1` for some `b`: otherwise its coordinates at `a + 2 n b` would all be equal and
not zero.  Conversely an element whose coordinates vanish outside the set of the `a` with
`q ^ (2 ω a b) = 1` for all `b` is central.  For the rank two quantum torus with the determinant
form and a unit `ζ` whose square has finite order `N`, this set is `N • (ℤ × ℤ)`, so that the
centre of the symmetric part is the image of the Frobenius homomorphism of the symmetric parts.
By the theorem of Frohman and Gelca this is the algebraic half of the description of the centre
of the skein algebra of the torus at a root of unity.

## Main results

* `Skein.TwistedCenter.mem_center_iff_repr`: the centre of a subalgebra of a twisted group
  algebra containing the symmetric elements, in coordinates.
* `Skein.QuantumTorus.frobenius`, `Skein.QuantumTorus.frobeniusSymmetric`: the Frobenius
  homomorphisms `e a ↦ e (N • a)` and `e a + e (-a) ↦ e (N • a) + e (-(N • a))`.
* `Skein.QuantumTorus.frobenius_injective`, `Skein.QuantumTorus.exists_frobenius_eq`: injectivity
  and the image.
* `Skein.QuantumTorus.range_frobeniusSymmetric_detForm`: the centre of the symmetric part of the
  rank two quantum torus at a unit whose square has finite order.
-/

namespace Skein

namespace TwistedCenter

variable {R T Λ : Type*} [CommRing R] [Ring T] [Algebra R T] [AddCommGroup Λ]
  (e : Module.Basis Λ R T) (q : Rˣ) (ω : Λ →+ Λ →+ ℤ)

/-- In a twisted group algebra, a basis vector `e a` with `q ^ (2 ω a b) = 1` for all `b` is
central. -/
theorem basis_mem_center (hmul : ∀ a b, e a * e b = ((q ^ ω a b : Rˣ) : R) • e (a + b))
    (hskew : ∀ a b, ω a b = -ω b a) (a : Λ) (ha : ∀ b, q ^ (2 * ω a b) = 1) :
    e a ∈ Subalgebra.center R T := by
  rw [Subalgebra.mem_center_iff]
  intro y
  have key : LinearMap.mulRight R (e a) = LinearMap.mulLeft R (e a) := by
    apply e.ext
    intro b
    have h1 : q ^ ω b a = q ^ ω a b := by
      have h2 := ha b
      rw [two_mul, zpow_add, mul_eq_one_iff_eq_inv, ← zpow_neg, ← hskew] at h2
      exact h2.symm
    rw [LinearMap.mulRight_apply, LinearMap.mulLeft_apply, hmul, hmul, h1, add_comm]
  exact congrArg (fun f => f y) key

/-- In a twisted group algebra, an element whose coordinates vanish outside the set of the `a`
with `q ^ (2 ω a b) = 1` for all `b` is central. -/
theorem mem_center_of_repr (hmul : ∀ a b, e a * e b = ((q ^ ω a b : Rˣ) : R) • e (a + b))
    (hskew : ∀ a b, ω a b = -ω b a) (x : T)
    (hx : ∀ a, e.repr x a ≠ 0 → ∀ b, q ^ (2 * ω a b) = 1) :
    x ∈ Subalgebra.center R T := by
  have h : x ∈ Submodule.span R (e '' {a | ∀ b, q ^ (2 * ω a b) = 1}) :=
    e.mem_span_image.2 fun a ha => hx a (Finsupp.mem_support_iff.1 ha)
  have hle : Submodule.span R (e '' {a | ∀ b, q ^ (2 * ω a b) = 1}) ≤
      Subalgebra.toSubmodule (Subalgebra.center R T) :=
    Submodule.span_le.2 (by
      rintro _ ⟨a, ha, rfl⟩
      exact basis_mem_center e q ω hmul hskew a ha)
  exact hle h

variable [IsDomain R]

/-- If `x` commutes with the symmetric element `e b + e (-b)` and `q ^ (2 ω d b) ≠ 1`, the
coordinates of `x` at `d - b` and `d + b` agree. -/
theorem repr_sub_eq_repr_add_of_zpow_ne_one
    (hmul : ∀ a b, e a * e b = ((q ^ ω a b : Rˣ) : R) • e (a + b))
    (hskew : ∀ a b, ω a b = -ω b a)
    (x : T) (b d : Λ) (hx : x * (e b + e (-b)) = (e b + e (-b)) * x)
    (hd : q ^ (2 * ω d b) ≠ 1) :
    e.repr x (d - b) = e.repr x (d + b) := by
  have hbb : ω b b = 0 := by have := hskew b b; omega
  have e1 : ω (d - b) b = ω d b := by simp [hbb]
  have e2 : ω (d + b) (-b) = -ω d b := by simp [hbb]
  have e3 : ω b (d - b) = -ω d b := by rw [hskew b (d - b), e1]
  have e4 : ω (-b) (d + b) = ω d b := by rw [hskew (-b) (d + b), e2, neg_neg]
  have hL : e.repr (x * (e b + e (-b))) d = ((q ^ ω d b : Rˣ) : R) * e.repr x (d - b) +
      ((q ^ (-ω d b) : Rˣ) : R) * e.repr x (d + b) := by
    rw [mul_add, map_add, Finsupp.add_apply, repr_mul_basis e q ω hmul,
      repr_mul_basis e q ω hmul, sub_neg_eq_add, e1, e2]
  have hR : e.repr ((e b + e (-b)) * x) d = ((q ^ (-ω d b) : Rˣ) : R) * e.repr x (d - b) +
      ((q ^ ω d b : Rˣ) : R) * e.repr x (d + b) := by
    rw [add_mul, map_add, Finsupp.add_apply, repr_basis_mul e q ω hmul,
      repr_basis_mul e q ω hmul, sub_neg_eq_add, e3, e4]
  have h : ((q ^ ω d b : Rˣ) : R) * e.repr x (d - b) +
      ((q ^ (-ω d b) : Rˣ) : R) * e.repr x (d + b) =
      ((q ^ (-ω d b) : Rˣ) : R) * e.repr x (d - b) +
      ((q ^ ω d b : Rˣ) : R) * e.repr x (d + b) := by
    rw [← hL, ← hR, hx]
  have hne : ((q ^ ω d b : Rˣ) : R) - ((q ^ (-ω d b) : Rˣ) : R) ≠ 0 := by
    intro h0
    have h1 : q ^ ω d b = q ^ (-ω d b) := Units.ext (sub_eq_zero.mp h0)
    apply hd
    rw [two_mul, zpow_add]
    nth_rewrite 2 [h1]
    rw [← zpow_add, add_neg_cancel, zpow_zero]
  have h3 : (((q ^ ω d b : Rˣ) : R) - ((q ^ (-ω d b) : Rˣ) : R)) *
      (e.repr x (d - b) - e.repr x (d + b)) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact absurd h4 hne
  · exact sub_eq_zero.mp h4

/-- In a twisted group algebra over a domain with a skew form `ω`, an element commuting with
every symmetric element `e b + e (-b)` has no coordinate at an index `a` with
`q ^ (2 ω a b) ≠ 1` for some `b`. -/
theorem repr_eq_zero_of_commute_symmetric
    (hmul : ∀ a b, e a * e b = ((q ^ ω a b : Rˣ) : R) • e (a + b))
    (hskew : ∀ a b, ω a b = -ω b a)
    (x : T) (hx : ∀ b, x * (e b + e (-b)) = (e b + e (-b)) * x) (a b : Λ)
    (hab : q ^ (2 * ω a b) ≠ 1) : e.repr x a = 0 := by
  have hbb : ω b b = 0 := by have := hskew b b; omega
  have hb : ω a b ≠ 0 := fun h0 => hab (by rw [h0, mul_zero, zpow_zero])
  have hstep : ∀ n : ℕ, e.repr x a = e.repr x (a + (2 * n : ℕ) • b) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih]
      have hd : q ^ (2 * ω (a + (2 * n + 1 : ℕ) • b) b) ≠ 1 := by
        have h1 : ω (a + (2 * n + 1 : ℕ) • b) b = ω a b := by simp [hbb]
        rwa [h1]
      have := repr_sub_eq_repr_add_of_zpow_ne_one e q ω hmul hskew x b
        (a + (2 * n + 1 : ℕ) • b) (hx b) hd
      have e1 : a + (2 * n + 1 : ℕ) • b - b = a + (2 * n : ℕ) • b := by
        rw [add_smul, one_smul]; abel
      have e2 : a + (2 * n + 1 : ℕ) • b + b = a + (2 * (n + 1) : ℕ) • b := by
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, add_smul (2 * n + 1) 1 b, one_smul]
        abel
      rw [e1, e2] at this
      exact this
  by_contra hne
  have hinj : Function.Injective (fun n : ℕ => a + (2 * n : ℕ) • b) := by
    intro m n hmn
    simp only [add_right_inj] at hmn
    by_contra hmn'
    have h1 : ((2 * m : ℕ) : ℤ) • b = ((2 * n : ℕ) : ℤ) • b := by
      rw [natCast_zsmul, natCast_zsmul]; exact hmn
    have h2 : (((2 * m : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)) • b = 0 := by
      rw [sub_smul, h1, sub_self]
    have h3 : ω a ((((2 * m : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)) • b) = 0 := by rw [h2, map_zero]
    rw [map_zsmul, smul_eq_mul] at h3
    rcases mul_eq_zero.mp h3 with h4 | h4
    · push_cast at h4; omega
    · exact hb h4
  have hmem : ∀ n : ℕ, (fun n : ℕ => a + (2 * n : ℕ) • b) n ∈ ((e.repr x).support : Set Λ) := by
    intro n
    simp only [Finset.mem_coe, Finsupp.mem_support_iff]
    rw [← hstep n]
    exact hne
  exact (Set.infinite_of_injective_forall_mem hinj hmem) (Finset.finite_toSet _)

/-- **The centre of the symmetric part of a twisted group algebra.**  In a twisted group algebra
over a domain with a skew form `ω`, let `S` be a subalgebra containing all the symmetric elements
`e b + e (-b)`.  An element of `S` is central in `S` exactly when its coordinates vanish outside
the set of the `a` with `q ^ (2 ω a b) = 1` for all `b`. -/
theorem mem_center_iff_repr
    (hmul : ∀ a b, e a * e b = ((q ^ ω a b : Rˣ) : R) • e (a + b))
    (hskew : ∀ a b, ω a b = -ω b a) (S : Subalgebra R T) (hS : ∀ b, e b + e (-b) ∈ S) (x : S) :
    x ∈ Subalgebra.center R S ↔
      ∀ a, e.repr (x : T) a ≠ 0 → ∀ b, q ^ (2 * ω a b) = 1 := by
  constructor
  · intro hx a ha b
    by_contra hab
    rw [Subalgebra.mem_center_iff] at hx
    have hcomm : ∀ b, (x : T) * (e b + e (-b)) = (e b + e (-b)) * (x : T) := fun b =>
      (congrArg Subtype.val (hx ⟨e b + e (-b), hS b⟩)).symm
    exact ha (repr_eq_zero_of_commute_symmetric e q ω hmul hskew (x : T) hcomm a b hab)
  · intro hx
    have h := mem_center_of_repr e q ω hmul hskew (x : T) hx
    rw [Subalgebra.mem_center_iff] at h ⊢
    intro y
    exact Subtype.ext (h (y : T))

end TwistedCenter

namespace QuantumTorus

variable {R : Type*} [CommRing R] {Λ : Type*} [AddCommGroup Λ] (ω : Λ →+ Λ →+ ℤ)

/-- **The Frobenius homomorphism of quantum tori.**  For a unit `ζ` and a natural number `N`, the
homomorphism of algebras from the quantum torus at the parameter `ζ ^ N ^ 2` to the quantum torus
at the parameter `ζ` which sends the generator `e a` to `e (N • a)`. -/
noncomputable def frobenius (ζ : Rˣ) (N : ℕ) :
    QuantumTorus R (ζ ^ N ^ 2) ω →ₐ[R] QuantumTorus R ζ ω :=
  lift (fun a => e ζ ω (N • a))
    (fun a b => by
      have h : ω (N • a) (N • b) = ((N ^ 2 : ℕ) : ℤ) * ω a b := by
        simp only [map_nsmul, AddMonoidHom.nsmul_apply, nsmul_eq_mul]
        push_cast
        ring
      rw [e_mul_e, h, smul_add, ← zpow_natCast ζ (N ^ 2), ← zpow_mul])
    (by rw [smul_zero, e_zero])

/-- The Frobenius homomorphism sends the generator `e a` to `e (N • a)`. -/
theorem frobenius_e (ζ : Rˣ) (N : ℕ) (a : Λ) :
    frobenius ω ζ N (e (ζ ^ N ^ 2) ω a) = e ζ ω (N • a) :=
  lift_e _ _ _ a

/-- The Frobenius homomorphism commutes with the involutions `sigma`. -/
theorem frobenius_sigma (ζ : Rˣ) (N : ℕ) (x : QuantumTorus R (ζ ^ N ^ 2) ω) :
    frobenius ω ζ N (sigma (ζ ^ N ^ 2) ω x) = sigma ζ ω (frobenius ω ζ N x) := by
  have h : (frobenius ω ζ N).comp
        (sigma (ζ ^ N ^ 2) ω : QuantumTorus R (ζ ^ N ^ 2) ω →ₐ[R] QuantumTorus R (ζ ^ N ^ 2) ω) =
      (sigma ζ ω : QuantumTorus R ζ ω →ₐ[R] QuantumTorus R ζ ω).comp (frobenius ω ζ N) :=
    algHom_ext fun a => by
      change frobenius ω ζ N (sigma (ζ ^ N ^ 2) ω (e (ζ ^ N ^ 2) ω a)) =
        sigma ζ ω (frobenius ω ζ N (e (ζ ^ N ^ 2) ω a))
      rw [sigma_e, frobenius_e, frobenius_e, sigma_e, smul_neg]
  exact congrArg (fun f => f x) h

/-- The coordinates of the image of `x` under the Frobenius homomorphism are those of `x`, moved
along `a ↦ N • a`. -/
theorem repr_frobenius (ζ : Rˣ) (N : ℕ) (x : QuantumTorus R (ζ ^ N ^ 2) ω) :
    (basis ζ ω).repr (frobenius ω ζ N x) =
      Finsupp.mapDomain (fun a : Λ => N • a) ((basis (ζ ^ N ^ 2) ω).repr x) := by
  have h : ((basis ζ ω).repr : QuantumTorus R ζ ω →ₗ[R] Λ →₀ R) ∘ₗ
        (frobenius ω ζ N).toLinearMap =
      Finsupp.lmapDomain R R (fun a : Λ => N • a) ∘ₗ
        ((basis (ζ ^ N ^ 2) ω).repr : QuantumTorus R (ζ ^ N ^ 2) ω →ₗ[R] Λ →₀ R) :=
    linearMap_ext fun a => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearEquiv.coe_coe,
        frobenius_e, repr_e, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  exact congrArg (fun f => f x) h

/-- The Frobenius homomorphism is injective when multiplication by `N` is injective on the
lattice. -/
theorem frobenius_injective (ζ : Rˣ) {N : ℕ} (hN : Function.Injective fun a : Λ => N • a) :
    Function.Injective (frobenius ω ζ N) := by
  intro x y hxy
  apply (basis (ζ ^ N ^ 2) ω).repr.injective
  apply Finsupp.mapDomain_injective hN
  rw [← repr_frobenius, ← repr_frobenius, hxy]

/-- An element of the quantum torus at `ζ` whose coordinates vanish outside the multiples of `N`
is in the image of the Frobenius homomorphism, when multiplication by `N` is injective on the
lattice. -/
theorem exists_frobenius_eq (ζ : Rˣ) {N : ℕ} (hN : Function.Injective fun a : Λ => N • a)
    (y : QuantumTorus R ζ ω) (hy : ∀ c, (basis ζ ω).repr y c ≠ 0 → ∃ a : Λ, N • a = c) :
    ∃ x, frobenius ω ζ N x = y := by
  refine ⟨(basis (ζ ^ N ^ 2) ω).repr.symm
    (Finsupp.comapDomain (fun a : Λ => N • a) ((basis ζ ω).repr y) hN.injOn), ?_⟩
  apply (basis ζ ω).repr.injective
  rw [repr_frobenius, LinearEquiv.apply_symm_apply]
  exact Finsupp.mapDomain_comapDomain _ hN _ fun c hc =>
    hy c (Finsupp.mem_support_iff.1 hc)

/-- The Frobenius homomorphism between the symmetric parts of the quantum tori at the parameters
`ζ ^ N ^ 2` and `ζ`: the restriction of `Skein.QuantumTorus.frobenius`. -/
noncomputable def frobeniusSymmetric (ζ : Rˣ) (N : ℕ) :
    symmetricSubalgebra (R := R) (ζ ^ N ^ 2) ω →ₐ[R] symmetricSubalgebra (R := R) ζ ω :=
  ((frobenius ω ζ N).comp (symmetricSubalgebra (ζ ^ N ^ 2) ω).val).codRestrict
    (symmetricSubalgebra ζ ω) fun x => by
      rw [mem_symmetricSubalgebra, AlgHom.comp_apply, ← frobenius_sigma]
      exact congrArg _ (mem_symmetricSubalgebra.1 x.2)

/-- The underlying element of the image of `x` under the Frobenius homomorphism of the symmetric
parts. -/
theorem coe_frobeniusSymmetric (ζ : Rˣ) (N : ℕ) (x : symmetricSubalgebra (R := R) (ζ ^ N ^ 2) ω) :
    (frobeniusSymmetric ω ζ N x : QuantumTorus R ζ ω) = frobenius ω ζ N x :=
  rfl

/-- The Frobenius homomorphism of the symmetric parts sends the symmetric element of `a` to the
symmetric element of `N • a`. -/
theorem frobeniusSymmetric_threaded (ζ : Rˣ) (N : ℕ) (a : Λ) :
    frobeniusSymmetric ω ζ N (threaded (ζ ^ N ^ 2) ω a) = threaded ζ ω (N • a) := by
  apply Subtype.ext
  rw [coe_frobeniusSymmetric, coe_threaded, coe_threaded, map_add, frobenius_e, frobenius_e,
    smul_neg]

/-- The Frobenius homomorphism of the symmetric parts is injective when multiplication by `N` is
injective on the lattice. -/
theorem frobeniusSymmetric_injective (ζ : Rˣ) {N : ℕ}
    (hN : Function.Injective fun a : Λ => N • a) :
    Function.Injective (frobeniusSymmetric (R := R) ω ζ N) := fun _ _ hxy =>
  Subtype.ext (frobenius_injective ω ζ hN (congrArg Subtype.val hxy))

/-- For a unit `ζ` whose square has order `N`, a pair of integers `a` has
`ζ ^ (2 * detForm a b) = 1` for all `b` exactly when it is a multiple of `N`. -/
theorem forall_zpow_two_mul_detForm_eq_one_iff (ζ : Rˣ) {N : ℕ} (hN : N = orderOf (ζ ^ 2))
    (a : ℤ × ℤ) : (∀ b, ζ ^ (2 * detForm a b) = 1) ↔ ∃ c : ℤ × ℤ, N • c = a := by
  have key : ∀ k : ℤ, ζ ^ (2 * k) = 1 ↔ (N : ℤ) ∣ k := fun k => by
    rw [hN, orderOf_dvd_iff_zpow_eq_one, zpow_mul, zpow_ofNat]
  constructor
  · intro h
    obtain ⟨c1, hc1⟩ := (key _).1 (h (0, 1))
    obtain ⟨c2, hc2⟩ := (key _).1 (h (-1, 0))
    have h1 : a.1 = N * c1 := by simpa [detForm_apply] using hc1
    have h2 : a.2 = N * c2 := by simpa [detForm_apply] using hc2
    exact ⟨(c1, c2), Prod.ext (by rw [Prod.smul_fst, nsmul_eq_mul, h1])
      (by rw [Prod.smul_snd, nsmul_eq_mul, h2])⟩
  · rintro ⟨c, rfl⟩ b
    rw [key, detForm_apply]
    refine ⟨c.1 * b.2 - c.2 * b.1, ?_⟩
    rw [Prod.smul_fst, Prod.smul_snd, nsmul_eq_mul, nsmul_eq_mul]
    ring

/-- Multiplication by a positive natural number is injective on `ℤ × ℤ`. -/
theorem nsmul_injective_int_prod {N : ℕ} (hN : N ≠ 0) :
    Function.Injective fun a : ℤ × ℤ => N • a := by
  intro a b hab
  have hN' : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have h1 := congrArg Prod.fst hab
  have h2 := congrArg Prod.snd hab
  simp only [Prod.smul_fst, Prod.smul_snd] at h1 h2
  rw [nsmul_eq_mul, nsmul_eq_mul] at h1 h2
  exact Prod.ext (mul_left_cancel₀ hN' h1) (mul_left_cancel₀ hN' h2)

/-- **The centre of the symmetric part of the rank two quantum torus at a root of unity.**  Over a
domain, let `ζ` be a unit whose square has finite order `N`.  The centre of the symmetric part of
the quantum torus of `ℤ × ℤ` with the determinant form at the parameter `ζ` is the image of the
Frobenius homomorphism from the symmetric part at the parameter `ζ ^ N ^ 2`. -/
theorem range_frobeniusSymmetric_detForm [IsDomain R] (ζ : Rˣ) {N : ℕ} (hN : N = orderOf (ζ ^ 2))
    (hN0 : N ≠ 0) :
    (frobeniusSymmetric (R := R) detForm ζ N).range =
      Subalgebra.center R (symmetricSubalgebra (R := R) ζ detForm) := by
  have hmul : ∀ a b, basis ζ detForm a * basis ζ detForm b =
      ((ζ ^ detForm a b : Rˣ) : R) • basis (R := R) ζ detForm (a + b) := fun a b => by
    simp only [basis_apply, e_mul_e]
  have hskew : ∀ a b, detForm a b = -detForm b a := fun a b => detForm_swap b a
  have hS : ∀ b, basis ζ detForm b + basis ζ detForm (-b) ∈
      symmetricSubalgebra (R := R) ζ detForm := fun b => by
    simp only [basis_apply]
    exact e_add_e_neg_mem_symmetricSubalgebra b
  have hinj := nsmul_injective_int_prod hN0
  ext y
  rw [TwistedCenter.mem_center_iff_repr (basis ζ detForm) ζ detForm hmul hskew _ hS,
    AlgHom.mem_range]
  constructor
  · rintro ⟨x, rfl⟩ a ha
    rw [coe_frobeniusSymmetric, repr_frobenius] at ha
    obtain ⟨c, -, hc⟩ := Finset.mem_image.1
      (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 ha))
    exact (forall_zpow_two_mul_detForm_eq_one_iff ζ hN a).2 ⟨c, hc⟩
  · intro hy
    obtain ⟨x, hx⟩ := exists_frobenius_eq detForm ζ hinj (y : QuantumTorus R ζ detForm)
      fun c hc => (forall_zpow_two_mul_detForm_eq_one_iff ζ hN c).1 (hy c hc)
    have hxs : x ∈ symmetricSubalgebra (R := R) (ζ ^ N ^ 2) detForm := by
      rw [mem_symmetricSubalgebra]
      apply frobenius_injective detForm ζ hinj
      rw [frobenius_sigma, hx]
      exact mem_symmetricSubalgebra.1 y.2
    exact ⟨⟨x, hxs⟩, Subtype.ext hx⟩

end QuantumTorus

end Skein
