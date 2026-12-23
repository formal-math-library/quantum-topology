/-
A derivation near a point at which it has a coordinate.
-/
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.RingHom.Etale

/-!
# Derivations at a point with a coordinate

Let `d` be a derivation of a ring `S`, `m` an ideal and `τ` an element of `m` such that `τ d` is
the identity of `m` up to `m ^ 2`. Then `τ d` is `n` on `m ^ n` up to `m ^ (n + 1)`, also in
modules with a connection over `d`. So a stable submodule whose elements of high order are multiples
of `m` contains every element of order one as such a multiple.

* `Derivation.IsEulerAt`: the condition, `Derivation.isEulerAt_of_etale`: étale coordinates.
* `Derivation.IsEulerAt.inf_smul_top_le`: elements of stable submodules that vanish at the point.
-/

open Polynomial

namespace Derivation

section Module

variable {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]

/-- At the ideal `m` the element `τ` is a coordinate of the derivation `d`: it lies in `m`, and
`τ d` is the identity up to order two. -/
structure IsEulerAt (d : Derivation k S S) (m : Ideal S) (τ : S) : Prop where
  mem : τ ∈ m
  sub_mem : ∀ a ∈ m, a - τ * d a ∈ m ^ 2

variable {d : Derivation k S S} {m : Ideal S} {τ : S}

/-- On elements of order `n` the product with the coordinate is `n` up to order `n + 1`. -/
theorem IsEulerAt.nsmul_sub_mem (h : d.IsEulerAt m τ) (n : ℕ) {a : S} (ha : a ∈ m ^ n) :
    n • a - τ * d a ∈ m ^ (n + 1) := by
  induction n generalizing a with
  | zero => simpa using neg_mem (m.mul_mem_right (d a) h.mem)
  | succ n ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun b hb c hc ↦ ?_) fun b c hb hc ↦ ?_
    · have e : (n + 1) • (b * c) - τ * d (b * c) =
          (n • b - τ * d b) * c + b * (c - τ * d c) := by
        simp only [leibniz, smul_eq_mul, nsmul_eq_mul]
        push_cast
        ring
      rw [e]
      refine add_mem ?_ ?_
      · rw [pow_succ]
        exact Ideal.mul_mem_mul (ih hb) hc
      · rw [show n + 1 + 1 = n + 2 by ring, pow_add]
        exact Ideal.mul_mem_mul hb (h.sub_mem c hc)
    · have e : (n + 1) • (b + c) - τ * d (b + c) =
          ((n + 1) • b - τ * d b) + ((n + 1) • c - τ * d c) := by
        rw [map_add, smul_add]
        ring
      rw [e]
      exact add_mem hb hc

variable {W : Type*} [AddCommGroup W] [Module S W] {D : W →+ W}

/-- The same in a module with a connection. -/
theorem IsEulerAt.nsmul_sub_mem_smul (h : d.IsEulerAt m τ)
    (hD : ∀ (s : S) (x : W), D (s • x) = d s • x + s • D x) (n : ℕ) {x : W}
    (hx : x ∈ m ^ n • (⊤ : Submodule S W)) :
    n • x - τ • D x ∈ m ^ (n + 1) • (⊤ : Submodule S W) := by
  refine Submodule.smul_induction_on hx (fun a ha y _ ↦ ?_) fun y z hy hz ↦ ?_
  · have e : n • a • y - τ • D (a • y) = (n • a - τ * d a) • y - (a * τ) • D y := by
      rw [hD, sub_smul, smul_add, mul_smul, mul_comm, mul_smul, smul_assoc]
      abel
    rw [e]
    refine _root_.sub_mem (Submodule.smul_mem_smul (h.nsmul_sub_mem n ha) Submodule.mem_top)
      (Submodule.smul_mem_smul ?_ Submodule.mem_top)
    rw [pow_succ]
    exact Ideal.mul_mem_mul ha h.mem
  · have e : n • (y + z) - τ • D (y + z) = (n • y - τ • D y) + (n • z - τ • D z) := by
      rw [map_add, smul_add, smul_add]
      abel
    rw [e]
    exact add_mem hy hz

/-- **Elements of a stable submodule that vanish at the point** in the whole module do so in the
submodule, if those of high order do. -/
theorem IsEulerAt.inf_smul_top_le [Algebra ℚ S] (h : d.IsEulerAt m τ)
    (hD : ∀ (s : S) (x : W), D (s • x) = d s • x + s • D x) {N : Submodule S W}
    (hN : ∀ x ∈ N, D x ∈ N) {n : ℕ} (hn : N ⊓ m ^ n • ⊤ ≤ m • N) : N ⊓ m • ⊤ ≤ m • N := by
  have key (i : ℕ) : ∀ x ∈ N ⊓ m • (⊤ : Submodule S W), ∃ y ∈ N ⊓ m ^ (i + 1) • ⊤,
      x - y ∈ m • N := by
    induction i with
    | zero => exact fun x hx ↦ ⟨x, by simpa using hx, by simp⟩
    | succ i ih =>
      intro x hx
      obtain ⟨y, ⟨hy, hy'⟩, hxy⟩ := ih x hx
      obtain ⟨c, hu⟩ : ∃ c : S, c * ((i + 1 : ℕ) : S) = 1 :=
        ⟨algebraMap ℚ S ((i + 1 : ℕ) : ℚ)⁻¹, by
          rw [← _root_.map_natCast (algebraMap ℚ S) (i + 1), ← _root_.map_mul,
            inv_mul_cancel₀ (Nat.cast_ne_zero.2 i.succ_ne_zero), _root_.map_one]⟩
      refine ⟨y - (c * τ) • D y, ⟨_root_.sub_mem hy (N.smul_mem _ (hN y hy)),
        ?_⟩, ?_⟩
      · have e : y - (c * τ) • D y = c • ((i + 1) • y - τ • D y) := by
          rw [smul_sub, ← Nat.cast_smul_eq_nsmul S, ← mul_smul, hu, one_smul, mul_smul]
        rw [e]
        exact Submodule.smul_mem _ _ (h.nsmul_sub_mem_smul hD (i + 1) hy')
      · have e : x - (y - (c * τ) • D y) = (x - y) + (c * τ) • D y := by abel
        rw [e]
        exact add_mem hxy (Submodule.smul_mem_smul (m.mul_mem_left _ h.mem) (hN y hy))
  intro x hx
  obtain ⟨y, hy, hxy⟩ := key n x hx
  have : y ∈ m • N := hn ⟨hy.1, Submodule.smul_mono_left (Ideal.pow_le_pow_right n.le_succ) hy.2⟩
  simpa using add_mem hxy this

end Module

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- A derivation that kills an étale coordinate is zero. -/
theorem eq_zero_of_etale {φ : k[X] →ₐ[k] A} (hφ : φ.toRingHom.Etale) {M : Type*} [AddCommGroup M]
    [Module A M] [Module k M] [IsScalarTower k A M] {δ : Derivation k A M} (h : δ (φ X) = 0) :
    δ = 0 := by
  let _ : Algebra k[X] A := φ.toRingHom.toAlgebra
  have : IsScalarTower k k[X] A := .of_algebraMap_eq' φ.comp_algebraMap.symm
  have : Algebra.Etale k[X] A := hφ
  let _ : Module k[X] M := Module.compHom M (algebraMap k[X] A)
  have : IsScalarTower k[X] A M := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower k k[X] M := .of_algebraMap_smul fun c x ↦ by
    rw [← algebraMap_smul A (algebraMap k k[X] c), ← IsScalarTower.algebraMap_apply,
      algebraMap_smul]
  have hp (p : k[X]) : δ (φ p) = 0 :=
    DFunLike.congr_fun (Polynomial.derivation_ext h : δ.compAlgebraMap k[X] = 0) p
  let δ' : Derivation k[X] A M := Derivation.mk'
    { toFun := δ, map_add' := map_add δ, map_smul' := fun p a ↦ by
        rw [Algebra.smul_def, leibniz, show δ (algebraMap k[X] A p) = 0 from hp p, smul_zero,
          add_zero, algebraMap_smul, RingHom.id_apply] }
    fun a b ↦ δ.leibniz a b
  refine Derivation.ext fun a ↦ ?_
  have : δ' a = 0 := by
    rw [← liftKaehlerDifferential_comp_D δ' a, Subsingleton.elim (KaehlerDifferential.D k[X] A a) 0,
      map_zero]
  exact this

variable {D : Derivation k A A}

/-- **Taylor's formula** up to order two for an étale coordinate. -/
theorem sub_sub_mem_of_etale {φ : k[X] →ₐ[k] A} (hφ : φ.toRingHom.Etale) (h : D (φ X) = 1)
    (w : A →ₐ[k] k) (a : A) :
    a - algebraMap k A (w a) - (φ X - algebraMap k A (w (φ X))) * D a ∈ RingHom.ker w ^ 2 := by
  set m := RingHom.ker w
  have hm (b : A) : b - algebraMap k A (w b) ∈ m := by simp [m, RingHom.mem_ker]
  let δ : Derivation k A (A ⧸ m ^ 2) := Derivation.mk'
    ((Submodule.mkQ (m ^ 2)).restrictScalars k ∘ₗ
      (LinearMap.id - (Algebra.linearMap k A) ∘ₗ w.toLinearMap)) fun b c ↦ by
    refine (Submodule.Quotient.eq _).2 ?_
    have : b * c - algebraMap k A (w (b * c)) -
        (b * (c - algebraMap k A (w c)) + c * (b - algebraMap k A (w b))) =
        - ((b - algebraMap k A (w b)) * (c - algebraMap k A (w c))) := by
      rw [map_mul, map_mul]
      ring
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, Algebra.linearMap_apply, smul_eq_mul]
    rw [this, pow_two]
    exact neg_mem (Ideal.mul_mem_mul (hm b) (hm c))
  set t := φ X - algebraMap k A (w (φ X))
  let e : Derivation k A (A ⧸ m ^ 2) :=
    (LinearMap.toSpanSingleton A (A ⧸ m ^ 2) (Submodule.Quotient.mk t)).compDer D
  have h' : δ - e = 0 := eq_zero_of_etale hφ (by
    rw [sub_apply, show e (φ X) = D (φ X) • Submodule.Quotient.mk t from rfl, h, one_smul]
    exact sub_self _)
  have h'' : (Submodule.Quotient.mk (a - algebraMap k A (w a)) : A ⧸ m ^ 2) =
    Submodule.Quotient.mk (D a * t) := sub_eq_zero.1 (DFunLike.congr_fun h' a)
  rw [mul_comm]
  exact (Submodule.Quotient.eq _).1 h''

/-- An étale coordinate is a coordinate at every point. -/
theorem isEulerAt_of_etale {φ : k[X] →ₐ[k] A} (hφ : φ.toRingHom.Etale) (h : D (φ X) = 1)
    (w : A →ₐ[k] k) : D.IsEulerAt (RingHom.ker w) (φ X - algebraMap k A (w (φ X))) where
  mem := by simp [RingHom.mem_ker]
  sub_mem a ha := by
    have := sub_sub_mem_of_etale hφ h w a
    rwa [(ha : w a = 0), map_zero, sub_zero] at this

end Derivation
