/-
Algebras with a threaded basis: maps out of them, and the symmetric part of the quantum torus.
-/
import Canon.Lemmas.Skein.TorusProductToSum
import Canon.Lemmas.Skein.QuantumTorus
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Algebras with a threaded basis

Frohman and Gelca compare the skein algebra of the torus with the symmetric part of the quantum
torus through the product-to-sum formula, which holds for the threaded elements on either side.
This file isolates the algebra behind the comparison map.

A *threaded family* in an algebra `K` over a commutative ring `R` with a unit `z` is a family
`t : ℤ × ℤ → K` with `t 0 = 2`, `t (-v) = t v` and
`t v * t w = z ^ det v w • t (v + w) + z ^ (-det v w) • t (v - w)`.

## Main results

* `Skein.TorusProductToSum.exists_algHom_of_basis`: if `1` and the `t v`, `v` in a half-plane of
  representatives of the non-zero vectors up to sign, form a basis of `K`, then `K` maps to any
  algebra with a threaded family, compatibly with the families.
* `Skein.TorusProductToSum.exists_basis_symmetricSubalgebra`: the symmetric part of the quantum
  torus on `ℤ × ℤ` has such a basis, made of `1` and the elements `e v + e (-v)`.
* `Skein.TorusProductToSum.isThreadedFamily_threaded`: the elements `e v + e (-v)` of the
  quantum torus with the determinant form are a threaded family.
-/

open Polynomial

namespace Skein
namespace TorusProductToSum

variable {R K K' : Type*} [CommRing R] [Ring K] [Algebra R K] [Ring K'] [Algebra R K']

/-- A family `t : ℤ × ℤ → K` with the formal properties of the threaded curves on the torus:
`t 0 = 2`, `t (-v) = t v` and the product-to-sum formula. -/
def IsThreadedFamily (z : Rˣ) (t : ℤ × ℤ → K) : Prop :=
  t 0 = 2 ∧ (∀ v, t (-v) = t v) ∧
    ∀ v w, t v * t w = zp z (det v w) • t (v + w) + zp z (-det v w) • t (v - w)

/-- The half-plane of representatives of the non-zero integer vectors up to sign:
`p > 0`, or `p = 0` and `q > 0`. -/
def IsRep (v : ℤ × ℤ) : Prop := 0 < v.1 ∨ (v.1 = 0 ∧ 0 < v.2)

/-- Every integer vector is zero, a representative, or the negative of one. -/
theorem eq_zero_or_isRep_or_isRep_neg (v : ℤ × ℤ) : v = 0 ∨ IsRep v ∨ IsRep (-v) := by
  rcases lt_trichotomy v.1 0 with h | h | h
  · exact Or.inr (Or.inr (Or.inl (by simpa using h)))
  · rcases lt_trichotomy v.2 0 with h' | h' | h'
    · exact Or.inr (Or.inr (Or.inr ⟨by simpa using h, by simpa using h'⟩))
    · exact Or.inl (Prod.ext h h')
    · exact Or.inr (Or.inl (Or.inr ⟨h, h'⟩))
  · exact Or.inr (Or.inl (Or.inl h))

/-- The family consisting of `1` and the `t v` for `v` in the half-plane of representatives. -/
def repFamily (t : ℤ × ℤ → K) : Option {v : ℤ × ℤ // IsRep v} → K
  | none => 1
  | some v => t v

/-- A linear map that sends `1` to `1` and the representatives `t v` to `t' v` sends every
`t v` to `t' v`. -/
theorem map_threaded_of_rep {z : Rˣ} {t : ℤ × ℤ → K} {t' : ℤ × ℤ → K'}
    (ht : IsThreadedFamily z t) (ht' : IsThreadedFamily z t') (φ : K →ₗ[R] K')
    (h1 : φ 1 = 1) (hφ : ∀ v, IsRep v → φ (t v) = t' v) (v : ℤ × ℤ) : φ (t v) = t' v := by
  rcases eq_zero_or_isRep_or_isRep_neg v with rfl | h | h
  · rw [ht.1, ht'.1, ← one_add_one_eq_two, map_add, h1, one_add_one_eq_two]
  · exact hφ v h
  · rw [← ht.2.1 v, ← ht'.2.1 v]
    exact hφ _ h

/-- **Universal property of an algebra with a threaded basis.** If `1` and the `t v`, `v` a
representative, form a basis of `K`, then for every threaded family `t'` in an algebra `K'` there
is an algebra map `K → K'` sending each `t v` to `t' v`. -/
theorem exists_algHom_of_basis {z : Rˣ} {t : ℤ × ℤ → K} {t' : ℤ × ℤ → K'}
    (ht : IsThreadedFamily z t) (b : Module.Basis (Option {v : ℤ × ℤ // IsRep v}) R K)
    (hb : ∀ o, b o = repFamily t o) (ht' : IsThreadedFamily z t') :
    ∃ φ : K →ₐ[R] K', ∀ v, φ (t v) = t' v := by
  set φ : K →ₗ[R] K' := b.constr R (repFamily t') with hφdef
  have hφb : ∀ o, φ (b o) = repFamily t' o := fun o => b.constr_basis R _ o
  have h1 : φ 1 = 1 := by
    have := hφb none
    rwa [hb none] at this
  have hφt : ∀ v, φ (t v) = t' v := by
    apply map_threaded_of_rep ht ht' φ h1
    intro v hv
    have := hφb (some ⟨v, hv⟩)
    rwa [hb] at this
  have hmul : ∀ x y, φ (x * y) = φ x * φ y := by
    have key : (LinearMap.mul R K).compr₂ φ = (LinearMap.mul R K').compl₁₂ φ φ := by
      apply b.ext
      intro i
      apply b.ext
      intro j
      simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.compl₁₂_apply]
      rw [hb i, hb j]
      rcases i with _ | v
      · simp only [repFamily, one_mul, h1]
      rcases j with _ | w
      · simp only [repFamily, mul_one, h1]
      simp only [repFamily]
      rw [ht.2.2, map_add, map_smul, map_smul, hφt, hφt, hφt, hφt, ht'.2.2]
    intro x y
    exact congrArg (fun f => f x y) key
  exact ⟨AlgHom.ofLinearMap φ h1 hmul, hφt⟩

section quantumTorus

open QuantumTorus

variable {q : Rˣ} {ω : ℤ × ℤ →+ ℤ × ℤ →+ ℤ}

/-- The vector indexed by an element of the index type of `repFamily`: `0` for the unit, the
representative itself otherwise. -/
def repIndex : Option {v : ℤ × ℤ // IsRep v} → ℤ × ℤ
  | none => 0
  | some v => v

/-- `0` is no representative. -/
theorem not_isRep_zero : ¬ IsRep (0 : ℤ × ℤ) := by
  rintro (h | ⟨-, h⟩) <;> simp at h

/-- A representative is not the negative of a representative. -/
theorem not_isRep_neg {v : ℤ × ℤ} (hv : IsRep v) : ¬ IsRep (-v) := by
  rcases hv with h | ⟨h0, h⟩
  · rintro (h' | ⟨h', -⟩)
    · simp only [Prod.fst_neg] at h'; linarith
    · simp only [Prod.fst_neg] at h'; linarith
  · rintro (h' | ⟨-, h'⟩)
    · simp only [Prod.fst_neg] at h'; linarith
    · simp only [Prod.snd_neg] at h'; linarith

/-- `repIndex` is injective. -/
theorem repIndex_injective : Function.Injective repIndex := by
  rintro (_ | ⟨v, hv⟩) (_ | ⟨w, hw⟩) h
  · rfl
  · simp only [repIndex] at h; subst h; exact absurd hw not_isRep_zero
  · simp only [repIndex] at h; subst h; exact absurd hv not_isRep_zero
  · simp only [repIndex] at h; subst h; rfl

/-- The coordinates of `sigma x` in the basis `e` are those of `x` at the negative index. -/
theorem repr_sigma (x : QuantumTorus R q ω) (a : ℤ × ℤ) :
    (basis q ω).repr (sigma q ω x) a = (basis q ω).repr x (-a) := by
  have key : (Finsupp.lapply a ∘ₗ (basis q ω).repr.toLinearMap) ∘ₗ
      (sigma q ω : QuantumTorus R q ω ≃ₐ[R] QuantumTorus R q ω).toLinearMap =
      Finsupp.lapply (-a) ∘ₗ (basis q ω).repr.toLinearMap := by
    apply (basis q ω).ext
    intro b
    change (basis q ω).repr (sigma q ω (basis q ω b)) a = (basis q ω).repr (basis q ω b) (-a)
    rw [basis_apply, sigma_e, ← basis_apply, ← basis_apply, Module.Basis.repr_self,
      Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : -b = a
    · rw [if_pos h, if_pos (by rw [← h, neg_neg])]
    · rw [if_neg h, if_neg (fun h' => h (by rw [h', neg_neg]))]
  exact congrArg (fun f => f x) key

/-- The coordinates of a symmetric element at the unit and at the representatives. -/
noncomputable def symCoord (q : Rˣ) (ω : ℤ × ℤ →+ ℤ × ℤ →+ ℤ) :
    symmetricSubalgebra q ω →ₗ[R] (Option {v : ℤ × ℤ // IsRep v} →₀ R) :=
  Finsupp.lcomapDomain repIndex repIndex_injective ∘ₗ (basis q ω).repr.toLinearMap ∘ₗ
    (symmetricSubalgebra q ω).val.toLinearMap

/-- Unfolding of `symCoord`. -/
theorem symCoord_apply (x : symmetricSubalgebra q ω) (o : Option {v : ℤ × ℤ // IsRep v}) :
    symCoord q ω x o = (basis q ω).repr (x : QuantumTorus R q ω) (repIndex o) := rfl

/-- The coordinates of `1` and of the symmetric elements `threaded v` at the representatives
are the unit vectors. -/
theorem symCoord_repFamily (o : Option {v : ℤ × ℤ // IsRep v}) :
    symCoord q ω (repFamily (threaded q ω) o) = Finsupp.single o 1 := by
  ext o'
  rw [symCoord_apply, Finsupp.single_apply]
  rcases o with _ | ⟨v, hv⟩
  · simp only [repFamily, OneMemClass.coe_one]
    rw [← e_zero (q := q) (ω := ω), ← basis_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h : none = o'
    · subst h; simp [repIndex]
    · rw [if_neg h, if_neg]
      intro h'
      exact h (repIndex_injective (by simpa [repIndex] using h'))
  · simp only [repFamily, coe_threaded, map_add, Finsupp.add_apply]
    rw [← basis_apply, ← basis_apply, Module.Basis.repr_self, Module.Basis.repr_self,
      Finsupp.single_apply, Finsupp.single_apply]
    rcases o' with _ | ⟨w, hw⟩
    · have h1 : ¬ v = repIndex none := by
        simp only [repIndex]; rintro rfl; exact not_isRep_zero hv
      have h2 : ¬ -v = repIndex none := by
        simp only [repIndex]; intro h
        have : v = 0 := by simpa using h
        subst this; exact not_isRep_zero hv
      simp [h1, h2]
    · have h2 : ¬ -v = repIndex (some ⟨w, hw⟩) := by
        simp only [repIndex]; rintro rfl; exact not_isRep_neg hv hw
      rw [if_neg h2, add_zero]
      by_cases h : v = w
      · subst h; simp [repIndex]
      · rw [if_neg (by simpa [repIndex] using h), if_neg]
        intro h'
        apply h
        simpa using h'

/-- A symmetric element whose coordinates at the unit and at the representatives vanish is
zero. -/
theorem eq_zero_of_symCoord_eq_zero (x : symmetricSubalgebra q ω) (hx : symCoord q ω x = 0) :
    x = 0 := by
  apply Subtype.ext
  apply (basis q ω).repr.injective
  ext a
  have hcoord : ∀ o, (basis q ω).repr (x : QuantumTorus R q ω) (repIndex o) = 0 := fun o => by
    rw [← symCoord_apply, hx, Finsupp.zero_apply]
  rw [ZeroMemClass.coe_zero, map_zero, Finsupp.zero_apply]
  rcases eq_zero_or_isRep_or_isRep_neg a with rfl | h | h
  · exact hcoord none
  · exact hcoord (some ⟨a, h⟩)
  · have hx' : sigma q ω (x : QuantumTorus R q ω) = x := mem_symmetricSubalgebra.mp x.2
    rw [← hx', repr_sigma]
    exact hcoord (some ⟨-a, h⟩)

/-- The coordinate map `symCoord` is injective. -/
theorem symCoord_injective : Function.Injective (symCoord q ω (R := R)) := by
  intro x y h
  have h1 : symCoord q ω (x - y) = 0 := by
    rw [LinearMap.map_sub (symCoord q ω) x y, h, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_symCoord_eq_zero (x - y) h1)

/-- **Basis of the symmetric part of the quantum torus** on `ℤ × ℤ`: the unit together with
the elements `threaded v = e v + e (-v)` for `v` in the half-plane of representatives. -/
theorem exists_basis_symmetricSubalgebra (q : Rˣ) (ω : ℤ × ℤ →+ ℤ × ℤ →+ ℤ) :
    ∃ b : Module.Basis (Option {v : ℤ × ℤ // IsRep v}) R (symmetricSubalgebra q ω),
      ∀ o, b o = repFamily (threaded q ω) o := by
  have hsurj : Function.Surjective (symCoord q ω (R := R)) := by
    intro l
    refine ⟨Finsupp.linearCombination R (repFamily (threaded q ω)) l, ?_⟩
    have : symCoord q ω ∘ₗ Finsupp.linearCombination R (repFamily (threaded q ω))
        = LinearMap.id := by
      apply Finsupp.lhom_ext'
      intro o
      apply LinearMap.ext_ring
      simp [symCoord_repFamily]
    exact congrArg (fun f => f l) this
  refine ⟨Module.Basis.ofRepr (LinearEquiv.ofBijective (symCoord q ω)
    ⟨symCoord_injective, hsurj⟩), fun o => ?_⟩
  apply symCoord_injective
  rw [symCoord_repFamily]
  exact (LinearEquiv.ofBijective (symCoord q ω) ⟨symCoord_injective, hsurj⟩).apply_symm_apply _

/-- The symmetric elements `threaded v = e v + e (-v)` of the quantum torus of the determinant
form are a threaded family. -/
theorem isThreadedFamily_threaded (A : Rˣ) :
    IsThreadedFamily A (fun v : ℤ × ℤ => threaded (R := R) A detForm v) :=
  ⟨threaded_zero, fun v => threaded_neg v, fun v w => threaded_mul_threaded v w⟩

end quantumTorus

end TorusProductToSum
end Skein
