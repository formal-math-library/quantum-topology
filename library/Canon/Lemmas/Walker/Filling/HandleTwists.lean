/-
Twists of one handle on the free group of a surface with one boundary circle.
-/
import Canon.Lemmas.StableMappingClass.Twists.HandleTwist
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# Twists along the curves of one handle

The free group of a surface of genus `g` with one boundary circle has the generators `a i`, `b i` of
the handles.  For every handle and every primitive class on it, some conjugate of the twist about
`a 0` is the transvection along this class, on all homomorphisms that send the two generators of
each handle to powers of one element.

## Main definition

* `ComparisonTheorems.Walker.powersHom y v`: such a homomorphism, with the powers `v`.

## Main results

* `ComparisonTheorems.Walker.exists_conj_chainTwist`: the twist.
-/

open Function Matrix
open StableMappingClass StableMappingClass.Twists StableMappingClass.Torelli
open Surface.Johnson (wordStabilizer genA genB)

namespace ComparisonTheorems.Walker

variable {g : ℕ}

/-- The twist about the curve between the handles `k` and `k'` satisfies the braid relation with the
twists about `a k` and `a k'`. -/
theorem chainTwist_braid {k k' : Fin g} (h : (k' : ℕ) = k + 1) :
    chainTwist g (2 * k) * chainTwist g (2 * k + 1) * chainTwist g (2 * k) =
        chainTwist g (2 * k + 1) * chainTwist g (2 * k) * chainTwist g (2 * k + 1) ∧
      chainTwist g (2 * k') * chainTwist g (2 * k + 1) * chainTwist g (2 * k') =
        chainTwist g (2 * k + 1) * chainTwist g (2 * k') * chainTwist g (2 * k + 1) := by
  have hne : k ≠ k' := fun e => by subst e; omega
  have he := chainTwist_even k
  have he' := chainTwist_even k'
  have ho := chainTwist_odd h
  generalize chainTwist g (2 * k) = s at he ⊢
  generalize chainTwist g (2 * k') = s' at he' ⊢
  generalize chainTwist g (2 * k + 1) = t at ho ⊢
  clear h
  constructor
  all_goals
    refine Subtype.ext (MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun x => ?_))
    simp only [Subgroup.coe_mul, MulAut.mul_apply, he, he', ho]
    rcases x with l | l <;> rcases (by tauto : l = k ∨ l = k' ∨ (l ≠ k ∧ l ≠ k')) with
      rfl | rfl | ⟨hl, hl'⟩
    all_goals simp [*, hne.symm]
    all_goals group

/-- Elements of a group that satisfy the braid relation are conjugate. -/
theorem eq_conj_of_braid {G : Type*} [Group G] {s t : G} (h : s * t * s = t * s * t) :
    t = s * t * s * (s * t)⁻¹ := by
  rw [h]
  group

/-- The twists about the curves `a k` are conjugate. -/
theorem exists_chainTwist_eq_conj (k : ℕ) (hk : k < g) :
    ∃ x : wordStabilizer g, chainTwist g (2 * k) = x * chainTwist g 0 * x⁻¹ := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨x, hx⟩ := ih (by omega)
    obtain ⟨h₁, h₂⟩ := chainTwist_braid (k := ⟨k, by omega⟩) (k' := ⟨k + 1, hk⟩) rfl
    simp only at h₁ h₂
    refine ⟨chainTwist g (2 * k + 1) * chainTwist g (2 * (k + 1)) *
      (chainTwist g (2 * k) * chainTwist g (2 * k + 1)) * x, ?_⟩
    calc chainTwist g (2 * (k + 1))
        = chainTwist g (2 * k + 1) * chainTwist g (2 * (k + 1)) * chainTwist g (2 * k + 1) *
          (chainTwist g (2 * k + 1) * chainTwist g (2 * (k + 1)))⁻¹ := eq_conj_of_braid h₂.symm
      _ = chainTwist g (2 * k + 1) * chainTwist g (2 * (k + 1)) *
          (chainTwist g (2 * k) * chainTwist g (2 * k + 1) * chainTwist g (2 * k) *
            (chainTwist g (2 * k) * chainTwist g (2 * k + 1))⁻¹) *
          (chainTwist g (2 * k + 1) * chainTwist g (2 * (k + 1)))⁻¹ := by
        rw [← eq_conj_of_braid h₁]
      _ = _ := by
        rw [hx]
        group

variable {G : Type*} [Group G]

/-- The homomorphism that sends the generators `a i` and `b i` of every handle to the powers `v i 0`
and `v i 1` of one element `y i`. -/
def powersHom (y : Fin g → G) (v : Fin g → Fin 2 → ℤ) : FreeGroup (Fin g ⊕ Fin g) →* G :=
  FreeGroup.lift (Sum.elim (fun i => y i ^ v i 0) fun i => y i ^ v i 1)

/-- The automorphism `α` acts on the powers of the handle `k` by the matrix `m`. -/
def ActsOnHandle (G : Type*) [Group G] (k : Fin g) (α : MulAut (HandleFree g))
    (m : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∀ (y : Fin g → G) (v : Fin g → Fin 2 → ℤ),
    (powersHom y v).comp α.toMonoidHom = powersHom y (update v k (m *ᵥ v k))

/-- The matrices of a product are multiplied in the opposite order. -/
theorem ActsOnHandle.mul {k : Fin g} {α β : MulAut (HandleFree g)} {m n : Matrix (Fin 2) (Fin 2) ℤ}
    (hα : ActsOnHandle G k α m) (hβ : ActsOnHandle G k β n) :
    ActsOnHandle G k (α * β) (n * m) := fun y v => by
  have h := hβ y (update v k (m *ᵥ v k))
  rw [← hα, update_self, update_idem, mulVec_mulVec] at h
  exact h

/-- The inverse acts by the inverse matrix. -/
theorem ActsOnHandle.inv {k : Fin g} {α : MulAut (HandleFree g)} {m n : Matrix (Fin 2) (Fin 2) ℤ}
    (hα : ActsOnHandle G k α m) (e : m * n = 1) : ActsOnHandle G k α⁻¹ n := fun y v => by
  have h := hα y (update v k (n *ᵥ v k))
  rw [update_self, update_idem, mulVec_mulVec, e, one_mulVec, update_eq_self] at h
  rw [← h]
  ext x
  simp

/-- A matrix of size two applied to a vector. -/
theorem mulVec_fin_two (a b c d : ℤ) (w : Fin 2 → ℤ) :
    !![a, b; c, d] *ᵥ w = ![a * w 0 + b * w 1, c * w 0 + d * w 1] := by
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- The twist about `a k`. -/
theorem actsOnHandle_chainTwist (k : Fin g) :
    ActsOnHandle G k (chainTwist g (2 * k)).1 !![1, 0; -1, 1] := fun y v => by
  refine FreeGroup.ext_hom _ _ fun x => ?_
  have h := chainTwist_even k x
  simp only [MonoidHom.comp_apply, mulVec_fin_two]
  rw [show (chainTwist g (2 * k)).1.toMonoidHom (FreeGroup.of x) = _ from h]
  rcases x with i | i <;> rcases eq_or_ne i k with rfl | hi
  all_goals simp [powersHom, *]
  rw [← _root_.zpow_neg, ← _root_.zpow_add, add_comm]

/-- The twist about `b k`. -/
theorem actsOnHandle_handleTwist (k : Fin g) :
    ActsOnHandle G k (handleTwist g k).1 !![1, 1; 0, 1] := fun y v => by
  refine FreeGroup.ext_hom _ _ fun x => ?_
  have h := handleTwist_of k x
  simp only [MonoidHom.comp_apply, mulVec_fin_two]
  rw [show (handleTwist g k).1.toMonoidHom (FreeGroup.of x) = _ from h]
  rcases x with i | i <;> rcases eq_or_ne i k with rfl | hi
  all_goals simp [powersHom, *]
  rw [← _root_.zpow_add]

/-- Every matrix of determinant one is the action of an automorphism that fixes the surface
word. -/
theorem exists_actsOnHandle (G : Type*) [Group G] (k : Fin g) (m : SpecialLinearGroup (Fin 2) ℤ) :
    ∃ α : wordStabilizer g, ActsOnHandle G k α.1 m.1 := by
  have hm : m ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]
    trivial
  induction hm using Subgroup.closure_induction with
  | mem m hm =>
    rcases hm with rfl | rfl
    · have ha : ActsOnHandle G k (chainTwist g (2 * k)).1⁻¹ !![1, 0; 1, 1] :=
        (actsOnHandle_chainTwist k).inv (by simp [one_fin_two])
      have hb : ActsOnHandle G k (handleTwist g k).1⁻¹ !![1, -1; 0, 1] :=
        (actsOnHandle_handleTwist k).inv (by simp [one_fin_two])
      refine ⟨(handleTwist g k)⁻¹ * (chainTwist g (2 * k))⁻¹ * (handleTwist g k)⁻¹, ?_⟩
      have h := (hb.mul ha).mul hb
      rwa [show !![1, -1; 0, 1] * (!![1, 0; 1, 1] * !![1, -1; 0, 1]) = ModularGroup.S.1 by
        simp [ModularGroup.S]] at h
    · exact ⟨_, actsOnHandle_handleTwist k⟩
  | one => exact ⟨1, fun y v => by simp; rfl⟩
  | mul m n _ _ hm hn =>
    obtain ⟨α, hα⟩ := hm
    obtain ⟨β, hβ⟩ := hn
    exact ⟨β * α, hβ.mul hα⟩
  | inv m _ hm =>
    obtain ⟨α, hα⟩ := hm
    exact ⟨α⁻¹, hα.inv (congrArg Subtype.val (mul_inv_cancel m))⟩

/-- **The twist along a curve of a handle.**  For every primitive class `f` on the handle `k` some
conjugate of the twist about `a 0` acts as the transvection along `f`. -/
theorem exists_conj_chainTwist (G : Type*) [Group G] (k : Fin g) {f : Fin 2 → ℤ}
    (hf : IsCoprime (f 0) (f 1)) :
    ∃ x : wordStabilizer g, ∀ (y : Fin g → G) (v : Fin g → Fin 2 → ℤ),
      (powersHom y v).comp (x * chainTwist g 0 * x⁻¹ : wordStabilizer g).1.toMonoidHom =
        powersHom y (update v k (v k - (v k 0 * f 1 - v k 1 * f 0) • f)) := by
  obtain ⟨p, q, hpq⟩ := hf
  obtain ⟨x, hx⟩ := exists_chainTwist_eq_conj (g := g) k k.2
  obtain ⟨α, hα⟩ := exists_actsOnHandle G k ⟨!![f 1, -f 0; p, q], by
    rw [det_fin_two_of]
    linear_combination hpq⟩
  refine ⟨α * x, fun y v => ?_⟩
  have h := ((hα.mul (actsOnHandle_chainTwist k)).mul (hα.inv (n := !![q, f 0; -p, f 1]) (by
    rw [mul_fin_two, one_fin_two, show f 1 * q + -f 0 * -p = 1 by linear_combination hpq,
      show f 1 * f 0 + -f 0 * f 1 = 0 by ring, show p * q + q * -p = 0 by ring, hpq]))) y v
  rw [show α * x * chainTwist g 0 * (α * x)⁻¹ = α * (x * chainTwist g 0 * x⁻¹) * α⁻¹ by group, ← hx]
  refine h.trans (congrArg (fun w => powersHom y (update v k w)) ?_)
  rw [mul_fin_two, mul_fin_two, mulVec_fin_two]
  ext i
  fin_cases i
  · simp
    linear_combination v k 0 * hpq
  · simp
    linear_combination v k 1 * hpq

end ComparisonTheorems.Walker
