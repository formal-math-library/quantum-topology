/-
A unitary frame of the normal spaces over the space of all characters.
-/
import Canon.Lemmas.Walker.Frames.Form
import Canon.Lemmas.Walker.Turning.Corner
import Canon.Lemmas.Walker.Turning.Handle

/-!
# The normal coordinates at a character

A crossed homomorphism on the free group of a surface with one boundary circle has two coordinates
for each handle, in a frame that depends continuously on the logarithm of the character.  In these
coordinates the hermitian form of the cup product has the standard form, and a Lagrangian subspace
is the graph of a unitary matrix.

## Main definitions

* `ComparisonTheorems.Walker.coordinate`
* `ComparisonTheorems.Walker.HasMatrix`: the subspaces that are graphs of a matrix.

## Main results

* `ComparisonTheorems.Walker.hermitianForm_eq_coordinate`
* `ComparisonTheorems.Walker.continuous_coordinate`
* `ComparisonTheorems.Walker.IsGraph.hasMatrix`
-/

open Complex Set Matrix
open scoped ComplexConjugate Real

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {F : Type*} [Group F] {a b : Fin g → F} {χ : F →* Circle} {z w : F → ℂ}

/-- The values of a crossed homomorphism at the two generators of the handle `i`, corrected by half
of its value on the boundary of the handles before it. -/
def handleValue (a b : Fin g → F) (χ : F →* Circle) (z : F → ℂ) (i : Fin g) : ℂ × ℂ :=
  (z (a i) - z (SU2Rep.commutatorProd a b i) / 2 * (squareCharacter χ (a i) - 1),
    z (b i) - z (SU2Rep.commutatorProd a b i) / 2 * (squareCharacter χ (b i) - 1))

/-- The hermitian form is the sum of the forms of the handles. -/
lemma hermitianForm_eq_sum (hz : IsCrossed χ z) (hw : IsCrossed χ w) :
    hermitianForm a b χ z w = ∑ i, handleForm (squareCharacter χ (a i)) (squareCharacter χ (b i))
      (handleValue a b χ z i) (handleValue a b χ w i) := by
  rw [hermitianForm, cupForm, cupForm, map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hz' : ∀ γ δ, z (γ * δ) = z γ + squareCharacter χ γ * z δ := hz
  have hw' : ∀ γ δ, w (γ * δ) = w γ + squareCharacter χ γ * w δ := hw
  have h1 := squareCharacter_commutatorProd (χ := χ) (a := a) (b := b) i i.2.le
  have hα := squareCharacter_mul_conj (χ := χ) (a i)
  have hβ := squareCharacter_mul_conj (χ := χ) (b i)
  simp only [cup, ← squareCharacter_apply]
  simp only [hz', hw', crossed_inv hz', crossed_inv hw', map_mul, h1, map_inv, handleForm,
    handleCup, handleValue, map_add, map_sub, map_neg, conj_conj,
    map_div₀, map_inv₀, map_ofNat, one_mul, map_one]
  generalize squareCharacter χ (a i) = p at hα ⊢
  generalize squareCharacter χ (b i) = q at hβ ⊢
  have hp := left_ne_zero_of_mul_eq_one hα
  have hq := left_ne_zero_of_mul_eq_one hβ
  rw [eq_inv_of_mul_eq_one_right hα, eq_inv_of_mul_eq_one_right hβ]
  field_simp
  ring

/-- The character with logarithm `v` acts on the normal vectors by `exp (4πi v)`. -/
lemma squareCharacter_character (v : Additive F →+ ℝ) (γ : F) :
    squareCharacter (character v) γ = exp (4 * π * v (Additive.ofMul γ) * I) := by
  rw [squareCharacter_apply, character, MonoidHom.coe_mk, OneHom.coe_mk, Circle.coe_exp,
    ← exp_nat_mul]
  push_cast
  ring_nf

/-- The coordinates of the function `z` at the character with logarithm `v`: the products with the
positive vectors of the frame, one for each handle, if `s = 1`, and with the negative ones if
`s = -1`. -/
def coordinate (a b : Fin g → F) (v : Additive F →+ ℝ) (s : ℤ) : (F → ℂ) →ₗ[ℂ] (Fin g → ℂ) where
  toFun z i := handleForm (squareCharacter (character v) (a i))
    (squareCharacter (character v) (b i)) (handleValue a b (character v) z i)
    (frameVector s (v (.ofMul (a i))) (v (.ofMul (b i))))
  map_add' z w := funext fun i => by
    simp only [handleForm, handleCup, handleValue, Pi.add_apply, map_sub, map_add, map_mul,
      conj_conj]
    ring
  map_smul' c z := funext fun i => by
    simp only [handleForm, handleCup, handleValue, Pi.smul_apply, smul_eq_mul, map_sub, map_add,
      map_mul, conj_conj, map_div₀, RingHom.id_apply]
    ring

/-- The hermitian form in the coordinates. -/
lemma hermitianForm_eq_coordinate {v : Additive F →+ ℝ} (hz : IsCrossed (character v) z)
    (hw : IsCrossed (character v) w) : hermitianForm a b (character v) z w =
      star (coordinate a b v 1 w) ⬝ᵥ coordinate a b v 1 z -
        star (coordinate a b v (-1) w) ⬝ᵥ coordinate a b v (-1) z := by
  rw [hermitianForm_eq_sum hz hw, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [coordinate, LinearMap.coe_mk, AddHom.coe_mk, Pi.star_apply, squareCharacter_character]
  rw [handleForm_eq_sub, star_def]
  ring

/-- The matrix of the coordinates of `g` functions, on the positive (`s = 1`) or the negative
(`s = -1`) vectors of the frame. -/
def coordinateMatrix (a b : Fin g → F) (v : Additive F →+ ℝ) (s : ℤ) (f : Fin g → F → ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  .of fun i k => coordinate a b v s (f k) i

/-- The coordinates of a combination of functions. -/
lemma coordinate_sum (v : Additive F →+ ℝ) (s : ℤ) (f : Fin g → F → ℂ) (y : Fin g → ℂ) :
    coordinate a b v s (∑ k, y k • f k) = coordinateMatrix a b v s f *ᵥ y := by
  ext i
  rw [map_sum, Finset.sum_apply, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun k _ => by
    rw [map_smul, Pi.smul_apply, smul_eq_mul, coordinateMatrix, of_apply, mul_comm]

/-- The coordinates of a unitary frame form a pseudo-unitary matrix. -/
lemma IsUnitaryFrame.isPseudounitary {v : Additive F →+ ℝ} {e : Fin g ⊕ Fin g → F → ℂ}
    (h : IsUnitaryFrame a b (character v) e) :
    IsPseudounitary (coordinateMatrix a b v 1 (e ∘ Sum.inl))
      (coordinateMatrix a b v 1 (e ∘ Sum.inr))
      (coordinateMatrix a b v (-1) (e ∘ Sum.inl)) (coordinateMatrix a b v (-1) (e ∘ Sum.inr)) := by
  have h1 (k l : Fin g ⊕ Fin g) : star (coordinate a b v 1 (e k)) ⬝ᵥ coordinate a b v 1 (e l) -
      star (coordinate a b v (-1) (e k)) ⬝ᵥ coordinate a b v (-1) (e l) =
        fromBlocks (1 : Matrix (Fin g) (Fin g) ℂ) 0 0 (-1) l k := by
    rw [← hermitianForm_eq_coordinate (h.1 l) (h.1 k)]
    exact congrFun (congrFun h.2 l) k
  refine ⟨?_, ?_, ?_⟩ <;> ext k l
  · have h2 := h1 (.inl k) (.inl l)
    rw [fromBlocks_apply₁₁, sub_eq_iff_eq_add] at h2
    refine h2.trans ?_
    rw [Matrix.add_apply, one_apply, one_apply]
    simp only [eq_comm]
    rfl
  · have h2 := h1 (.inr k) (.inr l)
    rw [fromBlocks_apply₂₂, Matrix.neg_apply, sub_eq_iff_eq_add, neg_add_eq_sub,
      eq_sub_iff_add_eq, add_comm, one_apply] at h2
    rw [Matrix.add_apply, one_apply]
    simp only [eq_comm] at h2 ⊢
    exact h2
  · have h2 := h1 (.inl k) (.inr l)
    rw [fromBlocks_apply₂₁, Matrix.zero_apply, sub_eq_zero] at h2
    exact h2

/-- The form of a handle depends continuously on everything. -/
lemma continuous_handleForm {S : Type*} [TopologicalSpace S] {α β : S → ℂ} {z w : S → ℂ × ℂ}
    (hα : Continuous α) (hβ : Continuous β) (hz : Continuous z) (hw : Continuous w) :
    Continuous fun p => handleForm (α p) (β p) (z p) (w p) := by
  simp only [handleForm, handleCup]
  fun_prop

/-- The coordinates depend continuously on the logarithm and on the function. -/
lemma continuous_coordinate {S : Type*} [TopologicalSpace S] {v : S → Additive F →+ ℝ}
    {z : S → F → ℂ} (ha : ∀ i, Continuous fun p => v p (.ofMul (a i)))
    (hb : ∀ i, Continuous fun p => v p (.ofMul (b i))) (hz : Continuous z) {s : ℤ}
    (hs : s = 1 ∨ s = -1) : Continuous fun p => coordinate a b (v p) s (z p) := by
  refine continuous_pi fun i => ?_
  have h1 := ha i
  have h2 := hb i
  have h3 := (continuous_frameVector hs).comp (h1.prodMk h2)
  simp only [Function.comp_def] at h3
  simp only [coordinate, LinearMap.coe_mk, AddHom.coe_mk]
  refine continuous_handleForm ?_ ?_ ?_ h3 <;>
  simp only [handleValue, squareCharacter_character] <;> fun_prop

/-- The matrix of the coordinates depends continuously on the logarithm and on the functions. -/
lemma continuous_coordinateMatrix {S : Type*} [TopologicalSpace S] {v : S → Additive F →+ ℝ}
    {f : S → Fin g → F → ℂ} (ha : ∀ i, Continuous fun p => v p (.ofMul (a i)))
    (hb : ∀ i, Continuous fun p => v p (.ofMul (b i))) (hf : Continuous f) {s : ℤ}
    (hs : s = 1 ∨ s = -1) : Continuous fun p => coordinateMatrix a b (v p) s (f p) :=
  continuous_matrix fun i k => (continuous_apply i).comp
    (continuous_coordinate ha hb ((continuous_apply k).comp hf) hs)

/-- The space `L` of functions is the graph of the matrix `V` in the coordinates at the character
with logarithm `v`. -/
def HasMatrix (a b : Fin g → F) (v : Additive F →+ ℝ) (V : Matrix (Fin g) (Fin g) ℂ)
    (L : Set (F → ℂ)) : Prop :=
  coordinate a b v 1 '' L = univ ∧ ∀ z ∈ L, coordinate a b v (-1) z = V *ᵥ coordinate a b v 1 z

/-- The matrix of a space of functions is unique. -/
lemma HasMatrix.unique {v : Additive F →+ ℝ} {V V' : Matrix (Fin g) (Fin g) ℂ} {L : Set (F → ℂ)}
    (h : HasMatrix a b v V L) (h' : HasMatrix a b v V' L) : V = V' := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  obtain ⟨z, hz, h1⟩ : Pi.single i 1 ∈ coordinate a b v 1 '' L := by rw [h.1]; trivial
  rw [← h1, ← h.2 z hz, h'.2 z hz]

/-- The matrix of a graph in a unitary frame. -/
lemma IsGraph.hasMatrix {v : Additive F →+ ℝ} {e : Fin g ⊕ Fin g → F → ℂ}
    (he : IsUnitaryFrame a b (character v) e) {U : unitaryGroup (Fin g) ℂ} {L : Set (F → ℂ)}
    (hL : IsGraph e U L) {V : Matrix (Fin g) (Fin g) ℂ}
    (hV : V * (coordinateMatrix a b v 1 (e ∘ Sum.inl) +
        coordinateMatrix a b v 1 (e ∘ Sum.inr) * U.1) =
      coordinateMatrix a b v (-1) (e ∘ Sum.inl) + coordinateMatrix a b v (-1) (e ∘ Sum.inr) * U.1) :
    HasMatrix a b v V L := by
  have h1 (s : ℤ) (y : Fin g → ℂ) : coordinate a b v s
      (∑ k, (y k • e (Sum.inl k) + (U.1 *ᵥ y) k • e (Sum.inr k))) =
        (coordinateMatrix a b v s (e ∘ Sum.inl) +
          coordinateMatrix a b v s (e ∘ Sum.inr) * U.1) *ᵥ y := by
    rw [Finset.sum_add_distrib, map_add, add_mulVec, ← mulVec_mulVec]
    exact congrArg₂ (· + ·) (coordinate_sum v s _ _) (coordinate_sum v s _ _)
  have h2 := (he.isPseudounitary.swap.det_add_ne_zero fun y =>
    (normSqVec_mulVec_of_mem (Unitary.star_mem U.2) y).le).isUnit
  rw [IsGraph] at hL
  subst hL
  constructor
  · refine eq_univ_of_forall fun y => ⟨_, ⟨(coordinateMatrix a b v 1 (e ∘ Sum.inl) +
      coordinateMatrix a b v 1 (e ∘ Sum.inr) * U.1)⁻¹ *ᵥ y, rfl⟩, (h1 1 _).trans ?_⟩
    rw [mulVec_mulVec, mul_nonsing_inv _ h2, one_mulVec]
  · rintro _ ⟨y, rfl⟩
    rw [h1, h1, mulVec_mulVec, hV]

end ComparisonTheorems.Walker
