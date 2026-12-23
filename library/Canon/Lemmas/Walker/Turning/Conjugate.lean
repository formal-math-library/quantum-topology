/-
Complex conjugation and the correction term.
-/
import Canon.Lemmas.Walker.Frames.NullVectors
import Canon.Lemmas.Walker.Turning.Formula
import Canon.Lemmas.Walker.Turning.Lifting

/-!
# Complex conjugation and the correction term

The normal vectors of a set of representations at the inverse of a character are the complex
conjugates of those at the character, if the set is closed under conjugation.  Complex conjugation
exchanges the positive and the negative vectors of the frame, so the matrix of a Lagrangian subspace
becomes the transposed matrix.  Hence the arguments of the determinants and the angles between two
subspaces are even functions of the logarithm, and the three parts of the correction term are half
as long.

## Main results

* `ComparisonTheorems.Walker.star_frameVector`
* `ComparisonTheorems.Walker.HasMatrix.conj`
* `ComparisonTheorems.Walker.meetingAngle_conj`
* `ComparisonTheorems.Walker.IsArgument.neg_eq`
* `ComparisonTheorems.Walker.IsArgument.add_eq`
* `ComparisonTheorems.Walker.IsCorrectionTerm.eq_sub`
-/

open Complex Set
open scoped ComplexConjugate Real

noncomputable section

namespace ComparisonTheorems.Walker

/-- The complex conjugate of a vector `stripVector`. -/
lemma star_stripVector {σ P Q : ℂ} (hP : conj P = P⁻¹) (hQ : conj Q = Q⁻¹) :
    star (stripVector σ P Q) = stripVector (conj σ) P⁻¹ Q⁻¹ := by
  have h1 : conj (P⁻¹) = P := by rw [map_inv₀, hP, inv_inv]
  have h2 : conj (Q⁻¹) = Q := by rw [map_inv₀, hQ, inv_inv]
  ext <;> simp only [stripVector, Prod.fst_star, Prod.snd_star, star_def, map_mul, map_add, map_sub,
    map_pow, hP, hQ, h1, h2, inv_inv]

/-- Complex conjugation exchanges the two formulas for the frame. -/
lemma star_frameVectorAt (s k : ℤ) (x y : ℝ) :
    star (frameVectorAt s k x y) = frameVectorAt (-s) (-k) (-x) (-y) := by
  have h1 (t : ℝ) : exp ((-t : ℝ) * I) = (exp (t * I))⁻¹ := by
    rw [ofReal_neg, neg_mul, exp_neg]
  have h2 : exp (4 * π * (-x : ℝ) * I) = (exp (4 * π * x * I))⁻¹ := by
    rw [← exp_neg]
    push_cast
    ring_nf
  have e1 : π * (-x + -y - (-k : ℤ) / 2) = -(π * (x + y - k / 2)) := by push_cast; ring
  have e2 : π * (-x - -y - (-k : ℤ) / 2) = -(π * (x - y - k / 2)) := by push_cast; ring
  rw [frameVectorAt, frameVectorAt, e1, e2, h1, h1, h2, Real.cos_neg, star_smul,
    star_stripVector (conj_exp_ofReal_mul_I _) (conj_exp_ofReal_mul_I _), map_mul, conj_I,
    map_intCast, star_def, map_div₀, eq_inv_of_mul_eq_one_right (norm_phase x s k), inv_zpow',
    neg_neg, zpow_neg (_ * _), map_mul, map_mul, conj_ofReal, conj_ofReal, map_ofNat, mul_neg,
    Int.cast_neg, neg_mul]

/-- Complex conjugation exchanges the two vectors of the frame at a character with those at the
inverse character. -/
lemma star_frameVector {s : ℤ} (hs : s = 1 ∨ s = -1) (x y : ℝ) :
    star (frameVector s x y) = frameVector (-s) (-x) (-y) := by
  obtain ⟨h1, h2⟩ := round_eq_iff.1 (rfl : round (2 * (x + y)) = _)
  rw [frameVector, star_frameVectorAt, frameVector]
  set k := round (2 * (x + y))
  rcases h1.lt_or_eq with h | h
  · have h3 : round (2 * (-x + -y)) = -k :=
      round_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [h3]
  · have h3 : round (2 * (-x + -y)) = -k + 1 :=
      round_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [h3, frameVectorAt_add_one (by omega) (by push_cast; linarith)]

/-- The form of one handle changes its sign under complex conjugation. -/
lemma handleForm_star (α β : ℂ) (z w : ℂ × ℂ) :
    handleForm (conj α) (conj β) (star z) (star w) = -conj (handleForm α β z w) := by
  have h (z w : ℂ × ℂ) : handleCup (conj α) (conj β) (star z) (star w) =
      conj (handleCup α β z w) := by
    simp only [handleCup, Prod.fst_star, Prod.snd_star, star_def, map_mul, map_add, map_sub,
      map_one]
  rw [handleForm, handleForm, h, h, map_mul, map_div₀, conj_I, map_ofNat, map_sub]
  ring

open Matrix

variable {g : ℕ} {F : Type*} [Group F] {a b : Fin g → F} {v : Additive F →+ ℝ}

/-- The character with the logarithm `-v` acts by the complex conjugate numbers. -/
lemma squareCharacter_neg (v : Additive F →+ ℝ) (γ : F) :
    squareCharacter (character (-v)) γ = conj (squareCharacter (character v) γ) := by
  rw [character_neg_log, squareCharacter_apply, squareCharacter_apply, coe_character_inv, map_pow]

/-- The coordinates of the complex conjugate of a function. -/
lemma coordinate_conj {s : ℤ} (hs : s = 1 ∨ s = -1) (z : F → ℂ) :
    coordinate a b (-v) s (fun γ => conj (z γ)) = -star (coordinate a b v (-s) z) := by
  ext i
  have h1 : handleValue a b (character (-v)) (fun γ => conj (z γ)) i =
      star (handleValue a b (character v) z i) := by
    ext <;> simp [handleValue, squareCharacter_neg]
  have h2 := star_frameVector (s := -s) (by omega) (v (.ofMul (a i))) (v (.ofMul (b i)))
  rw [neg_neg] at h2
  simp only [coordinate, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply, Pi.star_apply, star_def,
    AddMonoidHom.neg_apply, squareCharacter_neg, ← handleForm_star, h1, ← h2]

/-- The matrix of the complex conjugate of a Lagrangian subspace is the transposed matrix. -/
theorem HasMatrix.conj {V : Matrix (Fin g) (Fin g) ℂ} {L : Set (F → ℂ)} (h : HasMatrix a b v V L)
    (hV : V ∈ unitaryGroup (Fin g) ℂ) :
    HasMatrix a b (-v) Vᵀ ((fun z γ => conj (z γ)) '' L) := by
  constructor
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨z, hz, h1⟩ : Vᴴ *ᵥ -star y ∈ coordinate a b v 1 '' L := h.1 ▸ mem_univ _
    refine ⟨_, ⟨z, hz, rfl⟩, ?_⟩
    rw [coordinate_conj (.inl rfl), h.2 z hz, h1, mulVec_mulVec, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff.1 hV, one_mulVec, star_neg, neg_neg, star_star]
  · rintro _ ⟨z, hz, rfl⟩
    rw [coordinate_conj (.inl rfl), coordinate_conj (.inr rfl), h.2 z hz, neg_neg, mulVec_neg,
      mulVec_transpose, star_mulVec, vecMul_vecMul, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff'.1 hV, vecMul_one]

/-- The angle between the complex conjugates of two Lagrangian subspaces is the same. -/
theorem meetingAngle_conj {L L' : Set (F → ℂ)} {V W : unitaryGroup (Fin g) ℂ}
    (hV : HasMatrix a b v V.1 L) (hW : HasMatrix a b v W.1 L') :
    meetingAngle a b (-v) ((fun z γ => conj (z γ)) '' L) ((fun z γ => conj (z γ)) '' L') =
      meetingAngle a b v L L' := by
  have h1 : W.1 * W.1ᴴ = 1 := mem_unitaryGroup_iff.1 W.2
  have h2 : W.1ᴴ * W.1 = 1 := mem_unitaryGroup_iff'.1 W.2
  have h3 : 1 - W.1ᵀᴴ * V.1ᵀ = (W.1 * ((1 - W.1ᴴ * V.1) * W.1ᴴ))ᵀ := by
    rw [Matrix.sub_mul, Matrix.mul_sub, one_mul, h1, transpose_sub, transpose_one,
      Matrix.mul_assoc W.1ᴴ, ← Matrix.mul_assoc W.1, h1, one_mul, transpose_mul]
    rfl
  rw [(hV.conj V.2).meetingAngle_eq (hW.conj W.2), hV.meetingAngle_eq hW, h3, phase,
    charpoly_transpose, charpoly_mul_comm, Matrix.mul_assoc, h2, mul_one, phase]

/-- The matrix of a Lagrangian subspace is unitary. -/
lemma HasMatrix.mem_unitaryGroup {V : Matrix (Fin g) (Fin g) ℂ} {L : Set (F → ℂ)}
    (h : HasMatrix a b v V L) (hL : ∀ z ∈ L, IsCrossed (character v) z)
    (hL' : ∀ z ∈ L, hermitianForm a b (character v) z z = 0) : V ∈ unitaryGroup (Fin g) ℂ := by
  refine mem_unitaryGroup_iff'.2 (sub_eq_zero.1 (eq_zero_of_forall_dotProduct fun y => ?_))
  obtain ⟨z, hz, rfl⟩ : y ∈ coordinate a b v 1 '' L := h.1 ▸ mem_univ _
  have h1 := hL' z hz
  rw [hermitianForm_eq_coordinate (hL z hz) (hL z hz), h.2 z hz, star_mulVec, ← dotProduct_mulVec,
    mulVec_mulVec] at h1
  rw [sub_mulVec, one_mulVec, dotProduct_sub, star_eq_conjTranspose]
  linear_combination -h1

/-- An argument of Lagrangian subspaces is one of their complex conjugates. -/
theorem IsArgument.conj {S : Type*} [TopologicalSpace S] {v : S → Additive F →+ ℝ}
    {L : S → Set (F → ℂ)} {θ : S → ℝ} (h : IsArgument a b v L θ)
    (hL : ∀ p, ∀ z ∈ L p, IsCrossed (character (v p)) z)
    (hL' : ∀ p, ∀ z ∈ L p, hermitianForm a b (character (v p)) z z = 0) :
    IsArgument a b (fun p => -v p) (fun p => (fun z γ => conj (z γ)) '' L p) θ := by
  refine ⟨h.1, fun p => ?_⟩
  obtain ⟨V, hV, h1⟩ := h.2 p
  exact ⟨_, hV.conj (hV.mem_unitaryGroup (hL p) (hL' p)), by rw [det_transpose, h1]⟩

section Line

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] {l : E →ₗ[ℝ] (Additive F →+ ℝ)}
  {Q : Set (F →* specialUnitaryGroup (Fin 2) ℂ)}
  (hQ : ∀ ρ ∈ Q, ρ (SU2Rep.commutatorProd a b g) = 1) (hQ' : ∀ k, ∀ ρ ∈ Q, SU2Rep.conj k ρ ∈ Q)
  {T : E → ℝ} (hT : IsArgument a b l (fun x => normalVectors Q (character (l x))) T)
include hQ hQ' hT

/-- The argument of the normal vectors is an even function of the logarithm. -/
theorem IsArgument.neg_eq (x : E) : T (-x) = T x := by
  have h1 : IsArgument a b l (fun x => normalVectors Q (character (l x))) _ :=
    (hT.conj (fun _ _ => isCrossed_of_mem_normalVectors)
      fun _ _ => hermitianForm_self_eq_zero hQ).comp continuous_neg
        (fun x => by rw [map_neg, neg_neg])
        fun x => by rw [← normalVectors_inv hQ', ← character_neg_log, map_neg, neg_neg]
  have h2 := h1.sub_eq_sub hT x 0
  rw [Function.comp_apply, Function.comp_apply, neg_zero, sub_self] at h2
  exact sub_eq_zero.1 h2

/-- The contribution of one handlebody does not change when a vector is added to the logarithm that
does not change the normal vectors. -/
theorem IsArgument.add_eq (hl : ∀ x y, intersectionForm a b (l x) (l y) = 0) {x : E}
    (hx : character (l x) ^ 2 = 1)
    (h : ∀ y, normalVectors Q (character (l (y + x))) = normalVectors Q (character (l y))) (y : E) :
    T (y + x) + logarithmForm a b (l (y + x)) = T y + logarithmForm a b (l y) := by
  have h1 := hT.add_sub_eq hl hx h y 0
  have h2 := hT.add_sub_eq hl hx h y (-x)
  rw [neg_add_cancel, hT.neg_eq hQ hQ', map_neg, logarithmForm_neg] at h2
  rw [zero_add] at h1
  linear_combination (h1 + h2) / 2

end Line

/-- **The correction term in three parts**, for sets of representations that are closed under
conjugation: the contribution of the first handlebody minus that of the second minus the angle
between the two Lagrangian subspaces, each compared with the trivial character. -/
theorem IsCorrectionTerm.eq_sub {c : FreeGroupBasis (Fin (2 * g)) F}
    (ha : a = Casson.IsCassonOrientation.evenTerms c)
    (hb : b = Casson.IsCassonOrientation.oddTerms c)
    {Q₁ : ℝ → Set (F →* specialUnitaryGroup (Fin 2) ℂ)}
    {Q₂ : Set (F →* specialUnitaryGroup (Fin 2) ℂ)} {χ : F →* Circle} {r : ℝ}
    (h : IsCorrectionTerm c Q₁ Q₂ χ r)
    (hQ₁ : ∀ s, ∀ ρ ∈ Q₁ s, ρ (SU2Rep.commutatorProd a b g) = 1)
    (hQ₂ : ∀ ρ ∈ Q₂, ρ (SU2Rep.commutatorProd a b g) = 1)
    (hQ₁' : ∀ s, ∀ k, ∀ ρ ∈ Q₁ s, SU2Rep.conj k ρ ∈ Q₁ s)
    (hQ₂' : ∀ k, ∀ ρ ∈ Q₂, SU2Rep.conj k ρ ∈ Q₂) {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁] [IsTopologicalAddGroup E₁]
    [ContinuousSMul ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂]
    [IsTopologicalAddGroup E₂] [ContinuousSMul ℝ E₂]
    {l₁ : E₁ →ₗ[ℝ] (Additive F →+ ℝ)} {l₂ : E₂ →ₗ[ℝ] (Additive F →+ ℝ)}
    (hl₁ : ∀ v, (∀ s : ℝ, abelianRep (character (s • v)) ∈ Q₁ 0) → v ∈ LinearMap.range l₁)
    (hl₂ : ∀ v, (∀ s : ℝ, abelianRep (character (s • v)) ∈ Q₂) → v ∈ LinearMap.range l₂)
    (h₁ : ∀ x y, intersectionForm a b (l₁ x) (l₁ y) = 0)
    (h₂ : ∀ x y, intersectionForm a b (l₂ x) (l₂ y) = 0)
    {T₁ : unitInterval × E₁ → ℝ} {T₂ : E₂ → ℝ}
    (hT₁ : IsArgument a b (fun p : unitInterval × E₁ => l₁ p.2)
      (fun p => normalVectors (Q₁ p.1) (character (l₁ p.2))) T₁)
    (hT₂ : IsArgument a b l₂ (fun x => normalVectors Q₂ (character (l₂ x))) T₂)
    {x₁ : E₁} {x₂ : E₂} (hx₁ : character (l₁ x₁) = χ) (hx₂ : character (l₂ x₂) = χ) :
    r = T₁ (1, x₁) - T₁ (0, 0) + logarithmForm a b (l₁ x₁)
      - (T₂ x₂ - T₂ 0 + logarithmForm a b (l₂ x₂))
      - (meetingAngle a b (l₁ x₁) (normalVectors (Q₁ 1) χ) (normalVectors Q₂ χ)
        - meetingAngle a b 0 (normalVectors (Q₁ 0) 1) (normalVectors Q₂ 1)) := by
  have e := h.two_mul_eq ha hb hl₁ hl₂ h₁ h₂ hT₁ hT₂ hx₁ hx₂
  have e₁ : T₁ (1, -x₁) = T₁ (1, x₁) :=
    (hT₁.comp (f := fun x : E₁ => ((1 : unitInterval), x)) (by fun_prop) (fun _ => rfl)
      fun _ => by rw [Icc.coe_one]).neg_eq (hQ₁ 1) (hQ₁' 1) x₁
  have e₂ := hT₂.neg_eq hQ₂ hQ₂' x₂
  obtain ⟨V, hV, -⟩ := hT₁.2 (1, x₁)
  obtain ⟨W, hW⟩ := (hT₂.2 x₂).choose_spec.1.of_sq_eq (w := l₁ x₁) (by rw [hx₂, hx₁])
  simp only [Icc.coe_one, hx₁] at hV
  simp only [hx₂] at hW
  have hV' := hV.mem_unitaryGroup (fun _ => hx₁ ▸ isCrossed_of_mem_normalVectors)
    fun _ => hx₁ ▸ hermitianForm_self_eq_zero (hQ₁ 1)
  have hW' := hW.mem_unitaryGroup (fun _ => hx₁ ▸ isCrossed_of_mem_normalVectors)
    fun _ => hx₁ ▸ hermitianForm_self_eq_zero hQ₂
  have e₃ := meetingAngle_conj (V := ⟨V, hV'⟩) (W := ⟨W, hW'⟩) hV hW
  rw [← normalVectors_inv (hQ₁' 1), ← normalVectors_inv hQ₂'] at e₃
  rw [e₁, e₂, e₃] at e
  linear_combination e / 2

end ComparisonTheorems.Walker
