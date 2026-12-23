/-
The correction terms at an abelian representation and at its inverse agree.
-/
import Canon.Casson.Walker.CorrectionTerm
import Canon.Lemmas.SU2Rep.Coordinates
import Canon.SU2Rep.RepSpace
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The correction term of the inverse character

The abelian representations of a character `χ` and of `χ⁻¹` are conjugate, so they are one point of
the space of classes, and they have the same correction term.  The two normal spaces correspond by
complex conjugation, which exchanges positive and negative vectors.

## Main results

* `ComparisonTheorems.Walker.IsCorrectionTerm.inv`: the correction terms of `χ` and `χ⁻¹` agree.
-/

open Matrix Set unitInterval
open SU2Rep (rotJ)
open scoped ComplexConjugate Real

namespace ComparisonTheorems.Walker

variable {g : ℕ} {F : Type*} [Group F]

/-- Conjugation by `rotJ` is complex conjugation of the entries. -/
theorem conj_rotJ_apply (A : specialUnitaryGroup (Fin 2) ℂ) (i j : Fin 2) :
    (rotJ * A * rotJ⁻¹).1 i j = conj (A.1 i j) := by
  have h : star A.1 = A.1.adjugate := by
    have h₁ : star A.1 * A.1 = 1 := mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 A.2).1
    have h₂ : A.1 * A.1.adjugate = 1 := by
      rw [mul_adjugate, (mem_specialUnitaryGroup_iff.1 A.2).2, one_smul]
    calc star A.1 = star A.1 * (A.1 * A.1.adjugate) := by rw [h₂, mul_one]
      _ = A.1.adjugate := by rw [← mul_assoc, h₁, one_mul]
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp [adjugate_fin_two] at h00 h01 h10 h11
  change (rotJ.1 * A.1 * star rotJ.1) i j = _
  fin_cases i <;> fin_cases j <;>
    simp [rotJ, star_eq_conjTranspose, mul_apply, vecMul, dotProduct, Fin.sum_univ_two, h00,
      h01, h10, h11]

/-- The abelian representations of `χ` and `χ⁻¹` are conjugate. -/
theorem conj_rotJ_abelianRep (χ : F →* Circle) :
    SU2Rep.conj rotJ (abelianRep χ) = abelianRep χ⁻¹ := by
  ext γ i j
  change (rotJ * abelianRep χ γ * rotJ⁻¹).1 i j = _
  rw [conj_rotJ_apply]
  change conj (Matrix.diagonal ![(χ γ : ℂ), ((χ γ)⁻¹ : Circle)] i j) =
    Matrix.diagonal ![(((χ γ)⁻¹ : Circle) : ℂ), (((χ γ)⁻¹)⁻¹ : Circle)] i j
  fin_cases i <;> fin_cases j <;> simp [← Circle.coe_inv_eq_conj]

/-- The complex conjugates of the vectors normal to `Q` at `χ` are normal to `Q` at `χ⁻¹`. -/
theorem conj_mem_normalVectors {Q : Set (F →* specialUnitaryGroup (Fin 2) ℂ)}
    (hQ : ∀ k, ∀ ρ ∈ Q, SU2Rep.conj k ρ ∈ Q) {χ : F →* Circle} {z : F → ℂ}
    (hz : z ∈ normalVectors Q χ) : (fun γ => conj (z γ)) ∈ normalVectors Q χ⁻¹ := by
  obtain ⟨ρ, X, hρ, h0, hX, hz⟩ := hz
  refine ⟨fun t => SU2Rep.conj rotJ (ρ t), fun γ => (X γ).map conj, fun t => hQ _ _ (hρ t), ?_,
    fun γ i j => ?_, fun γ => ?_⟩
  · simp only [h0, conj_rotJ_abelianRep]
  · have h : (fun t => (((SU2Rep.conj rotJ (ρ t)) γ).1 *
        ((SU2Rep.conj rotJ (ρ 0)) γ)⁻¹.1) i j) =
        fun t => star (((ρ t γ).1 * (ρ 0 γ)⁻¹.1) i j) := by
      ext t
      have := conj_rotJ_apply (ρ t γ * (ρ 0 γ)⁻¹) i j
      rw [show rotJ * (ρ t γ * (ρ 0 γ)⁻¹) * rotJ⁻¹ =
        (rotJ * ρ t γ * rotJ⁻¹) * (rotJ * ρ 0 γ * rotJ⁻¹)⁻¹ by group] at this
      exact this
    rw [h]
    exact (hX γ i j).star
  · simp [hz γ]

/-- The vectors normal to `Q` at `χ⁻¹` are the complex conjugates of those at `χ`. -/
theorem normalVectors_inv {Q : Set (F →* specialUnitaryGroup (Fin 2) ℂ)}
    (hQ : ∀ k, ∀ ρ ∈ Q, SU2Rep.conj k ρ ∈ Q) (χ : F →* Circle) :
    normalVectors Q χ⁻¹ = (fun z γ => conj (z γ)) '' normalVectors Q χ := by
  ext z
  constructor
  · intro hz
    refine ⟨fun γ => conj (z γ), ?_, by simp⟩
    simpa using conj_mem_normalVectors hQ hz
  · rintro ⟨w, hw, rfl⟩
    exact conj_mem_normalVectors hQ hw

/-- The values of `χ⁻¹` are the complex conjugates of those of `χ`. -/
theorem coe_character_inv (χ : F →* Circle) (γ : F) : (χ⁻¹ γ : ℂ) = conj (χ γ : ℂ) := by
  rw [MonoidHom.inv_apply, Circle.coe_inv_eq_conj]

/-- The complex conjugate of a crossed homomorphism at `χ` is one at `χ⁻¹`. -/
theorem IsCrossed.conj_inv {χ : F →* Circle} {z : F → ℂ} (hz : IsCrossed χ z) :
    IsCrossed χ⁻¹ fun γ => conj (z γ) := by
  intro γ δ
  simp only [hz γ δ, coe_character_inv, map_add, map_mul, map_pow]

/-- The cup product of complex conjugates is the complex conjugate of the cup product. -/
theorem cup_inv_conj (χ : F →* Circle) (z w : F → ℂ) (γ δ : F) :
    cup χ⁻¹ (fun γ => conj (z γ)) (fun γ => conj (w γ)) γ δ = conj (cup χ z w γ δ) := by
  simp only [cup, coe_character_inv, map_mul, map_pow]

/-- Complex conjugation exchanges positive and negative vectors. -/
theorem hermitianForm_inv_conj (a b : Fin g → F) (χ : F →* Circle) (z w : F → ℂ) :
    hermitianForm a b χ⁻¹ (fun γ => conj (z γ)) (fun γ => conj (w γ)) =
      -conj (hermitianForm a b χ z w) := by
  have h (z w : F → ℂ) : cupForm a b χ⁻¹ (fun γ => conj (z γ)) (fun γ => conj (w γ)) =
      conj (cupForm a b χ z w) := by
    simp only [cupForm, cup_inv_conj, map_sum, map_add, map_sub]
  simp only [hermitianForm, h, map_mul, map_sub, map_div₀, Complex.conj_I, map_ofNat]
  ring

/-- The complex conjugates of a unitary frame at `χ`, with positive and negative vectors exchanged,
are a unitary frame at `χ⁻¹`. -/
theorem IsUnitaryFrame.conj_inv {a b : Fin g → F} {χ : F →* Circle} {e : Fin g ⊕ Fin g → F → ℂ}
    (he : IsUnitaryFrame a b χ e) :
    IsUnitaryFrame a b χ⁻¹ fun k γ => conj (e k.swap γ) := by
  refine ⟨fun k => (he.1 _).conj_inv, ?_⟩
  ext k l
  have h := congrFun (congrFun he.2 k.swap) l.swap
  rw [of_apply] at h
  rw [of_apply, hermitianForm_inv_conj, h]
  rcases k with k | k <;> rcases l with l | l <;> by_cases hkl : k = l <;> simp [hkl]

/-- The transpose of a unitary matrix, a unitary matrix. -/
def transposeUnitary (U : unitaryGroup (Fin g) ℂ) : unitaryGroup (Fin g) ℂ :=
  ⟨U.1ᵀ, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose, transpose_transpose]
    have h := congrArg transpose (mem_unitaryGroup_iff'.1 U.2)
    rwa [transpose_mul, star_eq_conjTranspose, conjTranspose, transpose_map, transpose_transpose,
      transpose_one] at h⟩

omit [Group F] in
/-- The complex conjugate of the graph of `U` is the graph of the transpose of `U`. -/
theorem IsGraph.conj_inv {e : Fin g ⊕ Fin g → F → ℂ} {U : unitaryGroup (Fin g) ℂ} {L : Set (F → ℂ)}
    (h : IsGraph e U L) :
    IsGraph (fun k γ => conj (e k.swap γ)) (transposeUnitary U) ((fun z γ => conj (z γ)) '' L) := by
  have h₁ (y : Fin g → ℂ) : U.1ᵀ *ᵥ star (U.1 *ᵥ y) = star y := by
    rw [mulVec_transpose, star_mulVec, vecMul_vecMul, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff'.1 U.2, vecMul_one]
  have h₂ (y : Fin g → ℂ) : U.1 *ᵥ star (U.1ᵀ *ᵥ y) = star y := by
    rw [mulVec_transpose, star_vecMul, mulVec_mulVec, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff.1 U.2, one_mulVec]
  have h₃ (y : Fin g → ℂ) (γ : F) :
      conj ((∑ k, (y k • e (Sum.inl k) + (U.1 *ᵥ y) k • e (Sum.inr k))) γ) =
        (∑ k, (star (U.1 *ᵥ y) k • (fun δ => conj (e (Sum.inr k) δ)) +
          star y k • fun δ => conj (e (Sum.inl k) δ))) γ := by
    simp [Finset.sum_apply, map_sum, add_comm]
  rw [IsGraph, h]
  ext z
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    refine ⟨star (U.1 *ᵥ y), ?_⟩
    ext γ
    refine Eq.trans ?_ (h₃ y γ).symm
    simp only [transposeUnitary, h₁]
    rfl
  · rintro ⟨y, rfl⟩
    refine ⟨_, ⟨star (U.1ᵀ *ᵥ y), rfl⟩, ?_⟩
    ext γ
    refine (h₃ _ γ).trans ?_
    simp only [h₂, star_star]
    rfl

/-- The character with the logarithm `-v` is the inverse of that with the logarithm `v`. -/
theorem character_neg_log (v : Additive F →+ ℝ) : character (-v) = (character v)⁻¹ := by
  ext γ
  simp [character, Circle.exp_neg]

/-- The relative first Chern number does not change when both logarithms change sign. -/
theorem IsChernNumber.neg_neg {a b : Fin g → F} {Q₁ : ℝ → Set (F →* specialUnitaryGroup (Fin 2) ℂ)}
    {Q₂ : Set (F →* specialUnitaryGroup (Fin 2) ℂ)} {v₁ v₂ : Additive F →+ ℝ} {N : ℤ}
    (h₁ : ∀ s, ∀ k, ∀ ρ ∈ Q₁ s, SU2Rep.conj k ρ ∈ Q₁ s) (h₂ : ∀ k, ∀ ρ ∈ Q₂, SU2Rep.conj k ρ ∈ Q₂)
    (h : IsChernNumber a b Q₁ Q₂ v₁ v₂ N) : IsChernNumber a b Q₁ Q₂ (-v₁) (-v₂) N := by
  obtain ⟨e, U₀, U₁, θ, he, hQ₂, hQ₁, ⟨i₁, i₂, i₃, i₄⟩, hθ, hN⟩ := h
  have hχ (s t : I) : character ((s : ℝ) • -v₁ - (t : ℝ) • -v₂) =
      (character ((s : ℝ) • v₁ - (t : ℝ) • v₂))⁻¹ := by
    rw [← character_neg_log, smul_neg, smul_neg, neg_sub, sub_neg_eq_add, neg_add_eq_sub]
  have hone : transposeUnitary (1 : unitaryGroup (Fin g) ℂ) = 1 := Subtype.ext transpose_one
  have hsq {U : unitaryGroup (Fin g) ℂ} (hU : U ^ 2 = 1) : transposeUnitary U ^ 2 = 1 := by
    have h := congrArg (fun V : unitaryGroup (Fin g) ℂ => V.1ᵀ) hU
    refine Subtype.ext ?_
    simpa [transposeUnitary, pow_two] using h
  have hcont : Continuous (transposeUnitary (g := g)) :=
    Continuous.subtype_mk continuous_subtype_val.matrix_transpose _
  refine ⟨⟨fun p k γ => conj (e p k.swap γ), by fun_prop⟩,
    ⟨fun s => transposeUnitary (U₀ s), hcont.comp U₀.continuous⟩,
    ⟨fun s => transposeUnitary (U₁ s), hcont.comp U₁.continuous⟩, θ, fun s t => ?_, fun t => ?_,
    fun s => ?_, ⟨hsq i₁, hsq i₂, hsq i₃, hsq i₄⟩, fun s => ?_, hN⟩
  · beta_reduce
    rw [hχ]
    exact (he s t).conj_inv
  · beta_reduce
    rw [hχ, hχ, normalVectors_inv h₂, normalVectors_inv h₂, ← hone]
    exact ⟨(hQ₂ t).1.conj_inv, (hQ₂ t).2.conj_inv⟩
  · beta_reduce
    rw [hχ, hχ, normalVectors_inv (h₁ _), normalVectors_inv (h₁ _)]
    exact ⟨(hQ₁ s).1.conj_inv, (hQ₁ s).2.conj_inv⟩
  · simpa [transposeUnitary] using hθ s

/-- **The correction terms of `χ` and `χ⁻¹` agree**, if the two sets of representations contain
with a representation its conjugates. -/
theorem IsCorrectionTerm.inv {c : FreeGroupBasis (Fin (2 * g)) F}
    {Q₁ : ℝ → Set (F →* specialUnitaryGroup (Fin 2) ℂ)}
    {Q₂ : Set (F →* specialUnitaryGroup (Fin 2) ℂ)} {χ : F →* Circle} {r : ℝ}
    (h₁ : ∀ s, ∀ k, ∀ ρ ∈ Q₁ s, SU2Rep.conj k ρ ∈ Q₁ s) (h₂ : ∀ k, ∀ ρ ∈ Q₂, SU2Rep.conj k ρ ∈ Q₂)
    (h : IsCorrectionTerm c Q₁ Q₂ χ r) : IsCorrectionTerm c Q₁ Q₂ χ⁻¹ r := by
  obtain ⟨v₁, v₂, N, hv₁, rfl, hv₂, hχ, hN, rfl⟩ := h
  refine ⟨-v₁, -v₂, N, fun s => ?_, character_neg_log v₁, fun t => ?_,
    by rw [character_neg_log, hχ], hN.neg_neg h₁ h₂, ?_⟩
  · simpa only [smul_neg, neg_smul] using hv₁ (-s)
  · simpa only [smul_neg, neg_smul] using hv₂ (-t)
  · simp [intersectionForm]

end ComparisonTheorems.Walker
