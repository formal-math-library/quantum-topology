/-
Existence of the relative first Chern number in Walker's correction term.
-/
import Canon.Lemmas.Walker.Frames.Corner
import Canon.Lemmas.Walker.Frames.Inverse
import Canon.Lemmas.Walker.Frames.NullVectors

/-!
# Existence of the relative first Chern number

Let `Q₁ s` and `Q₂` be sets of representations whose normal vectors along two one-parameter groups
of characters are Lagrangian subspaces that vary continuously.  If the two groups end at the same
character, then the relative first Chern number of the square that they span exists.

## Main statements

* `ComparisonTheorems.Walker.exists_isChernNumber`
-/

open Matrix unitInterval
open scoped ComplexConjugate Real

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ}

section Sides

variable {F : Type*} [Group F] {χ : F →* Circle} (B : FreeGroupBasis (Fin g ⊕ Fin g) F)

/-- The matrix of the values on a basis of the members of a linear family of functions. -/
def colMatrix (N : (Fin g → ℂ) →ₗ[ℂ] F → ℂ) : Matrix (Fin g ⊕ Fin g) (Fin g) ℂ :=
  Matrix.of fun k i => N (Pi.single i 1) (B k)

/-- The product of this matrix with a vector of coefficients. -/
theorem colMatrix_mulVec (N : (Fin g → ℂ) →ₗ[ℂ] F → ℂ) (y : Fin g → ℂ) :
    colMatrix B N *ᵥ y = fun k => N y (B k) := by
  funext k
  conv_rhs => rw [← Finset.univ_sum_single y]
  have h1 : ∀ i, (Pi.single i (y i) : Fin g → ℂ) = y i • Pi.single i 1 := fun i => by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  simp only [h1, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change ∑ i, N (Pi.single i 1) (B k) * y i = _
  exact Finset.sum_congr rfl fun i _ => mul_comm (N (Pi.single i 1) (B k)) (y i)

variable {B}

/-- A crossed homomorphism of the family in terms of this matrix. -/
theorem eq_crossedHom {N : (Fin g → ℂ) →ₗ[ℂ] F → ℂ} {y : Fin g → ℂ} (h : IsCrossed χ (N y)) :
    N y = crossedHom B χ (colMatrix B N *ᵥ y) :=
  isCrossed_ext B h (isCrossed_crossedHom _ _ _) fun i => by
    rw [crossedHom_basis, colMatrix_mulVec]

/-- The normal vectors of representations that are trivial on the boundary form an isotropic
subspace. -/
theorem colMatrix_isotropic {Q : Set (F →* specialUnitaryGroup (Fin 2) ℂ)}
    (hQ : ∀ ρ ∈ Q,
      ρ (SU2Rep.commutatorProd (fun i => B (Sum.inl i)) (fun i => B (Sum.inr i)) g) = 1)
    {N : (Fin g → ℂ) →ₗ[ℂ] F → ℂ} (hN : normalVectors Q χ = Set.range N) :
    (colMatrix B N)ᴴ * gramMatrix B χ * colMatrix B N = 0 := by
  set A := (colMatrix B N)ᴴ * gramMatrix B χ * colMatrix B N with hA
  have h1 : ∀ y, star y ⬝ᵥ A *ᵥ y = 0 := fun y => by
    have h2 : N y ∈ normalVectors Q χ := by rw [hN]; exact ⟨y, rfl⟩
    have h3 := hermitianForm_self_eq_zero hQ h2
    rw [eq_crossedHom (B := B) (isCrossed_of_mem_normalVectors h2), hermitianForm_crossedHom] at h3
    rw [← h3, hA, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec _ (colMatrix B N)ᴴ,
      star_mulVec]
  have h4 : ∀ y y', star y ⬝ᵥ A *ᵥ y' = 0 := fun y y' => by
    have h5 := h1 (y + y')
    have h6 := h1 (y + Complex.I • y')
    simp only [star_add, star_smul, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, h1, smul_eq_mul, RCLike.star_def, Complex.conj_I] at h5 h6
    have h7 : Complex.I * (star y ⬝ᵥ A *ᵥ y' - star y' ⬝ᵥ A *ᵥ y) = 0 := by linear_combination h6
    have h8 := (mul_eq_zero.1 h7).resolve_left Complex.I_ne_zero
    linear_combination (h5 + h8) / 2
  ext i j
  have h9 := h4 (Pi.single i 1) (Pi.single j 1)
  simpa using h9

/-- The matrix of an injective family of normal vectors is injective. -/
theorem colMatrix_injective {Q : Set (F →* specialUnitaryGroup (Fin 2) ℂ)}
    {N : (Fin g → ℂ) →ₗ[ℂ] F → ℂ} (hN : normalVectors Q χ = Set.range N)
    (hi : Function.Injective N) {y : Fin g → ℂ} (hy : colMatrix B N *ᵥ y = 0) : y = 0 := by
  have h1 : IsCrossed χ (N y) :=
    isCrossed_of_mem_normalVectors (Q := Q) (by rw [hN]; exact ⟨y, rfl⟩)
  refine hi ?_
  rw [map_zero, eq_crossedHom (B := B) h1, hy]
  exact isCrossed_ext B (isCrossed_crossedHom _ _ _) (fun _ _ => by simp) fun i => by
    rw [crossedHom_basis]; rfl

/-- Graphs in terms of the coordinates on a basis. -/
theorem isGraph_of_range_eq {Q : Set (F →* specialUnitaryGroup (Fin 2) ℂ)}
    {N : (Fin g → ℂ) →ₗ[ℂ] F → ℂ} (hN : normalVectors Q χ = Set.range N)
    {E : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ} {U : unitaryGroup (Fin g) ℂ}
    (h : (Set.range fun y => colMatrix B N *ᵥ y) = Set.range fun y => E *ᵥ Sum.elim y (U.1 *ᵥ y)) :
    IsGraph (fun k => crossedHom B χ fun l => E l k) U (normalVectors Q χ) := by
  have h1 : ∀ x : Fin g ⊕ Fin g → ℂ, crossedHom B χ (E *ᵥ x) =
      ∑ k, x k • crossedHom B χ fun l => E l k := fun x => by
    simp only [crossedHom_eq_sum B χ (E *ᵥ x), crossedHom_eq_sum B χ fun l => E l _,
      Finset.smul_sum, smul_smul, mulVec, dotProduct, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]
  have h2 : Set.range N = (fun x => crossedHom B χ x) '' Set.range fun y => colMatrix B N *ᵥ y := by
    rw [← Set.range_comp]
    congr 1
    funext y
    exact eq_crossedHom (isCrossed_of_mem_normalVectors (Q := Q) (by rw [hN]; exact ⟨y, rfl⟩))
  rw [IsGraph, hN, h2, h, ← Set.range_comp]
  congr 1
  funext y
  simp only [Function.comp_apply, h1, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_add_distrib]

/-- **The relative first Chern number exists**, for sets of representations that are trivial on the
boundary and closed under conjugation, whose normal vectors along two one-parameter groups of
characters are images of continuous families `N₁`, `N₂` of injective complex linear maps. -/
theorem exists_isChernNumber {Q₁ : ℝ → Set (F →* specialUnitaryGroup (Fin 2) ℂ)}
    {Q₂ : Set (F →* specialUnitaryGroup (Fin 2) ℂ)} {v₁ v₂ : Additive F →+ ℝ}
    (hv : character v₁ = character v₂) {N₁ : ℝ → ℝ → (Fin g → ℂ) →ₗ[ℂ] F → ℂ}
    {N₂ : ℝ → (Fin g → ℂ) →ₗ[ℂ] F → ℂ}
    (h₁ : ∀ s r, normalVectors (Q₁ s) (character (r • v₁)) = Set.range (N₁ s r))
    (h₂ : ∀ r, normalVectors Q₂ (character (r • v₂)) = Set.range (N₂ r))
    (hi₁ : ∀ s r, Function.Injective (N₁ s r)) (hi₂ : ∀ r, Function.Injective (N₂ r))
    (hc₁ : ∀ z γ, Continuous fun q : ℝ × ℝ => N₁ q.1 q.2 z γ)
    (hc₂ : ∀ z γ, Continuous fun r => N₂ r z γ)
    (hR₁ : ∀ s, ∀ ρ ∈ Q₁ s,
      ρ (SU2Rep.commutatorProd (fun i => B (Sum.inl i)) (fun i => B (Sum.inr i)) g) = 1)
    (hR₂ : ∀ ρ ∈ Q₂,
      ρ (SU2Rep.commutatorProd (fun i => B (Sum.inl i)) (fun i => B (Sum.inr i)) g) = 1)
    (hQ₁ : ∀ s k, ∀ ρ ∈ Q₁ s, SU2Rep.conj k ρ ∈ Q₁ s) (hQ₂ : ∀ k, ∀ ρ ∈ Q₂, SU2Rep.conj k ρ ∈ Q₂) :
    ∃ N, IsChernNumber (fun i => B (Sum.inl i)) (fun i => B (Sum.inr i)) Q₁ Q₂ v₁ v₂ N := by
  -- the characters of the square and its sides
  let χ : I → I → F →* Circle := fun s t => character ((s : ℝ) • v₁ - (t : ℝ) • v₂)
  have hsub : ∀ v w : Additive F →+ ℝ, character (v - w) = character v * (character w)⁻¹ :=
    fun v w => by
      ext γ
      simp [character, mul_sub, Circle.exp_sub, div_eq_mul_inv]
  have hχ₀ : ∀ s : I, χ s 0 = character ((s : ℝ) • v₁) := fun s => by simp [χ]
  have hχ₁ : ∀ s : I, χ s 1 = character ((s - 1 : ℝ) • v₁) := fun s => by
    change character ((s : ℝ) • v₁ - ((1 : I) : ℝ) • v₂) = _
    rw [Set.Icc.coe_one, one_smul, hsub, ← hv, ← hsub, sub_smul, one_smul]
  have hη₀ : ∀ t : I, χ 0 t = character ((-t : ℝ) • v₂) := fun t => by simp [χ]
  have hη₁ : ∀ t : I, χ 1 t = character ((1 - t : ℝ) • v₂) := fun t => by
    change character (((1 : I) : ℝ) • v₁ - (t : ℝ) • v₂) = _
    rw [Set.Icc.coe_one, one_smul, hsub, hv, ← hsub, sub_smul, one_smul]
  have hχc : ∀ i, Continuous fun q : I × I => χ q.1 q.2 (B i) := fun i => by
    simp only [χ, character, MonoidHom.coe_mk, OneHom.coe_mk, AddMonoidHom.sub_apply,
      AddMonoidHom.smul_apply]
    fun_prop
  have hcol₁ : ∀ {f r : I → ℝ}, Continuous f → Continuous r →
      Continuous fun s => colMatrix B (N₁ (f s) (r s)) := fun hf hr =>
    continuous_matrix fun k i => (hc₁ (Pi.single i 1) (B k)).comp (hf.prodMk hr)
  have hcol₂ : ∀ {r : I → ℝ}, Continuous r → Continuous fun t => colMatrix B (N₂ (r t)) :=
    fun hr => continuous_matrix fun k i => (hc₂ (Pi.single i 1) (B k)).comp hr
  obtain ⟨E₀, hE₀⟩ := exists_frame_gramMatrix_one B
  have hχ00 : χ 0 0 = 1 := by
    ext γ
    simp [χ, character]
  obtain ⟨E, U₀, U₁, hE, hN₀, hN₁, hK₀, hK₁, i₁, i₂, i₃, i₄⟩ :=
    exists_lagrangian_frame (M := fun q : I × I => gramMatrix B (χ q.1 q.2))
      (continuous_gramMatrix B hχc) (fun q => isHermitian_gramMatrix B _)
      (fun q => isUnit_gramMatrix B _) (E₀ := E₀) (by simpa only [hχ00] using hE₀)
      (N₀ := fun t => colMatrix B (N₂ (-t))) (N₁ := fun t => colMatrix B (N₂ (1 - t)))
      (K₀ := fun s => colMatrix B (N₁ s s)) (K₁ := fun s => colMatrix B (N₁ (1 - s) (s - 1)))
      (hcol₂ (by fun_prop)) (hcol₂ (by fun_prop)) (hcol₁ (by fun_prop) (by fun_prop))
      (hcol₁ (by fun_prop) (by fun_prop))
      (fun t => colMatrix_isotropic hR₂ (by rw [hη₀, h₂]))
      (fun t => colMatrix_isotropic hR₂ (by rw [hη₁, h₂]))
      (fun s => colMatrix_isotropic (hR₁ s) (by rw [hχ₀, h₁]))
      (fun s => colMatrix_isotropic (hR₁ (1 - s)) (by rw [hχ₁, h₁]))
      (fun t y => colMatrix_injective (h₂ _) (hi₂ _))
      (fun t y => colMatrix_injective (h₂ _) (hi₂ _))
      (fun s y => colMatrix_injective (h₁ _ _) (hi₁ _ _))
      (fun s y => colMatrix_injective (h₁ _ _) (hi₁ _ _))
  -- the frame
  let e : I × I → Fin g ⊕ Fin g → F → ℂ := fun q k => crossedHom B (χ q.1 q.2) fun l => E q l k
  have he : Continuous e := continuous_pi fun k => continuous_pi fun γ =>
    continuous_of_isCrossed B hχc (fun q => isCrossed_crossedHom B _ _)
      (fun i => by
        simp only [crossedHom_basis]
        exact (continuous_apply_apply i k).comp E.continuous) γ
  have hf : ∀ s t, IsUnitaryFrame (fun i => B (Sum.inl i)) (fun i => B (Sum.inr i)) (χ s t)
      (e (s, t)) := fun s t => by
    refine ⟨fun k => isCrossed_crossedHom B _ _, ?_⟩
    ext k l
    have h1 := congrFun (congrFun (hE (s, t)) l) k
    rw [Matrix.mul_assoc] at h1
    rw [of_apply, hermitianForm_crossedHom]
    refine h1.trans ?_
    rw [splitForm]
    rcases l with l | l <;> rcases k with k | k <;> simp [Matrix.one_apply, eq_comm]
  have hg₀ : ∀ t, IsGraph (e (0, t)) 1 (normalVectors Q₂ (χ 0 t)) := fun t =>
    isGraph_of_range_eq (by rw [hη₀, h₂]) (by simpa using hN₀ t)
  have hg₁ : ∀ t, IsGraph (e (1, t)) 1 (normalVectors Q₂ (χ 1 t)) := fun t =>
    isGraph_of_range_eq (by rw [hη₁, h₂]) (by simpa using hN₁ t)
  have hk₀ : ∀ s : I, IsGraph (e (s, 0)) (U₀ s) (normalVectors (Q₁ s) (χ s 0)) := fun s =>
    isGraph_of_range_eq (by rw [hχ₀, h₁]) (hK₀ s)
  have hk₁ : ∀ s : I, IsGraph (e (s, 1)) (U₁ s) (normalVectors (Q₁ (1 - s)) (χ s 1)) := fun s =>
    isGraph_of_range_eq (by rw [hχ₁, h₁]) (hK₁ s)
  -- the corners
  have hd : (U₁ 1).1.det = (U₀ 0).1.det := by
    have h3 : χ 1 1 = χ 0 0 := by rw [hη₁, hη₀]; simp
    have h4 := hk₁ 1
    have h5 := hg₁ 1
    rw [h3] at h4 h5
    rw [Set.Icc.coe_one, sub_self] at h4
    exact det_eq_det_of_isGraph (hf 1 1).linearIndependent (hf 0 0).linearIndependent h4 h5
      (hk₀ 0) (hg₀ 0) i₄ i₁
  have hd' : (U₁ 0).1.det = (U₀ 1).1.det := by
    have h3 : χ 0 1 = (χ 1 0)⁻¹ := by
      rw [hη₀, hη₁, ← character_neg_log]
      simp
    have h4 := (hk₀ 1).conj_inv
    have h5 := (hg₁ 0).conj_inv
    rw [← normalVectors_inv (hQ₁ _), ← h3] at h4
    rw [← normalVectors_inv hQ₂, ← h3] at h5
    have h6 : transposeUnitary (1 : unitaryGroup (Fin g) ℂ) = 1 := Subtype.ext transpose_one
    rw [h6] at h5
    have h7 := hk₁ 0
    rw [Set.Icc.coe_zero, sub_zero] at h7
    rw [Set.Icc.coe_one] at h4
    have h8 : transposeUnitary (U₀ 1) ^ 2 = 1 := by
      have h := congrArg (fun V : unitaryGroup (Fin g) ℂ => V.1ᵀ) i₂
      refine Subtype.ext ?_
      simpa [transposeUnitary, pow_two] using h
    have h9 := det_eq_det_of_isGraph (hf 0 1).linearIndependent
      (hf 1 0).conj_inv.linearIndependent h7 (hg₀ 1) h4 h5 i₃ h8
    exact h9.trans (det_transpose _)
  obtain ⟨θ, N, hθ, hN⟩ := exists_turns U₀ U₁ i₁ i₂ hd hd'
  exact ⟨N, ⟨e, he⟩, U₀, U₁, θ, hf, fun t => ⟨hg₀ t, hg₁ t⟩, fun s => ⟨hk₀ s, hk₁ s⟩,
    ⟨i₁, i₂, i₃, i₄⟩, hθ, hN⟩

end Sides

end ComparisonTheorems.Walker
