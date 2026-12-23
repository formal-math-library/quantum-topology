import Canon.Lemmas.StandardForms.CompactQuantumGroup.MatrixCoefficients.RegularIntertwiner
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# The finite-dimensional blocks of the regular corepresentation

The GNS space of the invariant state splits into finite-dimensional subspaces that are invariant
for the coefficient map of the regular corepresentation.  On each of them the coefficients form a
unitary comultiplicative matrix none of whose nonzero row combinations is null, and the entries of
these matrices span a dense subspace.

## Main results

* `dense_span_rows_nondegenerate_entries`: the density.
-/

noncomputable section

open CStarAlgebra CStarMinTensor QuantumHaar QuantumCorep
open scoped InnerProductSpace

universe u

namespace StandardForms.CompactQuantumGroup

variable {A : Type u} [CStarAlgebra A] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {h : StrongDual ℂ A} {Λ : A →L[ℂ] H}

section Block

variable (hG : IsRegularGNS Δ h Λ) {K : Submodule ℂ H} (hK : IsInvariant (regCoeff hG) K) {m : ℕ}
  (b : OrthonormalBasis (Fin m) ℂ K)

/-- The matrix of coefficients of a subspace in an orthonormal basis. -/
def blockMatrix : Matrix (Fin m) (Fin m) A :=
  Matrix.of fun i j => regCoeff hG (b i : H) (b j : H)

include hK

/-- A coefficient with the second vector in an invariant subspace is expanded in its basis. -/
theorem regCoeff_expand_left (p : H) {k : H} (hk : k ∈ K) :
    regCoeff hG p k = ∑ i, star ⟪(b i : H), p⟫_ℂ • regCoeff hG (b i : H) k := by
  have hx : p - ∑ i, ⟪(b i : H), p⟫_ℂ • (b i : H) ∈ Kᗮ :=
    mem_orthogonal_of_inner_eq_zero b fun l => by
      simp [inner_sub_right, inner_sum, inner_smul_right, inner_coe_basis b]
  have h1 := (hK k hk _ hx).2
  rw [map_sub, sub_apply, sub_eq_zero, map_sum, sum_apply] at h1
  rw [h1]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smulₛₗ, smul_apply]; rfl

/-- A coefficient with the first vector in an invariant subspace is expanded in its basis. -/
theorem regCoeff_expand_right (q : H) {k : H} (hk : k ∈ K) :
    regCoeff hG k q = ∑ i, ⟪(b i : H), q⟫_ℂ • regCoeff hG k (b i : H) := by
  have hx : q - ∑ i, ⟪(b i : H), q⟫_ℂ • (b i : H) ∈ Kᗮ :=
    mem_orthogonal_of_inner_eq_zero b fun l => by
      simp [inner_sub_right, inner_sum, inner_smul_right, inner_coe_basis b]
  have h1 := (hK k hk _ hx).1
  rw [map_sub, sub_eq_zero, map_sum] at h1
  simpa using h1

/-- The coefficient matrix of an invariant subspace is a unitary, by cancellation. -/
theorem blockMatrix_mem_unitary
    (hR : Dense (Submodule.span ℂ (Set.range fun p : A × A => Δ p.1 * inr A A p.2) :
      Set (CStarMinTensor A A))) :
    blockMatrix hG b ∈ unitary (Matrix (Fin m) (Fin m) A) := by
  have hcol : ∀ j w, colPairing Δ h Λ (b j : H) w =
      ∑ i, star (blockMatrix hG b i j) * rowPairing h Λ (b i : H) w := by
    intro j w
    have : colPairing Δ h Λ (b j : H) = ∑ i, (ContinuousLinearMap.mul ℂ A
        (star (blockMatrix hG b i j))).comp (rowPairing h Λ (b i : H)) := clm_ext fun y a => by
      rw [colPairing_tmul hG, regCoeff_expand_left hG hK b _ (b j).2, star_sum, Finset.sum_mul,
        sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', rowPairing_tmul hG,
        star_smul, star_star, smul_mul_assoc, mul_smul_comm]
      rfl
    rw [this, sum_apply]
    rfl
  have hrow : ∀ i w, rowPairing h Λ (b i : H) w =
      ∑ k, blockMatrix hG b i k * colPairing Δ h Λ (b k : H) w := by
    intro i w
    have : rowPairing h Λ (b i : H) = ∑ k, (ContinuousLinearMap.mul ℂ A
        (blockMatrix hG b i k)).comp (colPairing Δ h Λ (b k : H)) :=
      ContinuousLinearMap.ext_on hR (by
        rintro _ ⟨⟨x, a⟩, rfl⟩
        simp only [inr_apply]
        rw [rowPairing_mul_inr hG, ← regCoeff_apply hG,
          regCoeff_expand_right hG hK b _ (b i).2, Finset.sum_mul, sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
          colPairing_mul_inr hG, colPairing_comul hG, smul_one_mul, mul_smul_comm, smul_mul_assoc]
        rfl)
    rw [this, sum_apply]
    rfl
  rw [Unitary.mem_iff]
  constructor <;> ext i j
  · have h1 : ∀ q : H, ⟪(b i : H), q⟫_ℂ • (1 : A) =
        ∑ k, star (blockMatrix hG b k i) * regCoeff hG (b k : H) q := by
      intro q
      refine hG.denseRange.induction_on q (isClosed_eq (by fun_prop) (by fun_prop)) fun x => ?_
      rw [← colPairing_comul hG, hcol]
      simp only [regCoeff_apply hG]
    have h2 := h1 (b j : H)
    rw [inner_coe_basis b] at h2
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply]
    refine h2.symm.trans ?_
    split_ifs <;> simp
  · have h1 : ∀ q : H, ⟪(b i : H), q⟫_ℂ • (1 : A) =
        ∑ k, blockMatrix hG b i k * star (regCoeff hG q (b k : H)) := by
      intro q
      refine hG.denseRange.induction_on q (isClosed_eq (by fun_prop) (by fun_prop)) fun y => ?_
      rw [← rowPairing_tmul hG, hrow]
      simp only [colPairing_tmul hG, mul_one]
    have h2 := h1 (b j : H)
    rw [inner_coe_basis b] at h2
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply]
    refine h2.symm.trans ?_
    split_ifs <;> simp

/-- Only the zero combination of the rows of the coefficient matrix of an invariant subspace is
null for the state. -/
theorem blockMatrix_rows_nondegenerate
    (hR : Dense (Submodule.span ℂ (Set.range fun p : A × A => inr A A p.1 * Δ p.2) :
      Set (CStarMinTensor A A)))
    (ξ : Fin m → ℂ)
    (hξ : ∀ j, h (star (∑ a, ξ a • blockMatrix hG b a j) * ∑ a, ξ a • blockMatrix hG b a j) = 0) :
    ξ = 0 := by
  set p : H := ∑ a, star (ξ a) • (b a : H) with hp
  have hpK : p ∈ K := K.sum_mem fun a _ => K.smul_mem _ (b a).2
  have hcoef : ∀ j, regCoeff hG p (b j : H) = ∑ a, ξ a • blockMatrix hG b a j := fun j => by
    rw [hp, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smulₛₗ, smul_apply, starRingEnd_apply, star_star]
    rfl
  have hz : ∀ j, Λ (regCoeff hG p (b j : H)) = 0 := fun j => by
    refine (inner_self_eq_zero (𝕜 := ℂ)).1 ?_
    rw [hG.inner_apply, hcoef, hξ j]
  have hp0 : p = 0 := eq_zero_of_regOp_eq_zero hG hR fun q => by
    change Λ (regCoeff hG p q) = 0
    rw [regCoeff_expand_right hG hK b q hpK, map_sum]
    simp [hz]
  funext a
  have := congrArg (fun z => ⟪(b a : H), z⟫_ℂ) hp0
  simpa [hp, inner_sum, inner_smul_right, inner_coe_basis b] using this

/-- The coefficient matrix of an invariant subspace is comultiplicative. -/
theorem blockMatrix_isComulMat
    (hR : Dense (Submodule.span ℂ (Set.range fun p : A × A => Δ p.1 * inr A A p.2) :
      Set (CStarMinTensor A A)))
    {Γ : CStarMinTensor A A →⋆ₐ[ℂ] CStarMinTensor A (CStarMinTensor A A)}
    (hΓ : ∀ a b, Γ (tmul a b) = mapRight A (inl A A) (Δ a) * tmul 1 (tmul 1 b))
    (hco : ∀ a, Γ (Δ a) = mapRight A Δ (Δ a)) : IsComulMat Δ (blockMatrix hG b) := by
  intro l j
  set c : Fin m → A := fun i => blockMatrix hG b i j
  let T : A → A →L[ℂ] CStarMinTensor A A := fun a =>
    ((ContinuousLinearMap.mul ℂ _).flip (tmul (1 : A) a)).comp (inlCLM A)
  have hT : ∀ a z, T a z = tmul z a := fun a z => by
    simp [T, inlCLM_apply, tmul_mul_tmul]
  suffices hmain : ∀ p : H, comulCLM Δ (regCoeff hG p (b j : H)) =
      ∑ i, T (c i) (regCoeff hG p (b i : H)) by
    have := hmain (b l : H)
    simp only [comulCLM_apply, hT] at this
    exact this
  intro p
  refine hG.denseRange.induction_on p (isClosed_eq (by fun_prop) (by fun_prop)) fun y => ?_
  let Q : H → (Fin m → H) → A := fun q ζ => ⟪q, q⟫_ℂ • 1 - ∑ i, star (regCoeff hG (ζ i) q) * c i
    - star (∑ i, star (regCoeff hG (ζ i) q) * c i) + ∑ i, ∑ k, ⟪ζ i, ζ k⟫_ℂ • (star (c i) * c k)
  let F : H → (Fin m → H) → CStarMinTensor A A := fun q ζ =>
    comulCLM Δ (regCoeff hG (Λ y) q) - ∑ i, T (c i) (regCoeff hG (Λ y) (ζ i))
  suffices hle : ∀ q ζ, ‖F q ζ‖ ≤ ‖Λ y‖ * √‖Q q ζ‖ by
    have hQ : Q (b j : H) (fun i => (b i : H)) = 0 := by
      have hu := congr_fun (congr_fun (blockMatrix_mem_unitary hG hK b hR).1 j) j
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, if_true] at hu
      simp only [Q, inner_coe_basis b, if_true, one_smul, ite_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, c]
      change 1 - ∑ i, star (blockMatrix hG b i j) * blockMatrix hG b i j -
        star (∑ i, star (blockMatrix hG b i j) * blockMatrix hG b i j) +
          ∑ i, star (blockMatrix hG b i j) * blockMatrix hG b i j = 0
      rw [hu, star_one]
      abel
    have h1 := hle (b j : H) fun i => (b i : H)
    rw [hQ, norm_zero, Real.sqrt_zero, mul_zero] at h1
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h1 (norm_nonneg _)))
  intro q
  refine hG.denseRange.induction_on q (p := fun q => ∀ ζ, ‖F q ζ‖ ≤ ‖Λ y‖ * √‖Q q ζ‖) ?_
    fun x ζ => ?_
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun ζ => isClosed_le (by fun_prop) (by fun_prop)
  have hΛ : DenseRange (Pi.map fun _ : Fin m => (Λ : A → H)) :=
    DenseRange.piMap fun _ => hG.denseRange
  refine hΛ.induction_on ζ (isClosed_le (by fun_prop) (by fun_prop)) fun z => ?_
  set w : CStarMinTensor A A := Δ x - ∑ i, tmul (z i) (c i) with hw
  have hF : F (Λ x) (Pi.map (fun _ => (Λ : A → H)) z) = regTensor h Γ y w := by
    simp only [F, hT, hw, map_sub, map_sum, regTensor_comul hG hco, regTensor_tmul hG hΓ,
      Pi.map_apply, comulCLM_apply]
  have hcross : ∀ i, leftSlice h (star (Δ x) * tmul (z i) (c i)) =
      star (regCoeff hG (Λ (z i)) (Λ x)) * c i := fun i => by
    rw [← colPairing_apply hG, colPairing_tmul hG]
  have hQ : Q (Λ x) (Pi.map (fun _ => (Λ : A → H)) z) = leftSlice h (star w * w) := by
    have h1 : leftSlice h (star (Δ x) * Δ x) = ⟪Λ x, Λ x⟫_ℂ • (1 : A) := by
      rw [← colPairing_apply hG, colPairing_comul hG]
    have h2 : ∀ i, leftSlice h (star (tmul (z i) (c i)) * Δ x) =
        star (star (regCoeff hG (Λ (z i)) (Λ x)) * c i) := fun i => by
      rw [← hcross, ← leftSlice_star hG.isState, star_mul, star_star]
    have h3 : ∀ i k, leftSlice h (star (tmul (z i) (c i)) * tmul (z k) (c k)) =
        ⟪Λ (z i), Λ (z k)⟫_ℂ • (star (c i) * c k) := fun i k => by
      rw [star_tmul, tmul_mul_tmul, leftSlice_tmul hG.isState, hG.inner_apply]
    simp only [Q, Pi.map_apply, hw]
    rw [star_sub, sub_mul, mul_sub, mul_sub, map_sub, map_sub, map_sub, h1]
    simp only [star_sum, Finset.mul_sum, Finset.sum_mul, map_sum, h2, h3, hcross]
    rw [Finset.sum_comm]
    abel
  rw [hF, hQ]
  exact norm_regTensor_le hG hΓ y w

end Block

/-- If the products `θ b * Δ a` span a dense subspace then so do the products `Δ a * θ b`. -/
theorem dense_span_comul_mul_of_mul_comul (θ : A →⋆ₐ[ℂ] CStarMinTensor A A)
    (hd : Dense (Submodule.span ℂ (Set.range fun p : A × A => θ p.1 * Δ p.2) :
      Set (CStarMinTensor A A))) :
    Dense (Submodule.span ℂ (Set.range fun p : A × A => Δ p.1 * θ p.2) :
      Set (CStarMinTensor A A)) := by
  intro z
  refine star_star z ▸ map_mem_closure continuous_star (hd (star z)) fun x hx => ?_
  refine Submodule.span_induction (p := fun x _ => star x ∈
    Submodule.span ℂ (Set.range fun p : A × A => Δ p.1 * θ p.2)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    exact Submodule.subset_span ⟨(star b, star a), by
      simp only [star_mul, StarHomClass.map_star θ, StarHomClass.map_star Δ]⟩
  · simp
  · intro x y _ _ hx hy
    rw [star_add]
    exact add_mem hx hy
  · intro r x _ hx
    rw [star_smul]
    exact Submodule.smul_mem _ _ hx

/-- For a coassociative comultiplication with both cancellations and a left invariant state, the
entries of the unitary comultiplicative matrices with no null row combination span a dense
subspace. -/
theorem dense_span_rows_nondegenerate_entries (hh : IsState h.toLinearMap)
    (hl : ∀ a, leftConv Δ h a = h a • 1)
    {Γ : CStarMinTensor A A →⋆ₐ[ℂ] CStarMinTensor A (CStarMinTensor A A)}
    (hΓ : ∀ a b, Γ (tmul a b) = mapRight A (inl A A) (Δ a) * tmul 1 (tmul 1 b))
    (hco : ∀ a, Γ (Δ a) = mapRight A Δ (Δ a))
    (hLeft : Dense (Submodule.span ℂ (Set.range fun p : A × A => inl A A p.1 * Δ p.2) :
      Set (CStarMinTensor A A)))
    (hRight : Dense (Submodule.span ℂ (Set.range fun p : A × A => inr A A p.1 * Δ p.2) :
      Set (CStarMinTensor A A))) :
    Dense (Submodule.span ℂ {a | ∃ (m : ℕ) (r : Matrix (Fin m) (Fin m) A),
      IsComulMat Δ r ∧ r ∈ unitary (Matrix (Fin m) (Fin m) A) ∧
      (∀ ξ : Fin m → ℂ, (∀ j, h (star (∑ a, ξ a • r a j) * ∑ a, ξ a • r a j) = 0) → ξ = 0) ∧
      ∃ i j, r i j = a} : Set A) := by
  set M := Submodule.span ℂ {a | ∃ (m : ℕ) (r : Matrix (Fin m) (Fin m) A),
      IsComulMat Δ r ∧ r ∈ unitary (Matrix (Fin m) (Fin m) A) ∧
      (∀ ξ : Fin m → ℂ, (∀ j, h (star (∑ a, ξ a • r a j) * ∑ a, ξ a • r a j) = 0) → ξ = 0) ∧
      ∃ i j, r i j = a}
  have hR := dense_span_comul_mul_of_mul_comul (inr A A) hRight
  obtain ⟨H, _, _, _, Λ, hG⟩ := exists_isRegularGNS hh hl
  have hT : ∀ ξ : H, ξ ≠ 0 → ∃ T : H →L[ℂ] H, IsSelfAdjoint T ∧ IsCompactOperator T ∧
      Intertwines (regCoeff hG) T ∧ ⟪ξ, T ξ⟫_ℂ ≠ 0 := by
    intro ξ hξ
    obtain ⟨η, hη⟩ : ∃ η, regOp hG η ξ ≠ 0 := by
      by_contra hne
      exact hξ (eq_zero_of_forall_regOp_apply hG fun η => not_not.1 fun h0 => hne ⟨η, h0⟩)
    refine ⟨(ContinuousLinearMap.adjoint (regOp hG η)).comp (regOp hG η), ?_,
      IsCompactOperator.clm_comp (isCompactOperator_regOp hG hR η)
        (ContinuousLinearMap.adjoint (regOp hG η)),
      (intertwines_adjoint_regOp hG hΓ hco hR η).comp (intertwines_regOp hG hΓ hco η), ?_⟩
    · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_adjoint]
    · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
      exact inner_self_ne_zero.2 hη
  obtain ⟨S, hmin, -, htop⟩ := exists_orthogonal_family hT
  have hblock : ∀ K ∈ S, ∀ k ∈ K, ∀ q, regCoeff hG k q ∈ M := by
    intro K hKS k hk q
    obtain ⟨-, hfin, hinv, -⟩ := hmin K hKS
    let b := stdOrthonormalBasis ℂ K
    rw [regCoeff_expand_right hG hinv b q hk]
    refine sum_mem fun i _ => M.smul_mem _ ?_
    rw [regCoeff_expand_left hG hinv b k (b i).2]
    refine sum_mem fun l _ => M.smul_mem _ (Submodule.subset_span ?_)
    exact ⟨_, blockMatrix hG b, blockMatrix_isComulMat hG hinv b hR hΓ hco,
      blockMatrix_mem_unitary hG hinv b hR, blockMatrix_rows_nondegenerate hG hinv b hRight,
      l, i, rfl⟩
  have hall : ∀ p q, regCoeff hG p q ∈ M.topologicalClosure := by
    intro p q
    have hcl : IsClosed {p : H | regCoeff hG p q ∈ M.topologicalClosure} :=
      M.isClosed_topologicalClosure.preimage (by fun_prop)
    have hp : p ∈ (sSup S).topologicalClosure := htop ▸ Submodule.mem_top
    refine Submodule.topologicalClosure_minimal (sSup S)
      (t := (M.topologicalClosure).comap ((regCoeff hG).flip q).toLinearMap) ?_ hcl hp
    exact sSup_le fun K hKS k hk => M.le_topologicalClosure (hblock K hKS k hk q)
  have hsurj : Function.Surjective (leftSlice h : CStarMinTensor A A →L[ℂ] A) := fun a =>
    ⟨tmul 1 a, by rw [leftSlice_tmul hh, hh.map_one, one_smul]⟩
  intro a
  refine closure_minimal ?_ M.isClosed_topologicalClosure
    (hsurj.denseRange.dense_image (leftSlice h).continuous hLeft a)
  rintro _ ⟨w, hw, rfl⟩
  refine Submodule.span_induction (p := fun w _ => leftSlice h w ∈ M.topologicalClosure)
    ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨⟨a', x⟩, rfl⟩
    have := hall (Λ (star a')) (Λ x)
    rwa [regCoeff_apply_apply, star_star, ← inl_apply] at this
  · simp
  · intro u v _ _ hu hv
    rw [map_add]
    exact add_mem hu hv
  · intro r u _ hu
    rw [map_smul]
    exact Submodule.smul_mem _ r hu

end StandardForms.CompactQuantumGroup

end
