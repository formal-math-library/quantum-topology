/-
The neck of a handle in the frame of an aligned field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScaledCurve
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Slide

/-!
# The frame in the neck

The coordinates of the neck of a handle are orthogonal, with the factor `μ` for lengths.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.exists_coord_neck`: **the neck in the frame of the
  field.**
-/

open Complex HeegaardFloer Manifold Matrix Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {q : ℂ × ℝ}

/-- The coordinates of the neck of a handle are orthonormal. -/
theorem Handle.exists_coord_neck (H : Handle w d) (ht : q.2 ∈ Ioc 0 d)
    (hq : |q.1.im| ≤ 1) : ∃ R : Matrix (Fin 3) (Fin 3) ℝ, R * Rᵀ = 1 ∧
      (∀ i, R (i + 1) ⨯₃ R (i + 2) = R i) ∧ ∀ u : ℂ × ℝ, H.coord (neckPoint w H.radius q)
        (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (neckPoint w H.radius) q u) =
          Rᵀ *ᵥ ![u.1.re, u.1.im, u.2] := by
  have h0 : H.IsLineMap 1 I (neckPoint w H.radius) q := by
    have h0 := H.isLineMap q.1 q.2 ht.1 (by rwa [H.stretch_eq_one _ ht.2, one_pow])
    rwa [H.stretch_eq_one _ ht.2, ofReal_one, one_pow, one_mul] at h0
  set n := neckPoint w H.radius with hn
  let D : ℂ × ℝ →ₗ[ℝ] Fin 3 → ℝ := (H.coord (n q)).toLinearMap ∘ₗ
    (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n q).toLinearMap
  set a := D (1, 0) with ha
  set b := D (I, 0) with hb
  set f := H.field (n q) with hf
  have h1 : f ⬝ᵥ f = 1 := h0.dotProduct_self
  have h2 : D (0, 1) = f := (congrArg (H.coord (n q)) h0.mfderiv_apply).trans
    (by rw [one_smul, H.coord_vector])
  have h3 := (H.leftMul_eq _ _).symm.trans h0.leftMul_apply
  have h4 : f ⬝ᵥ a = 0 := neg_eq_zero.1 (congrArg Prod.fst h3)
  have h5 : f ⨯₃ a = b := by
    have h5 := congrArg (H.coord (n q)) (congrArg Prod.snd h3)
    rw [H.coord_vector] at h5
    exact ((zero_add _).symm.trans (congrArg (· + _) (zero_smul ℝ f).symm)).trans h5
  have h6 : f ⬝ᵥ (a ⨯₃ b) = 1 := (H.extDeriv_form_apply _ _ _).symm.trans h0.extDeriv_apply
  have h7 : a ⬝ᵥ a = 1 := by
    rwa [← h5, cross_cross_eq_smul_sub_smul', h4, zero_smul, sub_zero,
      dotProduct_smul, h1, smul_eq_mul, mul_one] at h6
  refine ⟨of ![a, b, f], ?_, ?_, fun u => ?_⟩
  · have h8 : b ⬝ᵥ b = 1 := by
      rw [← h5, cross_dot_cross, h1, h7, dotProduct_comm a f, h4]
      simp
    have h9 : b ⬝ᵥ a = 0 := by rw [← h5, dotProduct_comm, dot_cross_self]
    have h10 : b ⬝ᵥ f = 0 := by rw [← h5, dotProduct_comm, dot_self_cross]
    ext i j
    change (![a, b, f] i) ⬝ᵥ (![a, b, f] j) = _
    fin_cases i <;> fin_cases j <;>
      simp [h1, h4, h7, h8, h9, h10, dotProduct_comm a f, dotProduct_comm a b, dotProduct_comm f b]
  · intro i
    fin_cases i
    · change b ⨯₃ f = a
      rw [← h5, cross_cross_eq_smul_sub_smul, h1, dotProduct_comm a f, h4]
      simp
    · exact h5
    · change a ⨯₃ b = f
      rw [← h5, cross_cross_eq_smul_sub_smul', h7, h4]
      simp
  · have h8 : u = u.1.re • (1, 0) + u.1.im • (I, 0) + u.2 • (0, 1) := by
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
    change D u = _
    conv_lhs => rw [h8]
    rw [map_add, map_add, map_smul, map_smul, map_smul, h2, ← ha, ← hb]
    ext k
    simp [mulVec, dotProduct, Fin.sum_univ_three]
    ring

namespace AlignedField

/-- The coordinates of a neck are smooth. -/
theorem contMDiffAt_neck (N : AlignedField F A H P ν ε δ μ B) (j : Fin g ⊕ Fin g)
    (ht : q.2 ∈ Ioc 0 d) (hq : |q.1.im| ≤ 1) (hB : neckPoint w H.radius q ∈ ball 0 B) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (N.neck j) q :=
  ((N.isScaled j).isSmoothChart.contMDiffOn.contMDiffAt ((N.handle j).open_source.mem_nhds
    ((N.isScaled j).source_eq ▸ hB))).comp q
      (H.isLineMap q.1 q.2 ht.1 (by rwa [H.stretch_eq_one _ ht.2, one_pow])).contMDiffAt

/-- The coordinates of a neck are orthogonal, with the factor `μ` for lengths. -/
theorem exists_coord_neck (N : AlignedField F A H P ν ε δ μ B) (j : Fin g ⊕ Fin g)
    (ht : q.2 ∈ Ioc 0 d) (hq : |q.1.im| ≤ 1) (hB : neckPoint w H.radius q ∈ ball 0 B) :
    ∃ R : Matrix (Fin 3) (Fin 3) ℝ, R * Rᵀ = 1 ∧ (∀ i, R (i + 1) ⨯₃ R (i + 2) = R i) ∧
      ∀ u : ℂ × ℝ, N.coord (N.neck j q) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3)
        (N.neck j) q u) =
          μ • Rᵀ *ᵥ ![u.1.re, u.1.im, u.2] := by
  obtain ⟨R, h1, h2, h3⟩ := H.exists_coord_neck ht hq
  refine ⟨R, h1, h2, fun u => ?_⟩
  have h4 := ((N.isScaled j).isSmoothChart.contMDiffOn.contMDiffAt
    ((N.handle j).open_source.mem_nhds ((N.isScaled j).source_eq ▸ hB))).mdifferentiableAt
      (by simp)
  have h5 := (H.isLineMap q.1 q.2 ht.1
    (by rwa [H.stretch_eq_one _ ht.2, one_pow])).contMDiffAt.mdifferentiableAt (by simp)
  rw [← h3, ← N.coord_vector (N.neck j q) (H.coord _ _), ← map_smul]
  refine congrArg (N.coord _) ((congrArg (fun D : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => D u)
    (mfderiv_comp q h4 h5)).trans ?_)
  exact (congrArg (mfderiv (𝓡 3) (𝓡 3) (N.handle j) (neckPoint w H.radius q))
    (H.vector_coord _ _).symm).trans ((N.isScaled j).mfderiv_vector hB _)

/-- The coordinates of a neck are local coordinates. -/
theorem exists_mfderiv_neck_eq (N : AlignedField F A H P ν ε δ μ B) (j : Fin g ⊕ Fin g)
    (hμ : 0 < μ) (ht : q.2 ∈ Ioc 0 d) (hq : |q.1.im| ≤ 1) (hB : neckPoint w H.radius q ∈ ball 0 B)
    (v : TangentSpace (𝓡 3) (N.neck j q)) :
    ∃ u : ℂ × ℝ, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck j) q u = v := by
  obtain ⟨R, h1, -, h2⟩ := N.exists_coord_neck j ht hq hB
  set a := μ⁻¹ • R *ᵥ N.coord (N.neck j q) v
  refine ⟨(⟨a 0, a 1⟩, a 2), (N.coord (N.neck j q)).injective ((h2 _).trans ?_)⟩
  have h3 : ![a 0, a 1, a 2] = a := by
    ext i
    fin_cases i <;> rfl
  change μ • Rᵀ *ᵥ ![a 0, a 1, a 2] = _
  rw [h3, mulVec_smul, smul_smul, mul_inv_cancel₀ hμ.ne', one_smul, mulVec_mulVec,
    mul_eq_one_comm.1 h1, one_mulVec]

end AlignedField

end SeibergWitten.HeegaardPlug
