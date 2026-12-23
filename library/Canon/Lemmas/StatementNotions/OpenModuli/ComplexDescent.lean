/-
Complex structures on two pieces of a surface that agree on the overlap.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.ComplexPieces

/-!
# Gluing families of complex structures

Families of complex structures on two pieces of a surface that agree on the overlap are the
restrictions of one family of complex structures.

## Main results

* `StatementNotions.OpenModuli.IsComplexFamily.exists_desc`
* `StatementNotions.OpenModuli.IsCollar.map`
-/

open Set Function Manifold
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

variable {n : ℕ} {M N W : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 2) N]
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 2) W]

/-- Complex structures on two pieces of a surface that agree on the overlap are the restrictions of
one complex structure. -/
theorem IsComplexFamily.exists_desc [IsManifold (𝓡∂ 2) ∞ M] [IsManifold (𝓡∂ 2) ∞ N]
    [IsManifold (𝓡∂ 2) ∞ W] {i : ExtendedSimplex n → M → W} {j : ExtendedSimplex n → N → W}
    (hi : IsEmbeddingFamily i) (hj : IsEmbeddingFamily j)
    (hij : ∀ b w, w ∈ range (i b) ∨ w ∈ range (j b))
    {J : ExtendedSimplex n → ∀ x : M, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
    (hJ : IsComplexFamily J)
    {K : ExtendedSimplex n → ∀ x : N, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
    (hK : IsComplexFamily K)
    (h : ∀ b x y, i b x = j b y → ∀ v w,
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (i b) x v : Plane) = mfderiv (𝓡∂ 2) (𝓡∂ 2) (j b) y w →
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (i b) x (J b x v) : Plane) =
        mfderiv (𝓡∂ 2) (𝓡∂ 2) (j b) y (K b y w)) :
    ∃ T : ExtendedSimplex n → ∀ x : W, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x,
      IsComplexFamily T ∧
      (∀ b x v, mfderiv (𝓡∂ 2) (𝓡∂ 2) (i b) x (J b x v) =
        T b (i b x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (i b) x v)) ∧
      ∀ b y v, mfderiv (𝓡∂ 2) (𝓡∂ 2) (j b) y (K b y v) =
        T b (j b y) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (j b) y v) := by
  have key : ∀ b w, ∃ T : Plane →L[ℝ] Plane,
      (∀ x, i b x = w → ∀ v, (mfderiv (𝓡∂ 2) (𝓡∂ 2) (i b) x (J b x v) : Plane) =
        T (mfderiv (𝓡∂ 2) (𝓡∂ 2) (i b) x v)) ∧
      ∀ y, j b y = w → ∀ v, (mfderiv (𝓡∂ 2) (𝓡∂ 2) (j b) y (K b y v) : Plane) =
        T (mfderiv (𝓡∂ 2) (𝓡∂ 2) (j b) y v) := by
    intro b w
    rcases hij b w with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · have hx := hi.isInvertible_mfderiv b x
      refine ⟨(mfderiv (𝓡∂ 2) (𝓡∂ 2) (i b) x).comp ((J b x).comp
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) (i b) x).inverse), fun x' hx' v => ?_, fun y hy v => ?_⟩
      · rw [hi.injective b hx']
        exact congrArg (fun u => mfderiv (𝓡∂ 2) (𝓡∂ 2) (i b) x (J b x u))
          (hx.inverse_apply_self v).symm
      · exact (h b x y hy.symm _ v (hx.self_apply_inverse _)).symm
    · have hy := hj.isInvertible_mfderiv b y
      refine ⟨(mfderiv (𝓡∂ 2) (𝓡∂ 2) (j b) y).comp ((K b y).comp
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) (j b) y).inverse), fun x hx v => ?_, fun y' hy' v => ?_⟩
      · exact h b x y hx v _ (hy.self_apply_inverse _).symm
      · rw [hj.injective b hy']
        exact congrArg (fun u => mfderiv (𝓡∂ 2) (𝓡∂ 2) (j b) y (K b y u))
          (hy.inverse_apply_self v).symm
  choose T hTi hTj using key
  refine ⟨T, ⟨fun b w v => ?_, fun ⟨b, w⟩ => ?_⟩, fun b x => hTi b _ x rfl,
    fun b y => hTj b _ y rfl⟩
  · rcases hij b w with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · obtain ⟨v, rfl⟩ := hi.surjective_mfderiv b x v
      have h1 := hTi b _ x rfl
      exact ((congrArg (T b (i b x)) (h1 v)).symm.trans (h1 (J b x v)).symm).trans
        ((congrArg _ (hJ.comp_self b x v)).trans (map_neg _ _))
    · obtain ⟨v, rfl⟩ := hj.surjective_mfderiv b y v
      have h1 := hTj b _ y rfl
      exact ((congrArg (T b (j b y)) (h1 v)).symm.trans (h1 (K b y v)).symm).trans
        ((congrArg _ (hK.comp_self b y v)).trans (map_neg _ _))
  · rcases hij b w with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact contMDiffAt_endomorphism hi hJ (fun b x => hTi b _ x rfl) b x
    · exact contMDiffAt_endomorphism hj hK (fun b y => hTj b _ y rfl) b y

/-- Collars are sent to collars by holomorphic open embeddings. -/
theorem IsCollar.map [IsManifold (𝓡∂ 2) ∞ M] {i : ExtendedSimplex n → M → W}
    {J : ExtendedSimplex n → ∀ x : M, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
    {T : ExtendedSimplex n → ∀ x : W, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
    {c : ExtendedSimplex n → halfAnnulus → M} {E E' : Set halfAnnulus} (hc : IsCollar J c E)
    (hi : IsEmbeddingFamily i)
    (hT : ∀ b x v, mfderiv (𝓡∂ 2) (𝓡∂ 2) (i b) x (J b x v) =
      T b (i b x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (i b) x v))
    (h : ∀ b b', ∀ z ∈ E', i b (c b z) = i b' (c b' z)) : IsCollar T (fun b => i b ∘ c b) E' := by
  refine ⟨hi.comp hc.isEmbeddingFamily, fun b z v => ?_, h⟩
  rw [mfderiv_comp z (hi.mdifferentiableAt b _) (hc.isEmbeddingFamily.mdifferentiableAt b z)]
  exact (congrArg _ (hc.holomorphic b z v)).trans (hT b _ _)

end StatementNotions.OpenModuli

end
