import Canon.Other.Proofs.Lemmas.Manifold.GnomonicChart
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Great circles as smoothly embedded circles
-/

noncomputable section

open Metric Set Module
open scoped Manifold ContDiff ComplexConjugate

namespace Canon

/-- The great circle on which a linear isometry of `ℂ` into `ℝ³` wraps the unit circle. -/
def greatCircle (A : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (q : Circle) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨A q, mem_sphere_zero_iff_norm.2 ((A.norm_map q).trans (Circle.norm_coe q))⟩

/-- A chart composed with a diffeomorphism is in the maximal atlas. -/
theorem mem_maximalAtlas_diffeomorph_trans {H M : Type*} [TopologicalSpace H] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {T : M ≃ₜ M} (hT : ContMDiff I I ∞ T)
    (hT' : ContMDiff I I ∞ T.symm) {c : OpenPartialHomeomorph M H}
    (hc : c ∈ IsManifold.maximalAtlas I ∞ M) :
    T.symm.toOpenPartialHomeomorph ≫ₕ c ∈ IsManifold.maximalAtlas I ∞ M :=
  (T.symm.toOpenPartialHomeomorph ≫ₕ c).mem_maximalAtlas_of_contMDiffOn
    ((contMDiffOn_of_mem_maximalAtlas hc).comp hT'.contMDiffOn fun _ hx => hx.2)
    (hT.comp_contMDiffOn ((contMDiffOn_symm_of_mem_maximalAtlas hc).mono fun _ hx => hx.1))

/-- The basis `q, q I` of the complex line, for a point `q` of the circle. -/
def circleFrame (q : Circle) : OrthonormalBasis (Fin 2) ℝ ℂ :=
  Complex.orthonormalBasisOneI.map (rotation q)

theorem circleFrame_zero (q : Circle) : circleFrame q 0 = (q : ℂ) := by
  simp [circleFrame, rotation_apply]

theorem circleFrame_one (q : Circle) : circleFrame q 1 = (q : ℂ) * Complex.I := by
  simp [circleFrame, rotation_apply]

/-- The image of a great circle under a diffeomorphism of the sphere is a smoothly embedded
circle. -/
theorem isSmoothEmbedding_comp_greatCircle (A : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    {T : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hT : ContMDiff (𝓡 2) (𝓡 2) ∞ T) (hT' : ContMDiff (𝓡 2) (𝓡 2) ∞ T.symm) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (T ∘ greatCircle A) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hc : Continuous (greatCircle A) := (A.continuous.comp continuous_subtype_val).subtype_mk _
  have hinj : Function.Injective (greatCircle A) := fun p q h =>
    Subtype.ext (A.injective (congrArg Subtype.val h))
  refine ⟨⟨ℝ, inferInstance, inferInstance, fun q => ?_⟩,
    T.isEmbedding.comp (hc.isClosedEmbedding hinj).isEmbedding⟩
  set e := circleFrame q
  have hv : Orthonormal ℝ (({0, 1} : Set (Fin 3)).domRestrict ![A (e 0), A (e 1), 0]) := by
    have he := A.orthonormal_comp_iff.2 e.orthonormal
    rw [orthonormal_iff_ite] at he ⊢
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    obtain rfl | rfl : i = 0 ∨ i = 1 := hi <;> obtain rfl | rfl : j = 0 ∨ j = 1 := hj
    · simp
    · simp [Subtype.ext_iff]
    · simp [Subtype.ext_iff]
    · simp
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb0 : b 0 = A (e 0) := by simpa using hb 0 (by simp)
  have hb1 : b 1 = A (e 1) := by simpa using hb 1 (by simp)
  have hrepr : ∀ z : ℂ, b.repr (A z) 0 = e.repr z 0 ∧ b.repr (A z) 1 = e.repr z 1 ∧
      b.repr (A z) 2 = 0 := fun z => by
    have hz : A z = e.repr z 0 • b 0 + e.repr z 1 • b 1 := by
      conv_lhs => rw [← e.sum_repr z]
      simp only [Fin.sum_univ_two, map_add, map_smul, hb0, hb1]
    refine ⟨?_, ?_, ?_⟩ <;> simp [hz]
  let L : (EuclideanSpace ℝ (Fin 1) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p => !₂[p.1 0, p.2]
        invFun := fun v => (!₂[v 0], v 1)
        left_inv := fun p => by
          refine Prod.ext (PiLp.ext fun i => ?_) ?_
          · fin_cases i; simp
          · simp
        right_inv := fun v => by ext i; fin_cases i <;> simp
        map_add' := fun p p' => by ext i; fin_cases i <;> simp
        map_smul' := fun r p => by ext i; fin_cases i <;> simp }
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
    (T.continuous.comp hc).continuousAt L (gnomonicChart e)
    (T.symm.toOpenPartialHomeomorph ≫ₕ gnomonicChart b) ?_ ?_ (gnomonicChart_mem_maximalAtlas e)
    (mem_maximalAtlas_diffeomorph_trans hT hT' (gnomonicChart_mem_maximalAtlas b)) fun u _ => ?_
  · show 0 < e.repr (q : ℂ) 0
    rw [← circleFrame_zero q, e.repr_self]
    simp
  · refine ⟨mem_univ _, ?_⟩
    show 0 < b.repr (T.symm (T (greatCircle A q)) : EuclideanSpace ℝ (Fin 3)) 0
    rw [T.symm_apply_apply]
    show 0 < b.repr (A q) 0
    rw [(hrepr q).1, ← circleFrame_zero q, e.repr_self]
    simp
  · refine PiLp.ext fun i => ?_
    show gnomonicChart b (T.symm (T (greatCircle A (gnomonicSymm e u)))) i = _
    rw [T.symm_apply_apply]
    obtain ⟨h0, h1, h2⟩ := hrepr (gnomonicSymm e u : ℂ)
    have hne := gnomonicPoint_ne_zero e u
    fin_cases i
    · show b.repr (A (gnomonicSymm e u : ℂ)) 1 / b.repr (A (gnomonicSymm e u : ℂ)) 0 = u 0
      rw [h1, h0, repr_gnomonicSymm_zero]
      rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, repr_gnomonicSymm_succ]
      field_simp
    · show b.repr (A (gnomonicSymm e u : ℂ)) 2 / b.repr (A (gnomonicSymm e u : ℂ)) 0 = 0
      rw [h2, zero_div]

/-- A great circle is a smoothly embedded circle. -/
theorem isSmoothEmbedding_greatCircle (A : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (greatCircle A) :=
  isSmoothEmbedding_comp_greatCircle A (T := Homeomorph.refl _) contMDiff_id contMDiff_id

end Canon

end
