/-
Positive simplices of the ball represent the complex orientation at the centre.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.DeligneMumford
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.PointClass

/-!
# Positive simplices of the ball

An affine simplex of the unit ball of `ℂ^d` which is positive at `0` in the sense of
`ModuliIntersectionData.IsPositiveSimplexAtZero` represents the complex orientation at `0`.

## Main results

* `StableMappingClass.Moduli.exists_isPositiveSimplexAtZero`,
  `StableMappingClass.Moduli.exists_isAffineSimplex`: positive simplices exist.
* `StableMappingClass.Moduli.exists_ballSimplex`: the simplex and its class.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology Module

noncomputable section

namespace StableMappingClass.Moduli

variable {d : ℕ}

/-- An affine simplex with real weights is the affine simplex with complex weights. -/
theorem affine_eq_sum_complex (p : Fin (2 * d + 1) → (Fin d → ℂ))
    (t : stdSimplex ℝ (Fin (2 * d + 1))) :
    SingularSimplex.affine p t = ∑ j, (t.1 j : ℂ) • p j := by
  rw [SingularSimplex.affine_apply]
  exact Finset.sum_congr rfl fun j _ => (Complex.coe_smul _ _).symm

/-- The points of an affine simplex with vertices in the ball lie in the ball. -/
theorem sum_complex_mem_ball {p : Fin (2 * d + 1) → (Fin d → ℂ)}
    (hp : ∀ j, p j ∈ Metric.ball (0 : Fin d → ℂ) 1) (t : stdSimplex ℝ (Fin (2 * d + 1))) :
    ∑ j, (t.1 j : ℂ) • p j ∈ Metric.ball (0 : Fin d → ℂ) 1 := by
  rw [← affine_eq_sum_complex]
  exact (convex_ball (0 : Fin d → ℂ) 1).sum_mem (fun i _ => t.2.1 i) t.2.2 fun i _ => hp i

/-- The ball contains a positive simplex around `0`. -/
theorem exists_isPositiveSimplexAtZero (d : ℕ) :
    ∃ p : Fin (2 * d + 1) → (Fin d → ℂ), ModuliIntersectionData.IsPositiveSimplexAtZero p := by
  have hball : (realCoord d).symm ⁻¹' Metric.ball (0 : Fin d → ℂ) 1 ∈
      𝓝 (0 : EuclideanSpace ℝ (Fin (2 * d))) :=
    (Metric.isOpen_ball.preimage (realCoord d).symm.continuous).mem_nhds (by simp)
  obtain ⟨a, b, N, ha, hb, hdet, -, hN, hN', -⟩ := exists_affine_simplex_mem_nhds hball
  obtain ⟨t₀, ht₀, h₀⟩ := hN' _ hN
  refine ⟨fun j => (realCoord d).symm (a j), fun j => ?_, ⟨t₀.1, ht₀, t₀.2.2, ?_⟩, ?_⟩
  · classical
    have h1 := ha (stdSimplex.vertex j)
    rw [SingularSimplex.affine_apply, Finset.sum_eq_single j (fun k _ hk => ?_)
      (fun h => absurd (Finset.mem_univ j) h)] at h1
    · simpa using h1
    · simp [hk]
  · have h1 := congrArg (realCoord d).symm h₀
    rw [SingularSimplex.affine_apply, map_sum, map_zero] at h1
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1
    rw [map_smul]
    exact Complex.coe_smul _ _
  · rw [Basis.det_apply, ← Matrix.det_transpose] at hdet
    convert hdet using 2
    ext i c
    simp only [Matrix.transpose_apply, Basis.toMatrix_apply, Matrix.of_apply, hb,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, PiLp.sub_apply]
    have h1 : ∀ j, a j c = realCoord d ((realCoord d).symm (a j)) c := fun j => by
      rw [ContinuousLinearEquiv.apply_symm_apply]
    rw [h1 i.succ, h1 0, realCoord_apply, realCoord_apply]
    split_ifs <;> simp

universe w

/-- The affine simplex with vertices in the ball, followed by a map, exists. -/
theorem exists_isAffineSimplex {X : Type w} [TopologicalSpace X]
    {φ : Metric.ball (0 : Fin d → ℂ) 1 → X} (hφ : Continuous φ)
    {p : Fin (2 * d + 1) → (Fin d → ℂ)}
    (hp : ModuliIntersectionData.IsPositiveSimplexAtZero p) :
    ∃ s, ModuliIntersectionData.IsAffineSimplex φ p s :=
  ⟨SingularSimplex.ofMap ⟨fun t => φ ⟨_, sum_complex_mem_ball hp.1 t⟩, hφ.comp
      ((continuous_finsetSum _ fun j _ => ((Complex.continuous_ofReal.comp
        ((continuous_apply j).comp continuous_subtype_val)).smul continuous_const)).subtype_mk _)⟩,
    fun _ _ => by
      change SingularSimplex.toMap (SingularSimplex.ofMap _) _ = _
      rw [SingularSimplex.toMap_ofMap]
      rfl⟩

/-- The points of an affine simplex in the image of the ball. -/
theorem toMap_eq_of_isAffineSimplex {X : Type w} [TopologicalSpace X]
    {φ : Metric.ball (0 : Fin d → ℂ) 1 → X} {p : Fin (2 * d + 1) → (Fin d → ℂ)}
    {s : (TopCat.toSSet.obj (TopCat.of X)) _⦋2 * d⦌}
    (hs : ModuliIntersectionData.IsAffineSimplex φ p s)
    (σ : stdSimplex ℝ (Fin (2 * d + 1)) → Metric.ball (0 : Fin d → ℂ) 1)
    (hσ : ∀ t, (σ t : Fin d → ℂ) = SingularSimplex.affine p t)
    (t : stdSimplex ℝ (Fin (2 * d + 1))) : SingularSimplex.toMap s t = φ (σ t) := by
  have hb : ∑ j, (t.1 j : ℂ) • p j ∈ Metric.ball (0 : Fin d → ℂ) 1 := by
    rw [← affine_eq_sum_complex, ← hσ t]
    exact (σ t).2
  exact (hs t hb).trans (congrArg φ (Subtype.ext
    ((hσ t).trans (affine_eq_sum_complex p t)).symm))

/-- The first vertex of an affine simplex of the ball is joined to the centre. -/
theorem joined_of_isAffineSimplex {X : Type w} [TopologicalSpace X]
    {φ : Metric.ball (0 : Fin d → ℂ) 1 → X} (hφ : Continuous φ)
    {p : Fin (2 * d + 1) → (Fin d → ℂ)}
    (hp : ModuliIntersectionData.IsPositiveSimplexAtZero p)
    {s : (TopCat.toSSet.obj (TopCat.of X)) _⦋2 * d⦌}
    (hs : ModuliIntersectionData.IsAffineSimplex φ p s)
    (θ : ⦋0⦌ ⟶ ⦋2 * d⦌) :
    Joined (TopCat.toSSetObj₀Equiv (X := TopCat.of X)
      ((TopCat.toSSet.obj (TopCat.of X)).map θ.op s))
      (φ ⟨0, Metric.mem_ball_self one_pos⟩) := by
  have hconn : PathConnectedSpace (Metric.ball (0 : Fin d → ℂ) 1) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_ball _ _).isPathConnected ⟨0, Metric.mem_ball_self one_pos⟩)
  obtain ⟨t, ht⟩ : ∃ t, TopCat.toSSetObj₀Equiv (X := TopCat.of X)
      ((TopCat.toSSet.obj (TopCat.of X)).map θ.op s) = SingularSimplex.toMap s t := ⟨_, rfl⟩
  rw [ht, show SingularSimplex.toMap s t = _ from hs t (sum_complex_mem_ball hp.1 t)]
  exact (PathConnectedSpace.joined _ _).map hφ

variable {X : Type} [TopologicalSpace X]

/-- **A positive simplex represents the orientation of the ball at `0`.** -/
theorem exists_ballSimplex {φ : Metric.ball (0 : Fin d → ℂ) 1 → X} (hφ : IsOpenEmbedding φ)
    {p : Fin (2 * d + 1) → (Fin d → ℂ)}
    (hp : ModuliIntersectionData.IsPositiveSimplexAtZero p) :
    ∃ σ : C(stdSimplex ℝ (Fin (2 * d + 1)), (ballChart φ hφ).source),
      (∀ t, (σ t : Fin d → ℂ) = SingularSimplex.affine p t) ∧
      (ballChart φ hφ).orientation (Finsupp.single (SingularSimplex.ofMap σ) 1)
        ⟨0, (ballChart φ hφ).zero_mem⟩ := by
  obtain ⟨hpb, ⟨w, hw, hw1, hw0⟩, hdet⟩ := hp
  let e := ballChart φ hφ
  have hmem : ∀ t : stdSimplex ℝ (Fin (2 * d + 1)), SingularSimplex.affine p t ∈ e.source :=
    fun t => e.convex_source.sum_mem (fun i _ => t.2.1 i) t.2.2 fun i _ => hpb i
  have : Nonempty e.source := ⟨⟨0, e.zero_mem⟩⟩
  let E := e.isOpenEmbedding_coord.toOpenPartialHomeomorph
  let a : Fin (2 * d + 1) → EuclideanSpace ℝ (Fin (2 * d)) := fun j => realCoord d (p j)
  have haff : ∀ t, SingularSimplex.affine a t = e.coord ⟨_, hmem t⟩ := fun t => by
    change _ = realCoord d (SingularSimplex.affine p t)
    simp only [SingularSimplex.affine_apply, map_sum, map_smul]
    rfl
  have ha : ∀ t, SingularSimplex.affine a t ∈ E.target := fun t => by
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target, haff]
    exact mem_range_self _
  let F : Fin (2 * d) → EuclideanSpace ℝ (Fin (2 * d)) := fun i => a i.succ - a 0
  have hF : 0 < (EuclideanSpace.basisFun (Fin (2 * d)) ℝ).toBasis.det F := by
    rw [Basis.det_apply, ← Matrix.det_transpose]
    convert hdet using 2
    ext i c
    simp only [Matrix.transpose_apply, Basis.toMatrix_apply, Matrix.of_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, F, a,
      PiLp.sub_apply, realCoord_apply]
    split_ifs <;> simp
  obtain ⟨hli, hspan⟩ := (Basis.is_basis_iff_det (EuclideanSpace.basisFun _ ℝ).toBasis).2
    (isUnit_iff_ne_zero.2 hF.ne')
  refine ⟨⟨fun t => ⟨_, hmem t⟩, (SingularSimplex.affine p).continuous.subtype_mk _⟩, fun _ => rfl,
    E, a, ha, ⟨w, fun j => (hw j).le, hw1⟩, Basis.mk hli hspan.ge, ?_, fun _ _ => rfl, hw, ?_,
    fun i => Basis.mk_apply hli _ i, by rwa [Basis.coe_mk], ?_⟩
  · rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]
    exact mem_univ _
  · rw [haff]
    exact congrArg e.coord (Subtype.ext ((affine_eq_sum_complex p _).trans hw0))
  · refine (congrArg (fun s => Finsupp.single s (1 : ℤ)) ?_) ▸ HomologousRel.refl _ _
    refine congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t => ?_)
    change _ = E.symm (SingularSimplex.affine a t)
    rw [haff]
    exact (e.isOpenEmbedding_coord.toOpenPartialHomeomorph_left_inv).symm

end StableMappingClass.Moduli
