/-
Tests for Sol geometry.
-/
import Canon.Manifold3.SolGeometry
import Canon.Lemmas.Manifold3.MappingTorus.Basic
import Canon.Lemmas.Covering.ProdMap
import Canon.Lemmas.Manifold3.SolGrowth
import Canon.Lemmas.Manifold3.SphereQuotient
import Canon.Lemmas.TorusBundle.SolGeometry
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Homotopy.Lifting

/-!
# Tests for Sol geometry

* The metric: its values, invariance under left translations of the group Sol, the point
  reflection and the exchange of `x` and `y`; translations along `t` alone and the contraction
  of `x` alone are no isometries.
* Examples: Sol, `T² × ℝ` and hyperbolic torus bundles.  Non-examples: the three-torus, which is
  a quotient of Euclidean space, also as the torus bundle of the identity; simply connected
  compact spaces, the 3-sphere for one; two copies of Sol; and the projection
  `(x, y, t) ↦ (x, y, exp (i t))`.
* The spaces with Sol geometry are invariant under homeomorphisms.
-/

namespace Manifold3.SolGeometrySanity

open Real
open scoped ContDiff

noncomputable section

/-- The left translation by `q` in the group Sol. -/
def translation (q p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (q.1 + exp q.2.2 * p.1, q.2.1 + exp (-q.2.2) * p.2.1, q.2.2 + p.2.2)

/-- The linear part of a left translation. -/
def stretch (c : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (exp c • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((exp (-c) • ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

/-- A left translation is affine. -/
theorem translation_eq (q : ℝ × ℝ × ℝ) : translation q = fun p => q + stretch q.2.2 p := by
  funext p
  simp [translation, stretch, Prod.ext_iff]

/-- The derivative of a left translation. -/
theorem hasFDerivAt_translation (q p : ℝ × ℝ × ℝ) :
    HasFDerivAt (translation q) (stretch q.2.2) p := by
  rw [translation_eq]
  exact (stretch q.2.2).hasFDerivAt.const_add q

/-- Property. Left translations of the group Sol are isometries. -/
theorem isSolIsometry_translation (q : ℝ × ℝ × ℝ) : IsSolIsometry (translation q) := by
  refine ⟨?_, ⟨fun a b h => ?_, fun b => ?_⟩, fun p v => ?_⟩
  · rw [translation_eq]
    exact contDiff_const.add (stretch q.2.2).contDiff
  · simp only [translation, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact Prod.ext (mul_left_cancel₀ (exp_pos _).ne' (add_left_cancel h1))
      (Prod.ext (mul_left_cancel₀ (exp_pos _).ne' (add_left_cancel h2)) (add_left_cancel h3))
  · refine ⟨(exp (-q.2.2) * (b.1 - q.1), exp q.2.2 * (b.2.1 - q.2.1), b.2.2 - q.2.2), ?_⟩
    simp only [translation, ← mul_assoc, ← exp_add, add_neg_cancel, neg_add_cancel, exp_zero,
      one_mul, add_sub_cancel]
  · rw [(hasFDerivAt_translation q p).fderiv]
    simp only [solNormSq, translation, stretch, ContinuousLinearMap.prod_apply,
      smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_snd', mul_pow,
      ← exp_nat_mul, ← mul_assoc, ← exp_add]
    congr 3 <;> ring_nf

/-- Value. At the origin the metric is the Euclidean one. -/
theorem solNormSq_origin (a b c : ℝ) : solNormSq (0, 0, 0) (a, b, c) = a ^ 2 + b ^ 2 + c ^ 2 := by
  simp [solNormSq]

/-- Value. At height `t` the unit vector along `x` has squared length `e^{-2t}`, that along `y`
has `e^{2t}`. -/
theorem solNormSq_axes (t : ℝ) :
    solNormSq (0, 0, t) (1, 0, 0) = exp (-2 * t) ∧
      solNormSq (0, 0, t) (0, 1, 0) = exp (2 * t) := by
  simp [solNormSq]

/-- Property. The point reflection of the plane is an isometry. -/
theorem isSolIsometry_pointReflection : IsSolIsometry fun p => (-p.1, -p.2.1, p.2.2) := by
  refine ⟨by fun_prop, Function.Involutive.bijective fun p => by simp, fun p v => ?_⟩
  have h : HasFDerivAt (fun p : ℝ × ℝ × ℝ => (-p.1, -p.2.1, p.2.2))
      ((-ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((-(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p := by
    refine ContinuousLinearMap.hasFDerivAt (((-ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((-(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
    simp
  rw [h.fderiv]
  simp [solNormSq]

/-- Property. Exchanging `x` and `y` and reversing `t` is an isometry. -/
theorem isSolIsometry_exchange : IsSolIsometry fun p => (p.2.1, p.1, -p.2.2) := by
  refine ⟨by fun_prop, Function.Involutive.bijective fun p => by simp, fun p v => ?_⟩
  have h : HasFDerivAt (fun p : ℝ × ℝ × ℝ => (p.2.1, p.1, -p.2.2))
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          (-(ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p := by
    refine ContinuousLinearMap.hasFDerivAt ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          (-(ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
    simp
  rw [h.fderiv]
  simp [solNormSq, mul_neg]
  ring

/-- Non-example. A translation along `t` alone is no isometry: the metric is not Euclidean. -/
theorem not_isSolIsometry_lift {c : ℝ} (hc : c ≠ 0) :
    ¬ IsSolIsometry fun p => (p.1, p.2.1, p.2.2 + c) := by
  rintro ⟨-, -, h⟩
  have hd : HasFDerivAt (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2 + c))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) (0, 0, 0) := by
    have he : (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2 + c)) = fun p => id p + (0, 0, c) := by
      funext p; simp [Prod.ext_iff]
    rw [he]
    exact (hasFDerivAt_id _).add_const _
  have := h (0, 0, 0) (1, 0, 0)
  rw [hd.fderiv] at this
  simp [solNormSq] at this
  exact hc this

/-- The linear map that divides `x` by three. -/
def squeeze : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  ((3 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ (ℝ × ℝ))

/-- Non-example. The map that divides `x` by three and keeps `y` and `t` shortens some vectors,
so it is no isometry. -/
theorem not_isSolIsometry_squeeze : ¬ IsSolIsometry squeeze := fun h => by
  have h₁ := h.2.2 (0, 0, 0) (3, 0, 0)
  rw [squeeze.fderiv] at h₁
  norm_num [solNormSq, squeeze] at h₁

/-- Example. Sol itself carries Sol geometry. -/
theorem hasSolGeometry_self : HasSolGeometry (ℝ × ℝ × ℝ) :=
  ⟨id, IsCoveringMap.id, Function.surjective_id, fun a b h => by
    obtain rfl : a = b := h
    refine ⟨id, ⟨contDiff_id, Function.bijective_id, fun p v => ?_⟩, rfl, rfl⟩
    simp⟩

/-- The projection of Sol onto `T² × ℝ` by the lattice of horizontal translations. -/
def torusProjection : ℝ × ℝ × ℝ → Circle × Circle × ℝ :=
  Prod.map Circle.exp (Prod.map Circle.exp id)

/-- Example. The quotient `T² × ℝ` of Sol by horizontal translations carries Sol geometry. -/
theorem hasSolGeometry_torus_prod_line : HasSolGeometry (Circle × Circle × ℝ) := by
  refine ⟨torusProjection,
    Circle.isCoveringMap_exp.prodMap (Circle.isCoveringMap_exp.prodMap IsCoveringMap.id),
    Circle.exp_surjective.prodMap (Circle.exp_surjective.prodMap Function.surjective_id),
    fun a b h => ?_⟩
  simp only [torusProjection, Prod.map, id_eq, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1.symm
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h2.symm
  refine ⟨translation (m * (2 * π), k * (2 * π), 0), isSolIsometry_translation _,
    funext fun p => ?_, ?_⟩
  · simp [torusProjection, translation, Prod.map, Circle.exp_add]
  · simp [translation, h3, Prod.ext_iff]
    constructor <;> linarith

/-- Non-example. A simply connected compact space carries no Sol geometry. -/
theorem not_hasSolGeometry_of_simplyConnected (X : Type*) [TopologicalSpace X]
    [SimplyConnectedSpace X] [CompactSpace X] : ¬ HasSolGeometry X := by
  rintro ⟨p, hc, hs, -⟩
  have : LocallyPathConnectedSpace X := (hc.isQuotientMap hs).locallyPathConnectedSpace
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hc.existsUnique_continuousMap_lifts (ContinuousMap.id X) (p 0)
    (0 : ℝ × ℝ × ℝ) rfl
  have hp : (p ∘ F) = id := hF
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, F x₀ = F (p 0) := ⟨_, rfl⟩
  have hFp : (F : X → ℝ × ℝ × ℝ) ∘ p = id := by
    refine hc.eq_of_comp_eq (F.continuous.comp hc.continuous) continuous_id ?_ (F (p 0)) ?_
    · rw [← Function.comp_assoc, hp]
      rfl
    · exact congrArg F (congrFun hp (p 0))
  have : CompactSpace (ℝ × ℝ × ℝ) := by
    refine ⟨?_⟩
    rw [← Set.range_id, ← hFp, Set.range_comp, hs.range_eq]
    exact isCompact_univ.image F.continuous
  exact noncompact_univ (ℝ × ℝ × ℝ) isCompact_univ

/-- The matrix with rows `(2, 1)` and `(1, 1)`, of trace `3`. -/
def catMap : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![2, 1; 1, 1], by norm_num [Matrix.det_fin_two_of]⟩

/-- Example. The torus bundle of `(2 1; 1 1)`, a compact manifold, carries Sol geometry. -/
theorem hasSolGeometry_catMap : HasSolGeometry (TorusBundle catMap) :=
  hasSolGeometry_torusBundle (by simp [catMap, Matrix.trace_fin_two])

/-- Non-example. The 3-sphere carries no Sol geometry. -/
theorem not_hasSolGeometry_sphere :
    ¬ HasSolGeometry (Metric.sphere (0 : Quaternion ℝ) 1) :=
  have := Quaternion.simplyConnectedSpace_sphere
  not_hasSolGeometry_of_simplyConnected _

/-- Non-example. Two copies of Sol carry no Sol geometry: a continuous image of Sol stays in
one of them. -/
theorem not_hasSolGeometry_double : ¬ HasSolGeometry ((ℝ × ℝ × ℝ) × Bool) := fun ⟨p, hp⟩ => by
  have hconst : ∀ a b, (p a).2 = (p b).2 := fun a b =>
    PreconnectedSpace.constant inferInstance (continuous_snd.comp hp.1.continuous)
  obtain ⟨a, ha⟩ := hp.2.1 (0, true)
  obtain ⟨b, hb⟩ := hp.2.1 (0, false)
  simpa [ha, hb] using hconst a b

/-- The projection by translations along `t`. -/
def verticalProjection : ℝ × ℝ × ℝ → ℝ × ℝ × Circle :=
  Prod.map id (Prod.map id Circle.exp)

/-- Non-example. The projection by translations along `t` is no projection of Sol: its deck
transformations do not keep the metric. -/
theorem not_isSolProjection_vertical : ¬ IsSolProjection verticalProjection := by
  rintro ⟨hc, -, h⟩
  obtain ⟨φ, hφ, hp, hφ0⟩ := h (0, 0, 0) (0, 0, 2 * π) (by simp [verticalProjection, Prod.map])
  have he : φ = fun p => (p.1, p.2.1, p.2.2 + 2 * π) := by
    refine hc.eq_of_comp_eq hφ.1.continuous (by fun_prop) ?_ (0, 0, 0) (by simp [hφ0])
    rw [hp]
    funext p
    simp [verticalProjection, Prod.map, Circle.exp_add]
  exact not_isSolIsometry_lift (by positivity) (he ▸ hφ)

/-- Non-example. The three-torus, a quotient of Euclidean space by translations, carries no Sol
geometry: Sol is not flat. -/
theorem threeTorus_not_hasSolGeometry : ¬ HasSolGeometry (Circle × Circle × Circle) :=
  not_hasSolGeometry_threeTorus

/-- Property. Carrying Sol geometry is invariant under homeomorphisms. -/
theorem hasSolGeometry_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : HasSolGeometry X) : HasSolGeometry Y := by
  obtain ⟨p, hc, hs, hd⟩ := h
  refine ⟨e ∘ p, hc.homeomorph_comp e, e.surjective.comp hs, fun a b hab => ?_⟩
  obtain ⟨φ, hφ, hp, hab'⟩ := hd a b (e.injective hab)
  exact ⟨φ, hφ, by rw [Function.comp_assoc, hp], hab'⟩

/-- Non-example. The torus bundle of the identity, of trace `2`, carries no Sol geometry: only
hyperbolic monodromies give Sol. -/
theorem not_hasSolGeometry_torusBundle_one :
    ¬ HasSolGeometry (TorusBundle (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ)) := fun h => by
  have e : (torusAutomorphism (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ)⁻¹).toHomeomorph =
      Homeomorph.refl (Circle × Circle) := by
    ext1 x
    change Torus.linMap _ _ _ _ x = x
    simpa using congrFun Torus.linMap_one x
  refine not_hasSolGeometry_threeTorus (hasSolGeometry_of_homeomorph ?_ h)
  have hP := MappingTorusB.isPresentation_prod_circle (Circle × Circle)
  rw [← e] at hP
  exact ((MappingTorusB.isPresentation_mk _).homeomorph hP).trans
    (Homeomorph.prodAssoc Circle Circle Circle)

end

end Manifold3.SolGeometrySanity
