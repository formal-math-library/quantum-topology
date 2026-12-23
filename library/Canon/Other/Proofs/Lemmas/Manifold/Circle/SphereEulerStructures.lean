import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FlatUnknotField
import Canon.Other.Proofs.Lemmas.Topology.SphereDegree
import Canon.Other.Proofs.Manifold.SmoothNonsingularField
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Euler structures of the product of the circle and the two-sphere

Pulled back to a sphere about the origin a nonsingular field is a map to non-zero vectors, whose
homotopy class depends only on the Euler structure. The field along the circles and its opposite
give the inclusion and the antipodal map, so their structures differ.
-/

noncomputable section

open Set Filter Metric Function Real Bundle
open scoped Manifold ContDiff Topology unitInterval

namespace Canon.CircleSurgery

instance connectedSpace_circleTimesSphere : ConnectedSpace CircleTimesSphere := by
  have : ConnectedSpace Circle := PathConnectedSpace.connectedSpace (X := Circle)
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  exact inferInstanceAs (ConnectedSpace (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

/-- The differential of the quotient map, as a linear equivalence. -/
def projEquiv (x : puncturedSpace) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) (dilationProj x) :=
  LinearEquiv.ofBijective (differential (𝓡 3) (𝓡 3) dilationProj x).toLinearMap
    (bijective_differential (isLocalDiffeomorph_dilationProj x) (by simp))

/-- A continuous family of tangent vectors at points with a continuous lift pulls back to a
continuous family of vectors. -/
lemma continuous_pullback {A : Type*} [TopologicalSpace A] {P : A → puncturedSpace}
    (hP : Continuous P) (G : ∀ a, TangentSpace (𝓡 3) (dilationProj (P a)))
    (hG : Continuous fun a => (⟨dilationProj (P a), G a⟩ : TangentBundle (𝓡 3) CircleTimesSphere)) :
    Continuous fun a => (projEquiv (P a)).symm (G a) := by
  refine continuous_iff_continuousAt.2 fun a₀ => ?_
  obtain ⟨Φ, hmem, hΦ⟩ := isLocalDiffeomorph_dilationProj (P a₀)
  have hsymm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ.symm Φ.target := Φ.contMDiffOn_invFun
  have hc : ContinuousAt (fun a => tangentMapWithin (𝓡 3) (𝓡 3) Φ.symm Φ.target
      (⟨dilationProj (P a), G a⟩ : TangentBundle (𝓡 3) CircleTimesSphere)) a₀ := by
    refine ((hsymm.continuousOn_tangentMapWithin (by simp)
      Φ.open_target.uniqueMDiffOn).continuousAt ?_).comp hG.continuousAt
    refine (Φ.open_target.preimage (FiberBundle.continuous_proj _ _)).mem_nhds ?_
    show dilationProj (P a₀) ∈ Φ.target
    exact hΦ hmem ▸ Φ.map_source hmem
  have hv : ∀ {f : A → TangentBundle (𝓡 3) puncturedSpace}, ContinuousAt f a₀ →
      ContinuousAt (fun a => ((f a).2 : EuclideanSpace ℝ (Fin 3))) a₀ := fun {f} hf => by
    obtain ⟨hp, hs⟩ := (FiberBundle.continuousAt_totalSpace _ f).1 hf
    refine hs.congr (Eventually.of_forall fun a => ?_)
    exact (tangentBundleCore (𝓡 3) puncturedSpace).coordChange_self
      (achart (EuclideanSpace ℝ (Fin 3)) (f a).proj) (f a).proj (mem_achart_source _ _) (f a).2
  refine (hv hc).congr ?_
  filter_upwards [hP.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hmem)] with a ha
  have hat : dilationProj (P a) ∈ Φ.target := hΦ ha ▸ Φ.map_source ha
  show mfderivWithin (𝓡 3) (𝓡 3) Φ.symm Φ.target (dilationProj (P a)) (G a) = _
  rw [mfderivWithin_of_isOpen Φ.open_target hat]
  obtain ⟨v, hv'⟩ := (projEquiv (P a)).surjective (G a)
  rw [← hv', LinearEquiv.symm_apply_apply]
  have hd1 : MDifferentiableAt (𝓡 3) (𝓡 3) Φ.symm (dilationProj (P a)) :=
    ((hsymm _ hat).contMDiffAt (Φ.open_target.mem_nhds hat)).mdifferentiableAt (by simp)
  have hid : (Φ.symm ∘ dilationProj) =ᶠ[𝓝 (P a)] id := by
    filter_upwards [Φ.open_source.mem_nhds ha] with x hx
    show Φ.symm (dilationProj x) = x
    rw [hΦ hx]
    exact Φ.left_inv hx
  have h := mfderiv_comp (P a) hd1
    (isLocalDiffeomorph_dilationProj.contMDiff.mdifferentiable (by simp) (P a))
  rw [hid.mfderiv_eq, mfderiv_id] at h
  exact (DFunLike.congr_fun h v).symm

/-- The map of a sphere about the origin given by pulling back a field. -/
def pulledSphere (u : NonsingularVectorField 3 CircleTimesSphere) (r : ℝ) (hr : 0 < r) :
    C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, {v : EuclideanSpace ℝ (Fin 3) // v ≠ 0}) where
  toFun q :=
    let x : puncturedSpace := ⟨r • (q : EuclideanSpace ℝ (Fin 3)),
      smul_ne_zero hr.ne' (ne_of_mem_sphere q.2 one_ne_zero)⟩
    ⟨(projEquiv x).symm (u (dilationProj x)),
      fun h => u.ne_zero _ ((projEquiv x).symm.injective (h.trans (map_zero _).symm))⟩
  continuous_toFun :=
    have hP : Continuous fun q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        (⟨r • (q : EuclideanSpace ℝ (Fin 3)),
          smul_ne_zero hr.ne' (ne_of_mem_sphere q.2 one_ne_zero)⟩ : puncturedSpace) :=
      (continuous_subtype_val.const_smul r).subtype_mk _
    (continuous_pullback hP _ (u.continuous_toFun.comp
      (isLocalHomeomorph_dilationProj.continuous.comp hP))).subtype_mk _

/-- The class of the pulled-back map does not depend on the sphere. -/
lemma pulledSphere_homotopic (u : NonsingularVectorField 3 CircleTimesSphere) (r : ℝ)
    (hr : 0 < r) : (pulledSphere u 1 one_pos).Homotopic (pulledSphere u r hr) := by
  have hpos : ∀ t : I, 0 < (1 - (t : ℝ)) * 1 + t * r := fun t => by
    rcases t.2.1.eq_or_lt with h | h
    · simp [← h]
    · nlinarith [t.2.2, mul_pos h hr]
  let P : I × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → puncturedSpace := fun p =>
    ⟨((1 - (p.1 : ℝ)) * 1 + p.1 * r) • (p.2 : EuclideanSpace ℝ (Fin 3)),
      smul_ne_zero (hpos p.1).ne' (ne_of_mem_sphere p.2.2 one_ne_zero)⟩
  have hP : Continuous P := Continuous.subtype_mk (by fun_prop) _
  refine ⟨{
    toFun := fun p => ⟨(projEquiv (P p)).symm (u (dilationProj (P p))),
      fun h => u.ne_zero _ ((projEquiv (P p)).symm.injective (h.trans (map_zero _).symm))⟩
    continuous_toFun := (continuous_pullback hP _ (u.continuous_toFun.comp
      (isLocalHomeomorph_dilationProj.continuous.comp hP))).subtype_mk _
    map_zero_left := fun q => ?_
    map_one_left := fun q => ?_ }⟩ <;>
  · exact Subtype.ext (congrArg
      (fun x : puncturedSpace => (projEquiv x).symm (u (dilationProj x)))
      (Subtype.ext (by simp [P])))

/-- Homologous fields pull back to homotopic maps. -/
lemma pulledSphere_of_isHomologous {u v : NonsingularVectorField 3 CircleTimesSphere}
    (h : u.IsHomologous v) :
    (pulledSphere u 1 one_pos).Homotopic (pulledSphere v 1 one_pos) := by
  obtain ⟨p, H, hc, hne, h0, h1⟩ := h
  obtain ⟨r, hr, hp⟩ : ∃ r : ℝ, 0 < r ∧ Circle.exp (log r) ≠ p.1 := by
    by_contra! h
    exact Circle.exp_pi_ne_one ((log_exp π ▸ h _ (exp_pos π)).trans
      ((h 1 one_pos).symm.trans (by simp)))
  let P : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → puncturedSpace := fun q =>
    ⟨r • (q : EuclideanSpace ℝ (Fin 3)), smul_ne_zero hr.ne' (ne_of_mem_sphere q.2 one_ne_zero)⟩
  have hP : Continuous P := (continuous_subtype_val.const_smul r).subtype_mk _
  have hmem : ∀ q, dilationProj (P q) ∈ ({p}ᶜ : Set CircleTimesSphere) := fun q e => hp (by
    rw [← congrArg Prod.fst (show dilationProj (P q) = p from e)]
    simp [dilationProj, CircleProdSphere.quotientMap, P, norm_smul, abs_of_pos hr])
  refine (pulledSphere_homotopic u r hr).trans <|
    .trans ?_ (pulledSphere_homotopic v r hr).symm
  refine ⟨{
    toFun := fun a => ⟨(projEquiv (P a.2)).symm (H a.1 ⟨_, hmem a.2⟩),
      fun h => hne a.1 ⟨_, hmem a.2⟩ ((projEquiv (P a.2)).symm.injective
        (h.trans (map_zero _).symm))⟩
    continuous_toFun := (continuous_pullback (hP.comp continuous_snd) _ (hc.comp
      (continuous_fst.prodMk (((isLocalHomeomorph_dilationProj.continuous.comp hP).comp
        continuous_snd).subtype_mk fun a => hmem a.2)))).subtype_mk _
    map_zero_left := fun q => Subtype.ext (congrArg (projEquiv (P q)).symm (h0 ⟨_, hmem q⟩))
    map_one_left := fun q => Subtype.ext (congrArg (projEquiv (P q)).symm (h1 ⟨_, hmem q⟩)) }⟩

/-- A field descended from a dilation invariant one pulls back to it. -/
lemma pulledSphere_descendedField {X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hX : IsDilationInvariant X) (u : NonsingularVectorField 3 CircleTimesSphere)
    (hu : ∀ z, u z = descendedField X z) (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (pulledSphere u 1 one_pos q : EuclideanSpace ℝ (Fin 3)) = X q := by
  simp only [pulledSphere, ContinuousMap.coe_mk, hu, LinearEquiv.symm_apply_eq]
  refine (descendedField_dilationProj hX _).trans ?_
  exact congrArg (projEquiv _) (congrArg X (one_smul ℝ _))

/-- The inclusion of the unit sphere in the vectors other than zero. -/
def sphereInclusion :
    C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, {v : EuclideanSpace ℝ (Fin 3) // v ≠ 0}) :=
  ⟨fun q => ⟨q, ne_of_mem_sphere q.2 one_ne_zero⟩, continuous_subtype_val.subtype_mk _⟩

/-- The field against the circles pulls back to a map homotopic to the inclusion. -/
lemma pulledSphere_neg_flatField :
    (pulledSphere (-flatField) 1 one_pos).Homotopic sphereInclusion := by
  refine (homotopic_smul_of_pos sphereInclusion _ (fun _ => 2 * π) (fun _ => two_pi_pos)
    fun q => ?_).symm
  rw [pulledSphere_descendedField (X := fun x => (2 * π) • x)
    (fun c x _ => smul_comm _ _ _) _ (fun z => ?_) q]
  · rfl
  · show -descendedField radialVec z = descendedField (fun x => (2 * π) • x) z
    simp only [descendedField, radialVec, neg_smul, map_neg]
    exact neg_neg _

/-- The field along the circles pulls back to a map not homotopic to the inclusion. -/
lemma not_pulledSphere_flatField :
    ¬ (pulledSphere flatField 1 one_pos).Homotopic sphereInclusion := by
  intro h
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (-(2 * π)) • ContinuousLinearMap.id ℝ _
  have hdet := (homotopic_iff_det_pos L (pulledSphere flatField 1 one_pos) sphereInclusion
    (fun q => by
      rw [pulledSphere_descendedField isDilationInvariant_radialVec flatField (fun _ => rfl)]
      simp [L, radialVec]) fun _ => rfl).1 h
  have hc : (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      (-(2 * π)) • LinearMap.id := by
    ext v
    simp [L]
  rw [ContinuousLinearMap.det, hc, LinearMap.det_smul, LinearMap.det_id, mul_one,
    finrank_euclideanSpace_fin] at hdet
  have h8 : 0 < π ^ 3 := by positivity
  linarith [show (-(2 * π)) ^ 3 = -(8 * π ^ 3) by ring]

/-- Whether a field pulls back to a map homotopic to the inclusion depends only on its homology
class. -/
lemma homotopic_sphereInclusion_congr {u v : NonsingularVectorField 3 CircleTimesSphere}
    (h : u.IsHomologous v) :
    (pulledSphere u 1 one_pos).Homotopic sphereInclusion =
      (pulledSphere v 1 one_pos).Homotopic sphereInclusion :=
  propext ⟨(pulledSphere_of_isHomologous h).symm.trans, (pulledSphere_of_isHomologous h).trans⟩

/-- The structures of the field along the circles and of its opposite differ. -/
theorem mk_flatField_ne_opposite :
    SmoothEulerStructure.mk flatField ≠ (SmoothEulerStructure.mk flatField).opposite := fun e => by
  have key := congrArg (Quot.lift (fun u => (pulledSphere u 1 one_pos).Homotopic sphereInclusion)
    fun _ _ h => homotopic_sphereInclusion_congr h) e
  exact not_pulledSphere_flatField (Eq.mpr key pulledSphere_neg_flatField)

/-- The field along the circles, as a smooth field. -/
def smoothFlatField : SmoothNonsingularField 3 CircleTimesSphere where
  toNonsingularVectorField := flatField
  contMDiff_toFun := fun z => by
    obtain ⟨x, rfl⟩ := surjective_dilationProj z
    obtain ⟨Φ, hmem, hΦ⟩ := isLocalDiffeomorph_dilationProj x
    have hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y : puncturedSpace =>
        (⟨y, radialVec y⟩ : TangentBundle (𝓡 3) puncturedSpace) := fun y => by
      refine (Bundle.contMDiffAt_section _).2 ?_
      refine (((contDiff_id.const_smul (-(2 * π))).contMDiff.comp contMDiff_subtype_val)
        y).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      exact (tangentBundleCore (𝓡 3) puncturedSpace).coordChange_self
        (achart (EuclideanSpace ℝ (Fin 3)) w) w (mem_achart_source _ w) (radialVec w)
    have hz : dilationProj x ∈ Φ.target := hΦ hmem ▸ Φ.map_source hmem
    refine (((isLocalDiffeomorph_dilationProj.contMDiff.contMDiff_tangentMap (m := ∞)
      (by simp)).comp
      hX).contMDiffAt.comp _ (Φ.contMDiffOn_invFun.contMDiffAt
        (Φ.open_target.mem_nhds hz))).congr_of_eventuallyEq ?_
    filter_upwards [Φ.open_target.mem_nhds hz] with y hy
    have hy' : dilationProj (Φ.symm y) = y := (hΦ (Φ.map_target hy)).trans (Φ.right_inv hy)
    refine Eq.trans ?_ (show (⟨dilationProj (Φ.symm y),
      descendedField radialVec (dilationProj (Φ.symm y))⟩ :
        TangentBundle (𝓡 3) CircleTimesSphere) = _ from congrArg
        (fun v : EuclideanSpace ℝ (Fin 3) =>
          (⟨dilationProj (Φ.symm y), v⟩ : TangentBundle (𝓡 3) CircleTimesSphere))
        (descendedField_dilationProj isDilationInvariant_radialVec (Φ.symm y)))
    rw [hy']
    rfl

end Canon.CircleSurgery

end
