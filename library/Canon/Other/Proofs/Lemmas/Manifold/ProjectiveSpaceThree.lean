import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Manifold.ClosedBall
import Canon.Other.Proofs.Lemmas.Manifold.CoveringFirstHomology
import Canon.Other.Proofs.Lemmas.Manifold.Descent
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity
import Canon.Other.Proofs.Manifold.SphereOrientation
import Mathlib.Analysis.Normed.Module.Ball.Action

/-!
# Projective 3-space

The quotient of the 3-sphere by the two scalars of norm one is a closed orientable 3-manifold
whose first homology group has two elements.
-/

noncomputable section

open Metric Set Function Topology Filter Module
open scoped Manifold ContDiff

namespace Canon.ProjectiveSpaceThree

/-- The two real scalars of norm one. -/
abbrev Sign : Type := sphere (0 : ℝ) 1

/-- Projective 3-space, as the orbit space of the 3-sphere under `±1`. -/
def Space : Type := Quotient (MulAction.orbitRel Sign SphereThree)

instance : TopologicalSpace Space :=
  inferInstanceAs (TopologicalSpace (Quotient (MulAction.orbitRel Sign SphereThree)))

instance : CompactSpace Space :=
  inferInstanceAs (CompactSpace (Quotient (MulAction.orbitRel Sign SphereThree)))

/-- The projection of the 3-sphere. -/
def proj : SphereThree → Space := Quotient.mk _

instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

theorem eq_one_or_eq_neg_one (g : Sign) : g = 1 ∨ g = -1 := by
  have h : |(g : ℝ)| = 1 := mem_sphere_zero_iff_norm.1 g.2
  rcases (abs_eq zero_le_one).1 h with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

instance : Finite Sign :=
  Finite.of_surjective (fun b : Bool => cond b 1 (-1)) fun g =>
    (eq_one_or_eq_neg_one g).elim (fun h => ⟨true, h.symm⟩) fun h => ⟨false, h.symm⟩

theorem neg_one_smul' (x : SphereThree) : (-1 : Sign) • x = -x :=
  Subtype.ext (neg_one_smul ℝ (x : EuclideanSpace ℝ (Fin 4)))

instance : IsCancelSMul Sign SphereThree := isCancelSMul_iff_eq_one_of_smul_eq.2 fun (g : Sign)
    (x : SphereThree) h => by
  rcases eq_one_or_eq_neg_one g with rfl | rfl
  · rfl
  · refine absurd ?_ (ne_neg_of_mem_sphere ℝ one_ne_zero x)
    exact (h.symm.trans (neg_one_smul' x))

theorem isQuotientCoveringMap_proj : IsQuotientCoveringMap proj Sign :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

theorem proj_eq_iff {u v : SphereThree} : proj u = proj v ↔ u = v ∨ u = -v := by
  rw [isQuotientCoveringMap_proj.apply_eq_iff_mem_orbit]
  constructor
  · rintro ⟨g, rfl⟩
    rcases eq_one_or_eq_neg_one g with rfl | rfl
    · exact Or.inl (one_smul _ v)
    · exact Or.inr (neg_one_smul' v)
  · rintro (rfl | rfl)
    · exact MulAction.mem_orbit_self _
    · exact ⟨-1, neg_one_smul' v⟩

theorem proj_neg (u : SphereThree) : proj (-u) = proj u := proj_eq_iff.2 (Or.inr rfl)

theorem isLocalHomeomorph_proj : IsLocalHomeomorph proj :=
  isQuotientCoveringMap_proj.isCoveringMap.isLocalHomeomorph

theorem surjective_proj : Surjective proj := isQuotientCoveringMap_proj.surjective

instance : T2Space Space :=
  t2Space_of_properlyDiscontinuousSMul_of_t2Space (Γ := Sign) (T := SphereThree)

instance : SecondCountableTopology Space :=
  ContinuousConstSMul.secondCountableTopology (Γ := Sign) (T := SphereThree)

theorem contMDiff_neg' : ContMDiff (𝓡 3) (𝓡 3) ω fun u : SphereThree => -u :=
  contMDiff_neg_sphere

/-- The antipodal map of the 3-sphere preserves the orientation. -/
theorem preservesOrientation_antipode (x : UnitSphere 3) :
    PreservesOrientation
      (differential (𝓡 3) (𝓡 3) (fun y : UnitSphere 3 => -y) x).toLinearMap
      (sphereTangentOrientation x) (sphereTangentOrientation (-x)) := by
  set D := (differential (𝓡 3) (𝓡 3) (fun y : UnitSphere 3 => -y) x).toLinearMap
  have hι : ContMDiff (𝓡 3) (𝓡 (3 + 1)) 1
      (Subtype.val : UnitSphere 3 → EuclideanSpace ℝ (Fin (3 + 1))) := contMDiff_coe_sphere
  have hneg : ContMDiff (𝓡 3) (𝓡 3) 1 (fun y : UnitSphere 3 => -y) := contMDiff_neg_sphere
  have hA : (sphereNormalMap (-x)).toLinearMap ∘ₗ LinearMap.id.prodMap D =
      -(sphereNormalMap x).toLinearMap := by
    refine LinearMap.ext fun ⟨t, v⟩ => ?_
    have h := DFunLike.congr_fun (mfderiv_comp x ((hι (-x)).mdifferentiableAt one_ne_zero)
      ((hneg x).mdifferentiableAt one_ne_zero)) v
    have h' : differential (𝓡 3) (𝓡 (3 + 1))
        (fun y : UnitSphere 3 => -(y : EuclideanSpace ℝ (Fin (3 + 1)))) x =
        -differential (𝓡 3) (𝓡 (3 + 1))
          (Subtype.val : UnitSphere 3 → EuclideanSpace ℝ (Fin (3 + 1))) x :=
      (((hι x).mdifferentiableAt one_ne_zero).hasMFDerivAt.neg).mfderiv
    have hv := h.symm.trans (DFunLike.congr_fun h' v)
    show t • ((-x : UnitSphere 3) : EuclideanSpace ℝ (Fin (3 + 1))) + _ =
      -(t • (x : EuclideanSpace ℝ (Fin (3 + 1))) + _)
    rw [neg_add, show ((-x : UnitSphere 3) : EuclideanSpace ℝ (Fin (3 + 1))) =
      -(x : EuclideanSpace ℝ (Fin (3 + 1))) from rfl, smul_neg]
    exact congrArg _ hv
  have hd : (0 : ℝ) < LinearMap.det
      ((-1 : ℝ) • LinearMap.id : EuclideanSpace ℝ (Fin (3 + 1)) →ₗ[ℝ] _) := by
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
    norm_num
  have h1 : PreservesOrientation (-(sphereNormalMap x).toLinearMap)
      (prodOrientation realOrientation (sphereTangentOrientation x))
      (euclideanOrientation (3 + 1)) := by
    rw [show -(sphereNormalMap x).toLinearMap =
      ((-1 : ℝ) • LinearMap.id) ∘ₗ (sphereNormalMap x).toLinearMap from
        LinearMap.ext fun p => (neg_one_smul ℝ _).symm]
    exact (preservesOrientation_sphereNormalMap x).comp
      ((preservesOrientation_self_iff_det_pos _ _).2 hd)
  rw [← hA] at h1
  have h2 := (preservesOrientation_sphereNormalMap (-x)).of_comp_left h1
  have hD : Function.Bijective D := by
    have hbij := h2.bijective
    refine ⟨fun a b hab => ?_, fun b => ?_⟩
    · exact (Prod.ext_iff.1 (hbij.1 (a₁ := ((0 : ℝ), a)) (a₂ := ((0 : ℝ), b))
        (Prod.ext rfl hab))).2
    · obtain ⟨p, hp⟩ := hbij.2 ((0 : ℝ), b)
      exact ⟨p.2, (Prod.ext_iff.1 hp).2⟩
  refine (preservesOrientation_or_neg hD _ _).resolve_right fun hn => ?_
  have h3 := (preservesOrientation_id realOrientation).prodMap hn
  rw [prodOrientation_neg_right] at h3
  exact h2.not_neg h3

theorem hasSmoothLifts_proj : HasSmoothLifts (𝓡 3) ω proj := fun u v h => by
  rcases proj_eq_iff.1 h with rfl | rfl
  · exact ⟨id, contMDiffAt_id, rfl, .of_forall fun _ => rfl⟩
  · exact ⟨fun w => -w, contMDiff_neg' _, neg_neg v, .of_forall proj_neg⟩

instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Space :=
  isLocalHomeomorph_proj.chartedSpace surjective_proj

instance : IsManifold (𝓡 3) ω Space :=
  hasSmoothLifts_proj.isManifold isLocalHomeomorph_proj surjective_proj

theorem isLocalDiffeomorph_proj : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ω proj :=
  hasSmoothLifts_proj.isLocalDiffeomorph isLocalHomeomorph_proj surjective_proj

theorem bijective_differential_proj (u : SphereThree) :
    Bijective (differential (𝓡 3) (𝓡 3) proj u) :=
  bijective_differential (isLocalDiffeomorph_proj u) (by simp)

/-- A preimage of a point. -/
def rep : Space → SphereThree := surjInv surjective_proj

theorem proj_rep (z : Space) : proj (rep z) = z := surjInv_eq surjective_proj z

/-- The orientation of the tangent spaces carried down from the sphere. -/
def tangentOrientation (z : Space) :
    Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :=
  pushOrientation (LinearEquiv.ofBijective
    (differential (𝓡 3) (𝓡 3) proj (rep z)).toLinearMap (bijective_differential_proj (rep z)))
    ((ManifoldOrientation.sphere 3).orient (rep z))

theorem preserves_proj (u : SphereThree) :
    PreservesOrientation (differential (𝓡 3) (𝓡 3) proj u).toLinearMap
      ((ManifoldOrientation.sphere 3).orient u) (tangentOrientation (proj u)) := by
  have h0 : PreservesOrientation (differential (𝓡 3) (𝓡 3) proj (rep (proj u))).toLinearMap
      ((ManifoldOrientation.sphere 3).orient (rep (proj u))) (tangentOrientation (proj u)) :=
    preservesOrientation_push _ _
  rcases proj_eq_iff.1 (proj_rep (proj u)) with h | h
  · rwa [h] at h0
  · rw [h] at h0
    have hneg := preservesOrientation_antipode u
    have hp : ContMDiff (𝓡 3) (𝓡 3) ω proj := isLocalDiffeomorph_proj.contMDiff
    have hc : differential (𝓡 3) (𝓡 3) proj u =
        (differential (𝓡 3) (𝓡 3) proj (-u)).comp
          (differential (𝓡 3) (𝓡 3) (fun w : SphereThree => -w) u) := by
      conv_lhs => rw [show proj = proj ∘ fun w => -w from funext fun w => (proj_neg w).symm]
      exact mfderiv_comp u ((hp _).mdifferentiableAt (by simp))
        ((contMDiff_neg' _).mdifferentiableAt (by simp))
    rw [hc]
    exact hneg.comp h0

/-- Projective 3-space with the orientation of the sphere. -/
def orientation : ManifoldOrientation (𝓡 3) Space :=
  ManifoldOrientation.ofMap tangentOrientation fun z =>
    ⟨ManifoldOrientation.sphere 3, proj, rep z, proj_rep z,
      (isLocalDiffeomorph_proj.contMDiff.of_le (by simp)) _,
      (isLocalHomeomorph_proj.map_nhds_eq _).ge, .of_forall preserves_proj⟩

theorem isClosedTopologicalManifold : IsClosedTopologicalManifold 3 Space :=
  ⟨inferInstance, inferInstance, inferInstance, manifoldInterior_eq_univ_of_chartedSpace⟩

theorem isOrientableManifold : IsOrientableManifold 3 Space :=
  isOrientableManifold_of_manifoldOrientation orientation

theorem connectedSpace : ConnectedSpace Space :=
  haveI : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  surjective_proj.connectedSpace isLocalHomeomorph_proj.continuous

/-- The first homology group of projective 3-space is the group `±1`. -/
theorem nonempty_firstHomology_addEquiv (x : Space) :
    Nonempty (AbelianizedFundamentalGroup Space x ≃+ Additive Sign) := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  exact ⟨firstHomologyEquivDeck isQuotientCoveringMap_proj ⟨rep x, proj_rep x⟩⟩

end Canon.ProjectiveSpaceThree
