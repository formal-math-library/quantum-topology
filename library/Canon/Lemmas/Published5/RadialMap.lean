/-
Radial maps of the plane and the embeddings of open subsets of the plane by maps of the plane.
-/
import Canon.Lemmas.FactorizationHomology.PunctureInversion
import Canon.Lemmas.FactorizationHomology.SurfaceFactor
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Radial maps of the plane

A radial map of the plane keeps the directions and the order of the distances from the origin.  It
is smooth, injective and orientation preserving away from the origin, and the straight lines between
two radial maps consist of radial maps.

* `Published5.IsRadial u`: the map `u` is radial.
* `Published5.opensHom`: the embedding of an open subset of the plane in another one given by a
  map of the plane.
* `Published5.continuous_opensHom`: its continuity in a parameter.
-/

universe u

open scoped Manifold ContDiff Topology
open CategoryTheory FactorizationHomology

noncomputable section

namespace Published5

/-- The map `u` of the plane *is radial*: it multiplies each point by a positive number, a smooth
function of the squared distance from the origin, and points that are further from the origin stay
further. -/
def IsRadial (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ g : ℝ → ℝ, (∀ s, 0 < s → ContDiffAt ℝ ∞ g s ∧ 0 < g s ∧ 0 < g s + 2 * s * deriv g s) ∧
    ∀ p, u p = g (‖p‖ ^ 2) • p

namespace IsRadial

variable {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}

theorem map_zero (hu : IsRadial u) : u 0 = 0 := by
  obtain ⟨g, -, h⟩ := hu
  rw [h, smul_zero]

theorem exists_smul (hu : IsRadial u) (p : EuclideanSpace ℝ (Fin 2)) :
    ∃ c : ℝ, 0 < c ∧ u p = c • p := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact ⟨1, one_pos, by rw [hu.map_zero, smul_zero]⟩
  · obtain ⟨g, hg, h⟩ := hu
    exact ⟨_, (hg _ (pow_pos (norm_pos_iff.2 hp) 2)).2.1, h p⟩

theorem ne_zero (hu : IsRadial u) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) : u p ≠ 0 := by
  obtain ⟨c, hc, h⟩ := hu.exists_smul p
  exact h ▸ smul_ne_zero hc.ne' hp

theorem contDiffAt (hu : IsRadial u) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ u p := by
  obtain ⟨g, hg, h⟩ := hu
  obtain rfl : u = fun p => g (‖p‖ ^ 2) • p := funext h
  exact ((hg _ (pow_pos (norm_pos_iff.2 hp) 2)).1.comp p
    (contDiff_norm_sq ℝ).contDiffAt).smul contDiffAt_id

/-- The Jacobian determinant of a radial map is positive away from the origin. -/
theorem det_fderiv_pos (hu : IsRadial u) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    0 < LinearMap.det (fderiv ℝ u p :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨g, hg, h⟩ := hu
  obtain ⟨hd, h0, h1⟩ := hg _ (pow_pos (norm_pos_iff.2 hp) 2)
  have hf : HasFDerivAt u _ p := (((hd.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt p
    (hasStrictFDerivAt_norm_sq p).hasFDerivAt).smul (hasFDerivAt_id p)).congr_of_eventuallyEq
      (.of_forall h)
  have hm : (fderiv ℝ u p : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      g (‖p‖ ^ 2) • LinearMap.transvection
        ((2 * deriv g (‖p‖ ^ 2) / g (‖p‖ ^ 2)) • (innerSL ℝ p : _ →ₗ[ℝ] ℝ)) p := by
    refine (congrArg _ hf.fderiv).trans (LinearMap.ext fun v => ?_)
    have h2 : g (‖p‖ ^ 2) * (2 * deriv g (‖p‖ ^ 2) / g (‖p‖ ^ 2) * inner ℝ p v) =
        deriv g (‖p‖ ^ 2) * (2 * inner ℝ p v) := by
      field_simp
    simp [LinearMap.transvection, smul_smul, h2]
  rw [hm, LinearMap.det_smul, LinearMap.transvection.det]
  have h2 : 1 + ((2 * deriv g (‖p‖ ^ 2) / g (‖p‖ ^ 2)) • (innerSL ℝ p : _ →ₗ[ℝ] ℝ)) p =
      (g (‖p‖ ^ 2) + 2 * ‖p‖ ^ 2 * deriv g (‖p‖ ^ 2)) / g (‖p‖ ^ 2) := by
    simp
    field_simp
  exact mul_pos (pow_pos h0 _) (h2 ▸ div_pos h1 h0)

/-- Points that are further from the origin stay further. -/
theorem norm_lt_norm (hu : IsRadial u) {p q : EuclideanSpace ℝ (Fin 2)} (h : ‖p‖ < ‖q‖) :
    ‖u p‖ < ‖u q‖ := by
  have hq : q ≠ 0 := norm_pos_iff.1 ((norm_nonneg p).trans_lt h)
  rcases eq_or_ne p 0 with rfl | hp
  · rw [hu.map_zero, norm_zero]
    exact norm_pos_iff.2 (hu.ne_zero hq)
  obtain ⟨g, hg, hu⟩ := hu
  have hmono : StrictMonoOn (fun s => s * g s ^ 2) (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun s hs => ?_) fun s hs => ?_
    · exact (continuousAt_id.mul ((hg s hs).1.continuousAt.pow 2)).continuousWithinAt
    · obtain ⟨hd, h0, h1⟩ := hg s (interior_subset hs)
      have e : HasDerivAt (fun s => s * g s ^ 2) _ s :=
        (hasDerivAt_id s).mul ((hd.differentiableAt (by simp)).hasDerivAt.pow 2)
      rw [e.deriv]
      refine (mul_pos h0 h1).trans_eq ?_
      simp
      ring
  have hn : ∀ p, ‖u p‖ ^ 2 = ‖p‖ ^ 2 * g (‖p‖ ^ 2) ^ 2 := fun p => by
    rw [hu, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ((hn p).trans_lt (lt_of_lt_of_eq ?_ (hn q).symm))
  exact hmono (pow_pos (norm_pos_iff.2 hp) 2) (pow_pos (norm_pos_iff.2 hq) 2)
    (pow_lt_pow_left₀ h (norm_nonneg p) two_ne_zero)

theorem injective (hu : IsRadial u) : Function.Injective u := fun p q h => by
  have hn : ‖p‖ = ‖q‖ := by
    rcases lt_trichotomy ‖p‖ ‖q‖ with hlt | heq | hlt
    · exact absurd (congrArg norm h) (hu.norm_lt_norm hlt).ne
    · exact heq
    · exact absurd (congrArg norm h) (hu.norm_lt_norm hlt).ne'
  rcases eq_or_ne q 0 with rfl | hq
  · exact norm_eq_zero.1 (hn.trans norm_zero)
  obtain ⟨g, hg, hu⟩ := hu
  rw [hu, hu, hn] at h
  exact smul_right_injective _ (hg _ (pow_pos (norm_pos_iff.2 hq) 2)).2.1.ne' h

protected theorem id : IsRadial id :=
  ⟨fun _ => 1, fun _ _ => ⟨contDiffAt_const, one_pos, by simp⟩, fun _ => (one_smul _ _).symm⟩

theorem comp (hv : IsRadial v) (hu : IsRadial u) : IsRadial (v ∘ u) := by
  obtain ⟨g, hg, h⟩ := hu
  obtain ⟨g', hg', h'⟩ := hv
  refine ⟨fun s => g' (s * g s ^ 2) * g s, fun s hs => ?_, fun p => ?_⟩
  · obtain ⟨hd, h0, h1⟩ := hg s hs
    obtain ⟨hd', h0', h1'⟩ := hg' (s * g s ^ 2) (mul_pos hs (pow_pos h0 2))
    refine ⟨(hd'.comp s (contDiffAt_id.mul (hd.pow 2))).mul hd, mul_pos h0' h0, ?_⟩
    have e : HasDerivAt (fun s => g' (s * g s ^ 2) * g s) _ s :=
      ((hd'.differentiableAt (by simp)).hasDerivAt.comp s ((hasDerivAt_id s).mul
        ((hd.differentiableAt (by simp)).hasDerivAt.pow 2))).mul
          (hd.differentiableAt (by simp)).hasDerivAt
    rw [e.deriv]
    refine (mul_pos h1 h1').trans_eq ?_
    simp
    ring
  · rw [Function.comp_apply, h', h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, smul_smul,
      mul_comm (g _ ^ 2)]

theorem lineMap (hu : IsRadial u) (hv : IsRadial v) (t : unitInterval) :
    IsRadial fun p => AffineMap.lineMap (u p) (v p) t.1 := by
  obtain ⟨g, hg, h⟩ := hu
  obtain ⟨g', hg', h'⟩ := hv
  have hpos : ∀ {a b : ℝ}, 0 < a → 0 < b → 0 < AffineMap.lineMap a b t.1 := fun ha hb =>
    (convex_Ioi (0 : ℝ)).lineMap_mem ha hb t.2
  refine ⟨fun s => AffineMap.lineMap (g s) (g' s) t.1, fun s hs => ?_, fun p => ?_⟩
  · obtain ⟨hd, h0, h1⟩ := hg s hs
    obtain ⟨hd', h0', h1'⟩ := hg' s hs
    have e : HasDerivAt (fun s => AffineMap.lineMap (g s) (g' s) t.1) _ s :=
      (((hd'.differentiableAt (by simp)).hasDerivAt.sub (hd.differentiableAt
        (by simp)).hasDerivAt).const_mul t.1).add (hd.differentiableAt (by simp)).hasDerivAt
    refine ⟨(contDiffAt_const.mul (hd'.sub hd)).add hd, hpos h0 h0', ?_⟩
    rw [e.deriv]
    refine (hpos h1 h1').trans_eq ?_
    simp only [AffineMap.lineMap_apply_ring]
    ring
  · change AffineMap.lineMap (u p) (v p) t.1 = (AffineMap.lineMap (g _) (g' _) t.1 : ℝ) • p
    rw [h, h', AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_ring, add_smul, smul_smul,
      smul_smul]

/-- The distances from the origin along the straight line between two radial maps. -/
theorem norm_lineMap (hu : IsRadial u) (hv : IsRadial v) (t : unitInterval)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ‖AffineMap.lineMap (u p) (v p) t.1‖ = AffineMap.lineMap ‖u p‖ ‖v p‖ t.1 := by
  obtain ⟨c, hc, h⟩ := hu.exists_smul p
  obtain ⟨c', hc', h'⟩ := hv.exists_smul p
  have h0 : 0 ≤ (1 - t.1) * c + t.1 * c' :=
    add_nonneg (mul_nonneg (sub_nonneg.2 t.2.2) hc.le) (mul_nonneg t.2.1 hc'.le)
  rw [h, h', AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_ring, smul_smul, smul_smul,
    ← add_smul, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg hc.le,
    Real.norm_of_nonneg hc'.le]
  ring

theorem norm_lineMap_lt {u' v' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu : IsRadial u) (hv : IsRadial v) (hu' : IsRadial u') (hv' : IsRadial v') (t : unitInterval)
    {p q : EuclideanSpace ℝ (Fin 2)} (h : ‖u p‖ < ‖u' q‖) (h' : ‖v p‖ < ‖v' q‖) :
    ‖AffineMap.lineMap (u p) (v p) t.1‖ < ‖AffineMap.lineMap (u' q) (v' q) t.1‖ := by
  have h0 : 0 < AffineMap.lineMap (‖u' q‖ - ‖u p‖) (‖v' q‖ - ‖v p‖) t.1 :=
    (convex_Ioi (0 : ℝ)).lineMap_mem (sub_pos.2 h) (sub_pos.2 h') t.2
  rw [hu.norm_lineMap hv, hu'.norm_lineMap hv', ← sub_pos]
  refine h0.trans_eq ?_
  simp only [AffineMap.lineMap_apply_ring]
  ring

end IsRadial

section ModelDisk

open ModelDisk

variable {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : ModelDisk.{u} (Orthant ∅)}

/-- A map of the plane with positive Jacobian determinant at a point preserves the constant
orientations there. -/
theorem preservesAt_planeMap
    (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))))
    (hF : ContDiffAt ℝ ∞ F (toPlane x))
    (hdet : 0 < LinearMap.det (fderiv ℝ F (toPlane x) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) :
    (orientation.{u} (orthantCorners ∅) o).PreservesAt (orientation.{u} (orthantCorners ∅) o)
      (planeMap.{u} F) x := by
  let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofBijective (fderiv ℝ F (toPlane x) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) (bijective_of_det_ne_zero _ hdet.ne')
  refine ⟨A, fun v => ?_, (Manifold.Orientation.reindex_finCongr_self _ _).trans
    ((_root_.Orientation.map_eq_iff_det_pos o A (by simp)).2 hdet)⟩
  rw [mfderiv_planeMap_of_contDiffAt hF]
  rfl

/-- A map of the plane that is smooth near a point with nonzero Jacobian determinant there is a
local diffeomorphism at this point. -/
theorem isLocalDiffeomorphAt_planeMap
    (hF : ∀ᶠ p in 𝓝 (toPlane x), ContDiffAt ℝ ∞ F p)
    (hdet : LinearMap.det (fderiv ℝ F (toPlane x) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ≠ 0) :
    IsLocalDiffeomorphAt (orthantCorners ∅) (orthantCorners ∅) ∞ (planeMap.{u} F) x := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [continuous_toPlane.continuousAt.eventually hF] with y hy
    exact (contMDiff_ofPlane ∞ _).comp y (hy.contMDiffAt.comp y (contMDiff_toPlane ∞ y))
  · rw [mfderiv_planeMap_of_contDiffAt hF.self_of_nhds]
    exact bijective_of_det_ne_zero _ hdet

end ModelDisk

section Surface

open Surface

variable {U V : TopologicalSpace.Opens (Surface.plane.{u} false)}

/-- A map of the plane that is injective, smooth and orientation preserving on an open subset
embeds this subset in the plane. -/
theorem isEmbedding_planeMap_val {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF : ∀ x ∈ U, ContDiffAt ℝ ∞ F (ModelDisk.toPlane x))
    (hdet : ∀ x ∈ U, 0 < LinearMap.det (fderiv ℝ F (ModelDisk.toPlane x) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))
    (hinj : Function.Injective F) (hc : Continuous fun x : U => ModelDisk.planeMap.{u} F x.1) :
    IsEmbedding ((Surface.plane.{u} false).restrict U) (Surface.plane.{u} false) ⟨_, hc⟩ ∧
      ((Surface.plane.{u} false).restrict U).orientation.Preserves
        (Surface.plane.{u} false).orientation fun x : U => ModelDisk.planeMap.{u} F x.1 := by
  have hi := (Subtype.property (p := fun e => IsEmbedding _ _ e ∧ _)
    ((Surface.plane.{u} false).ofRestrict U))
  have hloc : ∀ x : U, IsLocalDiffeomorphAt (orthantCorners ∅) (orthantCorners ∅) ∞
      (ModelDisk.planeMap.{u} F) x.1 := fun x => by
    refine isLocalDiffeomorphAt_planeMap ?_ (hdet x.1 x.2).ne'
    have hU : IsOpen {p | ModelDisk.ofPlane.{u} p ∈ U} :=
      U.isOpen.preimage ModelDisk.continuous_ofPlane
    filter_upwards [hU.mem_nhds (x := ModelDisk.toPlane x.1) x.2] with p hp
    exact hF _ hp
  refine ⟨⟨fun x y h => hi.1.1 (ModelDisk.planeMap_injective hinj h), fun x =>
    (hi.1.2 x).comp (Surface.plane.{u} false).corners (Surface.plane.{u} false) (hloc x)⟩,
    fun x => ?_⟩
  have hp : (Surface.plane.{u} false).orientation.PreservesAt
      (Surface.plane.{u} false).orientation (ModelDisk.planeMap.{u} F) x.1 :=
    preservesAt_planeMap _ (hF x.1 x.2) (hdet x.1 x.2)
  exact hp.comp (hi.2 x) ((hloc x).mdifferentiableAt (by simp)) (hi.1.mdifferentiableAt x)

theorem continuous_planeMap_val {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF : ∀ x ∈ U, ContDiffAt ℝ ∞ F (ModelDisk.toPlane x)) :
    Continuous fun x : U => ModelDisk.planeMap.{u} F x.1 :=
  ModelDisk.continuous_ofPlane.comp (continuous_iff_continuousAt.2 fun x =>
    ContinuousAt.comp (f := fun x : U => ModelDisk.toPlane x.1) (hF x.1 x.2).continuousAt
      (ModelDisk.continuous_toPlane.comp continuous_subtype_val).continuousAt)

/-- The embedding of an open subset of the plane in another one by an injective map of the plane
that is smooth and orientation preserving on the first subset. -/
def opensHom (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hF : ∀ x ∈ U, ContDiffAt ℝ ∞ F (ModelDisk.toPlane x))
    (hdet : ∀ x ∈ U, 0 < LinearMap.det (fderiv ℝ F (ModelDisk.toPlane x) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))
    (hinj : Function.Injective F) (hV : ∀ x ∈ U, ModelDisk.planeMap.{u} F x ∈ V) :
    (Surface.plane.{u} false).restrict U ⟶ (Surface.plane.{u} false).restrict V :=
  have h := isEmbedding_planeMap_val hF hdet hinj (continuous_planeMap_val hF)
  (⟨⟨fun x => ⟨ModelDisk.planeMap F x.1, hV x.1 x.2⟩,
      (continuous_planeMap_val hF).subtype_mk _⟩,
    IsEmbedding.of_comp_eq (Hom.isEmbedding ((Surface.plane.{u} false).ofRestrict V)) h.1 rfl,
    OrientedEmbedding.preserves_of_comp_eq ((Surface.plane.{u} false).ofRestrict V) ⟨_, h⟩ rfl⟩ :
    OrientedEmbedding ((Surface.plane.{u} false).restrict U)
      ((Surface.plane.{u} false).restrict V))

/-- Such embeddings depend continuously on a parameter when the values of the maps do. -/
theorem continuous_opensHom {T : Type*} [TopologicalSpace T]
    (F : T → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hF : ∀ t, ∀ x ∈ U, ContDiffAt ℝ ∞ (F t) (ModelDisk.toPlane x))
    (hdet : ∀ t, ∀ x ∈ U, 0 < LinearMap.det (fderiv ℝ (F t) (ModelDisk.toPlane x) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))
    (hinj : ∀ t, Function.Injective (F t)) (hV : ∀ t, ∀ x ∈ U, ModelDisk.planeMap.{u} (F t) x ∈ V)
    (hc : ∀ q : T × EuclideanSpace ℝ (Fin 2), ModelDisk.ofPlane.{u} q.2 ∈ U →
      ContinuousAt (fun q : T × EuclideanSpace ℝ (Fin 2) => F q.1 q.2) q) :
    Continuous fun t => opensHom.{u} (U := U) (V := V) (F t) (hF t) (hdet t) (hinj t) (hV t) := by
  refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
  have hv : Continuous fun x : U => ModelDisk.toPlane x.1 :=
    ModelDisk.continuous_toPlane.comp continuous_subtype_val
  have hq : Continuous fun q : T × U => (q.1, ModelDisk.toPlane q.2.1) :=
    continuous_fst.prodMk (hv.comp continuous_snd)
  have h : Continuous fun q : T × U => F q.1 (ModelDisk.toPlane q.2.1) :=
    continuous_iff_continuousAt.2 fun q =>
      ContinuousAt.comp (f := fun q : T × U => (q.1, ModelDisk.toPlane q.2.1))
        (hc (q.1, ModelDisk.toPlane q.2.1) q.2.2) hq.continuousAt
  exact (ModelDisk.continuous_ofPlane.comp h).subtype_mk _

end Surface

end Published5
