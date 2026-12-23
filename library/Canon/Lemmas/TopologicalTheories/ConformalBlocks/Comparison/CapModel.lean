/-
The model of capping a marked point by a sphere.
-/
import Canon.Lemmas.Bordism.SphereTorus.Poles
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Cut
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Radial
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.StandardSpheres.Collapse
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.StandardSpheres.Homogeneity
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold3.FlatCrossing
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# Capping in the plane

The outside of the closed unit disc is squashed onto the punctured plane, and the inside is
opened onto the sphere without its south pole, both reading the logarithm of the radius at the
unit circle.  These are the two sides of the collapse of a surface onto the surface with one more
point and a sphere which caps it; a diffeomorphism carries the south pole to the marked point of
the standard sphere with one point.

## Main definitions and results

* `FarTopology.ConformalBlocks.isLocalDiffeomorphAt_southChart`, `injective_southChart`,
  `range_southChart`: the stereographic coordinates at the south pole.
* `FarTopology.ConformalBlocks.CapModel`: the two maps and the disc at the point of the cap.
* `FarTopology.ConformalBlocks.nonempty_capModel`: they exist.
-/

open Set Function Filter Metric
open Manifold BordismB BordismB.SphereTorus BordismB.MarkedSurface EuclideanGeometry
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

open StandardSpheres (height eq_north_of_height)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The stereographic projection from the north pole, with the second coordinate reversed. -/
private def southCoord (y : EuclideanSpace ℝ (Fin 3)) : E2 :=
  !₂[2 * y 0 / (1 - y 2), -(2 * y 1 / (1 - y 2))]

private theorem southCoord_southChart (v : E2) :
    southCoord (southChart v : EuclideanSpace ℝ (Fin 3)) = v ∧
      (southChart v : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1 := by
  have hD : v 0 ^ 2 + v 1 ^ 2 + 4 ≠ 0 := by positivity
  have h2 : (southChart v : EuclideanSpace ℝ (Fin 3)) 2 =
      1 - 8 / (v 0 ^ 2 + v 1 ^ 2 + 4) := by
    show -1 * (4 - v 0 ^ 2 - (-v 1) ^ 2) / (v 0 ^ 2 + (-v 1) ^ 2 + 4) = _
    rw [neg_sq]
    field_simp
    ring
  refine ⟨?_, fun h => ?_⟩
  · have h8 : (8 : ℝ) / (v 0 ^ 2 + v 1 ^ 2 + 4) ≠ 0 := div_ne_zero (by norm_num) hD
    ext i
    fin_cases i <;> simp [southCoord, h2] <;> simp [southChart] <;> field_simp <;> ring
  · rw [h2, sub_eq_self, div_eq_zero_iff] at h
    exact h.elim (by norm_num) hD

/-- The coordinates at the south pole are injective. -/
theorem injective_southChart : Injective southChart := fun v v' h => by
  rw [← (southCoord_southChart v).1, h, (southCoord_southChart v').1]

/-- The coordinates at the south pole reach every point but the north pole. -/
theorem range_southChart : range southChart = ({north}ᶜ : Set Sph) := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨v, rfl⟩ h
    exact (southCoord_southChart v).2 (by rw [mem_singleton_iff.1 h]; simp [north])
  · have h2 : (y : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1 := fun h => hy (eq_north_of_height h)
    have hs : (1 : ℝ) - (y : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0 := sub_ne_zero.2 h2.symm
    have hsum := StandardSpheres.sum_sq_eq_one y
    refine ⟨southCoord y, Subtype.ext ?_⟩
    have hD : southCoord y 0 ^ 2 + southCoord y 1 ^ 2 + 4 =
        8 / (1 - (y : EuclideanSpace ℝ (Fin 3)) 2) := by
      simp only [southCoord, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]
      field_simp
      linear_combination 4 * hsum
    ext i
    fin_cases i
    all_goals
      simp only [southChart, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, neg_sq, hD]
      rw [div_div_eq_mul_div]
    · simp [southCoord]
      field_simp
      ring
    · simp [southCoord]
      field_simp
      ring
    · have h' : 4 - southCoord y 0 ^ 2 - southCoord y 1 ^ 2 =
          8 - 8 / (1 - (y : EuclideanSpace ℝ (Fin 3)) 2) := by linarith
      rw [h']
      field_simp
      ring

/-- The coordinates at the south pole are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_southChart (v : E2) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ southChart v := by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun w => contMDiff_southChart w) ?_
  set F : E2 → EuclideanSpace ℝ (Fin 3) := fun w => southChart w
  have hF : DifferentiableAt ℝ F v := contDiff_coe_southChart.differentiable (by simp) v
  have hG : DifferentiableAt ℝ southCoord (F v) := by
    have hne : (1 : ℝ) - F v 2 ≠ 0 := sub_ne_zero.2 (southCoord_southChart v).2.symm
    have hp : ∀ i : Fin 3, DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) => y i) (F v) :=
      fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
    have hden : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) => 1 - y 2) (F v) :=
      (differentiableAt_const (1 : ℝ)).sub (hp 2)
    have h0 : DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin 3) => 2 * y 0 / (1 - y 2)) (F v) :=
      ((hp 0).const_mul 2).fun_mul (hden.fun_inv hne)
    have h1 : DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin 3) => 2 * y 1 / (1 - y 2)) (F v) :=
      ((hp 1).const_mul 2).fun_mul (hden.fun_inv hne)
    refine differentiableAt_euclidean.2 fun i => ?_
    fin_cases i <;> simp only [southCoord, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exacts [h0, h1.neg]
  have hid : southCoord ∘ F = id := funext fun w => (southCoord_southChart w).1
  have hcomp := fderiv_comp v hG hF
  rw [hid, fderiv_id] at hcomp
  have hinjF : Injective (fderiv ℝ F v) := fun a b hab => by
    have ha := DFunLike.congr_fun hcomp a
    have hb := DFunLike.congr_fun hcomp b
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hab] at ha hb
    exact ha.trans hb.symm
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hinj : Injective (mfderiv (𝓡 2) (𝓡 2) southChart v) := fun a b hab => hinjF <| by
    have h : ∀ c, fderiv ℝ F v c = mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun y : Sph => (y : EuclideanSpace ℝ (Fin 3))) (southChart v)
          (mfderiv (𝓡 2) (𝓡 2) southChart v c) := fun c => by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp_apply v
        ((contMDiff_coe_sphere (n := 2) (m := ∞) _).mdifferentiableAt (by simp))
        (contMDiff_southChart.mdifferentiableAt (by simp)) c
    rw [h a, h b, hab]
  have : FiniteDimensional ℝ (TangentSpace (𝓡 2) v) := inferInstanceAs (FiniteDimensional ℝ E2)
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (mfderiv (𝓡 2) (𝓡 2) southChart v).toLinearMap)).1 hinj⟩

private theorem northChart_eq_southChart_inversion {x : E2} (hx : x ≠ 0) :
    northChart !₂[4 * x 0, -(4 * x 1)] = southChart (inversion 0 1 x) := by
  have hn : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hn0 : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by rw [hn]; exact pow_ne_zero _ (norm_ne_zero_iff.2 hx)
  have hinv : ∀ i, inversion (0 : E2) 1 x i = x i / (x 0 ^ 2 + x 1 ^ 2) := fun i => by
    rw [inversion, dist_zero_right, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, hn]
    simp [div_eq_inv_mul]
  have h4 : 1 + 4 * (x 0 ^ 2 + x 1 ^ 2) ≠ 0 := by positivity
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [northChart, southChart, hinv] <;> field_simp <;> ring

/-- **The two sides of the capping collapse**: the squash of the outside of the unit disc, the
opening of the inside onto the sphere with one point, and the disc at that point. -/
structure CapModel where
  /-- The squash of the outside. -/
  squash : E2 → E2
  /-- The opening of the inside. -/
  opening : E2 → (standardSphere 1).surface.carrier
  /-- The disc at the point of the sphere. -/
  disc : E2 → (standardSphere 1).surface.carrier
  /-- The width of the collar. -/
  width : ℝ
  /-- The width is positive. -/
  width_pos : 0 < width
  /-- The squash is a local diffeomorphism. -/
  isLocalDiffeomorphAt_squash : ∀ x, 1 < ‖x‖ → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ squash x
  /-- It is bijective onto the punctured plane. -/
  bijOn_squash : BijOn squash {x | 1 < ‖x‖} {0}ᶜ
  /-- It keeps the disc of radius four. -/
  norm_squash_lt : ∀ x, 1 < ‖x‖ → ‖x‖ < 4 → ‖squash x‖ < 4
  /-- It is the identity far out. -/
  squash_eq : ∀ x, 3 ≤ ‖x‖ → squash x = x
  /-- It keeps the orientation. -/
  preservesAt_squash : ∀ x, 1 < ‖x‖ → (-Orientation.euclidean 2).PreservesAt
    (-Orientation.euclidean 2) squash x
  /-- The opening is a local diffeomorphism. -/
  isLocalDiffeomorphAt_opening : ∀ x ∈ ball (0 : E2) 1,
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ opening x
  /-- It reverses the standard orientation of the plane. -/
  preservesAt_opening : ∀ x ∈ ball (0 : E2) 1, (-Orientation.euclidean 2).PreservesAt
    (standardSphere 1).surface.orientation opening x
  /-- It is bijective onto the complement of the point. -/
  bijOn_opening : BijOn opening (ball 0 1) {standardPoint 1 0}ᶜ
  /-- The disc is smooth coordinates. -/
  isLocalDiffeomorphAt_disc : ∀ x, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ disc x
  /-- The disc is embedded. -/
  injective_disc : Injective disc
  /-- It is centred at the point. -/
  disc_zero : disc 0 = standardPoint 1 0
  /-- It keeps the standard orientation of the plane. -/
  preservesAt_disc : ∀ x, (-Orientation.euclidean 2).PreservesAt
    (-(standardSphere 1).surface.orientation) disc x
  /-- It carries the first direction to the ray of the point. -/
  disc_ray : Module.Ray.map
      (((isLocalDiffeomorphAt_disc 0).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv)
      (planeRay 0) = (standardSphere 1).ray (standardNumbering 1 0)
  /-- Outside the collar is the logarithm of the radius. -/
  squash_polar : ∀ r θ, 0 < r → r < width → squash (polar (Real.exp r) θ) = polar r θ
  /-- Inside the collar is minus the logarithm of the radius. -/
  opening_polar : ∀ r θ, -width < r → r < 0 →
    opening (polar (Real.exp r) θ) = disc (polar (-r) θ)

/-- The two maps on the sphere at its south pole. -/
private theorem exists_poleModel :
    ∃ (K : E2 → E2) (ν : E2 → Sph) (ε : ℝ), 0 < ε ∧
      ((∀ x, 1 < ‖x‖ → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ K x) ∧ BijOn K {x | 1 < ‖x‖} {0}ᶜ ∧
        (∀ x, 1 < ‖x‖ → ‖x‖ < 4 → ‖K x‖ < 4) ∧ (∀ x, 3 ≤ ‖x‖ → K x = x) ∧
        ∀ x, 1 < ‖x‖ → (-Orientation.euclidean 2).PreservesAt
          (-Orientation.euclidean 2) K x) ∧
      ((∀ x ∈ ball (0 : E2) 1, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ ν x ∧
          (-Orientation.euclidean 2).PreservesAt (sphereOrientation 2) ν x) ∧
        BijOn ν (ball 0 1) ({south}ᶜ : Set Sph)) ∧
      (∀ v, (-Orientation.euclidean 2).PreservesAt (-sphereOrientation 2) southChart v) ∧
      (∀ r θ, 0 < r → r < ε → K (polar (Real.exp r) θ) = polar r θ) ∧
      ∀ r θ, -ε < r → r < 0 → ν (polar (Real.exp r) θ) = southChart (polar (-r) θ) := by
  obtain ⟨K, hKl, hKb, hKlt, hKid, hKlog⟩ :=
    CurveGlueing.exists_radial_squash (E := E2) (a := 2) (b := 3) one_lt_two (by norm_num)
  set o : Orientation (𝓡 2) E2 := -Orientation.euclidean 2
  let L : E2 ≃ₗ[ℝ] E2 := LinearEquiv.ofPlaneMatrix 4 0 0 (-4) (by norm_num)
  have hL : ∀ x : E2, L x = !₂[4 * x 0, -(4 * x 1)] := fun x => by
    ext i
    fin_cases i <;> simp [L, LinearEquiv.ofPlaneMatrix_apply]
  let ν : E2 → Sph := fun x =>
    if ‖x‖ ≤ 1 / 4 then northChart (L x) else southChart (K (inversion 0 1 x))
  have hinv : ∀ {x : E2}, x ≠ 0 → ‖inversion (0 : E2) 1 x‖ = ‖x‖⁻¹ := fun {x} _ => by
    simpa using dist_inversion_center (0 : E2) x 1
  have hinv1 : ∀ {x : E2}, x ≠ 0 → x ∈ ball (0 : E2) 1 → 1 < ‖inversion (0 : E2) 1 x‖ :=
    fun {x} hx h => by
      rw [hinv hx]
      exact one_lt_inv_iff₀.2 ⟨norm_pos_iff.2 hx, mem_ball_zero_iff.1 h⟩
  have hnorth : ∀ {x : E2}, ‖x‖ < 1 / 3 → ν x = northChart (L x) := fun {x} hx => by
    simp only [ν]
    split_ifs with h
    · rfl
    · have hx0 : x ≠ 0 := fun h0 => h (by simp [h0])
      rw [hKid _ ?_, hL, northChart_eq_southChart_inversion hx0]
      rw [hinv hx0, le_inv_comm₀ (by norm_num) (norm_pos_iff.2 hx0)]
      linarith
  have hsouth : ∀ {x : E2}, x ≠ 0 → ν x = southChart (K (inversion 0 1 x)) := fun {x} hx => by
    simp only [ν]
    split_ifs with h
    · rw [hKid _ ?_, hL, northChart_eq_southChart_inversion hx]
      rw [hinv hx, le_inv_comm₀ (by norm_num) (norm_pos_iff.2 hx)]
      linarith
    · rfl
  have hν0 : ν 0 = north := by
    rw [hnorth (by norm_num), map_zero, northChart_zero]
  have hNL : ν =ᶠ[𝓝 0] northChart ∘ ⇑L := eventually_of_mem
    (ball_mem_nhds (0 : E2) (by norm_num : (0 : ℝ) < 1 / 3))
    fun x hx => hnorth (mem_ball_zero_iff.1 hx)
  have hLd : HasFDerivAt (⇑L) (LinearMap.toContinuousLinearMap L.toLinearMap) (0 : E2) :=
    (LinearMap.toContinuousLinearMap L.toLinearMap).hasFDerivAt
  have hor0 : o.PreservesAt (sphereOrientation 2) ν 0 := by
    have hLo : o.PreservesAt (Orientation.euclidean 2) L 0 := by
      refine Orientation.preservesAt_neg_left_iff.2 ((Orientation.preservesAt_or_neg
        (Orientation.euclidean 2) (Orientation.euclidean 2) ?_).resolve_left fun h => ?_)
      · rw [mfderiv_eq_fderiv, hLd.fderiv]
        exact L.bijective
      · rw [Orientation.euclidean_preservesAt_iff_det_pos, hLd.fderiv, Module.Basis.det_apply,
          Matrix.det_fin_two] at h
        simp [L, Module.Basis.toMatrix_apply, LinearEquiv.ofPlaneMatrix_apply] at h
        linarith
    have h0 := preservesAt_northChart_zero
    rw [← map_zero L] at h0
    exact (h0.comp hLo (contMDiff_northChart.mdifferentiableAt (by simp))
      hLd.differentiableAt.mdifferentiableAt).congr_of_eventuallyEq hNL.symm
  have hν : ∀ x ∈ ball (0 : E2) 1, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ ν x := fun x hx => by
    by_cases hx0 : x = 0
    · subst hx0
      refine isLocalDiffeomorphAt_congr_of_eventuallyEq ?_ hNL.symm
      refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y =>
          (contMDiff_northChart.comp
            (LinearMap.toContinuousLinearMap L.toLinearMap).contDiff.contMDiff) y) ?_
      obtain ⟨A, hA, -⟩ := (hor0.congr_of_eventuallyEq hNL)
      exact (funext hA : ⇑A = _) ▸ A.bijective
    · have h1 := hinv1 hx0 hx
      have hi : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (inversion (0 : E2) 1) x :=
        isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
          (eventually_of_mem (isOpen_compl_singleton.mem_nhds hx0) fun y hy =>
            (contDiffAt_const.inversion contDiffAt_const contDiffAt_id hy).contMDiffAt)
          (by rw [mfderiv_eq_fderiv, (hasFDerivAt_inversion (R := 1) hx0).fderiv]
              exact (LinearEquiv.smulOfNeZero ℝ E2 _ (pow_ne_zero 2 (div_ne_zero one_ne_zero
                (dist_ne_zero.2 hx0)))).bijective.comp
                  (Submodule.reflection (ℝ ∙ (x - 0))ᗮ).bijective)
      exact isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((hi.comp (𝓡 2) E2 (hKl _ h1)).comp (𝓡 2) Sph (isLocalDiffeomorphAt_southChart _))
        (eventually_of_mem (isOpen_compl_singleton.mem_nhds hx0) fun y hy => (hsouth hy).symm)
  have hsor : ∀ v, (Orientation.euclidean 2).PreservesAt (sphereOrientation 2) southChart v :=
    fun v => preservesAt_southChart_zero.of_isPreconnected_of_isLocalDiffeomorphAt
      (by simp : (1 : WithTop ℕ∞) ≤ ∞) isPreconnected_univ
      (fun y _ => isLocalDiffeomorphAt_southChart y) (mem_univ _) (mem_univ v)
  refine ⟨K, ν, Real.log 2, Real.log_pos one_lt_two, ⟨hKl, hKb, ?_, hKid, ?_⟩,
    ⟨fun x hx => ⟨hν x hx, ?_⟩, ?_, ?_, ?_⟩, fun v => ?_, ?_, ?_⟩
  · intro x h1 h4
    rcases lt_or_ge ‖x‖ 3 with h | h
    · exact (hKlt x h1 h).trans (by norm_num)
    · rwa [hKid x h]
  · intro x hx
    set b := max ‖x‖ 4 + 1
    have hb : 4 < b := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    have hxb : ‖x‖ < b := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    obtain ⟨y, hy⟩ : ∃ y : E2, ‖y‖ = 4 :=
      ⟨polar 4 0, CurveGlueing.norm_polar (by norm_num) 0⟩
    have hpre : IsPreconnected {z : E2 | 1 < ‖z‖ ∧ ‖z‖ < b} := by
      simpa using Manifold.isPreconnected_norm_sub_mem_Ioo (b := b)
        (Module.one_lt_rank_of_one_lt_finrank (by simp)) (0 : E2) zero_le_one
    refine Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
      (by simp : (1 : WithTop ℕ∞) ≤ ∞) hpre (fun z hz => hKl z hz.1) (x₀ := y)
      ⟨hy ▸ by norm_num, hy ▸ hb⟩ ?_ ⟨hx, hxb⟩
    refine (Orientation.preservesAt_id o y).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (show (3 : ℝ) < ‖y‖ by rw [hy]; norm_num)] with z hz using (hKid z hz.le).symm
  · exact hor0.of_isPreconnected_of_isLocalDiffeomorphAt (by simp : (1 : WithTop ℕ∞) ≤ ∞)
      (convex_ball (0 : E2) 1).isPreconnected hν (mem_ball_self one_pos) hx
  · intro x hx
    by_cases hx0 : x = 0
    · rw [hx0, hν0]
      exact fun h => absurd (congrArg (fun y : Sph => (y : EuclideanSpace ℝ (Fin 3)) 2)
        (mem_singleton_iff.1 h)) (by norm_num [north, south])
    · rw [hsouth hx0, ← southChart_zero]
      exact fun h => hKb.mapsTo (hinv1 hx0 hx) (injective_southChart (mem_singleton_iff.1 h))
  · intro x hx y hy h
    have key : ∀ {z : E2}, z ≠ 0 → ν z ≠ north := fun {z} hz h' => by
      have := range_southChart.le (mem_range_self (K (inversion 0 1 z)))
      exact this ((hsouth hz).symm.trans h')
    by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0
    · rw [hx0, hy0]
    · exact absurd (by rw [← h, hx0, hν0]) (key hy0)
    · exact absurd (by rw [h, hy0, hν0]) (key hx0)
    · rw [hsouth hx0, hsouth hy0] at h
      exact inversion_injective 0 one_ne_zero
        (hKb.injOn (hinv1 hx0 hx) (hinv1 hy0 hy) (injective_southChart h))
  · intro y hy
    by_cases hyN : y = north
    · exact ⟨0, mem_ball_self one_pos, hyN ▸ hν0⟩
    · obtain ⟨v, rfl⟩ := range_southChart.ge hyN
      obtain ⟨z, hz, rfl⟩ := hKb.surjOn (show v ∈ ({0}ᶜ : Set E2) from fun h => hy (by
        rw [mem_singleton_iff.1 h, southChart_zero]
        exact mem_singleton _))
      have hz0 : z ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hz)
      have hne : inversion (0 : E2) 1 z ≠ 0 := fun h => hz0
        ((inversion_eq_center one_ne_zero).1 h)
      refine ⟨inversion 0 1 z, mem_ball_zero_iff.2 ?_, ?_⟩
      · rw [hinv hz0]
        exact inv_lt_one_of_one_lt₀ hz
      · rw [hsouth hne, inversion_inversion 0 one_ne_zero]
  · exact Orientation.preservesAt_neg_left_iff.2 (by rw [Orientation.neg_neg]; exact hsor v)
  · intro r θ hr hr'
    have hn : ‖polar (Real.exp r) θ‖ = Real.exp r := CurveGlueing.norm_polar (Real.exp_pos r).le θ
    rw [hKlog _ (by rw [hn, ← Real.exp_log two_pos]; exact Real.exp_le_exp.2 hr'.le), hn,
      Real.log_exp, CurveGlueing.smul_polar, div_mul_cancel₀ _ (Real.exp_pos r).ne']
  · intro r θ hr' hr
    have hne : polar (Real.exp r) θ ≠ 0 := norm_pos_iff.1 (by
      rw [CurveGlueing.norm_polar (Real.exp_pos r).le]
      exact Real.exp_pos r)
    rw [hsouth hne, CurveGlueing.inversion_polar (Real.exp_pos r), ← Real.exp_neg]
    have hn : ‖polar (Real.exp (-r)) θ‖ = Real.exp (-r) :=
      CurveGlueing.norm_polar (Real.exp_pos _).le θ
    rw [hKlog _ (by rw [hn, ← Real.exp_log two_pos]; exact Real.exp_le_exp.2 (by linarith)), hn,
      Real.log_exp, CurveGlueing.smul_polar, div_mul_cancel₀ _ (Real.exp_pos _).ne']

/-- **The model exists.** -/
theorem nonempty_capModel : Nonempty CapModel := by
  obtain ⟨K, ν, ε, hε, ⟨hKl, hKb, hKlt, hKid, hKo⟩, ⟨hν, hνb⟩, hs, hKp, hνp⟩ := exists_poleModel
  let S₀ : {x : Sph // x ∈ ({south} : Finset Sph)} → Module.RaySpace E2 := fun _ =>
    Module.Ray.map ((isLocalDiffeomorphAt_southChart 0).mfderivToContinuousLinearEquiv
      (by simp)).toLinearEquiv (planeRay 0)
  obtain ⟨f, hf⟩ := exists_markedDiffeo_standardSphere (n := 1)
    ({south} : Finset (ClosedOrientedManifold.sphere 2).carrier) S₀
    ⟨fun _ => ⟨south, Finset.mem_singleton_self _⟩, fun _ => 0, fun i => Subsingleton.elim _ _,
      fun x => Subtype.ext (Finset.mem_singleton.1 x.2).symm⟩
  have hf0 : f.1 south = standardPoint 1 0 := hf 0
  have hfl : ∀ y, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f.1 y := f.1.isLocalDiffeomorph
  have hfd : MDifferentiable (𝓡 2) (𝓡 2) f.1 := f.1.mdifferentiable (by simp)
  have hdisc : ∀ x, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (f.1 ∘ southChart) x := fun x =>
    (isLocalDiffeomorphAt_southChart x).comp (𝓡 2) _ (hfl _)
  have hnegf : ∀ y, (-sphereOrientation 2).PreservesAt
      (-(standardSphere 1).surface.orientation) f.1 y := fun y =>
    Orientation.preservesAt_neg_left_iff.2 (by rw [Orientation.neg_neg]; exact f.2.1 y)
  refine ⟨{
    squash := K
    opening := f.1 ∘ ν
    disc := f.1 ∘ southChart
    width := ε
    width_pos := hε
    isLocalDiffeomorphAt_squash := hKl
    bijOn_squash := hKb
    norm_squash_lt := hKlt
    squash_eq := hKid
    preservesAt_squash := hKo
    isLocalDiffeomorphAt_opening := fun x hx => (hν x hx).1.comp (𝓡 2) _ (hfl _)
    preservesAt_opening := fun x hx =>
      (f.2.1 _).comp (hν x hx).2 (hfd _) ((hν x hx).1.mdifferentiableAt (by simp))
    bijOn_opening := ?_
    isLocalDiffeomorphAt_disc := hdisc
    injective_disc := f.1.injective.comp injective_southChart
    disc_zero := (congrArg f.1 southChart_zero).trans hf0
    preservesAt_disc := fun x =>
      (hnegf _).comp (hs x) (hfd _) (contMDiff_southChart.mdifferentiableAt (by simp))
    disc_ray := ?_
    squash_polar := hKp
    opening_polar := fun r θ h₁ h₂ => congrArg f.1 (hνp r θ h₁ h₂) }⟩
  · refine ⟨fun x hx h => hνb.mapsTo hx (f.1.injective (h.trans hf0.symm)),
      f.1.injective.comp_injOn hνb.injOn, fun y hy => ?_⟩
    obtain ⟨z, rfl⟩ := f.1.surjective y
    obtain ⟨x, hx, rfl⟩ := hνb.surjOn (show z ∈ ({south}ᶜ : Set Sph) from fun h =>
      hy (by rw [mem_singleton_iff.1 h]; exact mem_singleton_iff.2 hf0))
    exact ⟨x, hx, rfl⟩
  · have hmem : f.1 south ∈ (standardSphere 1).points := hf0 ▸ (standardNumbering 1 0).2
    refine Eq.trans ?_ (Eq.trans (f.2.2.2 ⟨south, Finset.mem_singleton_self _⟩ hmem).symm
      (Morphism.ray_congr _ hf0 _ _))
    show _ = Module.Ray.map _ (Module.Ray.map _ (planeRay 0))
    induction planeRay 0 using Module.Ray.ind with
    | h v hv =>
      refine ((Module.Ray.map_apply _ v hv).trans ?_).trans
        ((congrArg _ (Module.Ray.map_apply _ v hv)).trans (Module.Ray.map_apply _ _ _)).symm
      congr 1
      refine (mfderiv_comp_apply (0 : E2) (hfd _)
        (contMDiff_southChart.mdifferentiableAt (by simp)) v).trans ?_
      rw [southChart_zero]
      rfl

end FarTopology.ConformalBlocks

end
