/-
The local degree of the radial extension of a differentiable map of the sphere and the standard
orientation of the sphere as a smooth manifold.
-/
import Canon.Lemmas.Topology.ConeExtension
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.SphereCone

/-!
# Orientation-preserving maps of the sphere: local degree and differential

For a self-map `f` of the unit sphere that is differentiable at a point `x`, the radial extension
`y ↦ ‖y‖ • f (y / ‖y‖)` is differentiable at `x`; its derivative sends the position vector `x`
to `f x` and restricts on the tangent space of the sphere to the differential of `f`.  Hence the
topological notion `Sphere.IsOrientationPreserving`, which asks the radial extension to have
local degree one, agrees for differentiable maps with invertible differential with the smooth
notion: the differential carries the standard orientation of the sphere to itself.

## Main results

* `Sphere.differentiableAt_norm_smul_comp_radial`: the radial extension is differentiable at `x`.
* `Sphere.fderiv_norm_smul_comp_radial_self`, `Sphere.fderiv_norm_smul_comp_radial_mvfderiv_coe`:
  its derivative in the radial direction and on tangent vectors of the sphere.
* `Sphere.isOrientationPreservingAt_norm_smul_comp_radial_iff`: local degree one of the radial
  extension at `x` is `Manifold.Orientation.PreservesAt` for `Manifold.sphereOrientation`.
* `Sphere.isOrientationPreserving_restrict_iff_forall_preservesAt`: the same for the restriction
  of `f` to a map between subsets of the sphere.
-/

open Metric Filter Topology Set Module
open scoped Manifold ContDiff

namespace Sphere

section Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Manifold.SphereCone in
/-- The map `y ↦ ‖y‖ • f (y / ‖y‖)` is a radial extension of the self-map `f` of the unit
sphere. -/
theorem norm_smul_comp_radial_smul (v : sphere (0 : E) 1) (f : sphere (0 : E) 1 → sphere (0 : E) 1)
    (p : sphere (0 : E) 1) {s : ℝ} (hs : 0 < s) :
    ‖s • (p : E)‖ • (f (radial v (s • (p : E))) : E) = s • (f p : E) := by
  rw [radial_smul v hs, norm_smul, norm_eq_of_mem_sphere p, mul_one, Real.norm_of_nonneg hs.le]

variable {n : ℕ} [Fact (finrank ℝ E = n + 1)]

open Manifold.SphereCone in
/-- The radial projection onto the unit sphere is differentiable at the points of the sphere. -/
theorem mdifferentiableAt_radial (v x : sphere (0 : E) 1) :
    MDifferentiableAt 𝓘(ℝ, E) (𝓡 n) (radial v) (x : E) := by
  have hx : (x : E) ≠ 0 := ne_zero_of_mem_unit_sphere x
  have h := (contMDiffOn_radial (n := n) v).contMDiffAt (isOpen_ne.mem_nhds hx)
  exact h.mdifferentiableAt (by simp)

open Manifold.SphereCone in
/-- If the self-map `f` of the unit sphere is differentiable at `x`, then its radial extension
`y ↦ ‖y‖ • f (y / ‖y‖)` is differentiable at `x` as a map of the ambient space. -/
theorem differentiableAt_norm_smul_comp_radial (v : sphere (0 : E) 1)
    {f : sphere (0 : E) 1 → sphere (0 : E) 1} {x : sphere (0 : E) 1}
    (hf : MDifferentiableAt (𝓡 n) (𝓡 n) f x) :
    DifferentiableAt ℝ (fun y : E => ‖y‖ • (f (radial v y) : E)) (x : E) := by
  have hx : (x : E) ≠ 0 := ne_zero_of_mem_unit_sphere x
  have h1 : MDifferentiableAt 𝓘(ℝ, E) (𝓡 n) (radial v) (x : E) := mdifferentiableAt_radial v x
  have h2 : MDifferentiableAt (𝓡 n) (𝓡 n) f (radial v (x : E)) := by
    rw [radial_coe]
    exact hf
  have h3 : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) (f (radial v (x : E))) :=
    Manifold.mdifferentiableAt_coe_sphere _
  have h4 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y : E => (f (radial v y) : E)) (x : E) :=
    h3.comp (x : E) (h2.comp (x : E) h1)
  have h5 : DifferentiableAt ℝ (fun y : E => (f (radial v y) : E)) (x : E) :=
    mdifferentiableAt_iff_differentiableAt.1 h4
  exact (differentiableAt_id.norm ℝ hx).smul h5

open Manifold.SphereCone in
/-- Euler's identity: the derivative at `x` of the radial extension of `f` sends the position
vector `x` to `f x`. -/
theorem fderiv_norm_smul_comp_radial_self (v : sphere (0 : E) 1)
    {f : sphere (0 : E) 1 → sphere (0 : E) 1} {x : sphere (0 : E) 1}
    (hf : MDifferentiableAt (𝓡 n) (𝓡 n) f x) :
    fderiv ℝ (fun y : E => ‖y‖ • (f (radial v y) : E)) (x : E) (x : E) = (f x : E) := by
  set F : E → E := fun y : E => ‖y‖ • (f (radial v y) : E) with hFdef
  have hF : HasFDerivAt F (fderiv ℝ F x) (x : E) :=
    (differentiableAt_norm_smul_comp_radial v hf).hasFDerivAt
  have h1 : HasDerivAt (fun s : ℝ => s • (x : E)) ((1 : ℝ) • (x : E)) 1 :=
    (hasDerivAt_id (1 : ℝ)).smul_const (x : E)
  have h2 : HasDerivAt (fun s : ℝ => F (s • (x : E))) (fderiv ℝ F x ((1 : ℝ) • (x : E))) 1 := by
    have hF' : HasFDerivAt F (fderiv ℝ F x) ((fun s : ℝ => s • (x : E)) 1) := by simpa using hF
    exact hF'.comp_hasDerivAt 1 h1
  have h3 : HasDerivAt (fun s : ℝ => s • (f x : E)) ((1 : ℝ) • (f x : E)) 1 :=
    (hasDerivAt_id (1 : ℝ)).smul_const _
  have h4 : (fun s : ℝ => F (s • (x : E))) =ᶠ[𝓝 1] fun s : ℝ => s • (f x : E) := by
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with s hs
    exact norm_smul_comp_radial_smul v f x hs
  have h5 := (h3.congr_of_eventuallyEq h4).unique h2
  simpa using h5.symm

open Manifold.SphereCone in
/-- On tangent vectors of the sphere at `x`, the derivative of the radial extension of `f` is the
differential of `f`, read in the ambient space. -/
theorem fderiv_norm_smul_comp_radial_mvfderiv_coe (v : sphere (0 : E) 1)
    {f : sphere (0 : E) 1 → sphere (0 : E) 1} {x : sphere (0 : E) 1}
    (hf : MDifferentiableAt (𝓡 n) (𝓡 n) f x) (u : TangentSpace (𝓡 n) x) :
    fderiv ℝ (fun y : E => ‖y‖ • (f (radial v y) : E)) (x : E)
        (mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x u) =
      mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) (f x) (mfderiv (𝓡 n) (𝓡 n) f x u) := by
  set F : E → E := fun y : E => ‖y‖ • (f (radial v y) : E) with hFdef
  have hF : DifferentiableAt ℝ F (x : E) := differentiableAt_norm_smul_comp_radial v hf
  have h1 : mvfderiv (𝓡 n) (fun y : sphere (0 : E) 1 => F y) x =
      (fderiv ℝ F x).comp (mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x) := by
    ext w
    simp only [mvfderiv, Manifold.mfderiv_comp_coe_sphere (n := n) F x hF]
    rfl
  have h2 : (fun y : sphere (0 : E) 1 => F y) = ((↑) : sphere (0 : E) 1 → E) ∘ f := by
    funext p
    show ‖(p : E)‖ • (f (radial v (p : E)) : E) = _
    rw [radial_coe, norm_eq_of_mem_sphere, one_smul]
    rfl
  have h3 := Manifold.mvfderiv_comp_mfderiv
    (Manifold.mdifferentiableAt_coe_sphere (n := n) (f x)) hf
  rw [h2, h3] at h1
  exact (congrArg (fun T : TangentSpace (𝓡 n) x →L[ℝ] E => T u) h1).symm

open Manifold.SphereCone in
/-- If the differential of the self-map `f` of the unit sphere at `x` is injective, so is the
derivative at `x` of the radial extension of `f`. -/
theorem injective_fderiv_norm_smul_comp_radial (v : sphere (0 : E) 1)
    {f : sphere (0 : E) 1 → sphere (0 : E) 1} {x : sphere (0 : E) 1}
    (hf : MDifferentiableAt (𝓡 n) (𝓡 n) f x)
    (hinj : Function.Injective (mfderiv (𝓡 n) (𝓡 n) f x)) :
    Function.Injective (fderiv ℝ (fun y : E => ‖y‖ • (f (radial v y) : E)) (x : E)) := by
  set L : E →L[ℝ] E := fderiv ℝ (fun y : E => ‖y‖ • (f (radial v y) : E)) (x : E) with hL
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hxx : inner ℝ (x : E) (x : E) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  have hfx : inner ℝ (f x : E) (f x : E) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  set c : ℝ := inner ℝ (x : E) w with hc
  have ht : w - c • (x : E) ∈ (ℝ ∙ (x : E))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
      hxx, mul_one, sub_self]
  rw [← range_mvfderiv_subtypeVal (n := n) x] at ht
  obtain ⟨u, hu⟩ := ht
  have hw' : w = c • (x : E) + mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x u := by
    have : mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x u = w - c • (x : E) := hu
    rw [this]; abel
  have h1 : L w = c • (f x : E) +
      mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) (f x) (mfderiv (𝓡 n) (𝓡 n) f x u) := by
    conv_lhs => rw [hw']
    rw [map_add, map_smul, hL, fderiv_norm_smul_comp_radial_self v hf,
      fderiv_norm_smul_comp_radial_mvfderiv_coe v hf]
  have h2 : inner ℝ (f x : E)
      (mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) (f x)
        (mfderiv (𝓡 n) (𝓡 n) f x u)) = (0 : ℝ) := by
    have hmem : mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) (f x)
        (mfderiv (𝓡 n) (𝓡 n) f x u) ∈ (ℝ ∙ (f x : E))ᗮ := by
      rw [← range_mvfderiv_subtypeVal (n := n) (f x)]
      exact ⟨_, rfl⟩
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right.1 hmem)
  have hc0 : c = 0 := by
    have h3 : inner ℝ (f x : E) (L w) = c := by
      rw [h1, inner_add_right, inner_smul_right, hfx, h2, mul_one, add_zero]
    rw [hw, inner_zero_right] at h3
    exact h3.symm
  rw [hc0, zero_smul, zero_add, hw] at h1
  have h4 : mfderiv (𝓡 n) (𝓡 n) f x u = 0 := by
    apply injective_mvfderiv_subtypeVal_sphere (n := n) (f x)
    rw [← h1, map_zero]
  have hu0 : u = 0 := hinj (h4.trans (map_zero _).symm)
  rw [hw', hc0, hu0, zero_smul, zero_add, map_zero]

end Radial

section Smooth

open Manifold.SphereCone in
/-- Let `f` be a self-map of the unit sphere `Sⁿ` of `ℝⁿ⁺¹` that is continuous near `x` and
differentiable at `x` with injective differential.  Then the radial extension of `f` has local
degree one at `x` if and only if `f` preserves at `x`, in the sense of the differential, the
standard orientation of the sphere. -/
theorem isOrientationPreservingAt_norm_smul_comp_radial_iff (n : ℕ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    {f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    {x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hf : MDifferentiableAt (𝓡 n) (𝓡 n) f x) (hc : ∀ᶠ p in 𝓝 x, ContinuousAt f p)
    (hinj : Function.Injective (mfderiv (𝓡 n) (𝓡 n) f x)) :
    IsOrientationPreservingAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) =>
        ‖y‖ • (f (radial v y) : EuclideanSpace ℝ (Fin (n + 1))))
        (x : EuclideanSpace ℝ (Fin (n + 1))) ↔
      (Manifold.sphereOrientation n).PreservesAt (Manifold.sphereOrientation n) f x := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  set F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y => ‖y‖ • (f (radial v y) : EuclideanSpace ℝ (Fin (n + 1))) with hFdef
  set L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    fderiv ℝ F (x : EuclideanSpace ℝ (Fin (n + 1))) with hLdef
  have hF : HasFDerivAt F L (x : EuclideanSpace ℝ (Fin (n + 1))) :=
    (differentiableAt_norm_smul_comp_radial v hf).hasFDerivAt
  have hLx : L (x : EuclideanSpace ℝ (Fin (n + 1))) = f x :=
    fderiv_norm_smul_comp_radial_self v hf
  have hLt : ∀ u : TangentSpace (𝓡 n) x,
      mvfderiv (𝓡 n) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) (f x) (mfderiv (𝓡 n) (𝓡 n) f x u) =
      L (mvfderiv (𝓡 n) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) x u) := fun u =>
    (fderiv_norm_smul_comp_radial_mvfderiv_coe v hf u).symm
  -- the differential of `f` as a linear equivalence
  let D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := mfderiv (𝓡 n) (𝓡 n) f x
  let A₀ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.ofInjectiveEndo (D : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) hinj
  let A' : TangentSpace (𝓡 n) x ≃ₗ[ℝ] TangentSpace (𝓡 n) (f x) := A₀
  have hP : (Manifold.sphereOrientation n).PreservesAt (Manifold.sphereOrientation n) f x ↔
      0 < L.det := by
    constructor
    · rintro ⟨A, hA, hmap⟩
      exact (Manifold.map_sphereOrientation_eq_iff n x (f x) A
        (L : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) hLx
        (fun u => by rw [hA]; exact hLt u)).1
        ((Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hmap)
    · intro h
      refine ⟨A', fun u => rfl, (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_⟩
      exact (Manifold.map_sphereOrientation_eq_iff n x (f x) A'
        (L : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) hLx
        (fun u => hLt u)).2 h
  have hdet : L.det ≠ 0 := by
    intro h0
    have hker := LinearMap.bot_lt_ker_of_det_eq_zero
      (f := (L : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))) h0
    have hLinj : Function.Injective L := injective_fderiv_norm_smul_comp_radial v hf hinj
    rw [LinearMap.ker_eq_bot.2 hLinj] at hker
    exact lt_irrefl _ hker
  have hcF : ∀ᶠ y in 𝓝 (x : EuclideanSpace ℝ (Fin (n + 1))), ContinuousAt F y := by
    have hx0 : (x : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := ne_zero_of_mem_unit_sphere x
    have hr : ContinuousAt (radial v) (x : EuclideanSpace ℝ (Fin (n + 1))) :=
      (continuousOn_radial v).continuousAt (isOpen_ne.mem_nhds hx0)
    have hr' : Tendsto (radial v) (𝓝 (x : EuclideanSpace ℝ (Fin (n + 1)))) (𝓝 x) := by
      have := hr.tendsto
      rwa [radial_coe] at this
    filter_upwards [hr'.eventually hc, isOpen_ne.mem_nhds hx0] with y hy hy0
    have hry : ContinuousAt (radial v) y :=
      (continuousOn_radial v).continuousAt (isOpen_ne.mem_nhds hy0)
    exact continuous_norm.continuousAt.smul
      (continuous_subtype_val.continuousAt.comp (hy.comp hry))
  rw [hP]
  constructor
  · intro h
    rcases lt_or_gt_of_ne hdet with hneg | hpos
    · exact absurd h (not_isOrientationPreservingAt_of_hasFDerivAt hF hneg)
    · exact hpos
  · intro hpos
    exact isOrientationPreservingAt_of_hasFDerivAt hF hcF hpos

/-- Let `f` be a self-map of the unit sphere `Sⁿ` of `ℝⁿ⁺¹` that maps `U` into `V` and is
differentiable with injective differential at the points of the interior of `U`.  Then the
restriction of `f` to a map from `U` to `V` preserves orientation in the sense of the local
degree if and only if `f` preserves, in the sense of the differential, the standard orientation
of the sphere at every point of the interior of `U`. -/
theorem isOrientationPreserving_restrict_iff_forall_preservesAt (n : ℕ)
    {U V : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (hUV : MapsTo f U V)
    (hf : ∀ x ∈ interior U, MDifferentiableAt (𝓡 n) (𝓡 n) f x)
    (hinj : ∀ x ∈ interior U, Function.Injective (mfderiv (𝓡 n) (𝓡 n) f x)) :
    IsOrientationPreserving (hUV.restrict f U V) ↔
      ∀ x ∈ interior U,
        (Manifold.sphereOrientation n).PreservesAt (Manifold.sphereOrientation n) f x := by
  have hv : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
    simp
  set F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun y =>
    ‖y‖ • (f (Manifold.SphereCone.radial ⟨_, hv⟩ y) : EuclideanSpace ℝ (Fin (n + 1))) with hFdef
  have hrad : ∀ (p : U) (s : ℝ), 0 < s →
      F (s • ((p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
        EuclideanSpace ℝ (Fin (n + 1)))) =
      s • ((hUV.restrict f U V p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
        EuclideanSpace ℝ (Fin (n + 1))) :=
    fun p s hs => norm_smul_comp_radial_smul ⟨_, hv⟩ f p hs
  rw [isOrientationPreserving_iff_of_radial hrad]
  refine forall₂_congr fun x hx => ?_
  refine isOrientationPreservingAt_norm_smul_comp_radial_iff n ⟨_, hv⟩ (hf x hx) ?_ (hinj x hx)
  filter_upwards [isOpen_interior.mem_nhds hx] with p hp using (hf p hp).continuousAt

end Smooth

end Sphere
