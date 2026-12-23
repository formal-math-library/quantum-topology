/-
Affine reparametrisations of holomorphic curves on the plane and the half plane.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Setting
import Canon.Lemmas.FloerAnalysis.CPT.Ambient
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Affine reparametrisations

Translations and positive rescalings `ζ ↦ c + r • ζ` preserve the equation; they multiply the
derivatives of order `k` by `r ^ k` and preserve the energy.  The sides need only agree on the
domain: a small square about an interior point of the half plane may be read on the plane, and a
bounded piece of either side in the strip `[0, 1] × ℝ`.

## Main results

* `IsHolomorphicOn.comp_affine`: the reparametrised curve.
* `iteratedFDerivWithin_comp_affine`, `energyDensity_comp_affine`, `energyOn_comp_affine`.
* `IsHolomorphicOn.isStripSolution`, `IsHolomorphicOn.of_isStripSolution`: pieces in the strip.
-/

open Set Filter Metric MeasureTheory FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal Pointwise

noncomputable section

namespace Symplectic.GromovCompactness

/-- The reparametrisation `ζ ↦ c + r • ζ` of the plane. -/
def affineMap (c : ℝ × ℝ) (r : ℝ) (ζ : ℝ × ℝ) : ℝ × ℝ := c + r • ζ

variable {c : ℝ × ℝ} {r : ℝ} {ζ z : ℝ × ℝ}

@[simp] theorem affineMap_apply : affineMap c r ζ = c + r • ζ := rfl

/-- An affine reparametrisation is smooth. -/
theorem contDiff_affineMap {n : WithTop ℕ∞} : ContDiff ℝ n (affineMap c r) :=
  contDiff_const.add (contDiff_id.const_smul r)

/-- Its derivative is multiplication by `r`. -/
theorem hasFDerivAt_affineMap :
    HasFDerivAt (affineMap c r) (r • ContinuousLinearMap.id ℝ (ℝ × ℝ)) ζ :=
  ((hasFDerivAt_id ζ).const_smul r).const_add c

/-- It multiplies distances by `r`. -/
theorem dist_affineMap (hr : 0 ≤ r) (ζ ζ' : ℝ × ℝ) :
    dist (affineMap c r ζ) (affineMap c r ζ') = r * dist ζ ζ' := by
  simp only [affineMap, dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_nonneg hr]

/-- For `r ≠ 0` it is a homeomorphism. -/
def affineHomeomorph (c : ℝ × ℝ) (hr : r ≠ 0) : ℝ × ℝ ≃ₜ ℝ × ℝ :=
  (Homeomorph.smulOfNeZero r hr).trans (Homeomorph.addLeft c)

theorem coe_affineHomeomorph (hr : r ≠ 0) : ⇑(affineHomeomorph c hr) = affineMap c r := rfl

/-- The image of a square. -/
theorem affineMap_image_closedBall (hr : 0 < r) (p : ℝ × ℝ) (R : ℝ) :
    affineMap c r '' closedBall p R = closedBall (affineMap c r p) (r * R) := by
  rw [show affineMap c r = (fun z => c +ᵥ z) ∘ fun ζ => r • ζ from rfl, image_comp, image_smul,
    smul_closedBall' hr.ne', Real.norm_eq_abs, abs_of_pos hr, image_vadd, vadd_closedBall]
  rfl

/-- The preimage of a square. -/
theorem affineMap_mem_closedBall (hr : 0 < r) {p : ℝ × ℝ} {R : ℝ} :
    affineMap c r ζ ∈ closedBall (affineMap c r p) (r * R) ↔ ζ ∈ closedBall p R := by
  rw [mem_closedBall, mem_closedBall, dist_affineMap hr.le, mul_le_mul_iff_of_pos_left hr]

/-- Sides that agree on an open set after an affine map have interiors that agree there. -/
theorem mem_interior_affineMap_iff (hr : r ≠ 0) {S S' D' : Set (ℝ × ℝ)} (hD' : IsOpen D')
    (h : ∀ ζ ∈ D', affineMap c r ζ ∈ S ↔ ζ ∈ S') (hζ : ζ ∈ D') :
    affineMap c r ζ ∈ interior S ↔ ζ ∈ interior S' := by
  rw [← mem_preimage, ← coe_affineHomeomorph hr, Homeomorph.preimage_interior,
    mem_interior_iff_mem_nhds, mem_interior_iff_mem_nhds, coe_affineHomeomorph]
  refine ⟨fun hS => ?_, fun hS => ?_⟩
  · filter_upwards [hS, hD'.mem_nhds hζ] with x hx hxD using (h x hxD).1 hx
  · filter_upwards [hS, hD'.mem_nhds hζ] with x hx hxD using (h x hxD).2 hx

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The derivatives of a map after an affine reparametrisation. -/
theorem iteratedFDerivWithin_comp_affine (hr : r ≠ 0) {S S' D' : Set (ℝ × ℝ)} (hD' : IsOpen D')
    (h : ∀ ζ ∈ D', affineMap c r ζ ∈ S ↔ ζ ∈ S') (hS : UniqueDiffOn ℝ S) (f : ℝ × ℝ → W)
    (hζ : ζ ∈ D') (hζS : ζ ∈ S') (k : ℕ) :
    iteratedFDerivWithin ℝ k (f ∘ affineMap c r) S' ζ =
      r ^ k • iteratedFDerivWithin ℝ k f S (affineMap c r ζ) := by
  let g : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr)
  have hg : ∀ x, g x = r • x := fun x => rfl
  have hset : S' =ᶠ[𝓝 ζ] g ⁻¹' ((fun z => c + z) ⁻¹' S) :=
    eventuallyEq_set.2 (by
      filter_upwards [hD'.mem_nhds hζ] with x hx using (h x hx).symm)
  have hu : UniqueDiffOn ℝ ((fun z => c + z) ⁻¹' S) := by
    rw [show (fun z => c + z) ⁻¹' S = (fun z => -c + z) '' S by simp [image_add_left]]
    exact hS.image (fun x _ => ((hasFDerivAt_id x).const_add (-c)).hasFDerivWithinAt)
      fun x _ => Function.Surjective.denseRange fun y => ⟨y, rfl⟩
  have hmem : g ζ ∈ (fun z => c + z) ⁻¹' S := (h ζ hζ).2 hζS
  rw [iteratedFDerivWithin_congr_set hset, show f ∘ affineMap c r = (fun z => f (c + z)) ∘ g from
    rfl, g.iteratedFDerivWithin_comp_right _ hu hmem k, iteratedFDerivWithin_comp_add_left]
  have hvadd : c +ᵥ (fun z => c + z) ⁻¹' S = S := by
    ext x
    simp [mem_vadd_set_iff_neg_vadd_mem]
  rw [hvadd]
  ext v
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    smul_apply, hg, ← affineMap_apply]
  exact (iteratedFDerivWithin ℝ k f S (c + r • ζ)).map_smul_univ (fun _ => r) v |>.trans (by simp)

/-- The first derivative of a map after an affine reparametrisation. -/
theorem fderivWithin_comp_affine (hr : r ≠ 0) {S S' D' : Set (ℝ × ℝ)} (hD' : IsOpen D')
    (h : ∀ ζ ∈ D', affineMap c r ζ ∈ S ↔ ζ ∈ S') (hS : UniqueDiffOn ℝ S) (hS' : UniqueDiffOn ℝ S')
    (f : ℝ × ℝ → W) (hζ : ζ ∈ D') (hζS : ζ ∈ S') (x : ℝ × ℝ) :
    fderivWithin ℝ (f ∘ affineMap c r) S' ζ x =
      r • fderivWithin ℝ f S (affineMap c r ζ) x := by
  have h1 := congrArg (fun F => F fun _ => x)
    (iteratedFDerivWithin_comp_affine hr hD' h hS f hζ hζS 1)
  simp only [smul_apply, pow_one] at h1
  rwa [iteratedFDerivWithin_one_apply (hS' ζ hζS),
    iteratedFDerivWithin_one_apply (hS _ ((h ζ hζ).2 hζS))] at h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {L : Set X}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {S S' D D' : Set (ℝ × ℝ)} {v : ℝ × ℝ → X}

/-- **Reparametrisation.**  A curve after `ζ ↦ c + r • ζ` is a curve on every open set that this
maps into the domain and on which it carries the one side to the other. -/
theorem IsHolomorphicOn.comp_affine (hv : IsHolomorphicOn L J S D v) (hr : r ≠ 0)
    (hD' : IsOpen D') (hmaps : MapsTo (affineMap c r) D' D)
    (h : ∀ ζ ∈ D', affineMap c r ζ ∈ S ↔ ζ ∈ S') :
    IsHolomorphicOn L J S' D' (v ∘ affineMap c r) := by
  have hmem : MapsTo (affineMap c r) (D' ∩ S') (D ∩ S) := fun x hx =>
    ⟨hmaps hx.1, (h x hx.1).2 hx.2⟩
  refine ⟨hD', hv.contMDiffOn.comp contDiff_affineMap.contMDiff.contMDiffOn hmem,
    fun z hz => ?_, fun z hz hzi => hv.edge _ (hmem hz) fun hi => hzi
      ((mem_interior_affineMap_iff hr hD' h hz.1).1 hi)⟩
  set p := affineMap c r z
  have hp : p ∈ D ∩ interior S :=
    ⟨hmaps hz.1, (mem_interior_affineMap_iff hr hD' h hz.1).2 hz.2⟩
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v p :=
    (hv.contMDiffOn.contMDiffAt (inter_mem (hv.isOpen.mem_nhds hp.1)
      (mem_interior_iff_mem_nhds.1 hp.2))).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp z hd
    ((contDiff_affineMap (n := ∞) (c := c) (r := r)).contMDiff.mdifferentiableAt (by simp))
  have ha : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (affineMap c r) z =
      r • ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    rw [mfderiv_eq_fderiv]; exact hasFDerivAt_affineMap.fderiv
  rw [hcomp, ha]
  show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v p (r • ((1 : ℝ), (0 : ℝ))) +
    J (v p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v p (r • ((0 : ℝ), (1 : ℝ)))) = 0
  have hl := fun x : ℝ × ℝ => (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v p).map_smul r x
  refine (congrArg₂ (· + ·) (hl _) ((congrArg _ (hl _)).trans ((J (v p)).map_smul r _))).trans ?_
  rw [← smul_add, hv.equation p hp, smul_zero]

/-- A curve on a smaller open set. -/
theorem IsHolomorphicOn.mono (hv : IsHolomorphicOn L J S D v) (hD' : IsOpen D') (hsub : D' ⊆ D) :
    IsHolomorphicOn L J S D' v where
  isOpen := hD'
  contMDiffOn := hv.contMDiffOn.mono (inter_subset_inter_left _ hsub)
  equation z hz := hv.equation z ⟨hsub hz.1, hz.2⟩
  edge z hz := hv.edge z ⟨hsub hz.1, hz.2⟩

/-- The interior of the strip. -/
theorem interior_strip : interior (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) = Ioo 0 1 ×ˢ univ := by
  rw [interior_prod_eq, interior_Icc, interior_univ]

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- A curve is a solution on the strip where its side is the strip and the far edge is not met. -/
theorem IsHolomorphicOn.isStripSolution
    (hv : IsHolomorphicOn L J (Icc (0 : ℝ) 1 ×ˢ univ) D v) (h1 : ∀ t : ℝ, ((1 : ℝ), t) ∉ D) :
    IsStripSolution L (∅ : Set X) (fun _ => J) D v where
  isOpen := hv.isOpen
  contMDiffOn := hv.contMDiffOn
  equation z hz := hv.equation z ⟨hz.1, by rw [interior_strip]; exact hz.2⟩
  edge_zero t ht := hv.edge _ ⟨ht, left_mem_Icc.2 zero_le_one, mem_univ t⟩
    (by simp [interior_strip])
  edge_one t ht := absurd ht (h1 t)

/-- A solution on the strip that does not meet the far edge is a curve there. -/
theorem IsHolomorphicOn.of_isStripSolution
    (hv : IsStripSolution L (∅ : Set X) (fun _ => J) D v) :
    IsHolomorphicOn L J (Icc (0 : ℝ) 1 ×ˢ univ) D v where
  isOpen := hv.isOpen
  contMDiffOn := hv.contMDiffOn
  equation z hz := hv.equation z ⟨hz.1, by rw [← interior_strip]; exact hz.2⟩
  edge z hz hzi := by
    obtain ⟨s, t⟩ := z
    rcases eq_or_lt_of_le hz.2.1.1 with h0 | h0
    · subst h0; exact hv.edge_zero t hz.1
    rcases eq_or_lt_of_le hz.2.1.2 with h2 | h2
    · subst h2; exact absurd (hv.edge_one t hz.1) (Set.notMem_empty _)
    · rw [interior_strip] at hzi
      exact absurd ⟨⟨h0, h2⟩, mem_univ t⟩ hzi

variable {Ω : X → W →L[ℝ] W →L[ℝ] ℝ} {e : X → W}

omit [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The density of the energy after a reparametrisation. -/
theorem energyDensity_comp_affine (hr : r ≠ 0) (hD' : IsOpen D')
    (h : ∀ ζ ∈ D', affineMap c r ζ ∈ S ↔ ζ ∈ S') (hS : UniqueDiffOn ℝ S)
    (hS' : UniqueDiffOn ℝ S') (hζ : ζ ∈ D') (hζS : ζ ∈ S') :
    energyDensity Ω e S' (v ∘ affineMap c r) ζ =
      r ^ 2 * energyDensity Ω e S v (affineMap c r ζ) := by
  simp only [energyDensity, ← Function.comp_assoc,
    fderivWithin_comp_affine hr hD' h hS hS' (e ∘ v) hζ hζS, Function.comp_apply, map_smul,
    smul_apply, smul_eq_mul]
  ring

omit [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- **The energy does not see a reparametrisation.** -/
theorem energyOn_comp_affine (hr : 0 < r) (hD' : IsOpen D')
    (h : ∀ ζ ∈ D', affineMap c r ζ ∈ S ↔ ζ ∈ S') (hS : UniqueDiffOn ℝ S)
    (hS' : UniqueDiffOn ℝ S') (hSm : MeasurableSet S') {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    (hAD : A ⊆ D') :
    energyOn Ω e S' (v ∘ affineMap c r) A = energyOn Ω e S v (affineMap c r '' A) := by
  have himage : affineMap c r '' (S' ∩ A) = S ∩ affineMap c r '' A := by
    ext x
    constructor
    · rintro ⟨y, ⟨hy, hyA⟩, rfl⟩
      exact ⟨(h y (hAD hyA)).2 hy, y, hyA, rfl⟩
    · rintro ⟨hx, y, hyA, rfl⟩
      exact ⟨y, ⟨(h y (hAD hyA)).1 hx, hyA⟩, rfl⟩
  have hinj : InjOn (affineMap c r) (S' ∩ A) :=
    (coe_affineHomeomorph (c := c) hr.ne' ▸ (affineHomeomorph c hr.ne').injective).injOn
  unfold energyOn
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [← himage, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hSm.inter hA)
    (fun x _ => hasFDerivAt_affineMap.hasFDerivWithinAt) hinj]
  refine setLIntegral_congr_fun (hSm.inter hA) fun x hx => ?_
  rw [energyDensity_comp_affine hr.ne' hD' h hS hS' (hAD hx.2) hx.1,
    ENNReal.ofReal_mul (sq_nonneg r)]
  congr 2
  simp [ContinuousLinearMap.det, LinearMap.det_smul, abs_of_nonneg (sq_nonneg r)]

end Symplectic.GromovCompactness
