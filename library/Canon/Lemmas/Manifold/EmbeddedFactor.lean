/-
Smooth functions on an embedded manifold extend to the ambient space.
-/
import Canon.Lemmas.Manifold.SubmersionChart
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Extension from embedded submanifolds

Let `e : M → W` be a smooth closed embedding with injective differentials of a manifold without
boundary in a finite-dimensional space.  Every smooth map on `M` factors smoothly through `e`.

## Main results

* `Manifold.exists_local_factor_of_injective_mfderiv`: near a point of an immersion, smooth maps
  factor smoothly.
* `Manifold.exists_contDiff_factor`: the global factorisation.
* `Manifold.contMDiff_of_comp_embedding`: smoothness of maps into the manifold is tested after
  composition with the embedding.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {e : M → W} {f : M → V}

/-- Near a point at which a smooth map to a vector space is an immersion, a smooth map factors
through it. -/
theorem exists_local_factor_of_injective_mfderiv (he : ContMDiff J 𝓘(ℝ, W) ∞ e)
    (hf : ContMDiff J 𝓘(ℝ, V) ∞ f) {p : M} (hp : Injective (mfderiv J 𝓘(ℝ, W) e p)) :
    ∃ (S : Set M) (O : Set W) (g : W → V), IsOpen S ∧ p ∈ S ∧ IsOpen O ∧ e p ∈ O ∧
      ContDiffOn ℝ ∞ g O ∧ ∀ x ∈ S, e x ∈ O ∧ g (e x) = f x := by
  have hd : HasFDerivAt (e ∘ (extChartAt J p).symm) (mfderiv J 𝓘(ℝ, W) e p : F →L[ℝ] W)
      (extChartAt J p p) := by
    have h := ((he p).mdifferentiableAt (n := ∞) (by simp)).hasMFDerivAt.2
    rw [J.range_eq_univ] at h
    exact hasFDerivWithinAt_univ.1 h
  obtain ⟨A, hA⟩ := LinearMap.exists_leftInverse_of_injective
    (mfderiv J 𝓘(ℝ, W) e p : F →L[ℝ] W).toLinearMap (LinearMap.ker_eq_bot.2 hp)
  let P : W →L[ℝ] F := LinearMap.toContinuousLinearMap A
  have hb : Bijective (fderiv ℝ ((P ∘ e) ∘ (extChartAt J p).symm) (extChartAt J p p)) := by
    rw [show (P ∘ e) ∘ (extChartAt J p).symm = P ∘ (e ∘ (extChartAt J p).symm) from rfl,
      (P.hasFDerivAt.comp _ hd).fderiv]
    have hid : ∀ v : F, P ((mfderiv J 𝓘(ℝ, W) e p : F →L[ℝ] W) v) = v := fun v =>
      congrArg (fun L : F →ₗ[ℝ] F => L v) hA
    exact ⟨fun v w h => (hid v).symm.trans (h.trans (hid w)), fun v => ⟨v, hid v⟩⟩
  obtain ⟨ψ, hpψ, -, hψ, -, hψs⟩ := exists_openPartialHomeomorph_of_bijective_fderiv
    isOpen_univ (mem_univ p) (P.contMDiff.comp he).contMDiffOn hb
  refine ⟨ψ.source, P ⁻¹' ψ.target, fun w => f (ψ.symm (P w)), ψ.open_source, hpψ,
    ψ.open_target.preimage P.continuous, ?_, ?_, fun x hx => ?_⟩
  · show P (e p) ∈ ψ.target
    rw [show P (e p) = ψ p from (hψ p hpψ).symm]
    exact ψ.map_source hpψ
  · exact contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn
      (hψs.comp P.contMDiff.contMDiffOn fun w hw => hw))
  · have hx' : ψ x = P (e x) := hψ x hx
    refine ⟨?_, ?_⟩
    · show P (e x) ∈ ψ.target
      rw [← hx']
      exact ψ.map_source hx
    · show f (ψ.symm (P (e x))) = f x
      rw [← hx', ψ.left_inv hx]

/-- **Extension from an embedded manifold.** Every smooth map on a manifold that is closedly
embedded by `e` in a finite-dimensional space is `g ∘ e` for a smooth `g`. -/
theorem exists_contDiff_factor (he : ContMDiff J 𝓘(ℝ, W) ∞ e) (hemb : IsClosedEmbedding e)
    (himm : ∀ p, Injective (mfderiv J 𝓘(ℝ, W) e p)) (hf : ContMDiff J 𝓘(ℝ, V) ∞ f) :
    ∃ g : W → V, ContDiff ℝ ∞ g ∧ ∀ x, g (e x) = f x := by
  have hconv : ∀ w : W, Convex ℝ {v : V | ∀ x, e x = w → v = f x} := fun w v hv v' hv' a b _ _ hab
      x hx => by
    rw [hv x hx, hv' x hx, ← add_smul, hab, one_smul]
  have hloc : ∀ w : W, ∃ U ∈ 𝓝 w, ∃ g : W → V, CMDiff[U] ∞ g ∧
      ∀ z ∈ U, g z ∈ {v : V | ∀ x, e x = z → v = f x} := by
    intro w
    by_cases hw : w ∈ range e
    · obtain ⟨p, rfl⟩ := hw
      obtain ⟨S, O, g, hS, hpS, hO, hpO, hg, hgS⟩ :=
        exists_local_factor_of_injective_mfderiv he hf (himm p)
      obtain ⟨O', hO', rfl⟩ := hemb.isEmbedding.isInducing.isOpen_iff.1 hS
      refine ⟨O ∩ O', (hO.inter hO').mem_nhds ⟨hpO, hpS⟩, g,
        (hg.mono inter_subset_left).contMDiffOn, fun z hz x hx => ?_⟩
      subst hx
      exact (hgS x hz.2).2
    · exact ⟨(range e)ᶜ, hemb.isClosed_range.isOpen_compl.mem_nhds hw, 0, contMDiffOn_const,
        fun z hz x hx => (hz ⟨x, hx⟩).elim⟩
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, W) (n := ⊤) hconv hloc
  exact ⟨g, g.contMDiff.contDiff, fun x => hg (e x) x rfl⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- **Smoothness into an embedded manifold**: a map into a manifold is smooth when its composite
with an embedding with injective differentials in a vector space is. -/
theorem contMDiff_of_comp_embedding [T2Space M] (he : ContMDiff J 𝓘(ℝ, W) ∞ e)
    (hemb : IsEmbedding e) (himm : ∀ p, Injective (mfderiv J 𝓘(ℝ, W) e p)) {u : N → M}
    (hu : ContMDiff I' 𝓘(ℝ, W) ∞ fun y => e (u y)) : ContMDiff I' J ∞ u := by
  intro y
  have hcont : Continuous u := hemb.isInducing.continuous_iff.2 hu.continuous
  let b : SmoothBumpFunction J (u y) := Classical.arbitrary _
  have hf : ContMDiff J 𝓘(ℝ, F) ∞ fun x => b x • extChartAt J (u y) x :=
    b.contMDiff_smul (contMDiffOn_extChartAt (x := u y))
  obtain ⟨S, O, g, hS, hyS, hO, hyO, hg, hgS⟩ :=
    exists_local_factor_of_injective_mfderiv he hf (himm (u y))
  refine contMDiffAt_iff_target.2 ⟨hcont.continuousAt, ?_⟩
  have hev : ∀ᶠ z in 𝓝 y, extChartAt J (u y) (u z) = g (e (u z)) := by
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (inter_mem (hS.mem_nhds hyS)
      b.eventuallyEq_one)] with z hz
    have hb : b (u z) = 1 := hz.2
    rw [(hgS _ hz.1).2, hb, one_smul]
  have hgat : ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, F) ∞ g (e (u y)) :=
    (hg.contDiffAt (hO.mem_nhds hyO)).contMDiffAt
  exact (hgat.comp y (hu y)).congr_of_eventuallyEq hev

end Manifold
