import Canon.Other.Proofs.HigherCategory.Bordism.SmoothFamily
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.TangentCone.Defs
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Images of fibrewise submanifolds under affine embeddings

An affine map with a linear retraction of its linear part carries fibrewise submanifolds to
fibrewise submanifolds and maps tangent cones onto tangent cones.
-/

open Set Filter
open scoped ContDiff Topology

namespace Canon.Bordism

/-- The tangent cone of an affine image is the image of the tangent cone. -/
theorem tangentConeAt_image_affine {E E' : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup E'] [Module ℝ E'] [TopologicalSpace E'] [T2Space E']
    [ContinuousSMul ℝ E] (L : E →L[ℝ] E') (r : E' →L[ℝ] E) (hr : ∀ e, r (L e) = e) (c : E')
    (A : Set E) (x : E) :
    tangentConeAt ℝ ((fun e ↦ L e + c) '' A) (L x + c) = L '' tangentConeAt ℝ A x := by
  refine Subset.antisymm (fun v hv ↦ ?_) ?_
  · obtain ⟨ι, F, hF, a, d, hd, hmem, hlim⟩ := exists_fun_of_mem_tangentConeAt hv
    have := hF
    have hd' : ∀ᶠ i in F, L (r (d i)) = d i ∧ x + r (d i) ∈ A := hmem.mono fun i hi ↦ by
      obtain ⟨y, hy, e⟩ := hi
      have e' : L y - L x = d i :=
        sub_eq_iff_eq_add'.2 (add_right_cancel (e.trans (add_right_comm _ _ _)))
      rw [← e', ← map_sub, hr]
      exact ⟨rfl, by simpa using hy⟩
    have hrlim : Tendsto (fun i ↦ a i • r (d i)) F (𝓝 (r v)) := by
      simpa only [Function.comp_def, map_smul] using (r.continuous.tendsto v).comp hlim
    refine ⟨r v, mem_tangentConeAt_of_seq F a (fun i ↦ r (d i))
      (by simpa only [Function.comp_def, map_zero] using (r.continuous.tendsto 0).comp hd)
      (hd'.mono fun i hi ↦ hi.2) hrlim, ?_⟩
    refine tendsto_nhds_unique_of_eventuallyEq ((L.continuous.tendsto _).comp hrlim) hlim
      (hd'.mono fun i hi ↦ ?_)
    simp only [Function.comp_apply, map_smul, hi.1]
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨ι, F, hF, a, d, hd, hmem, hlim⟩ := exists_fun_of_mem_tangentConeAt hv
    have := hF
    refine mem_tangentConeAt_of_seq F a (fun i ↦ L (d i))
      (by simpa only [Function.comp_def, map_zero] using (L.continuous.tendsto 0).comp hd)
      (hmem.mono fun i hi ↦ ⟨_, hi, by simp [map_add, add_right_comm]⟩)
      (by simpa only [Function.comp_def, map_smul] using (L.continuous.tendsto v).comp hlim)

variable {E E' F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace P]

omit [FiniteDimensional ℝ E] in
/-- Smoothness along fibres is unchanged by translations. -/
theorem IsSmoothAlongFibres.comp_add {f : E × P → F} {U : Set (E × P)}
    (h : IsSmoothAlongFibres f U) (c : E) :
    IsSmoothAlongFibres (fun q ↦ f (q.1 + c, q.2)) {q | (q.1 + c, q.2) ∈ U} := by
  refine ⟨fun q hq ↦ ContDiffAt.comp (g := fun e ↦ f (e, q.2)) q.1 (h.1 (q.1 + c, q.2) hq)
    (contDiffAt_id.add contDiffAt_const), fun i ↦ ?_⟩
  refine ((h.2 i).comp (t := U) (f := fun q : E × P ↦ (q.1 + c, q.2)) (by fun_prop)
    fun q hq ↦ hq).congr fun q _ ↦ ?_
  exact iteratedFDeriv_comp_add_right (f := fun e ↦ f (e, q.2)) i c q.1

/-- Translates of fibrewise submanifolds are fibrewise submanifolds. -/
theorem IsFibrewiseSubmanifold.preimage_add {d : ℕ} {S : Set (E × P)}
    (hS : IsFibrewiseSubmanifold d S) (c : E) :
    IsFibrewiseSubmanifold d {q | (q.1 + c, q.2) ∈ S} := by
  intro p hp
  obtain ⟨Φ, L, hpΦ, hL, hfst, hs, hs', hmem⟩ := hS _ hp
  let τ : E × P ≃ₜ E × P := (Homeomorph.addRight c).prodCongr (Homeomorph.refl P)
  refine ⟨OpenPartialHomeomorph.trans τ.toOpenPartialHomeomorph Φ, L, ⟨trivial, hpΦ⟩, hL,
      fun q hq ↦ hfst _ hq.2,
    (hs.comp_add c).mono fun q hq ↦ hq.2, ?_, fun q hq ↦ hmem _ hq.2⟩
  refine (hs'.add (IsSmoothAlongFibres.of_contDiff (g := fun _ ↦ -c) contDiff_const)).mono ?_
  exact fun q hq ↦ hq.1

/-- An affine embedding of fibrewise submanifolds. -/
theorem IsFibrewiseSubmanifold.image_affine {d : ℕ} {S : Set (E × P)}
    (hS : IsFibrewiseSubmanifold d S) (L : E →L[ℝ] E') (r : E' →L[ℝ] E) (hr : ∀ e, r (L e) = e)
    (c : E') : IsFibrewiseSubmanifold d ((fun q ↦ (L q.1 + c, q.2)) '' S) := by
  convert (hS.image_of_retraction L r hr).preimage_add (-c) using 1
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, by simp [Prod.map]⟩
  · rintro ⟨x, hx, e⟩
    refine ⟨x, hx, Prod.ext ?_ ?_⟩
    · have := congrArg Prod.fst e
      simp only [Prod.map_fst] at this
      simp [this]
    · exact (congrArg Prod.snd e :)

end Canon.Bordism
