/-
The flow of a field that depends on time carries the moving sets to which the field is tangent.
-/
import Canon.Lemmas.Analysis.FlowInvariance
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.Manifold.SupportedFamily
import Canon.Lemmas.Manifold.TangentBundleModelSpaceMk
import Canon.Lemmas.Manifold.TimeField
import Canon.Lemmas.Manifold.TimeFlow

/-!
# Moving sets carried by a flow

A smooth field on a vector space that depends on time and has compact support has a flow, a family
of diffeomorphisms with compact support.  It carries along every closed moving set to which the
field is tangent.

## Main results

* `Manifold.exists_supportedFamily_of_field`: the flow.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : ℝ × E → E} {K : Set (ℝ × E)} {O : Set E}

/-- **The flow of a field with compact support** that depends on time.  Let `S` be a closed set of
points of space at certain times, and let a curve in `S` that follows the field start at each of its
points, in both directions of the time.  Then the flow carries the points of `S` at the time `0` to
those at other times. -/
theorem exists_supportedFamily_of_field (hV : ContDiff ℝ ∞ V) (hK : IsCompact K)
    (h0 : ∀ q ∉ K, V q = 0) (hO : ∀ q ∈ K, q.2 ∈ O) :
    ∃ Θ : ℝ → E → E, IsSupportedFamily O Θ ∧ ∀ S : Set (ℝ × E), IsClosed S →
      (∀ q ∈ S, ∃ γ : ℝ → E, γ q.1 = q.2 ∧ HasDerivAt γ (V q) q.1 ∧ ∀ᶠ s in 𝓝 q.1, (s, γ s) ∈ S) →
        ∀ t x, (t, Θ t x) ∈ S ↔ (0, x) ∈ S := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hV' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ V := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hV.contMDiff
  have hW := contMDiff_timeField_of_snd (U := V) (contMDiffOn_univ.1
    (contMDiffOn_tangentBundle_modelSpace_mk_iff.2 ⟨contMDiff_snd.contMDiffOn, hV'.contMDiffOn⟩)) 1
  obtain ⟨ψ, hψ, hψW, hψf⟩ := exists_isotopy_of_timeField hW (fun _ => rfl)
    (hK.image continuous_snd) fun p hp => h0 p fun h => hp ⟨p, h, rfl⟩
  have hd (x : E) (t : ℝ) : HasDerivAt (fun t => ψ t x) (V (t, ψ t x)) t := by
    have h1 := (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (t, ψ t x)).comp t (hψW x t)
    rw [hasMFDerivAt_iff_hasFDerivAt] at h1
    have h2 : HasFDerivAt (fun t => ψ t x) ((1 : ℝ →L[ℝ] ℝ).smulRight (V (t, ψ t x))) t :=
      h1.congr_fderiv (ContinuousLinearMap.ext fun c => rfl)
    exact h2.hasDerivAt.congr_deriv (by simp)
  have hs : ∀ {f : ℝ × E → E}, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ f → ContDiff ℝ ∞ f :=
    fun h => by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
      exact h.contDiff
  obtain ⟨C, hC⟩ := hV.lipschitzWith_of_hasCompactSupport (HasCompactSupport.intro hK h0) (by simp)
  refine ⟨fun t x => ψ t x, ⟨hs hψ.1, fun x => congrArg (· x) hψ.2.1, ⟨fun t x => (ψ t).symm x,
    hs fun q => contMDiffAt_symm_family hψ.1 BoundarylessManifold.isInteriorPoint, fun t x =>
      ⟨(ψ t).symm_apply_apply x, (ψ t).apply_symm_apply x⟩⟩, Prod.snd '' K,
    hK.image continuous_snd, image_subset_iff.2 hO, fun t x hx =>
      hψf x (fun t => h0 (t, x) fun h => hx ⟨_, h, rfl⟩) t⟩, fun S hS hSV t x => ?_⟩
  have hψ0 : ψ 0 x = x := congrArg (· x) hψ.2.1
  have hl : ∀ c a r : ℝ, HasDerivAt (fun r => a + c * r) c r := fun c a r => by
    simpa using ((hasDerivAt_id r).const_mul c).const_add a
  -- a solution that meets `S` stays there, in both directions of the time
  have key : ∀ a b : ℝ, (a, ψ a x) ∈ S → (b, ψ b x) ∈ S := fun a b ha => by
    set c := b - a with hc
    have h := FlowInvariance.mem_of_subtangent (v := fun q => c • ((1 : ℝ), V q))
      ((lipschitzWith_smul c).comp ((LipschitzWith.const (1 : ℝ)).prodMk hC)) hS (fun q hq => ?_)
      (x := fun r => (a + c * r, ψ (a + c * r) x)) (T := 1) ?_ ?_ (by simpa using ha) 1
      ⟨zero_le_one, le_rfl⟩
    · simpa [hc] using h
    · obtain ⟨γ, hγ, hγd, hγS⟩ := hSV q hq
      have h1 : q.1 + c * 0 = q.1 := by ring
      refine ⟨fun r => (q.1 + c * r, γ (q.1 + c * r)), Prod.ext h1 (by simpa [h1] using hγ), ?_, ?_⟩
      · have h2 := (hl c q.1 0).continuousAt.tendsto
        rw [h1] at h2
        exact (h2.mono_left nhdsWithin_le_nhds).eventually hγS
      · rw [← h1] at hγd
        simpa using ((hl c q.1 0).prodMk (hγd.scomp 0 (hl c q.1 0))).hasDerivWithinAt
    all_goals
      have hx : ∀ r, HasDerivAt (fun r => (a + c * r, ψ (a + c * r) x))
          (c • ((1 : ℝ), V (a + c * r, ψ (a + c * r) x))) r := fun r => by
        simpa using (hl c a r).prodMk ((hd x (a + c * r)).scomp r (hl c a r))
    · exact fun r _ => (hx r).continuousAt.continuousWithinAt
    · exact fun r _ => (hx r).hasDerivWithinAt
  exact ⟨fun h => by simpa [hψ0] using key t 0 h, fun h => key 0 t (by simpa [hψ0] using h)⟩

end Manifold
