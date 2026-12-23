/-
Combinations of complex functions on a surface with regular zeros.
-/
import Canon.Lemmas.Skein.Homotopy.MeetingGeneric
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Generic combinations of functions on a surface

Almost every combination of complex functions on a surface, one of them without zeros, added to a
given function has only zeros with an invertible derivative.

## Main results

* `Manifold.ae_injective_mfderiv_combination`
-/

open MeasureTheory Set Topology
open scoped ContDiff Manifold

namespace Manifold

variable {D ι : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℝ, ℂ) ∞ D] [Fintype ι]

/-- **Almost all combinations** of functions have regular zeros where one of the functions has none.
-/
theorem ae_injective_mfderiv_combination {N : Set D} (hN : IsOpen N) {z₀ : D}
    (hz₀ : N ⊆ (chartAt ℂ z₀).source) {f : D → ℂ} {g : ι → D → ℂ}
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f N) (hg : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (g i) N)
    {i₀ : ι} (h0 : ∀ z ∈ N, g i₀ z ≠ 0) :
    ∀ᵐ c : ι → ℂ, ∀ z ∈ N, f z + ∑ i, c i * g i z = 0 →
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => f z + ∑ i, c i * g i z) z) := by
  classical
  set e := chartAt ℂ z₀
  let W := e.target ∩ e.symm ⁻¹' N
  have hW : IsOpen W := e.isOpen_inter_preimage_symm hN
  have hr {r : D → ℂ} (hr : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ r N) :
      ContDiffOn ℝ 1 (fun ζ => r (e.symm ζ)) W := by
    have h := (hr.comp (t := N) ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := z₀)).mono
      inter_subset_left) fun ζ (hζ : ζ ∈ W) => hζ.2).contDiffOn
    exact h.of_le (by simp)
  let G (p : (ι → ℂ) × ℂ) : ℂ := f (e.symm p.2) + ∑ i, p.1 i * g i (e.symm p.2)
  have hG : ContDiffOn ℝ 1 G (univ ×ˢ W) :=
    ((hr hf).comp contDiff_snd.contDiffOn fun p hp => hp.2).add (ContDiffOn.sum fun i _ =>
      ((contDiff_apply ℝ ℂ i).comp contDiff_fst).contDiffOn.mul
        ((hr (hg i)).comp contDiff_snd.contDiffOn fun p hp => hp.2))
  have hsurj (p : (ι → ℂ) × ℂ) (hp : p ∈ univ ×ˢ W) : Function.Surjective (fderiv ℝ G p) := by
    let y' (y : ℂ) : ℂ := y / g i₀ (e.symm p.2)
    refine fun y => ⟨(Pi.single i₀ (y' y), 0), Skein.Homotopy.fderiv_apply_eq_of_hasDerivAt_line
      ((hG.contDiffAt ((isOpen_univ.prod hW).mem_nhds hp)).differentiableAt one_ne_zero) ?_⟩
    have h2 (ε : ℝ) : G (p + ε • (Pi.single i₀ (y' y), 0)) = G p + ε • y := by
      simp only [G, Prod.snd_add, Prod.smul_snd, smul_zero, add_zero, Prod.fst_add, Prod.smul_fst,
        Pi.add_apply, Pi.smul_apply, add_mul, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single_of_mem
        (f := fun i => ε • (Pi.single i₀ (y' y) : ι → ℂ) i * g i (e.symm p.2))
        i₀ (Finset.mem_univ _) fun i _ hi => by rw [Pi.single_eq_of_ne hi, smul_zero, zero_mul],
        Pi.single_eq_same, smul_mul_assoc, div_mul_cancel₀ _ (h0 _ hp.2.2), add_assoc]
    simp only [h2]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add (G p)
  filter_upwards [ParamTransversality.ae_injective_fderiv_inr_of_surjective (volume :
    Measure (ι → ℂ)) (isOpen_univ.prod hW) hG rfl fun p hp _ => hsurj p hp] with c hc z hz h
  have hez : e.symm (e z) = z := e.left_inv (hz₀ hz)
  have hζ : e z ∈ W := ⟨e.map_source (hz₀ hz), by rwa [mem_preimage, hez]⟩
  have hinj := hc (e z) ⟨mem_univ _, hζ⟩ (by simpa only [G, hez] using h)
  set F : D → ℂ := fun z => f z + ∑ i, c i * g i z
  have hF : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F (e.symm (e z)) := by
    rw [hez]
    exact ((hf.contMDiffAt (hN.mem_nhds hz)).add (contMDiffAt_finsetSum fun i _ =>
      (ContinuousLinearMap.mul ℝ ℂ (c i)).contMDiff.contMDiffAt.comp z
        ((hg i).contMDiffAt (hN.mem_nhds hz)))).mdifferentiableAt (by simp)
  let A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm (e z)
  let B : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F (e.symm (e z))
  have h1 : HasFDerivAt (F ∘ e.symm) (B.comp A) (e z) :=
    (hF.hasMFDerivAt.comp (e z) (((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞)
      (x := z₀)).contMDiffAt (e.open_target.mem_nhds hζ.1)).mdifferentiableAt
        (by simp)).hasMFDerivAt).hasFDerivAt
  have h2 : HasFDerivAt (F ∘ e.symm) ((fderiv ℝ G (c, e z)).comp
      (ContinuousLinearMap.inr ℝ (ι → ℂ) ℂ)) (e z) :=
    ((hG.contDiffAt ((isOpen_univ.prod hW).mem_nhds ⟨mem_univ _, hζ⟩)).differentiableAt
      one_ne_zero).hasFDerivAt.comp (e z) (hasFDerivAt_prodMk_right c (e z))
  rw [← h1.unique h2] at hinj
  have hA : Function.Surjective A :=
    LinearMap.surjective_of_injective (f := A.toLinearMap) (Function.Injective.of_comp hinj)
  have hB : Function.Injective B := fun x y hxy => by
    obtain ⟨x, rfl⟩ := hA x
    obtain ⟨y, rfl⟩ := hA y
    rw [hinj hxy]
  have h3 := hB
  rw [show B = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F (e.symm (e z)) from rfl, hez] at h3
  exact h3

end Manifold
