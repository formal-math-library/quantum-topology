/-
Lifting families of bands through an embedding of a manifold with boundary.
-/
import Canon.Lemmas.Manifold.ImplantFamily
import Canon.Lemmas.Skein.BandFamilyOpens
import Canon.Lemmas.Skein.OpensRestrict

/-!
# Lifting bands

A family of bands in the image of the inside of a manifold with boundary, under an injective map
which is a local diffeomorphism there, comes from a family of bands of this manifold.

## Main results

* `Skein.IsBandFamily.exists_lift`: lifts of the bands.
* `Skein.exists_isBandFamily_lift`: lifts of their maps, if these stay in the image.
-/

open scoped Manifold ContDiff
open Set Function

namespace Skein

/-- **Bands lift** through an injective map which is a local diffeomorphism off the boundary. -/
theorem IsBandFamily.exists_lift {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {HM HX : Type*} [TopologicalSpace HM]
    [TopologicalSpace HX] {I : ModelWithCorners ℝ E HM} {I' : ModelWithCorners ℝ E' HX}
    {M X : Type*} [TopologicalSpace M] [ChartedSpace HM M] [TopologicalSpace X]
    [ChartedSpace HX X] {j : M → X} (hj : Injective j) (hint : IsOpen (I.interior M))
    (hloc : ∀ w, I.IsInteriorPoint w → IsLocalDiffeomorphAt I I' ∞ j w)
    {n : ℕ} {b : Fin n → ℝ × ℝ → X} (hb : IsBandFamily I' b)
    (hmem : ∀ i s t, |t| ≤ 1 → ∃ w, I.IsInteriorPoint w ∧ j w = b i (s, t)) :
    ∃ b' : Fin n → ℝ × ℝ → M, IsBandFamily I b' ∧
      ∀ i s t, |t| ≤ 1 → j (b' i (s, t)) = b i (s, t) := by
  let U : TopologicalSpace.Opens X :=
    ⟨j '' I.interior M, Manifold.isOpen_image_of_forall_isLocalDiffeomorphAt hint hloc⟩
  obtain ⟨c, hc, hcb⟩ := hb.exists_opens (U := U) fun i s t ht => hmem i s t ht
  obtain ⟨hsm, hper, himm, hinj, -⟩ := hc.subtype_val
  choose b' hb' hjb using fun i q => (c i q).2
  have hsm' : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b' i) := fun i q => by
    obtain ⟨Ψ, hq, heq⟩ := hloc _ (hb' i q)
    have ht : (c i q : X) ∈ Ψ.target := by rw [← hjb, heq hq]; exact Ψ.map_source hq
    refine ((Ψ.contMDiffOn_invFun.contMDiffAt (Ψ.open_target.mem_nhds ht)).comp q
      (hsm i q)).congr_of_eventuallyEq ?_
    filter_upwards [(hsm i).continuous.continuousAt.preimage_mem_nhds
      (Ψ.open_target.mem_nhds ht)] with y hy
    exact hj ((hjb i y).trans ((heq (Ψ.map_target hy)).trans (Ψ.right_inv hy)).symm)
  refine ⟨b', ⟨hsm', fun i s t => hj (by rw [hjb, hjb]; exact hper i s t), fun i s t ht => ?_,
    fun i k s t s' t' ht ht' h => hinj i k s t s' t' ht ht' ?_, fun i s t _ => hb' i _⟩,
    fun i s t ht => (hjb i _).trans (hcb i s t ht)⟩
  · have h1 : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I' (fun p => (c i p : X)) (s, t)) := himm i s t ht
    rw [show (fun p => (c i p : X)) = j ∘ b' i from funext fun q => (hjb i q).symm,
      mfderiv_comp (s, t) ((hloc _ (hb' i (s, t))).contMDiffAt.mdifferentiableAt (by norm_num))
        ((hsm' i).mdifferentiable (by norm_num) (s, t))] at h1
    exact Injective.of_comp h1
  · exact (hjb i _).symm.trans ((congrArg j h).trans (hjb k _))

/-- A family of bands whose maps stay in the image of the part off the boundary, under an
injective map which is a local diffeomorphism there, lifts. -/
theorem exists_isBandFamily_lift {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {HM HX : Type*} [TopologicalSpace HM]
    [TopologicalSpace HX] {I : ModelWithCorners ℝ E HM} {I' : ModelWithCorners ℝ E' HX}
    {M X : Type*} [TopologicalSpace M] [ChartedSpace HM M]
    [TopologicalSpace X] [ChartedSpace HX X] {j : M → X} (hj : Function.Injective j)
    (hloc : ∀ w ∉ I.boundary M, IsLocalDiffeomorphAt I I' ∞ j w)
    {n : ℕ} {b : Fin n → ℝ × ℝ → X} (hb : IsBandFamily I' b)
    (hmem : ∀ i q, ∃ w ∉ I.boundary M, j w = b i q) :
    ∃ b' : Fin n → ℝ × ℝ → M, IsBandFamily I b' ∧ ∀ i q, j (b' i q) = b i q := by
  choose b' hb' hjb using hmem
  obtain ⟨hsm, hper, himm, hinj, -⟩ := hb
  have hsm' : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b' i) := fun i q => by
    obtain ⟨Ψ, hq, heq⟩ := hloc _ (hb' i q)
    have ht : b i q ∈ Ψ.target := by rw [← hjb, heq hq]; exact Ψ.map_source hq
    refine ((Ψ.contMDiffOn_invFun.contMDiffAt (Ψ.open_target.mem_nhds ht)).comp q
      (hsm i q)).congr_of_eventuallyEq ?_
    filter_upwards [(hsm i).continuous.continuousAt.preimage_mem_nhds
      (Ψ.open_target.mem_nhds ht)] with y hy
    refine hj ?_
    rw [hjb, Function.comp_apply]
    exact ((heq (Ψ.map_target hy)).trans (Ψ.right_inv hy)).symm
  refine ⟨b', ⟨hsm', fun i s t => hj (by rw [hjb, hjb, hper]), fun i s t ht => ?_,
    fun i k s t s' t' ht ht' h => hinj i k s t s' t' ht ht' (by rw [← hjb, ← hjb, h]),
    fun i s t _ => (I.isInteriorPoint_or_isBoundaryPoint _).resolve_right (hb' i (s, t))⟩, hjb⟩
  have hjd : MDifferentiableAt I I' j (b' i (s, t)) :=
    (hloc _ (hb' i (s, t))).contMDiffAt.mdifferentiableAt (by norm_num)
  have hc := mfderiv_comp (s, t) hjd ((hsm' i).mdifferentiable (by norm_num) (s, t))
  rw [show j ∘ b' i = b i from funext fun q => hjb i q] at hc
  intro u v huv
  refine himm i s t ht ?_
  rw [hc]
  exact congrArg (mfderiv I I' j (b' i (s, t))) huv

end Skein
