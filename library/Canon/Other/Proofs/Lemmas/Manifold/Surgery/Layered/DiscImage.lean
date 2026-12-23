import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Sides
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Images of discs under open embeddings

A smooth disc inside an open set where a map is an injective local diffeomorphism is carried to a
smooth disc: the parameters are first drawn back into a neighbourhood of the closed unit disc.

## Main results

* `BoundsSmoothDiscIn.image`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- A map which is an injective local diffeomorphism on an open set about a disc carries it to a
disc. -/
theorem BoundsSmoothDiscIn.image {U S O : Set X} (h : BoundsSmoothDiscIn U S) (hO : IsOpen O)
    (hsub : U ∪ S ⊆ O) {f : X → Y} (hf : ∀ x ∈ O, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x)
    (hi : InjOn f O) {V : Set Y} (hV : MapsTo f U V) : BoundsSmoothDiscIn V (f '' S) := by
  obtain ⟨d, hd, himm, hinj, hrim, hin⟩ := h
  have hball : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, d z ∈ O := fun z hz => by
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact hsub (.inl (hin (mem_image_of_mem d (mem_ball_zero_iff.2 h))))
    · exact hsub (.inr (hrim ▸ mem_image_of_mem d (mem_sphere_zero_iff_norm.2 h)))
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    (hO.preimage hd.continuous) hball
  rw [thickening_closedBall hδ zero_le_one] at hthick
  set a : ℝ := (1 + δ / 4) ^ 2 with ha
  set b : ℝ := (1 + δ / 2) ^ 2 with hb
  have hab : a < b := by rw [ha, hb]; exact pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
  let σ : ℂ → ℂ := fun z => (1 - Real.smoothTransition ((‖z‖ ^ 2 - a) / (b - a))) • z
  have hσ : ContDiff ℝ ∞ σ :=
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _))).smul contDiff_id
  have hσin : ∀ z, d (σ z) ∈ O := fun z => by
    refine hthick (mem_ball_zero_iff.2 ?_)
    rcases le_or_gt b (‖z‖ ^ 2) with hz | hz
    · have : σ z = 0 := by
        simp [σ, Real.smoothTransition.one_of_one_le
          ((one_le_div (sub_pos.2 hab)).2 (sub_le_sub_right hz a))]
      rw [this, norm_zero]
      linarith
    · have h0 := Real.smoothTransition.nonneg ((‖z‖ ^ 2 - a) / (b - a))
      have h1 := Real.smoothTransition.le_one ((‖z‖ ^ 2 - a) / (b - a))
      calc ‖σ z‖ ≤ ‖z‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith)]
            exact mul_le_of_le_one_left (norm_nonneg z) (by linarith)
        _ < 1 + δ / 2 := lt_of_pow_lt_pow_left₀ 2 (by linarith) hz
        _ ≤ δ + 1 := by linarith
  have hid : ∀ z, ‖z‖ ≤ 1 → σ =ᶠ[𝓝 z] id := fun z hz => by
    have hz' : ‖z‖ ^ 2 < a := by
      rw [ha]; exact pow_lt_pow_left₀ (by linarith) (norm_nonneg z) two_ne_zero
    filter_upwards [(isOpen_lt (continuous_norm.pow 2) continuous_const).mem_nhds hz'] with y hy
    have hy' : ‖y‖ ^ 2 ≤ a := le_of_lt hy
    simp [σ, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hy') (sub_pos.2 hab).le)]
  have heq : ∀ z, ‖z‖ ≤ 1 → σ z = z := fun z hz => (hid z hz).eq_of_nhds
  have himg : ∀ s ⊆ Metric.closedBall (0 : ℂ) 1, (f ∘ d ∘ σ) '' s = f '' (d '' s) := fun s hs => by
    rw [← image_comp]
    exact image_congr fun z hz => by simp [heq z (mem_closedBall_zero_iff.1 (hs hz))]
  refine ⟨f ∘ d ∘ σ, fun z => (hf _ (hσin z)).contMDiffAt.comp z
    ((hd _).comp z hσ.contMDiff.contMDiffAt), fun z hz => ?_, ?_, ?_, ?_⟩
  · have he : f ∘ d ∘ σ =ᶠ[𝓝 z] f ∘ d := (hid z hz).mono fun y hy => by simp [hy]
    have hfd := hf _ (hball z (mem_closedBall_zero_iff.2 hz))
    rw [differential, he.mfderiv_eq, ← differential,
      differential_comp (hfd.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp)),
      ContinuousLinearMap.coe_comp]
    exact (bijective_differential hfd (by simp)).1.comp (himm z hz)
  · intro z hz y hy e
    simp only [comp_apply, heq z (mem_closedBall_zero_iff.1 hz),
      heq y (mem_closedBall_zero_iff.1 hy)] at e
    exact hinj hz hy (hi (hball z hz) (hball y hy) e)
  · rw [himg _ Metric.sphere_subset_closedBall, hrim]
  · rw [himg _ Metric.ball_subset_closedBall]
    rintro _ ⟨x, hx, rfl⟩
    exact hV (hin hx)

/-- A map injective and locally diffeomorphic near disjoint discs carries them to disjoint
discs. -/
theorem BoundDisjointDiscsIn.image {n : ℕ} {U O : Set X} {S : Fin n → Set X}
    (h : BoundDisjointDiscsIn U S) (hO : IsOpen O) (hU : U ⊆ O) (hS : ∀ i, S i ⊆ O) {f : X → Y}
    (hf : ∀ x ∈ O, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) (hi : InjOn f O) {V : Set Y}
    (hV : MapsTo f U V) : BoundDisjointDiscsIn V fun i => f '' S i := by
  obtain ⟨W, hW, hS'⟩ := h
  refine ⟨fun i => f '' (W i ∩ O), fun i j hij => ?_, fun i => ⟨?_, ?_⟩⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact disjoint_left.1 (hW hij) ha.1 (hi hb.2 ha.2 hab ▸ hb.1)
  · exact image_mono (subset_inter (hS' i).1 (hS i))
  · exact (hS' i).2.image hO (union_subset (inter_subset_left.trans hU) (hS i)) hf hi
      fun q hq => ⟨hV hq.1, mem_image_of_mem f ⟨hq.2, hU hq.1⟩⟩

end Canon
