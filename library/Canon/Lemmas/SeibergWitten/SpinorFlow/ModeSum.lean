/-
Sums of zero modes of vortices along closed orbits.
-/
import Canon.Lemmas.SeibergWitten.SpinorFlow.LinePart

/-!
# Sums of zero modes

For fields `m i j` on the planes in several tubes, loops `b i j` in the plane give the sum of the
multiples `b i j m i j` in the tubes. If the fields are orthonormal this is an isometry, and the
parts of a field along the `m i j` are its adjoint.

## Main definitions

* `SeibergWitten.VortexLine.modeField`: the sum.
* `SeibergWitten.VortexLine.modePart`: the parts.

## Main results

* `SeibergWitten.VortexLine.modePart_modeField`: the parts of the sum.
* `SeibergWitten.VortexLine.inner_modePart`: they are adjoint.
* `SeibergWitten.VortexLine.norm_modeField`: the sum is an isometry.
-/

open Complex MeasureTheory FurtherProofs.MonopoleKnot
open EmbeddedContact.Ends (loops)
open FarTopology.InstantonClosed (FrameFields)
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}

namespace LinearTube

variable (T : LinearTube e) (ρ : ℝ) {m m' : ℂ → EuclideanSpace ℂ (Fin 2)}
  {hm : ContDiff ℝ ∞ m} {hm' : ContDiff ℝ ∞ m'}

/-- The part of a multiple of `m` along `m'` in the same tube. -/
theorem loopPart_loopField (hρ : 0 < ρ) (b : loops) (t : ℝ) :
    (T.loopPart ρ he hm' (T.loopField ρ he hm b) : ℝ → ℂ) t =
      (T.period * ∫ z, T.cutoff (z / ρ) ^ 2 • inner ℂ (m' z) (m z)) * (b : ℝ → ℂ) t := by
  have h (z : ℂ) : inner ℂ (m' z) (T.cutoff (z / ρ) • firstPart (T.pull
      (T.loopField ρ he hm b) (T.period * t, z / ρ))) =
      (ρ * (b : ℝ → ℂ) t) * (T.cutoff (z / ρ) ^ 2 • inner ℂ (m' z) (m z)) := by
    by_cases hz : ‖z / (ρ : ℂ)‖ < T.radius
    · rw [T.pull_apply hz, T.loopField_apply ρ hz, mul_div_cancel₀ _ (ofReal_ne_zero.2 hρ.ne'),
        mul_div_cancel_left₀ _ T.period_pos.ne', firstPart_firstPair, smul_smul,
        inner_smul_right_eq_smul, inner_smul_right, real_smul, real_smul]
      push_cast
      ring
    · rw [T.cutoff_eq_zero (by linarith [not_lt.1 hz, T.radius_pos]), zero_smul, inner_zero_right,
        zero_pow two_ne_zero, zero_smul, mul_zero]
  rw [T.loopPart_eq ρ hρ]
  simp only [h]
  rw [integral_const_mul, real_smul]
  have : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  push_cast
  field_simp

omit [T2Space Y] in
/-- Fields off the tube have no parts in it. -/
theorem loopPart_eq_zero {V : FrameFields he SpinorPair} (h : ∀ y ∈ T.image T.radius, V y = 0) :
    T.loopPart ρ he hm V = 0 := by
  refine Subtype.ext (funext fun t => ?_)
  have h1 (z : ℂ) : T.pull V (T.period * t, z) = 0 := by
    by_cases hz : ‖z‖ < T.radius
    · rw [T.pull_apply hz]
      exact h _ ⟨_, hz, rfl⟩
    · exact Set.indicator_of_notMem (s := {p : ℝ × ℂ | ‖p.2‖ < T.radius}) hz _
  rw [loopPart_apply]
  simp only [h1, firstPart_zero, smul_zero, inner_zero_right, integral_zero]
  rfl

end LinearTube

variable {ι : Type*} [Fintype ι] (T : ι → LinearTube e) (ρ : ℝ) {n : ι → ℕ}
  {m : ∀ i, Fin (n i) → ℂ → EuclideanSpace ℂ (Fin 2)} (c : ∀ i, Fin (n i) → ℝ)

variable (he) in
/-- The sum of the multiples of fields on the planes in several tubes. -/
def modeField (hm : ∀ i j, ContDiff ℝ ∞ (m i j)) :
    (PiLp 2 fun _ : (i : ι) × Fin (n i) => loops) →ₗ[ℝ] FrameFields he SpinorPair :=
  ∑ s, c s.1 s.2 • (T s.1).loopField ρ he (hm s.1 s.2) ∘ₗ (PiLp.projₗ 2 _ s)

variable (he) in
/-- The parts along fields on the planes in several tubes. -/
def modePart (hm : ∀ i j, ContDiff ℝ ∞ (m i j)) :
    FrameFields he SpinorPair →ₗ[ℝ] PiLp 2 fun _ : (i : ι) × Fin (n i) => loops :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ
    LinearMap.pi fun s => c s.1 s.2 • (T s.1).loopPart ρ he (hm s.1 s.2)

variable {hm : ∀ i j, ContDiff ℝ ∞ (m i j)} {T}

theorem modeField_apply (b : PiLp 2 fun _ : (i : ι) × Fin (n i) => loops) :
    modeField he T ρ c hm b =
      ∑ i, ∑ j, c i j • (T i).loopField ρ he (hm i j) (b ⟨i, j⟩) := by
  rw [modeField, LinearMap.sum_apply, Fintype.sum_sigma]
  rfl

omit [Fintype ι] [T2Space Y] in
theorem modePart_apply (V : FrameFields he SpinorPair) (i : ι) (j : Fin (n i)) :
    modePart he T ρ c hm V ⟨i, j⟩ = c i j • (T i).loopPart ρ he (hm i j) V := rfl

omit [T2Space Y] in
/-- The parts of a sum of fields in disjoint tubes. -/
theorem modePart_sum
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    {V : ∀ i, Fin (n i) → FrameFields he SpinorPair}
    (hV : ∀ i j, ∀ y ∉ (T i).image (T i).radius, V i j y = 0) (i : ι) (j : Fin (n i)) :
    modePart he T ρ c hm (∑ i, ∑ j, c i j • V i j) ⟨i, j⟩ =
      ∑ k, (c i j * c i k) • (T i).loopPart ρ he (hm i j) (V i k) := by
  rw [modePart_apply, map_sum, Finset.sum_eq_single i (fun i' _ h => ?_)
    fun h => absurd (Finset.mem_univ i) h]
  · rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_smul]
  · rw [map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_smul, (T i).loopPart_eq_zero, smul_zero]
    exact fun y hy => hV i' k y (Set.disjoint_left.1 (hd h.symm) hy)

/-- The parts are those of the sum if the fields are orthonormal. -/
theorem modePart_modeField (hρ : 0 < ρ)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hc : ∀ i j k, c i j * c i k * ((T i).period * ∫ z, (T i).cutoff (z / ρ) ^ 2 •
      inner ℂ (m i j z) (m i k z)) = if j = k then 1 else 0)
    (b : PiLp 2 fun _ : (i : ι) × Fin (n i) => loops) :
    modePart he T ρ c hm (modeField he T ρ c hm b) = b := by
  refine PiLp.ext fun ⟨i, j⟩ => ?_
  rw [modeField_apply, modePart_sum _ _ hd fun i j y hy => (T i).loopField_eq_zero ρ hy]
  refine Subtype.ext (funext fun t => ?_)
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  have h (k : Fin (n i)) : (((c i j * c i k) • (T i).loopPart ρ he (hm i j)
      ((T i).loopField ρ he (hm i k) (b ⟨i, k⟩)) : loops) : ℝ → ℂ) t =
      if j = k then (b ⟨i, k⟩ : ℝ → ℂ) t else 0 := by
    rw [Submodule.coe_smul, Pi.smul_apply, LinearTube.loopPart_loopField _ _ hρ, real_smul,
      ← mul_assoc, ofReal_mul, hc, ite_mul, one_mul, zero_mul]
  simp only [h, Finset.sum_ite_eq, Finset.mem_univ, if_true]

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

theorem inner_modePart (V : FrameFields he SpinorPair)
    (b : PiLp 2 fun _ : (i : ι) × Fin (n i) => loops) :
    ⟪modePart he T ρ c hm V, b⟫ = ⟪V, modeField he T ρ c hm b⟫ := by
  rw [modeField_apply, PiLp.inner_apply, Fintype.sum_sigma, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [modePart_apply, real_inner_smul_left, real_inner_smul_right, LinearTube.inner_loopPart]

theorem norm_modeField (hρ : 0 < ρ)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hc : ∀ i j k, c i j * c i k * ((T i).period * ∫ z, (T i).cutoff (z / ρ) ^ 2 •
      inner ℂ (m i j z) (m i k z)) = if j = k then 1 else 0)
    (b : PiLp 2 fun _ : (i : ι) × Fin (n i) => loops) : ‖modeField he T ρ c hm b‖ = ‖b‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq, ← inner_modePart,
    modePart_modeField ρ c hρ hd hc, real_inner_self_eq_norm_sq]

end SeibergWitten.VortexLine
