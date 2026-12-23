/-
Means of the values of moving fields that run forward.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ForwardField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MeanField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OfficialPath

/-!
# Means of fields that run forward

The means of the values of a moving field that runs forward are fields that move in the same small
set. They are not small near this set, since some function grows along all of them.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.RunsForward.isMotion`: they move in the small set.
* `SeibergWitten.HeegaardPlug.AlignedField.RunsForward.exists_forall_le`: their length where the
  field moves.
* `SeibergWitten.HeegaardPlug.AlignedField.RunsForward.exists_forall_le_dotProduct`: their length
  near this set.
-/

open Manifold Set Topology
open scoped ContDiff Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {C : Set M}
  {G : ℝ → ExactField o} (h : N.RunsForward e C G)
include h

/-- Means of a field that runs forward move in the small set. -/
theorem AlignedField.RunsForward.isMotion (hA : IsClosed A) (hB : H.radius 0 < B) {D : ℝ}
    {v : ℝ → M → Fin 3 → ℝ} (hv : IsMeanField e D G fun t => v (-t))
    (hS : ∃ S, ∀ t, v t = v (max (-S) (min S t))) : F.IsMotion A (fun k y => -e k y) D v := by
  refine ⟨by simpa using hv.isSmoothFunctionFamily.comp_left contDiff_neg, hS, fun t y => ?_,
    fun k y hy => ?_, fun t y hy => ?_⟩
  · have h3 := derivSize_comp_neg (f := e) 2 (fun t => v (-t)) t y
    simp only [neg_neg] at h3
    exact h3.trans_le ((MovingPath.derivSize_mono (by norm_num) _ _ _).trans
      (hv.derivSize_le (-t) y))
  · exact congrArg Neg.neg ((h.frame_eq_of_notMem y (fun h1 => hy (h.subset h1)) k).trans
      (N.frame_eq y hy k))
  · have h4 := hv.eq_of_forall (fun s => h.field_eq s fun h1 => hy (h.subset h1)) (-t)
    rw [neg_neg] at h4
    exact h4.trans (N.field_eq_of_notMem hA hB hy).1

/-- Where a field that runs forward moves, neither the aligned field nor the means of the values of
the moving field are small. -/
theorem AlignedField.RunsForward.exists_forall_le [CompactSpace M] (hB : H.core < B) : ∃ c > 0,
    ∀ y ∈ C, c ≤ N.field y ⬝ᵥ N.field y ∧ ∀ D v, IsMeanField e D G v → ∀ t, c ≤ v t y ⬝ᵥ v t y := by
  obtain ⟨f, hf, hf0, -, ρ, hρ, hfG⟩ := h.exists_function
  have hN : Continuous fun y => N.field y ⬝ᵥ N.field y :=
    N.contMDiff.continuous.dotProduct N.contMDiff.continuous
  obtain ⟨c₂, hc₂, h1⟩ := h.isClosed.isCompact.exists_forall_le' hN.continuousOn (a := 0)
    fun y hy => by
      refine (Finset.sum_nonneg fun k _ => mul_self_nonneg _).lt_of_ne' fun h0 => ?_
      obtain ⟨j, rfl⟩ := N.exists_handle_eq hB (dotProduct_self_eq_zero.1 h0)
      have h2 := hfG 0 _ hy
      rw [ExactField.gradient_eq_zero (hf0 j), zero_dotProduct] at h2
      exact h2.not_gt hρ
  have hgr := (FrameHodge.contMDiff_frameDeriv_pi (G 0).isFrame hf).continuous
  obtain ⟨K, hK⟩ := isCompact_univ.bddAbove_image (f := fun y =>
    (G 0).gradient f y ⬝ᵥ (G 0).gradient f y) (hgr.dotProduct hgr).continuousOn
  refine ⟨min c₂ (ρ ^ 2 / (|K| + 1)), by positivity, fun y hy => ⟨(min_le_left _ _).trans (h1 y hy),
    fun D v hv t => (min_le_right _ _).trans ((div_le_iff₀ (by positivity)).2 ?_)⟩⟩
  have h2 : ρ ≤ (G 0).gradient f y ⬝ᵥ v t y := hv.le_dotProduct (fun s => by
    have h3 := hfG s y hy
    rwa [show (G s).gradient f y = (G 0).gradient f y from funext fun k => by
      rw [ExactField.gradient, ExactField.gradient, h.frame_eq, h.frame_eq]] at h3) t
  have h3 : ((G 0).gradient f y ⬝ᵥ v t y) ^ 2 ≤
      ((G 0).gradient f y ⬝ᵥ (G 0).gradient f y) * (v t y ⬝ᵥ v t y) := by
    simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      ((G 0).gradient f y) (v t y)
  have h4 := hK (mem_image_of_mem _ (mem_univ y))
  have h5 : 0 ≤ v t y ⬝ᵥ v t y := Finset.sum_nonneg fun k _ => mul_self_nonneg _
  nlinarith [le_abs_self K]

/-- Near the set where a field that runs forward moves, the means of its values are not small. -/
theorem AlignedField.RunsForward.exists_forall_le_dotProduct [CompactSpace M] (hB : H.core < B) :
    ∃ (Z : Set M) (c₁ : ℝ), IsCompact Z ∧ C ⊆ interior Z ∧ 0 < c₁ ∧ ∀ D v, IsMeanField e D G v →
      ∀ t, ∀ y ∈ Z, c₁ ≤ v t y ⬝ᵥ v t y := by
  have hN : Continuous fun y => N.field y ⬝ᵥ N.field y :=
    N.contMDiff.continuous.dotProduct N.contMDiff.continuous
  obtain ⟨c, hc, h1⟩ := h.exists_forall_le hB
  refine ⟨{y | c / 2 ≤ N.field y ⬝ᵥ N.field y}, c / 2, (isClosed_le continuous_const hN).isCompact,
    fun y hy => interior_maximal (fun z (hz : c / 2 < _) => hz.le) (isOpen_lt continuous_const hN)
      ((half_lt_self hc).trans_le (h1 y hy).1), half_pos hc, fun D v hv t y hy => ?_⟩
  by_cases hyC : y ∈ C
  · exact (half_le_self hc.le).trans ((h1 y hyC).2 D v hv t)
  · exact hy.trans_eq (by rw [hv.eq_of_forall (fun s => h.field_eq s hyC) t])

end SeibergWitten.HeegaardPlug
