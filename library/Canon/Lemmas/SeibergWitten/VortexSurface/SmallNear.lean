/-
Functions with bounded derivatives that are small only near a given surface.
-/
import Canon.Lemmas.Analysis.DerivBound.ZeroFunction
import Canon.Lemmas.SeibergWitten.MovingPath.SteadySurface
import Canon.Lemmas.SeibergWitten.VortexSurface.Ambient
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedFields

/-!
# Functions that are small only near a surface

On the product of a line with a closed three-manifold each set is the set of limits of zeros of a
function with bounded derivatives of all orders.

## Main result

* `SeibergWitten.VortexSurface.exists_isNearOver_of_norm_lt`
-/

open Manifold Metric Set SeibergWitten.MovingPath
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- **Functions that are small only near a surface**, and vanish on it. -/
theorem exists_isNearOver_of_norm_lt {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {n : ℕ}
    {κ : Y → EuclideanSpace ℝ (Fin n)} (hκ : Continuous κ) (Z : Set (ℝ × Y)) :
    ∃ σ : ℝ → Y → ℍ[ℝ], HasBoundedDerivs e σ ∧ (∀ p ∈ Z, σ p.1 p.2 = 0) ∧
      ∀ η > 0, ∃ δ > 0, IsNearOver κ univ η {p | ‖σ p.1 p.2‖ < δ} Z := by
  obtain rfl | hZ := Z.eq_empty_or_nonempty
  · refine ⟨fun _ _ => 1, hasBoundedDerivs_const he contMDiff_const, by simp, fun η _ =>
      ⟨1, one_pos, fun p hp => ?_⟩⟩
    simp at hp
  have : Nonempty Y := hZ.to_type.map Prod.snd
  obtain ⟨m, ⟨A⟩⟩ := exists_ambient he
  obtain ⟨g, hg, hgb, hg0, hgZ, hg1⟩ :=
    exists_contDiff_lt_imp_infDist_lt ((fun p : ℝ × Y => (p.1, A.emb p.2)) '' Z)
  have h1 := A.hasPathBound he (S := univ) (w := fun _ => 1) (isOpen_univ.prod A.isOpen_dom)
    subset_rfl hg.contDiffOn (fun p _ => ⟨trivial, A.emb_mem _⟩) (fun _ => zero_le_one)
    (fun N => (hgb N).mono_set (subset_univ _)) (f := fun t y => g (t, A.emb y)) fun _ _ => rfl
  have h2 : HasBoundedDerivs e fun t y => g (t, A.emb y) :=
    ⟨hg.contMDiff.comp A.contMDiff_prod_emb, fun l => (h1 l).imp fun C hC t y => by
      simpa using hC (t, y) trivial⟩
  refine ⟨fun t y => g (t, A.emb y) • 1, h2.comp he (contDiff_id.smul contDiff_const),
    fun p hp => by simp [hgZ _ ⟨p, hp, rfl⟩], fun η hη => ?_⟩
  have h3 : range A.emb ⊆ A.dom := range_subset_iff.2 A.emb_mem
  obtain ⟨ε, hε, h4⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_range A.contMDiff_emb.continuous).uniformContinuousOn_of_continuous
      (hκ.comp_continuousOn (A.contMDiffOn_retract.continuousOn.mono h3))) η hη
  obtain ⟨δ, hδ, h5⟩ := hg1 (min η ε) (by positivity)
  refine ⟨δ, hδ, fun p hp _ => ?_⟩
  have h6 := h5 (p.1, A.emb p.2) (by simpa [norm_smul, abs_of_nonneg (hg0 _)] using hp)
  obtain ⟨_, ⟨q, hq, rfl⟩, h7⟩ := (infDist_lt_iff (hZ.image _)).1 h6
  rw [Prod.dist_eq, max_lt_iff, lt_min_iff, lt_min_iff] at h7
  have h8 := h4 _ ⟨p.2, rfl⟩ _ ⟨q.2, rfl⟩ h7.2.2
  rw [Function.comp_apply, Function.comp_apply, A.retract_emb, A.retract_emb] at h8
  exact ⟨q, hq, max_le h7.1.1.le h8.le⟩

end SeibergWitten.VortexSurface
