/-
The positive side of an oriented hyperplane in an oriented vector space.
-/
import Canon.Lemmas.Manifold.Orientation.Coorientation

/-!
# The positive side of an oriented hypersurface

## Main results

* `Manifold.exists_forall_carriesOrientation_iff`: the vectors that, together with an oriented
  hyperplane, orient the space as given form an open half-space.
-/

open Module Function Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {ι : E →L[ℝ] E'}

/-- **The positive side of an oriented hyperplane.**  The vectors that complete an oriented
hyperplane to an oriented space with the given orientation are those on which a functional is
positive. -/
theorem exists_forall_carriesOrientation_iff (hι : Injective ι)
    (hdim : finrank ℝ E + 1 = finrank ℝ E') (R : _root_.Orientation ℝ E (Fin (finrank ℝ E)))
    (w₁ : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ)))
    (w : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))) :
    ∃ φ : E' →L[ℝ] ℝ, (∀ v, φ (ι v) = 0) ∧ ∀ N,
      (CarriesOrientation (E := E × ℝ) (_root_.Orientation.prod R w₁) w (normalExtension ι N) ↔
        0 < φ N) ∧ (φ N = 0 → N ∈ range ι) := by
  have hr : finrank ℝ (LinearMap.range ι.toLinearMap) = finrank ℝ E :=
    LinearMap.finrank_range_of_inj hι
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range ι.toLinearMap)
    (lt_top_iff_ne_top.2 fun h => by rw [h, finrank_top] at hr; omega)
  let φ : E' →L[ℝ] ℝ := LinearMap.toContinuousLinearMap f
  have hφ : ∀ v, φ (ι v) = 0 := fun v => hf ⟨v, rfl⟩
  have hφ0 : φ ≠ 0 := fun h => hf0 (LinearMap.ext fun v => DFunLike.congr_fun h v)
  have hker : ∀ N, φ N = 0 → N ∈ range ι := fun N hN => by
    have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero hf0
    have h2 : N ∈ LinearMap.range ι.toLinearMap := by
      rw [Submodule.eq_of_le_of_finrank_eq hf (by omega)]
      exact hN
    exact h2
  obtain ⟨R', hR', -⟩ := existsUnique_coorientation hι hφ hφ0 hdim w₁ w
  have hneg : ∀ {R : _root_.Orientation ℝ E (Fin (finrank ℝ E))} {N : E'},
      CarriesOrientation (E := E × ℝ) (_root_.Orientation.prod R w₁) (-w) (normalExtension ι N) →
        CarriesOrientation (E := E × ℝ) (_root_.Orientation.prod R w₁) w
          (normalExtension ι (-N)) := fun h => by
    have h1 := h.normalExtension_neg
    rwa [_root_.Orientation.neg_neg_eq] at h1
  have key : ∀ N, CarriesOrientation (E := E × ℝ) (_root_.Orientation.prod R' w₁) w
      (normalExtension ι N) ↔ 0 < φ N := fun N => by
    refine ⟨fun h => ?_, hR' N⟩
    rcases lt_trichotomy (φ N) 0 with h0 | h0 | h0
    · have h1 := (hR' (-N) (by simpa using h0)).normalExtension_neg
      rw [neg_neg] at h1
      exact absurd h1 h.not_neg
    · obtain ⟨v, rfl⟩ := hker N h0
      obtain ⟨A, hA, -⟩ := h
      have h1 : A (v, -1) = A 0 := by rw [hA, hA]; simp
      exact absurd (congrArg Prod.snd (A.injective h1)) (by simp)
    · exact h0
  rcases _root_.Orientation.eq_or_eq_neg R R' (Fintype.card_fin _) with rfl | rfl
  · exact ⟨φ, hφ, fun N => ⟨key N, hker N⟩⟩
  · refine ⟨-φ, fun v => by simp [hφ], fun N => ⟨?_, fun h => hker N (by simpa using h)⟩⟩
    rw [_root_.Orientation.prod_neg_left, neg_apply, ← map_neg, ← key (-N)]
    refine ⟨fun h => hneg ?_, fun h => ?_⟩
    · have h1 := h.neg
      rwa [_root_.Orientation.neg_neg_eq] at h1
    · have h1 := h.normalExtension_neg.neg
      rwa [_root_.Orientation.neg_neg_eq, neg_neg] at h1

end Manifold
