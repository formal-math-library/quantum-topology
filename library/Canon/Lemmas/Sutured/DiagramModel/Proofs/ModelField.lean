/-
The sutured manifold of the model and its gradient-like field.
-/
import Canon.Bridge.Proofs.Sutured.DiagramModel.LinearZero
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.FlowDiagram.Pullback
import Canon.Lemmas.Sutured.DiagramModel.Proofs.LevelField
import Canon.Lemmas.Sutured.DiagramModel.Proofs.ModelRegion

/-!
# The sutured manifold of the model

The region of the model is a sutured manifold, and near its annuli the vertical field can be changed
to a gradient-like one.

## Main results

* `Sutured.DiagramModel.IsRegion.exists_copy`: the sutured manifold with the field.
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.DiagramModel.IsRegion

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {a : ι → Circle × ℝ → S} {ε : ι → ℝ} {ρ : S → ℝ} {j : S × ℝ → N}
  {k : ι → ℂ × ℝ → N} {s R H : N → ℝ} {V : N → EuclideanSpace ℝ (Fin 3)}

open FarFloer.Sutured.TautFlow in
/-- **The sutured manifold of the model**, with a gradient-like field that is the vertical one off
the part of the region near the edge of the surface. -/
theorem exists_copy (D : IsRegion a ε ρ j k s R H V) [T2Space N] [SigmaCompactSpace N]
    (oN : Manifold.Orientation (𝓡 3) N) {d : ℕ} {l u : Fin d → ι} (hl : ∀ i, ε (l i) = -1)
    (hu : ∀ i, ε (u i) = 1) (hli : Injective l) (hui : Injective u)
    (hι : range l ∪ range u = univ) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : IsManifold (𝓡∂ 3) ∞ M) (_ : CompactSpace M) (_ : T2Space M)
      (o : Manifold.Orientation (𝓡∂ 3) M) (γ : SuturedManifold o) (e : M → N)
      (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (f : M → ℝ) (α β : Fin d → M),
      γ.IsSideCopy oN H (fun m => 2 * s m) e ∧ IsGradientLike γ w f α β ∧
      (∀ i, e (α i) = k (l i) 0 ∧ f (α i) = -(1 / 3)) ∧
      (∀ i, e (β i) = k (u i) 0 ∧ f (β i) = 1 / 3) ∧ (∀ q, f q = 0 ↔ s (e q) = 0) ∧
      (∀ q, R (e q) ≤ 1 / 2 →
        (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡∂ 3) (𝓡 3) e q (w q)) = V (e q)) ∧
      ∀ q, w q ≠ 0 → 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (s ∘ e) q (w q)) := by
  obtain ⟨M, _, _, _, _, _, o, γ, e, hc'⟩ := exists_sideCopy oN D.isCompactSide
    (contMDiff_const.mul D.contMDiff_level) D.surjective
  have hc : γ.IsSideCopy oN H (fun m => 2 * s m) e := hc'
  have hi := hc.injective_mfderiv
  have hH : ∀ q, 0 ≤ H (e q) := fun q => hc.range_eq.subset (mem_range_self q)
  obtain ⟨δ, hδ, hδA, hδP, hδM⟩ := hc.exists_width
  -- the lifted field and the level
  let w₀ : ∀ q : M, TangentSpace (𝓡∂ 3) q := liftField e V
  let E : M → ℝ := fun q => s (e q) / 3
  have hse : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (s ∘ e) := D.contMDiff_level.comp hc.contMDiff
  have hE : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ E := (contDiff_id.div_const 3).contMDiff.comp hse
  have hEd : ∀ q (v : TangentSpace (𝓡∂ 3) q), (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) E q v) =
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (s ∘ e) q v) / 3 := fun q v => by
    have h1 : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) E q _ :=
      ((hasDerivAt_id (s (e q))).div_const 3).hasFDerivAt.hasMFDerivAt.comp q
        ((hse q).mdifferentiableAt (by simp)).hasMFDerivAt
    refine (DFunLike.congr_fun h1.mfderiv v).trans ?_
    exact mul_one_div (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (s ∘ e) q v) 3
  have hw₀ : ∀ q, w₀ q = 0 ↔ ∃ i, k i 0 = e q := fun q =>
    (liftField_eq_zero_iff hi q).trans (D.vertical.eq_zero_iff _)
  have hpre : ∀ i, ∃ q, e q = k i 0 := fun i =>
    hc.range_eq.superset (show 0 ≤ H (k i 0) by rw [(D.middle i).2]; norm_num)
  choose p hp using hpre
  have hpi : ∀ i i', p i = p i' → i = i' := fun i i' h =>
    (D.space.injective ((hp i).symm.trans ((congrArg e h).trans (hp i')))).1
  have hinc : ∀ q, w₀ q ≠ 0 → 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (s ∘ e) q (w₀ q)) :=
    fun q hq => by
      rw [rate_liftField hi hc.contMDiff D.contMDiff_level q]
      exact D.vertical.increases _ fun i hi' => hq ((hw₀ q).2 ⟨i, hi'⟩)
  have hint : ∀ i, (𝓡∂ 3).IsInteriorPoint (p i) := fun i =>
    (isSideCopy_signs hc _).2.2 (by rw [hp, (D.middle i).2]; norm_num)
  have hEp : ∀ i, E (p i) = ε i / 3 := fun i => by
    change s (e (p i)) / 3 = ε i / 3
    rw [hp, (D.middle i).1]
  have hout : ∀ q ∈ (𝓡∂ 3).boundary M, ∃ c : ℝ, 0 < c ∧
      (show EuclideanSpace ℝ (Fin 3) from w₀ q) 0 = -(c * s (e q)) := fun q hq => by
    obtain ⟨r, hr, hr'⟩ := exists_height_factor hc D.isCompactSide hq
    have h1 : 0 < Canon.Sutured.rateAlong V s (e q) := D.vertical.increases _ fun i hi' => by
      have h2 := (isSideCopy_signs hc q).1.1 hq
      rw [← hi', (D.middle i).2] at h2
      norm_num at h2
    have h2 := (hr' (w₀ q)).symm.trans
      ((rate_liftField hi hc.contMDiff D.isCompactSide.contMDiff q).trans (D.rate (e q)))
    refine ⟨Canon.Sutured.rateAlong V s (e q) / 2 / r, by positivity, ?_⟩
    field_simp
    linarith
  have hbd : ∀ q ∈ γ.rPlus ∪ γ.rMinus, (𝓡∂ 3).IsBoundaryPoint q := fun q hq =>
    γ.boundary_eq.superset (Or.inl (Or.inl hq))
  have hab : Disjoint (range fun i => p (l i)) (range fun i => p (u i)) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨i, rfl⟩ ⟨i', h⟩
    have h1 := hu i'
    rw [hpi _ _ h, hl] at h1
    norm_num at h1
  have hz : ∀ q, w₀ q = 0 ↔ q ∈ (range fun i => p (l i)) ∪ range fun i => p (u i) := fun q => by
    rw [hw₀]
    constructor
    · rintro ⟨i, hi'⟩
      obtain rfl : p i = q := hc.isEmbedding.injective ((hp i).trans hi')
      rcases hι.superset (mem_univ i) with ⟨i', rfl⟩ | ⟨i', rfl⟩
      exacts [Or.inl ⟨i', rfl⟩, Or.inr ⟨i', rfl⟩]
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      exacts [⟨_, (hp _).symm⟩, ⟨_, (hp _).symm⟩]
  obtain ⟨w, f, hgl, hf0, hwU, hfa, hfb, hpos⟩ := γ.exists_isGradientLike_of_level hc.tori_eq
    (contMDiff_liftField hi hc.contMDiff D.vertical.contMDiff) hE (fun q => by
      have h1 := abs_le.1 (D.abs_level_le (hH q))
      exact abs_lt.2 ⟨by change -1 < s (e q) / 3; linarith, by change s (e q) / 3 < 1; linarith⟩)
    (fun q hq => (div_pos (hinc q hq) (by norm_num : (0 : ℝ) < 3)).trans_eq (hEd q _).symm)
    (a := fun i => p (l i)) (b := fun i => p (u i)) (fun i i' h => hli (hpi _ _ h))
    (fun i i' h => hui (hpi _ _ h)) hab hz
    (fun i => ⟨hasStandardZero_liftField hi hc.contMDiff (hint _)
      ((hp (l i)).symm ▸ D.vertical.isLinearZero_of_neg D.space (hl i)), by
        rw [hEp, hl]; norm_num⟩)
    (fun i => ⟨hasStandardZero_liftField hi hc.contMDiff (hint _)
      ((hp (u i)).symm ▸ D.vertical.isLinearZero_of_pos D.space (hu i)), by
        rw [hEp, hu]; norm_num⟩)
    (fun q hq => by
      have h1 : 0 < s (e q) := by linarith [hδP q hq, hδ.1]
      obtain ⟨r, hr, hr'⟩ := hout q (hbd q (Or.inl hq))
      refine ⟨div_pos h1 (by norm_num), (Manifold.isOutwardPointing_iff_apply_zero_neg q _).2
        ⟨hbd q (Or.inl hq), hr'.trans_lt (neg_neg_of_pos (mul_pos hr h1))⟩⟩)
    (fun q hq => by
      have h1 : s (e q) < 0 := by linarith [hδM q hq, hδ.1]
      obtain ⟨r, hr, hr'⟩ := hout q (hbd q (Or.inr hq))
      refine ⟨div_neg_of_neg_of_pos h1 (by norm_num),
        (Manifold.isOutwardPointing_iff_apply_zero_neg q _).2 ⟨hbd q (Or.inr hq), ?_⟩⟩
      change -(show EuclideanSpace ℝ (Fin 3) from w₀ q) 0 < 0
      rw [hr', neg_neg]
      exact mul_neg_of_pos_of_neg hr h1)
    (c := δ / 6) (by linarith [hδ.1]) (fun i z t ht => by
      change s (e (γ.collar i (z, t))) / 3 = δ / 6 * t
      linarith [hδA i z t ht])
    (U := {q | 1 / 2 < R (e q)})
    (isOpen_lt continuous_const (D.contMDiff_radius.continuous.comp hc.contMDiff.continuous))
    fun q hq => by
      obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hq
      have h1 := (isSideCopy_signs hc _).1.1 (γ.collar_subset i (mem_range_self (z, t)))
      have h2 := hδA i z t ht
      have h3 : |s (e (γ.collar i (z, t)))| ≤ 1 := abs_le.2 (by
        constructor <;> nlinarith [hδ.1, hδ.2, ht.1, ht.2])
      rw [D.height_eq] at h1
      change 1 / 2 < R _
      nlinarith [sq_abs (s (e (γ.collar i (z, t)))), abs_nonneg (s (e (γ.collar i (z, t))))]
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, o, γ, e, w,
    f, fun i => p (l i), fun i => p (u i), hc, hgl, fun i => ⟨hp _, ?_⟩, fun i => ⟨hp _, ?_⟩,
    fun q => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · rw [hfa, hEp, hl]; norm_num
  · rw [hfb, hEp, hu]
  · rw [hf0]
    exact div_eq_zero_iff.trans (or_iff_left (by norm_num))
  · rw [hwU q (not_lt.2 hq)]
    exact mfderiv_liftField hi q
  · exact (div_pos_iff_of_pos_right three_pos).1
      ((hpos q fun h0 => hq ((hgl.2.2.2.1 q).2 ((hz q).1 h0))).trans_eq (hEd q _))

end Sutured.DiagramModel.IsRegion

end
