/-
The fields of a segment have complexes with the same clusters.
-/
import Canon.Lemmas.MonopoleFloer.Lines.NearTimes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentValues

/-!
# Clusters on a segment of fields

The one-forms of the fields of a mild segment are a line of exact one-forms. If the monopoles have
labels for all fields of the segment, then official equivalences lead from each complex to each
other one.

## Main results

* `SeibergWitten.HeegaardPlug.IsMildSegment.eventually_exists_labelledDatum`: data with labels.
* `SeibergWitten.HeegaardPlug.IsMildSegment.eventually_isOfficial`: the equivalences.
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug.IsMildSegment

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {G : ℝ → ExactField o} (hG : IsMildSegment G) {Q : DataPath M} (hQ : IsFieldPath Q (G 0))
  (hd : ∀ y, Q.direction y ⬝ᵥ Q.direction y = 1) {Λ : Type*} {A : Λ → ℝ} {a γ η C : ℝ} (hγ : 0 < γ)
  (hA : ∀ l, A l ≤ a → A l + γ ≤ a ∧ ∀ l', A l' < A l + γ → A l' ≤ A l) (hη : 10 * η ≤ γ)
  (hη1 : 2 * η ≤ 1) (hC : 5 * Real.pi * (|a| + 4) + 1 ≤ C) (h₀ : ∃ l, a < A l) (B : ℝ)

include hG hQ

/-- **The one-forms of a segment** are a line of exact one-forms. -/
private theorem exists_exactLine (r : ℝ) : ∃ (ξ ξ' : M → Fin 3 → ℝ)
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ) (hξ' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ'),
    ∀ t, (Q.opposite.exactLine r hξ hξ').form t = r • (G t).field := by
  let l (s : ℝ) (y : M) (k : Fin 3) : ℝ := -(G s).form y fun _ => (G s).frame k y
  have hl (s : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (l s) := (G s).contMDiff_form.neg
  have hr := (r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff (n := ∞)
  refine ⟨r • l 0, r • (l 1 - l 0), hr.comp (hl 0), hr.comp ((hl 1).sub (hl 0)), fun t => ?_⟩
  rw [← ExactField.exactForm_opposite (Q.opposite.isLocalFrameOn r) (hG.frame_opposite hQ r t) r]
  refine congrArg (exactForm (Q.opposite.isLocalFrameOn r)) (funext₂ fun y k => ?_)
  change r * l 0 y k + t * (r * (l 1 y k - l 0 y k)) = r * l t y k
  have h : l t y k = (1 - t) * l 0 y k + t * l 1 y k := by
    change -(G t).form y (fun _ => (G t).frame k y) =
      (1 - t) * -(G 0).form y (fun _ => (G 0).frame k y) +
        t * -(G 1).form y fun _ => (G 1).frame k y
    rw [hG.form_eq t, hG.frame_eq t, hG.frame_eq 1]
    change -((1 - t) * (G 0).form y (fun _ => (G 0).frame k y) +
      t * (G 1).form y fun _ => (G 0).frame k y) = _
    ring
  rw [h]
  ring

include hd
variable [ConnectedSpace M]

/-- **Pairs with labels have smaller values** than reducible ones. -/
private theorem eventually_exists_value_le : ∀ᶠ r in atTop, ∃ v v' : ℝ, v < v' ∧
    ∀ (w : ℝ → M → Fin 3 → ℝ), (∀ t, w t = r • (G t).field) →
    ∀ (lab : GradedLabel A → Set (MonopoleFloer.Field M)) (b : ℝ → ℝ),
      (∀ t ∈ Icc (0 : ℝ) 1, |b t| ≤ B) → ∀ h : (Q.opposite.datum r).IsClusterLabelling lab w
        (Real.pi * r)⁻¹ b a η (C * r),
      HasFlatConnection (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : MonopoleFloer.Field M,
        IsStationary (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field
          (fun _ => (w t, 0)) x →
        ((∃ m, x ∈ lab m ∧ A m.label ≤ a) →
          ((Q.opposite.datum r).perturb (h.isTame t)).value x 0 ≤ v) ∧
          (x.2 = 0 → v' ≤ ((Q.opposite.datum r).perturb (h.isTame t)).value x 0) := by
  obtain ⟨ε, hε, h1⟩ := hG.exists_le_value_of_spinor_eq_zero Q.contMDiff_direction
    Q.direction_ne_zero
  filter_upwards [h1, hG.eventually_abs_degree_le Q.contMDiff_direction hd
    (Real.pi * (|a| + |η| + B)) (half_pos hε), eventually_gt_atTop 0] with r h1 h2 hr
  refine ⟨ε / 2 * r ^ 2, ε * r ^ 2, by nlinarith [mul_pos hε (pow_pos hr 2)], fun w hw => ?_⟩
  obtain rfl : w = fun t => r • (G t).field := funext hw
  refine fun lab b hb h hf t ht x hx => ?_
  have hfr := hG.frame_opposite hQ r t
  refine ⟨fun ⟨m, hm, hma⟩ => ?_, h1 t ht Q.opposite r hfr rfl hf (h.isTame t) x hx⟩
  have hT := SliceDatum.zeroPart_mem_symmOps (D := Q.opposite.datum r) hx.smooth
  obtain ⟨k, hk⟩ := SliceDatum.exists_hasFlow (D := Q.opposite.datum r) hT
  have h5 := (abs_le.1 (h.abs_level_sub_le ht hx hT (by simp) hk hm)).2
  have h6 : ((Q.opposite.datum r).perturb (h.isTame t)).value x k ≤
      Real.pi * (|a| + |η| + B) * r := by
    have h7 : (Real.pi * r)⁻¹ * ((Q.opposite.datum r).perturb (h.isTame t)).value x k ≤
        |a| + |η| + B := by
      linarith [le_abs_self a, le_abs_self η, (abs_le.1 (hb t ht)).1]
    rw [inv_mul_le_iff₀ (by positivity)] at h7
    linarith
  exact (h2 t ht Q.opposite r hfr rfl hf (h.isTame t) x hx _ hT (by simp) k hk h6).2

include h₀

/-- **Data with labels exist** near each field of a segment. -/
theorem eventually_exists_labelledDatum : ∀ᶠ r in atTop,
    ∀ (lab : GradedLabel A → Set (MonopoleFloer.Field M)) (b : ℝ → ℝ),
      (∀ t ∈ Icc (0 : ℝ) 1, |b t| ≤ B) → (Q.opposite.datum r).IsClusterLabelling lab
        (fun t => r • (G t).field) (Real.pi * r)⁻¹ b a η (C * r) → ∀ u ∈ Icc (0 : ℝ) 1,
      ∃ q, (Q.opposite.datum r).TendsToForm q (r • (G u).field) ∧
        ∀ᶠ i in atTop, ∃ X : (Q.opposite.datum r).LabelledDatum lab a, X.perturbation = q i := by
  obtain ⟨l₀, h₀⟩ := h₀
  filter_upwards [hG.eventually_exists_value_le hQ hd (A := A) (a := a) (η := η) (C := C) B]
    with r ⟨v, v', hv, hval⟩ lab b hb h u hu
  obtain ⟨ξ, ξ', hξ, hξ', hform⟩ := hG.exists_exactLine hQ r
  replace h : (Q.opposite.datum r).IsClusterLabelling lab (Q.opposite.exactLine r hξ hξ').form
    (Real.pi * r)⁻¹ b a η (C * r) := (funext hform : (Q.opposite.exactLine r hξ hξ').form = _) ▸ h
  rw [← hform]
  exact h.exists_labelledDatum hv (hval _ hform lab b hb h) h₀ hu

include hγ hA hη hη1 hC

/-- **All fields of a segment have the same clusters.** -/
theorem eventually_isOfficial : ∀ᶠ r in atTop,
    ∃ (ξ ξ' : M → Fin 3 → ℝ) (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ)
      (hξ' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ'),
      (∀ t, (Q.opposite.exactLine r hξ hξ').form t = r • (G t).field) ∧
      ∀ (lab : GradedLabel A → Set (MonopoleFloer.Field M)) (b : ℝ → ℝ),
        (∀ t ∈ Icc (0 : ℝ) 1, |b t| ≤ B) → (Q.opposite.datum r).IsClusterLabelling lab
          (fun t => r • (G t).field) (Real.pi * r)⁻¹ b a η (C * r) →
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ q, (Q.opposite.datum r).TendsToForm q (r • (G u).field) →
          ∀ᶠ i in atTop, ∀ X : (Q.opposite.datum r).LabelledDatum lab a, X.perturbation = q i →
            IsClusterMap A a X.label X.degree X.label X.degree (-1) X.counted.differential ∧
              IsFilteredMap A a X.label X.label X.action) ∧
        ∀ ρ : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, 0 < ρ t) → ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1,
          ∀ q q', (Q.opposite.datum r).TendsToForm q (r • (G u).field) →
          (Q.opposite.datum r).TendsToForm q' (r • (G u').field) → ∀ᶠ i in atTop,
            ∀ X X' : (Q.opposite.datum r).LabelledDatum lab a, X.perturbation = q i →
              X'.perturbation = q' i → ∃ F, Q.opposite.IsOfficial r hξ hξ' ρ X X' F := by
  obtain ⟨l₀, h₀⟩ := h₀
  have hκ : ∀ᶠ r in atTop, (Real.pi * r)⁻¹ * (200 + 20 * Real.pi ^ 2) ≤ γ := by
    have h : Tendsto (fun r => (Real.pi * r)⁻¹ * (200 + 20 * Real.pi ^ 2)) atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop Real.pi_pos)).mul_const
        (200 + 20 * Real.pi ^ 2)
    exact h.eventually_le_const hγ
  filter_upwards [hG.eventually_exists_value_le hQ hd (A := A) (a := a) (η := η) (C := C) B, hκ,
    eventually_ge_atTop 2] with r ⟨v, v', hv, hval⟩ hκγ hr
  obtain ⟨ξ, ξ', hξ, hξ', hform⟩ := hG.exists_exactLine hQ r
  refine ⟨ξ, ξ', hξ, hξ', hform, fun lab b hb h => ?_⟩
  have hr0 : 0 < r := by linarith
  have hκ : 0 < (Real.pi * r)⁻¹ := by positivity
  have hE : 5 * ((a + 4) / (Real.pi * r)⁻¹) + 2 ≤ C * r := by
    rw [div_inv_eq_mul]
    have h1 := mul_le_mul_of_nonneg_right hC hr0.le
    have h2 : Real.pi * r * a ≤ Real.pi * r * |a| :=
      mul_le_mul_of_nonneg_left (le_abs_self a) (by positivity)
    nlinarith
  replace h : (Q.opposite.datum r).IsClusterLabelling lab (Q.opposite.exactLine r hξ hξ').form
    (Real.pi * r)⁻¹ b a η (C * r) := (funext hform : (Q.opposite.exactLine r hξ hξ').form = _) ▸ h
  simp only [← hform]
  exact ⟨fun u hu q hq => h.eventually_isClusterMap hκ hη1 hE hu hq,
    fun ρ hρ u hu u' hu' q q' hq hq' => h.eventually_isOfficial hv (hval _ hform lab b hb h) h₀ hκ
      hγ hA hη hη1 hκγ hE hρ hu hu' hq hq'⟩

end SeibergWitten.HeegaardPlug.IsMildSegment
