/-
The complexes in low degrees for the fields of a segment are regular.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LowDegrees
import Canon.Lemmas.MonopoleFloer.Levels.TorsionPeriod
import Canon.Lemmas.MonopoleFloer.Lines.ClusteredData
import Canon.Lemmas.MonopoleFloer.Lines.NearStationary
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentValues

/-!
# Low degrees for a segment of fields

For large multiples of the fields of a segment, the stationary pairs with labels have low degrees,
but the reducible pairs have high ones.  So near perturbations are regular in low degrees, and the
pairs with labels belong to their complexes.

## Main result

* `SeibergWitten.HeegaardPlug.IsMildSegment.eventually_isRegular_upTo`
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug.IsMildSegment

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {G : ℝ → ExactField o} (hG : IsMildSegment G) {Q : DataPath M}
  (hQ : IsFieldPath Q (G 0)) (hd : ∀ y, Q.direction y ⬝ᵥ Q.direction y = 1) {Λ : Type*} {A : Λ → ℝ}
  {a : ℝ}

include hG hQ hd

/-- **The complexes in low degrees** are regular, and the pairs with labels are generators. -/
theorem eventually_isRegular_upTo (B η C : ℝ) : ∀ᶠ r in atTop,
    ∀ (lab : GradedLabel A → Set (MonopoleFloer.Field M)) (b : ℝ → ℝ),
      (∀ t ∈ Icc (0 : ℝ) 1, |b t| ≤ B) → (Q.opposite.datum r).IsClusterLabelling lab
        (fun t => r • (G t).field) (Real.pi * r)⁻¹ b a η C → ∀ u ∈ Icc (0 : ℝ) 1, ∀ q,
        (Q.opposite.datum r).TendsToForm q (r • (G u).field) → ∀ᶠ i in atTop,
          ∀ hq : IsTame (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field (q i),
          IsAdmissiblePerturbation (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field
            (q i) →
          let D := ((Q.opposite.datum r).perturb hq).upTo ⌊r⌋
          D.IsRegular ∧ ∀ {x m}, IsStationary D.isLocalFrameOn D.field D.perturbation x →
            x ∈ lab m → A m.label ≤ a → x ∈ D.allowed := by
  filter_upwards [hG.eventually_hasHighReducibles Q.contMDiff_direction Q.direction_ne_zero,
    hG.eventually_abs_degree_le Q.contMDiff_direction hd (Real.pi * (|a| + |η| + B)) one_pos,
    eventually_gt_atTop 0] with r h1 h2 hr lab b hb h u hu q hqw
  have ht := h.isTame u
  have hfr := hG.frame_opposite hQ r u
  let D := Q.opposite.datum r
  have h3 := SliceDatum.TendsToForm.eventually_isSmallChange (D := D.perturb ht) hqw rfl
    (δ := (3 + ‖imQCLM‖)⁻¹) (by positivity)
  have h4 := hqw.eventually_exists_isStationary h.isLabelling ht (fun x hx =>
    (h.keepsLabels hu (fun _ => 0) 0).exists_mem (w := fun _ => 1) (fun _ => zero_le_one) (by simp)
      (by simpa using hx)) one_pos
  filter_upwards [h3, h4] with i h3 h4 hq ha
  refine ⟨(h1 u hu Q.opposite r hfr rfl ht).isRegular_upTo (D := D.perturb ht) rfl hq h3 ha,
    fun {x m} hx hm hma => ?_⟩
  by_cases hf : HasFlatConnection (Q.opposite.isLocalFrameOn r) (Q.opposite.datum r).field
  · obtain ⟨x₀, hx₀, hxx, -, hlab, -⟩ := h4 hq x hx
    rw [SliceDatum.zeroPart_eq_of_const rfl ht hx₀.smooth] at hxx
    have hT := SliceDatum.zeroPart_mem_symmOps (D := D.perturb hq) hx.smooth
    obtain ⟨k, hk⟩ := SliceDatum.exists_hasFlow (D := D) hT
    have h5 := (abs_le.1 (h.abs_level_sub_le hu hx₀ hT hxx hk ((hlab m).1 hm))).2
    have h6 : (D.perturb ht).value x₀ k ≤ Real.pi * (|a| + |η| + B) * r := by
      have h7 : (Real.pi * r)⁻¹ * (D.perturb ht).value x₀ k ≤ |a| + |η| + B := by
        linarith [le_abs_self a, le_abs_self η, (abs_le.1 (hb u hu)).1]
      rw [inv_mul_le_iff₀ (by positivity)] at h7
      linarith
    have h7 := (h2 u hu Q.opposite r hfr rfl hf ht x₀ hx₀ _ hT hxx k hk h6).1
    refine ⟨_, const_mem_gaugeGroup norm_one, k, Int.le_floor.2 ?_, ?_⟩
    · linarith [le_abs_self (k : ℝ)]
    · exact (gaugeField_one (x := x)).symm ▸ hk
  · exact SliceDatum.mem_allowed_upTo (D := D.perturb hq) hf hx.smooth _

end SeibergWitten.HeegaardPlug.IsMildSegment
