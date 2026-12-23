/-
The rescaled flow near a point of a history.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.Scaling
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.Component
import Canon.Lemmas.Riemannian.Surgery.Existence.PathControl
import Canon.Lemmas.Riemannian.Surgery.Existence.UnscathedFlow

/-!
# The rescaled flow of a history

On an open set of points that no surgery touched for the time `T / Q` before the present the
metrics of a history, multiplied by `Q`, are a Ricci flow on `[-T, 0]`.

* `Riemannian.isPreconnected_ball`: balls of a metric are connected.
* `Riemannian.Surgery.History.IsBubblingOff.exists_rescaledFlow`: the flow, its slices and the
  bound of its curvature tensor by the scalar curvature.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter
open TopologicalSpace (Opens)

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian

open Coord (Space)

/-- The balls of a metric are connected. -/
theorem isPreconnected_ball {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
    (x : M) (r : ℝ) : IsPreconnected (ball g x r) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  refine isPreconnected_of_forall x fun y hy => ?_
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hy
  refine ⟨γ '' Icc 0 1, ?_, ⟨0, left_mem_Icc.2 zero_le_one, hγ0⟩,
    ⟨1, right_mem_Icc.2 zero_le_one, hγ1⟩, isPreconnected_Icc.image γ hγ.continuousOn⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (Manifold.riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc_right hp.2)) hγ0 rfl
    hp.1).trans_lt ((Manifold.pathELength_mono le_rfl hp.2).trans_lt hlen)

namespace Surgery

universe u

/-- **The rescaled flow.** On an open set of points that no surgery touched for the time `T / Q`
before the present, the metrics multiplied by `Q` are a Ricci flow on `[-T, 0]`; at each time it is
the pullback of the rescaled metric of a stage with a history of the same properties, and where
`R ≤ 2 K` its curvature tensor is bounded by a multiple of `K`. -/
theorem History.IsBubblingOff.exists_rescaledFlow {P : SurgeryParams} {S : Stage.{u}}
    {H : History S} (h : H.IsBubblingOff P) {Q T : ℝ} (hQ : 0 < Q) (hT : 0 < T)
    (hs : T / Q ≤ S.finish) (U : Opens S.space.carrier)
    (hU : ∀ x ∈ U, H.IsUnscathed (S.finish - T / Q) x) :
    ∃ (G : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : U => TangentSpace (𝓡 3) x))
      (A : ℝ → Stage.{u}) (Φ : ∀ t, OpenPartialHomeomorph S.space.carrier (A t).space.carrier),
      IsRicciFlowOn G (Icc (-T) 0) ∧
      (∀ t ∈ Icc (-T) 0, S.finish + t / Q ∈ Icc (A t).start (A t).finish ∧
        (-T < t → (A t).start < S.finish + t / Q) ∧
        (∃ H' : History (A t), H'.IsBubblingOff P ∧
          (∀ p : Stage.{u} → ℝ → Prop, H.ForallTimes p → H'.ForallTimes p) ∧
          (∀ q : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop, ∀ (x : U),
            ∀ r < S.finish + t / Q, H.ForallBack q r x → H'.ForallBack q r (Φ t x)) ∧
          (∀ (B : ℝ → ℝ) (x : U), ∀ r < S.finish + t / Q,
            H.ScalLEBack r B x → H'.ScalLEBack r B (Φ t x)) ∧
          ∀ (x : U), ∀ r < S.finish + t / Q, (H'.IsNewAt r (Φ t x) → H.IsNewAt r x) ∧
            ∀ B : ℝ → ℝ, H.ScalLEBack (S.finish + t / Q) B x → H'.ScalLEBack r B (Φ t x) →
              H.ScalLEBack r B x) ∧
        Topology.IsOpenEmbedding (fun x : U => Φ t x) ∧
        ContMDiff (𝓡 3) (𝓡 3) ∞ (fun x : U => Φ t x) ∧
        (∀ (x : U) v w, (scaleMetric ((A t).metric (S.finish + t / Q)) Q).inner (Φ t x)
          (mfderiv (𝓡 3) (𝓡 3) (fun x : U => Φ t x) x v)
          (mfderiv (𝓡 3) (𝓡 3) (fun x : U => Φ t x) x w) = (G t).inner x v w) ∧
        ∀ (x : U) (K : ℝ), 1 ≤ K * Q * (1 + (S.finish + t / Q)) → Global.scal (G t) x ≤ 2 * K →
          Global.derivSq (G t) 0 x ≤ ((36 + 6 * Real.exp 4) * K) ^ 2) ∧
      (∀ (x : U) v w, (scaleMetric (S.metric S.finish) Q).inner x
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → S.space.carrier) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → S.space.carrier) x w) = (G 0).inner x v w) ∧
      ∀ (x : U) (B : ℝ → ℝ), H.ScalLEBack (S.finish - T / Q) B x ↔
        ∀ t ∈ Icc (-T) 0, Q * Global.scal (G t) x ≤ B (S.finish + t / Q) := by
  have hTQ : 0 < T / Q := div_pos hT hQ
  have hlt : S.finish - T / Q < S.finish := sub_lt_self _ hTQ
  obtain ⟨g, A, Φ, hg, hslice, hfin, hscal⟩ :=
    h.exists_isRicciFlowOn_opens U (sub_nonneg.2 hs) hlt hU
  have hmem : ∀ t ∈ Icc (-T) 0, S.finish + t / Q ∈ Icc (S.finish - T / Q) S.finish := fun t ht => by
    refine ⟨?_, by linarith [div_nonpos_of_nonpos_of_nonneg ht.2 hQ.le]⟩
    have : -(T / Q) ≤ t / Q := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right ht.1 hQ.le
    linarith
  refine ⟨fun t => scaleMetric (g (S.finish + t / Q)) Q, fun t => A (S.finish + t / Q),
    fun t => Φ (S.finish + t / Q), ?_, fun t ht => ?_, fun x v w => ?_, fun x B => ?_⟩
  · have h1 := ((hg.comp_sub (-S.finish)).rescale (inv_pos.2 hQ)).mono (J := Icc (-T) 0)
      (fun t ht => by
        simp only [mem_preimage, sub_neg_eq_add]
        rw [add_comm, inv_mul_eq_div]
        exact hmem t ht) ordConnected_Icc
      (nontrivial_of_mem_mem_ne (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
        (by linarith))
    simpa only [inv_inv, sub_neg_eq_add, inv_mul_eq_div, add_comm] using h1
  · obtain ⟨hA, hstart, ⟨H', hH', hrest⟩, hemb, hsm, hiso⟩ := hslice _ (hmem t ht)
    refine ⟨hA, fun htT => hstart ?_, ⟨H', hH', hrest⟩, hemb, hsm, fun x v w => ?_,
      fun x K hKQ hx => ?_⟩
    · have : -(T / Q) < t / Q := by
        rw [← neg_div]
        exact div_lt_div_of_pos_right htT hQ
      linarith
    · rw [scaleMetric_inner hQ, scaleMetric_inner hQ, hiso]
    · have ht0 : 0 ≤ S.finish + t / Q := (sub_nonneg.2 hs).trans (hmem t ht).1
      have : Nonempty U := ⟨x⟩
      set Ψ := hemb.toOpenPartialHomeomorph (fun z : U => Φ (S.finish + t / Q) z)
      rw [Global.scal_scaleMetric hQ, Global.scal_comp_eq (Φ := Ψ) hsm.contMDiffOn
        (fun z _ v w => hiso z v w) (mem_univ x), inv_mul_le_iff₀ hQ] at hx
      rw [Global.derivSq_scaleMetric hQ, Geometrisation.derivSq_comp_eq (Φ := Ψ) hsm.contMDiffOn
        (fun z _ v w => hiso z v w) (mem_univ x) 0, inv_mul_le_iff₀ (by positivity)]
      refine ((hH'.isValid.pinched _ hA).derivSq_zero_le_of_scal_le (Q := K * Q) ht0 hKQ
        (hx.trans_eq (by ring))).trans_eq ?_
      ring
  · have hz : S.finish + (0 : ℝ) / Q = S.finish := by simp
    simp only [hz, scaleMetric_inner hQ, hfin x v w]
  · rw [hscal x B]
    refine ⟨fun hB t ht => ?_, fun hB r hr => ?_⟩
    · rw [Global.scal_scaleMetric hQ, mul_inv_cancel_left₀ hQ.ne']
      exact hB _ (hmem t ht)
    · have hb := hB ((r - S.finish) * Q)
        ⟨by
          have := mul_le_mul_of_nonneg_right hr.1 hQ.le
          rw [sub_mul, div_mul_cancel₀ T hQ.ne'] at this
          linarith, mul_nonpos_of_nonpos_of_nonneg (by linarith [hr.2]) hQ.le⟩
      simp only [mul_div_cancel_right₀ _ hQ.ne', add_sub_cancel] at hb
      rwa [Global.scal_scaleMetric hQ, mul_inv_cancel_left₀ hQ.ne'] at hb

end Surgery

end Riemannian
