/-
Splices with a piece that does not move.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ChainJets
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.BrokenLimit

/-!
# Trivially broken paths

A path spliced to the constant path at one of its ends is, as the length of the splice grows,
uniformly near the path itself with all derivatives.  So paths near such a splice converge.

## Main results

* `FarTopology.InstantonClosed.eventually_jet_preglue_const_left`: a constant piece before.
* `FarTopology.InstantonClosed.eventually_jet_preglue_const_right`: a constant piece after.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {η : Form M} {L : ℝ → Form M} {S : ℕ → ℝ}

/-- The derivatives in time of the derivatives along the frame are those of the velocities. -/
theorem iteratedDeriv_slice_eq {F : ℝ → Form M} (hF : IsSmoothPath F) (j : ℕ) (w : List (Fin 3))
    (t : ℝ) (i : Fin 3) (x : M) :
    _root_.iteratedDeriv j (fun s => e.iteratedDeriv w (F s i) x) t =
      e.iteratedDeriv w (formVelocity^[j] F t i) x :=
  congrFun (iteratedDeriv_iteratedDeriv_velocity e hF w i x j) t

/-- **A constant piece before.**  The path at rest at the start of `L`, spliced to `L`, tends to
`L` uniformly with all derivatives. -/
theorem eventually_jet_preglue_const_left (hη : IsConnection η) (hL : IsSmoothPath L)
    (h : IsExpSmall e (Iic 0) fun t => (0, L t - η)) (hS : Tendsto S atTop atTop) (j : ℕ)
    (w : List (Fin 3)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ t i x,
      ‖e.iteratedDeriv w (formVelocity^[j]
          (fun s => preglue η (fun _ => η) L (S n / 2) (s + S n / 2)) t i) x -
        e.iteratedDeriv w (formVelocity^[j] L t i) x‖ ≤ ε := by
  have hc : IsSmoothPath fun _ : ℝ => η := fun i => (hη i).1.comp contMDiff_snd
  have hT : Tendsto (fun n => S n / 2) atTop atTop := hS.atTop_div_const two_pos
  set f : Fin 3 × M → ℝ → ℍ[ℝ] := fun p s => e.iteratedDeriv w (L s p.1) p.2
  set b : Fin 3 × M → ℍ[ℝ] := fun p => e.iteratedDeriv w (η p.1) p.2
  have hf : ∀ p, ContDiff ℝ ∞ (f p) := fun p =>
    contDiff_time (contMDiff_iteratedDeriv_family e (hL p.1) w) p.2
  have hlim : ∀ k, ∀ δ > 0, ∀ᶠ r in atBot, ∀ p,
      ‖_root_.iteratedDeriv k (fun s => f p s - b p) r‖ ≤ δ := fun k δ hδ =>
    eventually_jet_sub_const_le (Iic_mem_atBot 0) tendsto_abs_atBot_atTop hL hη h k w hδ
  have hsub : ∀ k p r r', _root_.iteratedDeriv k (f p) r -
      _root_.iteratedDeriv k (fun _ : ℝ => b p) r' =
        _root_.iteratedDeriv k (fun s => f p s - b p) r := fun k p r r' => by
    rw [show (fun s => f p s - b p) = f p - fun _ => b p from rfl,
      iteratedDeriv_sub ((hf p).of_le (by exact_mod_cast le_top)).contDiffAt
      contDiffAt_const, iteratedDeriv_const, iteratedDeriv_const]
  have key := eventually_iteratedDeriv_sub_splice_le (b := b) (f := fun p _ => b p) (f' := f)
    (B := fun n p s => f p (s - S n / 2)) (T := fun n => S n / 2) (fun _ => contDiff_const) hf
    (fun k δ hδ => Eventually.of_forall fun r p => by simp [hδ.le]) hlim hT
    (fun k K δ hδ => by
      obtain ⟨K', hK'⟩ := eventually_atBot.1 (hlim k δ hδ)
      filter_upwards [hS.eventually_ge_atTop (K - K')] with n hn t ht p
      simp only [iteratedDeriv_comp_sub_const, hsub]
      exact hK' _ (by linarith) p)
    (fun k K δ hδ => Eventually.of_forall fun n t _ p => by
      simp [iteratedDeriv_comp_sub_const, hδ.le])
    (fun k δ hδ => by
      obtain ⟨K', hK'⟩ := eventually_atBot.1 (hlim k δ hδ)
      refine ⟨-K', Eventually.of_forall fun n t ht p => ?_⟩
      simp only [iteratedDeriv_comp_sub_const, hsub]
      exact hK' _ (by linarith [ht.2]) p) j hε
  filter_upwards [key] with n hn t i x
  have hk := hn (t + S n / 2) (i, x)
  simp only [iteratedDeriv_comp_sub_const, add_sub_cancel_right] at hk
  simp only [f, b] at hk
  rw [← funext fun s => iteratedDeriv_preglue (e := e) hη hc hL (S n / 2) s w i x,
    iteratedDeriv_slice_eq hL, iteratedDeriv_slice_eq (isSmoothPath_preglue hη hc hL _),
    norm_sub_rev] at hk
  rw [iterate_formVelocity_comp_add]
  exact hk

/-- **A constant piece after.**  The path `L` spliced to the path at rest at its end tends to `L`
uniformly with all derivatives. -/
theorem eventually_jet_preglue_const_right (hη : IsConnection η) (hL : IsSmoothPath L)
    (h : IsExpSmall e (Ici 0) fun t => (0, L t - η)) (hS : Tendsto S atTop atTop) (j : ℕ)
    (w : List (Fin 3)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ t i x,
      ‖e.iteratedDeriv w (formVelocity^[j]
          (fun s => preglue η L (fun _ => η) (S n / 2) (s - S n / 2)) t i) x -
        e.iteratedDeriv w (formVelocity^[j] L t i) x‖ ≤ ε := by
  have hc : IsSmoothPath fun _ : ℝ => η := fun i => (hη i).1.comp contMDiff_snd
  have hT : Tendsto (fun n => S n / 2) atTop atTop := hS.atTop_div_const two_pos
  set f : Fin 3 × M → ℝ → ℍ[ℝ] := fun p s => e.iteratedDeriv w (L s p.1) p.2
  set b : Fin 3 × M → ℍ[ℝ] := fun p => e.iteratedDeriv w (η p.1) p.2
  have hf : ∀ p, ContDiff ℝ ∞ (f p) := fun p =>
    contDiff_time (contMDiff_iteratedDeriv_family e (hL p.1) w) p.2
  have hlim : ∀ k, ∀ δ > 0, ∀ᶠ r in atTop, ∀ p,
      ‖_root_.iteratedDeriv k (fun s => f p s - b p) r‖ ≤ δ := fun k δ hδ =>
    eventually_jet_sub_const_le (Ici_mem_atTop 0) tendsto_abs_atTop_atTop hL hη h k w hδ
  have hsub : ∀ k p r r', _root_.iteratedDeriv k (f p) r -
      _root_.iteratedDeriv k (fun _ : ℝ => b p) r' =
        _root_.iteratedDeriv k (fun s => f p s - b p) r := fun k p r r' => by
    rw [show (fun s => f p s - b p) = f p - fun _ => b p from rfl,
      iteratedDeriv_sub ((hf p).of_le (by exact_mod_cast le_top)).contDiffAt
      contDiffAt_const, iteratedDeriv_const, iteratedDeriv_const]
  have key := eventually_iteratedDeriv_sub_splice_le (b := b) (f := f) (f' := fun p _ => b p)
    (B := fun n p s => f p (s + S n / 2)) (T := fun n => S n / 2) hf (fun _ => contDiff_const)
    hlim (fun k δ hδ => Eventually.of_forall fun r p => by simp [hδ.le]) hT
    (fun k K δ hδ => Eventually.of_forall fun n t _ p => by
      simp [iteratedDeriv_comp_add_const, hδ.le])
    (fun k K δ hδ => by
      obtain ⟨K', hK'⟩ := eventually_atTop.1 (hlim k δ hδ)
      filter_upwards [hS.eventually_ge_atTop (K' - K)] with n hn t ht p
      simp only [iteratedDeriv_comp_add_const, hsub]
      exact hK' _ (by linarith) p)
    (fun k δ hδ => by
      obtain ⟨K', hK'⟩ := eventually_atTop.1 (hlim k δ hδ)
      refine ⟨K', Eventually.of_forall fun n t ht p => ?_⟩
      simp only [iteratedDeriv_comp_add_const, hsub]
      exact hK' _ (by linarith [ht.1]) p) j hε
  filter_upwards [key] with n hn t i x
  have hk := hn (t + -(S n / 2)) (i, x)
  simp only [iteratedDeriv_comp_add_const, neg_add_cancel_right] at hk
  simp only [f, b] at hk
  rw [← funext fun s => iteratedDeriv_preglue (e := e) hη hL hc (S n / 2) s w i x,
    iteratedDeriv_slice_eq hL, iteratedDeriv_slice_eq (isSmoothPath_preglue hη hL hc _),
    norm_sub_rev] at hk
  simp only [sub_eq_add_neg _ (S n / 2), iterate_formVelocity_comp_add]
  exact hk

end FarTopology.InstantonClosed

end
