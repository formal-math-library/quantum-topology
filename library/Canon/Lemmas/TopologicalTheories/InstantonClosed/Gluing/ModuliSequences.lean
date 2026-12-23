/-
Sequences in the moduli space of solutions of index one.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.FiniteSolutions
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ModuliSpace
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TrivialBreaking
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyBrokenLimit

/-!
# Sequences of solutions of index one

When every sequence of solutions of index one has a subsequence with uniform exponential decay,
or with decay away from the time `0` and a time going to one of the infinities, limits of the
first kind are again of index one, and solutions near spliced broken ones lie far out on
half-lines of solutions, every sequence of the moduli space subconverges or goes out along the
half-lines.  A breaking whose trajectory rests is none: there the sequence converges.

## Main results

* `FarTopology.InstantonClosed.exists_subseq_tendsto_or_mem_ends`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π') (d : OrientationData P π) (d' : OrientationData P' π')

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- A path at rest tends exponentially to its value only. -/
theorem eq_of_isExpSmall_const {S : Set ℝ} {l : Filter ℝ} [l.NeBot] (hl : S ∈ l)
    (habs : Tendsto (fun t : ℝ => |t|) l atTop) {η γ : Form M} (hη : IsConnection η)
    (hγ : IsConnection γ) (h : IsExpSmall e S fun _ => (0, η - γ)) : η = γ :=
  funext fun i => funext fun x => tendsto_nhds_unique tendsto_const_nhds
    (tendsto_iteratedDeriv_of_isExpSmall (B := fun _ => η) (fun _ i => (hη i).1) hγ
      (s := id) hl habs h [] i x)

omit [T2Space M] [ConnectedSpace M] in
/-- **Solutions converging with all derivatives converge in the moduli space** if their limit has
index one. -/
theorem exists_tendsto_of_jets {a : IrreducibleCriticalClass P π}
    {c : IrreducibleCriticalClass P' π'} {u : ℕ → moduliSpace H d d' a c} {A : ℕ → ℝ → Form M}
    (hu : ∀ n t x i, (u n).1 (t, x) i = A n t i x) {B : ℝ → Form M} {k : M → ℍ[ℝ]}
    (hk : k ∈ gaugeGroup M)
    (hB : IsIndexOneSolution H (d.rep a) (gaugeTransform e' k (d'.rep c)) B)
    (huni : ∀ i, TendstoUniformly (fun n (p : ℝ × M) => A n p.1 i p.2) (fun p => B p.1 i p.2)
      atTop) : ∃ x, Tendsto u atTop (𝓝 x) := by
  obtain ⟨F, hF, hFB⟩ := exists_mem_moduliSpace (d := d) (d' := d') (a := a) (c := c) hk hB
  refine ⟨⟨F, hF⟩, tendsto_subtype_rng.2 ?_⟩
  refine tendsto_pathSpace_iff.2 fun K ε hε => ?_
  filter_upwards [eventually_all.2 fun i =>
    Metric.tendstoUniformly_iff.1 (huni i) ε hε] with n hn t _ x
  refine (pi_norm_le_iff_of_nonneg hε.le).2 fun i => ?_
  simp only [Pi.sub_apply, hu, hFB]
  rw [← dist_eq_norm, dist_comm]
  exact (hn i (t, x)).le

/-- **Every sequence subconverges or goes out along the half-lines.**  The hypotheses are the
decay of subsequences, the persistence of the index in limits, and the surjectivity of the gluing
near a broken solution on either side, where the trajectory moves. -/
theorem exists_subseq_tendsto_or_mem_ends (a : IrreducibleCriticalClass P π)
    (c : IrreducibleCriticalClass P' π') {ι : Type*} (E : ι → ℝ → moduliSpace H d d' a c) (T₀ : ℝ)
    (hdec : ∀ A : ℕ → ℝ → Form M, (∀ n, ∃ g ∈ gaugeGroup M,
      IsIndexOneSolution H (d.rep a) (gaugeTransform e' g (d'.rep c)) (A n)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ,
        (∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
          C j w * Real.exp (-δ * |t|)) ∨
        ∃ S : ℕ → ℝ, (∀ n, 0 ≤ S n) ∧ Tendsto S atTop atTop ∧
          ((∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
            C j w * (Real.exp (-δ * |t + S n|) + Real.exp (-δ * |t|))) ∨
          ∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
            C j w * (Real.exp (-δ * |t|) + Real.exp (-δ * |t - S n|))))
    (hclosed : ∀ (A : ℕ → ℝ → Form M) (B : ℝ → Form M), ∀ g ∈ gaugeGroup M,
      (∀ n, ∃ g ∈ gaugeGroup M,
        IsIndexOneSolution H (d.rep a) (gaugeTransform e' g (d'.rep c)) (A n)) →
      H.IsFlowLine (d.rep a) (gaugeTransform e' g (d'.rep c)) B →
      (∀ j w i, TendstoUniformly
        (fun n (p : ℝ × M) => e.iteratedDeriv w (formVelocity^[j] (A n) p.1 i) p.2)
        (fun p => e.iteratedDeriv w (formVelocity^[j] B p.1 i) p.2) atTop) →
      IsIndexOneSolution H (d.rep a) (gaugeTransform e' g (d'.rep c)) B)
    (hleft : ∀ (u : ℕ → moduliSpace H d d' a c) (A : ℕ → ℝ → Form M) (S : ℕ → ℝ)
      (L L' : ℝ → Form M), ∀ η ∈ criticalSet P π, ∀ g ∈ gaugeGroup M, Tendsto S atTop atTop →
      (∃ t, L t ≠ d.rep a) →
      InstantonFloer.Closed.IsFlowLine P π (d.rep a) η L →
      H.IsFlowLine η (gaugeTransform e' g (d'.rep c)) L' →
      (∀ n t x i, (u n).1 (t, x) i = A n t i x) →
      (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x, ‖e.iteratedDeriv w (formVelocity^[j] (A n) t i) x -
        e.iteratedDeriv w (formVelocity^[j]
          (fun s => preglue η L L' (S n / 2) (s + S n / 2)) t i) x‖ ≤ ε) →
      ∀ T, T₀ ≤ T → ∀ᶠ n in atTop, u n ∈ ⋃ i, E i '' Ioi T)
    (hright : ∀ (u : ℕ → moduliSpace H d d' a c) (A : ℕ → ℝ → Form M) (S : ℕ → ℝ)
      (L L' : ℝ → Form M), ∀ η ∈ criticalSet P' π', ∀ g ∈ gaugeGroup M, Tendsto S atTop atTop →
      (∃ t, L' t ≠ gaugeTransform e' g (d'.rep c)) →
      H.IsFlowLine (d.rep a) η L →
      InstantonFloer.Closed.IsFlowLine P' π' η (gaugeTransform e' g (d'.rep c)) L' →
      (∀ n t x i, (u n).1 (t, x) i = A n t i x) →
      (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x, ‖e.iteratedDeriv w (formVelocity^[j] (A n) t i) x -
        e.iteratedDeriv w (formVelocity^[j]
          (fun s => preglue η L L' (S n / 2) (s - S n / 2)) t i) x‖ ≤ ε) →
      ∀ T, T₀ ≤ T → ∀ᶠ n in atTop, u n ∈ ⋃ i, E i '' Ioi T)
    (u : ℕ → moduliSpace H d d' a c) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ((∃ x, Tendsto (u ∘ r) atTop (𝓝 x)) ∨
      ∀ T, T₀ ≤ T → ∀ᶠ n in atTop, u (r n) ∈ ⋃ i, E i '' Ioi T) := by
  choose A g hg hA hu using fun n => (u n).2
  obtain ⟨φ, hφ, δ, hδ, C, hC⟩ := hdec A fun n => ⟨g n, hg n, hA n⟩
  have hα := isConnection_rep d a
  have hb := isConnection_rep d' c
  have hline : ∀ n, H.IsFlowLine (d.rep a) (gaugeTransform e' (g (φ n)) (d'.rep c)) (A (φ n)) :=
    fun n => (hA _).1
  rcases hC with hC | ⟨S, hS, hS', hC | hC⟩
  · obtain ⟨ψ, B, γ, hψ, hγ, hB, hend, huni⟩ :=
      exists_subseq_isFlowLine_of_decay H hα hline hδ hC
    obtain ⟨k, hk, rfl⟩ := exists_gauge_eq_of_tendstoUniformly hb (fun n => hg (φ (ψ n))) hγ hend
    exact ⟨φ ∘ ψ, hφ.comp hψ, .inl (exists_tendsto_of_jets H d d' (fun n => hu (φ (ψ n))) hk
      (hclosed (fun n => A (φ (ψ n))) B k hk (fun n => ⟨_, hg _, hA _⟩) hB huni)
      fun i => huni 0 [] i)⟩
  · obtain ⟨ψ, L, L', η, γ, hψ, hη, hγ, hL, hL', hend, hclose⟩ :=
      exists_subseq_leftBroken_of_decay H hα hline hS hS' hδ hC
    obtain ⟨k, hk, rfl⟩ := exists_gauge_eq_of_tendstoUniformly hb (fun n => hg (φ (ψ n))) hγ hend
    by_cases hmove : ∃ t, L t ≠ d.rep a
    · exact ⟨φ ∘ ψ, hφ.comp hψ, .inr (hleft (u ∘ (φ ∘ ψ)) (fun n => A (φ (ψ n)))
        (fun n => S (ψ n)) L L' η hη k hk (hS'.comp hψ.tendsto_atTop) hmove hL hL'
        (fun n => hu (φ (ψ n))) hclose)⟩
    -- a trajectory at rest: the sequence converges to the solution
    push Not at hmove
    obtain rfl : L = fun _ => d.rep a := funext hmove
    obtain rfl : d.rep a = η :=
      eq_of_isExpSmall_const (Ici_mem_atTop 0) tendsto_abs_atTop_atTop hα hη.1 hL.2.2.2.2
    have huni : ∀ j w i, TendstoUniformly
        (fun n (p : ℝ × M) => e.iteratedDeriv w (formVelocity^[j] (A (φ (ψ n))) p.1 i) p.2)
        (fun p => e.iteratedDeriv w (formVelocity^[j] L' p.1 i) p.2) atTop := fun j w i =>
      Metric.tendstoUniformly_iff.2 fun ε hε => by
        filter_upwards [hclose j w (ε / 3) (by linarith), eventually_jet_preglue_const_left hα
          hL'.2.1 hL'.2.2.2.1 (hS'.comp hψ.tendsto_atTop) j w (show 0 < ε / 3 by linarith)]
          with n h₁ h₂ p
        rw [dist_eq_norm, norm_sub_rev]
        exact lt_of_le_of_lt ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
          (add_le_add (h₁ p.1 i p.2) (h₂ p.1 i p.2))) (by linarith)
    exact ⟨φ ∘ ψ, hφ.comp hψ, .inl (exists_tendsto_of_jets H d d' (fun n => hu (φ (ψ n))) hk
      (hclosed _ L' k hk (fun n => ⟨_, hg _, hA _⟩) hL' huni) fun i => huni 0 [] i)⟩
  · obtain ⟨ψ, L, L', η, γ, hψ, hη, hγ, hL, hL', hend, hclose⟩ :=
      exists_subseq_rightBroken_of_decay H hα
        (fun n => isConnection_gaugeTransform e' (hg (φ n)) hb) hline hS hS' hδ hC
    obtain ⟨k, hk, rfl⟩ := exists_gauge_eq_of_tendstoUniformly hb (fun n => hg (φ (ψ n))) hγ hend
    by_cases hmove : ∃ t, L' t ≠ gaugeTransform e' k (d'.rep c)
    · exact ⟨φ ∘ ψ, hφ.comp hψ, .inr (hright (u ∘ (φ ∘ ψ)) (fun n => A (φ (ψ n)))
        (fun n => S (ψ n)) L L' η hη k hk (hS'.comp hψ.tendsto_atTop) hmove hL hL'
        (fun n => hu (φ (ψ n))) hclose)⟩
    push Not at hmove
    obtain rfl : L' = fun _ => gaugeTransform e' k (d'.rep c) := funext hmove
    obtain rfl : gaugeTransform e' k (d'.rep c) = η :=
      eq_of_isExpSmall_const (Iic_mem_atBot 0) tendsto_abs_atBot_atTop hγ hη.1 hL'.2.2.2.1
    have huni : ∀ j w i, TendstoUniformly
        (fun n (p : ℝ × M) => e.iteratedDeriv w (formVelocity^[j] (A (φ (ψ n))) p.1 i) p.2)
        (fun p => e.iteratedDeriv w (formVelocity^[j] L p.1 i) p.2) atTop := fun j w i =>
      Metric.tendstoUniformly_iff.2 fun ε hε => by
        filter_upwards [hclose j w (ε / 3) (by linarith), eventually_jet_preglue_const_right hγ
          hL.2.1 hL.2.2.2.2 (hS'.comp hψ.tendsto_atTop) j w (show 0 < ε / 3 by linarith)]
          with n h₁ h₂ p
        rw [dist_eq_norm, norm_sub_rev]
        exact lt_of_le_of_lt ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
          (add_le_add (h₁ p.1 i p.2) (h₂ p.1 i p.2))) (by linarith)
    exact ⟨φ ∘ ψ, hφ.comp hψ, .inl (exists_tendsto_of_jets H d d' (fun n => hu (φ (ψ n))) hk
      (hclosed _ L k hk (fun n => ⟨_, hg _, hA _⟩) hL huni) fun i => huni 0 [] i)⟩

end FarTopology.InstantonClosed

end
