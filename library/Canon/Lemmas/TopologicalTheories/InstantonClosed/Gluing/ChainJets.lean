/-
Solutions near a broken chain are near the spliced path with all derivatives.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SpliceJets
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.UniformDecay
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FlowGauge

/-!
# Solutions near a broken chain

Let solutions with bounded derivatives follow a first trajectory up to a neck, with all
derivatives, stay near its end along the neck, and follow a second trajectory after it. If that
end has a gap, the decay of the velocity along the neck makes all derivatives of the solutions
uniformly near those of the spliced path, so they are small in every norm of the glued problem.

* `FarTopology.InstantonClosed.eventually_jet_sub_preglue_le`: closeness on the three stretches.
* `FarTopology.InstantonClosed.exists_radius_eventually_jet_sub_preglue_le`: the neck from a gap.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- The forms of the time derivatives of a path of pairs are the iterated velocities. -/
theorem iterate_timeDeriv_snd (u : PairPath M) (j : ℕ) :
    (fun t => (timeDeriv^[j] u t).2) = formVelocity^[j] fun t => (u t).2 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl

/-- The derivatives along the frame subtract. -/
theorem iteratedDeriv_frame_sub (w : List (Fin 3)) {f g : M → ℍ[ℝ]}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) :
    e.iteratedDeriv w (f - g) = e.iteratedDeriv w f - e.iteratedDeriv w g := by
  have h := iteratedDeriv_add e w (hf.sub hg) hg
  simp only [sub_add_cancel] at h
  funext x
  exact eq_sub_of_add_eq (congrFun h x).symm

/-- A path that is exponentially near a connection is near it with all derivatives at large
times. -/
theorem eventually_jet_sub_const_le {S : Set ℝ} {l : Filter ℝ} (hl : S ∈ l)
    (habs : Tendsto (fun t : ℝ => |t|) l atTop) {A : ℝ → Form M} (hA : IsSmoothPath A)
    {η : Form M} (hη : IsConnection η) (h : IsExpSmall e S fun t => (0, A t - η)) (j : ℕ)
    (w : List (Fin 3)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r in l, ∀ p : Fin 3 × M,
      ‖_root_.iteratedDeriv j (fun s => e.iteratedDeriv w (A s p.1) p.2 -
        e.iteratedDeriv w (η p.1) p.2) r‖ ≤ ε := by
  obtain ⟨δ, hδ, hb⟩ := h
  obtain ⟨C, hC⟩ := hb j w
  have h0 : Tendsto (fun r : ℝ => C * Real.exp (-δ * |r|)) l (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (habs.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C
  filter_upwards [hl, h0.eventually_le_const hε] with r hr hre p
  have he : (fun s => e.iteratedDeriv w (A s p.1) p.2 - e.iteratedDeriv w (η p.1) p.2) =
      fun s => e.iteratedDeriv w ((A s - η) p.1) p.2 := funext fun s =>
    (congrFun (iteratedDeriv_frame_sub w (contMDiff_slice (hA p.1) s) (hη p.1).1) p.2).symm
  rw [he, iteratedDeriv_iteratedDeriv_velocity e (isSmoothPairPath_sub hA hη).2,
    ← iterate_timeDeriv_snd (fun t => ((0 : M → ℍ[ℝ]), A t - η))]
  exact ((hC r hr p.2).2 p.1).trans hre

omit [IsManifold (𝓡 3) ∞ M] in
/-- The spliced path of smooth paths is smooth. -/
theorem isSmoothPath_preglue {β : Form M} (hβ : IsConnection β) {A A' : ℝ → Form M}
    (hA : IsSmoothPath A) (hA' : IsSmoothPath A') (T : ℝ) :
    IsSmoothPath fun t => preglue β A A' T t := fun i => by
  have hb := (hβ i).1.comp (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (M := ℝ) (n := ∞))
  have hχ := contDiff_spliceCutOff.contMDiff.comp
    (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) (M := ℝ) (N := M) (n := ∞))
  have hs : ∀ {F : ℝ → Form M}, IsSmoothPath F → ∀ c : ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        fun p : ℝ × M => F (p.1 + c) i p.2 := fun hF c =>
    (hF i).comp ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd)
  have h' := hs hA' (-T)
  simp only [← sub_eq_add_neg] at h'
  exact hb.add ((hχ.smul ((hs hA T).sub hb)).add
    ((contMDiff_const.sub hχ).smul (h'.sub hb)))

/-- The derivatives along the frame of the spliced path are spliced. -/
theorem iteratedDeriv_preglue {β : Form M} (hβ : IsConnection β) {A A' : ℝ → Form M}
    (hA : IsSmoothPath A) (hA' : IsSmoothPath A') (T s : ℝ) (w : List (Fin 3)) (i : Fin 3)
    (x : M) :
    e.iteratedDeriv w (preglue β A A' T s i) x = e.iteratedDeriv w (β i) x +
      (spliceCutOff s • (e.iteratedDeriv w (A (s + T) i) x - e.iteratedDeriv w (β i) x) +
        (1 - spliceCutOff s) •
          (e.iteratedDeriv w (A' (s - T) i) x - e.iteratedDeriv w (β i) x)) := by
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (A (s + T) i - β i) :=
    (contMDiff_slice (hA i) (s + T)).sub (hβ i).1
  have hu' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (A' (s - T) i - β i) :=
    (contMDiff_slice (hA' i) (s - T)).sub (hβ i).1
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (spliceCutOff s • (A (s + T) i - β i)) :=
    (contMDiff_const (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ))).smul hu
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ((1 - spliceCutOff s) • (A' (s - T) i - β i)) :=
    (contMDiff_const (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ))).smul hu'
  refine (congrFun (iteratedDeriv_add e w (hβ i).1 (h1.add h2)) x).trans
    (congrArg (_ + ·) ?_)
  refine (congrFun (iteratedDeriv_add e w h1 h2) x).trans ?_
  rw [e.iteratedDeriv_const_smul w _ hu, e.iteratedDeriv_const_smul w _ hu',
    iteratedDeriv_frame_sub w (contMDiff_slice (hA i) (s + T)) (hβ i).1,
    iteratedDeriv_frame_sub w (contMDiff_slice (hA' i) (s - T)) (hβ i).1]
  rfl

variable [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}
  {α β γ : Form M} {A A' : ℝ → Form M} {B : ℕ → ℝ → Form M} {T : ℕ → ℝ}

/-- **A path near a broken chain with all derivatives is near the spliced path with all
derivatives**, uniformly on the cylinder. -/
theorem eventually_jet_sub_preglue_le (hβ : IsConnection β) (hA : IsFlowLine P π α β A)
    (hA' : IsFlowLine P π β γ A') (hB : ∀ n, IsSmoothPath (B n)) (hT : Tendsto T atTop atTop)
    (w : List (Fin 3))
    (hleft : ∀ j K, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ≤ K, ∀ i x,
      ‖e.iteratedDeriv w (formVelocity^[j] (B n) (t - T n) i) x -
        e.iteratedDeriv w (formVelocity^[j] A t i) x‖ ≤ ε)
    (hright : ∀ j K, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t, K ≤ t → ∀ i x,
      ‖e.iteratedDeriv w (formVelocity^[j] (B n) (t + T n) i) x -
        e.iteratedDeriv w (formVelocity^[j] A' t i) x‖ ≤ ε)
    (hneck : ∀ j, ∀ ε > 0, ∃ K, ∀ᶠ n in atTop, ∀ t ∈ Icc (-T n + K) (T n - K), ∀ i x,
      ‖e.iteratedDeriv w (formVelocity^[j] (B n) t i) x -
        e.iteratedDeriv w (formVelocity^[j] (fun _ => β) t i) x‖ ≤ ε)
    (j : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ t i x,
      ‖e.iteratedDeriv w (formVelocity^[j] (B n) t i) x -
        e.iteratedDeriv w (formVelocity^[j] (fun s => preglue β A A' (T n) s) t i) x‖ ≤ ε := by
  have hv : ∀ {F : ℝ → Form M}, IsSmoothPath F → ∀ (j : ℕ) (t : ℝ) i x,
      _root_.iteratedDeriv j (fun s => e.iteratedDeriv w (F s i) x) t =
        e.iteratedDeriv w (formVelocity^[j] F t i) x := fun hF j t i x =>
    congrFun (iteratedDeriv_iteratedDeriv_velocity e hF w i x j) t
  have hc : IsSmoothPath fun _ : ℝ => β := fun i => (hβ i).1.comp contMDiff_snd
  have key := eventually_iteratedDeriv_sub_splice_le
    (b := fun p : Fin 3 × M => e.iteratedDeriv w (β p.1) p.2)
    (f := fun p s => e.iteratedDeriv w (A s p.1) p.2)
    (f' := fun p s => e.iteratedDeriv w (A' s p.1) p.2)
    (B := fun n p s => e.iteratedDeriv w (B n s p.1) p.2)
    (fun p => contDiff_time (contMDiff_iteratedDeriv_family e (hA.2.1 p.1) w) p.2)
    (fun p => contDiff_time (contMDiff_iteratedDeriv_family e (hA'.2.1 p.1) w) p.2)
    (fun j ε hε => eventually_jet_sub_const_le (Ici_mem_atTop 0) tendsto_abs_atTop_atTop
      hA.2.1 hβ hA.2.2.2.2 j w hε)
    (fun j ε hε => eventually_jet_sub_const_le (Iic_mem_atBot 0) tendsto_abs_atBot_atTop
      hA'.2.1 hβ hA'.2.2.2.1 j w hε) hT
    (fun j K ε hε => (hleft j K ε hε).mono fun n hn t ht p => by
      rw [hv (hB n), hv hA.2.1]; exact hn t ht p.1 p.2)
    (fun j K ε hε => (hright j K ε hε).mono fun n hn t ht p => by
      rw [hv (hB n), hv hA'.2.1]; exact hn t ht p.1 p.2)
    (fun j ε hε => (hneck j ε hε).imp fun K hK => hK.mono fun n hn t ht p => by
      rw [hv (hB n), hv hc]; exact hn t ht p.1 p.2) j hε
  filter_upwards [key] with n hn t i x
  rw [← hv (hB n), ← hv (isSmoothPath_preglue hβ hA.2.1 hA'.2.1 (T n)),
    funext fun s => iteratedDeriv_preglue hβ hA.2.1 hA'.2.1 (T n) s w i x]
  exact hn t (i, x)

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- **Solutions near a chain through a connection with a gap are near the spliced path in all
derivatives**: along the neck it suffices to stay near the common end. -/
theorem exists_radius_eventually_jet_sub_preglue_le (hβ : IsConnection β) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hgap : ∀ u, IsSmoothPair u → u.1 = 0 → ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤
      C₀ * ∫ x, pairInner (hessian P π β u) (hessian P π β u) x ∂Manifold.frameVolume e.toFun)
    (D : ℕ → List (Fin 3) → ℝ) :
    ∃ R > 0, ∀ {α γ : Form M} {A A' : ℝ → Form M}, IsFlowLine P π α β A →
      IsFlowLine P π β γ A' → ∀ (B : ℕ → ℝ → Form M) (T : ℕ → ℝ) (K₀ : ℝ),
      (∀ n, IsSmoothPath (B n)) → (∀ n t, IsConnection (B n t)) →
      (∀ n t, formVelocity (B n) t = vectorField P π (B n t)) →
      (∀ n t k u i x, ‖e.iteratedDeriv u (formVelocity^[k + 1] (B n) t i) x‖ ≤ D k u) →
      Tendsto T atTop atTop →
      (∀ w j K, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ≤ K, ∀ i x,
        ‖e.iteratedDeriv w (formVelocity^[j] (B n) (t - T n) i) x -
          e.iteratedDeriv w (formVelocity^[j] A t i) x‖ ≤ ε) →
      (∀ w j K, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t, K ≤ t → ∀ i x,
        ‖e.iteratedDeriv w (formVelocity^[j] (B n) (t + T n) i) x -
          e.iteratedDeriv w (formVelocity^[j] A' t i) x‖ ≤ ε) →
      (∀ᶠ n in atTop, ∀ t ∈ Icc (-T n + K₀) (T n - K₀), ∀ i x,
        ‖B n t i x - β i x‖ ≤ R ∧ ‖formVelocity (B n) t i x‖ ≤ R) →
      ∀ w j, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
        ‖e.iteratedDeriv w (formVelocity^[j] (B n) t i) x -
          e.iteratedDeriv w (formVelocity^[j] (fun s => preglue β A A' (T n) s) t i) x‖ ≤ ε := by
  obtain ⟨R, hR, δ, hδ, hdec⟩ := exists_jet_decay_near (P := P) (π := π) hβ hC₀ hgap
  refine ⟨R, hR, fun {α γ A A'} hA hA' B T K₀ hB hBc hflow hD hT hleft hright hnear w j ε hε =>
    eventually_jet_sub_preglue_le hβ hA hA' hB hT w (hleft w) (hright w) (fun j ε hε => ?_) j hε⟩
  have hv : ∀ {F : ℝ → Form M}, IsSmoothPath F → ∀ (j : ℕ) (t : ℝ) i x,
      _root_.iteratedDeriv j (fun s => e.iteratedDeriv w (F s i) x) t =
        e.iteratedDeriv w (formVelocity^[j] F t i) x := fun hF j t i x =>
    congrFun (iteratedDeriv_iteratedDeriv_velocity e hF w i x j) t
  have hc : IsSmoothPath fun _ : ℝ => β := fun i => (hβ i).1.comp contMDiff_snd
  obtain ⟨K, hK⟩ := exists_neck_of_decay
    (b := fun p : Fin 3 × M => e.iteratedDeriv w (β p.1) p.2)
    (f := fun p s => e.iteratedDeriv w (A s p.1) p.2)
    (B := fun n p s => e.iteratedDeriv w (B n s p.1) p.2) (T := T)
    (fun n p => (contDiff_time (contMDiff_iteratedDeriv_family e (hB n p.1) w) p.2).differentiable
      (by simp))
    (fun ε hε => by
      obtain ⟨K, hK⟩ := eventually_atTop.1 (eventually_jet_sub_const_le (Ici_mem_atTop 0)
        tendsto_abs_atTop_atTop hA.2.1 hβ hA.2.2.2.2 0 w hε)
      exact ⟨K, fun r hr p => by simpa using hK r hr p⟩)
    (fun K ε hε => (hleft w 0 K ε hε).mono fun n hn p => hn K le_rfl p.1 p.2)
    (fun k => by
      obtain ⟨C, hC, hC'⟩ := hdec D k w
      refine ⟨C, δ, K₀, hC, hδ, hnear.mono fun n hn t ht p => ?_⟩
      rw [hv (hB n)]
      exact hC' (B n) (hB n) (hBc n) _ _ (fun q _ => hflow n q) hn
        (fun q _ k u i x => hD n q k u i x) t ht
        p.1 p.2) j hε
  exact ⟨K, hK.mono fun n hn t ht i x => by
    have h := hn t ht (i, x); rw [hv (hB n), hv hc] at h; exact h⟩

end FarTopology.InstantonClosed

end
