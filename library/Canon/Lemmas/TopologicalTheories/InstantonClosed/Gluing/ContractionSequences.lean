/-
The sequences in the moduli space of a contraction.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionBroken
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionCompactness
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HomotopyInverse
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ModuliSequences

/-!
# Sequences in the moduli space of a contraction

Near an end of its parameter a contraction does not move, so there the points of the moduli space
are rigid solutions of the end with any parameter.  Hence sequences whose parameters tend to an
end lie far out on the half-lines of these solutions; at the end `1` these are constant.  When the
other sequences have subsequences with uniform decay about one centre or about `0` and a time
going to one of the infinities, and solutions near spliced broken ones with moving trajectories lie
far out on half-lines, every sequence subconverges or goes out along the half-lines: next to a
trajectory at rest it converges.

## Main results

* `FarTopology.InstantonClosed.eventually_mem_ends_of_flat`: the sequences going to an end.
* `FarTopology.InstantonClosed.eventually_mem_constant_end`: those going to `1`.
* `FarTopology.InstantonClosed.exists_subseq_tendsto_or_mem_contractionEnds`: all sequences.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  {e e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} {H : Homotopy P π P' π'}
  {K : Homotopy P' π' P π} {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ} {F : ℝ → ℝ → OrientedFrame o}
  {d : OrientationData P π} {a z : IrreducibleCriticalClass P π}

/-- A point of the moduli space at a parameter near which nothing moves is a solution without
kernel in the path. -/
theorem exists_rigid_of_mem_parametrisedModuli (p : parametrisedModuli H K T c F d a z)
    (hev : ∀ᶠ s in 𝓝 p.1.1, F s = F p.1.1 ∧
      contractionGradient H K T c s = contractionGradient H K T c p.1.1) :
    ∃ g ∈ gaugeGroup M, IsPathSolution e (F p.1.1) (contractionGradient H K T c p.1.1) (d.rep a)
        (gaugeTransform e g (d.rep z)) (fun t i x => p.1.2 (t, x) i) ∧
      ∀ u ∈ sections e, pathLinearization e (F p.1.1) (contractionGradient H K T c p.1.1)
        (fun t i x => p.1.2 (t, x) i) u = 0 → u = 0 := by
  obtain ⟨B, g, hg, hsol, ⟨τ₀, v₀, -, hne, -, hline⟩, hB⟩ := p.2.2
  obtain rfl : B = fun t i x => p.1.2 (t, x) i :=
    funext fun t => funext fun i => funext fun x => (hB t x i).symm
  obtain ⟨s, hs, hv⟩ := hline 1 0
    ((Set.ext_iff.1 Cylinder.coe_sectionsSubmodule 0).1 (Submodule.zero_mem _))
    (by rw [parametrisedLinearization_of_eventually hev, pathLinearization_zero])
  have hv₀ : v₀ = 0 := (smul_eq_zero.1 hv.symm).resolve_left fun h => by simp [h] at hs
  refine ⟨g, hg, hsol, fun u hu h => ?_⟩
  obtain ⟨r, -, hr⟩ := hline 0 u hu (by rwa [parametrisedLinearization_of_eventually hev])
  rw [hr, hv₀, smul_zero]

/-- **Sequences going to an end of the parameter lie far out on its half-lines.**  Let the
contraction not move near `l`, let each rigid solution there be that of one of the half-lines,
whose parameter is `ρ`, and let `ρ` reach every parameter near `l` from arbitrarily far out. -/
theorem eventually_mem_ends_of_flat {U : Set ℝ} (hU : IsOpen U) {l r₀ : ℝ} (hlU : l ∈ U)
    (hFU : ∀ r ∈ U, F r = F r₀)
    (hGU : ∀ r ∈ U, contractionGradient H K T c r = contractionGradient H K T c r₀)
    {ι : Type*} {f : ι → ℝ → parametrisedModuli H K T c F d a z} {ρ : ℝ → ℝ} {T₀ : ℝ}
    (hρ : ∀ τ, T₀ ≤ τ → ∀ᶠ r in 𝓝[Ioo 0 1] l, r ∈ ρ '' Ioi τ)
    (hrigid : ∀ g ∈ gaugeGroup M, ∀ B,
      IsPathSolution e (F r₀) (contractionGradient H K T c r₀) (d.rep a)
        (gaugeTransform e g (d.rep z)) B →
      (∀ u ∈ sections e,
        pathLinearization e (F r₀) (contractionGradient H K T c r₀) B u = 0 → u = 0) →
      ∃ i, ∀ τ, T₀ ≤ τ → (f i τ).1.1 = ρ τ ∧ ∀ t x k, (f i τ).1.2 (t, x) k = B t k x)
    {u : ℕ → parametrisedModuli H K T c F d a z}
    (hu : Tendsto (fun n => (u n).1.1) atTop (𝓝 l)) {τ : ℝ} (hτ : T₀ ≤ τ) :
    ∀ᶠ n in atTop, u n ∈ ⋃ i, f i '' Ioi τ := by
  filter_upwards [hu.eventually (hU.mem_nhds hlU),
    (tendsto_nhdsWithin_iff.2 ⟨hu, Eventually.of_forall fun n => (u n).2.1⟩).eventually
      (hρ τ hτ)] with n hnU hnρ
  obtain ⟨τ', hτ', hρτ'⟩ := hnρ
  obtain ⟨g, hg, hsol, hinj⟩ := exists_rigid_of_mem_parametrisedModuli (u n)
    (by filter_upwards [hU.mem_nhds hnU] with s hs
        exact ⟨(hFU s hs).trans (hFU _ hnU).symm, (hGU s hs).trans (hGU _ hnU).symm⟩)
  rw [hFU _ hnU, hGU _ hnU] at hsol hinj
  obtain ⟨i, hi⟩ := hrigid g hg _ hsol hinj
  obtain ⟨hi₁, hi₂⟩ := hi τ' (hτ.trans (le_of_lt hτ'))
  refine mem_iUnion.2 ⟨i, τ', hτ', Subtype.ext (Prod.ext (hi₁.trans hρτ') ?_)⟩
  exact ContinuousMap.ext fun q => funext fun k => hi₂ q.1 q.2 k

variable [T2Space M] [CompactSpace M]

/-- **Sequences going to the end `1` of the parameter lie far out on the constant half-line**,
which is there only when the two classes are equal. -/
theorem eventually_mem_constant_end (hF : ∀ r, 3 / 4 ≤ r → F r = F 1) (hF1 : ∀ t, F 1 t = e)
    (hc : ∀ r, 3 / 4 ≤ r → c r = 0) {ι : Type*} {f : ι → ℝ → parametrisedModuli H K T c F d a z}
    {T₀ : ℝ} (hT₀ : 5 ≤ T₀)
    (hf : a = z → ∃ i, ∀ τ, T₀ ≤ τ →
      (f i τ).1.1 = 1 - (max τ 5)⁻¹ ∧ ∀ t x k, (f i τ).1.2 (t, x) k = d.rep a k x)
    {u : ℕ → parametrisedModuli H K T c F d a z}
    (hu : Tendsto (fun n => (u n).1.1) atTop (𝓝 1)) {τ : ℝ} (hτ : T₀ ≤ τ) :
    ∀ᶠ n in atTop, u n ∈ ⋃ i, f i '' Ioi τ := by
  refine eventually_mem_ends_of_flat (U := Ioi (3 / 4 : ℝ)) (r₀ := 1) isOpen_Ioi
    (by norm_num [mem_Ioi]) (fun r hr => hF r (le_of_lt hr))
    (fun r hr => contractionGradient_congr H K (contractionStep_eq_of_notMem.2 (le_of_lt hr))
      ((hc r (le_of_lt hr)).trans (hc 1 (by norm_num)).symm))
    (ρ := fun s => 1 - (max s 5)⁻¹) (fun s hs => ?_) (fun g hg B hsol hinj => ?_) hu hτ
  · have hs0 : 0 < s := by linarith
    filter_upwards [inter_mem_nhdsWithin _ (Ioi_mem_nhds
      (show 1 - s⁻¹ < 1 by simpa using hs0))] with r hr
    have h1 : 0 < 1 - r := sub_pos.2 hr.1.2
    have h2 : s < (1 - r)⁻¹ := (lt_inv_comm₀ hs0 h1).2 (by linarith [mem_Ioi.1 hr.2])
    exact ⟨(1 - r)⁻¹, h2, by simp [max_eq_left ((hT₀.trans hs).trans h2.le)]⟩
  · obtain ⟨haz, rfl⟩ := rigid_flowLine_subset d hg
      ((isPathSolution_contraction_one H K hF1 (hc 1 (by norm_num)) _ _ _).1 hsol)
      fun u hu h => hinj u hu (by rwa [pathLinearization_contraction_one H K hF1
        (hc 1 (by norm_num))])
    exact hf haz

variable [ConnectedSpace M]

/-- **Every sequence subconverges or goes out along the half-lines.**  The hypotheses are the
decay of subsequences with parameters tending inside the interval, the line of kernel of limits,
the surjectivity of the gluing near broken solutions on either side and the two ends of the
parameter. -/
theorem exists_subseq_tendsto_or_mem_contractionEnds {ρ : ℝ × ℝ → P.Element}
    (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
    (hρ : Continuous ρ) (hc : ∀ r t i, c r t i = (ρ (r, t)).1 i) (hT : 0 ≤ T)
    (hFT : ∀ r t, T + 1 ≤ |t| → F r t = e) (hcT : ∀ r t, T + 1 ≤ |t| → c r t = 0)
    {ι : Type*} (f : ι → ℝ → parametrisedModuli H K T c F d a z) (T₀ : ℝ)
    (hdec : ∀ u : ℕ → parametrisedModuli H K T c F d a z, ∀ r₀ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n => (u n).1.1) atTop (𝓝 r₀) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ,
        (∀ n j w t i x, ‖e.iteratedDeriv w
          (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
            C j w * Real.exp (-δ * |t|)) ∨
        ∃ S : ℕ → ℝ, (∀ n, 0 ≤ S n) ∧ Tendsto S atTop atTop ∧
          ((∀ n j w t i x, ‖e.iteratedDeriv w
            (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
              C j w * (Real.exp (-δ * |t + S n|) + Real.exp (-δ * |t|))) ∨
          ∀ n j w t i x, ‖e.iteratedDeriv w
            (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
              C j w * (Real.exp (-δ * |t|) + Real.exp (-δ * |t - S n|))))
    (hline : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ g ∈ gaugeGroup M, ∀ L,
      IsPathSolution e (F r) (contractionGradient H K T c r) (d.rep a)
        (gaugeTransform e g (d.rep z)) L →
      ∀ v : ℕ → parametrisedModuli H K T c F d a z,
        Tendsto (fun n => (v n).1.1) atTop (𝓝 r) →
        (∀ j w i, TendstoUniformly
          (fun n (q : ℝ × M) => e.iteratedDeriv w
            (formVelocity^[j] (fun t i x => (v n).1.2 (t, x) i) q.1 i) q.2)
          (fun q => e.iteratedDeriv w (formVelocity^[j] L q.1 i) q.2) atTop) →
        ∃ (τ₀ : ℝ) (v₀ : PairPath M), v₀ ∈ sections e ∧ (τ₀ ≠ 0 ∨ v₀ ≠ 0) ∧
          parametrisedLinearization e F (contractionGradient H K T c) r L τ₀ v₀ = 0 ∧
          ∀ τ, ∀ u ∈ sections e,
            parametrisedLinearization e F (contractionGradient H K T c) r L τ u = 0 →
              ∃ s : ℝ, τ = s * τ₀ ∧ u = s • v₀)
    (hleft : ∀ (u : ℕ → parametrisedModuli H K T c F d a z) (S : ℕ → ℝ) (L L' : ℝ → Form M),
      ∀ r₀ ∈ Ioo (0 : ℝ) 1, ∀ η ∈ criticalSet P π, ∀ g ∈ gaugeGroup M,
      Tendsto (fun n => (u n).1.1) atTop (𝓝 r₀) → Tendsto S atTop atTop →
      (∃ t, L t ≠ d.rep a) → IsFlowLine P π (d.rep a) η L →
      IsPathSolution e (F r₀) (contractionGradient H K T c r₀) η
        (gaugeTransform e g (d.rep z)) L' →
      (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x, ‖e.iteratedDeriv w
        (formVelocity^[j] (fun t i x => (u n).1.2 (t, x) i) t i) x -
          e.iteratedDeriv w (formVelocity^[j]
            (fun s => preglue η L L' (S n / 2) (s + S n / 2)) t i) x‖ ≤ ε) →
      ∀ τ, T₀ ≤ τ → ∀ᶠ n in atTop, u n ∈ ⋃ i, f i '' Ioi τ)
    (hright : ∀ (u : ℕ → parametrisedModuli H K T c F d a z) (S : ℕ → ℝ) (L L' : ℝ → Form M),
      ∀ r₀ ∈ Ioo (0 : ℝ) 1, ∀ η ∈ criticalSet P π, ∀ g ∈ gaugeGroup M,
      Tendsto (fun n => (u n).1.1) atTop (𝓝 r₀) → Tendsto S atTop atTop →
      (∃ t, L' t ≠ gaugeTransform e g (d.rep z)) →
      IsPathSolution e (F r₀) (contractionGradient H K T c r₀) (d.rep a) η L →
      IsFlowLine P π η (gaugeTransform e g (d.rep z)) L' →
      (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x, ‖e.iteratedDeriv w
        (formVelocity^[j] (fun t i x => (u n).1.2 (t, x) i) t i) x -
          e.iteratedDeriv w (formVelocity^[j]
            (fun s => preglue η L L' (S n / 2) (s - S n / 2)) t i) x‖ ≤ ε) →
      ∀ τ, T₀ ≤ τ → ∀ᶠ n in atTop, u n ∈ ⋃ i, f i '' Ioi τ)
    (hzero : ∀ u : ℕ → parametrisedModuli H K T c F d a z,
      Tendsto (fun n => (u n).1.1) atTop (𝓝 0) →
        ∀ τ, T₀ ≤ τ → ∀ᶠ n in atTop, u n ∈ ⋃ i, f i '' Ioi τ)
    (hone : ∀ u : ℕ → parametrisedModuli H K T c F d a z,
      Tendsto (fun n => (u n).1.1) atTop (𝓝 1) →
        ∀ τ, T₀ ≤ τ → ∀ᶠ n in atTop, u n ∈ ⋃ i, f i '' Ioi τ)
    (u : ℕ → parametrisedModuli H K T c F d a z) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ((∃ x, Tendsto (u ∘ r) atTop (𝓝 x)) ∨
      ∀ τ, T₀ ≤ τ → ∀ᶠ n in atTop, u (r n) ∈ ⋃ i, f i '' Ioi τ) := by
  obtain ⟨r₀, hr₀, θ, hθ, hlim⟩ :=
    isCompact_Icc.tendsto_subseq fun n => Ioo_subset_Icc_self (u n).2.1
  rcases eq_or_lt_of_le hr₀.1 with h0 | h0
  · exact ⟨θ, hθ, .inr (hzero (u ∘ θ) (by rw [h0]; exact hlim))⟩
  rcases eq_or_lt_of_le hr₀.2 with h1 | h1
  · exact ⟨θ, hθ, .inr (hone (u ∘ θ) (by rw [← h1]; exact hlim))⟩
  obtain ⟨φ, hφ, δ, hδ, C, hC⟩ := hdec (u ∘ θ) r₀ ⟨h0, h1⟩ hlim
  have hlim' : Tendsto (fun n => (u (θ (φ n))).1.1) atTop (𝓝 r₀) := hlim.comp hφ.tendsto_atTop
  choose B g hg hsol _ hB using fun n => (u (θ (φ n))).2.2
  obtain rfl : B = fun n t i x => (u (θ (φ n))).1.2 (t, x) i :=
    funext fun n => funext fun t => funext fun i => funext fun x => (hB n t x i).symm
  have ha := isConnection_rep d a
  have hz := isConnection_rep d z
  rcases hC with hC | ⟨S, hS, hS', hC | hC⟩
  · obtain ⟨ψ, hψ, hx⟩ := exists_subseq_tendsto_parametrisedModuli_of_decay hF hρ hc hline
      (u := fun n => u (θ (φ n))) ⟨h0, h1⟩ hlim' hδ hC
    exact ⟨θ ∘ φ ∘ ψ, hθ.comp (hφ.comp hψ), .inl hx⟩
  · obtain ⟨ψ, L, L', η, γ, hψ, hη, hγ, hL, hL', hend, hclose⟩ :=
      exists_subseq_contraction_leftBroken_of_decay H K hF hρ hc hT hFT hcT hlim' ha hsol hS hS'
        hδ hC
    obtain ⟨k, hk, rfl⟩ := exists_gauge_eq_of_tendstoUniformly hz (fun n => hg _) hγ hend
    by_cases hmove : ∃ t, L t ≠ d.rep a
    · exact ⟨θ ∘ φ ∘ ψ, hθ.comp (hφ.comp hψ), .inr (hleft (fun n => u (θ (φ (ψ n))))
        (fun n => S (ψ n)) L L' r₀ ⟨h0, h1⟩ η hη k hk (hlim'.comp hψ.tendsto_atTop)
        (hS'.comp hψ.tendsto_atTop) hmove hL hL' hclose)⟩
    -- a trajectory at rest: the sequence converges to the solution
    push Not at hmove
    obtain rfl : L = fun _ => d.rep a := funext hmove
    obtain rfl : d.rep a = η :=
      eq_of_isExpSmall_const (Ici_mem_atTop 0) tendsto_abs_atTop_atTop ha hη.1 hL.2.2.2.2
    exact ⟨θ ∘ φ ∘ ψ, hθ.comp (hφ.comp hψ), .inl (exists_tendsto_parametrisedModuli_of_jets hline
      (u := fun n => u (θ (φ (ψ n)))) ⟨h0, h1⟩ (hlim'.comp hψ.tendsto_atTop) hk hL'
      fun j w i => Metric.tendstoUniformly_iff.2 fun ε hε => by
        filter_upwards [hclose j w (ε / 3) (by linarith), eventually_jet_preglue_const_left ha
          hL'.2.1 hL'.2.2.2.1 (hS'.comp hψ.tendsto_atTop) j w (show 0 < ε / 3 by linarith)]
          with n h₁ h₂ p
        rw [dist_eq_norm, norm_sub_rev]
        exact lt_of_le_of_lt ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
          (add_le_add (h₁ p.1 i p.2) (h₂ p.1 i p.2))) (by linarith))⟩
  · obtain ⟨ψ, L, L', η, γ, hψ, hη, hγ, hL, hL', hend, hclose⟩ :=
      exists_subseq_contraction_rightBroken_of_decay H K hF hρ hc hT hFT hcT hlim' ha hsol hS hS'
        hδ (fun n => isConnection_gaugeTransform e (hg n) hz) hC
    obtain ⟨k, hk, rfl⟩ := exists_gauge_eq_of_tendstoUniformly hz (fun n => hg _) hγ hend
    by_cases hmove : ∃ t, L' t ≠ gaugeTransform e k (d.rep z)
    · exact ⟨θ ∘ φ ∘ ψ, hθ.comp (hφ.comp hψ), .inr (hright (fun n => u (θ (φ (ψ n))))
        (fun n => S (ψ n)) L L' r₀ ⟨h0, h1⟩ η hη k hk (hlim'.comp hψ.tendsto_atTop)
        (hS'.comp hψ.tendsto_atTop) hmove hL hL' hclose)⟩
    push Not at hmove
    obtain rfl : L' = fun _ => gaugeTransform e k (d.rep z) := funext hmove
    obtain rfl : gaugeTransform e k (d.rep z) = η :=
      eq_of_isExpSmall_const (Iic_mem_atBot 0) tendsto_abs_atBot_atTop hγ hη.1 hL'.2.2.2.1
    exact ⟨θ ∘ φ ∘ ψ, hθ.comp (hφ.comp hψ), .inl (exists_tendsto_parametrisedModuli_of_jets hline
      (u := fun n => u (θ (φ (ψ n)))) ⟨h0, h1⟩ (hlim'.comp hψ.tendsto_atTop) hk hL
      fun j w i => Metric.tendstoUniformly_iff.2 fun ε hε => by
        filter_upwards [hclose j w (ε / 3) (by linarith), eventually_jet_preglue_const_right hγ
          hL.2.1 hL.2.2.2.2 (hS'.comp hψ.tendsto_atTop) j w (show 0 < ε / 3 by linarith)]
          with n h₁ h₂ p
        rw [dist_eq_norm, norm_sub_rev]
        exact lt_of_le_of_lt ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
          (add_le_add (h₁ p.1 i p.2) (h₂ p.1 i p.2))) (by linarith))⟩

end FarTopology.InstantonClosed

end
