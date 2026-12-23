/-
Compactness of the solutions along a contraction.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionLimit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.FiniteSolutions
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ParameterEnds

/-!
# Compactness over the parameter of a contraction

Near the ends of the parameter a contraction does not move, so there the parameter alone is in the
kernel and no solution is exceptional.  When sequences of exceptional solutions have subsequences
whose velocities decay with all derivatives at one exponential rate, as they have when nothing
breaks, and each limit is isolated, the exceptional solutions are finitely many.  Decaying
sequences of the moduli space with parameters tending inside the interval subconverge in it, so
with the ends taking the others every sequence subconverges or goes out along them.

## Main results

* `FarTopology.InstantonClosed.fst_mem_Ioo_of_mem_exceptionalSolutions`: exceptional parameters.
* `FarTopology.InstantonClosed.finite_exceptionalSolutions_of_decay`: finitely many.
* `FarTopology.InstantonClosed.exists_tendsto_parametrisedModuli_of_jets`,
  `FarTopology.InstantonClosed.exists_subseq_tendsto_parametrisedModuli_of_decay`: limits in the
  moduli space.
* `FarTopology.InstantonClosed.exists_subseq_tendsto_or_out`: the sequences of the moduli space.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

/-- A function constant on a neighbourhood of a point within a set with unique derivatives there
has derivative zero at the point, differentiable or not. -/
theorem deriv_eq_zero_of_eventuallyEq_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} {S : Set ℝ} {r : ℝ} (hS : UniqueDiffWithinAt ℝ S r) (hr : r ∈ S)
    (h : f =ᶠ[𝓝[S] r] fun _ => f r) : deriv f r = 0 := by
  by_cases hd : DifferentiableAt ℝ f r
  · rw [← hd.derivWithin hS, h.derivWithin_eq_of_mem hr]
    simp
  · exact deriv_zero_of_not_differentiableAt hd

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  {e e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} {H : Homotopy P π P' π'}
  {K : Homotopy P' π' P π} {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ} {F : ℝ → ℝ → OrientedFrame o}
  {d : OrientationData P π} {a b : IrreducibleCriticalClass P π}

/-- **The parameters of exceptional solutions keep away from the ends**: where the contraction
does not move the parameter alone is in the kernel. -/
theorem fst_mem_Ioo_of_mem_exceptionalSolutions (hF₀ : ∀ r ≤ (1 : ℝ) / 4, F r = F 0)
    (hF₁ : ∀ r, (3 : ℝ) / 4 ≤ r → F r = F 1) (hc₀ : ∀ r ∉ Ioo ((1 : ℝ) / 4) (3 / 4), c r = 0)
    {p : ℝ × (ℝ → Form M)} (hp : p ∈ exceptionalSolutions H K T c F d a b) :
    p.1 ∈ Ioo ((1 : ℝ) / 4) (3 / 4) := by
  by_contra hne
  obtain ⟨-, g, -, -, hinj⟩ := hp
  obtain ⟨S, hS, hrS, hconst⟩ : ∃ S, UniqueDiffWithinAt ℝ S p.1 ∧ p.1 ∈ S ∧ ∀ s ∈ S,
      F s = F p.1 ∧ contractionGradient H K T c s = contractionGradient H K T c p.1 := by
    rcases not_and_or.1 hne with h | h
    · have hle := not_lt.1 h
      refine ⟨Iic p.1, uniqueDiffOn_Iic _ _ self_mem_Iic, self_mem_Iic, fun s hs => ⟨?_, ?_⟩⟩
      · rw [hF₀ s (le_trans hs hle), hF₀ p.1 hle]
      · exact contractionGradient_congr H K
          (by rw [contractionStep_of_le hle, contractionStep_of_le (le_trans hs hle)])
          (by rw [hc₀ _ hne, hc₀ s fun h' => (le_trans hs hle).not_gt h'.1])
    · have hle := not_lt.1 h
      refine ⟨Ici p.1, uniqueDiffOn_Ici _ _ self_mem_Ici, self_mem_Ici, fun s hs => ⟨?_, ?_⟩⟩
      · rw [hF₁ s (le_trans hle hs), hF₁ p.1 hle]
      · exact contractionGradient_congr H K
          (by rw [contractionStep_of_ge hle, contractionStep_of_ge (le_trans hle hs)])
          (by rw [hc₀ _ hne, hc₀ s fun h' => (le_trans hle hs).not_gt h'.2])
  have hcol : ∀ t A i x, deriv
      (fun s => pathField e (F s) (contractionGradient H K T c s) t A i x) p.1 = 0 :=
    fun t A i x => deriv_eq_zero_of_eventuallyEq_const hS hrS
      (eventually_mem_nhdsWithin.mono fun s hs => by simp only [(hconst s hs).1, (hconst s hs).2])
  refine one_ne_zero (hinj 1 0
    ((Set.ext_iff.1 Cylinder.coe_sectionsSubmodule 0).1 (Submodule.zero_mem _)) ?_).1
  funext t
  simp only [parametrisedLinearization, hcol, pathLinearization_zero, one_smul, Pi.zero_apply,
    zero_sub]
  exact neg_eq_zero.2 rfl

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

variable {ρ : ℝ × ℝ → P.Element}
  (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
  (hρ : Continuous ρ) (hc : ∀ r t i, c r t i = (ρ (r, t)).1 i)

include hF hρ hc in
/-- **Finitely many exceptional solutions.**  Uniform exponential decay along subsequences and
isolation of the limits among such sequences give finitely many exceptional solutions between two
classes. -/
theorem finite_exceptionalSolutions_of_decay (hF₀ : ∀ r ≤ (1 : ℝ) / 4, F r = F 0)
    (hF₁ : ∀ r, (3 : ℝ) / 4 ≤ r → F r = F 1) (hc₀ : ∀ r ∉ Ioo ((1 : ℝ) / 4) (3 / 4), c r = 0)
    (hdec : ∀ p : ℕ → ℝ × (ℝ → Form M), (∀ n, p n ∈ exceptionalSolutions H K T c F d a b) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ n j w t i x,
        ‖e.iteratedDeriv w (formVelocity^[j + 1] (p (φ n)).2 t i) x‖ ≤
          C j w * Real.exp (-δ * |t|))
    (hiso : ∀ r ∈ Icc ((1 : ℝ) / 4) (3 / 4), ∀ g ∈ gaugeGroup M, ∀ L,
      IsPathSolution e (F r) (contractionGradient H K T c r) (d.rep a)
        (gaugeTransform e g (d.rep b)) L →
      ∀ p : ℕ → ℝ × (ℝ → Form M), (∀ n, p n ∈ exceptionalSolutions H K T c F d a b) →
        Tendsto (fun n => (p n).1) atTop (𝓝 r) →
        (∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ n j w t i x,
          ‖e.iteratedDeriv w (formVelocity^[j + 1] (p n).2 t i) x‖ ≤
            C j w * Real.exp (-δ * |t|)) →
        (∀ j w i, TendstoUniformly
          (fun n (q : ℝ × M) => e.iteratedDeriv w (formVelocity^[j] (p n).2 q.1 i) q.2)
          (fun q => e.iteratedDeriv w (formVelocity^[j] L q.1 i) q.2) atTop) →
        ∀ᶠ n in atTop, p n = (r, L)) :
    (exceptionalSolutions H K T c F d a b).Finite := by
  refine not_infinite.1 fun hinf => ?_
  set p : ℕ → ℝ × (ℝ → Form M) := fun n => (hinf.natEmbedding _ n).1
  have hp : ∀ n, p n ∈ exceptionalSolutions H K T c F d a b := fun n =>
    (hinf.natEmbedding _ n).2
  have hinj : Function.Injective p := Subtype.val_injective.comp (hinf.natEmbedding _).injective
  obtain ⟨φ, hφ, δ, hδ, C, hC⟩ := hdec p hp
  obtain ⟨r₀, hr₀, θ, hθ, hlim⟩ := isCompact_Icc.tendsto_subseq
    fun n => Ioo_subset_Icc_self (fst_mem_Ioo_of_mem_exceptionalSolutions hF₀ hF₁ hc₀ (hp (φ n)))
  choose g hg hsol using fun n => (hp n).2
  have hb := isConnection_rep d b
  obtain ⟨ψ, L, γ, hψ, hγ, hL, hend, huni⟩ := exists_subseq_isPathSolution_of_decay H K hF hρ hc
    hlim (isConnection_rep d a) (fun n => (hsol (φ (θ n))).1) hδ fun n => hC (θ n)
  obtain ⟨g₀, hg₀, rfl⟩ := exists_gauge_eq_of_tendstoUniformly hb (fun n => hg _) hγ hend
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hiso r₀ hr₀ g₀ hg₀ L hL
    (fun n => p (φ (θ (ψ n)))) (fun n => hp _) (hlim.comp hψ.tendsto_atTop)
    ⟨δ, hδ, C, fun n => hC (θ (ψ n))⟩ huni)
  exact (hψ N.lt_succ_self).ne
    (hθ.injective (hφ.injective (hinj ((hN N le_rfl).trans (hN _ N.le_succ).symm))))

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- **Points converging with all derivatives to a solution converge in the moduli space**, if such
limits have one line of kernel. -/
theorem exists_tendsto_parametrisedModuli_of_jets
    (hline : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ g ∈ gaugeGroup M, ∀ L,
      IsPathSolution e (F r) (contractionGradient H K T c r) (d.rep a)
        (gaugeTransform e g (d.rep b)) L →
      ∀ v : ℕ → parametrisedModuli H K T c F d a b,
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
    {u : ℕ → parametrisedModuli H K T c F d a b} {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1)
    (hr : Tendsto (fun n => (u n).1.1) atTop (𝓝 r₀)) {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M)
    {L : ℝ → Form M} (hL : IsPathSolution e (F r₀) (contractionGradient H K T c r₀) (d.rep a)
      (gaugeTransform e g (d.rep b)) L)
    (huni : ∀ j w i, TendstoUniformly
      (fun n (q : ℝ × M) => e.iteratedDeriv w
        (formVelocity^[j] (fun t i x => (u n).1.2 (t, x) i) q.1 i) q.2)
      (fun q => e.iteratedDeriv w (formVelocity^[j] L q.1 i) q.2) atTop) :
    ∃ x, Tendsto u atTop (𝓝 x) := by
  obtain ⟨x, hx⟩ : ∃ x : parametrisedModuli H K T c F d a b, x.1.1 = r₀ ∧
      ∀ t y i, x.1.2 (t, y) i = L t i y :=
    ⟨⟨(r₀, ⟨fun q i => L q.1 i q.2, continuous_pi fun i => (hL.2.1 i).continuous⟩),
      hr₀, L, g, hg, hL, hline r₀ hr₀ g hg L hL u hr huni, fun _ _ _ => rfl⟩, rfl,
        fun _ _ _ => rfl⟩
  refine ⟨x, tendsto_subtype_rng.2 (Prod.tendsto_iff _ _ |>.2 ⟨?_, ?_⟩)⟩
  · rw [hx.1]
    exact hr
  · refine ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2 fun S _ => ?_
    refine TendstoUniformly.tendstoUniformlyOn (Metric.tendstoUniformly_iff.2 fun ε hε => ?_)
    filter_upwards [eventually_all.2 fun i =>
      Metric.tendstoUniformly_iff.1 (huni 0 [] i) ε hε] with n hn q
    refine (dist_pi_lt_iff hε).2 fun i => ?_
    rw [hx.2 q.1 q.2 i]
    exact hn i q

include hF hρ hc in
/-- **A decaying sequence of the moduli space subconverges in it** when its parameters tend inside
the interval, if solutions which are limits of points of the space with all derivatives have one
line of kernel. -/
theorem exists_subseq_tendsto_parametrisedModuli_of_decay
    (hline : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ g ∈ gaugeGroup M, ∀ L,
      IsPathSolution e (F r) (contractionGradient H K T c r) (d.rep a)
        (gaugeTransform e g (d.rep b)) L →
      ∀ v : ℕ → parametrisedModuli H K T c F d a b,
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
    {u : ℕ → parametrisedModuli H K T c F d a b} {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1)
    (hr : Tendsto (fun n => (u n).1.1) atTop (𝓝 r₀)) {δ : ℝ} (hδ : 0 < δ)
    {C : ℕ → List (Fin 3) → ℝ}
    (hdec : ∀ n j w t i x, ‖e.iteratedDeriv w
      (formVelocity^[j + 1] (fun t i x => (u n).1.2 (t, x) i) t i) x‖ ≤
        C j w * Real.exp (-δ * |t|)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x, Tendsto (u ∘ φ) atTop (𝓝 x) := by
  choose B g hg hsol hker hB using fun n => (u n).2.2
  obtain rfl : B = fun n t i x => (u n).1.2 (t, x) i :=
    funext fun n => funext fun t => funext fun i => funext fun x => (hB n t x i).symm
  obtain ⟨φ, L, γ, hφ, hγ, hL, hend, huni⟩ := exists_subseq_isPathSolution_of_decay H K hF hρ hc
    hr (isConnection_rep d a) hsol hδ hdec
  obtain ⟨g₀, hg₀, rfl⟩ :=
    exists_gauge_eq_of_tendstoUniformly (isConnection_rep d b) (fun n => hg _) hγ hend
  exact ⟨φ, hφ, exists_tendsto_parametrisedModuli_of_jets hline (u := u ∘ φ) hr₀
    (hr.comp hφ.tendsto_atTop) hg₀ hL huni⟩

include hF hρ hc in
/-- **Every sequence of the moduli space subconverges or goes out along the ends**, if each one
has a subsequence whose parameters tend inside the interval with uniformly decaying velocities or
which goes out, and limit solutions have one line of kernel. -/
theorem exists_subseq_tendsto_or_out {E : Type*}
    (hline : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ g ∈ gaugeGroup M, ∀ L,
      IsPathSolution e (F r) (contractionGradient H K T c r) (d.rep a)
        (gaugeTransform e g (d.rep b)) L →
      ∀ v : ℕ → parametrisedModuli H K T c F d a b,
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
    (f : E → ℝ → parametrisedModuli H K T c F d a b) (T₀ : ℝ)
    (halt : ∀ u : ℕ → parametrisedModuli H K T c F d a b, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ r₀ ∈ Ioo (0 : ℝ) 1, Tendsto (fun n => (u (φ n)).1.1) atTop (𝓝 r₀) ∧
        ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ n j w t i x, ‖e.iteratedDeriv w
          (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
            C j w * Real.exp (-δ * |t|)) ∨
        ∀ τ, T₀ ≤ τ → ∀ᶠ n in atTop, u (φ n) ∈ ⋃ i, f i '' Ioi τ))
    (u : ℕ → parametrisedModuli H K T c F d a b) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ((∃ x, Tendsto (u ∘ r) atTop (𝓝 x)) ∨
      ∀ τ, T₀ ≤ τ → ∀ᶠ n in atTop, u (r n) ∈ ⋃ i, f i '' Ioi τ) := by
  obtain ⟨φ, hφ, ⟨r₀, hr₀, hr, δ, hδ, C, hC⟩ | hout⟩ := halt u
  · obtain ⟨ψ, hψ, hx⟩ := exists_subseq_tendsto_parametrisedModuli_of_decay hF hρ hc hline
      (u := fun n => u (φ n)) hr₀ hr hδ hC
    exact ⟨φ ∘ ψ, hφ.comp hψ, Or.inl hx⟩
  · exact ⟨φ, hφ, Or.inr hout⟩

end FarTopology.InstantonClosed

end
