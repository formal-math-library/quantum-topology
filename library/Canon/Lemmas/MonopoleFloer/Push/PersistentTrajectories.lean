/-
Regular trajectories of the blown-up gradient persist.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.SinglesOut
import Canon.Lemmas.MonopoleFloer.BlownUp.RadialTerms
import Canon.Lemmas.MonopoleFloer.Push.GaugeLines
import Canon.Lemmas.MonopoleFloer.Push.NearbyLines
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Regular trajectories persist

Let the terms of the equation of a trajectory in Coulomb gauge be replaced by others which tend to
them, and let conditions single out the trajectory.  Then the new equations have trajectories which
tend to it.  Two sequences of such trajectories agree in the end, up to gauge transformations and
translations.

## Main results

* `MonopoleFloer.exists_tendsToPath_of_replacesTerm`: **existence**.
* `MonopoleFloer.eventually_exists_mem_gaugeOrbit`: **uniqueness**.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Filter Metric Set Manifold UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsFlowLine ReplacesTerm SinglesOut rotate)
open FurtherProofs.MonopoleKnot hiding IsFlowLine

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ} {s : ℝ}
  {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)}

variable [T2Space Y] (h : IsCoulombFlow hT b lam J s q N)
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hq : ∀ ε, IsTame e.isFrame u (q ε)) {ε : P} {q' : ℕ → Field Y → Field Y}
  (hq' : ∀ i, IsTame e.isFrame u (q' i))
  {W : ℕ → ℕ → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)} {s' : ℝ}
  (hW : ∀ i, IsCoulombFlow hT b lam J s' (fun _ : ℝ => q' i) fun n _ => W n i)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {R : ℕ → (ℝ → ℝ) → Prop}

include h hu hu0 hq hq' hW

/-- **Flow lines in an order persist** if the terms of the equation are replaced by others which
tend to them, and up to rotations there are no others near them. -/
theorem IsCoulombFlow.exists_persistent {n : ℕ}
    {x x' : Completion (FrameFields e.isFrame SpinorPair)} (hx : J x ≠ 0) (hx' : J x' ≠ 0)
    {y : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)} (hy : IsFlowLine b lam (N n ε) x x' y)
    (hy0 : ∀ t, J (y t) ≠ 0) {r : ℝ} {M : _} (hM : ReplacesTerm b lam J (N n ε) y atTop (W n)
      (fun i z => R i fun t => orderRadius hT J (n + 2) (z t)) r M)
    {κ : ℕ → (ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)) → V} {ℓ : _}
    (hκ : SinglesOut b lam J (N n ε) y atTop κ ℓ) :
    ∃ δ > 0, (∀ᶠ i in atTop, ∀ y₁ y₂ : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair),
        (∀ t, ∃ α, ‖rotate J α (y₁ t) - y t‖ ≤ δ) → (∀ t, ∃ α, ‖rotate J α (y₂ t) - y t‖ ≤ δ) →
        IsSolution b lam (fun t => -W n i (y₁ t)) y₁ →
        (R i fun t => orderRadius hT J (n + 2) (y₁ t)) → κ i y₁ = 0 →
        IsSolution b lam (fun t => -W n i (y₂ t)) y₂ →
        (R i fun t => orderRadius hT J (n + 2) (y₂ t)) → κ i y₂ = 0 →
          ∃ θ, ∀ t, y₂ t = rotate J θ (y₁ t)) ∧
      ∀ s > 0, ∀ᶠ i in atTop, ∃ (y₁ : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair))
        (θ : ℝ → ℝ), Continuous θ ∧ (∀ t, J (y₁ t) ≠ 0 ∧ ‖rotate J (θ t) (y₁ t) - y t‖ ≤ s) ∧
        IsSolution b lam (fun t => -W n i (y₁ t)) y₁ ∧
        (R i fun t => orderRadius hT J (n + 2) (y₁ t)) ∧ κ i y₁ = 0 := by
  have hJ := h.isCircleAction_phase hu0
  have hsc := h.isScaleField ε
  have hJU (α : ℝ) {x : Completion (FrameFields e.isFrame SpinorPair)} (hx : J x ≠ 0) :
      J (rotate J α x) ≠ 0 := by
    rw [← hJ.rotate_comm, ← norm_ne_zero_iff, hJ.norm_rotate]
    exact norm_ne_zero_iff.2 hx
  exact hM.exists_persistent h.exists_finset hJ hsc.isOpen (hsc.contDiffOn n) (fun x hx => hx)
    (fun α x hx => ⟨hJU α hx, (h.isCircleAction hu hu0 hq).2.1 n ε α x hx⟩)
    (fun i => ((hW i).isScaleField 0).contDiffOn n |>.continuousOn)
    (fun i => ((hW i).isCircleAction hu hu0 fun _ => hq' i).2.1 n 0)
    (fun i z w α hzw hz => by simpa only [hzw, h.orderRadius_rotate hu0] using hz) hy hy0 hx hx'
    hκ.norm_sub_le hκ.tendsto hκ.apply_eq_zero hκ.existsUnique

variable [ConnectedSpace Y] {a a' : CriticalClass e.isFrame u (q ε)}
  {γ : ℝ → BlownUp Y} (hγ : IsTrajectory e.isFrame u (q ε) a a' γ) {θ : ℝ → Y → ℝ}
  {v : ℝ → FrameFields e.isFrame SpinorPair} (hθ : IsCoulombGauge e.isFrame u γ θ)
  (hv : IsCoulombPath u γ θ v) {x x' : FrameFields e.isFrame SpinorPair}
  (hx : (extendedSection.symm ⇑x).2.2 ≠ 0) (hx' : (extendedSection.symm ⇑x').2.2 ≠ 0)

include hγ hθ hv hx hx'

omit hW in
/-- **Trajectories persist**: if the terms of the equation are replaced by others which tend to
them, and conditions single out the trajectory, then there are trajectories of the new equations
which tend to it. -/
theorem exists_tendsToPath_of_replacesTerm
    (hW : ∀ i, IsCoulombFlow hT b lam J 1 (fun _ : ℝ => q' i) fun n _ => W n i)
    {y : ℕ → ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)}
    (hy : ∀ n, (∀ t, y n t = hT.embed (n + 2) (v t)) ∧
      IsFlowLine b lam (N n ε) (hT.embed (n + 2) x) (hT.embed (n + 2) x') (y n))
    (hc : ∀ i c, IsCriticalPoint e.isFrame u (q' i) c → IsNondegenerate e.isFrame u (q' i) c)
    (hR : ∀ i ρ, R i ρ → ∀ t, 0 ≤ ρ t)
    (hM : ∀ n, ∃ r M, ReplacesTerm b lam J (N n ε) (y n) atTop (W n)
      (fun i z => R i fun t => orderRadius hT J (n + 2) (z t)) r M)
    {K : ℕ → (ℝ → FrameFields e.isFrame SpinorPair) → Prop} {n₀ : ℕ}
    (hK : ∀ n, n₀ ≤ n → ∃ (κ : ℕ → (ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)) → V)
      (ℓ : _), SinglesOut b lam J (N n ε) (y n) atTop κ ℓ ∧ ∃ δ > 0, ∀ᶠ i in atTop,
        ∀ (z : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair))
          (w : ℝ → FrameFields e.isFrame SpinorPair), (∀ t, hT.embed (n + 2) (w t) = z t) →
          (∀ t, ∃ α, ‖rotate J α (z t) - y n t‖ ≤ δ) → κ i z = 0 → K i w) :
    ∃ (γ' : ℕ → ℝ → BlownUp Y) (θ' : ℕ → ℝ → Y → ℝ)
      (w : ℕ → ℝ → FrameFields e.isFrame SpinorPair), TendsToPath e.isFrame u γ' γ ∧
        ∀ᶠ i in atTop, (R i fun t => (γ' i t).radius) ∧ K i (w i) ∧
          IsCoulombPath u (γ' i) (θ' i) (w i) ∧
          ∃ a b : CriticalClass e.isFrame u (q' i), IsTrajectory e.isFrame u (q' i) a b (γ' i) := by
  have hJ := h.isCircleAction_phase hu0
  have hr {w : FrameFields e.isFrame SpinorPair} (n : ℕ) :=
    orderRadius_embed hu0 h.exists_phase (hT := hT) n w
  obtain ⟨γ', θ', w, h1, h2⟩ := exists_tendsToPath_of_forall hu hu0 (hq ε) hγ h hθ hv hq' hc
    (R := fun i w => (R i fun t => (pairPoint e.toFun (extendedSection.symm ⇑(w t)).2).radius) ∧
      K i w) fun m r hr0 => by
    by_contra hG
    obtain ⟨C, hC, hC'⟩ := h.exists_norm_sub_rotate_le (max n₀ m + 2)
    set n := max n₀ m
    obtain ⟨r₁, M, hM⟩ := hM n
    obtain ⟨κ, ℓ, hκ, δ, hδ, hκK⟩ := hK n (le_max_left _ _)
    have hy0 (t : ℝ) : J (y n t) ≠ 0 := by
      rw [(hy n).1]
      exact h.apply_embed_path_ne_zero hu0 hγ.2.1 hv (n + 2) t
    obtain ⟨δ', hδ', -, hex⟩ := h.exists_persistent hu hu0 hq hq' hW
      ((h.apply_embed_eq_zero_iff hu0 (n + 2) x).not.2 hx)
      ((h.apply_embed_eq_zero_iff hu0 (n + 2) x').not.2 hx') (hy n).2 hy0 hM hκ
    refine hG ?_
    filter_upwards [hex (min δ (r / C)) (by positivity), hκK]
      with i ⟨z, α, _, h1, h2, h3, h4⟩ h5
    obtain ⟨w, hw, hwz⟩ := (hW i).exists_isSmoothLine hu hu0 (ε := 0) z.continuous h2
      fun t => (h1 t).1
    simp only [← hwz, hr] at h3
    refine ⟨w, hw, hR i _ h3, ⟨h3, h5 z w hwz
      (fun t => ⟨α t, (h1 t).2.trans (min_le_left _ _)⟩) h4⟩, fun t => ⟨-α t, ?_⟩⟩
    refine (hC' (v t) (w t) (-α t) m (by omega)).trans ?_
    rw [hwz, ← (hy n).1, ← hJ.norm_rotate (α t), map_sub, hJ.rotate_rotate_neg]
    exact (mul_le_mul_of_nonneg_left ((h1 t).2.trans (min_le_right _ _)) hC.le).trans_eq
      (mul_div_cancel₀ _ hC.ne')
  refine ⟨γ', θ', w, h1, h2.mono fun i ⟨⟨h3, h4⟩, h6, _, h5⟩ => ⟨?_, h4, h5, h6⟩⟩
  obtain ⟨a, b, h6⟩ := h6
  simp only [h5.pairPoint_eq hn hu0 h6.2.1] at h3
  exact h3

/-- **Trajectories near a regular one are unique**: two trajectories of the new equations which tend
to the same trajectory belong to one orbit, if translations move them to places where the conditions
hold. -/
theorem eventually_exists_mem_gaugeOrbit {n : ℕ}
    {y : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)}
    (hyv : ∀ t, y t = hT.embed (n + 2) (v t))
    (hy : IsFlowLine b lam (N n ε) (hT.embed (n + 2) x) (hT.embed (n + 2) x') y) {r : ℝ} {M : _}
    (hM : ReplacesTerm b lam J (N n ε) y atTop (W n)
      (fun i z => R i fun t => orderRadius hT J (n + 2) (z t)) r M)
    {κ : ℕ → (ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)) → V} {ℓ : _}
    (hκ : SinglesOut b lam J (N n ε) y atTop κ ℓ) {γ' : Fin 2 → ℕ → ℝ → BlownUp Y}
    (hlim : ∀ j, TendsToPath e.isFrame u (γ' j) γ)
    (hγ' : ∀ j, ∀ᶠ i in atTop, (∃ a b : CriticalClass e.isFrame u (q' i),
      IsTrajectory e.isFrame u (q' i) a b (γ' j i)) ∧ (s' = 1 ∨ ∀ t, (γ' j i t).radius = 0))
    {S : Set ℝ} (hS : ∀ (j : Fin 2) (w : ℕ → ℝ → FrameFields e.isFrame SpinorPair),
      (∀ᶠ i in atTop, IsSmoothLine (fun _ => coulombField e.isFrame u s' (q' i)) univ (w i) ∧
        ∀ t, AreGaugeEquivalent (e := e.toFun) e.isFrame u (γ' j i t)
          (pairPoint e.toFun (extendedSection.symm ⇑(w i t)).2)) →
      (∀ r > 0, ∀ᶠ i in atTop, ∀ t, ∃ α, ‖hT.embed (n + 2) (w i t) - rotate J α (y t)‖ < r) →
      ∀ δ > 0, ∀ᶠ i in atTop, ∃ τ ∈ S, (∀ t, ‖y (t + τ) - y t‖ ≤ δ) ∧
        (R i fun t => (γ' j i (t + τ)).radius) ∧
        ∀ z : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair),
          (∀ t, z t = hT.embed (n + 2) (w i (t + τ))) → κ i z = 0) :
    ∀ᶠ i in atTop, ∃ τ ∈ S, ∃ τ' ∈ S,
      γ' 1 i ∈ gaugeOrbit (e := e.toFun) e.isFrame u fun t => γ' 0 i (t + (τ - τ')) := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hJ := h.isCircleAction_phase hu0
  have hr {w : FrameFields e.isFrame SpinorPair} (n : ℕ) :=
    orderRadius_embed hu0 h.exists_phase (hT := hT) n w
  have hy0 (t : ℝ) : J (y t) ≠ 0 := by
    rw [hyv]
    exact h.apply_embed_path_ne_zero hu0 hγ.2.1 hv (n + 2) t
  obtain ⟨δ, hδ, huniq, -⟩ := h.exists_persistent hu hu0 hq hq' hW
    ((h.apply_embed_eq_zero_iff hu0 (n + 2) x).not.2 hx)
    ((h.apply_embed_eq_zero_iff hu0 (n + 2) x').not.2 hx') hy hy0 hM hκ
  choose g' θ' w h1 h2 using fun j => (hlim j).exists_isSmoothLine hu hu0 (hq ε) hγ h hq' (hγ' j)
    hθ hv
  have he := equivalence_areGaugeEquivalent (he := e.isFrame) hu0 (u := u)
  have h3 (j : Fin 2) : ∀ᶠ i in atTop,
      IsSmoothLine (fun _ => coulombField e.isFrame u s' (q' i)) univ (w j i) ∧
        ∀ t, AreGaugeEquivalent (e := e.toFun) e.isFrame u (γ' j i t)
          (pairPoint e.toFun (extendedSection.symm ⇑(w j i t)).2) := by
    filter_upwards [h1 j, hγ' j] with i ⟨h4, h5, h6⟩ ⟨⟨a, b, h7⟩, _⟩
    exact ⟨h6, fun t => he.trans ⟨_, h4, rfl⟩ ⟨_, h5.mem_gaugeGroup t,
      h5.pairPoint_eq hn hu0 (fun t => (h7.2.1 t).gauge hn h4 hu0) t⟩⟩
  -- the paths after the translations
  have h4 (j : Fin 2) : ∀ᶠ i in atTop, ∃ τ ∈ S,
      ∃ z : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair),
        (∀ t, z t = hT.embed (n + 2) (w j i (t + τ))) ∧
        (∀ t, ∃ α, ‖rotate J α (z t) - y t‖ ≤ δ) ∧ IsSolution b lam (fun t => -W n i (z t)) z ∧
        (R i fun t => orderRadius hT J (n + 2) (z t)) ∧ κ i z = 0 := by
    have h4 (r : ℝ) (hr : 0 < r) : ∀ᶠ i in atTop, ∀ t, ∃ α,
        ‖hT.embed (n + 2) (w j i t) - rotate J α (y t)‖ < r := by
      simpa only [hyv] using h2 j (n + 2) r hr
    filter_upwards [h1 j, hγ' j, h3 j, h4 (δ / 2) (half_pos hδ), hS j (w j) (h3 j) h4 (δ / 2)
      (half_pos hδ)] with i ⟨hg, h5, h6⟩ ⟨⟨a, b, h7⟩, _⟩ ⟨_, h8⟩ h9 ⟨τ, hτ, h10, h11, h12⟩
    have h13 := hj.continuous_embed h6.isSmoothFamily (n + 2)
    have h14 := (hW i).isSolution_of_isSmoothLine hu hu0 (ε := 0) h6
      (h5.spinor_ne_zero hn hu0 fun t => (h7.2.1 t).gauge hn hg hu0) n
    let z : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair) := .ofNormedAddCommGroup
      (fun t => hT.embed (n + 2) (w j i (t + τ))) (h13.comp (continuous_add_const τ))
      (‖y‖ + δ / 2) fun t => by
        obtain ⟨α, hα⟩ := h9 (t + τ)
        have h15 := norm_add_le (rotate J α (y (t + τ)))
          (hT.embed (n + 2) (w j i (t + τ)) - rotate J α (y (t + τ)))
        rw [add_sub_cancel, hJ.norm_rotate] at h15
        exact h15.trans (add_le_add (y.norm_coe_le_norm (t + τ)) hα.le)
    refine ⟨τ, hτ, z, fun _ => rfl, fun t => ?_, fun k t => (h14 k (t + τ)).comp_add_const t τ, ?_,
      h12 z fun _ => rfl⟩
    · obtain ⟨α, hα⟩ := h9 (t + τ)
      have h15 := norm_add_le (rotate J (-α) (z t - rotate J α (y (t + τ)))) (y (t + τ) - y t)
      rw [hJ.norm_rotate, map_sub, hJ.rotate_neg_rotate, sub_add_sub_cancel] at h15
      exact ⟨-α, h15.trans ((add_le_add hα.le (h10 t)).trans_eq (add_halves δ))⟩
    · convert h11 using 2 with t
      obtain ⟨g, -, hg⟩ := h8 (t + τ)
      exact (hr (n + 2)).trans (by rw [hg]; rfl)
  filter_upwards [h4 0, h4 1, h1 0, h1 1, hγ' 0, hγ' 1, huniq]
    with i ⟨τ, hτ, z, hz, hz1, hz2, hz3, hz4⟩ ⟨τ', hτ', z', hz', hz1', hz2', hz3', hz4'⟩
      ⟨hg, hw, _⟩ ⟨hg', hw', _⟩ ⟨⟨a, b, h5⟩, _⟩ ⟨⟨a', b', h6⟩, _⟩ h7
  obtain ⟨α, hα⟩ := h7 z z' hz1 hz1' hz2 hz3 hz4 hz2' hz3' hz4'
  refine ⟨τ, hτ, τ', hτ', mem_gaugeOrbit_of_embed hu hu0 h (hq' i) h5 h6 hg hg' hw hw' (n := n + 2)
    (α := α) fun t => ?_⟩
  have h8 := hα (t - τ')
  rwa [hz, hz', sub_add_cancel, sub_add_eq_add_sub, add_sub_assoc] at h8

end MonopoleFloer
