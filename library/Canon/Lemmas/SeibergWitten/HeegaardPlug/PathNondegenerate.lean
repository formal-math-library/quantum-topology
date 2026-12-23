/-
Monopoles near a generator of a plug are non-degenerate, for a path of metrics.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldData
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PathMonopoles
import Canon.Lemmas.SeibergWitten.VortexSurface.NondegeneratePart

/-!
# Non-degenerate monopoles for a path of metrics

We look at a path of metrics and exact fields that does not move near the lines of a generator of a
Heegaard diagram. For large perturbations all monopoles near this generator are non-degenerate, for
all metrics and fields of the path.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.eventually_isNondegenerate`
* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.eventually_isNondegenerate_datum`: in the
  opposite frames.
-/

open Filter HeegaardFloer MonopoleFloer Set
open FurtherProofs.MonopoleKnot (DataPath IsStationary SpinorPair blowUp)
open SeibergWitten.LargeField SeibergWitten.VortexSurface SymmetricProductSpace Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {δ₁ η₁ : ℝ} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G : ExactField o} {x : SymmetricProductSpace S g} {k : ℕ}

variable
  {R : N.SolvableSurface he u G G k k 0 δ₁ η₁} (hT : R.HasTimes) (hRG : R.field = fun _ => G)
  {s₀ : M → ℍ[ℝ]} (hs₀ : F.IsLabelSection G (direction he u) x k s₀)
  (hRz : R.zeros = {p | G.field p.2 = 0 ∨ s₀ p.2 = 0})
  (hRs : R.still.surface R.ends R.surface ⊆ R.surface) (hδ₁ : δ₁ ≤ 1 / 10) (hη₁ : η₁ ≤ 1 / 4)
  (hR : R.still.IsRigidSurface R.cutoff R.unit (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k)
    (fun _ => k) (fun _ => F.short.rotation 0) R.ends R.surface R.σ R.weight R.test)
  (hD : IsPlugDiagram a b c T) (hBc : H.core < B)
  (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
  (hs' : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2)
  (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
  -- the path of metrics
  {E : ℝ → ExactField o} (hE : IsMildPath E) {l μ' : ℝ}
  (hv : ∀ s ∈ Icc (0 : ℝ) 1, F.IsVariant A (E s) l μ') (hEf : (E 0).frame = G.frame)
  (hEG : (E 0).field = G.field) {n : M → Fin 3 → ℝ}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ y, n y ⬝ᵥ n y = 1)
  (hu : u = fun y => (E 0).vector (n y) y)
  (h₁ : ∀ ς ∈ ({-1, 1} : Set ℝ), ∃ s, F.IsLabelSection (E 0) n x k s ∧
    R.still.IsEndSection R.unit R.length R.σ ς (E 0).field s)
  -- the part of the manifold
  {O : Set M} (hO : IsOpen O) (hEO : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ O,
    (∀ k, (E s).frame k y = (E 0).frame k y) ∧ (E s).field y = (E 0).field y)
  (hZO : ∀ y, (0, y) ∈ R.zeros → y ∈ O)
  (hRO : ∀ j, (R.still.chart j).toFun '' (R.still.chart j).region ⊆ O)
  (hFO : F.short.image F.short.radius ⊆ O)
  -- the solutions near the lines
  {ε₀ : ℝ} (hε₀ : F.IsFine ε₀) (hL : ∀ τ₀ : ℝ → ℝ, (∀ K, 0 < τ₀ K) → ∃ x₁ x₂ z,
    R.AreLines x x ε₀ x₁ x₂ z ∧ ∃ K₀ τ : ℝ, 0 < τ ∧ τ ≤ τ₀ K₀ ∧ ∀ᶠ r in atTop,
      ∃ (v n' : M → Fin 3 → ℝ) (A' φ : M → ℍ[ℝ]) (V : M → SpinorPair),
        IsMovingStart he u (fun _ => r • G.field) (fun _ => v) (fun _ => n') K₀ τ √r
          (fun _ _ => 1) ![] (fun _ => A') (fun _ => φ) ∧
        IsNearbyEnd e (1 / 16) √r A' φ V (x₁ r))

include hT hRG hs₀ hRz hRs hδ₁ hη₁ hR hD hBc hH hs' hx hE hv hEf hEG hn hn1 hu h₁ hO hEO hZO hRO hFO
  hε₀ hL

/-- **Monopoles near a generator for a path of metrics** are non-degenerate, if nothing moves near
the lines of the generator. -/
theorem AlignedField.SolvableSurface.eventually_isNondegenerate {W : ℝ → M → Fin 3 → ℝ}
    {τ : ℝ → M → Fin 3 → Fin 3 → ℝ}
    (hW : ∀ s, IsVacuumData (E s).isFrame (fun y => (E s).vector (n y) y) (E s).field (W s) (τ s))
    (C₀ : ℝ) : ∀ᶠ r in atTop, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y,
      IsStationary (E s).isFrame (fun y => (E s).vector (n y) y)
        (fun _ => (r • (E s).field, 0)) y →
      F.HasLabel n ε₀ x k (y.1, (√r)⁻¹ • y.2) →
      VortexLine.energy (E s).isFrame (fun y => (E s).vector (n y) y)
        (fun y k => (E s).form y fun _ => (E s).frame k y) (W s) (y.1, (√r)⁻¹ • y.2) ≤ C₀ →
      FurtherProofs.MonopoleKnot.IsMonopole (E s).isFrame (fun y => (E s).vector (n y) y)
        (fun _ => (r • (E s).field, 0)) y ∧
      MonopoleFloer.IsNondegenerate (E s).isFrame (fun y => (E s).vector (n y) y)
        (fun _ => (r • (E s).field, 0)) (blowUp (E s).frame y) := by
  -- the frame
  obtain rfl := hEf.trans R.frame_first
  have hun : direction he u = n := hu ▸ ExactField.direction_eq hn1
  have hs₁ := hs₀.congr hEf hEG
  rw [hun] at hs₁
  -- the spinor is large off the lines
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨B, hB, hZB, hBO⟩ := exists_compact_between (hs₀.isClosed_setOf_mem hRz).isCompact hO hZO
  obtain ⟨c₁, D, R₁, hc₁, hR₁⟩ := hs₁.exists_forall_isMonopole hD hx hE hv hn hn1
    (fun s hs y hy => hEO s hs y (hZO y (hRz ▸ .inr hy)))
    (fun y hy => hZB (show (0, y) ∈ R.zeros from hRz ▸ (hEG ▸ hy))) hε₀ hW C₀
  choose Q hQO hQ τ₀ hτ₀ H using fun K₀ => exists_isNondegenerate_of_hasPhaseNear he
    hE.isFrameFamily (fun s => (E s).isFrame) hn hn1 isCompact_Icc hB hO hBO
    (fun s hs y hy => (hEO s hs y hy).1) (max K₀ D) hc₁
  obtain ⟨x₁, x₂, z, hz, K₀, τ, hτ, hττ, hst⟩ := hL τ₀ hτ₀
  by_contra h
  choose r hr s hs y hy hyl hyE hyn using fun i : ℕ => by
    have h1 := frequently_atTop.1 (not_eventually.1 h) i
    push Not at h1
    exact h1
  have hrt : Tendsto r atTop atTop := tendsto_atTop_mono hr tendsto_natCast_atTop_atTop
  obtain ⟨K₁, hP⟩ := hz.exists_hasPhaseNear hT hRG hs₀ hRz hRs hδ₁ hη₁ hR hD hBc hH hs' hx hE hv hEf
    hEG hn hn1 hu h₁ hW hO hEO hZO hRO hFO hε₀ hrt hs (.of_forall fun i => ⟨hy i, hyl i, hyE i⟩)
    (hQ K₀) (hQO K₀)
  obtain ⟨X, δ, ρ₀, hX, hδ, H⟩ := H K₀ τ hτ hττ K₁
  obtain ⟨i, h1, h2, h3, h4, h5⟩ := ((hP δ X hδ hX).and ((hrt.eventually hst).and
    ((hrt.eventually_ge_atTop R₁).and ((hrt.eventually_gt_atTop 0).and
      ((Real.tendsto_sqrt_atTop.comp hrt).eventually_ge_atTop ρ₀))))).exists
  obtain ⟨hm, h6⟩ := hR₁ _ h3 _ (hs i) _ (hy i) (hyl i) (hyE i)
  obtain ⟨v, n', A', φ, V, h7, h8⟩ := h2
  refine hyn i hm (H √(r i) (r i • G.field) (fun _ => v) (fun _ => n') (fun _ _ => 1) ![] A' φ V
    (x₁ (r i)) h5 (hu ▸ h7.mono (le_max_left _ _) (Real.sqrt_pos.2 h4)) h8 _ (hs i) _ _
    (fun p hp => ?_) (isTame_smul rfl _ _) hm (fun t p hp => ?_) fun p hp => ?_)
  · exact congrArg (r i • ·) (((hEO _ (hs i) p hp).2).trans (congrFun hEG p))
  · rw [Real.sq_sqrt h4.le]
    exact hu ▸ h1 t p hp
  · obtain ⟨h11, h12⟩ := h6 p fun h => hp (interior_subset h)
    exact ⟨h11.trans (by gcongr; exact le_max_right _ _), h12⟩

/-- **Monopoles near a generator for a path of data** whose frames are opposite to those of the
fields. -/
theorem AlignedField.SolvableSurface.eventually_isNondegenerate_datum [ConnectedSpace M]
    (hC : ∀ (W : ℝ → M → Fin 3 → ℝ) (τ : ℝ → M → Fin 3 → Fin 3 → ℝ),
      (∀ s, IsVacuumData (E s).isFrame (fun y => (E s).vector (n y) y) (E s).field (W s) (τ s)) →
      ∃ C₀ : ℝ, ∀ᶠ r in atTop, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z,
        IsPath (E s).isFrame (fun y => (E s).vector (n y) y) (E s).field 0 r (fun _ => z) → ∀ z',
          MonopoleFloer.IsSmoothField z' → F.HasLabel n ε₀ x k z' →
          (∀ y, ‖z.2 y - z'.2 y‖ ≤ 1 / 16) → F.HasLabel n ε₀ x k z ∧
            VortexLine.energy (E s).isFrame (fun y => (E s).vector (n y) y)
              (fun y k => (E s).form y fun _ => (E s).frame k y) (W s) z ≤ C₀) :
    ∀ᶠ r in atTop, ∀ P : DataPath M, (∀ s, P.frame s = fun k y => -(E s).frame k y) →
      P.direction = n → (∀ s ∈ Icc (0 : ℝ) 1, P.form s = r • (E s).field) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ F.labelSet n ε₀ r x k, IsStationary (P.isLocalFrameOn s)
        (P.datum s).field (P.datum s).perturbation z → (P.datum s).IsNondegenerate z := by
  borelize M
  obtain ⟨W, τ, hW, -⟩ := exists_isVacuumData (he := fun s => (E s).isFrame)
    (u := fun s z => (E s).vector (n z) z) hE.isFrameFamily
    (by simpa only [ExactField.direction_eq hn1] using isSmoothFunctionFamily_const hn)
    (fun s z => by rw [ExactField.direction_eq hn1, hn1]) hE.isSmoothFunctionFamily_field
    fun s => (E s).codifferential_eq_zero
  obtain ⟨C₀, hC₀⟩ := hC W τ hW
  filter_upwards [AlignedField.SolvableSurface.eventually_isNondegenerate hT hRG hs₀ hRz hRs hδ₁ hη₁
    hR hD hBc hH hs' hx hE hv hEf hEG hn hn1 hu h₁ hO hEO hZO hRO hFO hε₀ hL hW C₀, hC₀,
    eventually_gt_atTop 0] with r h1 h2 hr P hPf hPn hPr s hs z ⟨z', hz', hl, hzz'⟩ hz
  have h3 : AreOpposite (P.frame s) (E s).frame (P.datum s).field (fun y => (E s).vector (n y) y)
      (P.datum s).perturbation fun _ => (r • (E s).field, 0) := by
    change AreOpposite _ _ _ _ (fun _ => (P.form s, 0)) _
    rw [hPr s hs, ← hPn]
    exact ExactField.areOpposite_smul (hPf s) P.direction r
  have h4 : IsStationary (E s).isFrame (fun y => (E s).vector (n y) y)
      (fun _ => (r • (E s).field, 0)) (oppositeField z) := by
    refine ⟨⟨hz.smooth.1.neg, hz.smooth.2⟩, ?_⟩
    rw [h3.gradient (P.isLocalFrameOn s) (E s).isFrame, hz.gradient_eq_zero]
    exact Prod.ext (neg_neg _) neg_zero
  obtain ⟨h5, h6⟩ := h2 s hs _ ((E s).isPath_const_of_isStationary hr h4) z' hz' hl fun y =>
    (hzz' y).le.trans (by norm_num)
  obtain ⟨h7, h8⟩ := h1 s hs _ h4 h5 h6
  refine ⟨⟨hz, h7.spinor_ne_zero⟩, ?_⟩
  have h9 : blowUp (P.datum s).frame z =
      oppositePoint (blowUp (E s).frame (oppositeField z)) := by
    simp only [blowUp, h3.frameVolume (P.isLocalFrameOn s)]
    exact BlownUp.ext (neg_neg _).symm rfl rfl
  rw [h9]
  exact h3.symm.isNondegenerate (E s).isFrame (P.isLocalFrameOn s) h8

end SeibergWitten.HeegaardPlug
