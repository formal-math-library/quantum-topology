/-
Flow lines near an isolated system, in Coulomb gauge, for small changes of the perturbation.
-/
import Canon.Lemmas.MonopoleFloer.Stable.CoulombLines
import Canon.Lemmas.MonopoleFloer.Stable.LineLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.LineRates

/-!
# Flow lines in Coulomb gauge for small changes of the perturbation

Let flow lines of bounded energy, for small changes of the perturbation, run between monopoles near
an isolated system.  Then they lie below lines on the blow-up in Coulomb gauge, with common
constants.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsIsolatedSystem.exists_subseq_isRatedLine`
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open SeibergWitten (contMDiff_direction direction)
open SpectralFlow (SolvableOperator)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {Q : TameFamily D.orientedFrame.isFrame D.field E} {ε : ℕ → E} (hε : Tendsto ε atTop (𝓝 0))
  {G : Type*} {A : ℝ} {x : G → MonopoleFloer.Field D.Slice}
  (h : D.IsIsolatedSystem A x) {m m' : G} {x₁ x₂ : ℕ → MonopoleFloer.Field D.Slice}
  (hx₁ : ∀ n, IsMonopole D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation (x₁ n))
  (hx₂ : ∀ n, IsMonopole D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation (x₂ n))
  (h₂ : ∀ k, Tendsto (fun n => fieldNorm D.frame k (x₂ n - x m')) atTop (𝓝 0))
  {g : ℕ → D.Slice → ℂ} (hg : ∀ n, g n ∈ gaugeGroup D.Slice)
  {y : ℕ → ℝ → MonopoleFloer.Field D.Slice}
  (hy : ∀ n, IsFlowLine D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation (x₁ n)
    (gaugeField D.isLocalFrameOn D.field (g n) (x₂ n)) (y n))
  (hA : ∀ n, (D.change Q (ε n)).functional (x₁ n) ≤
    (D.change Q (ε n)).functional (gaugeField D.isLocalFrameOn D.field (g n) (x₂ n)) + A)
  {ρ₀ : ℝ} (hρ₀ : ∀ y, IsStationary D.isLocalFrameOn D.field D.perturbation y → ∀ m,
    IsNearPair D.isLocalFrameOn D.field 0 ρ₀ y (x m) →
      ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g y = x m) {ρ : ℝ}
  (hρ : 0 < ρ) (hρρ : 3 * ρ ≤ ρ₀)
  (hM : IsMorse D.isLocalFrameOn D.field D.perturbation (nearPairs D.isLocalFrameOn D.field x ρ))
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.orientedFrame.isFrame D.field)}
  {hT : SolvableOperator (freeOperator (he := D.orientedFrame.isFrame) hn)}

  {a₁ a₂ : ∀ n, MonopoleFloer.CriticalClass D.isLocalFrameOn D.field
    (D.change Q (ε n)).perturbation}
  (ha₁ : ∀ n, (a₁ n).IsRepresentedBy D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation
    (blowUp D.frame (x₁ n)))
  (ha₂ : ∀ n, (a₂ n).IsRepresentedBy D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation
    (blowUp D.frame (x₂ n)))

include hε h hx₁ hx₂ h₂ hg hy hA hρ₀ hρ hρρ hM ha₁ ha₂

/-- **Flow lines for small changes** which run between monopoles near an isolated system lie below
lines on the blow-up in Coulomb gauge, with common constants. -/
theorem IsIsolatedSystem.exists_subseq_isRatedLine : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ (M L R : ℝ) (N : ℕ) (τ : Fin N → ℕ → ℝ) (k : ℕ → D.Slice → ℂ) (θ : ℕ → ℝ → D.Slice → ℝ)
      (v w : ℕ → ℝ → FrameFields D.orientedFrame.isFrame SpinorPair) (c c' : ℕ → BlownUp D.Slice)
      (z z' : ℕ → FrameFields D.orientedFrame.isFrame SpinorPair),
      (∀ᶠ n in atTop, ∀ s, (∀ i, R ≤ |s - τ i n|) → ∃ m,
        IsNearPair D.isLocalFrameOn D.field 0 ρ (extendedSection.symm ⇑(w n s)).2 (x m)) ∧
      ∀ n, k n ∈ gaugeGroup D.Slice ∧ IsCoulombPath D.field (fun t =>
        (blowUp D.frame (y (φ n) t)).gauge D.isLocalFrameOn D.field (k n)) (θ n) (v n) ∧
      IsRatedLine D.field D.perturbation M L (D.change Q (ε (φ n))).perturbation (v n) (w n) ∧
      (∀ s t, (D.change Q (ε (φ n))).functional (extendedSection.symm ⇑(w n s)).2 -
        (D.change Q (ε (φ n))).functional (extendedSection.symm ⇑(w n t)).2 ≤ A) ∧
      (a₁ (φ n)).IsRepresentedBy D.isLocalFrameOn D.field (D.change Q (ε (φ n))).perturbation
        (c n) ∧
      (a₂ (φ n)).IsRepresentedBy D.isLocalFrameOn D.field (D.change Q (ε (φ n))).perturbation
        (c' n) ∧
      ⇑(z n) = extendedSection (0, (c n).toPair) ∧ ⇑(z' n) = extendedSection (0, (c' n).toPair) ∧
      ‖z n‖ ≤ M ∧ (D.change Q (ε (φ n))).flow (c n).blowDown (c' n).blowDown =
        (D.change Q (ε (φ n))).flow (x₁ (φ n))
          (gaugeField D.isLocalFrameOn D.field (g (φ n)) (x₂ (φ n))) ∧
      ∀ k, Tendsto (fun t => hT.embed k (v n t)) atBot (𝓝 (hT.embed k (z n))) ∧
        Tendsto (fun t => hT.embed k (v n t)) atTop (𝓝 (hT.embed k (z' n))) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hp (n : ℕ) := (D.change Q (ε n)).isTame
  have hys (n : ℕ) := isSmoothField_slice (hy n).smooth
  have hgs (n : ℕ) := isSmoothField_gaugeField (he := D.isLocalFrameOn) hn (hg n) (hx₂ n).smooth
  have hyf (n : ℕ) : IsFlowOn D.isLocalFrameOn D.field
      (fun _ => (D.change Q (ε n)).perturbation) univ (y n) :=
    ⟨(hy n).smooth, fun t _ => (hy n).flow t⟩
  -- the functional along the flow lines
  have hyA (n : ℕ) (t : ℝ) : (D.change Q (ε n)).functional (y n t) ≤
      (D.change Q (ε n)).functional (gaugeField D.isLocalFrameOn D.field (g n) (x₂ n)) + A := by
    have h1 := (D.change Q (ε n)).tendsto_functional (hys n) (hx₁ n).smooth
      ((tendsToField_iff D.isLocalFrameOn (hys n) (hx₁ n).smooth).1 (hy n).tendsto_atBot)
    exact (ge_of_tendsto h1 ((eventually_le_atBot t).mono fun s hs =>
      functional_le_of_isFlowOn hs ((hyf n).mono (subset_univ _)))).trans (hA n)
  have hyA' := functional_change_sub_le hgs hyf (fun n => (hy n).tendsto_atTop) hyA
  -- they are near the system
  have hy' (n : ℕ) := (hy n).gaugeField hu hu0 (hp n) (hx₁ n).smooth (hgs n)
    (inv_mem_gaugeGroup (hg n))
  simp only [gaugeField_inv_gaugeField hu0 (hg _)] at hy'
  obtain ⟨φ, hφ, N, τ, R, hR⟩ := h.exists_forall_isNearPair (Q := Q) hε (m₁ := m')
    (fun n => (hx₂ n).smooth) h₂ (fun n => ⟨(hy' n).smooth, fun t _ => (hy' n).flow t⟩)
    (fun n => (hy' n).tendsto_atTop) (fun n t => by
      have h1 := (D.change Q (ε n)).functional_gaugeField_sub (hgs n) (hys n t)
        (inv_mem_gaugeGroup (hg n))
      have h2 := gaugeField_inv_gaugeField (he := D.isLocalFrameOn) hu0 (hg n) (x₂ n)
      rw [h2] at h1
      linarith [hyA n t]) hρ₀ hρ hρρ hM
  have hR' : ∀ᶠ n in atTop, ∀ s, (∀ i, R ≤ |s - τ i n|) →
      ∃ m, IsNearPair D.isLocalFrameOn D.field 0 ρ (y (φ n) s) (x m) := hR.mono fun n hn s hs => by
    obtain ⟨m, h1⟩ := hn s hs
    have h2 := h1.gaugeField hu0 (hg (φ n))
    have h3 := gaugeField_inv_gaugeField (he := D.isLocalFrameOn) hu0
      (inv_mem_gaugeGroup (hg (φ n))) (y (φ n) s)
    simp only [inv_inv] at h3
    exact ⟨m, by rwa [h3] at h2⟩
  -- the rates are bounded
  have hε' := hε.comp hφ.tendsto_atTop
  obtain ⟨L, hL⟩ := (isTameFamily_change (Q := Q) hε').exists_forall_abs_rate_le hu hu0 D.isTame
    (fun x hx => tendsto_perturbation_change hε' hx) (fun m => (h.isNondegenerate m).1.smooth)
    (fun m => (h.isNondegenerate m).1.spinor_ne_zero) hρ₀ (by linarith) hM (fun n => hyf (φ n))
    (fun n => (hy (φ n)).spinor_ne_zero hu hu0 (hp _) (hx₁ _).spinor_ne_zero) (E := 4 * A)
    (fun n a b hab => (integral_fieldNorm_sq_le (D := D.change Q (ε (φ n))) hab
      ((hyf (φ n)).mono (subset_univ _))).trans
        (mul_le_mul_of_nonneg_left (hyA' (φ n) a b) (by norm_num))) hR'
  obtain ⟨B, hB⟩ := exists_isLinearlyBounded E D.isTame
  obtain ⟨M, hM'⟩ := exists_isRatedLine D (hT := hT) A B
  obtain ⟨χ, hχ, h1⟩ := extraction_of_eventually_atTop ((hφ.tendsto_atTop.eventually
    (hB _ _ _ _ _ (tendsToPerturbation_change hε))).and hL)
  have h2 (n : ℕ) := hM' (hp (φ (χ n))) (h1 n).1 (hx₁ _) ((hx₂ _).gaugeField (hp _) hu0 hn (hg _))
    (ha₁ _) (blowUp_gaugeField hu0 (hg _) _ ▸ (ha₂ _).gauge hu hu0 (hp _) (hg _)) (hy _) (hyA' _)
    (h1 n).2
  choose k hk θ v w c c' z z' hv hr hw hc hc' hz hz' hzM hflow hlim using h2
  refine ⟨φ ∘ χ, hφ.comp hχ, M, L, R, N, fun i n => τ i (χ n), k, θ, v, w, c, c', z, z',
    (hχ.tendsto_atTop.eventually hR').mono fun n hn s hs => ?_, fun n => ⟨hk n, hv n, hr n,
      fun s t => ?_, hc n, hc' n, hz n, hz' n, hzM n, hflow n, hlim n⟩⟩
  · obtain ⟨m, h3⟩ := hn s hs
    exact ⟨m, hw n s ▸ (h3.gaugeField hu0 (hk n)).gaugeField hu0 ((hv n).mem_gaugeGroup s)⟩
  · have hks (t : ℝ) := isSmoothField_gaugeField (he := D.isLocalFrameOn) hn (hk n)
      (hys (φ (χ n)) t)
    have hθ (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (θ n t) :=
      (hv n).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
    rw [hw, hw, functional_gaugeField_exp (D := D.change Q _) (hks s) (hθ s),
      functional_gaugeField_exp (D := D.change Q _) (hks t) (hθ t)]
    exact ((D.change Q _).functional_gaugeField_sub (hys _ t) (hys _ s) (hk n)).trans_le
      (hyA' _ s t)

end FurtherProofs.MonopoleKnot.SliceDatum
