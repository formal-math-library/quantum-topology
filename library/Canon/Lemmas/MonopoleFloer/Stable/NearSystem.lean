/-
Flow lines for small changes of the perturbation which end near an isolated system.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.FamilyLimits
import Canon.Lemmas.MonopoleFloer.Stable.Functional
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.Returning
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.FlowLines

/-!
# Flow lines near an isolated system

Flow lines of bounded energy for small changes of the perturbation, which end near an isolated
system of monopoles, are near these monopoles at all times which are far from finitely many.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.isTameFamily_change`,
  `FurtherProofs.MonopoleKnot.SliceDatum.tendsto_perturbation_change`: the changed perturbations.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsIsolatedSystem.exists_forall_isNearPair`: **the flow
  lines are near the system**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {Q : TameFamily D.isLocalFrameOn D.field E} {ε : ℕ → E} (hε : Tendsto ε atTop (𝓝 0))
include hε

/-- The changed perturbations are tame all at once. -/
theorem isTameFamily_change : IsTameFamily D.isLocalFrameOn D.field ⊤
    fun n _ => (D.change Q (ε n)).perturbation :=
  (isTameFamily_const D.isLocalFrameOn D.contMDiff_field D.field_ne_zero D.isTame).add
    D.contMDiff_field D.field_ne_zero (Q.isTameFamily D.contMDiff_field D.field_ne_zero hε)

/-- The changed perturbations tend to the perturbation. -/
theorem tendsto_perturbation_change {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) :
    Tendsto (fun n => fieldNorm D.frame 0 ((D.change Q (ε n)).perturbation x - D.perturbation x))
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := Q.exists_fieldNorm_le
  have h1 := (hε.norm.const_mul C).mul_const (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) + 1)
  rw [norm_zero, mul_zero, zero_mul] at h1
  refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => ?_) h1
  refine (congrArg _ ?_).trans_le (hC (ε n) x hx)
  exact add_sub_cancel_left _ _

variable {G : Type*} {A : ℝ} {x : G → MonopoleFloer.Field D.Slice} (h : D.IsIsolatedSystem A x)
  {m₁ : G} {x' : ℕ → MonopoleFloer.Field D.Slice} (hxs : ∀ n, IsSmoothField (x' n))
  (hx' : ∀ k, Tendsto (fun n => fieldNorm D.frame k (x' n - x m₁)) atTop (𝓝 0))
  {y : ℕ → ℝ → MonopoleFloer.Field D.Slice} (hy : ∀ n, IsFlowOn D.isLocalFrameOn D.field
    (fun _ => (D.change Q (ε n)).perturbation) univ (y n))
  (hyx : ∀ n, TendsToField D.frame atTop (y n) (x' n))
  (hA : ∀ n t, (D.change Q (ε n)).functional (y n t) ≤ (D.change Q (ε n)).functional (x' n) + A)
include hxs hy hyx hA

omit [CompleteSpace E] hε in
/-- The functional falls by at most `A` along the flow lines. -/
theorem functional_change_sub_le (n : ℕ) (s t : ℝ) : (D.change Q (ε n)).functional (y n s) -
    (D.change Q (ε n)).functional (y n t) ≤ A := by
  have hs := isSmoothField_slice (hy n).1
  have h1 := (D.change Q (ε n)).tendsto_functional hs (hxs n)
    ((tendsToField_iff D.isLocalFrameOn hs (hxs n)).1 (hyx n))
  have h2 : (D.change Q (ε n)).functional (x' n) ≤ (D.change Q (ε n)).functional (y n t) := by
    refine le_of_tendsto h1 ((eventually_ge_atTop t).mono fun r hr => ?_)
    exact functional_le_of_isFlowOn hr ((hy n).mono (subset_univ _))
  linarith [hA n s]

include h hx'

/-- **Flow lines for small changes** which end near an isolated system are near it at all times
which are far from finitely many. -/
theorem IsIsolatedSystem.exists_forall_isNearPair {ρ₀ : ℝ}
    (hρ₀ : ∀ y, IsStationary D.isLocalFrameOn D.field D.perturbation y → ∀ m,
      IsNearPair D.isLocalFrameOn D.field 0 ρ₀ y (x m) →
        ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g y = x m) {ρ : ℝ}
    (hρ : 0 < ρ) (hρρ : 3 * ρ ≤ ρ₀) (hM : IsMorse D.isLocalFrameOn D.field D.perturbation
      (nearPairs D.isLocalFrameOn D.field x ρ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (N : ℕ) (τ : Fin N → ℕ → ℝ) (R : ℝ), ∀ᶠ n in atTop,
      ∀ s, (∀ i, R ≤ |s - τ i n|) →
        ∃ m, IsNearPair D.isLocalFrameOn D.field 0 ρ (y (φ n) s) (x m) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := contMDiff_direction D.isLocalFrameOn D.field hu hu0
  have hF := functional_change_sub_le hxs hy hyx hA
  obtain ⟨φ, hφ, N, τ, w, hw, hE⟩ := (isTameFamily_change hε).exists_followsTrajectories hu hu0
    D.isTame (fun x hx => tendsto_perturbation_change hε hx)
    (S := {x | IsStationary D.isLocalFrameOn D.field D.perturbation x})
    (fun x hx => ⟨_, const_mem_gaugeGroup norm_one, by rwa [mem_ofPred_eq, gaugeField_one]⟩)
    (I := fun _ => univ) (E := 4 * A) hy (fun n a _ b _ hab =>
      (integral_fieldNorm_sq_le (D := D.change Q (ε n)) hab ((hy n).mono (subset_univ _))).trans
        (mul_le_mul_of_nonneg_left (hF n a b) (by norm_num))) 0 hρ
  -- the flow lines end near the system
  have h1 : ∀ᶠ n in atTop, ∃ᶠ s in atTop, ∃ m,
      IsNearPair D.isLocalFrameOn D.field 0 ρ (y (φ n) s) (x m) := by
    filter_upwards [hφ.tendsto_atTop.eventually ((hx' 0).eventually_le_const (half_pos hρ))]
      with n h1
    have hs := isSmoothField_slice (hy (φ n)).1
    have h2 := ((tendsToField_iff D.isLocalFrameOn hs (hxs (φ n))).1 (hyx (φ n)) 0)
    refine ((h2.eventually_le_const (half_pos hρ)).mono fun s h3 =>
      ⟨m₁, _, const_mem_gaugeGroup norm_one, ?_⟩).frequently
    rw [gaugeField_one]
    linarith [fieldNorm_sub_le D.isLocalFrameOn (hs s) (hxs (φ n))
      (h.isNondegenerate m₁).1.smooth 0]
  -- the limits begin at the system
  have h2 (i : Fin N) (m : G) (g : D.Slice → ℂ) (hg : g ∈ gaugeGroup D.Slice)
      (h2 : TendsToField D.frame atTop (w i) (gaugeField D.isLocalFrameOn D.field g (x m))) :
      ∃ m', ∃ g ∈ gaugeGroup D.Slice,
        TendsToField D.frame atBot (w i) (gaugeField D.isLocalFrameOn D.field g (x m')) := by
    have hws := (hw.isFlowOn i).1
    have hws' := isSmoothField_slice hws
    have hg' := inv_mem_gaugeGroup hg
    have hxm := (h.isNondegenerate m).1.smooth
    have h3 := h2.gaugeField hn hg' hws' (isSmoothField_gaugeField hn hg hxm)
    rw [gaugeField_inv_gaugeField hu0 hg] at h3
    obtain ⟨g₁, hg₁, h4⟩ := hw.exists_tendsToPath i
    have h5 := (hw.isFlowOn i).gaugeField hu hu0 hg' fun t _ x hx =>
      apply_gaugeField_of_isTame D.isTame hu0 hn hg' hx
    have h5s := isSmoothField_slice h5.1
    have h6 := D.tendsto_functional h5s hxm ((tendsToField_iff D.isLocalFrameOn h5s hxm).1 h3)
    obtain ⟨m', g₂, hg₂, h7⟩ := h.exists_tendsToField h5.1 (fun t => h5.2 t (mem_univ t))
      (fun t => le_of_tendsto_of_tendsto tendsto_const_nhds (h6.add_const A)
        ((eventually_ge_atTop t).mono fun s hs => by
          linarith [D.functional_gaugeField_sub (hws' t) (hws' s) hg',
            functional_sub_le_of_tendsToPath (Q := Q) (hε.comp hφ.tendsto_atTop)
              (fun n => (hy (φ n)).1) hg₁ hws h4 (fun n s t _ => hF (φ n) s t) hs])) h3
    refine ⟨m', _, mul_mem_gaugeGroup hg₂ hg, ?_⟩
    have h8 := h7.gaugeField hn hg h5s
      (isSmoothField_gaugeField hn hg₂ (h.isNondegenerate m').1.smooth)
    have h9 (z) := gaugeField_inv_gaugeField (he := D.isLocalFrameOn) hu0 hg' z
    simp only [inv_inv] at h9
    rw [gaugeField_gaugeField hu0 hg hg₂] at h8
    simpa only [h9] using h8
  obtain ⟨R, hR⟩ := hw.exists_eventually_isNearPair hu hu0 D.isTame
    (fun m => (h.isNondegenerate m).1.toIsStationary) hρ₀ hρ hρρ hM (fun n => (hy (φ n)).1) hE h1 h2
  exact ⟨φ, hφ, N, τ, R, hR⟩

end FurtherProofs.MonopoleKnot.SliceDatum
