/-
Limits of lines in Coulomb gauge for small changes of the perturbation.
-/
import Canon.Lemmas.MonopoleFloer.Limits.BrokenLimits
import Canon.Lemmas.MonopoleFloer.Push.PairsBelow
import Canon.Lemmas.MonopoleFloer.Stable.SystemLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.LimitLines

/-!
# Limits of lines for small changes of the perturbation

Let lines in Coulomb gauge for small changes of the perturbation be near an isolated system at all
times which are far from finitely many.  Then bounded translates subconverge to lines whose ends are
near the system.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.tendsToPerturbation_change`: the changed perturbations.
* `FurtherProofs.MonopoleKnot.SliceDatum.subconvergesTo_systemLines`: **the limits**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open SeibergWitten (contMDiff_direction direction)
open SpectralFlow (SolvableOperator)
open SemilinearFlow (IsCircleAction)
open BrokenLines (SubconvergesTo)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {Q : TameFamily D.orientedFrame.isFrame D.field E} {ε : ℕ → E} (hε : Tendsto ε atTop (𝓝 0))
include hε

omit [CompleteSpace E] in
/-- The changed perturbations tend to the perturbation of the datum. -/
theorem tendsToPerturbation_change : TendsToPerturbation Q 0 D.perturbation ε
    (fun n => 1 / ((n : ℝ) + 1)) fun n => (D.change Q (ε n)).perturbation where
  contDiff := contDiff_const
  eq_zero _ _ := rfl
  tendsto_parameter := hε
  pos n := Nat.one_div_pos_of_nat
  tendsto_radius := tendsto_one_div_add_atTop_nhds_zero_nat
  eq_add n := by
    change D.perturbation + Q.map (ε n) = _
    funext x
    simp [radialTerm]

variable {G : Type*} {x : G → MonopoleFloer.Field D.Slice} (hx : ∀ m, IsSmoothField (x m))
  {ρ A M L : ℝ} {v w : ℕ → ℝ → FrameFields D.orientedFrame.isFrame SpinorPair}
  (hv : ∀ n, IsRatedLine D.field D.perturbation M L (D.change Q (ε n)).perturbation (v n) (w n))
  {ι' : Type*} [Finite ι'] {τ : ι' → ℕ → ℝ} {R : ℝ}
  (hR : ∀ᶠ n in atTop, ∀ s, (∀ i, R ≤ |s - τ i n|) → ∃ m,
    IsNearPair D.isLocalFrameOn D.field 0 ρ (extendedSection.symm ⇑(w n s)).2 (x m))
  (hA : ∀ n s t, (D.change Q (ε n)).functional (extendedSection.symm ⇑(w n s)).2 -
    (D.change Q (ε n)).functional (extendedSection.symm ⇑(w n t)).2 ≤ A)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.orientedFrame.isFrame D.field)}
  {hT : SolvableOperator (freeOperator (he := D.orientedFrame.isFrame) hn)} {ι : Type}
  {b : HilbertBasis ι ℝ (Completion (FrameFields D.orientedFrame.isFrame SpinorPair))}
  {lam : ι → ℝ} {J : Completion (FrameFields D.orientedFrame.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields D.orientedFrame.isFrame SpinorPair)} {hJ : IsCircleAction b lam J}
include hx hv hR hA

/-- **Bounded translates of lines** for small changes of the perturbation subconverge to lines whose
ends are near the system. -/
theorem exists_subseq_systemLines {χ : ℕ → ℕ} (hχ : StrictMono χ) {σ : ℕ → ℝ} {M' : ℝ}
    (hM' : ∀ n, ‖v (χ n) (σ n)‖ ≤ M') : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ v' ∈ D.systemLines x ρ A M L, ∀ k, TendstoLocallyUniformly
        (fun n t => hT.embed k (v (χ (φ n)) (σ (φ n) + t))) (fun t => hT.embed k (v' t)) atTop := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hj := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨ψ, hψ, hσ⟩ := exists_subseq_forall_le_abs σ fun i n => τ i (χ n)
  have hχψ := (hχ.comp hψ).tendsto_atTop
  obtain ⟨φ, hφ, v', w', hv', hlim⟩ := exists_subseq_isRatedLine hu hu0 D.isTame
    (tendsToPerturbation_change (hε.comp hχψ)) (hT := hT)
    (fun n => (hv (χ (ψ n))).comp_const_add (σ (ψ n))) fun n => by
      simpa only [add_zero] using hM' (ψ n)
  have hφ' := hχψ.comp hφ.tendsto_atTop
  -- the pairs below converge
  have hw {p : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice} {M L : ℝ}
      {v w : ℝ → FrameFields D.orientedFrame.isFrame SpinorPair}
      (hv : IsRatedLine D.field D.perturbation M L p v w) (t : ℝ) :
      (extendedSection.symm ⇑(w t)).2 =
        (pairPoint D.orientedFrame.toFun (extendedSection.symm ⇑(v t)).2).blowDown := by
    rw [hv.coe_eq, LinearEquiv.symm_apply_apply]
    rfl
  have hs (v : FrameFields D.orientedFrame.isFrame SpinorPair) :
      IsSmoothField (extendedSection.symm ⇑v).2 := (isSmoothExtended_symm v.contMDiff).2
  have hpair (t : ℝ) (k : ℕ) : Tendsto (fun n => fieldNorm D.frame k
      ((extendedSection.symm ⇑(w (χ (ψ (φ n))) (σ (ψ (φ n)) + t))).2 -
        (extendedSection.symm ⇑(w' t)).2)) atTop (𝓝 0) := by
    have h1 := tendsToPair_pairPoint hj (fun m => BrokenLines.tendsto_at (hlim m) t)
      (fun n => (hv _).radius_nonneg _) (hv'.radius_nonneg t)
    refine (h1.tendsto_fieldNorm_blowDown D.isLocalFrameOn (fun n => (isConfiguration_pairPoint
      D.orientedFrame.isFrame (hs _) ((hv _).radius_nonneg _)).1) (isConfiguration_pairPoint
        D.orientedFrame.isFrame (hs _) (hv'.radius_nonneg t)).1 k).congr fun n => ?_
    rw [hw (hv _), hw hv']
  obtain ⟨T, hT'⟩ := hσ R
  have hmem (t : ℝ) (ht : T ≤ |t|) :
      (extendedSection.symm ⇑(w' t)).2 ∈ nearPairs D.isLocalFrameOn D.field x ρ := fun ρ' hρ' => by
    obtain ⟨n, h1, h2, h3⟩ := (((hpair t 0).eventually_le_const (sub_pos.2 hρ')).and
      ((hφ.tendsto_atTop.eventually (hT' t ht)).and (hφ'.eventually hR))).exists
    obtain ⟨m, hm⟩ := h3 _ h2
    have h4 : IsNearPair D.isLocalFrameOn D.field 0 (ρ' - ρ)
        (extendedSection.symm ⇑(w (χ (ψ (φ n))) (σ (ψ (φ n)) + t))).2
          (extendedSection.symm ⇑(w' t)).2 :=
      ⟨_, const_mem_gaugeGroup norm_one, by rwa [gaugeField_one]⟩
    exact ⟨m, (h4.trans hu hu0 hm (hs _) (hs _) (hx m)).mono le_rfl (by linarith)⟩
  refine ⟨ψ ∘ φ, hψ.comp hφ, v', ⟨w', hv', eventually_sup.2 ⟨?_, ?_⟩, fun s t => ?_⟩, hlim⟩
  · exact (eventually_le_atBot (-|T|)).mono fun t ht => hmem t (by
      linarith [le_abs_self T, neg_abs_le t])
  · exact (eventually_ge_atTop |T|).mono fun t ht => hmem t (by
      linarith [le_abs_self T, le_abs_self t])
  · exact le_of_tendsto' (tendsto_functional_change_sub (Q := Q) (hε.comp hφ') (fun n => hs _)
      (fun n => hs _) (hs _) (hs _) (hpair t) (hpair s)) fun n => hA _ _ _

/-- The orbits of the lines subconverge. -/
theorem subconvergesTo_systemLines : SubconvergesTo (fun n t => orbitPoint hJ hT (v n t))
    ((fun v t => orbitPoint hJ hT (v t)) '' D.systemLines x ρ A M L) := fun χ σ hχ hb => by
  obtain ⟨M', hM'⟩ := exists_norm_le_of_isBounded hb
  obtain ⟨φ, hφ, v', hv', hlim⟩ := exists_subseq_systemLines hε hx hv hR hA (hT := hT) hχ hM'
  exact ⟨φ, hφ, _, mem_image_of_mem _ hv', tendstoLocallyUniformly_orbitPoint (hlim 2)⟩

end FurtherProofs.MonopoleKnot.SliceDatum
