/-
Flow lines with the same limit are near each other.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.GlobalPhase
import Canon.Lemmas.SeibergWitten.VortexPosition.LimitLength
import Canon.Lemmas.SeibergWitten.VortexPosition.Proofs.LineLimit

/-!
# Flow lines with the same limit

For `r` to infinity the zeros of two sequences of flow lines of the Seiberg-Witten equations
converge to the same rigid current. Then the flow lines are near each other in lengths `1 / √r`,
after a move in time and a gauge transformation.

## Main result

* `SeibergWitten.VortexPosition.eventually_exists_norm_sub_le`
-/

open Complex EmbeddedContact EmbeddedContact.Flat FarFloer.Taubes Filter Manifold MeasureTheory
open MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexPosition

open VortexSurface (HasCurrentLimit IsFlatPath IsLineBetween IsReebFrame IsVortexFamily)
open VortexSurface (IsZeroEnergy leftMul)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {P : DataPath Y} {o : Manifold.Orientation (𝓡 3) Y}
  {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : Y) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {L L₁ : ℝ} {ι : Type} [Fintype ι]
  {T : ι → LinearTube (P.frame 0)} {d : OrientationData α J}
  (hα : Manifold3.IsContactForm o α) (hn : Manifold3.IsNondegenerateReeb α)
  (hP : IsFlatPath P o α α' v L₁ T) (hL : L < L₁) (hJ : IsRegularStructure α J)
  (R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T) (k : Fin R.card)
  {g : ℕ → ℂ → ℝ} {x : ℝ → GeneratorBelow α Γ L → MonopoleFloer.Field Y}
  {deg : GeneratorBelow α Γ L → ℤ} {c : ℝ} (hc : IsZeroEnergy P α' v c)
  (hx : IsVortexFamily P α' v c T g x deg) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
  {y : ℕ → ℝ → MonopoleFloer.Field Y}
  (hy : ∀ n, ∃ f, IsLineBetween P (r n) (x (r n) (R.lower k)) (x (r n) (R.upper k)) f (y n))
  (hlim : HasCurrentLimit P α' v r y (R.upper k).1.1 (R.lower k).1.1 (R.current k).toCurrent)

include hα hn hP hL hJ hc hx hr hy hlim

/-- **Flow lines with the same limit** are near each other, after a move in time and a change of
gauge. -/
theorem eventually_exists_norm_sub_le {y' : ℕ → ℝ → MonopoleFloer.Field Y}
    (hy' : ∀ n, ∃ f, IsLineBetween P (r n) (x (r n) (R.lower k)) (x (r n) (R.upper k)) f (y' n))
    (hlim' : HasCurrentLimit P α' v r y' (R.upper k).1.1 (R.lower k).1.1 (R.current k).toCurrent)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∃ (s : ℝ) (γ : ℝ × Y → ℂ),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ γ ∧ ∀ t q, ‖γ (t, q)‖ = 1 ∧
        ‖deriv (fun s => γ (s, q)) t‖ ≤ ε * √(r n) ∧
        let x := gaugeField (P.isLocalFrameOn 0) (P.datum 0).field (fun q => γ (t, q)) (y n (t + s))
        ‖x.1 q - (y' n t).1 q‖ ≤ ε * √(r n) ∧ ‖x.2 q - (y' n t).2 q‖ ≤ ε * √(r n) := by
  borelize Y
  have hF : IsReebFrame o (P.isLocalFrameOn 0) α' v := hP.isReebFrame
  have hdir := contMDiff_direction (P.isLocalFrameOn 0) (P.datum 0).field
    (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero
  have hn1 (q : Y) := dotProduct_direction_self (P.isLocalFrameOn 0) (P.datum 0).field
    ((P.datum 0).field_ne_zero q)
  obtain ⟨E, a, h⟩ := exists_hasThickLimit hα hn hJ.1 hP hL R k hc hx hr hy hlim
  obtain ⟨E', a', h'⟩ := exists_hasThickLimit hα hn hJ.1 hP hL R k hc hx hr hy' hlim'
  have hm (E₁ : ℝ) (hE : E₁ ≤ max E E') {a : ℕ → ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y}
      (h : HasThickLimit (P.isLocalFrameOn 0) (P.datum 0).field v 0 α' E₁ r a z (R.upper k).1.1
        (R.lower k).1.1 (R.current k).toCurrent) :
      HasThickLimit (P.isLocalFrameOn 0) (P.datum 0).field v 0 α' (max E E') r a z (R.upper k).1.1
        (R.lower k).1.1 (R.current k).toCurrent :=
    ⟨h.tendsto_atTop, (h.eventually_isThickPath.and (hr.eventually_ge_atTop 0)).mono
      fun n hn => hn.1.of_le hn.2 hE, h.exists_isBrokenLimit⟩
  replace h := hm E (le_max_left _ _) h
  replace h' := hm E' (le_max_right _ _) h'
  obtain ⟨s, hs⟩ := exists_forall_abs_norm_sub_le hα hn hP hL hJ R k h h'
  obtain ⟨K, hK, hg⟩ := exists_global_phase (he := P.isLocalFrameOn 0) hdir hn1 hF.contMDiff
    hF.dotProduct_self (b := 0) contMDiff_const (max E E') hε
  filter_upwards [hs (1 / K) (by positivity), h.eventually_isThickPath, h'.eventually_isThickPath,
    hr.eventually_ge_atTop K] with n h1 h2 h3 h4
  have hr0 : 0 < √(r n) := Real.sqrt_pos.2 (hK.trans_le h4)
  obtain ⟨γ, hγ, h5⟩ := hg (r n) h4 _ _ (h2.comp_add_const (s n)) h3 h1
  refine ⟨s n, γ, hγ, fun t q => ?_⟩
  obtain ⟨h6, h7, h8, h9⟩ := h5 t q
  refine ⟨h6, h7, h8, ?_⟩
  simp only [gaugeField, Pi.smul_apply, spinorSMul_smul, ← smul_sub, norm_smul, norm_inv,
    Real.norm_of_nonneg hr0.le] at h9
  rwa [inv_mul_le_iff₀ hr0, mul_comm] at h9

end SeibergWitten.VortexPosition
