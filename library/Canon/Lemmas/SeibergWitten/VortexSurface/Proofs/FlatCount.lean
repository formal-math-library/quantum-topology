/-
The currents of index one count trajectories for flat data.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Orientations
import Canon.Lemmas.MonopoleFloer.Stable.Main
import Canon.Lemmas.SeibergWitten.VortexSurface.LineCounts
import Canon.Lemmas.SeibergWitten.VortexSurface.Proofs.RigidLines

/-!
# Counting trajectories by currents

For flat data of a contact form and large perturbations, the monopoles of bounded energy and the
flow lines between them form a rigid system. So they are those of a regular datum nearby, and the
signed numbers of its trajectories are the numbers of holomorphic currents of index one, over any
ring over which this holds for the lines.

## Main result

* `SeibergWitten.VortexSurface.IsFlatPath.exists_isCurveCount`
-/

open EmbeddedContact FarFloer.Taubes Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.VortexLine
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- If a pair is near a gauge transform, then a gauge transform of it is near the pair. -/
private theorem exists_gaugeField_sub_lt {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} (hu0 : ∀ y, u y ≠ 0) {g h : Y → ℂ} (hg : g ∈ gaugeGroup Y)
    (hh : h ∈ gaugeGroup Y) {x x₀ y : MonopoleFloer.Field Y} (hx : gaugeField he u h x = x₀) {δ : ℝ}
    (hy : ∀ p, ‖(gaugeField he u g y - x₀).1 p‖ < δ ∧ ‖(gaugeField he u g y - x₀).2 p‖ < δ) :
    ∃ k ∈ gaugeGroup Y, ∀ p, ‖(gaugeField he u k y - x).1 p‖ < δ ∧
      ‖(gaugeField he u k y - x).2 p‖ < δ := by
  have hh' := inv_mem_gaugeGroup hh
  have h4 := gaugeField_add_smul (he := he) (u := u) (g := fun y => (h y)⁻¹) x₀
    (gaugeField he u g y - x₀) 1
  rw [one_smul, one_smul, add_sub_cancel, ← hx, gaugeField_inv_gaugeField hu0 hh, hx,
    ← sub_eq_iff_eq_add', gaugeField_gaugeField hu0 hh' hg] at h4
  refine ⟨_, mul_mem_gaugeGroup hg hh', fun p => ?_⟩
  rw [h4]
  exact ⟨(hy p).1, (norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 p)) (hh'.2 p) _).trans_lt
    (hy p).2⟩

variable [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {v : Y → Fin 3 → ℝ}

/-- The perturbation is exact. -/
theorem IsReebPath.perturbation_eq (hP : IsReebPath P o α v) (r : ℝ) : (P.datum r).perturbation =
    exactPerturbation (P.datum r).isLocalFrameOn fun y k => r * α y fun _ => P.frame 0 k y := by
  obtain ⟨e, he, n, h₁, h₂, h₃, h₄, h₅, rfl⟩ := hP.exists_eq
  have h : IsReebFrame o he α v := hP.isReebFrame
  refine funext fun _ => Prod.ext (funext fun y => funext fun k => ?_) rfl
  refine Eq.trans ?_ (frameCurl_const_mul he r
    (fun i => (h.contMDiff_apply i).mdifferentiableAt (by simp)) k).symm
  exact congrArg (r * ·) (h.frameCurl_eq k y).symm

variable {J : (x : Y) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {L L₁ c : ℝ} {ι : Type} [Fintype ι]
  {T : ι → LinearTube (P.frame 0)} {g : ℕ → ℂ → ℝ}
  {x : ℝ → GeneratorBelow α Γ L → MonopoleFloer.Field Y} {k : GeneratorBelow α Γ L → ℤ}
  {d : FarFloer.Taubes.OrientationData α J} {A : Type*} [CommRing A]

/-- **The currents of index one count trajectories**, for flat data, large perturbations and regular
data nearby. -/
theorem IsFlatPath.exists_isCurveCount (hA : HasLineCounts o d Γ A)
    (hα : Manifold3.IsContactForm o α)
    (hn : Manifold3.IsNondegenerateReeb α) (hP : IsFlatPath P o α α' v L₁ T) (hL : L < L₁)
    (hL' : ∀ q : ι → ℕ, ∑ i, q i * (T i).period ≠ L) (hc : IsZeroEnergy P α' v c)
    (hx : IsVortexFamily P α' v c T g x k) (hJ : IsRegularStructure α J)
    (R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T) {l : ℝ} (hlL : l < L)
    (hl : ∀ m : Generator α Γ, action α m.1 ≤ l ↔ action α m.1 < L)
    (hl' : Generator α Γ → ∃ m : Generator α Γ, action α m.1 ≤ l) :
    ∃ k₀ : Generator α Γ → ℤ, ∀ η > 0, ∀ᶠ r in atTop, ∀ δ > 0,
      ∃ (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y)
        (hq : IsTame (P.datum r).isLocalFrameOn (P.datum r).field q),
        (P.datum r).IsSmallChange δ q ∧
        IsAdmissiblePerturbation (P.datum r).isLocalFrameOn (P.datum r).field q ∧
          ∃ (d' : ((P.datum r).perturb hq).OrientationData) (w : _) (ε : Generator α Γ → Aˣ),
            IsCurveCount (fun m => action α m.1) (fun p m => (integralCount d Γ p m : A)) k₀ l η
              ((P.datum r).perturb hq) d' (reebEnergy (Y := Y) P α' c) w ε := by
  classical
  obtain ⟨D, z, hz, hD⟩ := hP.exists_isRigidSystem hα hn hL hL' hc hx hJ R
  have hfin : Finite (GeneratorBelow α Γ L) := by
    have := (EmbeddedContact.finite_setOf_action_le hα hn L).to_subtype
    exact Finite.of_injective (β := {q | Manifold3.IsOrbitSet α q ∧ action α q ≤ L})
      (fun m => ⟨m.1.1, m.1.2.1.1, m.2.le⟩) fun m m' h =>
        Subtype.ext (Subtype.ext (Subtype.mk.inj h))
  obtain ⟨C, hC, hE⟩ := hP.toIsReebPath.exists_abs_reebEnergy_sub_le (c := c)
  refine ⟨fun m => if h : action α m.1 < L then k ⟨m, h⟩ else 0, fun η hη => ?_⟩
  have h1 : ∀ᶠ r in atTop, ∀ m : GeneratorBelow α Γ L,
      |reebEnergy P α' c (x r m) - action α m.1.1| < η / 2 :=
    eventually_all.2 fun m =>
      (hx.tendsto_reebEnergy m).eventually (Metric.ball_mem_nhds _ (half_pos hη))
  filter_upwards [hD, hA hP hL hL' hc hx R hz, h1,
    hx.eventually_existsUnique, eventually_all.2 hx.eventually_isMonopole,
    hP.toIsReebPath.eventually_lt_reebEnergy (c := c) L]
    with r hr ⟨δ₀, hδ₀, hs⟩ hrE hu hxk hred δ hδ
  -- the new system
  obtain ⟨ρ, hρ, hst⟩ := hr.exists_isAdmissiblePerturbation
    (ξ := fun y k => r * α' y fun _ => P.frame 0 k y)
    (contMDiff_pi_space.2 fun k => contMDiff_const.mul (hP.isReebFrame.contMDiff_apply k))
    (fun a _ => congrFun (hP.toIsReebPath.perturbation_eq r) _)
    (lt_min hδ₀ (div_pos (half_pos hη) hC) : 0 < min δ₀ (η / 2 / C))
  obtain ⟨q, hq, hqs, hqa, x', z', hsys, hx', hz'⟩ := hst (min δ (min ρ ((L - l) / C)))
    (lt_min hδ (lt_min hρ (div_pos (sub_pos.2 hlL) hC)))
  refine ⟨q, hq, hqs.mono (min_le_left _ _), hqa, ?_⟩
  -- their classes
  let a (m : GeneratorBelow α Γ L) : ((P.datum r).perturb hq).BlownUpClass :=
    Quot.mk _ ⟨_, (hsys.isMonopole m).isCriticalPoint⟩
  have ha (m : GeneratorBelow α Γ L) :
      (a m).IsRepresentedBy _ _ _ (blowUp (P.datum r).frame (x' m)) := ⟨_, rfl⟩
  obtain ⟨d'⟩ := nonempty_orientationData (P.datum r).contMDiff_field (P.datum r).field_ne_zero hq
    hqa.1
  obtain ⟨ε, hε⟩ := hs hq d' hqa hsys ha fun i => ⟨(hz' i).1.mono (min_le_left _ _), fun t h hh =>
    ((hz' i).2 t h hh).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))⟩
  let w (m : Generator α Γ) : ((P.datum r).perturb hq).BlownUpClass :=
    if h : action α m.1 < L then a ⟨m, h⟩ else a ⟨(hl' m).choose, (hl _).1 (hl' m).choose_spec⟩
  let ε' (m : Generator α Γ) : Aˣ := if h : action α m.1 < L then ε ⟨m, h⟩ else 1
  have hw (m : GeneratorBelow α Γ L) : w m.1 = a m := dif_pos m.2
  have hε' (m : GeneratorBelow α Γ L) : ε' m.1 = ε m := dif_pos m.2
  have hex {m : Generator α Γ} (hm : action α m.1 ≤ l) :
      ∃ n : GeneratorBelow α Γ L, n.1 = m := ⟨⟨m, (hl m).1 hm⟩, rfl⟩
  have hu0 := (P.datum r).field_ne_zero
  refine ⟨d', w, ε', fun m hm m' hm' h => ?_, fun {m} hm => ?_, fun {y} hy hyl => ?_,
    fun {p m} hp hm => ?_⟩
  · -- the classes are different
    obtain ⟨m, rfl⟩ := hex hm
    obtain ⟨m', rfl⟩ := hex hm'
    rw [hw, hw] at h
    obtain ⟨g, hg, hgx⟩ := (ha m).areGaugeEquivalent hu0 (h ▸ ha m')
    have h2 := congrArg BlownUp.blowDown hgx
    rw [blowDown_gauge, blowDown_blowUp (P.datum r).isLocalFrameOn (hsys.isMonopole m).smooth
      (hsys.isMonopole m).spinor_ne_zero, blowDown_blowUp (P.datum r).isLocalFrameOn
        (hsys.isMonopole m').smooth (hsys.isMonopole m').spinor_ne_zero] at h2
    exact congrArg Subtype.val (hsys.eq_of_gaugeField hg h2.symm)
  · -- the monopoles
    obtain ⟨m, rfl⟩ := hex hm
    refine ⟨x' m, hsys.isMonopole m, (hw m).symm ▸ ha m, ?_, ?_⟩
    · rw [dif_pos m.2]
      exact (hx' m).2.1 _ (hxk m).2.2
    · have h2 := hE _ _ (hsys.isMonopole m).smooth (hxk m).1.smooth _ fun p =>
        (((hx' m).1 p).1.trans_le (min_le_right _ _)).le
      rw [mul_div_cancel₀ _ hC.ne'] at h2
      exact (abs_sub_le _ _ _).trans ((add_le_add h2 (hrE m).le).trans_eq (add_halves η))
  · -- all monopoles of small energy
    obtain ⟨x₀, hx₀, g, hg, hgy⟩ := hqs.exists_isStationary hy.toIsStationary
    have hdir := contMDiff_direction (P.datum r).isLocalFrameOn (P.datum r).field
      (P.datum r).contMDiff_field hu0
    have h2 := hE _ x₀ (isSmoothField_gaugeField hdir hg hy.smooth) hx₀.smooth _ fun p =>
      ((hgy p).1.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
    rw [mul_div_cancel₀ _ hC.ne', hP.toIsReebPath.reebEnergy_gaugeField hy.smooth hg r] at h2
    have h3 : reebEnergy P α' c x₀ ≤ L := by linarith [(abs_le.1 h2).1]
    obtain ⟨m, ⟨h, hh, hm⟩, -⟩ := hu x₀ ⟨hx₀, fun h => (hred x₀ hx₀ h).not_ge h3⟩ h3
    obtain ⟨k, hk, hky⟩ := exists_gaugeField_sub_lt hu0 hg hh hm hgy
    obtain ⟨g', hg', h4⟩ := (hx' m).2.2 _ (hy.gaugeField hq hu0 hdir hk) fun p =>
      ⟨(hky p).1.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
        (hky p).2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
    let b : ((P.datum r).perturb hq).BlownUpClass := Quot.mk _ ⟨_, hy.isCriticalPoint⟩
    have hb : b.IsRepresentedBy _ _ _ (blowUp (P.datum r).frame y) := ⟨_, rfl⟩
    have h5 := (hb.gauge (P.datum r).contMDiff_field hu0 hq hk).gauge (P.datum r).contMDiff_field
      hu0 hq hg'
    rw [← blowUp_gaugeField hu0 hk, ← blowUp_gaugeField hu0 hg', h4] at h5
    exact ⟨m.1, (hl _).2 m.2, ((hw m).trans ((ha m).unique h5)).symm ▸ hb⟩
  · -- the counts
    obtain ⟨p, rfl⟩ := hex hp
    obtain ⟨m, rfl⟩ := hex hm
    rw [hw, hw, hε', hε', hε]

end SeibergWitten.VortexSurface
