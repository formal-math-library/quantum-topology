/-
Orbits of rest points under constant gauge transformations.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.ChartPoints
import Canon.Lemmas.MonopoleFloer.Limits.CoulombRest
import Canon.Lemmas.MonopoleFloer.Limits.StillLines
import Canon.Lemmas.MonopoleFloer.Push.GaugeLimits
import Canon.Lemmas.MonopoleFloer.Reducible.GaugeGap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.BlowDownZero

/-!
# The orbits of critical points in Coulomb gauge

Triples are compared up to constant gauge transformations.  Critical points with coclosed one-forms
whose classes are in a finite set are far from each other in this distance, or their distance is
zero.

## Main results

* `MonopoleFloer.exists_forall_dist_orbitPoint`: **critical points are isolated**.
* `MonopoleFloer.IsRatedLine.eq_of_forall_eq`: lines over trajectories that do not move.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields jetNorm_nonneg)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction contMDiff_direction)
open SemilinearFlow (IsCircleAction orbitDist_le exists_norm_sub_rotate_lt rotate rotate_zero)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} {q : Field Y → Field Y}
  {ι : Type} {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))}
  {lam : ι → ℝ} {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  (hJ : IsCircleAction b lam J) (hJ' : ∀ v : FrameFields e.isFrame SpinorPair,
    ∃ w : FrameFields e.isFrame SpinorPair,
      ⇑w = extendedSection (0, orbitDirection e.isFrame u (extendedSection.symm ⇑v).2 1) ∧
        ∀ n, J (hT.embed n v) = hT.embed n w)

include hu hu0 hJ'

/-- **Critical points in Coulomb gauge** are far from each other, up to constant gauge
transformations, if their classes are in a finite set. -/
theorem exists_forall_dist_orbitPoint (hq : IsTame e.isFrame u q)
    {F : Set (CriticalClass e.isFrame u q)} (hF : F.Finite) :
    ∃ r > 0, ∀ s ∈ F, ∀ s' ∈ F, ∀ (c c' : BlownUp Y) (x x' : FrameFields e.isFrame SpinorPair),
      s.IsRepresentedBy e.isFrame u q c → s'.IsRepresentedBy e.isFrame u q c' →
      ⇑x = extendedSection (0, c.toPair) → ⇑x' = extendedSection (0, c'.toPair) →
      orbitAdjoint e.isFrame u 0 c.toPair = 0 → orbitAdjoint e.isFrame u 0 c'.toPair = 0 →
      dist (orbitPoint hJ hT x) (orbitPoint hJ hT x') < r →
      dist (orbitPoint hJ hT x) (orbitPoint hJ hT x') = 0 ∧ s = s' := by
  have h0 (a : CriticalClass e.isFrame u q) : ∃ c, a.IsRepresentedBy e.isFrame u q c :=
    let ⟨c, hc⟩ := Quot.exists_rep a
    ⟨c.1, c.2, hc⟩
  choose k hk using h0
  have hs {c : BlownUp Y} (hc : IsConfiguration e.toFun c) : IsSmoothField c.toPair :=
    ⟨hc.1.1, ((1 + c.radius) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.1.2⟩
  obtain ⟨r, hr, h1⟩ := exists_forall_gaugeField_eq (he := e.isFrame) hu hu0
    (hF.image fun s => (k s).toPair) (by
      rintro _ ⟨s, -, rfl⟩
      exact hs (hk s).1.1)
  have hj := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨A, hA⟩ := exists_fieldNorm_symm_le e.isFrame 2
  obtain ⟨B, hB⟩ := hj.exists_jetNorm_le 2
  have hAB (v : FrameFields e.isFrame SpinorPair) :
      fieldNorm e.toFun 0 (extendedSection.symm ⇑v).2 ≤ |A| * |B| * ‖hT.embed 2 v‖ := by
    refine ((fieldNorm_zero_le 2 _).trans (hA v v.contMDiff)).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_abs_self A) (jetNorm_nonneg _ _)).trans
      (mul_le_mul_of_nonneg_left ((hB v).trans (mul_le_mul_of_nonneg_right (le_abs_self B)
        (norm_nonneg _))) (abs_nonneg A))
  have hd {z : ℂ} (hz : ‖z‖ = 1) (w : FrameFields e.isFrame SpinorPair) :
      dist (orbitPoint hJ hT (turnFields hn hu0 (const_mem_gaugeGroup hz) w))
        (orbitPoint hJ hT w) = 0 := by
    obtain ⟨θ, rfl⟩ : ∃ θ : ℝ, Complex.exp (θ * Complex.I) = z :=
      ⟨z.arg, by simpa [hz] using Complex.norm_mul_exp_arg_mul_I z⟩
    refine le_antisymm ((orbitDist_le _ _ θ).trans_eq (norm_sub_eq_zero_iff.2 ?_)) dist_nonneg
    exact (rotate_embed hu0 hJ' 2 θ w).symm
  have hw {z : ℂ} (hz : ‖z‖ = 1) {c : BlownUp Y} {x : FrameFields e.isFrame SpinorPair}
      (hx : ⇑x = extendedSection (0, c.toPair)) :
      ⇑(turnFields hn hu0 (const_mem_gaugeGroup hz) x) =
        extendedSection (0, (c.gauge (e := e.toFun) e.isFrame u fun _ => z).toPair) := by
    rw [coe_turnFields, hx, LinearEquiv.symm_apply_apply, toPair_gauge, gaugeField_const]
  refine ⟨r / (|A| * |B| + 1), by positivity,
    fun s hsF s' hsF' c c' x x' hc hc' hx hx' h2 h2' h3 => ?_⟩
  obtain ⟨θ, h4⟩ := exists_norm_sub_rotate_lt h3
  change ‖hT.embed 2 x - rotate J θ (hT.embed 2 x')‖ < _ at h4
  rw [rotate_embed hu0 hJ'] at h4
  set z := Complex.exp (θ * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hc'' := hc'.gauge hu hu0 hq (const_mem_gaugeGroup hz)
  have hx'' := hw hz hx'
  obtain ⟨g, hg, h5⟩ := (hk s).areGaugeEquivalent hu0 hc
  obtain ⟨g', hg', h6⟩ := (hk s').areGaugeEquivalent hu0 hc''
  have h7 := (toPair_gauge e.isFrame u g (k s)).symm.trans (congrArg BlownUp.toPair h5).symm
  have h8 := (toPair_gauge e.isFrame u g' (k s')).symm.trans (congrArg BlownUp.toPair h6).symm
  have h9 := h1 _ (mem_image_of_mem _ hsF) _ (mem_image_of_mem _ hsF') g hg g' hg'
  beta_reduce at h9
  rw [h7, h8] at h9
  have h10 : (c'.gauge (e := e.toFun) e.isFrame u fun _ => z).toPair =
      turnField e.isFrame u (fun _ => z) c'.toPair :=
    (toPair_gauge _ _ _ _).trans (gaugeField_const _ _)
  obtain ⟨w, hw1, h11⟩ := h9 h2 (funext fun y => by
    rw [h10, orbitAdjoint_zero]
    exact (orbitAdjoint_zero c'.toPair y).symm.trans (congrFun h2' y)) (by
      have h12 := hAB (turnFields hn hu0 (const_mem_gaugeGroup hz) x' - x)
      have h13 : (extendedSection.symm
          ⇑(turnFields hn hu0 (const_mem_gaugeGroup hz) x' - x)).2 =
            (c'.gauge (e := e.toFun) e.isFrame u fun _ => z).toPair - c.toPair := by
        change (extendedSection.symm (⇑(turnFields hn hu0 (const_mem_gaugeGroup hz) x') - ⇑x)).2 = _
        rw [hx'', hx, ← map_sub, LinearEquiv.symm_apply_apply]
        rfl
      rw [h13, map_sub, norm_sub_rev] at h12
      rw [lt_div_iff₀ (by positivity)] at h4
      nlinarith [norm_nonneg (hT.embed 2 x -
        hT.embed 2 (turnFields hn hu0 (const_mem_gaugeGroup hz) x'))])
  have h12 := hw hw1 hx
  have h13 : turnFields hn hu0 (const_mem_gaugeGroup hz) x' =
      turnFields hn hu0 (const_mem_gaugeGroup hw1) x := FrameFields.ext'
    (hx''.trans ((congrArg (fun x => extendedSection (0, x)) (h11.trans
      (toPair_gauge _ _ _ _).symm)).trans h12.symm))
  have h14 := hc.gauge hu hu0 hq (const_mem_gaugeGroup hw1)
  have h15 : (c'.gauge (e := e.toFun) e.isFrame u fun _ => z) =
      c.gauge (e := e.toFun) e.isFrame u fun _ => w := by
    rw [← pairPoint_toPair hc''.1.1, ← pairPoint_toPair h14.1.1, h11, toPair_gauge]
  refine ⟨le_antisymm ((dist_triangle_left _ _ (orbitPoint hJ hT (turnFields hn hu0
    (const_mem_gaugeGroup hz) x'))).trans_eq ?_) dist_nonneg, h14.unique (h15 ▸ hc'')⟩
  rw [hd hz, h13, hd hw1, add_zero]

omit [T2Space Y] [ConnectedSpace Y] hu hu0 hJ' in
/-- Limits of triples are limits of their orbits. -/
theorem tendsto_orbitPoint {α : Type*} {l : Filter α} {v : α → FrameFields e.isFrame SpinorPair}
    {x : FrameFields e.isFrame SpinorPair}
    (h : Tendsto (fun t => hT.embed 2 (v t)) l (𝓝 (hT.embed 2 x))) :
    Tendsto (fun t => orbitPoint hJ hT (v t)) l (𝓝 (orbitPoint hJ hT x)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun t => ?_)
    (tendsto_iff_norm_sub_tendsto_zero.1 h))
  refine (orbitDist_le _ _ 0).trans_eq ?_
  rw [rotate_zero]
  rfl

omit hJ' in
/-- Lines over trajectories that do not move are constant. -/
theorem IsRatedLine.eq_of_forall_eq (hq : IsTame e.isFrame u q) {A L : ℝ}
    {v w : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsRatedLine u q A L q v w)
    {γ : ℝ → BlownUp Y} {a b : CriticalClass e.isFrame u q} (hγ : IsTrajectory e.isFrame u q a b γ)
    (h : ∀ t, γ t = γ 0)
    (hg : ∀ t, AreGaugeEquivalent e.isFrame u (γ t)
      (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2)) (t : ℝ) : v t = v 0 := by
  have h1 : IsCriticalPoint e.isFrame u q (γ 0) := by
    refine ⟨hγ.2.1 0, ?_⟩
    have h1 := hγ.2.2.1 0
    rw [show γ = fun _ => γ 0 from funext h] at h1
    rw [← neg_eq_zero, ← h1]
    simp only [tangentTimeDeriv, coordinates, deriv_const]
    rfl
  have h2 (t : ℝ) : IsCriticalPoint e.isFrame u q
      (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2) := by
    obtain ⟨g, hg, h2⟩ := hg t
    rw [h2, h t]
    exact (CriticalClass.IsRepresentedBy.gauge hu hu0 hq hg ⟨h1, rfl⟩).1
  have h3 (t : ℝ) := hv.isFiniteLine.pairField_eq_zero hu hu0 (fun t => by
    rw [hv.coe_eq, LinearEquiv.symm_apply_apply]
    exact gradient_blowDown_eq_zero_of_isTame hq hu0 (contMDiff_direction e.isFrame u hu hu0)
      (h2 t)) t
  have h4 (t : ℝ) : coulombField e.isFrame u 1 q (extendedSection.symm ⇑(v t)) = 0 := by
    obtain ⟨h4, -, h5⟩ := (pairField_eq_zero_iff hu hu0 hq
      (isSmoothExtended_symm (w t).contMDiff)).1 (h3 t)
    rw [hv.coe_eq, LinearEquiv.symm_apply_apply] at h4 h5
    refine (coulombField_eq_zero_iff hu hu0 hq (hv.radius_nonneg t)).2
      ⟨h4, h2 t, funext fun y => ?_⟩
    rw [orbitAdjoint_zero]
    exact (orbitAdjoint_zero (belowTriple e.toFun (extendedSection.symm ⇑(v t))).2 y).symm.trans
      (congrFun h5 y)
  refine FrameFields.ext' (funext fun y => ?_)
  have h5 (t : ℝ) : HasDerivAt (fun t => v t y) 0 t :=
    (hv.hasDerivAt t y (mem_univ t)).congr_deriv (by rw [h4, map_zero, Pi.zero_apply, neg_zero])
  exact is_const_of_deriv_eq_zero (fun t => (h5 t).differentiableAt) (fun t => (h5 t).deriv) t 0

end MonopoleFloer
