/-
Triples of points of the blow-up: their limits, and their orbits.
-/
import Canon.Lemmas.MonopoleFloer.Limits.RestOrbits
import Canon.Lemmas.MonopoleFloer.Push.Convergence

/-!
# Triples of points and their orbits

A triple in Coulomb gauge records a point of the blow-up.  If triples converge in every order, so do
the points.  Triples at distance zero, up to constant gauge transformations, record points of one
critical class.

## Main definitions

* `MonopoleFloer.CriticalClass.IsOrbit hT hJ a p`: the point `p` is the orbit of a critical point in
  the class `a`.

## Main results

* `SemilinearFlow.exists_eq_rotate`: points at distance zero lie on one orbit.
* `MonopoleFloer.tendsToPair_pairPoint`: limits of the points.
* `MonopoleFloer.CriticalClass.IsOrbit.unique`: the class of an orbit.
* `MonopoleFloer.isOrbit_of_tendsto_embed`: **limits of critical points**.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields jetNorm_nonneg)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsCircleAction OrbitSpace orbitDist rotate)
open FurtherProofs.MonopoleKnot

noncomputable section

/-- Points with orbits at distance zero lie on one orbit. -/
theorem SemilinearFlow.exists_eq_rotate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {J : H →L[ℝ] H} {x y : H} (h : orbitDist J x y = 0) :
    ∃ θ, x = rotate J θ y := by
  have hc : Continuous fun θ : ℝ => ‖x - rotate J θ y‖ := by
    simp only [rotate_apply]
    fun_prop
  obtain ⟨θ, -, hθ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_isMinOn
    (nonempty_Icc.2 (by positivity)) hc.continuousOn
  have hp : Function.Periodic (fun θ : ℝ => ‖x - rotate J θ y‖) (2 * Real.pi) := fun θ => by
    simp only [rotate_apply, Real.sin_add_two_pi, Real.cos_add_two_pi]
  refine ⟨θ, sub_eq_zero.1 (norm_le_zero_iff.1 (h ▸ le_ciInf fun θ' => ?_))⟩
  obtain ⟨θ₁, hθ₁, h1⟩ := hp.exists_mem_Ico₀ (by positivity) θ'
  exact (hθ (Ico_subset_Icc_self hθ₁)).trans h1.ge

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}

section Limits

variable {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}

/-- **The points of triples that converge in every order** converge. -/
theorem tendsToPair_pairPoint (hj : IsJetScale hT) {x : ℕ → FrameFields e.isFrame SpinorPair}
    {z : FrameFields e.isFrame SpinorPair}
    (h : ∀ m, Tendsto (fun n => hT.embed m (x n)) atTop (𝓝 (hT.embed m z)))
    (hx : ∀ n, 0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑(x n)).2).radius)
    (hz : 0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑z).2).radius) :
    TendsToPair e.toFun (fun n => pairPoint e.toFun (extendedSection.symm ⇑(x n)).2)
      (pairPoint e.toFun (extendedSection.symm ⇑z).2) := by
  have hx (n : ℕ) := ne_zero_of_radius_pairPoint_nonneg (hx n)
  have hz := ne_zero_of_radius_pairPoint_nonneg hz
  have hs (x : FrameFields e.isFrame SpinorPair) := (isSmoothExtended_symm x.contMDiff).2
  have hc (n : ℕ) := isConfiguration_blowUp e.isFrame (hs (x n)) (hx n)
  have h1 := tendsToPair_blowUp e.isFrame (fun n => (hc n).1) (fun n => (hc n).2.ne') (hs z) hz
    fun m => by
      obtain ⟨C, hC⟩ := exists_fieldNorm_symm_le e.isFrame m
      obtain ⟨C', hC'⟩ := hj.exists_jetNorm_le m
      have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 (h m)).const_mul (|C| * C')
      refine squeeze_zero (fun t => Real.sqrt_nonneg _) (fun n => ?_) (by simpa using h1)
      rw [blowDown_blowUp e.isFrame (hs (x n)) (hx n), ← Prod.snd_sub, ← map_sub,
        ← FrameFields.coe_sub, ← map_sub, mul_assoc]
      exact (hC _ (x n - z).contMDiff).trans (mul_le_mul (le_abs_self C) (hC' _)
        (jetNorm_nonneg _ _) (abs_nonneg C))
  exact ⟨h1.tendsto_fieldNorm, h1.tendsto_radius.sub_const 1⟩

end Limits

variable {ι : Type} {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))}
  {lam : ι → ℝ} {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)} {q : Field Y → Field Y}

/-- The point `p` is the orbit of a critical point in the class `a`. -/
def CriticalClass.IsOrbit (hT : SolvableOperator (freeOperator (he := e.isFrame) hn))
    (hJ : IsCircleAction b lam J) (a : CriticalClass e.isFrame u q) (p : OrbitSpace hJ) : Prop :=
  ∃ (c : BlownUp Y) (x : FrameFields e.isFrame SpinorPair), a.IsRepresentedBy e.isFrame u q c ∧
    ⇑x = extendedSection (0, c.toPair) ∧ orbitPoint hJ hT x = p

variable {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} {hJ : IsCircleAction b lam J}
  [T2Space Y] (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hq : IsTame e.isFrame u q)

include hu hu0 hq

section Phase

variable (hR : ∀ v : FrameFields e.isFrame SpinorPair, ∃ w : FrameFields e.isFrame SpinorPair,
      ⇑w = extendedSection (0, orbitDirection e.isFrame u (extendedSection.symm ⇑v).2 1) ∧
        ∀ n, J (hT.embed n v) = hT.embed n w)
include hR

/-- Orbits at distance zero belong to one class. -/
theorem CriticalClass.IsOrbit.congr {a : CriticalClass e.isFrame u q} {p : OrbitSpace hJ}
    (ha : a.IsOrbit hT hJ p) {x : FrameFields e.isFrame SpinorPair}
    (h : Inseparable (orbitPoint hJ hT x) p) : a.IsOrbit hT hJ (orbitPoint hJ hT x) := by
  obtain ⟨c, y, hc, hy, rfl⟩ := ha
  obtain ⟨θ, hθ⟩ := SemilinearFlow.exists_eq_rotate (Metric.inseparable_iff.1 h)
  obtain rfl := hT.embed_injective 2 (hθ.trans (rotate_embed hu0 hR 2 θ y))
  refine ⟨_, _, hc.gauge hu hu0 hq
    (const_mem_gaugeGroup (Complex.norm_exp_ofReal_mul_I θ)), ?_, rfl⟩
  rw [coe_turnFields, hy, LinearEquiv.symm_apply_apply, toPair_gauge, gaugeField_const]

/-- **The class of an orbit** is unique. -/
theorem CriticalClass.IsOrbit.unique {a a' : CriticalClass e.isFrame u q}
    {p p' : OrbitSpace hJ} (ha : a.IsOrbit hT hJ p) (ha' : a'.IsOrbit hT hJ p')
    (h : Inseparable p p') : a = a' := by
  obtain ⟨c, x, hc, hx, rfl⟩ := ha
  obtain ⟨c', x', hc', hx', h1⟩ := ha'.congr hu hu0 hq hR h
  obtain rfl : x' = x := hT.embed_injective 2 (congrArg OrbitSpace.point h1)
  have h2 : c.toPair = c'.toPair :=
    congrArg Prod.snd (extendedSection.injective (hx.symm.trans hx'))
  rw [← pairPoint_toPair hc.1.1, h2, pairPoint_toPair hc'.1.1] at hc
  exact hc.unique hc'

end Phase

variable [ConnectedSpace Y]

/-- **Limits of critical points** belong to the class of the limit in any other gauge. -/
theorem isOrbit_of_tendsto_embed {q' : ℕ → Field Y → Field Y} {a : CriticalClass e.isFrame u q}
    {a' : ∀ n, CriticalClass e.isFrame u (q' n)} {c : ℕ → BlownUp Y} {c₀ : BlownUp Y}
    (ha : a.IsRepresentedBy e.isFrame u q c₀) (hc : TendsToPair e.toFun c c₀)
    (hac : ∀ᶠ n in atTop, (a' n).IsRepresentedBy e.isFrame u (q' n) (c n))
    {x : ℕ → FrameFields e.isFrame SpinorPair} {d : ℕ → BlownUp Y}
    (hd : ∀ n, (a' n).IsRepresentedBy e.isFrame u (q' n) (d n))
    (hx : ∀ n, ⇑(x n) = extendedSection (0, (d n).toPair)) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {z : FrameFields e.isFrame SpinorPair}
    (hz : coulombField e.isFrame u 1 q (extendedSection.symm ⇑z) = 0)
    (hz0 : 0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑z).2).radius)
    (h : ∀ m, Tendsto (fun n => hT.embed m (x (φ n))) atTop (𝓝 (hT.embed m z))) :
    a.IsOrbit hT hJ (orbitPoint hJ hT z) := by
  have hx' (n : ℕ) : pairPoint e.toFun (extendedSection.symm ⇑(x n)).2 = d n := by
    rw [hx, LinearEquiv.symm_apply_apply, pairPoint_toPair (hd n).1.1]
  have h1 := tendsToPair_pairPoint (isJetScale_freeOperator hu hu0 hn hT) h (fun n => by
    rw [hx']
    exact (hd _).1.1.2.1) hz0
  simp only [hx'] at h1
  have h2 : TendsToPair e.toFun (fun n => c (φ n)) c₀ :=
    ⟨fun m => (hc.tendsto_fieldNorm m).comp hφ, hc.tendsto_radius.comp hφ⟩
  have hzs := (isSmoothExtended_symm z.contMDiff).2
  obtain ⟨g, hg, h3⟩ := h2.areGaugeEquivalent (he := e.isFrame) hu hu0 h1 ha.1.1.1
    (isSmoothField_pairPoint hzs) ((hφ.eventually hac).mono fun n hn =>
      ⟨hn.1.1.1, hn.areGaugeEquivalent hu0 (hd (φ n))⟩).frequently
  refine ⟨_, z, h3 ▸ ha.gauge hu hu0 hq hg, ?_, rfl⟩
  rw [toPair_pairPoint e.isFrame hzs (ne_zero_of_radius_pairPoint_nonneg hz0),
    ← ((coulombField_eq_zero_iff hu hu0 hq hz0).1 hz).1, Prod.mk.eta,
    LinearEquiv.apply_symm_apply]

end MonopoleFloer
