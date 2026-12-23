/-
Lines on the blow-up which converge in every order converge with all derivatives on slabs.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.TimeDerivatives
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombLines
import Canon.Lemmas.MonopoleFloer.Limits.SolutionLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.SlabConvergence

/-!
# Limits of lines on slabs

Lines on the blow-up solve a differential equation in every order of the scale, so their derivatives
in the time are smooth functions of their values in a higher order.  Lines which converge in every
order, locally uniformly in the time, therefore converge with all derivatives on compact parts of
the cylinder.

## Main results

* `MonopoleFloer.slabValue`: the values of triples on the cylinder.
* `MonopoleFloer.IsCoulombFlow.tendsto_sobolevSize_cylinderTriple`: **limits on slabs**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- The value of a triple on the cylinder in terms of its section. -/
def slabValue : SpinorPair →L[ℝ] PairSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (WithLp.toLp 2 (Fin.cons (2 * -v.fst.re)
        ![2 * v.fst.imI, 2 * v.fst.imJ, 2 * v.fst.imK]), v.snd)
      map_add' := fun v w => congrArg (WithLp.toLp 2) (Prod.ext (congrArg (WithLp.toLp 2)
        (funext fun i => by fin_cases i <;> simp [mul_add]; ring)) rfl)
      map_smul' := fun c v => congrArg (WithLp.toLp 2) (Prod.ext (congrArg (WithLp.toLp 2)
        (funext fun i => by fin_cases i <;> simp [mul_left_comm])) rfl) }

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)} {ι P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))}
  {lam : ι → ℝ} {s : ℝ} {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)} (h : IsCoulombFlow hT b lam J s q N) {ε : P}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include h hu hu0

/-- **Lines which converge in every order** converge with all derivatives on slabs. -/
theorem IsCoulombFlow.tendsto_sobolevSize_cylinderTriple
    {v : ℕ → ℝ → FrameFields e.isFrame SpinorPair} {v' : ℝ → FrameFields e.isFrame SpinorPair}
    (hv : ∀ n, IsSmoothLine (fun _ => coulombField e.isFrame u s (q ε)) univ (v n))
    (h0 : ∀ n t, (extendedSection.symm ⇑(v n t)).2.2 ≠ 0)
    (hv' : IsSmoothLine (fun _ => coulombField e.isFrame u s (q ε)) univ v')
    (h0' : ∀ t, (extendedSection.symm ⇑(v' t)).2.2 ≠ 0)
    (hlim : ∀ m, TendstoLocallyUniformly (fun n t => hT.embed m (v n t))
      (fun t => hT.embed m (v' t)) atTop) {K : Set (ℝ × Y)} (hK : IsCompact K) (k : ℕ) :
    Tendsto (fun n => sobolevSize (cylinderFrame e.toFun) K k
      (cylinderTriple (v n) - cylinderTriple v')) atTop (𝓝 0) := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  -- the derivatives in the time
  have hd {v : ℝ → FrameFields e.isFrame SpinorPair}
      (hv : IsSmoothLine (fun _ => coulombField e.isFrame u s (q ε)) univ v)
      (h0 : ∀ t, (extendedSection.symm ⇑(v t)).2.2 ≠ 0) (n : ℕ) (t : ℝ) :
      HasDerivAt (fun t => hT.embed (n + 2) (v t)) (hT.baseMap (hT.embed (n + 2 + 1) (v t)) -
        N n ε (hT.embed (n + 2) (v t))) t := by
    obtain ⟨w, hw, hN⟩ := h.exists_value ε (v t) (h0 t)
    refine (hj.hasDerivAt_embed hv.isSmoothFamily (v := -w) (fun y =>
      (hv.hasDerivAt t y (mem_univ t)).congr_deriv (congrArg Neg.neg (congrFun hw y).symm))
        (n + 2)).congr_deriv ?_
    rw [hN, hT.baseMap_embed, ← map_sub, sub_add_cancel_right]
  have hJ {v : ℝ → FrameFields e.isFrame SpinorPair}
      (h0 : ∀ t, (extendedSection.symm ⇑(v t)).2.2 ≠ 0) (n : ℕ) (t : ℝ) :
      hT.embed n (v t) ∈ {x | J x ≠ 0} := (h.apply_embed_eq_zero_iff hu0 n (v t)).not.2 (h0 t)
  have hlim' (j m : ℕ) : TendstoLocallyUniformly
      (fun n => iteratedDeriv j fun t => hT.embed (m + 2) (v n t))
      (iteratedDeriv j fun t => hT.embed (m + 2) (v' t)) atTop := by
    obtain ⟨G, hG, hGv⟩ := (h.isScaleField ε).exists_iteratedDeriv_eq 2 m j
    rw [funext (hGv v' (hd hv' h0') (hJ h0')),
      funext fun n => funext (hGv (v n) (hd (hv n) (h0 n)) (hJ (h0 n)))]
    refine tendstoLocallyUniformly_iff_forall_tendsto.2 fun t => ?_
    have h1 := (hG.continuousOn.continuousAt ((h.isScaleField ε).isOpen.mem_nhds
      (hJ h0' (m + j + 2) t))).tendsto
    have h2 := ((hj.continuous_embed hv'.isSmoothFamily (m + j + 2)).tendsto t).comp
      (tendsto_snd (f := atTop (α := ℕ)))
    have h3 := (tendsto_iff_of_dist (tendsto_uniformity_iff_dist_tendsto_zero.1
      (tendstoLocallyUniformly_iff_forall_tendsto.1 (hlim (m + j + 2)) t))).1 h2
    exact ((h1.comp h2).prodMk_nhds (h1.comp h3)).mono_right (nhds_le_uniformity _)
  have hlim'' (j m : ℕ) : TendstoLocallyUniformly
      (fun n => iteratedDeriv j fun t => hT.embed m (v n t))
      (iteratedDeriv j fun t => hT.embed m (v' t)) atTop := by
    have h1 {v : ℝ → FrameFields e.isFrame SpinorPair}
        (hv : IsSmoothLine (fun _ => coulombField e.isFrame u s (q ε)) univ v) :
        (iteratedDeriv j fun t => hT.embed m (v t)) =
          ⇑(hT.inclusion ^ 2) ∘ iteratedDeriv j fun t => hT.embed (m + 2) (v t) := by
      obtain ⟨p, -, hp⟩ := hj.exists_iteratedDeriv hv.isSmoothFamily j
      exact funext fun t => ((hp m t).symm.trans (hT.inclusion_pow_embed m 2 (p t)).symm).trans
        (congrArg ⇑(hT.inclusion ^ 2) (hp (m + 2) t))
    rw [h1 hv', funext fun n => h1 (hv n)]
    exact (hT.inclusion ^ 2).uniformContinuous.comp_tendstoLocallyUniformly (hlim' j m)
  have key := hj.tendsto_sobolevSize (fun n => (hv n).isSmoothFamily) hv'.isSmoothFamily
    hlim'' hK k
  obtain ⟨B, hB⟩ := exists_sobolevSize_apply_le (isLocalFrameOn_cylinderFrame e.isFrame) hK
    (contMDiff_const (c := slabValue)) k
  have h2 := ENNReal.Tendsto.const_mul (a := B) key (.inr ENNReal.coe_ne_top)
  rw [mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun n => (congrArg _ (funext fun x => ?_)).trans_le
      (hB _ (ContMDiff.sub (hv n).isSmoothFamily hv'.isSmoothFamily))
  exact (map_sub slabValue (v n x.1 x.2) (v' x.1 x.2)).symm

end MonopoleFloer
