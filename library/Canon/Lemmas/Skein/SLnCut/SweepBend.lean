import Mathlib.Analysis.Calculus.MeanValue
import Canon.Lemmas.Skein.SLnCut.EdgeUpdate
import Canon.Lemmas.Skein.SLnCut.FramingTurn
import Canon.Lemmas.Skein.SLnCut.SweepCoords
import Canon.Lemmas.Skein.SLnCut.TurnData
import Canon.Lemmas.Skein.SLnCut.VertexRays

/-!
# Bending an edge at a vertex

Near a vertex in a window one edge is pushed in a direction `D` by a function of the time which
vanishes at the vertex.  If the velocities so met stay in general position modulo the framing at
the vertex, no new intersections appear, and the velocity at the vertex changes by `D`.

## Main definitions

* `Skein.SLnCut.endCoord ψ e y`: the velocity at an end in coordinates.
* `Skein.SLnCut.endsAt e p`: the ends at a point.

## Main results

* `Skein.SLnCut.IsSweepWindow.isVertexConfig`: general position at a vertex.
* `Skein.SLnCut.IsSweepWindow.exists_pos_forall_sweepStep_bend`: the bending.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Skein.SLnCut

open KRel Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  [FiniteDimensional ℝ E] {o : Manifold.Orientation I S} {A : Set S}
  {ech : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : Coords → S × ℝ} {χ : Coords → ℝ} {U : Set Coords} {K : Set (S × ℝ)} {T : Set (ℝ × ℝ)}

/-- The velocity at an end of an edge in the coordinates of a chart. -/
def endCoord (ψ : Coords → S × ℝ) (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (y : Fin nE × Bool) : Coords :=
  fibreCoord (I := I.prod 𝓘(ℝ, ℝ)) ψ (endFrame e y).proj (endVelocity e y)

/-- The ends of edges at the point `p`. -/
def endsAt (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (p : S × ℝ) :
    Set (Fin nE × Bool) :=
  {y | (endFrame e y).proj = p}

namespace IsSweepWindow

variable (hw : IsSweepWindow o A ech ψ χ U K) (h : IsWebParam n c e) {x : Fin nE × Bool}
  {q₀ : Coords} (hx : (endFrame e x).proj = ψ q₀)
include hw h hx

/-- At a vertex in the window all ends are heads, or all are tails, with one framing. -/
theorem eq_of_mem_endsAt {y : Fin nE × Bool} (hy : y ∈ endsAt e (ψ q₀)) :
    y.2 = x.2 ∧ endFrame e y = endFrame e x := by
  obtain ⟨h1, h2, -⟩ := (h.2.2.2.2.2.2.2 x (hx ▸ fst_mem_interior hw.isWallChart q₀)).2 y
    (Eq.trans hy hx.symm)
  exact ⟨h1, h2⟩

/-- **General position at a vertex** in the coordinates of the window. -/
theorem isVertexConfig :
    IsVertexConfig (endsAt e (ψ q₀)) (fibreCoord ψ (endFrame e x).proj (endFrame e x).2)
      (endCoord ψ e) := by
  have hF := hw.isWallChart.isFibreChart
  set F := fibreCoord ψ (endFrame e x).proj (endFrame e x).2
  have hint : ∀ y ∈ endsAt e (ψ q₀), (endFrame e y).proj.1 ∈ I.interior S := fun y hy => by
    rw [show (endFrame e y).proj = ψ q₀ from hy]
    exact fst_mem_interior hw.isWallChart q₀
  have hLI : ∀ y ∈ endsAt e (ψ q₀), LinearIndependent ℝ ![endCoord ψ e y, F] := fun y hy => by
    have hb : endTime y.2 ∈ Icc (0 : ℝ) 1 := by cases y.2 <;> simp [endTime]
    have h2 := (linearIndependent_fibreCoord_iff hF (x := (endFrame e y).proj)
      ⟨q₀, Eq.symm hy⟩).2 ((h.2.1 y.1).1.2.2 _ hb)
    rw [show F = fibreCoord ψ (endFrame e y).proj (endFrame e y).2 by
      rw [(hw.eq_of_mem_endsAt h hx hy).2]]
    exact h2
  refine fun y hy => ⟨hLI y hy, fun z hz hzy θ hθ => LinearIndependent.pair_iff.2 fun s t hst => ?_⟩
  rcases eq_or_ne s 0 with rfl | hs
  · rw [zero_smul, zero_add] at hst
    exact ⟨rfl, (smul_eq_zero.1 hst).resolve_right ((hLI y hy).ne_zero 1)⟩
  exfalso
  rcases eq_or_lt_of_le hθ.1 with rfl | h0
  · exact neg_ne_zero.2 hs (LinearIndependent.pair_iff.1 (hLI y hy) (-s) t
      (by rw [← hst]; module)).1
  rcases eq_or_lt_of_le hθ.2 with rfl | h1
  · exact hs (LinearIndependent.pair_iff.1 (hLI z hz) s t (by rw [← hst]; module)).1
  obtain ⟨-, m2, m3⟩ := (h.2.2.2.2.2.2.2 y (hint y hy)).2 z (Eq.trans hz (Eq.symm hy))
  refine m3.resolve_left hzy ((1 - θ) / θ) (-(t / (s * θ))) (div_pos (by linarith) h0) ?_
  set p := (endFrame e y).proj
  refine injective_fibreCoord hF (I := I.prod 𝓘(ℝ, ℝ)) (x := p) ⟨q₀, Eq.symm hy⟩ ?_
  refine Eq.trans ?_ ((map_add (mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Coords) (fibreInv ψ) p) _ _).trans
    (congrArg₂ _ (map_smul _ _ _) (map_smul _ _ _))).symm
  change fibreCoord (I := I.prod 𝓘(ℝ, ℝ)) ψ p (endVelocity e z) =
    ((1 - θ) / θ) • endCoord ψ e y + (-(t / (s * θ))) • fibreCoord ψ p (endFrame e y).2
  have hz' : fibreCoord (I := I.prod 𝓘(ℝ, ℝ)) ψ p (endVelocity e z) = endCoord ψ e z := by
    rw [endCoord, show (endFrame e z).proj = p from Eq.trans hz (Eq.symm hy)]
  rw [hz', show fibreCoord ψ p (endFrame e y).2 = F by
    show fibreCoord ψ (endFrame e y).proj (endFrame e y).2 = _
    rw [(hw.eq_of_mem_endsAt h hx hy).2]]
  refine smul_right_injective Coords (mul_ne_zero hs h0.ne') ?_
  simp only [smul_add, smul_smul]
  rw [show s * θ * ((1 - θ) / θ) = s * (1 - θ) by field_simp,
    show s * θ * -(t / (s * θ)) = -t by field_simp, ← sub_eq_zero, ← hst]
  module

/-- The times near a vertex at which the edges are in the window, the bent velocities of the first
edge stay independent of the framing and go forward, and the bent edge meets the others only at
the vertex. -/
theorem exists_bend_times (hq₀ : q₀ ∈ U) {D : Coords} {R : ℝ} (hR : 0 ≤ R)
    (hsmall : R * ‖D‖ < ‖endCoord ψ e x‖)
    (hD : ∀ r ∈ Icc (-R) R, IsVertexConfig (endsAt e (ψ q₀))
      (fibreCoord ψ (endFrame e x).proj (endFrame e x).2)
      (update (endCoord ψ e) x (endCoord ψ e x + r • D))) :
    ∃ η > 0, ∀ t ∈ Icc (0 : ℝ) 1, |t - endTime x.2| < η →
      (e x.1 t).proj ∈ ψ '' U ∧
      (∀ r ∈ Icc (-R) R, LinearIndependent ℝ
        ![fibreCoord ψ (e x.1 t).proj (curveVelocity (e x.1) (Icc 0 1) t) + r • D,
          fibreCoord ψ (e x.1 t).proj (e x.1 t).2] ∧
        0 < inner ℝ (endCoord ψ e x)
          (fibreCoord ψ (e x.1 t).proj (curveVelocity (e x.1) (Icc 0 1) t) + r • D)) ∧
      ∀ t' ∈ Icc (0 : ℝ) 1, |t' - endTime x.2| < η → ∀ y ∈ endsAt e (ψ q₀), y ≠ x →
        ∀ r ∈ Icc (-R) R, fibreInv ψ (e x.1 t).proj + (r * (t - endTime x.2)) • D =
            fibreInv ψ (e y.1 t').proj → t = endTime x.2 ∧ t' = endTime x.2 := by
  have hFc := hw.isWallChart.isFibreChart
  have hconf := hw.isVertexConfig h hx
  have heq := fun y hy => hw.eq_of_mem_endsAt h hx (y := y) hy
  have hxY : x ∈ endsAt e (ψ q₀) := hx
  obtain ⟨j, bb⟩ := x
  set b := endTime bb
  set s := Icc (0 : ℝ) 1
  have hbs : b ∈ s := by cases bb <;> simp [b, s, endTime]
  have hud : UniqueDiffOn ℝ s := uniqueDiffOn_Icc zero_lt_one
  have hr₀ : (e j b).proj ∈ range ψ := ⟨q₀, hx.symm⟩
  have hend : ∀ y ∈ endsAt e (ψ q₀), endFrame e y = e y.1 b := fun y hy => by
    rw [endFrame, (heq y hy).1]
  have hv : ∀ y ∈ endsAt e (ψ q₀),
      @Eq Coords (endCoord ψ e y) (fibreCoord ψ (e y.1 b).proj (curveVelocity (e y.1) s b)) :=
    fun y hy => by
      unfold endCoord endVelocity
      rw [hend y hy, (heq y hy).1]
  have hrange : ∀ y ∈ endsAt e (ψ q₀), ∀ᶠ t in 𝓝[s] b, (e y.1 t).proj ∈ ψ '' U := fun y hy => by
    refine ((h.2.1 y.1).1.1.continuousOn b hbs).preimage_mem_nhdsWithin
      (hw.isOpen_image.mem_nhds ⟨q₀, hq₀, ?_⟩)
    rw [← hend y hy]
    exact Eq.symm hy
  have hvel : ContinuousWithinAt
      (fun t => fibreCoord ψ (e j t).proj (curveVelocity (e j) s t)) s b :=
    continuousWithinAt_fibreCoord hFc (P := fun t => (e j t).proj)
      (g := fun t => curveVelocity (e j) s t)
      (((continuousOn_curveVelocity_family (F := fun _ => e j) hud
        ((h.2.1 j).1.1.comp contDiff_snd.contMDiff.contMDiffOn fun z hz => hz.2)).comp
        (continuous_const.prodMk continuous_id).continuousOn fun t ht =>
          ⟨mem_univ (0 : ℝ), ht⟩) b hbs) hr₀
  have hfrm : ContinuousWithinAt (fun t => fibreCoord ψ (e j t).proj (e j t).2) s b :=
    continuousWithinAt_fibreCoord hFc (P := fun t => (e j t).proj) (g := fun t => (e j t).2)
      ((h.2.1 j).1.2.1 b hbs) hr₀
  have hind : ∀ᶠ t in 𝓝[s] b, ∀ r ∈ Icc (-R) R, LinearIndependent ℝ
      ![fibreCoord ψ (e j t).proj (curveVelocity (e j) s t) + r • D,
        fibreCoord ψ (e j t).proj (e j t).2] ∧
      0 < inner ℝ (endCoord ψ e (j, bb))
        (fibreCoord ψ (e j t).proj (curveVelocity (e j) s t) + r • D) := by
    rw [eventually_nhdsWithin_iff]
    suffices h1 : ∀ᶠ t in 𝓝 b, ∀ r ∈ Icc (-R) R, t ∈ s → LinearIndependent ℝ
        ![fibreCoord ψ (e j t).proj (curveVelocity (e j) s t) + r • D,
          fibreCoord ψ (e j t).proj (e j t).2] ∧
        0 < inner ℝ (endCoord ψ e (j, bb))
          (fibreCoord ψ (e j t).proj (curveVelocity (e j) s t) + r • D) from
      h1.mono fun t ht hts r hr => ht r hr hts
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun r hr => ?_
    have hmaps : MapsTo Prod.fst (s ×ˢ (univ : Set ℝ)) s := fun z hz => hz.1
    have hW : ContinuousWithinAt (fun z : ℝ × ℝ =>
        fibreCoord ψ (e j z.1).proj (curveVelocity (e j) s z.1) + z.2 • D) (s ×ˢ univ) (b, r) :=
      (hvel.comp (f := Prod.fst) (x := (b, r)) continuousWithinAt_fst hmaps).add
        (continuousWithinAt_snd.smul continuousWithinAt_const)
    have hc : ContinuousWithinAt (fun z : ℝ × ℝ =>
        ![fibreCoord ψ (e j z.1).proj (curveVelocity (e j) s z.1) + z.2 • D,
          fibreCoord ψ (e j z.1).proj (e j z.1).2]) (s ×ˢ univ) (b, r) := by
      refine continuousWithinAt_pi.2 fun i => ?_
      fin_cases i
      exacts [hW, hfrm.comp (f := Prod.fst) (x := (b, r)) continuousWithinAt_fst hmaps]
    have hv₀ : @Eq Coords (endCoord ψ e (j, bb))
        (fibreCoord ψ (e j b).proj (curveVelocity (e j) s b)) := hv _ hxY
    have h0 : LinearIndependent ℝ
        ![fibreCoord ψ (e j b).proj (curveVelocity (e j) s b) + r • D,
          fibreCoord ψ (e j b).proj (e j b).2] := by
      have h1 := (hD r hr _ hxY).1
      rw [update_self, hv₀] at h1
      exact h1
    have h1 : 0 < inner ℝ (endCoord ψ e (j, bb))
        (fibreCoord ψ (e j b).proj (curveVelocity (e j) s b) + r • D) := by
      erw [← hv₀]
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have h2 : |r * inner ℝ (endCoord ψ e (j, bb)) D| ≤ R * (‖endCoord ψ e (j, bb)‖ * ‖D‖) := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.2 hr) (abs_real_inner_le_norm _ _) (abs_nonneg _) hR
      rw [abs_le] at h2
      have hn : 0 < ‖endCoord ψ e (j, bb)‖ :=
        lt_of_le_of_lt (mul_nonneg hR (norm_nonneg D)) hsmall
      nlinarith [mul_pos hn (sub_pos.2 hsmall)]
    filter_upwards [eventually_nhdsWithin_iff.1 (hc.preimage_mem_nhdsWithin
      ((isOpen_setOfPred_linearIndependent (ι := Fin 2)).mem_nhds h0)),
      eventually_nhdsWithin_iff.1 ((ContinuousWithinAt.inner (𝕜 := ℝ)
        (continuousWithinAt_const (b := endCoord ψ e (j, bb))) hW).eventually
          (isOpen_Ioi.mem_nhds h1))] with z hz hz' hzs
    exact ⟨hz ⟨hzs, trivial⟩, hz' ⟨hzs, trivial⟩⟩
  have hside : s ⊆ Ici b ∨ s ⊆ Iic b := by
    cases bb
    · exact .inl fun t ht => ht.1
    · exact .inr fun t ht => ht.2
  have hder : ∀ y ∈ endsAt e (ψ q₀), HasDerivWithinAt (fun t => fibreInv ψ (e y.1 t).proj)
      (endCoord ψ e y) s b := fun y hy => by
    rw [hv y hy]
    refine hasDerivWithinAt_fibreInv hFc
      (((h.2.1 y.1).1.1 b hbs).mdifferentiableWithinAt (by simp)) ?_
    rw [← hend y hy]
    exact ⟨q₀, Eq.symm hy⟩
  have hpairs : ∀ᶠ z in (𝓝[s] b) ×ˢ (𝓝[s] b), ∀ y ∈ endsAt e (ψ q₀), y ≠ (j, bb) →
      ∀ r ∈ Icc (-R) R, fibreInv ψ (e j z.1).proj + (r * (z.1 - b)) • D =
        fibreInv ψ (e y.1 z.2).proj → z.1 = b ∧ z.2 = b := by
    refine eventually_all.2 fun y => eventually_imp_distrib_left.2 fun hy =>
      eventually_imp_distrib_left.2 fun hne =>
      eventually_displaced_rays_disjoint hside (hder _ hxY) (hder y hy) ?_ hR fun θ hθ r hr h0 => ?_
    · show fibreInv ψ (e j b).proj = fibreInv ψ (e y.1 b).proj
      rw [← hend y hy, show (endFrame e y).proj = ψ q₀ from hy, ← hx]
      rfl
    · have h1 := (hD r hr y hy).2 _ hxY (Ne.symm hne) θ hθ
      rw [update_self, update_of_ne hne] at h1
      exact h1.ne_zero 0 h0
  obtain ⟨V, hV, hVV⟩ := mem_prod_self_iff.1 hpairs
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.1 (((hrange _ hxY).and hind).and hV)
  have hwin : ∀ t ∈ s, |t - b| < η → t ∈ Metric.ball b η ∩ s := fun t ht htb =>
    ⟨by rwa [Metric.mem_ball, Real.dist_eq], ht⟩
  refine ⟨η, hη, fun t ht htb => ?_⟩
  obtain ⟨⟨hU1, hI1⟩, hV1⟩ := hball (hwin t ht htb)
  refine ⟨hU1, hI1, fun t' ht' htb' => ?_⟩
  exact hVV (mk_mem_prod hV1 (hball (hwin t' ht' htb')).2)

end IsSweepWindow

omit [FiniteDimensional ℝ E] in
/-- A framed curve moved by maps which vary smoothly with the time is smooth with continuous
framing. -/
theorem contMDiffOn_moved_curve {Φ : ℝ → S × ℝ → S × ℝ}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun z : ℝ × S × ℝ => Φ z.1 z.2) {F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {s : Set ℝ} (hF : IsFramedCurve F s) {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) :
    ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun t => (tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Φ (r t)) (F t)).proj) s ∧
      ContinuousOn (fun t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Φ (r t)) (F t)) s :=
  ⟨hΦ.comp_contMDiffOn (f := fun t => (r t, (F t).proj)) (hr.contMDiff.contMDiffOn.prodMk hF.1),
    (continuous_tangentMap_family hΦ).comp_continuousOn (f := fun t => (r t, F t))
      (hr.continuous.continuousOn.prodMk hF.2.1)⟩

namespace IsSweepWindow

variable [T2Space S] (hw : IsSweepWindow o A ech ψ χ U K)
include hw

variable {γ : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hγ : IsFramedCurve γ (Icc 0 1))
  (F : Coords) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (k : ℝ)
include hγ hρ

/-- A curve bent in the direction `F`, in coordinates: its framing is kept and its velocity is
changed by a multiple of `F`. -/
theorem fibreCoord_bend {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hU : (γ t).proj ∈ ψ '' U) :
    let g := fun r => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
      (sweepShift ψ χ (fun _ => F) (k * ρ r)) (γ r)
    fibreCoord ψ (g t).proj (g t).2 = fibreCoord ψ (γ t).proj (γ t).2 ∧
      fibreCoord ψ (g t).proj (curveVelocity g (Icc 0 1) t) =
        fibreCoord ψ (γ t).proj (curveVelocity γ (Icc 0 1) t) + (k * deriv ρ t) • F := by
  intro g
  have hF := hw.isWallChart.isFibreChart
  have hnear : ∀ {r : ℝ}, (γ r).proj ∈ ψ '' U →
      (g r).proj = ψ (fibreInv ψ (γ r).proj + (k * ρ r) • F) := fun {r} ⟨q, hq, hqr⟩ => by
    show sweepShift ψ χ (fun _ => F) (k * ρ r) (γ r).proj = _
    rw [← hqr, hF.fibreInv_apply, hw.sweepShift_apply, hw.eq_one q hq, mul_one]
  obtain ⟨q, hq, hqt⟩ := hU
  constructor
  · show fibreCoord ψ (sweepShift ψ χ (fun _ => F) (k * ρ t) (γ t).proj)
      (mfderiv _ _ (sweepShift ψ χ (fun _ => F) (k * ρ t)) (γ t).proj _) = _
    rw [← hqt]
    refine (hw.fibreCoord_tangentMap_sweepShift contDiff_const _ hq _).trans ?_
    rw [fderiv_fun_const]
    simp
  · have hr : (g t).proj ∈ range ψ := ⟨_, (hnear ⟨q, hq, hqt⟩).symm⟩
    have hmd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun r => (g r).proj)
        (Icc 0 1) t :=
      ((contMDiffOn_moved_curve (hw.contMDiff_sweepShift (G := fun _ => F) contDiff_const) hγ
        (r := fun r => k * ρ r) (contDiff_const.mul hρ)).1 t ht).mdifferentiableWithinAt (by simp)
    refine (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ (hasDerivWithinAt_fibreInv hF hmd hr) ?_
    refine HasDerivWithinAt.congr_of_eventuallyEq_of_mem
      ((hasDerivWithinAt_fibreInv hF ((hγ.1 t ht).mdifferentiableWithinAt (by simp))
        ⟨q, hqt⟩).add ((((hρ.differentiable (by simp) t).hasDerivAt.const_mul k).smul_const
          F).hasDerivWithinAt)) ?_ ht
    filter_upwards [(hγ.1.continuousOn t ht).preimage_mem_nhdsWithin
      (hw.isOpen_image.mem_nhds ⟨q, hq, hqt⟩)] with z hz
    rw [hnear hz, hF.fibreInv_apply]
    rfl

/-- A bent curve is framed, if the bent velocities in the window stay independent of the
framing. -/
theorem isFramedCurve_bend {b η : ℝ}
    (hout : ∀ t, η ≤ |t - b| → ρ t = 0)
    (hwin : ∀ t ∈ Icc (0 : ℝ) 1, |t - b| ≤ η → (γ t).proj ∈ ψ '' U ∧ LinearIndependent ℝ
      ![fibreCoord ψ (γ t).proj (curveVelocity γ (Icc 0 1) t) + (k * deriv ρ t) • F,
        fibreCoord ψ (γ t).proj (γ t).2]) :
    IsFramedCurve (fun r => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
      (sweepShift ψ χ (fun _ => F) (k * ρ r)) (γ r)) (Icc 0 1) := by
  have hF := hw.isWallChart.isFibreChart
  obtain ⟨h1, h2⟩ := contMDiffOn_moved_curve
    (hw.contMDiff_sweepShift (G := fun _ => F) contDiff_const) hγ
    (r := fun t => k * ρ t) (contDiff_const.mul hρ)
  refine ⟨h1, h2, fun t ht => ?_⟩
  rcases le_or_gt |t - b| η with htb | htb
  · obtain ⟨hU, hI⟩ := hwin t ht htb
    obtain ⟨e1, e2⟩ := hw.fibreCoord_bend hγ F hρ k ht hU
    obtain ⟨q, hq, hqt⟩ := hU
    refine (linearIndependent_fibreCoord_iff hF (v := curveVelocity _ _ t) ?_).1 ?_
    · refine ⟨q + ((k * ρ t) * χ q) • F, ?_⟩
      show _ = sweepShift ψ χ (fun _ => F) (k * ρ t) (γ t).proj
      rw [← hqt, hw.sweepShift_apply]
    · rw [e1]
      erw [e2]
      exact hI
  · have hg : ∀ r, η ≤ |r - b| → tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
        (sweepShift ψ χ (fun _ => F) (k * ρ r)) (γ r) = γ r := fun r hr => by
      rw [hout r hr, mul_zero, hw.sweepShift_zero, tangentMap_id, id]
    have h3 := curveVelocity_eq_of_eq_outside (g := fun r => tangentMap (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, ℝ)) (sweepShift ψ χ (fun _ => F) (k * ρ r)) (γ r)) (F := γ)
      (s := Icc (0 : ℝ) 1) hg htb
    have h4 : @Eq (E × ℝ) (tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
        (sweepShift ψ χ (fun _ => F) (k * ρ t)) (γ t)).2 (γ t).2 :=
      congrArg (fun z : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (z.2 : E × ℝ)) (hg t htb.le)
    have h5 : LinearIndependent ℝ ![(curveVelocity γ (Icc 0 1) t : E × ℝ), ((γ t).2 : E × ℝ)] :=
      hγ.2.2 t ht
    rw [← h3, ← h4] at h5
    exact h5

end IsSweepWindow

namespace IsSweepWindow

variable [T2Space S]

/-- A vertex has a neighbourhood in the window and in the interior of the compact set which the
pushes put off the wall. -/
theorem exists_nhds_vertex (hw : IsSweepWindow o A ech ψ χ U K) (hT : T.Finite)
    (hgood : IsSweepGood n A ψ χ K T c e) (x : Fin nE × Bool) {q₀ : Coords} (hq₀ : q₀ ∈ U)
    (hx : (endFrame e x).proj = ψ q₀) {η : ℝ} (hη : 0 < η) :
    ∃ N : Set (S × ℝ), IsOpen N ∧ ψ q₀ ∈ N ∧ N ⊆ ψ '' U ∧ N ⊆ interior K ∧
      (∀ a ∈ T, ∀ p ∈ N, (wallPush ψ χ a p).1 ∉ A) ∧ (∀ i t, (c i t).proj ∉ N) ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e j t).proj ∈ N →
        ∃ y ∈ endsAt e (ψ q₀), y.1 = j ∧ |t - endTime x.2| < η := by
  obtain ⟨hp, hK, hpos⟩ := hgood
  obtain ⟨N₀, hN₀, hpN₀, hNc, hNe⟩ := hp.exists_nhds_ends x hη
  refine ⟨N₀ ∩ ψ '' U ∩ interior K ∩ ⋂ a ∈ T, (fun p => (wallPush ψ χ a p).1) ⁻¹' Aᶜ,
    ((hN₀.inter hw.isOpen_image).inter isOpen_interior).inter
      (hT.isOpen_biInter fun a _ => hw.isClosed_wall.isOpen_compl.preimage
        (continuous_fst.comp
          (hw.continuous_wallPush.comp (continuous_const.prodMk continuous_id)))),
    ?_, fun p hp' => hp'.1.1.2, fun p hp' => hp'.1.2,
    fun a ha p hp' => mem_iInter₂.1 hp'.2 a ha, fun i t h => hNc i t h.1.1.1,
    fun j t ht h => ?_⟩
  · rw [← hx]
    exact ⟨⟨⟨hpN₀, q₀, hq₀, hx.symm⟩,
      hK (mem_fst_webFrames_iff.2 (.inr ⟨x.1, endTime x.2, by cases x.2 <;> simp [endTime], rfl⟩))⟩,
      mem_iInter₂.2 fun a ha => (hpos a ha).end_notMem x⟩
  · obtain ⟨y, rfl, hy, hyt⟩ := hNe j t ht h.1.1.1
    exact ⟨y, Eq.trans hy hx, rfl, (hw.eq_of_mem_endsAt hp hx (Eq.trans hy hx)).1 ▸ hyt⟩

/-- **Bending.**  There is a constant `C` such that the velocity of an edge at a vertex in the
window can be changed by `D`, by a step of a sweep which keeps all framed ends and all other
velocities there, if `C ‖D‖` is less than its length and the velocity changed by multiples of `D`
with factors up to `C` keeps general position. -/
theorem exists_pos_forall_sweepStep_bend (hw : IsSweepWindow o A ech ψ χ U K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n nC nE : ℕ)
      (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (T : Set (ℝ × ℝ)), T.Finite →
      IsSweepGood n A ψ χ K T c e → ∀ (x : Fin nE × Bool), ∀ q₀ ∈ U, (endFrame e x).proj = ψ q₀ →
      ∀ D : Coords, C * ‖D‖ < ‖endCoord ψ e x‖ → (∀ r ∈ Icc (-C) C,
        IsVertexConfig (endsAt e (ψ q₀)) (fibreCoord ψ (endFrame e x).proj (endFrame e x).2)
          (update (endCoord ψ e) x (endCoord ψ e x + r • D))) →
      ∃ e', SweepStep n A ψ χ K T (c, e) (c, e') ∧ (∀ y, endFrame e' y = endFrame e y) ∧
        endCoord ψ e' = update (endCoord ψ e) x (endCoord ψ e x + D) := by
  obtain ⟨C₀, hC0, hbend⟩ := exists_bend_function
  refine ⟨max C₀ 1, le_max_right _ _, fun n nC nE c e T hT hgood x q₀ hq₀ hx D hsmall hD => ?_⟩
  set C := max C₀ 1
  have hC : (0 : ℝ) ≤ C := zero_le_one.trans (le_max_right _ _)
  obtain ⟨hp, hK, hpos⟩ := id hgood
  have hFc := hw.isWallChart.isFibreChart
  obtain ⟨η₁, hη₁, htimes⟩ := hw.exists_bend_times hp hx hq₀ hC hsmall hD
  have heq := fun y hy => hw.eq_of_mem_endsAt hp hx (y := y) hy
  obtain ⟨j, bb⟩ := x
  set b := endTime bb
  have hbs : b ∈ Icc (0 : ℝ) 1 := by cases bb <;> simp [b, endTime]
  have hr₀ : (e j b).proj ∈ range ψ := ⟨q₀, hx.symm⟩
  obtain ⟨N, hN, hpN, hNU, hNK, hNT, hNc, hNe⟩ :=
    hw.exists_nhds_vertex hT hgood (j, bb) hq₀ hx hη₁
  have hmove : ∀ᶠ z in 𝓝[Icc 0 1 ×ˢ univ] ((b, 0) : ℝ × ℝ),
      fibreInv ψ (e j z.1).proj + z.2 • D ∈ ψ ⁻¹' N := by
    have hc1 : ContinuousWithinAt (fun t => fibreInv ψ (e j t).proj) (Icc (0 : ℝ) 1) b :=
      (hFc.contMDiffAt_fibreInv hr₀).continuousAt.comp_continuousWithinAt
        (f := fun t => (e j t).proj) ((hp.2.1 j).1.1.continuousOn b hbs)
    have hc : ContinuousWithinAt (fun z : ℝ × ℝ => fibreInv ψ (e j z.1).proj + z.2 • D)
        (Icc 0 1 ×ˢ univ) (b, 0) :=
      (hc1.comp (f := Prod.fst) (x := (b, (0 : ℝ))) continuousWithinAt_fst fun z hz => hz.1).add
        (continuousWithinAt_snd.smul continuousWithinAt_const)
    refine hc.preimage_mem_nhdsWithin ((hN.preimage hFc.contMDiff.continuous).mem_nhds ?_)
    show ψ (fibreInv ψ (e j b).proj + (0 : ℝ) • D) ∈ N
    rwa [zero_smul, add_zero, show (e j b).proj = ψ q₀ from hx, hFc.fibreInv_apply]
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhdsWithin_iff.1 hmove
  obtain ⟨η, hη, hη1, hηh, hηε⟩ : ∃ η > 0, η < η₁ ∧ η < 1 / 2 ∧ η < ε :=
    ⟨min (η₁ / 2) (min (1 / 4) (ε / 2)), by positivity,
      (min_le_left _ _).trans_lt (by linarith),
      (min_le_right _ _).trans (min_le_left _ _) |>.trans_lt (by norm_num),
      (min_le_right _ _).trans (min_le_right _ _) |>.trans_lt (by linarith)⟩
  obtain ⟨ρ, hρ, hρb, hρb', hρout, hρsmall, hρ'⟩ := hbend b η hη
  have hρ'' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, u * deriv ρ t ∈ Icc (-C) C := fun u hu t => by
    rw [mem_Icc, ← abs_le, abs_mul, abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans ((hρ' t).trans (le_max_left _ _))
  have hρlin : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, ∃ r ∈ Icc (-C) C, u * ρ t = r * (t - b) := fun u hu t => by
    refine ⟨u * ρ t / (t - b), ?_, ?_⟩
    · rw [mem_Icc, ← abs_le, abs_div, abs_mul, abs_of_nonneg hu.1]
      refine div_le_of_le_mul₀ (abs_nonneg _) hC
        ((mul_le_of_le_one_left (abs_nonneg _) hu.2).trans ?_)
      have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := ρ) (C := C)
        (fun z _ => hρ.differentiable (by simp) z)
        (fun z _ => (hρ' z).trans (le_max_left _ _)) (mem_univ b) (mem_univ t)
      simpa [hρb, Real.norm_eq_abs] using h
    · rcases eq_or_ne t b with rfl | hne
      · rw [hρb]; ring
      · rw [div_mul_cancel₀ _ (sub_ne_zero.2 hne)]
  -- the bent edges
  set g : ℝ → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) := fun u t =>
    tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (sweepShift ψ χ (fun _ => D) (u * ρ t)) (e j t)
    with hg
  have hfix : ∀ u t, ρ t = 0 → g u t = e j t := fun u t ht => by
    rw [hg]
    dsimp only
    rw [ht, mul_zero, hw.sweepShift_zero, tangentMap_id, id]
  have hout : ∀ u t, η ≤ |t - b| → g u t = e j t := fun u t ht => hfix u t (hρout t ht)
  have hcoord : ∀ u t, (e j t).proj ∈ ψ '' U →
      (g u t).proj = ψ (fibreInv ψ (e j t).proj + (u * ρ t) • D) := fun u t ⟨q, hq, hqt⟩ => by
    rw [hg]
    show sweepShift ψ χ (fun _ => D) (u * ρ t) (e j t).proj = _
    rw [← hqt, hFc.fibreInv_apply, hw.sweepShift_apply, hw.eq_one q hq, mul_one]
  have hinN : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |t - b| ≤ η → (g u t).proj ∈ N := by
    intro u hu t ht htb
    rw [hcoord u t (htimes t ht (htb.trans_lt hη1)).1]
    refine hεN (show ((t, u * ρ t) : ℝ × ℝ) ∈ Metric.ball (b, 0) ε ∩ Icc 0 1 ×ˢ univ from
      ⟨?_, ht, trivial⟩)
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
    refine ⟨htb.trans_lt hηε, lt_of_le_of_lt ?_ hηε⟩
    rw [abs_mul, abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans (hρsmall t)
  have hbb : ∀ u, g u b = e j b := fun u => hfix u b hρb
  have hends := fun u => endFrame_update_edge (e := e) j bb hηh.le (hbb u) (hout u)
  have hframed : ∀ u ∈ Icc (0 : ℝ) 1, IsFramedCurve (g u) (Icc 0 1) := fun u hu =>
    hw.isFramedCurve_bend (hp.2.1 j).1 D hρ u hρout fun t ht htb => by
      obtain ⟨h1, h2, -⟩ := htimes t ht (htb.trans_lt hη1)
      exact ⟨h1, (h2 _ (hρ'' u hu t)).1⟩
  have hcv : ∀ u, endCoord ψ (update e j (g u)) (j, bb) = endCoord ψ e (j, bb) + u • D :=
      fun u => by
    have h1 := (hw.fibreCoord_bend (hp.2.1 j).1 D hρ u hbs
      (htimes b hbs (by simpa using hη₁)).1).2
    rw [hρb', mul_one] at h1
    unfold endCoord endVelocity
    rw [hends u]
    rw [update_self]
    show fibreCoord ψ (e j b).proj (curveVelocity (g u) (Icc 0 1) b) =
      fibreCoord ψ (e j b).proj (curveVelocity (e j) (Icc 0 1) b) + u • D
    rw [← congrArg Bundle.TotalSpace.proj (hbb u)] at h1 ⊢
    exact h1
  have hmono : ∀ u ∈ Icc (0 : ℝ) 1, StrictMonoOn
      (fun t => inner ℝ (endCoord ψ e (j, bb)) (fibreInv ψ (g u t).proj))
      (Icc (0 : ℝ) 1 ∩ Metric.ball b η₁) := by
    intro u hu
    set J := Icc (0 : ℝ) 1 ∩ Metric.ball b η₁
    have hder : ∀ t ∈ J, HasDerivWithinAt
        (fun t => inner ℝ (endCoord ψ e (j, bb)) (fibreInv ψ (g u t).proj))
        (inner ℝ (endCoord ψ e (j, bb)) (fibreCoord ψ (e j t).proj
          (curveVelocity (e j) (Icc 0 1) t) + (u * deriv ρ t) • D)) J t := by
      intro t ht
      obtain ⟨h1, -, -⟩ := htimes t ht.1 (by simpa [Real.dist_eq] using ht.2)
      have hr : (g u t).proj ∈ range ψ := ⟨_, (hcoord u t h1).symm⟩
      have h2 := hasDerivWithinAt_fibreInv hFc
        (((hframed u hu).1 t ht.1).mdifferentiableWithinAt (by simp)) hr
      erw [(hw.fibreCoord_bend (hp.2.1 j).1 D hρ u ht.1 h1).2] at h2
      exact (((innerSL ℝ (endCoord ψ e (j, bb))).hasFDerivAt).comp_hasDerivWithinAt t
        (h2.mono inter_subset_left))
    refine strictMonoOn_of_hasDerivWithinAt_pos ((convex_Icc _ _).inter (convex_ball b η₁))
      (fun t ht => (hder t ht).continuousWithinAt)
      (fun t ht => (hder t (interior_subset ht)).mono interior_subset) fun t ht => ?_
    have ht' := interior_subset ht
    exact ((htimes t ht'.1 (by simpa [Real.dist_eq] using ht'.2)).2.1 _ (hρ'' u hu t)).2
  have hparam : ∀ u ∈ Icc (0 : ℝ) 1, IsWebParam n c (update e j (g u)) := by
    intro u hu
    refine hp.update_edge j bb hηh (hframed u hu) (hbb u) (hout u)
      (fun y hy hyx hyi a r ha heq' => ?_)
      (fun t ht htb => by
        obtain ⟨q', -, hq'⟩ := hNU (hinN u hu t ht htb.le)
        exact hq' ▸ fst_mem_interior hw.isWallChart q')
      (fun i t t' ht' htb heq' => hNc i t (heq' ▸ hinN u hu t' ht' htb.le))
      (fun t ht htb j' hj' t' ht' heq' => ?_) (fun t ht htb t' ht' heq' => ?_)
    · have hyY : y ∈ endsAt e (ψ q₀) := Eq.trans hy hx
      have h1 := hD u ⟨by linarith [hu.1], hu.2.trans (le_max_right _ _)⟩
      refine h1.ne_smul_add (y := (j, bb)) (z := y) hx hyY hyx ha (r := r) ?_
      rw [update_of_ne hyx, update_self]
      have h2 := congrArg (fun z : E × ℝ =>
        fibreCoord (I := I.prod 𝓘(ℝ, ℝ)) ψ (e j b).proj z) heq'
      refine Eq.trans ?_ (h2.trans ?_)
      · unfold endCoord
        rw [show (endFrame e y).proj = (e j b).proj from hy]
      · rw [← hcv u]
        refine ((map_add (mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Coords) (fibreInv ψ) (e j b).proj)
          _ _).trans
          (congrArg₂ _ (map_smul _ _ _) (map_smul _ _ _))).trans ?_
        unfold endCoord
        rw [hends u]
        rfl
    · obtain ⟨y, hy, rfl, hyt⟩ := hNe j' t' ht' (heq' ▸ hinN u hu t ht htb.le)
      obtain ⟨h1, -, h3⟩ := htimes t ht (htb.trans hη1)
      obtain ⟨r, hr, hr'⟩ := hρlin u hu t
      rw [hcoord u t h1, hr'] at heq'
      refine h3 t' ht' hyt y hy (fun k => hj' (congrArg Prod.fst k)) r hr ?_
      rw [← heq', hFc.fibreInv_apply]
    · have hin := hinN u hu t ht htb.le
      have ht'' : |t' - b| < η₁ := by
        rcases le_or_gt η |t' - b| with htb' | htb'
        · rw [heq', hout u t' htb'] at hin
          obtain ⟨y, -, -, hyt⟩ := hNe j t' ht' hin
          exact hyt
        · exact htb'.trans hη1
      exact (hmono u hu).injOn ⟨ht, by simpa [Real.dist_eq] using htb.trans hη1⟩
        ⟨ht', by simpa [Real.dist_eq] using ht''⟩
        (congrArg (fun p => inner ℝ (endCoord ψ e (j, bb)) (fibreInv ψ p)) heq')
  have hfam : ∀ u ∈ Icc (0 : ℝ) 1, IsSweepGood n A ψ χ K T c (update e j (g u)) := fun u hu =>
    IsSweepGood.update_edge ⟨hp, hK, hpos⟩ (hparam u hu) (hends u) fun t ht => by
      rcases le_or_gt |t - b| η with htb | htb
      · exact .inr ⟨hNK (hinN u hu t ht htb), fun a ha => hNT a ha _ (hinN u hu t ht htb)⟩
      · exact .inl (by
          filter_upwards [(isOpen_lt continuous_const
            (continuous_id.sub continuous_const).abs).mem_nhds htb] with z hz
          exact hout u z (le_of_lt hz))
  refine ⟨update e j (g 1), ⟨fun _ => c, fun u => update e j (g u), fun i => ⟨?_, ?_⟩,
    fun j' => ?_, hfam, Prod.ext rfl ?_, rfl⟩, hends 1, funext fun y => ?_⟩
  · exact (contMDiffOn_univ.1 (hp.1 i).1.1).comp contDiff_snd.contMDiff
  · exact (continuousOn_univ.1 (hp.1 i).1.2.1).comp continuous_snd
  · rcases eq_or_ne j' j with rfl | hj
    · simp only [update_self]
      exact contMDiffOn_moved_family (hw.contMDiff_sweepShift (G := fun _ => D) contDiff_const)
        (hp.2.1 j').1 (r := fun p : ℝ × ℝ => p.1 * ρ p.2) (contDiff_fst.mul (hρ.comp contDiff_snd))
    · simp only [update_of_ne hj]
      exact ⟨(hp.2.1 j').1.1.comp contDiff_snd.contMDiff.contMDiffOn fun z hz => hz.2,
        (hp.2.1 j').1.2.1.comp continuous_snd.continuousOn fun z hz => hz.2⟩
  · refine update_eq_self_iff.2 (funext fun t => ?_)
    rw [hg]
    dsimp only
    rw [zero_mul, hw.sweepShift_zero, tangentMap_id, id]
  · rcases eq_or_ne y (j, bb) with rfl | hy
    · rw [update_self, hcv 1, one_smul]
    · obtain ⟨j', b'⟩ := y
      rw [update_of_ne hy]
      unfold endCoord endVelocity
      rw [hends 1]
      rcases eq_or_ne j' j with rfl | hj
      · have hne : η < |endTime b' - b| := by
          have hb' : b' ≠ bb := fun h => hy (by rw [h])
          cases b' <;> cases bb <;> simp [b, endTime] at hb' ⊢ <;> linarith
        rw [update_self]
        exact congrArg (fibreCoord (I := I.prod 𝓘(ℝ, ℝ)) ψ (endFrame e (j', b')).proj)
          (curveVelocity_eq_of_eq_outside (hout 1) hne)
      · rw [update_of_ne hj]

end IsSweepWindow

end Skein.SLnCut
