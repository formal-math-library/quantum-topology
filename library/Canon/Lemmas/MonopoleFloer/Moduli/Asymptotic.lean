/-
Paths on the blow-up that are asymptotic to critical points modulo gauge are trajectories.
-/
import Canon.Lemmas.MonopoleFloer.Limits.ConvergingPaths
import Canon.Lemmas.MonopoleFloer.Push.PairLimits
import Canon.Lemmas.MonopoleFloer.Push.RescaledZeros
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.HalfLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.BoundedFunctional
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.ClosedOrbit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.NearEnergy

/-!
# Paths with limits modulo gauge

Let a path on the blow-up of the space of pairs move against the gradient.  If it is asymptotic to
nondegenerate critical points in the quotient by the gauge group, then its energy is finite and its
rates are bounded.  So it converges itself, with all derivatives, and it is a trajectory.

## Main definition

* `MonopoleFloer.IsAsymptoticTo he u k l γ c`: the path `γ` tends to the class of `c` in the
  quotient by the gauge group.

## Main results

* `MonopoleFloer.tendsto_rate_of_fieldNorm`: **the rate is continuous** in the norm of `L²_2`.
* `MonopoleFloer.isTrajectory_iff_isAsymptoticTo`: **trajectories** are the paths against the
  gradient which are asymptotic to critical points modulo gauge.
-/

open scoped Manifold ContDiff Topology
open Set Filter
open FarTopology.InstantonClosed.Cylinder (exists_norm_le_of_tendsto)
open SeibergWitten (contMDiff_direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

section Definition

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- In the quotient by the gauge group, with the norm `L²_k`, the points `γ t` tend along `l` to the
class of the point `c`. -/
def IsAsymptoticTo (u : (x : Y) → TangentSpace (𝓡 3) x) (k : ℕ) (l : Filter ℝ) (γ : ℝ → BlownUp Y)
    (c : BlownUp Y) : Prop :=
  ∃ g : ℝ → Y → ℂ, (∀ t, g t ∈ gaugeGroup Y) ∧
    Tendsto (fun t => fieldNorm e k (gaugeField he u (g t) ((γ t).form, (γ t).spinor) -
      (c.form, c.spinor))) l (𝓝 0) ∧
    Tendsto (fun t => (γ t).radius) l (𝓝 c.radius)

include he in
/-- Pairs converge with multiples of their spinors, if the numbers do, too. -/
private theorem tendsto_fieldNorm_smul_snd [CompactSpace Y] {α : Type*} {l : Filter α}
    {y : α → Field Y} {x : Field Y} (hy : ∀ n, IsSmoothField (y n)) (hx : IsSmoothField x) {m : ℕ}
    (h : Tendsto (fun n => fieldNorm e m (y n - x)) l (𝓝 0)) {r : α → ℝ} {s : ℝ}
    (hr : Tendsto r l (𝓝 s)) :
    Tendsto (fun n => fieldNorm e m (((y n).1, r n • (y n).2) - (x.1, s • x.2))) l (𝓝 0) :=
  squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => fieldNorm_mk_le he (isSmoothField_sub (hy n)
    hx) (isSmoothField_sub (isSmoothField_smul (hy n) (r n)) (isSmoothField_smul hx s)))
      (by simpa using h.add (tendsto_fieldNorm_smul he hy hx h hr))

end Definition

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {q : Field Y → Field Y}
  (hq : IsTame he u q)
include hu hu0 hq

/-- **The rate is continuous** in the norm of `L²_2`. -/
theorem tendsto_rate_of_fieldNorm {α : Type*} {l : Filter α} {c : α → BlownUp Y} {c₀ : BlownUp Y}
    (hc : ∀ n, IsConfiguration e (c n)) (hc₀ : IsConfiguration e c₀)
    (h : Tendsto (fun n => fieldNorm e 2 (((c n).form, (c n).spinor) - (c₀.form, c₀.spinor))) l
      (𝓝 0))
    (hr : Tendsto (fun n => (c n).radius) l (𝓝 c₀.radius)) :
    Tendsto (fun n => rate he u q (c n)) l (𝓝 (rate he u q c₀)) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator (e := e) hu hu0 hn
  have hj := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨Q, -⟩ := exists_tendsToPerturbation (e := e) hu hu0 ℝ q
  obtain ⟨ι, b, lam, J, N, hJ⟩ := exists_isCoulombFlow hu hu0 (hT := hT) hq Q 1
  obtain ⟨Λ, hΛ, hΛv⟩ := exists_contDiffOn_rate hu hu0 hJ.exists_phase hq Q
  have hs {c : BlownUp Y} (hc : IsConfiguration e.toFun c) : IsSmoothField c.toPair :=
    ⟨hc.1.1, (isSmoothField_smul hc.1 _).2⟩
  have h0 {c : BlownUp Y} (hc : IsConfiguration e.toFun c) : c.toPair.2 ≠ 0 :=
    smul_ne_zero (by linarith [hc.2.1]) (spinor_ne_zero hc)
  have h1 {c : BlownUp Y} (hc : IsConfiguration e.toFun c) :
      Λ 0 0 (hT.embed 2 (pairSection e (hs hc))) = rate e.isFrame u q c := by
    have h1 := hΛv 0 0 (pairSection e (hs hc))
    rw [symm_pairSection, map_zero, add_zero, pairPoint_toPair hc] at h1
    exact h1 (h0 hc)
  have h2 : Tendsto (fun n => hT.embed 2 (pairSection e (hs (hc n)))) l
      (𝓝 (hT.embed 2 (pairSection e (hs hc₀)))) := by
    obtain ⟨C, -, hC⟩ := exists_norm_embed_pairSection_sub_le hj (hs hc₀) 2
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _)
      (fun n => hC _ (hs (hc n))) ?_)
    have h2 := tendsto_fieldNorm_smul_snd e.isFrame (fun n => (hc n).1) hc₀.1 h (hr.const_add 1)
    exact (h2.const_mul C).trans_eq (by rw [mul_zero])
  have h3 : J (hT.embed 2 (pairSection e (hs hc₀))) ≠ 0 := by
    rw [Ne, hJ.apply_embed_eq_zero_iff hu0, symm_pairSection]
    exact h0 hc₀
  have h4 := ((hΛ 0).continuousOn.comp (f := fun x => ((0 : ℝ), x)) (by fun_prop) fun _ hx =>
    ⟨mem_univ _, hx⟩).continuousAt ((isOpen_ne_fun J.continuous continuous_const).mem_nhds h3)
  exact ((h4.tendsto.comp h2).congr fun n => h1 (hc n)).trans_eq (congrArg 𝓝 (h1 hc₀))

variable (hnd : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) {γ : ℝ → BlownUp Y}
  {k : ℕ}

section Ends

variable (hγ : IsTrajectoryOn he u (fun _ => q) univ γ) {c : BlownUp Y} (hc : IsConfiguration e c)
  {l : Filter ℝ} (h : IsAsymptoticTo he u k l γ c)
include hγ hc h

omit [T2Space Y] [ConnectedSpace Y] hq in
/-- Far out the pairs below a path are near the limit, up to gauge. -/
private theorem eventually_isNearPair {r : ℝ} (hr : 0 < r) :
    ∀ᶠ t in l, IsNearPair he u 0 r (γ t).blowDown c.blowDown := by
  obtain ⟨g, hg, h1, h2⟩ := h
  have hn := contMDiff_direction he u hu hu0
  have h3 := tendsto_fieldNorm_smul_snd he (fun t => isSmoothField_gaugeField hn (hg t)
    (hγ.isConfiguration t).1) hc.1 h1 h2
  filter_upwards [h3.eventually_le_const hr] with t ht
  exact ⟨g t, hg t, blowDown_gauge (he := he) (u := u) (g t) (γ t) ▸
    (fieldNorm_mono k.zero_le _).trans ht⟩

include hnd in
/-- **The pairs converge** below a path which is asymptotic to a point modulo gauge. -/
private theorem exists_tendsToField {σ : ℝ} (hσ : σ * σ = 1) (hl : Tendsto (fun t => σ * t) atTop l)
    (hl' : Tendsto (fun t => σ * t) l atTop) :
    ∃ x, TendsToField e l (fun t => (γ t).blowDown) x := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  borelize Y
  let D : SliceDatum :=
    ⟨Y, e.toFun, e.isFrame, u, hu, hu0, q, hq, univ, fun _ _ _ _ => trivial⟩
  have h0 (t : ℝ) : σ * (σ * t) = t := by rw [← mul_assoc, hσ, one_mul]
  have hz : IsFlowOn e.isFrame u (fun _ => q) univ fun t => (γ t).blowDown :=
    ⟨⟨hγ.isSmoothTangentPath.1.1,
      (hγ.isSmoothTangentPath.2.contMDiff.comp contMDiff_fst).smul hγ.isSmoothTangentPath.1.2⟩,
        fun t => hγ.timeDeriv_blowDown hu hu0 (fun _ => hq)⟩
  obtain ⟨r, hr, h1⟩ := D.exists_forall_integral_le_of_isNearPair (x := c.blowDown)
    ⟨hc.1.1, (isSmoothField_smul hc.1 _).2⟩
  obtain ⟨S, hS⟩ := eventually_atTop.1 (hl.eventually (eventually_isNearPair hu hu0 hγ hc h hr))
  obtain ⟨E, hE⟩ := h1 q hq σ S _ hσ (hz.mono (subset_univ _)) fun t ht => by
    simpa only [h0] using hS _ ht
  obtain ⟨_, -, h2⟩ :=
    (isMorse_of_isNondegenerate hu hu0 hq hnd).exists_tendsToField_mul hu hu0 hq
  obtain ⟨x, -, hx, -⟩ := h2 σ _ S E hσ fun a b hab ha hb =>
    ⟨(hz.mono (subset_univ _)).isFlowIn, hE a b hab ha hb⟩
  exact ⟨x, by simpa only [h0] using hx.comp hl'⟩

omit [ConnectedSpace Y] in
/-- The limit of the path is in the class of the point. -/
private theorem isRepresentedBy_of_tendsToPoint [l.NeBot] [l.IsCountablyGenerated]
    {a : CriticalClass he u q} (ha : a.IsRepresentedBy he u q c) {c' : BlownUp Y}
    (hc' : IsConfiguration e c') (h' : TendsToPoint e l γ c') : a.IsRepresentedBy he u q c' := by
  obtain ⟨g, hg, h1, h2⟩ := h
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨s, hs⟩ := exists_seq_tendsto l
  have h3 := (tendsToField_iff he (z := fun t => ((γ t).form, (γ t).spinor))
    (fun t => (hγ.isConfiguration t).1) hc'.1).1 ⟨h'.1, h'.2.2⟩ 0
  have h4 : Tendsto (fun t => fieldNorm e 0 (gaugeField he u (g t) (c'.form, c'.spinor) -
      (c.form, c.spinor))) l (𝓝 0) := by
    refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun t => ?_)
      ((h3.add h1).trans_eq (by rw [add_zero]))
    have hx := (hγ.isConfiguration t).1
    have h5 := gaugeField_add_smul (he := he) (u := u) (g := g t) ((γ t).form, (γ t).spinor)
      ((c'.form, c'.spinor) - ((γ t).form, (γ t).spinor)) 1
    rw [one_smul, one_smul, add_sub_cancel] at h5
    refine (fieldNorm_sub_le he (isSmoothField_gaugeField hn (hg t) hc'.1)
      (isSmoothField_gaugeField hn (hg t) hx) hc.1 0).trans (add_le_add (le_of_eq ?_)
        (fieldNorm_mono k.zero_le _))
    rw [h5, add_sub_cancel_left, fieldNorm_zero_turnField hu0 (hg t),
      fieldNorm_sub_comm he hc'.1 hx]
  obtain ⟨g', hg', h5⟩ := exists_gaugeField_eq_of_tendsto (he := he) hu hu0 hc.1 hc'.1
    (fun n => hg (s n)) (h4.comp hs)
  have h6 : c'.gauge he u g' = c := BlownUp.ext (congrArg Prod.fst h5)
    (tendsto_nhds_unique h'.2.1 h2) (congrArg Prod.snd h5)
  have h7 := ha.gauge hu hu0 hq (inv_mem_gaugeGroup hg')
  rwa [← h6, gauge_inv_gauge hu0 hg' c'] at h7

end Ends

include hnd in
/-- **Trajectories from `a` to `b`** are the paths against the gradient which are asymptotic to
critical points of these classes modulo gauge, if all critical points are nondegenerate. -/
theorem isTrajectory_iff_isAsymptoticTo (hk : 2 ≤ k) {a b : CriticalClass he u q} :
    IsTrajectory he u q a b γ ↔ IsTrajectoryOn he u (fun _ => q) univ γ ∧
      (∃ c, a.IsRepresentedBy he u q c ∧ IsAsymptoticTo he u k atBot γ c) ∧
        ∃ c, b.IsRepresentedBy he u q c ∧ IsAsymptoticTo he u k atTop γ c := by
  have hn := contMDiff_direction he u hu hu0
  constructor
  · intro h
    have h1 {c : BlownUp Y} (hc : IsConfiguration e c) {l : Filter ℝ} (hl : TendsToPoint e l γ c) :
        IsAsymptoticTo he u k l γ c := by
      refine ⟨fun _ _ => 1, fun _ => const_mem_gaugeGroup norm_one, ?_, hl.2.1⟩
      simp only [gaugeField_one]
      exact (tendsToField_iff he (fun t => (h.2.1 t).1) hc.1).1 ⟨hl.1, hl.2.2⟩ k
    obtain ⟨c, hc, h2⟩ := h.2.2.2.1
    obtain ⟨c', hc', h3⟩ := h.2.2.2.2
    exact ⟨⟨h.1, h.2.1, fun t _ => h.2.2.1 t⟩, ⟨c, hc, h1 hc.1.1 h2⟩, c', hc', h1 hc'.1.1 h3⟩
  · rintro ⟨hγ, ⟨c, hc, h1⟩, c', hc', h2⟩
    obtain ⟨x, hx⟩ := exists_tendsToField hu hu0 hq hnd hγ hc.1.1 h1 (σ := -1) (by norm_num)
      (by simpa using tendsto_neg_atTop_atBot) (by simpa using tendsto_neg_atBot_atTop)
    have h0 : Tendsto (fun t : ℝ => 1 * t) atTop atTop := tendsto_id.congr fun t => (one_mul t).symm
    obtain ⟨y, hy⟩ := exists_tendsToField hu hu0 hq hnd hγ hc'.1.1 h2 (one_mul 1) h0 h0
    have h3 {c : BlownUp Y} (hc : IsConfiguration e c) {l : Filter ℝ}
        (h : IsAsymptoticTo he u k l γ c) :
        Tendsto (fun t => rate he u q (γ t)) l (𝓝 (rate he u q c)) := by
      obtain ⟨g, hg, h3, h4⟩ := h
      exact (tendsto_rate_of_fieldNorm hu hu0 hq
        (fun t => (hγ.isConfiguration t).gauge hn (hg t) hu0) hc (squeeze_zero
          (fun _ => Real.sqrt_nonneg _) (fun _ => fieldNorm_mono hk _) h3) h4).congr
            fun t => rate_gauge hu hu0 hq (hg t) (hγ.isConfiguration t).1
    obtain ⟨L, hL⟩ := exists_norm_le_of_tendsto
      (contDiff_rate hu hu0 hq hγ.isSmoothTangentPath).continuous (h3 hc'.1.1 h2) (h3 hc.1.1 h1)
    obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
    obtain ⟨_, _, h⟩ := hγ.exists_isTrajectory hu hu0 hq hnd hx hy hL
    obtain ⟨d, hd, h4⟩ := h.2.2.2.1
    obtain ⟨d', hd', h5⟩ := h.2.2.2.2
    exact ⟨h.1, h.2.1, h.2.2.1,
      ⟨d, isRepresentedBy_of_tendsToPoint hu hu0 hq hγ hc.1.1 h1 hc hd.1.1 h4, h4⟩,
        d', isRepresentedBy_of_tendsToPoint hu hu0 hq hγ hc'.1.1 h2 hc' hd'.1.1 h5, h5⟩

end MonopoleFloer
