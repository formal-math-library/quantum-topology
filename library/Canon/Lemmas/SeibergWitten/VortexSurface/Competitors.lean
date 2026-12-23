/-
The energy and the ends of the competitors of a rigid solution.
-/
import Canon.Lemmas.MonopoleFloer.Stable.LinesBetween
import Canon.Lemmas.SeibergWitten.VortexSurface.LimitEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.NearLineEnergy
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidLabels

/-!
# The competitors of a rigid solution

Let the functional fall no more along a solution on the line than along a rigid solution for the
same moving one-form. Then it has at most the energy of the latter, up to a factor and the flux of
the curvature. If it is a limit of solutions for small changes of the equations, it leads between
the same monopoles, unless it stays near one of them.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.integral_sq_le_of_drop_le`: the energy.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.exists_isMovingLine_of_forall_eq`,
  `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.exists_isMovingLine_of_isNearbySequence`: the
  ends.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.isOnlyIn_of_forall`: the only solution.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- Along a trajectory the functional falls by at most the energy. -/
private theorem functional_sub_le {D : SliceDatum} {z : ℝ → MonopoleFloer.Field D.Slice} {a b : ℝ}
    (hab : a ≤ b)
    (hz : IsFlowOn D.isLocalFrameOn D.field (fun _ => D.perturbation) (Icc a b) z) :
    D.functional (z a) - D.functional (z b) ≤
      ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 := by
  have he := D.isLocalFrameOn
  have hg : IsSmoothMap (gradient he D.field D.perturbation) := isSmoothMap_gradient
    (SeibergWitten.contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero) D.isTame.smooth
  have hv := MonopoleFloer.isSmoothFamily_timeDeriv hz.1 1
  have h1 := (contDiff_fieldInner he (hg.isSmoothFamily hz.1) hv).continuous
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun t _ => D.isGradientOf_functional.hasDerivAt_comp he hg hz.1 t) (h1.intervalIntegrable _ _)
  rw [← neg_sub, ← h2, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_mono_on hab (h1.neg.intervalIntegrable _ _)
    ((continuous_fieldNorm_sq he hv 0).intervalIntegrable _ _) fun t ht => ?_
  have h3 := isSmoothField_slice hv t
  have h4 : gradient he D.field D.perturbation (z t) = 0 - timeDeriv 1 z t := by
    rw [hz.2 t ht, zero_sub, neg_neg]
  refine (neg_le_abs _).trans ((abs_fieldInner_le he
    (isSmoothField_apply hg (isSmoothField_slice hz.1 t)) h3).trans_eq ?_)
  rw [h4, fieldNorm_sub_comm he ⟨contMDiff_const, contMDiff_const⟩ h3, sub_zero, sq]

variable {D : SliceDatum} {w : ℝ → D.Slice → Fin 3 → ℝ} {S : ℝ} {m : ℕ} {b : Fin m → ℝ → ℝ}
  {η : Fin m → D.Slice → Fin 3 → ℝ} {x y : MonopoleFloer.Field D.Slice}
  {z v : ℝ → MonopoleFloer.Field D.Slice}

/-- **The energy of competitors** of a rigid solution, and the functional for them. -/
theorem IsRigidLine.integral_sq_le_of_drop_le (h : D.IsRigidLine w S b η x y z) (hS : 0 ≤ S)
    (hv : IsFlowOn D.isLocalFrameOn D.field (fun t _ => (w t, 0)) univ v)
    {α : ℝ → D.Slice → Fin 3 → ℝ} (hα : IsSmoothFunctionFamily α) (hαS : ∀ t, S ≤ |t| → α t = 0)
    (hw : ∀ t y k, deriv (fun s => w s y k) t = frameCurl D.isLocalFrameOn (fun i y => α t y i) k y)
    {K R : ℝ} (hK : ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 ≤ K)
    (hR : curvatureFlux D.isLocalFrameOn D.field α v -
      curvatureFlux D.isLocalFrameOn D.field α z ≤ R)
    (hd : ∀ T ≥ S, h.drop (v (-T)) (v T) ≤ h.drop x y) :
    (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 v t) ^ 2 ≤ 4 * K + R) ∧
      4 * (h.drop x y - h.drop (v (-S)) (v S)) ≤ 12 * K + R := by
  have he := D.isLocalFrameOn
  have hz := h.isMovingLine.smooth
  have hzs := isSmoothField_slice hz
  have hx := h.isNondegenerate_left.1.smooth
  have hy := h.isNondegenerate_right.1.smooth
  have hz' := MonopoleFloer.isSmoothFamily_timeDeriv hz 1
  have hv' := MonopoleFloer.isSmoothFamily_timeDeriv hv.1 1
  -- the energies
  have h1 {T : ℝ} (hT : 0 ≤ T) :
      ∫ t in -T..T, fieldInner D.frame (timeDeriv 1 z t) (timeDeriv 1 z t) ≤ K := by
    refine le_trans (intervalIntegral.integral_mono_on (by linarith) ((contDiff_fieldInner he hz'
      hz').continuous.intervalIntegrable _ _) ((continuous_fieldNorm_sq he hz'
        0).intervalIntegrable _ _) fun t _ => ?_) (hK (-T) T (by linarith))
    have h1 := isSmoothField_slice hz' t
    exact (le_abs_self _).trans ((abs_fieldInner_le he h1 h1).trans_eq (sq _).symm)
  have h2 {T : ℝ} (hT : 0 ≤ T) : ∫ t in -T..T, fieldNorm D.frame 0 (timeDeriv 1 v t) ^ 2 ≤
      4 * ∫ t in -T..T, fieldInner D.frame (timeDeriv 1 v t) (timeDeriv 1 v t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith)
      ((continuous_fieldNorm_sq he hv' 0).intervalIntegrable _ _)
      (((contDiff_fieldInner he hv' hv').continuous.const_mul 4).intervalIntegrable _ _)
      fun t _ => fieldNorm_zero_sq_le_fieldInner he (isSmoothField_slice hv' t)
  have h3 {T : ℝ} (hT : S ≤ T) := (h.integral_fieldInner_sub hv hα hw hT).trans
    (congrArg _ (congrArg _ (intervalIntegral_sub_starCurvature hα hαS hv.1 hz hT)))
  -- the functional at the ends of the rigid solution
  have h4 : Tendsto (fun T => h.drop (z (-T)) (z T)) atTop (𝓝 (h.drop x y)) :=
    h.tendsto_drop (fun T => ⟨hzs _, hzs _⟩) hx hy
      (fun k => ((tendsToField_iff he hzs hx).1 h.isMovingLine.tendsto_atBot k).comp
        tendsto_neg_atTop_atBot) ((tendsToField_iff he hzs hy).1 h.tendsto_atTop)
  refine ⟨fun a b hab => ?_, ?_⟩
  · have h5 := ((h4.const_sub (h.drop x y)).const_mul 4).const_add (4 * K + R)
    rw [sub_self, mul_zero, add_zero] at h5
    refine ge_of_tendsto h5 ?_
    filter_upwards [eventually_ge_atTop (-a), eventually_ge_atTop b, eventually_ge_atTop S]
      with T ha hb hT
    have h6 := intervalIntegral.integral_mono_interval (μ := volume) (by linarith) hab hb
      (ae_of_all _ fun t => sq_nonneg (fieldNorm D.frame 0 (timeDeriv 1 v t)))
      ((continuous_fieldNorm_sq he hv' 0).intervalIntegrable (-T) T)
    linarith [h1 (hS.trans hT), h2 (hS.trans hT), h3 hT, hd T hT]
  · have h5 : h.drop x y - h.drop (z (-S)) (z S) ≤ 2 * K := by
      refine le_of_tendsto (h4.sub_const _) ((eventually_ge_atTop S).mono fun T hT => ?_)
      have h5 := h.isFlowOn_rest ⟨hz, fun t _ => h.isMovingLine.flow t⟩
      have h6 := (functional_sub_le (D := D.perturb (h.isTame (-S))) (neg_le_neg hT)
        (h5.1.mono fun t ht => ht.2)).trans (hK _ _ (neg_le_neg hT))
      have h7 := (functional_sub_le (D := D.perturb (h.isTame S)) hT
        (h5.2.mono fun t ht => ht.1)).trans (hK _ _ hT)
      simp only [drop]
      linarith
    have h6 := h3 le_rfl
    have h7 := h1 hS
    have h8 := (intervalIntegral.integral_nonneg (μ := volume) (neg_le_self hS)
      fun t _ => sq_nonneg (fieldNorm D.frame 0 (timeDeriv 1 v t))).trans (h2 hS)
    linarith

/-- **The ends of competitors** are those of the rigid solution, up to gauge transformations, if
they have no labels between those of the two ends. -/
theorem IsRigidLine.exists_isMovingLine_of_forall_eq (h : D.IsRigidLine w S b η x y z)
    (hv : IsFlowOn D.isLocalFrameOn D.field (fun t _ => (w t, 0)) univ v) {Λ : Type*} {A : Λ → ℝ}
    {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)}
    (hlab : IsLabelling D.isLocalFrameOn D.field lab)
    (hgl : ∀ g ∈ gaugeGroup D.Slice, ∀ m, ∀ x ∈ lab m, IsSmoothField x → ∀ k l, D.HasDegree x k →
      D.HasDegree (gaugeField D.isLocalFrameOn D.field g x) l →
        gaugeField D.isLocalFrameOn D.field g x ∈ lab ⟨m.label, m.degree + l - k⟩) {E : ℝ}
    (hK : ∀ s ∈ ({-S, S} : Set ℝ), KeepsLabels D.isLocalFrameOn D.field lab
      (fun (_ : Unit) _ => (w s, 0)) (fun _ => 1) 0 0 E)
    (hE : 4 * (h.drop x y - h.drop (v (-S)) (v S)) < E)
    (hvE : ∃ C, ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 v t) ^ 2 ≤ C)
    {l : Fin 2 → GradedLabel A} (hx : x ∈ lab (l 0)) (hy : y ∈ lab (l 1))
    (hux : ∀ m, ∀ x' ∈ lab m, m.label = (l 0).label →
      IsStationary D.isLocalFrameOn D.field (fun _ => (w (-S), 0)) x' →
        ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g x' = x)
    (huy : ∀ m, ∀ y' ∈ lab m, m.label = (l 1).label →
      IsStationary D.isLocalFrameOn D.field (fun _ => (w S, 0)) y' →
        ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g y' = y)
    (hfall : ∀ g ∈ gaugeGroup D.Slice, ∀ m ≤ l 0,
      (∀ᶠ t in atBot, gaugeField D.isLocalFrameOn D.field g (v t) ∈ lab m) →
        ∃ m', (∀ᶠ t in atTop, gaugeField D.isLocalFrameOn D.field g (v t) ∈ lab m') ∧
          (l 1 ≤ m' → m = l 0 ∧ m' = l 1)) {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {Q : TameFamily D.isLocalFrameOn D.field H}
    (hz : ∃ ε θ x' y' z', h.IsNearbySequence Q ε θ x' y' z' ∧ ∃ g : ℕ → D.Slice → ℂ,
      (∀ n, g n ∈ gaugeGroup D.Slice) ∧ TendsToPath D.frame univ
        (fun n t => gaugeField D.isLocalFrameOn D.field (g n) (z' n t)) v) :
    ∃ γ ∈ gaugeGroup D.Slice, let v' t := gaugeField D.isLocalFrameOn D.field γ (v t)
      (∀ᶠ t in atBot, v' t ∈ lab (l 0)) ∧ (∀ᶠ t in atTop, v' t ∈ lab (l 1)) ∧
        ∃ x' y', IsMovingLine D.isLocalFrameOn D.field w x' y' v' ∧
          (∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g x' = x) ∧
            ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g y' = y := by
  have he := D.isLocalFrameOn
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := SeibergWitten.contMDiff_direction he D.field hu hu0
  obtain ⟨ε, θ, x₁, y₁, z₁, hz, g, hg, hzv⟩ := hz
  obtain ⟨γ, hγ, ⟨m, hm, hmv⟩, hl1⟩ := h.exists_gaugeField_mem hgl hz hlab hg hv hzv hE hK hx hy
  obtain ⟨m', hmv', hmm⟩ := hfall γ hγ m hm hmv
  obtain ⟨rfl, rfl⟩ := hmm (hl1 m' hmv')
  have hv' := hv.gaugeField hu hu0 hγ fun t _ x hx =>
    apply_gaugeField_of_isTame (h.isTame t) hu0 hn hγ hx
  have hnd {s : ℝ} {p q : MonopoleFloer.Field D.Slice}
      (hq : (D.perturb (h.isTame s)).IsNondegenerate q)
      (hpq : ∃ g ∈ gaugeGroup D.Slice, gaugeField he D.field g p = q) :
      (D.perturb (h.isTame s)).IsNondegenerate p := by
    obtain ⟨g, hg, rfl⟩ := hpq
    have h1 := hq.gaugeField (inv_mem_gaugeGroup hg)
    rwa [gaugeField_inv_gaugeField hu0 hg] at h1
  obtain ⟨x', hx', y', hy', hxn, hyn, h1, -⟩ := h.exists_isMovingLine_of_label hv' hlab
    (fun g hg m x hx hxs => by
      obtain ⟨k, hk⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := D) hxs)
      obtain ⟨k', hk'⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := D)
        (isSmoothField_gaugeField (he := he) hn hg hxs))
      exact ⟨⟨m.label, m.degree + k' - k⟩, rfl, hgl g hg m x hx hxs k k' hk hk'⟩) hK
    (hvE.imp fun C hC a b hab => by
      simpa only [timeDeriv_gaugeField he _ hv.1, fieldNorm_zero_turnField hu0 hγ] using hC a b hab)
    (fun m p hp => ⟨fun hm hps => hnd h.isNondegenerate_left (hux m p hp hm hps),
      fun hm hps => hnd h.isNondegenerate_right (huy m p hp hm hps)⟩) hmv hmv'
  exact ⟨γ, hγ, hmv, hmv', x', y', h1, hux _ x' hx' rfl hxn.1.toIsStationary,
    huy _ y' hy' rfl hyn.1.toIsStationary⟩

/-- **The ends of competitors** are those of the rigid solution, up to gauge transformations, if the
labels fall along them. Here the degree falls by one along the rigid solution. -/
theorem IsRigidLine.exists_isMovingLine_of_isNearbySequence (h : D.IsRigidLine w S b η x y z)
    (hv : IsFlowOn D.isLocalFrameOn D.field (fun t _ => (w t, 0)) univ v) {Λ : Type*} {A : Λ → ℝ}
    {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)}
    (hlab : IsLabelling D.isLocalFrameOn D.field lab)
    (hgl : ∀ g ∈ gaugeGroup D.Slice, ∀ m, ∀ x ∈ lab m, IsSmoothField x → ∀ k l, D.HasDegree x k →
      D.HasDegree (gaugeField D.isLocalFrameOn D.field g x) l →
        gaugeField D.isLocalFrameOn D.field g x ∈ lab ⟨m.label, m.degree + l - k⟩) {E : ℝ}
    (hK : ∀ s ∈ ({-S, S} : Set ℝ), KeepsLabels D.isLocalFrameOn D.field lab
      (fun (_ : Unit) _ => (w s, 0)) (fun _ => 1) 0 0 E)
    (hE : 4 * (h.drop x y - h.drop (v (-S)) (v S)) < E)
    (hvE : ∃ C, ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 v t) ^ 2 ≤ C)
    {l : Fin 2 → GradedLabel A} (hl : (l 0).degree = (l 1).degree + 1) (hx : x ∈ lab (l 0))
    (hy : y ∈ lab (l 1)) (hux : ∀ m, ∀ x' ∈ lab m, m.label = (l 0).label →
      IsStationary D.isLocalFrameOn D.field (fun _ => (w (-S), 0)) x' →
        ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g x' = x)
    (huy : ∀ m, ∀ y' ∈ lab m, m.label = (l 1).label →
      IsStationary D.isLocalFrameOn D.field (fun _ => (w S, 0)) y' →
        ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g y' = y)
    (hfall : ∀ g ∈ gaugeGroup D.Slice, ∀ m,
      (∀ᶠ t in atBot, gaugeField D.isLocalFrameOn D.field g (v t) ∈ lab m) →
        ∃ m' ≤ m, (∀ᶠ t in atTop, gaugeField D.isLocalFrameOn D.field g (v t) ∈ lab m') ∧
          (m = l 0 ∨ m = l 1 → m' ≠ m)) {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {Q : TameFamily D.isLocalFrameOn D.field H}
    (hz : ∃ ε θ x' y' z', h.IsNearbySequence Q ε θ x' y' z' ∧ ∃ g : ℕ → D.Slice → ℂ,
      (∀ n, g n ∈ gaugeGroup D.Slice) ∧ TendsToPath D.frame univ
        (fun n t => gaugeField D.isLocalFrameOn D.field (g n) (z' n t)) v) :
    ∃ γ ∈ gaugeGroup D.Slice, let v' t := gaugeField D.isLocalFrameOn D.field γ (v t)
      (∀ᶠ t in atBot, v' t ∈ lab (l 0)) ∧ (∀ᶠ t in atTop, v' t ∈ lab (l 1)) ∧
        ∃ x' y', IsMovingLine D.isLocalFrameOn D.field w x' y' v' ∧
          (∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g x' = x) ∧
            ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g y' = y := by
  have hdeg {k k' : GradedLabel A} (h : k ≤ k') : k = k' ∨ k.degree < k'.degree :=
    h.imp_right And.right
  refine h.exists_isMovingLine_of_forall_eq hv hlab hgl hK hE hvE hx hy hux huy
    (fun g hg m hm hmv => ?_) hz
  obtain ⟨m', hm', hmv', hne⟩ := hfall g hg m hmv
  refine ⟨m', hmv', fun hl1 => ?_⟩
  rcases hdeg hl1 with rfl | h1
  · rcases hdeg hm with rfl | h2
    · exact ⟨rfl, rfl⟩
    · rcases hdeg hm' with h3 | h3
      · exact (hne (.inr h3.symm) h3).elim
      · omega
  · rcases hdeg hm with rfl | h2
    · rcases hdeg hm' with h3 | h3
      · exact (hne (.inl rfl) h3).elim
      · omega
    · rcases hdeg hm' with rfl | h3 <;> omega

/-- **The only solution in a region.** Let a rigid solution lead between monopoles with the same
label. If the energy in the region is bounded, the labels fall along all solutions, and all
solutions between these monopoles are gauge transforms of it, it is the only one. -/
theorem IsRigidLine.isOnlyIn_of_forall {b : Fin 0 → ℝ → ℝ} {η : Fin 0 → D.Slice → Fin 3 → ℝ}
    (h : D.IsRigidLine w S b η x y z) {Λ : Type*} {A : Λ → ℝ}
    {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)}
    (hlab : IsLabelling D.isLocalFrameOn D.field lab)
    (hgl : ∀ g ∈ gaugeGroup D.Slice, ∀ m, ∀ x ∈ lab m, IsSmoothField x → ∀ k l, D.HasDegree x k →
      D.HasDegree (gaugeField D.isLocalFrameOn D.field g x) l →
        gaugeField D.isLocalFrameOn D.field g x ∈ lab ⟨m.label, m.degree + l - k⟩) {E : ℝ}
    (hK : ∀ s ∈ ({-S, S} : Set ℝ), KeepsLabels D.isLocalFrameOn D.field lab
      (fun (_ : Unit) _ => (w s, 0)) (fun _ => 1) 0 0 E) {l : GradedLabel A} (hx : x ∈ lab l)
    (hy : y ∈ lab l) (hux : ∀ m, ∀ x' ∈ lab m, m.label = l.label →
      IsStationary D.isLocalFrameOn D.field (fun _ => (w (-S), 0)) x' →
        ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g x' = x)
    (huy : ∀ m, ∀ y' ∈ lab m, m.label = l.label →
      IsStationary D.isLocalFrameOn D.field (fun _ => (w S, 0)) y' →
        ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g y' = y)
    {B : (ℝ → MonopoleFloer.Field D.Slice) → ℝ}
    (hE : ∀ v, IsFlowOn D.isLocalFrameOn D.field (fun t _ => (w t, 0)) univ v → B v ≤ 0 →
      (∀ T ≥ S, h.drop (v (-T)) (v T) ≤ h.drop x y) →
        4 * (h.drop x y - h.drop (v (-S)) (v S)) < E ∧
          ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 v t) ^ 2 ≤ E)
    (hfall : ∀ v, IsFlowOn D.isLocalFrameOn D.field (fun t _ => (w t, 0)) univ v →
      (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 v t) ^ 2 ≤ E) → ∀ m,
        (∀ᶠ t in atBot, v t ∈ lab m) → ∃ m' ≤ m, ∀ᶠ t in atTop, v t ∈ lab m')
    (honly : ∀ x' y' v, IsMovingLine D.isLocalFrameOn D.field w x' y' v →
      (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 v t) ^ 2 ≤ E) →
      (∀ᶠ t in atBot, v t ∈ lab l) → (∀ᶠ t in atTop, v t ∈ lab l) →
      (∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g x' = x) →
        (∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g y' = y) →
          ∃ g ∈ gaugeGroup D.Slice, ∀ t, gaugeField D.isLocalFrameOn D.field g (v t) = z t)
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Q : TameFamily D.isLocalFrameOn D.field H) : h.IsOnlyIn Q B := by
  intro v hv _ hB hd hz
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field hu hu0
  obtain ⟨hE1, hE2⟩ := hE v hv hB hd
  have hE3 (g : D.Slice → ℂ) (hg : g ∈ gaugeGroup D.Slice) (a b : ℝ) (hab : a ≤ b) :
      ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1
        (fun t => gaugeField D.isLocalFrameOn D.field g (v t)) t) ^ 2 ≤ E := by
    simpa only [timeDeriv_gaugeField D.isLocalFrameOn _ hv.1, fieldNorm_zero_turnField hu0 hg]
      using hE2 a b hab
  obtain ⟨γ, hγ, h1, h2, x', y', h3, h4, h5⟩ := h.exists_isMovingLine_of_forall_eq hv hlab hgl hK
    hE1 ⟨E, hE2⟩ (l := fun _ => l) hx hy hux huy (fun g hg m hm hmv => by
      obtain ⟨m', hm', h1⟩ := hfall _ (hv.gaugeField hu hu0 hg fun t _ x hx =>
        apply_gaugeField_of_isTame (h.isTame t) hu0 hn hg hx) (hE3 g hg) m hmv
      exact ⟨m', h1, fun h2 => ⟨hm.antisymm (h2.trans hm'), (hm'.trans hm).antisymm h2⟩⟩) hz
  obtain ⟨g, hg, h6⟩ := honly x' y' _ h3 (hE3 γ hγ) h1 h2 h4 h5
  refine ⟨_, mul_mem_gaugeGroup hγ hg, fun t => ?_⟩
  rw [← h6 t, gaugeField_gaugeField hu0 hg hγ]

end FurtherProofs.MonopoleKnot.SliceDatum
