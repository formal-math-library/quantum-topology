/-
The labels of limits of solutions near a rigid one.
-/
import Canon.Lemmas.MonopoleFloer.Lines.GradedLabels
import Canon.Lemmas.MonopoleFloer.Lines.LabelLimits
import Canon.Lemmas.MonopoleFloer.Lines.LimitLabels
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallLimits

/-!
# Labels of limits near a rigid solution

Solutions for small changes of a moving one-form lead from monopoles near the left end of a rigid
solution to monopoles near its right end.  Up to gauge transformations, the labels of their limits
lie between those of the two ends.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.exists_gaugeField_mem`
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- One gauge transformation carries one transform of a pair to another one. -/
private theorem exists_gaugeField_gaugeField_eq {D : SliceDatum} {g g' : D.Slice → ℂ}
    (hg : g ∈ gaugeGroup D.Slice) (hg' : g' ∈ gaugeGroup D.Slice) :
    ∃ γ ∈ gaugeGroup D.Slice, ∀ x, gaugeField D.isLocalFrameOn D.field γ
      (gaugeField D.isLocalFrameOn D.field g x) = gaugeField D.isLocalFrameOn D.field g' x := by
  have h1 := mul_mem_gaugeGroup (inv_mem_gaugeGroup hg) hg'
  refine ⟨_, h1, fun x => ?_⟩
  rw [gaugeField_gaugeField D.field_ne_zero h1 hg]
  simp only [mul_inv_cancel_left₀ (norm_ne_zero_iff.1 ((hg.2 _).trans_ne one_ne_zero))]

/-- The energy of a trajectory with a limit at its start. -/
private theorem integral_le_of_tendsToField_atBot {D : SliceDatum}
    {z : ℝ → MonopoleFloer.Field D.Slice} {x : MonopoleFloer.Field D.Slice} {T : ℝ}
    (hz : IsFlowOn D.isLocalFrameOn D.field (fun _ => D.perturbation) (Iic T) z)
    (hx : IsSmoothField x) (hzx : TendsToField D.frame atBot z x) {a b : ℝ} (hab : a ≤ b)
    (hb : b ≤ T) : ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 ≤
      4 * (D.functional x - D.functional (z T)) := by
  have hs := isSmoothField_slice hz.1
  refine ge_of_tendsto (((D.tendsto_functional hs hx ((tendsToField_iff D.isLocalFrameOn hs hx).1
    hzx)).sub_const _).const_mul 4) ((eventually_le_atBot a).mono fun t ht => ?_)
  exact (intervalIntegral.integral_mono_interval ht hab hb (ae_of_all _ fun _ => sq_nonneg _)
    ((continuous_fieldNorm_sq D.isLocalFrameOn (MonopoleFloer.isSmoothFamily_timeDeriv hz.1 1)
      0).intervalIntegrable _ _)).trans
    (integral_fieldNorm_sq_le (by linarith) (hz.mono fun s hs => hs.2))

/-- The energy of a trajectory with a limit at its end. -/
private theorem integral_le_of_tendsToField_atTop {D : SliceDatum}
    {z : ℝ → MonopoleFloer.Field D.Slice} {x : MonopoleFloer.Field D.Slice} {T : ℝ}
    (hz : IsFlowOn D.isLocalFrameOn D.field (fun _ => D.perturbation) (Ici T) z)
    (hx : IsSmoothField x) (hzx : TendsToField D.frame atTop z x) {a b : ℝ} (hab : a ≤ b)
    (ha : T ≤ a) : ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 ≤
      4 * (D.functional (z T) - D.functional x) := by
  have hs := isSmoothField_slice hz.1
  refine ge_of_tendsto (((D.tendsto_functional hs hx ((tendsToField_iff D.isLocalFrameOn hs hx).1
    hzx)).const_sub _).const_mul 4) ((eventually_ge_atTop b).mono fun t ht => ?_)
  exact (intervalIntegral.integral_mono_interval ha hab ht (ae_of_all _ fun _ => sq_nonneg _)
    ((continuous_fieldNorm_sq D.isLocalFrameOn (MonopoleFloer.isSmoothFamily_timeDeriv hz.1 1)
      0).intervalIntegrable _ _)).trans
    (integral_fieldNorm_sq_le (by linarith) (hz.mono fun s hs => hs.1))

variable {D : SliceDatum} {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)}
  (hgl : ∀ g ∈ gaugeGroup D.Slice, ∀ m, ∀ x ∈ lab m, IsSmoothField x → ∀ k l, D.HasDegree x k →
    D.HasDegree (gaugeField D.isLocalFrameOn D.field g x) l →
      gaugeField D.isLocalFrameOn D.field g x ∈ lab ⟨m.label, m.degree + l - k⟩)

include hgl in
/-- Gauge transformations that change the functional by little keep the labels. -/
private theorem gaugeField_mem_of_abs_lt {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice)
    {x₀ : MonopoleFloer.Field D.Slice} (hx₀ : IsSmoothField x₀)
    (h : |D.functional (gaugeField D.isLocalFrameOn D.field g x₀) - D.functional x₀| < 1)
    {m : GradedLabel A} {x : MonopoleFloer.Field D.Slice} (hx : x ∈ lab m)
    (hxs : IsSmoothField x) : gaugeField D.isLocalFrameOn D.field g x ∈ lab m := by
  obtain ⟨k, hk⟩ := exists_hasFlow (zeroPart_mem_symmOps hxs)
  obtain ⟨l, hl, h1⟩ := HasDegree.gaugeField hk hxs hg
  have h2 : D.functional (gaugeField D.isLocalFrameOn D.field g x₀) - D.functional x₀ =
      2 * Real.pi ^ 2 * ((l - k : ℤ) : ℝ) * -1 := by
    have h2 := functional_gaugeField_sub hxs hx₀ hg
    simp only [value] at h1
    push_cast
    linarith
  have h3 : l = k := by
    rw [h2, abs_mul, abs_mul, abs_of_pos (by positivity), abs_neg, abs_one, mul_one,
      ← Int.cast_abs] at h
    refine sub_eq_zero.1 (Int.abs_lt_one_iff.1 ?_)
    have h4 : ((|l - k| : ℤ) : ℝ) < 1 := by
      nlinarith [Real.pi_gt_three, Int.cast_nonneg (R := ℝ) (abs_nonneg (l - k))]
    exact_mod_cast h4
  simpa [h3] using hgl g hg m x hx hxs k l hk hl

variable {w : ℝ → D.Slice → Fin 3 → ℝ} {S : ℝ} {c : ℕ} {b : Fin c → ℝ → ℝ}
  {η : Fin c → D.Slice → Fin 3 → ℝ} {x y : MonopoleFloer.Field D.Slice}
  {z v : ℝ → MonopoleFloer.Field D.Slice} {H : Type}
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {Q : TameFamily D.isLocalFrameOn D.field H} (h : D.IsRigidLine w S b η x y z) {ε : ℕ → H × H}
  {θ : ℕ → ℝ → D.Slice → Fin 3 → ℝ} {x' y' : ℕ → MonopoleFloer.Field D.Slice}
  {z' : ℕ → ℝ → MonopoleFloer.Field D.Slice} (hz : h.IsNearbySequence Q ε θ x' y' z')
  (hlab : IsLabelling D.isLocalFrameOn D.field lab)
include hz

include hgl hlab in
/-- The solutions have the labels of the ends, up to one gauge transformation each. -/
private theorem IsRigidLine.eventually_exists_gaugeField_mem {l m : GradedLabel A} (hx : x ∈ lab l)
    (hy : y ∈ lab m) : ∀ᶠ n in atTop, ∃ f ∈ gaugeGroup D.Slice,
      (∀ᶠ t in atBot, gaugeField D.isLocalFrameOn D.field f (z' n t) ∈ lab l) ∧
        ∀ᶠ t in atTop, gaugeField D.isLocalFrameOn D.field f (z' n t) ∈ lab m := by
  have he := D.isLocalFrameOn
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := SeibergWitten.contMDiff_direction he D.field hu hu0
  have hxs := h.isNondegenerate_left.1.smooth
  have hys := h.isNondegenerate_right.1.smooth
  by_contra H
  -- the ends converge for a subsequence
  obtain ⟨φ, hφ, hφr⟩ := extraction_of_frequently_atTop (not_eventually.1 H)
  have hz₁ := hz.comp hφ.tendsto_atTop
  obtain ⟨ψ, hψ, f, hf, hfx⟩ := (isTameFamily_change (D := D.perturb (h.isTame (-S))) (Q := Q)
    hz₁.tendsto_term.fst_nhds).exists_subseq_of_isNearPair hu hu0 (h.isTame (-S))
    (fun x hx => tendsto_perturbation_change hz₁.tendsto_term.fst_nhds hx)
    (fun n => (hz₁.isStationary n).1) hxs fun r hr => (hz₁.isNearPair r hr).mono fun _ => And.left
  have hz₂ := hz₁.comp hψ.tendsto_atTop
  obtain ⟨χ, hχ, f', hf', hfy⟩ := (isTameFamily_change (D := D.perturb (h.isTame S)) (Q := Q)
    hz₂.tendsto_term.snd_nhds).exists_subseq_of_isNearPair hu hu0 (h.isTame S)
    (fun x hx => tendsto_perturbation_change hz₂.tendsto_term.snd_nhds hx)
    (fun n => (hz₂.isStationary n).2) hys fun r hr => (hz₂.isNearPair r hr).mono fun _ => And.right
  have hz₃ := hz₂.comp hχ.tendsto_atTop
  have hxs' (n : ℕ) := (hz₃.isStationary n).1.smooth
  have hys' (n : ℕ) := (hz₃.isStationary n).2.smooth
  have hzs (n : ℕ) := (hz₃.isPerturbedLine n).smooth
  have hfs (n : ℕ) := isSmoothField_gaugeField (he := he) hn (hf (χ n)) (hxs' n)
  have hfs' (n : ℕ) := isSmoothField_gaugeField (he := he) hn (hf' n) (hys' n)
  have hmem {l : GradedLabel A} {x₀ : MonopoleFloer.Field D.Slice} (hl : x₀ ∈ lab l)
      (hx₀ : IsSmoothField x₀) {y : ℕ → MonopoleFloer.Field D.Slice} (hy : ∀ n, IsSmoothField (y n))
      (hyx : ∀ k, Tendsto (fun n => fieldNorm D.frame k (y n - x₀)) atTop (𝓝 0)) :
      ∀ᶠ n in atTop, y n ∈ lab l := by
    obtain ⟨k, r, hr, hk⟩ := hlab.exists_forall_mem hl hx₀
    exact ((hyx k).eventually_lt_const hr).mono fun n hn => hk _ (hy n) hn
  have h1 := h.tendsto_drop (fun n => ⟨hfs n, hfs' n⟩) hxs hys
    (fun k => (hfx k).comp hχ.tendsto_atTop) hfy
  have h2 := h1.sub hz₃.tendsto_drop
  rw [sub_self] at h2
  obtain ⟨n, h3, h4, h5⟩ := ((hmem hx hxs hfs fun k => (hfx k).comp hχ.tendsto_atTop).and
    ((hmem hy hys hfs' hfy).and (h2.abs.eventually_lt_const (by simp : |(0 : ℝ)| < 1)))).exists
  have h6 {F : Filter ℝ} {l : GradedLabel A} {x₀ : MonopoleFloer.Field D.Slice}
      (hx₀ : IsSmoothField x₀) (hl : gaugeField he D.field (f (χ n)) x₀ ∈ lab l)
      (hF : TendsToField D.frame F (z' (φ (ψ (χ n)))) x₀) :
      ∀ᶠ t in F, gaugeField he D.field (f (χ n)) (z' (φ (ψ (χ n))) t) ∈ lab l :=
    hlab.eventually_mem (isSmoothFamily_gaugeField he hu hu0 (hzs n) (G := fun _ => f (χ n))
      ((hf (χ n)).1.comp contMDiff_snd) fun _ => (hf (χ n)).2)
      (isSmoothField_gaugeField hn (hf (χ n)) hx₀)
      (hF.gaugeField hn (hf (χ n)) (isSmoothField_slice (hzs n)) hx₀) hl
  refine hφr (ψ (χ n)) ⟨f (χ n), hf _, h6 (hxs' n) h3 (hz₃.isPerturbedLine n).tendsto_atBot,
    h6 (hys' n) ?_ (hz₃.tendsToField n)⟩
  -- the same gauge transformation serves for both ends
  obtain ⟨γ, hγ, hγf⟩ := exists_gaugeField_gaugeField_eq (D := D) (hf' n) (hf (χ n))
  rw [← hγf]
  refine gaugeField_mem_of_abs_lt hgl hγ (hfs' n) ?_ h4 (hfs' n)
  have h7 := functional_perturb_gaugeField_sub (h.isTame S) (hfs' n) (hfs' n) hγ
  rw [← h7, hγf]
  have h8 := h.drop_gaugeField (hf (χ n)) (hxs' n) (hys' n)
  simp only [drop] at h5 h8
  refine lt_of_eq_of_lt (congrArg abs ?_) h5
  linarith

section Limit

variable {g : ℕ → D.Slice → ℂ} (hg : ∀ n, g n ∈ gaugeGroup D.Slice)
  (hv : IsFlowOn D.isLocalFrameOn D.field (fun t _ => (w t, 0)) univ v)
  (hzv : TendsToPath D.frame univ (fun n t => gaugeField D.isLocalFrameOn D.field (g n) (z' n t)) v)
  {E : ℝ} (hE : 4 * (h.drop x y - h.drop (v (-S)) (v S)) < E)
include hg hv hzv hE

/-- The energies of the solutions before and after the one-form moves. -/
private theorem IsRigidLine.eventually_integral_le : ∀ᶠ n in atTop,
    (∀ a b, a ≤ b → b ≤ -(S + 1) →
      ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 (z' n) t) ^ 2 ≤ E) ∧
    ∀ a b, a ≤ b → S + 1 ≤ a →
      ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 (z' n) t) ^ 2 ≤ E := by
  have he := D.isLocalFrameOn
  have hn := SeibergWitten.contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero
  have hε := hz.tendsto_term
  have hθS := hz.form_eq_zero
  have hxs (n : ℕ) := (hz.isStationary n).1.smooth
  have hys (n : ℕ) := (hz.isStationary n).2.smooth
  have hzl (n : ℕ) := And.intro (hz.isPerturbedLine n) (hz.tendsToField n)
  have hzs (n : ℕ) := isSmoothField_slice (hzl n).1.smooth
  have hgs (n : ℕ) (t : ℝ) := isSmoothField_gaugeField (he := he) hn (hg n) (hzs n t)
  have hvs := isSmoothField_slice hv.1
  obtain ⟨δ, hδ, hδE⟩ : ∃ δ > 0, 4 * (h.drop x y - h.drop (v (-S)) (v S)) + 16 * δ = E :=
    ⟨(E - 4 * (h.drop x y - h.drop (v (-S)) (v S))) / 16, by linarith, by ring⟩
  have h1 (t : ℝ) := eventually_exists_fieldNorm_le hzl hg hv hzv t
  have h2 : h.drop (v (-S)) (v S) ≤ h.drop (v (-(S + 1))) (v (S + 1)) := by
    refine sub_le_sub ?_ ?_
    · exact functional_le_of_isFlowOn (D := D.perturb (h.isTame (-S))) (by linarith)
        ((h.isFlowOn_rest hv).1.mono fun t ht => ht.2)
    · exact functional_le_of_isFlowOn (D := D.perturb (h.isTame S)) (by linarith)
        ((h.isFlowOn_rest hv).2.mono fun t ht => ht.1)
  have h3 := hz.tendsto_drop.sub (h.tendsto_drop (fun n => ⟨hgs n (-(S + 1)), hgs n (S + 1)⟩)
    (hvs _) (hvs _) (tendsto_fieldNorm_slice hzl hg hv hzv _)
      (tendsto_fieldNorm_slice hzl hg hv hzv _))
  filter_upwards [h3.eventually_le_const
      ((sub_le_sub_left h2 _).trans_lt (lt_add_of_pos_right _ hδ)),
    h.eventually_functional_le hε hθS (fun n => ⟨hxs n, hys n⟩) hz.isNearPair hzl hg hv hzv
      le_rfl hδ,
    eventually_abs_functional_sub_le (D := D.perturb (h.isTame (-S))) (Q := Q) hε.fst_nhds
      h.isNondegenerate_left.1.smooth hxs (fun n => hzs n (-(S + 1)))
      ((hz.isNearPair 1 one_pos).mono fun _ => And.left) (h1 _) hδ,
    eventually_abs_functional_sub_le (D := D.perturb (h.isTame S)) (Q := Q) hε.snd_nhds
      h.isNondegenerate_right.1.smooth hys (fun n => hzs n (S + 1))
      ((hz.isNearPair 1 one_pos).mono fun _ => And.right) (h1 _) hδ] with n h3 h4 h5 h6
  rw [h.drop_gaugeField (hg n) (hzs n _) (hzs n _), drop, drop] at h3
  have h7 := h.isFlowOn_ends hθS hzl n
  refine ⟨fun a b hab hb => (integral_le_of_tendsToField_atBot
      (D := (D.perturb (h.isTame (-S))).change Q (ε n).1) (T := -(S + 1))
      (h7.1.mono fun t ht => show S + 1 ≤ -1 * t by linarith [mem_Iic.1 ht]) (hxs n)
      (hzl n).1.tendsto_atBot hab hb).trans ?_,
    fun a b hab ha => (integral_le_of_tendsToField_atTop
      (D := (D.perturb (h.isTame S)).change Q (ε n).2) (T := S + 1)
      (h7.2.mono fun t ht => show S + 1 ≤ 1 * t by linarith [mem_Ici.1 ht]) (hys n)
      (hzl n).2 hab ha).trans ?_⟩
  · linarith [(abs_le.1 h5).1, h4.2]
  · linarith [(abs_le.1 h6).2, h4.1]

include hgl hlab in
/-- **The labels of limits** of solutions for small changes lie between those of the ends of the
rigid solution. -/
theorem IsRigidLine.exists_gaugeField_mem (hK : ∀ s ∈ ({-S, S} : Set ℝ),
      KeepsLabels D.isLocalFrameOn D.field lab (fun (_ : Unit) _ => (w s, 0)) (fun _ => 1) 0 0 E)
    {l m : GradedLabel A} (hx : x ∈ lab l) (hy : y ∈ lab m) : ∃ k ∈ gaugeGroup D.Slice,
      (∃ l' ≤ l, ∀ᶠ t in atBot, gaugeField D.isLocalFrameOn D.field k (v t) ∈ lab l') ∧
        ∀ m', (∀ᶠ t in atTop, gaugeField D.isLocalFrameOn D.field k (v t) ∈ lab m') → m ≤ m' := by
  have he := D.isLocalFrameOn
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := SeibergWitten.contMDiff_direction he D.field hu hu0
  have hvs := isSmoothField_slice hv.1
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h.eventually_exists_gaugeField_mem hgl hz hlab hx hy).and
    (h.eventually_integral_le hz hg hv hzv hE))
  have hN' := tendsto_add_atTop_nat N
  have hzN := hz.comp hN'
  have hzl (n : ℕ) := And.intro (hzN.isPerturbedLine n) (hzN.tendsToField n)
  have hgs (n : ℕ) (t : ℝ) := isSmoothField_gaugeField (he := he) hn (hg (n + N))
    (isSmoothField_slice (hzl n).1.smooth t)
  -- the labels of the solutions
  have h1 (n : ℕ) : ∃ k ∈ gaugeGroup D.Slice, ∃ l' m',
      (∀ᶠ t in atBot, gaugeField he D.field (g (n + N)) (z' (n + N) t) ∈ lab l' ∧
        gaugeField he D.field k (gaugeField he D.field (g (n + N)) (z' (n + N) t)) ∈ lab l) ∧
      ∀ᶠ t in atTop, gaugeField he D.field (g (n + N)) (z' (n + N) t) ∈ lab m' ∧
        gaugeField he D.field k (gaugeField he D.field (g (n + N)) (z' (n + N) t)) ∈ lab m := by
    obtain ⟨f, hf, hl, hm⟩ := (hN (n + N) (Nat.le_add_left _ _)).1
    obtain ⟨k, hk, hkf⟩ := exists_gaugeField_gaugeField_eq (hg (n + N)) hf
    obtain ⟨k', hk', hkg⟩ := exists_gaugeField_gaugeField_eq hf (hg (n + N))
    obtain ⟨σ, -, hσ⟩ := hlab.exists_gaugeField_mem hk'
    have h1 {F : Filter ℝ} {l : GradedLabel A}
        (hl : ∀ᶠ t in F, gaugeField he D.field f (z' (n + N) t) ∈ lab l) :
        ∀ᶠ t in F, gaugeField he D.field (g (n + N)) (z' (n + N) t) ∈ lab (σ l) ∧
          gaugeField he D.field k (gaugeField he D.field (g (n + N)) (z' (n + N) t)) ∈ lab l :=
      hl.mono fun t ht => ⟨hkg _ ▸ hσ _ _ ht (isSmoothField_gaugeField hn hf
        (isSmoothField_slice (hzl n).1.smooth t)), (hkf _).symm ▸ ht⟩
    exact ⟨k, hk, _, _, h1 hl, h1 hm⟩
  choose k hk l₁ m₁ hl hm using h1
  have hflow {s : ℝ} {I : Set ℝ} {ε' : ℕ → H} (h2 : ∀ n, IsFlowOn he D.field
      (fun _ => ((D.perturb (h.isTame s)).change Q (ε' n)).perturbation) I (z' (n + N))) (n : ℕ) :=
    (h2 n).gaugeField hu hu0 (hg (n + N)) fun _ _ x hx =>
      apply_gaugeField_of_isTame ((D.perturb (h.isTame s)).change Q (ε' n)).isTame hu0 hn
        (hg (n + N)) hx
  have hint (n : ℕ) (a b : ℝ) : ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1
      (fun t => gaugeField he D.field (g (n + N)) (z' (n + N) t)) t) ^ 2 =
        ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 (z' (n + N)) t) ^ 2 := by
    simp only [timeDeriv_gaugeField he _ (hzl n).1.smooth, fieldNorm_zero_turnField hu0 (hg _)]
  have hends (n : ℕ) := h.isFlowOn_ends hzN.form_eq_zero hzl n
  -- the early label of the limit
  obtain ⟨m₀, hm₀, h2⟩ := (hK _ (.inl rfl)).exists_eventually_atBot hu hu0
    (isTameFamily_change (D := D.perturb (h.isTame (-S))) (Q := Q) hzN.tendsto_term.fst_nhds)
    (h.isTame (-S)) (fun x hx => tendsto_perturbation_change hzN.tendsto_term.fst_nhds hx) hlab hv.1
    (hzv.comp hN') (T := -(S + 1)) (fun n => (hflow (fun n => (hends n).1) n).mono
      fun t ht => show S + 1 ≤ -1 * t by linarith [mem_Iic.1 ht])
    (fun n a b hab hb => (hint n a b).trans_le ((hN (n + N) (Nat.le_add_left _ _)).2.1 a b hab hb))
    fun n => (hl n).mono fun _ => And.left
  -- its late labels
  have h3 : ∀ᶠ n in atTop, ∀ m', (∀ᶠ t in atTop, v t ∈ lab m') → m₁ n ≤ m' := by
    by_cases H : ∃ m', ∀ᶠ t in atTop, v t ∈ lab m'
    · obtain ⟨m', hm'⟩ := H
      filter_upwards [(hK _ (.inr rfl)).eventually_le_of_atTop hu hu0
        (isTameFamily_change (D := D.perturb (h.isTame S)) (Q := Q) hzN.tendsto_term.snd_nhds)
        (h.isTame S) (fun x hx => tendsto_perturbation_change hzN.tendsto_term.snd_nhds hx) hlab
        hv.1 (hzv.comp hN') (T := S + 1) (fun n => (hflow (fun n => (hends n).2) n).mono
          fun t ht => show S + 1 ≤ 1 * t by linarith [mem_Ici.1 ht])
        (fun n a b hab ha => (hint n a b).trans_le
          ((hN (n + N) (Nat.le_add_left _ _)).2.2 a b hab ha))
        (fun n => (hm n).mono fun _ => And.left) hm'] with n hn m'' hm''
      obtain ⟨t, ht, ht'⟩ := (hm'.and hm'').exists
      exact hlab.eq_of_mem ht ht' ▸ hn
    · exact .of_forall fun n m' hm' => (H ⟨m', hm'⟩).elim
  obtain ⟨n, h4, h5⟩ := (h2.and h3).exists
  obtain ⟨σ, hσ, hσm⟩ := hlab.exists_gaugeField_mem (hk n)
  refine ⟨k n, hk n, ?_, fun m' hm' => ?_⟩
  · obtain ⟨t, ht, ht'⟩ := (hl n).exists
    exact ⟨σ m₀, hlab.eq_of_mem (hσm _ _ ht (hgs n t)) ht' ▸ hσ h4,
      hm₀.mono fun t ht => hσm _ _ ht (hvs t)⟩
  · obtain ⟨ρ, -, hρ⟩ := hlab.exists_gaugeField_mem (inv_mem_gaugeGroup (hk n))
    have h6 : ∀ᶠ t in atTop, v t ∈ lab (ρ m') := hm'.mono fun t ht => by
      simpa only [gaugeField_inv_gaugeField hu0 (hk n)] using
        hρ _ _ ht (isSmoothField_gaugeField hn (hk n) (hvs t))
    obtain ⟨t, ht, ht'⟩ := (hm n).exists
    obtain ⟨s, hs, hs'⟩ := (hm'.and h6).exists
    have h7 := hσ (h5 _ h6)
    rwa [hlab.eq_of_mem (hσm _ _ ht (hgs n t)) ht', hlab.eq_of_mem (hσm _ _ hs' (hvs s)) hs] at h7

end Limit

end FurtherProofs.MonopoleKnot.SliceDatum
