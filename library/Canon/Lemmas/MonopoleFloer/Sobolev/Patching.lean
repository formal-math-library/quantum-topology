/-
Paths that converge to trajectories on all bounded intervals converge to a trajectory.
-/
import Canon.Lemmas.MonopoleFloer.Limits.Basic
import Canon.Lemmas.MonopoleFloer.Push.Nearby
import Canon.Lemmas.MonopoleFloer.Push.RescaledEquation
import Canon.Lemmas.MonopoleFloer.Push.TripleLimits
import Canon.Lemmas.FurtherProofs.PropertyP.End.OrientedFrame

/-!
# Patching trajectories

Let paths on the blow-up converge on every bounded interval of times to a trajectory, in square
mean. The limits agree where both are defined, so they are one trajectory for all times. If the
paths are a Cauchy sequence in the norm of `L²_k`, they converge in this norm, because a Cauchy
sequence of fields which tends to zero in square mean tends to zero.

## Main result

* `MonopoleFloer.exists_isTrajectoryOn_of_forall`
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter UniformSpace FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (inclusion_pow_embed_self)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

section Oriented

variable {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}

/-- **A Cauchy sequence of fields which tends to zero in square mean** tends to zero. -/
theorem tendsto_fieldNorm_of_cauchy {k : ℕ} {x : ℕ → Field Y} (hx : ∀ n, IsSmoothField (x n))
    (hxc : Tendsto (fun p : ℕ × ℕ => fieldNorm e.toFun k (x p.2 - x p.1)) atTop (𝓝 0))
    (hx0 : Tendsto (fun n => fieldNorm e.toFun 0 (x n)) atTop (𝓝 0)) :
    Tendsto (fun n => fieldNorm e.toFun k (x n)) atTop (𝓝 0) := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator hu hu0 hn
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have h0 (m : ℕ) : ∃ C : ℝ, ∀ (w : FrameFields e.isFrame SpinorPair) (y : Field Y),
      extendedSection.symm ⇑w = (0, y) → ‖hT.embed m w‖ ≤ C * fieldNorm e.toFun m y := by
    obtain ⟨C, -, hC⟩ := exists_norm_embed_triple_le hj m
    refine ⟨C, fun w y hw => (hC w).trans_eq ?_⟩
    have h1 : ((fun y _ => (0 : Y → ℝ) y, 0) : Field Y) = 0 := rfl
    rw [hw, h1, fieldNorm_zero_field e.isFrame, zero_add]
  let X (n : ℕ) := pairSection e (hx n)
  have hX (n : ℕ) : extendedSection.symm ⇑(X n) = (0, x n) := symm_pairSection _
  have h1 : CauchySeq fun n => hT.embed k (X n) := by
    obtain ⟨C, hC⟩ := h0 k
    refine cauchySeq_iff_tendsto_dist_atTop_0.2 (squeeze_zero (fun _ => dist_nonneg) (fun p => ?_)
      (by simpa using hxc.const_mul C))
    rw [dist_comm, dist_eq_norm, ← map_sub]
    refine hC _ _ ?_
    rw [FrameFields.coe_sub, map_sub extendedSection.symm, hX, hX, Prod.mk_sub_mk, sub_self]
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete h1
  have h2 : y = 0 := by
    obtain ⟨C, hC⟩ := h0 0
    have h3 : Tendsto (fun n => hT.embed 0 (X n)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => hC _ _ (hX n)) (by simpa using hx0.const_mul C)
    have h4 := ((hT.inclusion ^ k).continuous.tendsto y).comp hy
    simp only [Function.comp_def, inclusion_pow_embed_self, ← hT.embed_zero] at h4
    exact hT.injective_inclusion_pow k ((tendsto_nhds_unique h4 h3).trans (map_zero _).symm)
  obtain ⟨C, -, hC⟩ := exists_fieldNorm_triple_le hj k
  refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => ?_)
    (by simpa [h2] using hy.norm.const_mul C)
  simpa only [hX] using (hC (X n)).2

end Oriented

/-- **Paths that converge on every bounded interval** of times to trajectories converge to a
trajectory, in the norm in which they are Cauchy sequences. -/
theorem exists_isTrajectoryOn_of_forall {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {q : Field Y → Field Y} {k : ℕ}
    {c : ℕ → ℝ → BlownUp Y} (hc : ∀ n t, IsConfiguration e (c n t))
    (hcc : ∀ t r : ℝ, 0 < r → ∀ᶠ p : (ℕ × ℕ) × ℝ in atTop ×ˢ 𝓝 t,
      IsNear e k r (c p.1.1 p.2) (c p.1.2 p.2))
    (h : ∀ S : ℝ, 0 < S → ∃ γ, IsTrajectoryOn he u (fun _ => q) (Icc (-S) S) γ ∧
      ∀ t ∈ Icc (-S) S, ∀ r > 0, ∀ᶠ n in atTop, IsNear e 0 r (γ t) (c n t)) :
    ∃ γ, IsTrajectoryOn he u (fun _ => q) univ γ ∧
      ∀ t r : ℝ, 0 < r → ∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝 t, IsNear e k r (γ p.2) (c p.1 p.2) := by
  have hsym {m : ℕ} {r : ℝ} {c c' : BlownUp Y} (hc : IsConfiguration e c)
      (hc' : IsConfiguration e c') (h : IsNear e m r c c') : IsNear e m r c' c :=
    ⟨(fieldNorm_sub_comm he hc.1 hc'.1 m).trans_lt h.1, (abs_sub_comm _ _).trans_lt h.2⟩
  have htr {m : ℕ} {r r' : ℝ} {c c' c'' : BlownUp Y} (hc : IsConfiguration e c)
      (hc' : IsConfiguration e c') (hc'' : IsConfiguration e c'') (h : IsNear e m r c c')
      (h' : IsNear e m r' c' c'') : IsNear e m (r' + r) c c'' :=
    ⟨(fieldNorm_sub_le he hc''.1 hc'.1 hc.1 m).trans_lt (add_lt_add h'.1 h.1),
      (abs_sub_le _ _ _).trans_lt (add_lt_add h'.2 h.2)⟩
  choose γ hγ hγc using fun m : ℕ => h (m + 1) (by positivity)
  -- the limits agree
  have h1 (m m' : ℕ) (t : ℝ) (ht : t ∈ Icc (-(m + 1 : ℝ)) (m + 1))
      (ht' : t ∈ Icc (-(m' + 1 : ℝ)) (m' + 1)) : γ m t = γ m' t := by
    have hm := (hγ m).isConfiguration t
    have hm' := (hγ m').isConfiguration t
    have h2 : ∀ r > 0, IsNear e 0 r (γ m' t) (γ m t) := fun r hr => by
      obtain ⟨n, hn, hn'⟩ :=
        ((hγc m t ht (r / 2) (half_pos hr)).and (hγc m' t ht' (r / 2) (half_pos hr))).exists
      simpa using htr hm' (hc n t) hm hn' (hsym hm (hc n t) hn)
    have h3 := eq_of_fieldNorm_sub_le_zero he hm.1 hm'.1
      (le_of_forall_pos_le_add fun r hr => by simpa using (h2 r hr).1.le)
    have h4 := abs_nonpos_iff.1
      (le_of_forall_pos_le_add fun r hr => (h2 r hr).2.le.trans_eq (zero_add r).symm)
    exact BlownUp.ext (congrArg Prod.fst h3) (sub_eq_zero.1 h4) (congrArg Prod.snd h3)
  have h2 (t : ℝ) : t ∈ Ioo (-(⌊|t|⌋₊ + 1 : ℝ)) (⌊|t|⌋₊ + 1) := abs_lt.1 (Nat.lt_floor_add_one _)
  have h3 (t : ℝ) : (fun s => γ ⌊|s|⌋₊ s) =ᶠ[𝓝 t] γ ⌊|t|⌋₊ := by
    filter_upwards [isOpen_Ioo.mem_nhds (h2 t)] with s hs
    exact h1 _ _ s (Ioo_subset_Icc_self (h2 s)) (Ioo_subset_Icc_self hs)
  have h4 (t : ℝ) := (hγ ⌊|t|⌋₊).isConfiguration t
  refine ⟨fun t => γ ⌊|t|⌋₊ t, ⟨⟨⟨fun p => ?_, fun p => ?_⟩, ?_⟩, h4, fun t _ => ?_⟩,
    fun t r hr => ?_⟩
  · refine ((hγ ⌊|p.1|⌋₊).isSmoothTangentPath.1.1 p).congr_of_eventuallyEq ?_
    exact (continuousAt_fst.eventually (h3 p.1)).mono fun x hx =>
      congrFun (congrArg (·.form) hx) x.2
  · refine ((hγ ⌊|p.1|⌋₊).isSmoothTangentPath.1.2 p).congr_of_eventuallyEq ?_
    exact (continuousAt_fst.eventually (h3 p.1)).mono fun x hx =>
      congrFun (congrArg (·.spinor) hx) x.2
  · exact contDiff_iff_contDiffAt.2 fun t =>
      (hγ ⌊|t|⌋₊).isSmoothTangentPath.2.contDiffAt.congr_of_eventuallyEq
        ((h3 t).fun_comp (·.radius))
  · refine Eq.trans ?_ ((hγ ⌊|t|⌋₊).tangentTimeDeriv_eq t (Ioo_subset_Icc_self (h2 t)))
    refine Prod.ext (funext fun y => funext fun i => ?_) (Prod.ext ?_ (funext fun y => ?_))
    · exact ((h3 t).fun_comp fun c => c.form y i).deriv_eq
    · exact ((h3 t).fun_comp (·.radius)).deriv_eq
    · exact ((h3 t).fun_comp fun c => c.spinor y).deriv_eq
  -- the convergence at one time
  have h5 (t r : ℝ) (hr : 0 < r) : ∀ᶠ n in atTop, IsNear e k r (γ ⌊|t|⌋₊ t) (c n t) := by
    have h6 {α : Type} {l : Filter α} {m : ℕ} {x : α → Field Y}
        (hx : ∀ r > 0, ∀ᶠ a in l, fieldNorm e m (x a) < r) :
        Tendsto (fun a => fieldNorm e m (x a)) l (𝓝 0) :=
      tendsto_order.2 ⟨fun r hr => .of_forall fun a => hr.trans_le (Real.sqrt_nonneg _), hx⟩
    have h7 := hγc _ t (Ioo_subset_Icc_self (h2 t))
    obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
    have h8 := tendsto_fieldNorm_of_cauchy (e := e) (k := k) hu hu0
      (x := fun n => ((c n t).form, (c n t).spinor) -
        ((γ ⌊|t|⌋₊ t).form, (γ ⌊|t|⌋₊ t).spinor))
      (fun n => isSmoothField_sub (hc n t).1 (h4 t).1)
      (by
        simp only [sub_sub_sub_cancel_right]
        exact h6 fun r hr => ((tendsto_id.prodMk tendsto_const_pure).mono_right
          (prod_mono_right _ (pure_le_nhds t)) |>.eventually (hcc t r hr)).mono fun p hp => hp.1)
      (h6 fun r hr => (h7 r hr).mono fun n hn => hn.1)
    exact ((h8.eventually_lt_const hr).and (h7 r hr)).mono fun n hn => ⟨hn.1, hn.2.2⟩
  obtain ⟨pa, ha, pb, hb, h6⟩ := eventually_prod_iff.1 (hcc t (r / 2) (half_pos hr))
  obtain ⟨N, hN⟩ := eventually_atTop_prod_self.1 ha
  filter_upwards [(eventually_ge_atTop N).prod_mk hb] with p hp
  obtain ⟨m, hm, hmN⟩ := ((h5 p.2 (r / 2) (half_pos hr)).and (eventually_ge_atTop N)).exists
  simpa using htr (h4 p.2) (hc m p.2) (hc p.1 p.2) hm (h6 (hN m p.1 hmN hp.1) hp.2)

end MonopoleFloer
