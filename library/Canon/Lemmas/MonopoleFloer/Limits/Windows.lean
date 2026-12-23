/-
Lines for the gradient with little energy are near rest points.
-/
import Canon.Lemmas.MonopoleFloer.Limits.Limits
import Canon.Lemmas.MonopoleFloer.Limits.StillLines
import Canon.Lemmas.SeibergWitten.Cylinder.TotallyBounded

/-!
# Lines over windows

Lines for the gradient over a window of time, with one bound for the energies and the norms, have
their values near one compact set.  If the window is large and the energy over it is small, then
they are near rest points.  All this also holds for perturbations that are near a tame one up to
hills whose radii are small.  For the values the perturbation may have a weight, which depends on
the time and on a parameter in a compact set.

## Main results

* `MonopoleFloer.isCompact_restPoints`: bounded rest points form a compact set.
* `MonopoleFloer.exists_isCompact_values_smul`: the values are near one compact set.
* `MonopoleFloer.exists_pairField_eq_zero_near`: lines of little energy are near rest points.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SeibergWitten.Cylinder (totallyBounded_of_forall_subseq_cauchySeq)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}

/-- The bounds of a sequence hold for its limit in the second order. -/
theorem norm_le_of_tendsto_embed {v : ℕ → FrameFields e.isFrame SpinorPair}
    {w : FrameFields e.isFrame SpinorPair} {A : ℝ}
    (h : Tendsto (fun n => hT.embed 2 (v n)) atTop (𝓝 (hT.embed 2 w))) (hv : ∀ n, ‖v n‖ ≤ A) :
    ‖w‖ ≤ A := by
  have h1 (x : FrameFields e.isFrame SpinorPair) :
      ‖hT.inclusion (hT.inclusion (hT.embed 2 x))‖ = ‖x‖ := by
    rw [hT.inclusion_embed, hT.inclusion_embed, hT.embed_zero, Completion.norm_coe]
  have h2 := ((hT.inclusion.continuous.comp hT.inclusion.continuous).norm.tendsto _).comp h
  rw [← h1]
  exact le_of_tendsto h2 (.of_forall fun n => (h1 (v n)).trans_le (hv n))

variable [T2Space Y] [ConnectedSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- A single perturbation is the limit of a constant sequence. -/
theorem exists_tendsToPerturbation (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : Field Y → Field Y) : ∃ Q : TameFamily e.isFrame u E,
      TendsToPerturbation Q 0 q 0 (fun n => 1 / ((n : ℝ) + 1)) fun _ => q :=
  ⟨⟨0, fun _ => isTame_zero_of_frame hu hu0, fun k z _ =>
      ⟨0, fun ε => ((pathNormNat_zero_right k).trans (zero_mul _).symm).le⟩⟩,
    contDiff_const, fun _ _ => rfl, tendsto_const_nhds, fun _ => Nat.one_div_pos_of_nat,
      tendsto_one_div_add_atTop_nhds_zero_nat, fun n => by
        funext x
        simp [radialTerm]⟩

variable {q : Field Y → Field Y} (hq : IsTame e.isFrame u q)
include hq

/-- **Bounded rest points** of the gradient on triples form a compact set. -/
theorem isCompact_restPoints (A : ℝ) : IsCompact {y | ∃ x : FrameFields e.isFrame SpinorPair,
    pairField e.isFrame u q (extendedSection.symm ⇑x) = 0 ∧ ‖x‖ ≤ A ∧ hT.embed 2 x = y} := by
  refine IsSeqCompact.isCompact fun y hy => ?_
  choose x hx hxA hxy using hy
  obtain ⟨Q₀, hc⟩ := exists_tendsToPerturbation (e := e) hu hu0 ℝ q
  obtain ⟨φ, hφ, w, hw, h1⟩ := exists_subseq_isFiniteLine hu hu0 (hT := hT) hq hc (I := univ)
    (.inl rfl) (T := fun n => n + 1) (fun t _ =>
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop |t|).mono fun n hn => by gcongr)
        (fun n => isFiniteLine_const hu hu0 hq (hx n) _) hxA
  have h2 (t : ℝ) : Tendsto (fun n => hT.embed 2 (x (φ n))) atTop (𝓝 (hT.embed 2 (w t))) :=
    (h1 |t| (subset_univ _)).tendsto_at ⟨neg_abs_le t, le_abs_self t⟩
  have h3 (t : ℝ) : w t = w 0 := hT.embed_injective 2 (tendsto_nhds_unique (h2 t) (h2 0))
  refine ⟨hT.embed 2 (w 0), ⟨w 0, ?_, norm_le_of_tendsto_embed (h2 0) fun n => hxA _, rfl⟩, φ, hφ,
    (h2 0).congr fun n => hxy _⟩
  refine (map_eq_zero_iff _ extendedSection.injective).1 (funext fun y => neg_eq_zero.1 ?_)
  have h4 := hw.hasDerivAt 0 y (mem_univ _)
  simp only [h3] at h4
  exact h4.unique (hasDerivAt_const _ _)

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **The values of lines** over a window are near one compact set, also if a part of the
perturbation has a weight. -/
theorem exists_isCompact_values_smul {q₀ : Field Y → Field Y} (hq₀ : IsTame e.isFrame u q₀)
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {S : Set Λ} (hS : IsCompact S)
    {β : Λ × ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (A : ℝ) :
    ∃ K : Set (Completion (FrameFields e.isFrame SpinorPair)), IsCompact K ∧
      ∀ (Q : TameFamily e.isFrame u E) (k : ℝ → ℝ) (ε : ℕ → E) (δ : ℕ → ℝ)
        (q' : ℕ → Field Y → Field Y), TendsToPerturbation Q k q ε δ q' → ∀ r > 0, ∀ᶠ n in atTop,
        ∀ l ∈ S, ∀ w, IsFiniteLine u (fun t => q₀ + β (l, t) • q' n) A (Icc (-3) 3) w →
          ‖w 0‖ ≤ A → ∃ y ∈ K, ‖hT.embed 2 (w 0) - y‖ ≤ r := by
  let V : Set (Completion (FrameFields e.isFrame SpinorPair)) := {y | ∃ l ∈ S, ∃ w,
    IsFiniteLine u (fun t => q₀ + β (l, t) • q) A (Icc (-2) 2) w ∧ ‖w 0‖ ≤ A ∧
      hT.embed 2 (w 0) = y}
  refine ⟨closure V, (totallyBounded_of_forall_subseq_cauchySeq
    fun y hy => ?_).closure.isCompact_of_isClosed isClosed_closure, fun Q k ε δ q' h r hr => ?_⟩
  · choose l hl w hw hwA hwy using hy
    obtain ⟨l₀, -, χ, hχ, hlχ⟩ := hS.tendsto_subseq hl
    obtain ⟨Q₀, hc⟩ := exists_tendsToPerturbation (e := e) hu hu0 ℝ q
    obtain ⟨φ, hφ, w', -, h1⟩ := exists_subseq_isFiniteLine_smul hu hu0 (hT := hT) hq hc hq₀ hβ
      hlχ (I := Icc (-1) 1) (.inr ⟨1, rfl⟩) (T := fun _ => 2)
        (fun t ht => .of_forall fun n => by linarith [abs_le.2 ht]) (fun n => hw (χ n))
          fun n => hwA (χ n)
    exact ⟨χ ∘ φ, hχ.comp hφ, (((h1 1 subset_rfl).tendsto_at (x := 0) (by simp)).congr
      fun n => hwy (χ (φ n))).cauchySeq⟩
  · by_contra h1
    obtain ⟨φ, hφ, h2⟩ := extraction_of_frequently_atTop (not_eventually.1 h1)
    push Not at h2
    choose l hl v hv hvA hvr using h2
    obtain ⟨l₀, hl₀, χ, hχ, hlχ⟩ := hS.tendsto_subseq hl
    obtain ⟨ψ, hψ, w, hw, h3⟩ := exists_subseq_isFiniteLine_smul hu hu0 (hT := hT) hq
      (h.comp (hφ.comp hχ).tendsto_atTop) hq₀ hβ hlχ (I := Icc (-2) 2) (.inr ⟨2, rfl⟩)
        (T := fun _ => 3) (fun t ht => .of_forall fun n => by linarith [abs_le.2 ht])
          (fun n => hv (χ n)) fun n => hvA (χ n)
    have h4 := (h3 2 subset_rfl).tendsto_at (x := 0) (by simp)
    have h5 : hT.embed 2 (w 0) ∈ closure V := subset_closure
      ⟨l₀, hl₀, w, hw, norm_le_of_tendsto_embed h4 fun n => hvA _, rfl⟩
    obtain ⟨n, hn⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 h4).eventually_lt_const hr).exists
    exact (hvr _ _ h5).not_gt hn

variable (A : ℝ)

/-- The values of lines over a window are near one compact set. -/
theorem exists_isCompact_values : ∃ K : Set (Completion (FrameFields e.isFrame SpinorPair)),
    IsCompact K ∧ ∀ (Q : TameFamily e.isFrame u E) (k : ℝ → ℝ) (ε : ℕ → E) (δ : ℕ → ℝ)
      (q' : ℕ → Field Y → Field Y), TendsToPerturbation Q k q ε δ q' → ∀ r > 0, ∀ᶠ n in atTop,
      ∀ w, IsFiniteLine u (fun _ => q' n) A (Icc (-3) 3) w → ‖w 0‖ ≤ A → ∃ y ∈ K,
        ‖hT.embed 2 (w 0) - y‖ ≤ r := by
  simpa only [one_smul, zero_add, mem_singleton_iff, forall_eq] using exists_isCompact_values_smul
    hu hu0 (hT := hT) hq E (isTame_zero_of_frame hu hu0) (isCompact_singleton (x := (0 : ℝ)))
      (β := fun _ => 1) contDiff_const A

/-- Lines of little energy for a single perturbation are near rest points. -/
private theorem exists_near_of_integral_le {η : ℝ} (hη : 0 < η) :
    ∃ R > 0, ∃ ι > 0, ∀ w, IsFiniteLine u (fun _ => q) A (Icc (-R) R) w → ‖w 0‖ ≤ A →
      ∫ τ in (-R)..R, fieldNorm e.toFun 0
        (gradient e.isFrame u q (extendedSection.symm ⇑(w τ)).2) ^ 2 ≤ ι →
      ∃ x : FrameFields e.isFrame SpinorPair,
        pairField e.isFrame u q (extendedSection.symm ⇑x) = 0 ∧
          ‖hT.embed 2 (w 0) - hT.embed 2 x‖ ≤ η := by
  by_contra! h
  have h1 (n : ℕ) := h (n + 1) (by positivity) (1 / (n + 1)) (by positivity)
  choose v hv hvA hvE hvη using h1
  obtain ⟨Q₀, hc⟩ := exists_tendsToPerturbation (e := e) hu hu0 ℝ q
  have h1 (t : ℝ) : ∀ᶠ n : ℕ in atTop, |t| + 1 ≤ (n : ℝ) + 1 :=
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop |t|).mono fun n hn => by gcongr
  obtain ⟨φ, hφ, w, hw, h2⟩ := exists_subseq_isFiniteLine hu hu0 (hT := hT) hq hc (I := univ)
    (.inl rfl) (fun t _ => h1 t) hv hvA
  have hG {w : ℝ → FrameFields e.isFrame SpinorPair}
      (hw : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(w t)) : Continuous fun t =>
        fieldNorm e.toFun 0 (gradient e.isFrame u q (extendedSection.symm ⇑(w t)).2) ^ 2 :=
    (continuous_fieldNorm_family e.isFrame (isSmoothFamily_gradient_symm hn hq.smooth hw) 0).pow 2
  have h3 (R : ℝ) (hR : 0 ≤ R) : ∫ τ in (-R)..R, fieldNorm e.toFun 0
      (gradient e.isFrame u q (extendedSection.symm ⇑(w τ)).2) ^ 2 ≤ 0 := by
    refine le_of_tendsto_of_tendsto (hc.tendsto_integral_gradient hu hu0 hq (hT := hT)
      (fun n => (hv (φ n)).isSmoothFamily) hw.isSmoothFamily (a := -R) (b := R) ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop) ?_
    · rw [uIcc_of_le (neg_le_self hR)]
      exact h2 R (subset_univ _)
    · filter_upwards [hφ.tendsto_atTop.eventually (h1 R)] with n hn
      have h4 : R ≤ φ n + 1 := by linarith [le_abs_self R]
      exact (intervalIntegral.integral_mono_interval (neg_le_neg h4) (neg_le_self hR) h4
        (ae_of_all _ fun τ => sq_nonneg _)
          ((hG (hv (φ n)).isSmoothFamily).intervalIntegrable _ _)).trans (hvE (φ n))
  have h4 : pairField e.isFrame u q (extendedSection.symm ⇑(w 0)) = 0 := by
    refine hw.pairField_eq_zero hu hu0 (fun t => ?_) 0
    have h5 : fieldNorm e.toFun 0
        (gradient e.isFrame u q (extendedSection.symm ⇑(w t)).2) = 0 := by
      by_contra h5
      have h6 := abs_nonneg t
      refine (h3 (|t| + 1) (by positivity)).not_gt (intervalIntegral.integral_pos (by linarith)
        (hG hw.isSmoothFamily).continuousOn (fun τ _ => sq_nonneg _) ⟨t, ?_, by positivity⟩)
      exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    exact eq_of_fieldNorm_sub_le_zero e.isFrame (isSmoothField_slice
      (isSmoothFamily_gradient_symm hn hq.smooth hw.isSmoothFamily) t) (y := 0)
        ⟨contMDiff_const, contMDiff_const⟩ ((congrArg _ (sub_zero _)).trans_le h5.le)
  obtain ⟨n, hn⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 ((h2 0 (subset_univ _)).tendsto_at
    (x := 0) (by simp))).eventually_lt_const hη).exists
  exact (hvη (φ n) (w 0) h4).not_gt hn

/-- **Lines of little energy** over a large window are near rest points. -/
theorem exists_pairField_eq_zero_near {η : ℝ} (hη : 0 < η) : ∃ R > 0, ∃ ι > 0,
    ∀ (Q : TameFamily e.isFrame u E) (k : ℝ → ℝ) (ε : ℕ → E) (δ : ℕ → ℝ)
      (q' : ℕ → Field Y → Field Y), TendsToPerturbation Q k q ε δ q' → ∀ᶠ n in atTop,
      ∀ w, IsFiniteLine u (fun _ => q' n) A (Icc (-R) R) w → ‖w 0‖ ≤ A →
        ∫ τ in (-R)..R, fieldNorm e.toFun 0
          (gradient e.isFrame u (q' n) (extendedSection.symm ⇑(w τ)).2) ^ 2 ≤ ι →
        ∃ x : FrameFields e.isFrame SpinorPair,
          pairField e.isFrame u q (extendedSection.symm ⇑x) = 0 ∧
          ‖hT.embed 2 (w 0) - hT.embed 2 x‖ ≤ η := by
  obtain ⟨R, hR, ι, hι, h1⟩ := exists_near_of_integral_le hu hu0 (hT := hT) hq A (half_pos hη)
  refine ⟨R + 1, by positivity, ι / 2, half_pos hι, fun Q k ε δ q' h => ?_⟩
  by_contra h2
  obtain ⟨φ, hφ, h3⟩ := extraction_of_frequently_atTop (not_eventually.1 h2)
  push Not at h3
  choose v hv hvA hvE hvη using h3
  obtain ⟨ψ, hψ, w, hw, h4⟩ := exists_subseq_isFiniteLine hu hu0 (hT := hT) hq
    (h.comp hφ.tendsto_atTop) (I := Icc (-R) R) (.inr ⟨R, rfl⟩) (T := fun _ => R + 1)
      (fun t ht => .of_forall fun n => by linarith [abs_le.2 ht]) hv hvA
  have h5 := (h4 R subset_rfl).tendsto_at (x := 0) (by simp [hR.le])
  have hq' := (h.isTameFamily hu hu0 hq).2
  have h6 := ((h.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop).tendsto_integral_gradient hu hu0 hq
    (hT := hT) (fun n => (hv (ψ n)).isSmoothFamily) hw.isSmoothFamily (a := -R) (b := R) (by
      rw [uIcc_of_le (neg_le_self hR.le)]
      exact h4 R subset_rfl)
  have h7 := le_of_tendsto h6 (.of_forall fun n => ((intervalIntegral.integral_mono_interval
    (by linarith) (neg_le_self hR.le) (by linarith) (ae_of_all _ fun τ => sq_nonneg _)
      (((continuous_fieldNorm_family e.isFrame (isSmoothFamily_gradient_symm hn
        (hq' (φ (ψ n))).smooth (hv (ψ n)).isSmoothFamily) 0).pow 2).intervalIntegrable _ _)).trans
          (hvE (ψ n))))
  obtain ⟨x, hx, hxw⟩ := h1 w hw (norm_le_of_tendsto_embed h5 fun n => hvA _)
    (h7.trans (half_le_self hι.le))
  obtain ⟨n, hn⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 h5).eventually_lt_const
    (half_pos hη)).exists
  refine (hvη (ψ n) x hx).not_ge ?_
  linarith [norm_sub_le_norm_sub_add_norm_sub (hT.embed 2 (v (ψ n) 0)) (hT.embed 2 (w 0))
    (hT.embed 2 x)]

end MonopoleFloer
