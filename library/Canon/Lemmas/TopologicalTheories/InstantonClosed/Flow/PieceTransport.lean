/-
Operators of Dirac type and square integrable functions through an identified piece.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.Core
import Canon.Lemmas.Manifold.FrameIdentification.Cut
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Carrying functions through an identified piece

Two closed manifolds have open pieces identified by a diffeomorphism which carries frame to frame.
A continuous field of operators with support in the piece carries square integrable functions of
one manifold to the other, and for a smooth function `c` with support in the piece
`D (c • w ∘ τ) = c • (D w) ∘ τ + σ(dc) (w ∘ τ)`.

## Main results

* `FarTopology.InstantonClosed.exists_pieceOp`: the bounded operator of a field.
* `FarTopology.InstantonClosed.diracFun_piece`: the rule of Leibniz through the piece.
* `FarTopology.InstantonClosed.exists_cutoffPair`: the cut-off functions of an exchange.
-/

open Set Filter MeasureTheory Manifold Module ContinuousLinearMap Topology
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [T2Space N] [CompactSpace N]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {e : Fin 3 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace I y}
  {τ : OpenPartialHomeomorph M N} {σ : Fin 3 → F →L[ℝ] F}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [T2Space N] [CompactSpace N] [IsManifold I ∞ M]
  [IsManifold I ∞ N] in
/-- A smooth function on the source, cut off there, is smooth on the whole manifold. -/
theorem contMDiff_piece {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hτ : ContMDiffOn I I ∞ τ τ.source) {c : M → ℝ} (hc : ContMDiff I 𝓘(ℝ) ∞ c)
    (hsub : tsupport c ⊆ τ.source) {w : N → V} (hw : ContMDiff I 𝓘(ℝ, V) ∞ w) :
    ContMDiff I 𝓘(ℝ, V) ∞ fun x => c x • w (τ x) := fun x => by
  by_cases hx : x ∈ τ.source
  · exact hc.contMDiffAt.smul
      (hw.contMDiffAt.comp x (hτ.contMDiffAt (τ.open_source.mem_nhds hx)))
  · refine (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport c).isOpen_compl.mem_nhds fun h => hx (hsub h)] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I N] [CompactSpace N] [IsManifold I ∞ M] [IsManifold I ∞ N] in
/-- A function with support in the source, moved to the target and extended by zero, is smooth. -/
theorem contMDiff_indicator_comp_symm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hτ : ContMDiffOn I I ∞ τ.symm τ.target) {b : M → V} (hb : ContMDiff I 𝓘(ℝ, V) ∞ b)
    (hsub : tsupport b ⊆ τ.source) :
    ContMDiff I 𝓘(ℝ, V) ∞ (τ.target.indicator (b ∘ τ.symm)) ∧
      tsupport (τ.target.indicator (b ∘ τ.symm)) ⊆ τ.target := by
  have hK : IsCompact (τ '' tsupport b) :=
    (isClosed_tsupport b).isCompact.image_of_continuousOn (τ.continuousOn.mono hsub)
  have hKt : τ '' tsupport b ⊆ τ.target := image_subset_iff.2 fun x hx => τ.map_source (hsub hx)
  have h0 : ∀ y ∉ τ '' tsupport b, τ.target.indicator (b ∘ τ.symm) y = 0 := fun y hy => by
    by_cases hyt : y ∈ τ.target
    · rw [indicator_of_mem hyt]
      exact image_eq_zero_of_notMem_tsupport (f := b) fun h => hy ⟨_, h, τ.right_inv hyt⟩
    · exact indicator_of_notMem hyt _
  refine ⟨fun y => ?_, (closure_minimal (fun y hy => by_contra fun h => Function.mem_support.1 hy (h0 y h))
    hK.isClosed).trans hKt⟩
  by_cases hy : y ∈ τ.target
  · refine (hb.contMDiffAt.comp y (hτ.contMDiffAt
      (τ.open_target.mem_nhds hy))).congr_of_eventuallyEq ?_
    filter_upwards [τ.open_target.mem_nhds hy] with z hz
    exact indicator_of_mem hz _
  · refine (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hy (hKt h)] with z hz
    exact h0 z hz

/-- The symbol of a differential. -/
def symbolTerm (σ : Fin 3 → F →L[ℝ] F) (e : Fin 3 → (x : M) → TangentSpace I x) (c : M → ℝ)
    (x : M) : F →L[ℝ] F :=
  ∑ a, frameDeriv e a c x • σ a

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [FiniteDimensional ℝ F] in
/-- The symbol of a differential is continuous and vanishes off the support. -/
theorem continuous_symbolTerm (he : IsLocalFrameOn I E ∞ e univ) (σ : Fin 3 → F →L[ℝ] F)
    {c : M → ℝ} (hc : ContMDiff I 𝓘(ℝ) ∞ c) :
    Continuous (symbolTerm σ e c) ∧ tsupport (symbolTerm σ e c) ⊆ tsupport c := by
  refine ⟨continuous_finsetSum _ fun a _ => (continuous_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn he a).continuous hc (by simp)).smul continuous_const,
    closure_minimal (fun x hx => by_contra fun h => hx ?_) (isClosed_tsupport c)⟩
  exact Finset.sum_eq_zero fun a _ => by
    rw [frameDeriv_eq_zero_of_notMem_tsupport e a h, zero_smul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [FiniteDimensional ℝ F] in
/-- The rule of Leibniz for the operator. -/
theorem diracFun_smul (he : IsLocalFrameOn I E ∞ e univ) {c : M → ℝ}
    (hc : ContMDiff I 𝓘(ℝ) ∞ c) {v : M → F} (hv : ContMDiff I 𝓘(ℝ, F) ∞ v) (x : M) :
    diracFun he σ (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) (fun y => c y • v y) x =
      c x • diracFun he σ (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) v x +
        symbolTerm σ e c x (v x) := by
  have h : ∀ a, frameDeriv e a (fun y => c y • v y) x =
      frameDeriv e a c x • v x + c x • frameDeriv e a v x := fun a =>
    frameDeriv_fun_bilin e a (ContinuousLinearMap.lsmul ℝ ℝ) (hc.mdifferentiableAt (by simp))
      (hv.mdifferentiableAt (by simp))
  simp only [diracFun, diracAt_apply, h, symbolTerm, map_add, map_smul, Matrix.one_apply,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_add,
    Finset.smul_sum, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, Finset.sum_add_distrib]
  abel

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I N] [T2Space N] [CompactSpace N] [FiniteDimensional ℝ F] in
/-- **The rule of Leibniz through the piece.** -/
theorem diracFun_piece (he : IsLocalFrameOn I E ∞ e univ) (hf : IsLocalFrameOn I E ∞ f univ)
    (hτ : IsFrameIdentification e f τ) {c : M → ℝ} (hc : ContMDiff I 𝓘(ℝ) ∞ c)
    (hsub : tsupport c ⊆ τ.source) {w : N → F} (hw : ContMDiff I 𝓘(ℝ, F) ∞ w) (x : M) :
    diracFun he σ (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) (fun y => c y • w (τ y)) x =
      c x • diracFun hf σ (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) w (τ x) +
        symbolTerm σ e c x (w (τ x)) := by
  by_cases hx : x ∈ τ.source
  · have hd : ∀ a, frameDeriv e a (fun y => c y • w (τ y)) x =
        frameDeriv e a c x • w (τ x) + c x • frameDeriv f a w (τ x) := fun a => by
      rw [← hτ.frameDeriv_comp hx a (hw.mdifferentiableAt (by simp))]
      exact frameDeriv_fun_bilin e a (ContinuousLinearMap.lsmul ℝ ℝ)
        (hc.mdifferentiableAt (by simp))
        ((hw.mdifferentiableAt (by simp)).comp x (hτ.mdifferentiableAt hx))
    simp only [diracFun, diracAt_apply, hd, halfDivergence, frameDeriv_fun_const, symbolTerm,
      hτ.frameDivergence_eq (he := hf) (he' := he) hx, map_add, map_smul, Matrix.one_apply,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_add,
      Finset.smul_sum, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply,
      Finset.sum_add_distrib]
    abel
  · have hx' : x ∉ tsupport c := fun h => hx (hsub h)
    have hd : ∀ a, frameDeriv e a (fun y => c y • w (τ y)) x = 0 := fun a =>
      frameDeriv_eq_zero_of_notMem_tsupport e a fun h =>
        hx' (tsupport_smul_subset_left c (fun y => w (τ y)) h)
    simp [diracFun, diracAt_apply, hd, image_eq_zero_of_notMem_tsupport hx', symbolTerm,
      frameDeriv_eq_zero_of_notMem_tsupport e _ hx']

omit [T2Space N] [CompactSpace N] [BoundarylessManifold I N] [T2Space M] in
/-- **A continuous field with support in the source carries square integrable functions** of the
other manifold to the manifold. -/
theorem exists_pieceOp (hτ : IsFrameIdentification e f τ) {C : M → F →L[ℝ] F}
    (hC : Continuous C) (hsub : tsupport C ⊆ τ.source) :
    ∃ T : Lp F 2 (frameVolume f) →L[ℝ] Lp F 2 (frameVolume e),
      ∀ w, T w =ᵐ[frameVolume e] fun x => C x (w (τ x)) := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn hC.continuousOn
  have heq : ∀ (g : N → F) x, C x (g (τ x)) = C x (τ.source.indicator (g ∘ τ) x) := fun g x => by
    by_cases hx : x ∈ τ.source
    · rw [indicator_of_mem hx]
      rfl
    · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hsub h)]
      simp
  have hb : ∀ w : Lp F 2 (frameVolume f), ∀ x,
      ‖C x (τ.source.indicator ((w : N → F) ∘ τ) x)‖ ≤
        max R 0 * ‖τ.source.indicator ((w : N → F) ∘ τ) x‖ := fun w x =>
    (C x).le_of_opNorm_le ((hR x (mem_univ x)).trans (le_max_left _ _)) _
  have hm : ∀ w : Lp F 2 (frameVolume f),
      MemLp (fun x => C x (w (τ x))) 2 (frameVolume e) := fun w => by
    have h := (hτ.memLp_indicator_comp (Lp.memLp w)).1
    simp only [heq (w : N → F)]
    exact h.of_le_mul (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
      hC.aestronglyMeasurable h.1) (ae_of_all _ (hb w))
  let T : Lp F 2 (frameVolume f) →ₗ[ℝ] Lp F 2 (frameVolume e) :=
    { toFun := fun w => (hm w).toLp
      map_add' := fun v w => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [hτ.ae_eq_comp (Lp.coeFn_add v w)] with x hx
        by_cases hs : x ∈ τ.source
        · simp only [Pi.add_apply] at hx ⊢
          rw [hx hs, map_add]
        · simp [image_eq_zero_of_notMem_tsupport fun h => hs (hsub h)]
      map_smul' := fun a w => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [hτ.ae_eq_comp (Lp.coeFn_smul a w)] with x hx
        by_cases hs : x ∈ τ.source
        · simp only [Pi.smul_apply] at hx ⊢
          rw [hx hs, map_smul]
        · simp [image_eq_zero_of_notMem_tsupport fun h => hs (hsub h)] }
  refine ⟨T.mkContinuous (max R 0) fun w => ?_, fun w => (hm w).coeFn_toLp⟩
  show ‖(hm w).toLp _‖ ≤ _
  have h := hτ.memLp_indicator_comp (Lp.memLp w)
  have h1 : eLpNorm (fun x => C x (w (τ x))) 2 (frameVolume e) ≤
      ENNReal.ofReal (max R 0) * eLpNorm (w : N → F) 2 (frameVolume f) := by
    simp only [heq (w : N → F)]
    exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ (hb w)) 2).trans (mul_le_mul_right h.2 _)
  rw [Lp.norm_toLp, Lp.norm_def]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _))
    h1).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_max_right _ _)]

/-- The cut-off functions of an exchange: `χ² + ψ² = 1` on both manifolds, they correspond on the
piece and `χ` has its support there. -/
structure IsExchangePair (I : ModelWithCorners ℝ E H) (τ : OpenPartialHomeomorph M N)
    (χ ψ : M → ℝ) (χ' ψ' : N → ℝ) : Prop where
  /-- The first function is smooth. -/
  smooth : ContMDiff I 𝓘(ℝ) ∞ χ
  /-- The second function is smooth. -/
  smooth_compl : ContMDiff I 𝓘(ℝ) ∞ ψ
  /-- The first function of the other manifold is smooth. -/
  smooth' : ContMDiff I 𝓘(ℝ) ∞ χ'
  /-- The second function of the other manifold is smooth. -/
  smooth_compl' : ContMDiff I 𝓘(ℝ) ∞ ψ'
  /-- The support lies in the source. -/
  tsupport_subset : tsupport χ ⊆ τ.source
  /-- The support on the other manifold lies in the target. -/
  tsupport_subset' : tsupport χ' ⊆ τ.target
  /-- The squares add up to one. -/
  sum_sq : ∀ x, χ x ^ 2 + ψ x ^ 2 = 1
  /-- The squares add up to one on the other manifold. -/
  sum_sq' : ∀ y, χ' y ^ 2 + ψ' y ^ 2 = 1
  /-- The functions correspond. -/
  apply_eq : ∀ x ∈ τ.source, χ' (τ x) = χ x
  /-- The complementary functions correspond. -/
  apply_compl_eq : ∀ x ∈ τ.source, ψ' (τ x) = ψ x

omit [IsManifold I ∞ N] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I M] [BoundarylessManifold I N]
  [CompactSpace N] in
/-- **The cut-off functions of an exchange**: `χ² + ψ² = 1` on both manifolds, they correspond on
the piece, `χ` has support there and `ψ` vanishes on a given compact part. -/
theorem exists_cutoffPair (hτ : IsFrameIdentification e f τ) {K : Set M} (hK : IsCompact K)
    (hKs : K ⊆ τ.source) :
    ∃ (χ ψ : M → ℝ) (χ' ψ' : N → ℝ), IsExchangePair I τ χ ψ χ' ψ' ∧
      (∀ x, ψ x ≠ 0 → x ∉ K) ∧ ∀ y, ψ' y ≠ 0 → y ∉ τ '' K := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨L, hL, hKL, hLs⟩ := exists_compact_between hK τ.open_source hKs
  obtain ⟨b, hb1, hb0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) I
    hK.isClosed hKL
  have hbs : tsupport b ⊆ τ.source :=
    (closure_minimal (fun x hx => by_contra fun h => Function.mem_support.1 hx (hb0 x h)) hL.isClosed).trans hLs
  obtain ⟨hb', hb's⟩ := contMDiff_indicator_comp_symm hτ.contMDiffOn_symm b.contMDiff hbs
  set b' := τ.target.indicator ((b : M → ℝ) ∘ τ.symm)
  have hS : ContDiff ℝ ∞ fun t : ℝ => Real.sin (Real.pi / 2 * t) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hC : ContDiff ℝ ∞ fun t : ℝ => Real.cos (Real.pi / 2 * t) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have heq : ∀ x ∈ τ.source, b' (τ x) = b x := fun x hx => by
    rw [show b' (τ x) = b (τ.symm (τ x)) from indicator_of_mem (τ.map_source hx) _, τ.left_inv hx]
  refine ⟨fun x => Real.sin (Real.pi / 2 * b x), fun x => Real.cos (Real.pi / 2 * b x),
    fun y => Real.sin (Real.pi / 2 * b' y), fun y => Real.cos (Real.pi / 2 * b' y),
    ⟨hS.comp_contMDiff b.contMDiff, hC.comp_contMDiff b.contMDiff, hS.comp_contMDiff hb',
      hC.comp_contMDiff hb',
      (tsupport_comp_subset (g := fun t : ℝ => Real.sin (Real.pi / 2 * t)) (by simp) _).trans hbs,
      (tsupport_comp_subset (g := fun t : ℝ => Real.sin (Real.pi / 2 * t)) (by simp) _).trans hb's,
      fun x => Real.sin_sq_add_cos_sq _, fun y => Real.sin_sq_add_cos_sq _,
      fun x hx => by simp only [heq x hx], fun x hx => by simp only [heq x hx]⟩,
    fun x hx hxK => hx ?_,
    fun y hy hyK => hy ?_⟩
  · show Real.cos _ = 0; rw [hb1.self_of_nhdsSet x hxK, mul_one, Real.cos_pi_div_two]
  · obtain ⟨x, hx, rfl⟩ := hyK
    show Real.cos _ = 0; rw [heq x (hKs hx), hb1.self_of_nhdsSet x hx, mul_one, Real.cos_pi_div_two]

end FarTopology.InstantonClosed
