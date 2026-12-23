/-
Regularity of solutions of elliptic equations on a closed manifold.
-/
import Canon.Lemmas.Analysis.EllipticTorus.InteriorGain
import Canon.Lemmas.Manifold.DifferentialOperator.LocalForm
import Canon.Lemmas.Manifold.EllipticGlobal.Estimate
import Canon.Lemmas.Manifold.EllipticGlobal.SmoothLimit
import Canon.Lemmas.Manifold.EllipticPatch.Synth

/-!
# Regularity

If sections `s j` converge in the size of order zero and their images under an elliptic operator
of order `m + 1` have, weakly, the limit of a sequence converging in the size of order `k`, then
the limit of `s j` is also the limit of a sequence converging in the size of order `k + m + 1`.

## Main results

* `EllipticPatch.Atlas.IsAdapted.exists_seq_of_weak`: regularity of weak solutions.
* `EllipticPatch.Atlas.IsAdapted.exists_seq_of_tendsto`: regularity of strong solutions.
-/

open Bundle Set Function Filter EllipticTorus Manifold
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V]

/-- Convergence to zero in a Sobolev norm is convergence of every coefficient. -/
theorem tendsto_apply_of_tendsto_sobNorm {β : Type*} {l : Filter β} {s : ℤ}
    {c : β → (ι → ℤ) → V} (h : Tendsto (fun j => sobNorm s (c j)) l (𝓝 0)) (p : ι → ℤ) :
    Tendsto (fun j => c j p) l (𝓝 0) := by
  refine squeeze_zero_norm' ((ENNReal.tendsto_nhds_zero.1 h 1 one_pos).mono fun j hj =>
    norm_le_of_sobNorm_le (ne_top_of_le_ne_top ENNReal.one_ne_top hj) le_rfl p) ?_
  simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).div_const (weight p ^ s)

/-- A difference of rapidly decreasing families decreases rapidly. -/
theorem kerNorm_sub_ne_top {r : ℕ} {b c : (ι → ℤ) → V} (hb : kerNorm r b ≠ ⊤)
    (hc : kerNorm r c ≠ ⊤) : kerNorm r (b - c) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hb, hc⟩) ?_
  rw [kerNorm, kerNorm, kerNorm, ← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun k => by
    rw [← mul_add]
    exact mul_le_mul' le_rfl enorm_sub_le

end EllipticTorus

namespace EllipticPatch

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M]
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

omit [IsManifold (𝓡 n) ∞ M] [CompactSpace M] in
/-- The coefficients of a difference of supported sections. -/
theorem Patch.coeffs_sub {e : Trivialization F (π F V)} [MemTrivializationAtlas e] {P : Patch n M}
    (he : P.chart.source ⊆ e.baseSet) {s t : contMDiffSections (𝓡 n) 𝕜 F V}
    (hs : P.SupportedIn s.1) (ht : P.SupportedIn t.1) :
    P.coeffs 𝕜 e (s - t).1 = P.coeffs 𝕜 e s.1 - P.coeffs 𝕜 e t.1 := by
  obtain ⟨K, hK, hKP, h1⟩ := hs
  obtain ⟨L, hL, hLP, h2⟩ := ht
  have hd : P.SupportedIn (s - t).1 := ⟨K ∪ L, hK.union hL, union_subset hKP hLP, fun x hx => by
    simp only [mem_union, not_or] at hx
    simp [h1 x hx.1, h2 x hx.2]⟩
  rw [eq_sub_iff_add_eq, ← P.coeffs_add he (s - t).2 hd t.2 ⟨L, hL, hLP, h2⟩]
  simp

variable {A : Atlas n M} (hA : A.Fits F V)
include hA

omit [IsManifold (𝓡 n) ∞ M] in
/-- The sizes of finite sums. -/
theorem Atlas.size_sum_le {β : Type*} (T : Finset β) (k : ℤ)
    (s : β → contMDiffSections (𝓡 n) 𝕜 F V) :
    A.size k (∑ b ∈ T, s b) ≤ ∑ b ∈ T, A.size k (s b) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have h0 : ∀ i, A.pieceCoeffs i (0 : contMDiffSections (𝓡 n) 𝕜 F V) = 0 := fun i => by
      have := Atlas.pieceCoeffs_sub hA i (0 : contMDiffSections (𝓡 n) 𝕜 F V) 0
      rwa [sub_self, sub_self] at this
    simp [Atlas.size, h0]
  | insert b T hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb]
    exact (Atlas.size_add_le hA _ _ _).trans (add_le_add le_rfl ih)

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F'] [FiniteDimensional 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, TopologicalSpace (W x)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [∀ x, Module ℝ (W x)]
  [FiberBundle F' W] [VectorBundle 𝕜 F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W (𝓡 n)]
  {m : ℕ} {D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}

omit hA in
/-- Interior regularity in one patch: the limit of the pieces of order zero has order
`k + m + 1`. -/
theorem Atlas.IsAdapted.exists_piece_limit (h : A.IsAdapted (m + 1) D) (i : Fin A.card) (k : ℕ)
    {s : ℕ → contMDiffSections (𝓡 n) 𝕜 F V}
    (hs : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N, A.size 0 (s a - s b) ≤ ε)
    {g : ℕ → contMDiffSections (𝓡 n) 𝕜 F' W}
    (hg : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N, A.size k (g a - g b) ≤ ε)
    (hweak : ∀ θ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯, tsupport θ ⊆ (A.patch i).chart.source → ∀ p,
      Tendsto (fun j => (A.patch i).coeffs 𝕜 (trivializationAt F' W (A.center i))
        (contMDiffSections.smulFun θ (D (s j) - g j)).1 p) atTop (𝓝 0)) :
    ∃ d : (Fin n → ℤ) → CoordSpace 𝕜 F, sobNorm ((k + (m + 1) : ℕ) : ℤ) d ≠ ⊤ ∧
      Tendsto (fun j => sobNorm 0 (A.pieceCoeffs i (s j) - d)) atTop (𝓝 0) := by
  classical
  obtain ⟨Q, hQ, hfr⟩ := h.frozen i
  set P := A.patch i
  set e := trivializationAt F V (A.center i)
  set e' := trivializationAt F' W (A.center i)
  have he : P.chart.source ⊆ e.baseSet := h.fits i
  have he' : P.chart.source ⊆ e'.baseSet := h.fits' i
  have hρ : tsupport (A.weight i) ⊆ P.chart.source := A.tsupport_subset i
  have hρK : IsCompact (P.chart '' tsupport (A.weight i)) :=
    (isClosed_tsupport _).isCompact.image_of_continuousOn (P.chart.continuousOn.mono hρ)
  obtain ⟨ψ, θ, hψd, hθd, hψN, hθN, hψ1, hgain⟩ := Q.exists_cutoff_gain P.chart.open_target
    hρK.isClosed (by rintro _ ⟨x, hx, rfl⟩; exact P.chart.map_source (hρ hx)) P.target_subset
  -- the cut-offs of the torus as functions on the manifold
  have pull : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ P.chart.target →
      ∃ f : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯, tsupport f ⊆ P.chart.source ∧ P.chartFun f = φ := by
    intro φ hφ hφt
    have hφc : HasCompactSupport φ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport φ)
      fun y hy => ⟨fun l => (P.target_subset (hφt hy) l (mem_univ l)).1.le,
        fun l => (P.target_subset (hφt hy) l (mem_univ l)).2.le⟩
    obtain ⟨f, hf⟩ := exists_patchFunction P hφ hφc hφt
    obtain ⟨ζ, hζ1, hζ⟩ := exists_cutoff_eq_one (n := n)
      ((hφc.image_of_continuousOn (P.chart.continuousOn_symm.mono hφt))).isClosed
      P.chart.open_source (by rintro _ ⟨y, hy, rfl⟩; exact P.chart.map_target (hφt hy))
    refine ⟨ζ * f, (tsupport_mul_subset_left (f := ⇑ζ) (g := ⇑f)).trans hζ, funext fun y => ?_⟩
    by_cases hy : y ∈ P.chart.target
    · rw [Patch.chartFun, indicator_of_mem hy]
      show ζ (P.chart.symm y) * f (P.chart.symm y) = φ y
      rw [hf _ (P.chart.map_target hy), P.chart.right_inv hy]
      by_cases h0 : φ y = 0
      · simp [h0]
      · rw [hζ1 _ ⟨y, subset_tsupport φ h0, rfl⟩, one_mul]
    · rw [Patch.chartFun, indicator_of_notMem hy,
        image_eq_zero_of_notMem_tsupport fun h => hy (hφt h)]
  obtain ⟨Ψ, hΨ, hΨψ⟩ := pull ψ hψd hψN
  obtain ⟨Θ, hΘ, hΘθ⟩ := pull θ hθd hθN
  -- a cut-off equal to one near all of them
  obtain ⟨U, hU, hLU, hUP⟩ := normal_exists_closure_subset
    ((isClosed_tsupport Θ).union (isClosed_tsupport (A.weight i))) P.chart.open_source
    (union_subset hΘ hρ)
  obtain ⟨θ₀, hθ₀1, hθ₀⟩ := exists_cutoff_eq_one (n := n) (isClosed_closure (s := U))
    P.chart.open_source hUP
  set u : ℕ → contMDiffSections (𝓡 n) 𝕜 F V := fun j => contMDiffSections.smulFun θ₀ (s j)
  have hu : ∀ j, P.SupportedIn (u j).1 := fun j => supportedIn_smulFun P θ₀ hθ₀ _
  set c : ℕ → (Fin n → ℤ) → CoordSpace 𝕜 F := fun j => P.coeffs 𝕜 e (u j).1
  have hcfin : ∀ j l, sobNorm l (c j) ≠ ⊤ := fun j l =>
    P.sobNorm_coeffs_ne_top he (u j).2 (hu j) l
  obtain ⟨C₀, hC₀, hcut⟩ := h.cutoff i θ₀ hθ₀ 0
  obtain ⟨cl, hcl, -, hclim⟩ := exists_tendsto_of_cauchy (0 : ℤ) (fun j => hcfin j 0) fun ε hε => by
    obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ≥0∞, 0 < δ ∧ C₀ * δ ≤ ε := by
      refine ⟨ε / (C₀ + 1), ENNReal.div_pos hε.ne' (ENNReal.add_ne_top.2 ⟨hC₀, ENNReal.one_ne_top⟩),
        (mul_le_mul' le_self_add le_rfl).trans ENNReal.mul_div_le⟩
    obtain ⟨N, hN⟩ := hs δ hδ
    refine ⟨N, fun a ha b hb => ?_⟩
    rw [← Patch.coeffs_sub he (hu a) (hu b), ← map_sub]
    exact (hcut _).trans ((mul_le_mul' le_rfl (hN a ha b hb)).trans hδε)
  -- the image after the cut-off `θ`
  have hDu : ∀ j, P.SupportedIn (D (u j)).1 := fun j => ⟨tsupport θ₀,
    (isClosed_tsupport _).isCompact, hθ₀, fun x hx => apply_eq_zero_of_notMem
      h.isDifferentialOperator (isClosed_tsupport _)
      (fun y hy => by simp [u, image_eq_zero_of_notMem_tsupport hy]) hx⟩
  have himage : ∀ j, conv (scalarKer (CoordSpace 𝕜 F') (cutKer θ)) (Q.apply (c j)) =
      P.coeffs 𝕜 e' (contMDiffSections.smulFun Θ (D (s j))).1 := by
    intro j
    have hloc : contMDiffSections.smulFun Θ (D (s j)) = contMDiffSections.smulFun Θ (D (u j)) := by
      refine Subtype.ext (funext fun x => ?_)
      by_cases hx : x ∈ tsupport Θ
      · have h0 : (D (u j - s j)).1 x = 0 :=
          h.isDifferentialOperator.apply_eq_zero_of_eventuallyEq <| by
            filter_upwards [hU.mem_nhds (hLU (Or.inl hx))] with y hy
            simp [u, hθ₀1 y (subset_closure hy)]
        rw [map_sub, Submodule.coe_sub, Pi.sub_apply, sub_eq_zero] at h0
        simp [h0]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    rw [hloc, P.coeffs_smulFun he' hΘ (hDu j), hΘθ, ← hfr _ (hu j)]
  obtain ⟨C₁, hC₁, hcut'⟩ := h.cutoff' i Θ hΘ k
  have hsg : ∀ j, P.SupportedIn (contMDiffSections.smulFun Θ (g j)).1 := fun j =>
    supportedIn_smulFun P Θ hΘ _
  obtain ⟨dg, hdg, hdgp, -⟩ := exists_tendsto_of_cauchy (k : ℤ)
    (fun j => P.sobNorm_coeffs_ne_top he' (contMDiffSections.smulFun Θ (g j)).2 (hsg j) k)
    fun ε hε => by
      obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ≥0∞, 0 < δ ∧ C₁ * δ ≤ ε := by
        refine ⟨ε / (C₁ + 1), ENNReal.div_pos hε.ne'
          (ENNReal.add_ne_top.2 ⟨hC₁, ENNReal.one_ne_top⟩),
          (mul_le_mul' le_self_add le_rfl).trans ENNReal.mul_div_le⟩
      obtain ⟨N, hN⟩ := hg δ hδ
      refine ⟨N, fun a ha b hb => ?_⟩
      rw [← Patch.coeffs_sub he' (hsg a) (hsg b), ← map_sub]
      exact (hcut' _).trans ((mul_le_mul' le_rfl (hN a ha b hb)).trans hδε)
  -- the image of the limit
  have hord : -((m + 1 : ℕ) : ℤ) + (Q.order : ℤ) = 0 := by rw [hQ]; simp
  have hcube : tsupport θ ⊆ openCube (Fin n) := hθN.trans P.target_subset
  have hkθ := kerNorm_scalarKer_ne_top (V := CoordSpace 𝕜 F')
    (kerNorm_cutKer_ne_top hcube hθd (-((m + 1 : ℕ) : ℤ)).natAbs)
  have hlim : conv (scalarKer _ (cutKer θ)) (Q.apply cl) = dg := by
    funext p
    have happ : Tendsto (fun j => sobNorm (-((m + 1 : ℕ) : ℤ))
        (Q.apply (c j) - Q.apply cl)) atTop (𝓝 0) :=
      Q.tendsto_sobNorm_apply_sub (fun j => by rw [hord]; exact hcfin j 0) (by rwa [hord])
        (by rwa [hord])
    have h1 : Tendsto (fun j => (conv (scalarKer _ (cutKer θ)) (Q.apply (c j)) -
        conv (scalarKer _ (cutKer θ)) (Q.apply cl)) p) atTop (𝓝 0) := by
      refine tendsto_apply_of_tendsto_sobNorm (s := -((m + 1 : ℕ) : ℤ))
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (show Tendsto (fun j => kerNorm (-((m + 1 : ℕ) : ℤ)).natAbs
            (scalarKer (CoordSpace 𝕜 F') (cutKer θ)) *
              sobNorm (-((m + 1 : ℕ) : ℤ)) (Q.apply (c j) - Q.apply cl)) atTop (𝓝 0) by
            simpa using ENNReal.Tendsto.const_mul happ (Or.inr hkθ)) (fun _ => bot_le)
          fun j => ?_) p
      rw [← conv_sub hkθ (Q.sobNorm_apply_ne_top (by rw [hord]; exact hcfin j 0))
        (Q.sobNorm_apply_ne_top (by rwa [hord]))]
      exact sobNorm_conv_le _ _ _
    have h2 : Tendsto (fun j => P.coeffs 𝕜 e' (contMDiffSections.smulFun Θ (D (s j))).1 p) atTop
        (𝓝 (dg p)) := by
      have := (hweak Θ hΘ p).add (hdgp p)
      rw [zero_add] at this
      refine this.congr fun j => ?_
      rw [map_sub, Patch.coeffs_sub he' (supportedIn_smulFun P Θ hΘ _) (hsg j), Pi.sub_apply,
        sub_add_cancel]
    simp only [Pi.sub_apply, himage] at h1
    have h3 := h2.sub h1
    simp only [sub_sub_cancel, sub_zero] at h3
    exact tendsto_nhds_unique tendsto_const_nhds h3
  have hd : sobNorm ((k + (m + 1) : ℕ) : ℤ) (conv (scalarKer _ (cutKer ψ)) cl) ≠ ⊤ := by
    have := hgain 0 k cl hcl (by rwa [hlim])
    rwa [hQ, show (k : ℤ) + ((m + 1 : ℕ) : ℤ) = ((k + (m + 1) : ℕ) : ℤ) by push_cast; ring] at this
  -- back to the weight
  have hψc : tsupport ψ ⊆ openCube (Fin n) := hψN.trans P.target_subset
  obtain ⟨-, -, -, hρc⟩ := P.tsupport_chartFun_subset hρ
  set kρ := scalarKer (CoordSpace 𝕜 F) (cutKer (P.chartFun (A.weight i)))
  set kψ := scalarKer (CoordSpace 𝕜 F) (cutKer ψ)
  have hkρ : ∀ r, kerNorm r kρ ≠ ⊤ := fun r =>
    kerNorm_scalarKer_ne_top (kerNorm_cutKer_ne_top hρc (P.contDiff_chartFun hρ) r)
  have hkψ : ∀ r, kerNorm r kψ ≠ ⊤ := fun r =>
    kerNorm_scalarKer_ne_top (kerNorm_cutKer_ne_top hψc hψd r)
  refine ⟨conv kρ (conv kψ cl), sobNorm_conv_ne_top (hkρ _) hd, ?_⟩
  have hpiece : ∀ j, A.pieceCoeffs i (s j) = conv kρ (conv kψ (c j)) := by
    intro j
    have e1 : A.piece i (s j) = contMDiffSections.smulFun (A.weight i)
        (contMDiffSections.smulFun Ψ (u j)) := by
      refine Subtype.ext (funext fun x => ?_)
      by_cases hx : x ∈ tsupport (A.weight i)
      · have hΨ1 : Ψ x = 1 := by
          rw [← P.chartFun_chart (hρ hx), hΨψ]
          exact (hψ1 _ ⟨x, hx, rfl⟩).eq_of_nhds
        simp [Atlas.piece, u, hΨ1, hθ₀1 x (subset_closure (hLU (Or.inr hx)))]
      · simp [Atlas.piece, image_eq_zero_of_notMem_tsupport hx]
    rw [Atlas.pieceCoeffs, e1, P.coeffs_smulFun he hρ (supportedIn_smulFun P Ψ hΨ _),
      P.coeffs_smulFun he hΨ (hu j), hΨψ]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun j => kerNorm (0 : ℤ).natAbs kρ *
        (kerNorm (0 : ℤ).natAbs kψ * sobNorm 0 (c j - cl))) atTop (𝓝 0) by
      simpa using ENNReal.Tendsto.const_mul
        (ENNReal.Tendsto.const_mul hclim (Or.inr (hkψ 0))) (Or.inr (hkρ 0)))
    (fun _ => bot_le) fun j => ?_
  rw [hpiece, ← conv_sub (hkρ _) (sobNorm_conv_ne_top (hkψ _) (hcfin j 0))
    (sobNorm_conv_ne_top (hkψ _) hcl), ← conv_sub (hkψ _) (hcfin j 0) hcl]
  exact (sobNorm_conv_le _ _ _).trans (mul_le_mul' le_rfl (sobNorm_conv_le _ _ _))

omit hA in
/-- **Regularity of weak solutions.** -/
theorem Atlas.IsAdapted.exists_seq_of_weak (h : A.IsAdapted (m + 1) D)
    (hspread : ∀ (i : Fin A.card) (θ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯),
      tsupport θ ⊆ (A.patch i).chart.source → ∀ l : ℕ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
        ∀ s : contMDiffSections (𝓡 n) 𝕜 F V, A.size l (contMDiffSections.smulFun θ s) ≤
          C * sobNorm l ((A.patch i).coeffs 𝕜 (trivializationAt F V (A.center i))
            (contMDiffSections.smulFun θ s).1))
    (k : ℕ) {s : ℕ → contMDiffSections (𝓡 n) 𝕜 F V}
    (hs : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N, A.size 0 (s a - s b) ≤ ε)
    {g : ℕ → contMDiffSections (𝓡 n) 𝕜 F' W}
    (hg : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N, A.size k (g a - g b) ≤ ε)
    (hweak : ∀ (i : Fin A.card) (θ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯),
      tsupport θ ⊆ (A.patch i).chart.source → ∀ p,
      Tendsto (fun j => (A.patch i).coeffs 𝕜 (trivializationAt F' W (A.center i))
        (contMDiffSections.smulFun θ (D (s j) - g j)).1 p) atTop (𝓝 0)) :
    ∃ w : ℕ → contMDiffSections (𝓡 n) 𝕜 F V,
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N,
        A.size ((k + (m + 1) : ℕ) : ℤ) (w a - w b) ≤ ε) ∧
      Tendsto (fun j => A.size 0 (w j - s j)) atTop (𝓝 0) := by
  classical
  set K : ℕ := k + (m + 1)
  choose d hd hdlim using fun i => h.exists_piece_limit i k hs hg (hweak i)
  choose r hr hrlim using fun i => exists_seq_tendsto_of_sobNorm (hd i)
  choose ζ hζ1 hζ using fun i => exists_cutoff_eq_one (n := n)
    (isClosed_tsupport (A.weight i)) (A.patch i).chart.open_source (A.tsupport_subset i)
  choose η hη1 hη using fun i => exists_cutoff_eq_one (n := n)
    (isClosed_tsupport (ζ i)) (A.patch i).chart.open_source (hζ i)
  let e := fun i => trivializationAt F V (A.center i)
  let syn : ∀ (i : Fin A.card) (c : (Fin n → ℤ) → CoordSpace 𝕜 F), (∀ r, kerNorm r c ≠ ⊤) →
      contMDiffSections (𝓡 n) 𝕜 F V := fun i c hc =>
    ⟨(A.patch i).synth 𝕜 (e i) (ζ i) c, (A.patch i).contMDiff_synth (h.fits i) (hζ i) hc⟩
  -- the synthesised sections are bounded by their families
  have bound : ∀ i (l : ℕ), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (b c : (Fin n → ℤ) → CoordSpace 𝕜 F)
      (hb : ∀ r, kerNorm r b ≠ ⊤) (hc : ∀ r, kerNorm r c ≠ ⊤),
      A.size l (syn i b hb - syn i c hc) ≤ C * sobNorm l (b - c) := by
    intro i l
    obtain ⟨C₁, hC₁, hsp⟩ := hspread i (η i) (hη i) l
    obtain ⟨C₂, hC₂, hsy⟩ := (A.patch i).exists_sobNorm_coeffs_synth_le
      (𝕜 := 𝕜) (V := V) (e := e i) (h.fits i) (hζ i) l
    refine ⟨C₁ * C₂, ENNReal.mul_ne_top hC₁ hC₂, fun b c hb hc => ?_⟩
    have hv : (syn i b hb - syn i c hc).1 = (A.patch i).synth 𝕜 (e i) (ζ i) (b - c) := by
      rw [(A.patch i).synth_sub (h.fits i) (hb 0) (hc 0)]
      rfl
    have hself : contMDiffSections.smulFun (η i) (syn i b hb - syn i c hc) =
        syn i b hb - syn i c hc := smulFun_eq_self fun x => by
      by_cases hx : x ∈ tsupport (ζ i)
      · exact Or.inl (hη1 i x hx)
      · rw [hv]
        exact Or.inr ((A.patch i).synth_eq_zero (h.fits i) _ (image_eq_zero_of_notMem_tsupport hx))
    have := hsp (syn i b hb - syn i c hc)
    rw [hself, hv] at this
    exact this.trans ((mul_le_mul' le_rfl (hsy _ fun r => kerNorm_sub_ne_top (hb r) (hc r))).trans_eq
      (mul_assoc _ _ _).symm)
  choose C hC hbound using bound
  refine ⟨fun j => ∑ i, syn i (r i j) (hr i j), ?_, ?_⟩
  · intro ε hε
    set C' : ℝ≥0∞ := (∑ i, C i K) + 1
    have hC' : C' ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun i _ => hC i K,
      ENNReal.one_ne_top⟩
    have hδ : 0 < ε / C' / 2 := ENNReal.half_pos (ENNReal.div_pos hε.ne' hC').ne'
    choose N hN using fun i => eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 (hrlim i) _ hδ)
    refine ⟨Finset.univ.sup N, fun a ha b hb => ?_⟩
    rw [← Finset.sum_sub_distrib]
    calc A.size (K : ℤ) (∑ i, (syn i (r i a) (hr i a) - syn i (r i b) (hr i b)))
        ≤ ∑ i, C i K * (ε / C') := (Atlas.size_sum_le h.fits _ _ _).trans
          (Finset.sum_le_sum fun i _ => (hbound i K _ _ (hr i a) (hr i b)).trans (mul_le_mul' le_rfl <| by
            rw [show r i a - r i b = (d i - r i b) - (d i - r i a) by abel,
              ← ENNReal.add_halves (ε / C')]
            exact (sobNorm_sub_le _ _ _).trans (add_le_add
              (hN i b ((Finset.le_sup (Finset.mem_univ i)).trans hb))
              (hN i a ((Finset.le_sup (Finset.mem_univ i)).trans ha)))))
      _ ≤ ε := by
          rw [← Finset.sum_mul]
          exact (mul_le_mul' le_self_add le_rfl).trans ENNReal.mul_div_le
  · have hp : ∀ i j r, kerNorm r (A.pieceCoeffs i (s j)) ≠ ⊤ := fun i j r =>
      kerNorm_ne_top_of_sobNorm ((A.patch i).sobNorm_coeffs_ne_top (h.fits i) (A.piece i (s j)).2
        (supportedIn_smulFun _ _ (A.tsupport_subset i) _) _)
    have hps : ∀ i j, A.piece i (s j) = syn i (A.pieceCoeffs i (s j)) (hp i j) := fun i j =>
      Subtype.ext ((A.patch i).synth_coeffs (h.fits i)
        (supportedIn_smulFun _ _ (A.tsupport_subset i) _) fun x => by
          by_cases hx : x ∈ tsupport (A.weight i)
          · exact Or.inl (hζ1 i x hx)
          · exact Or.inr (by simp [image_eq_zero_of_notMem_tsupport hx])).symm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun j => ∑ i, C i 0 * (sobNorm (K : ℤ) (d i - r i j) +
          sobNorm 0 (A.pieceCoeffs i (s j) - d i))) atTop (𝓝 0) by
        simpa [K] using tendsto_finsetSum Finset.univ fun i _ =>
          ENNReal.Tendsto.const_mul ((hrlim i).add (hdlim i)) (Or.inr (hC i 0)))
      (fun _ => bot_le) fun j => ?_
    show A.size 0 (∑ i, syn i (r i j) (hr i j) - s j) ≤ _
    conv_lhs => rw [← A.sum_piece (s j), ← Finset.sum_sub_distrib]
    refine (Atlas.size_sum_le h.fits _ _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [hps]
    refine (hbound i 0 _ _ (hr i j) (hp i j)).trans (mul_le_mul' le_rfl ?_)
    rw [show r i j - A.pieceCoeffs i (s j) =
      -((d i - r i j) + (A.pieceCoeffs i (s j) - d i)) by abel, sobNorm_neg]
    exact (sobNorm_add_le _ _ _).trans (add_le_add (sobNorm_mono (by positivity) _) le_rfl)

omit hA in
/-- **Regularity of solutions.** -/
theorem Atlas.IsAdapted.exists_seq_of_tendsto (h : A.IsAdapted (m + 1) D)
    (hspread : ∀ (i : Fin A.card) (θ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯),
      tsupport θ ⊆ (A.patch i).chart.source → ∀ l : ℕ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
        ∀ s : contMDiffSections (𝓡 n) 𝕜 F V, A.size l (contMDiffSections.smulFun θ s) ≤
          C * sobNorm l ((A.patch i).coeffs 𝕜 (trivializationAt F V (A.center i))
            (contMDiffSections.smulFun θ s).1))
    (k : ℕ) {s : ℕ → contMDiffSections (𝓡 n) 𝕜 F V}
    (hs : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N, A.size 0 (s a - s b) ≤ ε)
    {g : ℕ → contMDiffSections (𝓡 n) 𝕜 F' W}
    (hg : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N, A.size k (g a - g b) ≤ ε)
    (hlim : Tendsto (fun j => A.size 0 (D (s j) - g j)) atTop (𝓝 0)) :
    ∃ w : ℕ → contMDiffSections (𝓡 n) 𝕜 F V,
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N,
        A.size ((k + (m + 1) : ℕ) : ℤ) (w a - w b) ≤ ε) ∧
      Tendsto (fun j => A.size 0 (w j - s j)) atTop (𝓝 0) := by
  refine h.exists_seq_of_weak hspread k hs hg fun i θ hθ p => ?_
  obtain ⟨C, hC, hcut⟩ := h.cutoff' i θ hθ 0
  refine tendsto_apply_of_tendsto_sobNorm (s := 0) (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa using ENNReal.Tendsto.const_mul hlim (Or.inr hC))
    (fun _ => bot_le) fun j => hcut _) p

end EllipticPatch
