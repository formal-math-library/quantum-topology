import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.SameSide
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.GapCharts
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.StraightBlend

/-!
# Straight fillings

A sheet that is an angle of the level near the cylinders of the handles is capped straight: the
blends of height, suture function and sheet give a piece with the same sets, a filling with the
same side and signs, and the straight cap, whose piece has the band rim of width one.

## Main results

* `Canon.Sutured.IsFilling.exists_straightCap`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
variable {ι : N → M} {γ : ℝ → M} {P P₁ : Piece N} {Q Q₁ : Piece M} {φ : N → ℂ}
  {e : N → ℂ × ℝ → M} {τ θ : N → ℝ → ℝ} {F G H : M → ℝ} {ψ : M → ℂ}

namespace IsStraightBlend

variable (h : IsStraightBlend ι γ P Q φ e τ θ F G H ψ)
include h

/-- The height of the filling of a blend has the side of the filling. -/
private theorem height_nonneg_iff (m : M) : 0 ≤ H m ↔ 0 ≤ Q.height m := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, (h.height_filling m).1, eq_comm, (h.height_filling m).2,
    eq_comm]

/-- Off the charts the edge of the filling is the image of the edge of the piece. -/
private theorem exists_edge_point (hQ : IsFilling ι γ P Q) {m : M} (hm : H m = 0)
    (hmW : m ∉ ⋃ x ∈ P.filled, e x '' wideBox) : ∃ y, P.height y = 0 ∧ ι y = m := by
  have hm0 := (h.height_filling m).2.1 hm
  obtain ⟨y, hy, rfl⟩ : m ∈ ι '' P.side := by
    by_contra hn
    obtain ⟨x, hx, hxm⟩ := h.cover m ⟨show 0 ≤ Q.height m from hm0.ge, hn⟩
    exact hmW (mem_iUnion₂.2 ⟨x, hx, image_mono handleBox_subset_wideBox hxm⟩)
  refine ⟨y, not_not.1 fun hne => ?_, rfl⟩
  exact (hQ.height_pos_image (lt_of_le_of_ne hy fun h => hne h.symm)).ne' hm0

/-- A point of the edge of the filling where the suture function is small is off the charts. -/
private theorem notMem_wide {m : M} (hm : H m = 0) (hle : |G m| ≤ 1) :
    m ∉ ⋃ x ∈ P.filled, e x '' wideBox := fun hmW => by
  obtain ⟨x, hx, q, hq, rfl⟩ := mem_iUnion₂.1 hmW
  obtain ⟨-, -, hG, hH, -⟩ := h.formulas x hx q hq
  rw [hH] at hm
  rw [hG] at hle
  exact (cappedHeight_pos (h.chart x hx).1.isHandleProfile hle).ne' hm

/-- The signs of the suture functions on the edge of the filling. -/
private theorem sign_filling (hQ : IsFilling ι γ P Q) {m : M} (hm : Q.height m = 0) :
    (0 < G m ↔ 0 < Q.sign m) ∧ (G m = 0 ↔ Q.sign m = 0) := by
  by_cases hmS : m ∈ ι '' P.side
  · obtain ⟨y, hy, rfl⟩ := hmS
    have hy0 : P.height y = 0 := not_not.1 fun hne =>
      (hQ.height_pos_image (lt_of_le_of_ne hy fun h => hne h.symm)).ne' hm
    obtain ⟨h1, h2⟩ := hQ.sign y hy0 hm
    rw [(h.sign_piece y hy0).1, (h.sign_piece y hy0).2]
    exact ⟨h1, h2⟩
  · obtain ⟨x, hx, q, hq, rfl⟩ := h.cover m ⟨show 0 ≤ Q.height m from hm.ge, hmS⟩
    have hc := (h.chart x hx).1
    have hq1 : ‖q.1‖ < 1 := not_le.1 fun hge => hmS ((hc.mem_side q hq).2 hge)
    have h0 := (hc.mem_edge_iff hq).1 hm
    obtain ⟨hsp, hsn⟩ := hc.sign_cap q hq hq1 h0
    have hq2 : q.2 ≠ 0 := fun h' => by
      rw [handleHeight, h'] at h0
      linarith [sq_nonneg ‖q.1‖, hc.isHandleProfile.one_lt 0 (by norm_num)]
    rw [(h.formulas x hx q (handleBox_subset_wideBox hq)).2.2.1, hsp]
    exact ⟨Iff.rfl, iff_of_false hq2 hsn⟩

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

/-- The piece of a blend. -/
private theorem exists_piece (hQ : IsFilling ι γ P Q) :
    ∃ P₁ : Piece N, P.HasSameSets P₁ ∧
      ∀ y ∈ P.side, P₁.height =ᶠ[𝓝 y] F ∘ ι ∧ P₁.sign =ᶠ[𝓝 y] G ∘ ι := by
  obtain ⟨U, hU, hPU, hιo, hιs, -⟩ := hQ.exists_nhds
  obtain ⟨κ, Nκ, hκs, hNκ, hNκS, hκ1, hκU, hκI⟩ :=
    exists_cutoff_of_isCompact (E := EuclideanSpace ℝ (Fin 3)) P.isCompact_side hU hPU
  set h₁ : N → ℝ := fun y => κ y • F (ι y) + (1 - κ y) * P.height y
  set s₁ : N → ℝ := fun y => κ y • G (ι y) + (1 - κ y) * P.sign y
  have hsm : ∀ {f : M → ℝ} {p : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ p →
        ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => κ y • f (ι y) + (1 - κ y) * p y := fun {f p} hf hp =>
    (contMDiff_of_tsupport fun y hy => hκs.contMDiffAt.smul ((hf.comp_contMDiffOn hιs).contMDiffAt
      (hU.mem_nhds (hκU (tsupport_smul_subset_left _ _ hy))))).add
      ((contMDiff_const.sub hκs).mul hp)
  have hnear : ∀ y ∈ P.side, h₁ =ᶠ[𝓝 y] F ∘ ι ∧ s₁ =ᶠ[𝓝 y] G ∘ ι := fun y hy =>
    ⟨eventually_of_mem (hNκ.mem_nhds (hNκS hy)) fun a ha => by simp [h₁, hκ1 a ha],
      eventually_of_mem (hNκ.mem_nhds (hNκS hy)) fun a ha => by simp [s₁, hκ1 a ha]⟩
  have hh₁ : ∀ y, (0 < h₁ y ↔ 0 < P.height y) ∧ (h₁ y = 0 ↔ P.height y = 0) := fun y => by
    by_cases hy : y ∈ P.side
    · rw [(hnear y hy).1.eq_of_nhds]
      exact h.height_piece y hy
    · have h2 : P.height y < 0 := not_le.1 hy
      have h1 : h₁ y < 0 := by
        rcases (hκI y).1.eq_or_lt with h' | h'
        · simp only [h₁, ← h', zero_smul, sub_zero, one_mul, zero_add]
          exact h2
        · have hyU := hκU (subset_tsupport _ (Function.mem_support.2 h'.ne'))
          exact add_neg_of_neg_of_nonpos (smul_neg_of_pos_of_neg h'
              (h.height_neg _ fun ⟨b, hb, hbe⟩ =>
                hy (injOn_iff_injective.2 hιo.injective (hPU hb) hyU hbe ▸ hb)))
            (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hκI y).2) h2.le)
      exact ⟨iff_of_false h1.le.not_gt h2.le.not_gt, iff_of_false h1.ne h2.ne⟩
  have hside : {y | 0 ≤ h₁ y} = {y | 0 ≤ P.height y} := Set.ext fun y => by
    show 0 ≤ h₁ y ↔ 0 ≤ P.height y
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, (hh₁ y).1, eq_comm, (hh₁ y).2, eq_comm]
  have hsig : ∀ y, P.height y = 0 → s₁ y = G (ι y) := fun y hy =>
    (hnear y (show 0 ≤ P.height y from hy.ge)).2.eq_of_nhds
  have hsut : {y | h₁ y = 0 ∧ s₁ y = 0} = {y | P.height y = 0 ∧ P.sign y = 0} :=
    Set.ext fun y => by
      show h₁ y = 0 ∧ s₁ y = 0 ↔ P.height y = 0 ∧ P.sign y = 0
      rw [(hh₁ y).2]
      exact and_congr_right fun hy => by rw [hsig y hy, (h.sign_piece y hy).2]
  refine ⟨{ height := h₁
            sign := s₁
            filled := P.filled
            isCompactSide := ⟨hsm h.contMDiff.1 P.isCompactSide.contMDiff, fun y hy => ?_,
              hside ▸ P.isCompactSide.isCompact⟩
            contMDiff_sign := hsm h.contMDiff.2.1 P.contMDiff_sign
            transverse := fun y hy hle => ?_
            isConnected := hside ▸ P.isConnected
            filled_subset := hsut ▸ P.filled_subset
            filled_components := hsut ▸ P.filled_components },
    Piece.HasSameSets.of_side_eq hside (fun y hy => ?_) rfl, hnear⟩
  · have hy0 := (hh₁ y).2.1 hy
    rw [(hnear y (show 0 ≤ P.height y from hy0.ge)).1.mfderiv_eq]
    exact h.regular y hy0
  · have hy0 := (hh₁ y).2.1 hy
    obtain ⟨h1, h2⟩ := hnear y (show 0 ≤ P.height y from hy0.ge)
    rw [Filter.EventuallyEq.mfderiv_eq (f₁ := fun a => (h₁ a, s₁ a))
      (f := (fun m => (F m, G m)) ∘ ι) (h1.prodMk h2)]
    exact h.transverse y hy0 (hsig y hy0 ▸ hle)
  · show (0 < s₁ y ↔ _) ∧ (s₁ y = 0 ↔ _)
    rw [hsig y hy]
    exact h.sign_piece y hy

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- The filling of a blend. -/
private theorem exists_filling (hQ : IsFilling ι γ P Q) :
    ∃ Q₁ : Piece M, Q₁.height = H ∧ Q₁.sign = G ∧ Q₁.filled = ∅ := by
  obtain ⟨U, hU, hPU, -, hιs, hιd⟩ := hQ.exists_nhds
  have hιm : ∀ y, P.height y = 0 → MDifferentiableAt (𝓡 3) (𝓡 3) ι y ∧
      Bijective (mfderiv (𝓡 3) (𝓡 3) ι y) := fun y hy =>
    have hyU : y ∈ U := hPU (show 0 ≤ P.height y from hy.ge)
    ⟨(hιs.contMDiffAt (hU.mem_nhds hyU)).mdifferentiableAt (by simp), hιd y hyU⟩
  refine ⟨{ height := H
            sign := G
            filled := ∅
            isCompactSide := ⟨h.contMDiff.2.2.1, fun m hm => ?_,
              Q.isCompactSide.isCompact.of_isClosed_subset
                (isClosed_le continuous_const h.contMDiff.2.2.1.continuous)
                fun m hm => (h.height_nonneg_iff m).1 hm⟩
            contMDiff_sign := h.contMDiff.2.1
            transverse := fun m hm hle => ?_
            isConnected := by
              rw [show {m | 0 ≤ H m} = {m | 0 ≤ Q.height m} from Set.ext h.height_nonneg_iff]
              exact Q.isConnected
            filled_subset := empty_subset _
            filled_components := fun _ h => absurd h (notMem_empty _) }, rfl, rfl, rfl⟩
  · by_cases hmW : m ∈ ⋃ x ∈ P.filled, e x '' wideBox
    · obtain ⟨x, hx, q, hq, rfl⟩ := mem_iUnion₂.1 hmW
      obtain ⟨hc, -, hcs, -, hb⟩ := h.chart x hx
      have hwide : IsOpen wideBox := isOpen_ball.prod isOpen_Ioo
      refine (mfderiv_comp_bijective_iff
        ((hcs.contMDiffAt (hwide.mem_nhds hq)).mdifferentiableAt (by simp))
        (h.contMDiff.2.2.1.mdifferentiable (by simp) _) (hb q hq)).2.1 ?_
      rw [Filter.EventuallyEq.mfderiv_eq (f₁ := H ∘ e x) (f := cappedHeight (τ x))
        (eventually_of_mem (hwide.mem_nhds hq) fun r hr => (h.formulas x hx r hr).2.2.2.1),
        mfderiv_eq_fderiv]
      exact fderiv_cappedHeight_ne_zero hc.isHandleProfile hq.2
        ((h.formulas x hx q hq).2.2.2.1 ▸ hm)
    · obtain ⟨y, hy, rfl⟩ := h.exists_edge_point hQ hm hmW
      rw [(h.eventuallyEq _ hmW).mfderiv_eq]
      exact (mfderiv_comp_bijective_iff (hιm y hy).1 (h.contMDiff.1.mdifferentiable (by simp) _)
        (hιm y hy).2).2.1 (h.regular y hy)
  · have hmW := h.notMem_wide hm hle
    obtain ⟨y, hy, rfl⟩ := h.exists_edge_point hQ hm hmW
    rw [Filter.EventuallyEq.mfderiv_eq ((h.eventuallyEq _ hmW).prodMk (EventuallyEq.refl _ G))]
    exact (mfderiv_comp_bijective_iff (hιm y hy).1
      ((h.contMDiff.1.prodMk_space h.contMDiff.2.1).mdifferentiable (by simp) _)
      (hιm y hy).2).1.1 (h.transverse y hy hle)

variable (hQ : IsFilling ι γ P Q) (hPP : P.HasSameSets P₁)
  (hnear : ∀ y ∈ P.side, P₁.height =ᶠ[𝓝 y] F ∘ ι ∧ P₁.sign =ᶠ[𝓝 y] G ∘ ι)
  (hH : Q₁.height = H) (hG : Q₁.sign = G)
include hQ hPP

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- The filling of a blend is one of its piece, with the same charts. -/
private theorem isFilling (h0 : Q₁.filled = ∅)
    (hnear : ∀ y ∈ P.side, P₁.height =ᶠ[𝓝 y] F ∘ ι ∧ P₁.sign =ᶠ[𝓝 y] G ∘ ι)
    (hH : Q₁.height = H) (hG : Q₁.sign = G) :
    IsFilling ι γ P₁ Q₁ ∧ ∀ x ∈ P.filled, IsHandleChart ι γ P₁ Q₁ x (e x) (τ x) := by
  obtain ⟨U, hU, hPU, hιo, hιs, hιd⟩ := hQ.exists_nhds
  have hside : Q₁.side = Q.side := Set.ext fun m => by
    show 0 ≤ Q₁.height m ↔ _
    rw [hH]
    exact h.height_nonneg_iff m
  have hchart : ∀ x ∈ P.filled, IsHandleChart ι γ P₁ Q₁ x (e x) (τ x) := fun x hx => by
    have hc := (h.chart x hx).1
    refine ⟨hc.contMDiffOn, hc.isOpenEmbedding, hc.bijective,
      by rw [hPP.filled_eq]; exact hc.circle, by rw [hPP.side_eq]; exact hc.mem_side,
      fun q hq y hy hye => ?_, hc.axis, hc.core, hc.isHandleProfile,
      by rw [hside]; exact hc.mem_filling, fun q hq hq1 h0 => ?_⟩
    · rw [hPP.edge_eq] at hy
      rw [hPP.sign_pos_iff hy, hPP.sign_eq_zero_iff hy]
      exact hc.sign_edge q hq y hy hye
    · obtain ⟨h1, h2⟩ := h.sign_filling hQ ((hc.mem_edge_iff hq).2 h0)
      rw [hG, h1, ne_eq, h2]
      exact hc.sign_cap q hq hq1 h0
  refine ⟨⟨h0, hQ.continuous_core, hQ.periodic_core, fun s => hPP.side_eq ▸ hQ.core_notMem s,
    ⟨U, hU, hPP.side_eq ▸ hPU, hιo, hιs, hιd⟩, by rw [hPP.side_eq, hside]; exact hQ.subset,
    ⟨e, τ, ?_, ?_, ?_, ?_⟩, fun y hy _ => ?_⟩, hchart⟩
  · rw [hPP.filled_eq]; exact hchart
  · rw [hPP.filled_eq]
    exact fun x hx y hy => ⟨(h.const x hx y hy).1, (h.const x hx y hy).2.1⟩
  · rw [hPP.filled_eq]
    exact fun x hx y hy hne => (h.disjoint x hx y hy hne).mono
      (image_mono handleBox_subset_wideBox) (image_mono handleBox_subset_wideBox)
  · rw [hside, hPP.side_eq, hPP.filled_eq]
    exact h.cover
  · rw [hG, (hnear y (hPP.side_eq.subset (show 0 ≤ P₁.height y from
      (show P₁.height y = 0 from hy).ge))).2.eq_of_nhds]
    exact ⟨Iff.rfl, Iff.rfl⟩

include hnear hH hG

omit [T2Space N] in
/-- The extended sheet is a sheet of the filling of a blend. -/
private theorem isSheet [IsManifold (𝓡 3) ∞ M] (hφ : P.IsSheet φ) (h0 : Q₁.filled = ∅) :
    Q₁.IsSheet ψ := by
  obtain ⟨U, hU, hPU, -, hιs, hιd⟩ := hQ.exists_nhds
  have hι : ∀ y ∈ P.side, MDifferentiableAt (𝓡 3) (𝓡 3) ι y ∧
      Bijective (mfderiv (𝓡 3) (𝓡 3) ι y) := fun y hy =>
    ⟨(hιs.contMDiffAt (hU.mem_nhds (hPU hy))).mdifferentiableAt (by simp), hιd y (hPU hy)⟩
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun m => (ψ m).im :=
    Complex.imCLM.contDiff.contMDiff.comp h.contMDiff.2.2.2
  have hwide : IsOpen wideBox := isOpen_ball.prod isOpen_Ioo
  have hin : ∀ m, 0 ≤ H m → m ∉ ι '' P.side → m ∈ ⋃ x ∈ P.filled, e x '' wideBox :=
    fun m hm hmS => by
      obtain ⟨x, hx, hxm⟩ := h.cover m ⟨(h.height_nonneg_iff m).1 hm, hmS⟩
      exact mem_iUnion₂.2 ⟨x, hx, image_mono handleBox_subset_wideBox hxm⟩
  have hφ₁ := hPP.isSheet hφ
  have hedge : ∀ y, P.height y = 0 → ι y ∉ (⋃ x ∈ P.filled, e x '' wideBox) → ψ (ι y) = 1 →
      H ∘ ι =ᶠ[𝓝 y] P₁.height ∧ G ∘ ι =ᶠ[𝓝 y] P₁.sign ∧
        (fun m => (ψ m).im) ∘ ι =ᶠ[𝓝 y] (fun a => (φ a).im) := fun y hy hyW h1 => by
    have hys : y ∈ P.side := show 0 ≤ P.height y from hy.ge
    exact ⟨((h.eventuallyEq _ hyW).comp_tendsto (hι y hys).1.continuousAt).trans
        (hnear y hys).1.symm, (hnear y hys).2.symm,
      (h.eventuallyEq_sheet y hys (h.apply_image y hys ▸ h1) hyW).fun_comp Complex.im⟩
  refine ⟨h.contMDiff.2.2.2, fun m hm => ?_, fun m hm h1 => ?_, fun m hm h1 => ?_,
    fun m hm hs h1 => ?_, fun m hm => absurd (h0 ▸ hm) (notMem_empty m)⟩
  · rw [hH] at hm
    by_cases hmS : m ∈ ι '' P.side
    · obtain ⟨y, hy, rfl⟩ := hmS
      rw [h.apply_image y hy]
      exact hφ.norm_eq_one y hy
    · obtain ⟨x, hx, q, hq, rfl⟩ := mem_iUnion₂.1 (hin m hm hmS)
      rw [(h.formulas x hx q hq).2.2.2.2]
      exact Circle.norm_coe _
  · rw [hH] at hm
    by_cases hmW : m ∈ ⋃ x ∈ P.filled, e x '' wideBox
    · obtain ⟨x, hx, q, hq, rfl⟩ := mem_iUnion₂.1 hmW
      obtain ⟨-, hθ, hcs, -, hb⟩ := h.chart x hx
      rw [(h.formulas x hx q hq).2.2.2.2, Circle.coe_eq_one] at h1
      refine (mfderiv_comp_bijective_iff
        ((hcs.contMDiffAt (hwide.mem_nhds hq)).mdifferentiableAt (by simp))
        (him.mdifferentiable (by simp) _) (hb q hq)).2.1 ?_
      rw [Filter.EventuallyEq.mfderiv_eq (f₁ := (fun m => (ψ m).im) ∘ e x)
        (f := fun r : ℂ × ℝ => Real.sin (θ x r.2))
        (eventually_of_mem (hwide.mem_nhds hq) fun r hr => by
          simp [(h.formulas x hx r hr).2.2.2.2, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]),
        mfderiv_eq_fderiv]
      have hd : HasFDerivAt (fun r : ℂ × ℝ => Real.sin (θ x r.2))
          ((Real.cos (θ x q.2) * deriv (θ x) q.2) • ContinuousLinearMap.snd ℝ ℂ ℝ) q :=
        ((Real.hasDerivAt_sin _).comp q.2
          (hθ.contDiff.differentiable (by simp) q.2).hasDerivAt).comp_hasFDerivAt q
            hasFDerivAt_snd
      rw [hd.fderiv]
      intro hz
      have hz' := DFunLike.congr_fun hz ((0 : ℂ), (1 : ℝ))
      have hcos : Real.cos (θ x q.2) = 1 := by
        have := congrArg Complex.re (congrArg ((↑) : Circle → ℂ) h1)
        rwa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Circle.coe_one, Complex.one_re] at this
      change Real.cos (θ x q.2) * deriv (θ x) q.2 * 1 = 0 at hz'
      rw [hcos, one_mul, mul_one] at hz'
      exact (hθ.deriv_pos q.2 (abs_lt.1 (hθ.abs_lt_half_of_eq_one h1))).ne' hz'
    · obtain ⟨y, hy, rfl⟩ : m ∈ ι '' P.side := not_not.1 fun hn => hmW (hin m hm hn)
      refine (mfderiv_comp_bijective_iff (hι y hy).1 (him.mdifferentiable (by simp) _)
        (hι y hy).2).2.1 ?_
      rw [Filter.EventuallyEq.mfderiv_eq (f₁ := (fun m => (ψ m).im) ∘ ι)
        (f := fun a => (φ a).im)
        ((h.eventuallyEq_sheet y hy (h.apply_image y hy ▸ h1) hmW).fun_comp Complex.im)]
      exact hφ.regular y hy (h.apply_image y hy ▸ h1)
  · rw [hH] at hm
    have hmW : m ∉ ⋃ x ∈ P.filled, e x '' wideBox := fun hmW => by
      obtain ⟨x, hx, q, hq, rfl⟩ := mem_iUnion₂.1 hmW
      obtain ⟨hc, hθ, -⟩ := h.chart x hx
      rw [(h.formulas x hx q hq).2.2.2.2, Circle.coe_eq_one] at h1
      rw [(h.formulas x hx q hq).2.2.2.1] at hm
      exact (cappedHeight_pos hc.isHandleProfile
        (by linarith [hθ.abs_lt_half_of_eq_one h1] : |q.2| ≤ 1)).ne' hm
    obtain ⟨y, hy, rfl⟩ := h.exists_edge_point hQ hm hmW
    have hys : y ∈ P.side := show 0 ≤ P.height y from hy.ge
    obtain ⟨e1, -, e3⟩ := hedge y hy hmW h1
    rw [hH]
    refine (mfderiv_comp_bijective_iff (hι y hys).1
      ((h.contMDiff.2.2.1.prodMk_space him).mdifferentiable (by simp) _) (hι y hys).2).1.1 ?_
    rw [Filter.EventuallyEq.mfderiv_eq (f₁ := (fun a => (H a, (ψ a).im)) ∘ ι)
      (f := fun a => (P₁.height a, (φ a).im)) (e1.prodMk e3)]
    exact hφ₁.transverse y ((hPP.height_eq_zero_iff y).2 hy) (h.apply_image y hys ▸ h1)
  · rw [hH] at hm
    rw [hG] at hs
    have hmW := h.notMem_wide hm (by rw [hs, abs_zero]; exact zero_le_one)
    obtain ⟨y, hy, rfl⟩ := h.exists_edge_point hQ hm hmW
    have hys : y ∈ P.side := show 0 ≤ P.height y from hy.ge
    obtain ⟨e1, e2, e3⟩ := hedge y hy hmW h1
    rw [hH, hG]
    refine (mfderiv_comp_bijective_iff (hι y hys).1
      ((h.contMDiff.2.2.1.prodMk_space (h.contMDiff.2.1.prodMk_space him)).mdifferentiable
        (by simp) _) (hι y hys).2).1.1 ?_
    rw [Filter.EventuallyEq.mfderiv_eq (f₁ := (fun a => (H a, G a, (ψ a).im)) ∘ ι)
      (f := fun a => (P₁.height a, P₁.sign a, (φ a).im)) (e1.prodMk (e2.prodMk e3))]
    exact hφ₁.transverse_sutures y ((hPP.height_eq_zero_iff y).2 hy)
      ((hnear y hys).2.eq_of_nhds.trans hs) (h.apply_image y hys ▸ h1)

end IsStraightBlend

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

omit [T2Space N] in
/-- The piece of a blend has the band rim of width one. -/
private theorem IsStraightBlend.hasBandRim [T2Space M] [IsManifold (𝓡 3) ∞ M]
    (h : IsStraightBlend ι γ P Q φ e τ θ F G H ψ) (hQ : IsFilling ι γ P Q)
    (hPP : P.HasSameSets P₁)
    (hnear : ∀ y ∈ P.side, P₁.height =ᶠ[𝓝 y] F ∘ ι ∧ P₁.sign =ᶠ[𝓝 y] G ∘ ι) :
    P₁.HasBandRim φ := by
  have : Nonempty N := P.isConnected.nonempty.to_type
  obtain ⟨U, hU, hPU, hιo, hιs, hιd⟩ := hQ.exists_nhds
  have hinj : InjOn ι U := injOn_iff_injective.2 hιo.injective
  set B : Set N := {z ∈ P₁.edge | |P₁.sign z| ≤ 1}
  have hBs : ∀ z ∈ B, z ∈ P.side := fun z hz => hPP.side_eq.subset
    (show 0 ≤ P₁.height z from (show P₁.height z = 0 from hz.1).ge)
  have hwide : IsOpen wideBox := isOpen_ball.prod isOpen_Ioo
  have hbx : ∀ q ∈ sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1, q ∈ handleBox := fun q hq =>
    ⟨mem_ball_zero_iff.2 (by rw [mem_sphere_zero_iff_norm.1 hq.1]; norm_num),
      Icc_subset_Ioo (by norm_num) (by norm_num) hq.2⟩
  have hbw : handleBox ⊆ wideBox := handleBox_subset_wideBox
  have hval : ∀ x ∈ P.filled, ∀ q ∈ wideBox, ∀ z ∈ P.side, ι z = e x q →
      P₁.height z = ‖q.1‖ ^ 2 - 1 ∧ P₁.sign z = q.2 ∧ φ z = Circle.exp (θ x q.2) :=
    fun x hx q hq z hz hze => by
      obtain ⟨-, hF, hG, -, hψ⟩ := h.formulas x hx q hq
      rw [(hnear z hz).1.eq_of_nhds, (hnear z hz).2.eq_of_nhds, comp_apply, comp_apply, hze,
        ← h.apply_image z hz, hze]
      exact ⟨hF, hG, hψ⟩
  have hin : ∀ x ∈ P.filled, ∀ z ∈ B, ι z ∈ e x '' wideBox →
      ι z ∈ e x '' (sphere 0 1 ×ˢ Icc (-1) 1) := fun x hx z hz ⟨q, hq, hqz⟩ => by
    obtain ⟨h1, h2, -⟩ := hval x hx q hq z (hBs z hz) hqz.symm
    have hn : ‖q.1‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
      (sub_eq_zero.1 (h1.symm.trans hz.1))
    exact ⟨q, ⟨mem_sphere_zero_iff_norm.2 hn, abs_le.1 (h2 ▸ hz.2)⟩, hqz⟩
  have hcircle : ∀ x ∈ P.filled, ι x ∈ e x '' (sphere 0 1 ×ˢ Icc (-1) 1) := fun x hx => by
    obtain ⟨q, hq, hqx⟩ := (h.chart x hx).1.circle.ge
      (mem_image_of_mem ι (mem_connectedComponentIn hx))
    exact ⟨q, ⟨hq.1, by rw [mem_singleton_iff.1 hq.2]; norm_num⟩, hqx⟩
  refine ⟨1, one_pos, le_rfl, fun x hx => ?_, fun y hy => ?_⟩
  · rw [hPP.filled_eq] at hx
    obtain ⟨hc, hθ, hcs, hemb, -⟩ := h.chart x hx
    refine ⟨θ x, hθ.monotone.monotoneOn _, hθ.contDiff.continuous.continuousOn,
      by rw [hθ.eq_of_le _ (by norm_num)]; exact hθ.ne_one.1,
      by rw [hθ.eq_of_ge _ (by norm_num)]; exact hθ.ne_one.2.2, fun z hz => ?_⟩
    have hO : IsOpen (e x '' wideBox) := by
      rw [← range_domRestrict]
      exact hemb.isOpen_range
    have hcyl : IsClosed (e x '' (sphere 0 1 ×ˢ Icc (-1) 1)) :=
      (((isCompact_sphere _ _).prod isCompact_Icc).image_of_continuousOn
        (hcs.continuousOn.mono fun q hq => hbw (hbx q hq))).isClosed
    have hxB : x ∈ B := ⟨(hPP.height_eq_zero_iff x).2 (P.filled_subset hx).1, by
      rw [show P₁.sign x = 0 from (hPP.sutures_eq.ge (P.filled_subset hx)).2, abs_zero]
      exact zero_le_one⟩
    have hcylO : e x '' (sphere 0 1 ×ˢ Icc (-1) 1) ⊆ e x '' wideBox :=
      image_mono fun q hq => hbw (hbx q hq)
    have hsub : ι z ∈ e x '' wideBox := by
      by_contra hzO
      obtain ⟨w, hw, hw1, hw2⟩ := isPreconnected_connectedComponentIn
        (U ∩ ι ⁻¹' (e x '' wideBox)) (U ∩ ι ⁻¹' (e x '' (sphere 0 1 ×ˢ Icc (-1) 1))ᶜ)
        (hιs.continuousOn.isOpen_inter_preimage hU hO)
        (hιs.continuousOn.isOpen_inter_preimage hU hcyl.isOpen_compl)
        (fun w hw => by
          have hwU := hPU (hBs w (connectedComponentIn_subset _ _ hw))
          by_cases h : ι w ∈ e x '' wideBox
          · exact .inl ⟨hwU, h⟩
          · exact .inr ⟨hwU, fun h' => h (hcylO h')⟩)
        ⟨x, mem_connectedComponentIn hxB, hPU (hBs x hxB), hcylO (hcircle x hx)⟩
        ⟨z, hz, hPU (hBs z (connectedComponentIn_subset _ _ hz)), fun h => hzO (hcylO h)⟩
      exact hw2.2 (hin x hx w (connectedComponentIn_subset _ _ hw) hw1.2)
    obtain ⟨q, hq, hqz⟩ := hsub
    obtain ⟨-, h2, h3⟩ := hval x hx q hq z (hBs z (connectedComponentIn_subset _ _ hz)) hqz.symm
    rw [h2, h3]
  · have hyP : P.IsParallelToFilled φ y := hPP.isParallelToFilled_iff.1 hy
    obtain ⟨x, hx, p, hp, hpy⟩ := (h.parallel y hyP.1).1 hyP
    have hys : y ∈ P.side := show 0 ≤ P.height y from (show P.height y = 0 from hyP.1.1).ge
    obtain ⟨-, h2, h3⟩ := hval x hx p hp y hys hpy.symm
    have h1 : φ y = 1 := hyP.1.2
    rw [h3, Circle.coe_eq_one] at h1
    have ht := (h.chart x hx).2.1.abs_lt_half_of_eq_one h1
    have hyB : y ∈ B :=
      ⟨(hPP.height_eq_zero_iff y).2 hyP.1.1, by rw [h2]; linarith⟩
    set g : M → N := invFunOn ι U
    have hg : ∀ a ∈ U, g (ι a) = a := fun a ha => hinj.leftInvOn_invFunOn ha
    have hpt : ∀ m ∈ e x '' (sphere 0 1 ×ˢ Icc (-1) 1), g m ∈ B ∧ m ∈ ι '' U := by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨z, hz, hze, -⟩ := (h.chart x hx).1.exists_edge_point hU hPU hιo (hbx q hq)
        (mem_sphere_zero_iff_norm.1 hq.1)
      have hzs : z ∈ P.side := show 0 ≤ P.height z from (show P.height z = 0 from hz).ge
      rw [← hze, hg z (hPU hzs)]
      refine ⟨⟨(hPP.height_eq_zero_iff z).2 hz, ?_⟩, mem_image_of_mem ι (hPU hzs)⟩
      rw [(hval x hx q (hbw (hbx q hq)) z hzs hze).2.1]
      exact abs_le.2 hq.2
    have hgc : ContinuousOn g (e x '' (sphere 0 1 ×ˢ Icc (-1) 1)) := fun m hm => by
      obtain ⟨a, ha, rfl⟩ := (hpt m hm).2
      exact (map_nhds_and_contMDiffAt_invFunOn hU hιs hinj ha
        (hιd a ha)).2.continuousAt.continuousWithinAt
    have hpre : IsPreconnected (g '' (e x '' (sphere 0 1 ×ˢ Icc (-1) 1))) :=
      (((isConnected_sphere (by simp) (0 : ℂ) zero_le_one).prod
        (isConnected_Icc (by norm_num : (-1 : ℝ) ≤ 1))).isPreconnected.image _
          ((h.chart x hx).1.continuousOn.mono hbx)).image _ hgc
    have hmem : ∀ a ∈ P.side, ι a ∈ e x '' (sphere 0 1 ×ˢ Icc (-1) 1) →
        a ∈ g '' (e x '' (sphere 0 1 ×ˢ Icc (-1) 1)) := fun a ha ham =>
      ⟨ι a, ham, hg a (hPU ha)⟩
    exact ⟨x, hPP.filled_eq.symm ▸ hx, hpre.subset_connectedComponentIn
      (hmem x (show 0 ≤ P.height x from (P.filled_subset hx).1.ge) (hcircle x hx))
      (show g '' (e x '' (sphere 0 1 ×ˢ Icc (-1) 1)) ⊆ B from
        image_subset_iff.2 fun m hm => (hpt m hm).1)
      (hmem y hys (hin x hx y hyB ⟨p, hp, hpy⟩))⟩

variable [T2Space M] [IsManifold (𝓡 3) ∞ M]

/-- A sheet that is an angle of the level near the cylinders of the handles is capped straight,
by a piece with the same sets and a filling with the same side and signs. -/
theorem IsFilling.exists_straightCap (hQ : IsFilling ι γ P Q) {φ : N → ℂ} (hφ : P.IsSheet φ)
    {e : N → ℂ × ℝ → M} {τ θ : N → ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hch : ∀ x ∈ P.filled, IsHandleChart ι γ P Q x (e x) (τ x) ∧ IsStraightAngle (θ x) ∧
      ∀ y ∈ P.side, ∀ p ∈ handleBox, ‖p.1‖ < 1 + ρ → ι y = e x p →
        φ y = Circle.exp (θ x p.2))
    (hconst : ∀ x ∈ P.filled, ∀ y ∈ connectedComponentIn P.filled x,
      e y = e x ∧ τ y = τ x ∧ θ y = θ x)
    (hdisj : ∀ x ∈ P.filled, ∀ y ∈ P.filled, y ∉ connectedComponentIn P.filled x →
      Disjoint (e x '' handleBox) (e y '' handleBox))
    (hcov : ∀ y ∈ Q.side \ ι '' P.side, ∃ x ∈ P.filled, y ∈ e x '' handleBox)
    (hpar : ∀ y ∈ P.rim φ,
      P.IsParallelToFilled φ y ↔ ∃ x ∈ P.filled, ι y ∈ e x '' handleBox) :
    ∃ (P₁ : Piece N) (Q₁ : Piece M) (ψ : M → ℂ), Piece.HasSameSets P P₁ ∧
      P₁.HasBandRim φ ∧ IsStraightCap ι γ P₁ φ Q₁ ψ ∧ Q₁.side = Q.side ∧
      ∀ x ∈ Q.edge, (0 < Q₁.sign x ↔ 0 < Q.sign x) ∧ (Q₁.sign x = 0 ↔ Q.sign x = 0) := by
  obtain ⟨e', F, G, H, ψ, h⟩ := hQ.exists_straightBlend hφ hρ hch hconst hdisj hcov hpar
  obtain ⟨P₁, hPP, hnear⟩ := h.exists_piece hQ
  obtain ⟨Q₁, hH, hG, h0⟩ := h.exists_filling hQ
  obtain ⟨hfill, hchart⟩ := h.isFilling hQ hPP h0 hnear hH hG
  have hside : Q₁.side = Q.side := Set.ext fun m => by
    show 0 ≤ Q₁.height m ↔ _
    rw [hH]
    exact h.height_nonneg_iff m
  refine ⟨P₁, Q₁, ψ, hPP, h.hasBandRim hQ hPP hnear,
    ⟨hfill, hPP.isSheet hφ, h.isSheet hQ hPP hnear hH hG hφ h0,
      fun y hy => h.apply_image y (hPP.side_eq.subset hy), e', τ, θ, 1, one_pos,
      ?_, ?_, ?_, ?_, fun y hy hno => ?_, fun y hy => ?_⟩, hside, fun m hm => ?_⟩
  · rw [hPP.filled_eq, hPP.side_eq]
    intro x hx
    obtain ⟨-, hθ, hcs, hemb, hb⟩ := h.chart x hx
    refine ⟨hchart x hx, hθ, hcs, hemb, hb, fun q hq => ?_⟩
    obtain ⟨hm, hF, hG', hH', hψ⟩ := h.formulas x hx q hq
    refine ⟨hm, hH ▸ hH', by rw [one_mul, hG]; exact hG', hψ, fun y hy hye => ?_⟩
    rw [(hnear y hy).1.eq_of_nhds, (hnear y hy).2.eq_of_nhds, comp_apply, comp_apply, hye,
      one_mul]
    exact ⟨hF, hG'⟩
  · rw [hPP.filled_eq]; exact h.const
  · rw [hPP.filled_eq]; exact h.disjoint
  · rw [hPP.filled_eq, hPP.side_eq, hside]
    intro m hm
    obtain ⟨x, hx, hxm⟩ := h.cover m hm
    exact ⟨x, hx, image_mono handleBox_subset_wideBox hxm⟩
  · rw [hPP.filled_eq] at hno
    have hys := hPP.side_eq.subset hy
    rw [hH, hG, (hnear y hys).1.eq_of_nhds, (hnear y hys).2.eq_of_nhds,
      (h.eventuallyEq (ι y) fun hW => by
        obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 hW
        exact hno x hx hxy).eq_of_nhds]
    exact ⟨rfl, rfl⟩
  · rw [hPP.isParallelToFilled_iff, hPP.filled_eq]
    exact h.parallel y (hPP.rim_eq φ ▸ hy)
  · rw [hG]
    exact h.sign_filling hQ hm

end Canon.Sutured

end
