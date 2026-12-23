/-
The local models of the shadow of a relative band germ: arcs, crossings, ends.
-/
import Canon.Lemmas.Skein.Fibred.ShadowDiagram
import Canon.Lemmas.Skein.RelFibred.Collared
import Canon.Lemmas.Skein.RelFibred.Curves

/-!
# The shadow of a relative band germ: local models

Let `p : W → F` be a smoothly fibred map with a section from an oriented three-manifold to a
surface with boundary, and let a relative band germ have regular shadows.  This file shows that
the union of the shadows of its centre lines has the local models of a link diagram on the
surface: it is an arc near a point of the interior of the surface which is not a crossing, a
transverse crossing at a double point, and the end of an arc at the shadow of an end of a
rectangle, provided that over the collars there are only the collars.

The first two are statements on curves of a surface through a point, proved once for a set `K`
which near the point consists of the points of one curve, or of two: the curves of the system
enter through a compactness argument only.

## Main results

* `Skein.RelFibred.isArcAt_of_curve`, `Skein.RelFibred.isCrossingAt_of_curves`: a set which
  near a point is a curve with nonzero velocity is an arc there; a set which near a point is the
  union of two transverse curves is a crossing there.
* `Skein.RelFibred.IsRelBandGerm.isCompact_shadow`: the shadow is compact.
* `Skein.RelFibred.IsRelBandGerm.exists_isOpen_forall_near`: the parameters of the points with
  shadow near a point are near the parameters of the points over it.
* `Skein.RelFibred.IsRelBandGerm.isArcAt_shadow`,
  `Skein.RelFibred.IsRelBandGerm.isCrossingAt_shadow`,
  `Skein.RelFibred.IsRelBandGerm.isEndAt_shadow`: the three local models.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred SurfaceDiagram Diagram

/-! ### Curves on a surface -/

section Curves

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {K : Set F}
  {e κ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {α β : ℝ → F} {s s' : ℝ}

/-- **A curve is an arc.**  Let `α` be a curve on a surface which, read in a smooth chart `e`,
is smooth near the parameter `s` with nonzero velocity there.  If a subset `K` of the surface
contains the points of `α` of parameter near `s` and, near `α s`, consists only of points of `α`
with parameters arbitrarily near `s`, then `K` is an arc near `α s`. -/
theorem isArcAt_of_curve (he : IsSmoothChart (𝓡 2) e) (hs : α s ∈ e.source)
    (hc : ContinuousAt α s) (hsm : ∀ᶠ t in 𝓝 s, ContDiffAt ℝ ∞ (fun t => e (α t)) t)
    (hT : deriv (fun t => e (α t)) s ≠ 0) (hαK : ∀ᶠ t in 𝓝 s, α t ∈ K)
    (hcol : ∀ δ : ℝ, 0 < δ → ∀ᶠ q in 𝓝 (α s), q ∈ K → ∃ t, |t - s| < δ ∧ α t = q) :
    IsArcAt K (α s) := by
  set γ₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => e (α t) with hγ₁
  -- a line across the curve
  set N : EuclideanSpace ℝ (Fin 2) := !₂[-(deriv γ₁ s 1), deriv γ₁ s 0] with hN
  set γ₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => γ₁ s + (t - s) • N with hγ₂
  have hγ : γ₁ s = γ₂ s := by simp [hγ₂]
  have hγ₂sm : ContDiff ℝ ∞ γ₂ :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)
  have hγ₂d : deriv γ₂ s = N := by
    have h1 : HasDerivAt (fun t : ℝ => (t - s) • N) ((1 : ℝ) • N) s :=
      ((hasDerivAt_id s).sub_const s).smul_const N
    have h2 := h1.const_add (γ₁ s)
    rw [one_smul] at h2
    exact h2.deriv
  have hdet : planeDet (deriv γ₁ s) (deriv γ₂ s) ≠ 0 := by
    rw [hγ₂d]
    intro h0
    apply hT
    have h1 : deriv γ₁ s 0 * deriv γ₁ s 0 + deriv γ₁ s 1 * deriv γ₁ s 1 = 0 := by
      simpa [planeDet, hN] using h0
    ext k
    fin_cases k
    · change deriv γ₁ s 0 = 0
      nlinarith [mul_self_nonneg (deriv γ₁ s 0), mul_self_nonneg (deriv γ₁ s 1)]
    · change deriv γ₁ s 1 = 0
      nlinarith [mul_self_nonneg (deriv γ₁ s 0), mul_self_nonneg (deriv γ₁ s 1)]
  obtain ⟨κ, hκ, hκsm⟩ := exists_isCrossingChart he hsm
    (Eventually.of_forall fun t => hγ₂sm.contDiffAt) hs hγ hdet
  obtain ⟨r, hr, huniq⟩ := hκ.exists_forall_eq
  obtain ⟨ρ, hρ, hsrc⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ a : ℝ, |a| < ρ → α (s + a) ∈ e.source ∧
      α (s + a) ∈ K := by
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1
      ((hc.eventually (e.open_source.mem_nhds hs)).and hαK)
    exact ⟨ρ, hρ, fun a ha => hball (by rw [Real.dist_eq]; simpa using ha)⟩
  set δ : ℝ := min r ρ with hδdef
  have hδ : 0 < δ := lt_min hr hρ
  obtain ⟨V, hVsub, hVo, hyV⟩ := mem_nhds_iff.1 (hcol δ hδ)
  set U : Set F := V ∩ (κ.source ∩ κ ⁻¹' {x | |x 0| < δ ∧ |x 1| < δ}) with hU
  have hUo : IsOpen U := hVo.inter (κ.isOpen_inter_preimage (isOpen_plane_box δ))
  refine isArcAt_iff.2 ⟨κ.restrOpen U hUo, hκsm.restrOpen U hUo, ?_, hκ.apply_self,
    fun q hq => ?_⟩
  · rw [κ.restrOpen_source]
    refine ⟨hκ.mem_source, hyV, hκ.mem_source, ?_⟩
    rw [mem_preimage, hκ.apply_self]
    exact ⟨by simpa using hδ, by simpa using hδ⟩
  · rw [κ.restrOpen_source] at hq
    obtain ⟨hqκ, hqV, -, hq0, hq1⟩ := hq
    change q ∈ K ↔ κ q 1 = 0
    constructor
    · intro hqK
      obtain ⟨t, ht, rfl⟩ := hVsub hqV hqK
      have heq : e (α t) = cornerMap γ₁ γ₂ s s (EuclideanSpace.single 0 (t - s)) := by
        rw [cornerMap_of_apply_one_eq_zero hγ (by simp)]
        simp [hγ₁]
      rw [huniq (EuclideanSpace.single 0 (t - s))
        (by simpa using ht.trans_le (min_le_left _ _)) (by simpa using hr) _ hqκ heq]
      simp
    · intro h1
      have heq := hκ.apply_eq q hqκ
      rw [cornerMap_of_apply_one_eq_zero hγ h1] at heq
      obtain ⟨hmem, hK⟩ := hsrc (κ q 0) (hq0.trans_le (min_le_right _ _))
      rw [e.injOn (hκ.source_subset hqκ) hmem heq]
      exact hK

/-- **Two transverse curves are a crossing.**  Let `α` and `β` be two curves on a surface through
the point `α s = β s'`, and let `κ` be smooth corner coordinates there for the two curves read in
a chart `e`.  If a subset `K` of the surface contains the points of `α` and `β` of parameters
near `s` and `s'` and, near the point, consists only of points of `α` with parameters
arbitrarily near `s` and of points of `β` with parameters arbitrarily near `s'`, then `K` is a
transverse crossing at the point, and the pair of opposite corners on which the product of the
two corner coordinates has the sign of the determinant of the two velocities is a pair of
opposite corners of this crossing. -/
theorem isCrossingAt_of_curves (hαβ : α s = β s') (hcα : ContinuousAt α s)
    (hcβ : ContinuousAt β s') (hαK : ∀ᶠ t in 𝓝 s, α t ∈ K) (hβK : ∀ᶠ t in 𝓝 s', β t ∈ K)
    (hκ : IsCrossingChart e (fun t => e (α t)) (fun t => e (β t)) s s' (α s) κ)
    (hκsm : IsSmoothChart (𝓡 2) κ)
    (hd : planeDet (deriv (fun t => e (α t)) s) (deriv (fun t => e (β t)) s') ≠ 0)
    (hcol : ∀ δ : ℝ, 0 < δ → ∀ᶠ q in 𝓝 (α s), q ∈ K →
      (∃ t, |t - s| < δ ∧ α t = q) ∨ ∃ t, |t - s'| < δ ∧ β t = q) :
    IsCrossingAt K (α s)
      ((fun q => 0 < κ q 0 * (planeDet (deriv (fun t => e (α t)) s)
        (deriv (fun t => e (β t)) s') * κ q 1) : F → Prop) : Filter.Germ (𝓝 (α s)) Prop) := by
  set γ₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => e (α t) with hγ₁
  set γ₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => e (β t) with hγ₂
  have hγ : γ₁ s = γ₂ s' := by
    change e (α s) = e (β s')
    rw [hαβ]
  set d : ℝ := planeDet (deriv γ₁ s) (deriv γ₂ s') with hd'
  have hs : α s ∈ e.source := hκ.source_subset hκ.mem_source
  have hs' : β s' ∈ e.source := hαβ ▸ hs
  obtain ⟨r, hr, huniq⟩ := hκ.exists_forall_eq
  have hnear : ∀ {γ : ℝ → F} {u : ℝ}, ContinuousAt γ u → γ u ∈ e.source →
      (∀ᶠ t in 𝓝 u, γ t ∈ K) → ∃ ρ : ℝ, 0 < ρ ∧ ∀ a : ℝ, |a| < ρ → γ (u + a) ∈ e.source ∧
        γ (u + a) ∈ K := by
    intro γ u hγc hγu hγK
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1
      ((hγc.eventually (e.open_source.mem_nhds hγu)).and hγK)
    exact ⟨ρ, hρ, fun a ha => hball (by rw [Real.dist_eq]; simpa using ha)⟩
  obtain ⟨ρ₁, hρ₁, hsrc₁⟩ := hnear hcα hs hαK
  obtain ⟨ρ₂, hρ₂, hsrc₂⟩ := hnear hcβ hs' hβK
  set δ : ℝ := min r (min ρ₁ ρ₂) with hδdef
  have hδ : 0 < δ := lt_min hr (lt_min hρ₁ hρ₂)
  have hδr : δ ≤ r := min_le_left _ _
  have hδ₁ : δ ≤ ρ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₂ : δ ≤ ρ₂ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨V, hVsub, hVo, hyV⟩ := mem_nhds_iff.1 (hcol δ hδ)
  set U : Set F := V ∩ (κ.source ∩ κ ⁻¹' {x | |x 0| < δ ∧ |x 1| < δ}) with hU
  have hUo : IsOpen U := hVo.inter (κ.isOpen_inter_preimage (isOpen_plane_box δ))
  have hmem : α s ∈ (κ.restrOpen U hUo).source := by
    rw [κ.restrOpen_source]
    refine ⟨hκ.mem_source, hyV, hκ.mem_source, ?_⟩
    rw [mem_preimage, hκ.apply_self]
    exact ⟨by simpa using hδ, by simpa using hδ⟩
  -- in the corner coordinates the set is the union of the two axes
  have hK : ∀ q ∈ (κ.restrOpen U hUo).source, (q ∈ K ↔ κ q 0 = 0 ∨ κ q 1 = 0) := by
    intro q hq
    rw [κ.restrOpen_source] at hq
    obtain ⟨hqκ, hqV, -, hq0, hq1⟩ := hq
    constructor
    · intro hqK
      rcases hVsub hqV hqK with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · right
        have heq : e (α t) = cornerMap γ₁ γ₂ s s' (EuclideanSpace.single 0 (t - s)) := by
          rw [cornerMap_of_apply_one_eq_zero hγ (by simp)]
          simp [hγ₁]
        rw [huniq (EuclideanSpace.single 0 (t - s)) (by simpa using ht.trans_le hδr)
          (by simpa using hr) _ hqκ heq]
        simp
      · left
        have heq : e (β t) = cornerMap γ₁ γ₂ s s' (EuclideanSpace.single 1 (t - s')) := by
          rw [cornerMap_of_apply_zero_eq_zero (by simp)]
          simp [hγ₂]
        rw [huniq (EuclideanSpace.single 1 (t - s')) (by simpa using hr)
          (by simpa using ht.trans_le hδr) _ hqκ heq]
        simp
    · rintro (h0 | h1)
      · have heq := hκ.apply_eq q hqκ
        rw [cornerMap_of_apply_zero_eq_zero h0] at heq
        obtain ⟨hm, hmK⟩ := hsrc₂ (κ q 1) (hq1.trans_le hδ₂)
        rw [e.injOn (hκ.source_subset hqκ) hm heq]
        exact hmK
      · have heq := hκ.apply_eq q hqκ
        rw [cornerMap_of_apply_one_eq_zero hγ h1] at heq
        obtain ⟨hm, hmK⟩ := hsrc₁ (κ q 0) (hq0.trans_le hδ₁)
        rw [e.injOn (hκ.source_subset hqκ) hm heq]
        exact hmK
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · -- the determinant is negative: reflect the first coordinate
    have hm : ContMDiffOn (𝓡 2) (𝓡 2) ∞ planeMirror.toOpenPartialHomeomorph
        planeMirror.toOpenPartialHomeomorph.source :=
      contDiff_planeMirror.contMDiff.contMDiffOn
    have hm' : ContMDiffOn (𝓡 2) (𝓡 2) ∞ planeMirror.toOpenPartialHomeomorph.symm
        planeMirror.toOpenPartialHomeomorph.target :=
      contDiff_planeMirror.contMDiff.contMDiffOn
    have hval : ∀ q, (κ.restrOpen U hUo ≫ₕ planeMirror.toOpenPartialHomeomorph) q =
        !₂[-(κ q 0), κ q 1] := fun q => rfl
    have hsrcm : (κ.restrOpen U hUo ≫ₕ planeMirror.toOpenPartialHomeomorph).source =
        (κ.restrOpen U hUo).source := by simp
    refine isCrossingAt_iff.2 ⟨κ.restrOpen U hUo ≫ₕ planeMirror.toOpenPartialHomeomorph,
      (hκsm.restrOpen U hUo).trans hm hm', by rw [hsrcm]; exact hmem, ?_, fun q hq => ?_, ?_⟩
    · rw [hval, hκ.apply_self]
      ext k
      fin_cases k <;> simp
    · rw [hsrcm] at hq
      rw [hK q hq, hval]
      simp
    · refine Filter.Germ.coe_eq.2 (Eventually.of_forall fun q => propext ?_)
      change 0 < κ q 0 * (d * κ q 1) ↔ 0 < -(κ q 0) * κ q 1
      have e1 : κ q 0 * (d * κ q 1) = -d * (-(κ q 0) * κ q 1) := by ring
      rw [e1]
      exact mul_pos_iff_of_pos_left (neg_pos.2 hneg)
  · refine isCrossingAt_iff.2 ⟨κ.restrOpen U hUo, hκsm.restrOpen U hUo, hmem, hκ.apply_self,
      hK, ?_⟩
    refine Filter.Germ.coe_eq.2 (Eventually.of_forall fun q => propext ?_)
    change 0 < κ q 0 * (d * κ q 1) ↔ 0 < κ q 0 * κ q 1
    rw [mul_left_comm]
    exact mul_pos_iff_of_pos_left hpos

end Curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {F : Type*} [TopologicalSpace F] {p : W → F} {s : F → W}
  {k : ℕ} {ξ : Fin k → ℝ → W} {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
  {δ : ℝ} {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → W}

/-- The shadow of a curve of `W` which is smooth near a parameter whose point lies in the image
of a fibre chart is, read in the base chart, smooth near this parameter. -/
theorem _root_.Skein.Fibred.IsFibreChart.eventually_contDiffAt_comp [IsManifold I ∞ W]
    {o : Manifold.Orientation I W} (h : IsFibreChart o p e ψ) {γ : ℝ → W} {t₀ : ℝ}
    (hγ : ∀ᶠ t in 𝓝 t₀, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t) (ht₀ : γ t₀ ∈ range ψ) :
    ∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ ∞ (fun t => e (p (γ t))) t := by
  have hc : ContinuousAt γ t₀ := hγ.self_of_nhds.continuousAt
  filter_upwards [hγ, hc.eventually (h.isOpen_range.mem_nhds ht₀)] with t ht htr
  have h2 : ContDiffAt ℝ ∞ (fun t => Reidemeister.shadowL (fibreInv ψ (γ t))) t :=
    Reidemeister.shadowL.contDiff.contDiffAt.comp t (h.deriv_chart_shadow ht htr).1
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [ht.continuousAt.eventually (h.isOpen_range.mem_nhds htr)] with u hu
  exact h.chart_proj_fibreInv hu

/-! ### The shadow of a relative band germ -/

namespace IsRelBandGerm

/-- The union of the shadows of the centre lines of a relative band germ is compact. -/
theorem isCompact_shadow (hba : IsRelBandGerm I s χ δ b a) (hp : Continuous p) :
    IsCompact {y | ∃ x, ∃ σ ∈ window (relPer n m) x, p (relGerm b a x (σ, 0)) = y} := by
  have h : {y | ∃ x, ∃ σ ∈ window (relPer n m) x, p (relGerm b a x (σ, 0)) = y} =
      ⋃ x, (fun σ => p (relGerm b a x (σ, 0))) '' Icc (0 : ℝ) 1 := by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion, mem_image]
    constructor
    · rintro ⟨x, σ, hσ, rfl⟩
      obtain ⟨σ₀, hσ₀, hsame⟩ := exists_mem_Icc_sameParam (relPer n m) x hσ
      refine ⟨x, σ₀, hσ₀, ?_⟩
      have h1 := hba.relGerm_add_of_sameParam hsame 0 0
      simp only [add_zero] at h1
      rw [h1]
    · rintro ⟨x, σ, hσ, rfl⟩
      exact ⟨x, σ, Icc_subset_window _ _ hσ, rfl⟩
  rw [h]
  exact isCompact_iUnion fun x => isCompact_Icc.image_of_continuousOn
    (hp.comp_continuousOn ((hba.continuousOn_core x).mono (Icc_subset_window _ _)))

/-- **Points with shadow near a point.**  Every point `y` of the surface has an open
neighbourhood `V` such that every point of the centre lines of a relative band germ with shadow
in `V` has its parameter within `ρ` of a parameter of the same curve with shadow `y`. -/
theorem exists_isOpen_forall_near [T2Space F] (hba : IsRelBandGerm I s χ δ b a)
    (hp : Continuous p) (y : F) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ V : Set F, IsOpen V ∧ y ∈ V ∧
      ∀ x, ∀ σ ∈ window (relPer n m) x, p (relGerm b a x (σ, 0)) ∈ V →
        ∃ σ' ∈ window (relPer n m) x, p (relGerm b a x (σ', 0)) = y ∧ |σ - σ'| < ρ := by
  set U : Fin (n + m) → Set ℝ := fun x =>
    {t | ∃ t' ∈ window (relPer n m) x, p (relGerm b a x (t', 0)) = y ∧ |t - t'| < ρ} with hU
  have hUo : ∀ x, IsOpen (U x) := by
    intro x
    have hUx : U x = ⋃ t' ∈ {t' | t' ∈ window (relPer n m) x ∧
        p (relGerm b a x (t', 0)) = y}, Metric.ball t' ρ := by
      ext t
      simp [hU, Real.dist_eq, and_assoc]
    rw [hUx]
    exact isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hclosed : ∀ x,
      IsClosed ((fun σ => p (relGerm b a x (σ, 0))) '' (Icc (0 : ℝ) 1 \ U x)) := fun x =>
    ((isCompact_Icc.diff (hUo x)).image_of_continuousOn (hp.comp_continuousOn
      ((hba.continuousOn_core x).mono (sdiff_subset.trans (Icc_subset_window _ _))))).isClosed
  refine ⟨⋂ x, ((fun σ => p (relGerm b a x (σ, 0))) '' (Icc (0 : ℝ) 1 \ U x))ᶜ,
    isOpen_iInter_of_finite fun x => (hclosed x).isOpen_compl, ?_, fun x σ hσ hV => ?_⟩
  · rw [mem_iInter]
    rintro x ⟨t, ⟨ht, htU⟩, hty⟩
    exact htU ⟨t, Icc_subset_window _ _ ht, hty, by simpa using hρ⟩
  · rw [mem_iInter] at hV
    obtain ⟨σ₀, hσ₀, hsame⟩ := exists_mem_Icc_sameParam (relPer n m) x hσ
    have hpt : relGerm b a x (σ, 0) = relGerm b a x (σ₀, 0) := by
      simpa using hba.relGerm_add_of_sameParam hsame 0 0
    have hmem : σ₀ ∈ U x := by
      by_contra hcon
      exact hV x ⟨σ₀, ⟨hσ₀, hcon⟩, by simp only [hpt]⟩
    obtain ⟨t', ht', hty, hd⟩ := hmem
    obtain ⟨-, rfl | ⟨hx, k, rfl⟩⟩ := hsame
    · exact ⟨t', ht', hty, hd⟩
    · refine ⟨t' + k, by rw [window_eq_univ hx]; exact mem_univ _, ?_, ?_⟩
      · have h1 := hba.relGerm_add_of_sameParam (x := x) (x' := x) (σ := t') (σ' := t' + k)
          ⟨rfl, Or.inr ⟨hx, k, rfl⟩⟩ 0 0
        simp only [add_zero] at h1
        rw [h1, hty]
      · have e1 : σ₀ + k - (t' + k) = σ₀ - t' := by ring
        rw [e1]
        exact hd

variable {x x' : Fin (n + m)} {σ σ' : ℝ}

/-- The shadow of a centre line of a relative band germ is continuous at the parameters in the
interior of its window. -/
theorem continuousAt_shadow (hba : IsRelBandGerm I s χ δ b a) (hp : Continuous p)
    (hσ : window (relPer n m) x ∈ 𝓝 σ) :
    ContinuousAt (fun t => p (relGerm b a x (t, 0))) σ :=
  hp.continuousAt.comp (hba.eventually_contMDiffAt_core hσ).self_of_nhds.continuousAt

variable [ChartedSpace (EuclideanHalfSpace 2) F]

section Interior

variable [IsManifold I ∞ W] {o : Manifold.Orientation I W}

/-- **The shadow is an arc off the crossings.**  Near the shadow of a point of a centre line of
a relative band germ with regular shadows, at a parameter in the interior of its window, the
shadow is a smooth arc if no other parameter point has the same shadow. -/
theorem isArcAt_shadow [T2Space F] (hba : IsRelBandGerm I s χ δ b a)
    (hp : IsSmoothlyFibred o p) (hpc : Continuous p)
    (hreg : IsRegularOverOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) univ)
    (hσ : window (relPer n m) x ∈ 𝓝 σ)
    (hy : ∀ x', ∀ σ' ∈ window (relPer n m) x',
      p (relGerm b a x' (σ', 0)) = p (relGerm b a x (σ, 0)) →
        SameParam (relPer n m) x x' σ σ') :
    IsArcAt {y | ∃ x, ∃ σ ∈ window (relPer n m) x, p (relGerm b a x (σ, 0)) = y}
      (p (relGerm b a x (σ, 0))) := by
  have hint := hba.isInteriorPoint_relGerm hσ
  obtain ⟨e, ψ, h, hs⟩ := hp.1 _ hint
  refine isArcAt_of_curve (α := fun t => p (relGerm b a x (t, 0))) (hp.2 e ψ h) hs
    (hba.continuousAt_shadow hpc hσ)
    (h.eventually_contDiffAt_comp (hba.eventually_contMDiffAt_core hσ) (h.mem_range _ hint hs))
    (hreg.1 e ψ h x σ (mem_of_mem_nhds hσ) (mem_univ _) hs) ?_ fun ρ hρ => ?_
  · filter_upwards [hσ] with t ht
    exact ⟨x, t, ht, rfl⟩
  · obtain ⟨V, hVo, hyV, hcol⟩ := hba.exists_isOpen_forall_near hpc (p (relGerm b a x (σ, 0))) hρ
    filter_upwards [hVo.mem_nhds hyV] with q hqV hqK
    obtain ⟨x', τ, hτ, rfl⟩ := hqK
    obtain ⟨τ', hτ', hτy, hd⟩ := hcol x' τ hτ hqV
    have h1 := hba.relGerm_add_of_sameParam (hy x' τ' hτ' hτy) (τ - τ') 0
    refine ⟨σ + (τ - τ'), by simpa using hd, ?_⟩
    show p (relGerm b a x (σ + (τ - τ'), 0)) = p (relGerm b a x' (τ, 0))
    rw [← h1]
    congr 3
    ring

/-- **The shadow is a crossing at a double point.**  Let two different parameter points of the
centre lines of a relative band germ with regular shadows, in the interior of their windows,
have the same shadow, and let `κ` be smooth corner coordinates there for the two branches read
in the base chart of a fibre chart.  Then near this point the shadow is a transverse crossing of
two arcs, and the pair of opposite corners on which the product of the two corner coordinates
has the sign of the determinant of the two velocities is a pair of opposite corners of it. -/
theorem isCrossingAt_shadow [T2Space F] (hba : IsRelBandGerm I s χ δ b a) (hpc : Continuous p)
    (hreg : IsRegularOverOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) univ)
    (h : IsFibreChart o p e ψ) (hσ : window (relPer n m) x ∈ 𝓝 σ)
    (hσ' : window (relPer n m) x' ∈ 𝓝 σ')
    (hxx : p (relGerm b a x (σ, 0)) = p (relGerm b a x' (σ', 0)))
    (hne : ¬ SameParam (relPer n m) x x' σ σ') (hs : p (relGerm b a x (σ, 0)) ∈ e.source)
    {κ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (hκ : IsCrossingChart e (fun t => e (p (relGerm b a x (t, 0))))
      (fun t => e (p (relGerm b a x' (t, 0)))) σ σ' (p (relGerm b a x (σ, 0))) κ)
    (hκsm : IsSmoothChart (𝓡 2) κ) :
    IsCrossingAt {y | ∃ x, ∃ σ ∈ window (relPer n m) x, p (relGerm b a x (σ, 0)) = y}
      (p (relGerm b a x (σ, 0)))
      ((fun q => 0 < κ q 0 * (planeDet (deriv (fun t => e (p (relGerm b a x (t, 0)))) σ)
        (deriv (fun t => e (p (relGerm b a x' (t, 0)))) σ') * κ q 1) : F → Prop) :
          Filter.Germ (𝓝 (p (relGerm b a x (σ, 0)))) Prop) := by
  have hmσ := mem_of_mem_nhds hσ
  have hmσ' := mem_of_mem_nhds hσ'
  refine isCrossingAt_of_curves (α := fun t => p (relGerm b a x (t, 0)))
    (β := fun t => p (relGerm b a x' (t, 0))) hxx (hba.continuousAt_shadow hpc hσ)
    (hba.continuousAt_shadow hpc hσ') ?_ ?_ hκ hκsm
    (planeDet_ne_zero_of_linearIndependent
      (hreg.2.1 e ψ h x x' σ hmσ σ' hmσ' (mem_univ _) hs hxx hne)) fun ρ hρ => ?_
  · filter_upwards [hσ] with t ht
    exact ⟨x, t, ht, rfl⟩
  · filter_upwards [hσ'] with t ht
    exact ⟨x', t, ht, rfl⟩
  · obtain ⟨V, hVo, hyV, hcol⟩ := hba.exists_isOpen_forall_near hpc (p (relGerm b a x (σ, 0))) hρ
    filter_upwards [hVo.mem_nhds hyV] with q hqV hqK
    obtain ⟨x'', τ, hτ, rfl⟩ := hqK
    obtain ⟨τ', hτ', hτy, hd⟩ := hcol x'' τ hτ hqV
    rcases hreg.2.2 x x' x'' σ hmσ σ' hmσ' τ' hτ' (mem_univ _) hxx (hxx.symm.trans hτy.symm)
      with h1 | h1 | h1
    · exact absurd h1 hne
    · right
      have h2 := hba.relGerm_add_of_sameParam h1 (τ - τ') 0
      refine ⟨σ' + (τ - τ'), by simpa using hd, ?_⟩
      show p (relGerm b a x' (σ' + (τ - τ'), 0)) = p (relGerm b a x'' (τ, 0))
      rw [← h2]
      congr 3
      ring
    · left
      have h2 := hba.relGerm_add_of_sameParam h1 (τ - τ') 0
      refine ⟨σ + (τ - τ'), by simpa using hd, ?_⟩
      show p (relGerm b a x (σ + (τ - τ'), 0)) = p (relGerm b a x'' (τ, 0))
      rw [← h2]
      congr 3
      ring

end Interior

/-- **The shadow ends at the shadows of the ends.**  Let the framed points be in standard
position and let a relative band germ be clean over the zone of its collars.  Then near the
shadow of an end of a rectangle the shadow of the centre lines is the end of an arc on the
boundary of the surface. -/
theorem isEndAt_shadow (hba : IsRelBandGerm I s χ δ b a) (hps : ∀ y, p (s y) = y)
    (hst : IsStandardEnds s ξ χ) (hclean : IsClean p s χ δ b a)
    (hσ : σ ∈ window (relPer n m) x) (hσ' : window (relPer n m) x ∉ 𝓝 σ) :
    IsEndAt {y | ∃ x, ∃ σ ∈ window (relPer n m) x, p (relGerm b a x (σ, 0)) = y}
      (p (relGerm b a x (σ, 0))) := by
  obtain ⟨i, hi, hcollar⟩ := hba.exists_collar_of_window_notMem_nhds hσ hσ'
  have hδ := hba.isCollared.1
  have hδ' := hba.isCollared.2.1
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  rw [hi, proj_collarBand hps]
  set U : Set F := (χ i).source ∩ (χ i) ⁻¹' {z | z.1 0 < δ ∧ |z.1 1| < 1} with hU
  have hbox : IsOpen {z : EuclideanHalfSpace 2 | z.1 0 < δ ∧ |z.1 1| < 1} := by
    have h1 : Continuous fun z : EuclideanHalfSpace 2 => z.1 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
    have h2 : Continuous fun z : EuclideanHalfSpace 2 => |z.1 1| :=
      ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val).abs
    exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)
  have hUo : IsOpen U := (χ i).isOpen_inter_preimage hbox
  have hzero : halfPoint 0 0 = (0 : EuclideanHalfSpace 2) := by
    apply Subtype.ext
    change (!₂[max (0 : ℝ) 0, 0] : EuclideanSpace ℝ (Fin 2)) = 0
    ext j
    fin_cases j <;> simp
  have htar : halfPoint 0 0 ∈ (χ i).target := hst.halfPoint_mem_target i zero_le_one h0
  refine isEndAt_iff.2 ⟨(χ i).restrOpen U hUo, (hst.isSmoothChart i).restrOpen U hUo, ?_, ?_,
    fun q hq => ?_⟩
  · rw [(χ i).restrOpen_source]
    refine ⟨(χ i).map_target htar, (χ i).map_target htar, ?_⟩
    rw [mem_preimage, (χ i).right_inv htar]
    refine ⟨?_, ?_⟩
    · change max (0 : ℝ) 0 < δ
      simpa using hδ
    · change |(0 : ℝ)| < 1
      simp
  · change (χ i) ((χ i).symm (halfPoint 0 0)) = 0
    rw [(χ i).right_inv htar, hzero]
  · rw [(χ i).restrOpen_source] at hq
    obtain ⟨hqs, -, hq0, hq1⟩ := hq
    change q ∈ {y | ∃ x, ∃ σ ∈ window (relPer n m) x, p (relGerm b a x (σ, 0)) = y} ↔
      ((χ i) q).1 1 = 0
    constructor
    · rintro ⟨x', τ, hτ, rfl⟩
      obtain ⟨i', τ', hτ', hcl⟩ := hclean x' τ hτ
        (mem_iUnion.2 ⟨i, (χ i) _, ⟨hq0.le, hq1.le⟩, (χ i).left_inv hqs⟩)
      rw [hcl, proj_collarBand hps] at hqs ⊢
      have hτ1 : τ' ≤ 1 := hτ'.2.trans (by linarith)
      obtain rfl := hst.eq_of_mem_source hqs (hst.symm_halfPoint_mem_source i' hτ1 h0)
      rw [(χ i).right_inv (hst.halfPoint_mem_target i hτ1 h0)]
      rfl
    · intro h1
      have hτ0 : (0 : ℝ) ≤ ((χ i) q).1 0 := ((χ i) q).2
      obtain ⟨σ₁, hσ₁, hσ₁eq⟩ := hcollar (((χ i) q).1 0) ⟨hτ0, hq0.le⟩
      refine ⟨x, σ₁, hσ₁, ?_⟩
      rw [hσ₁eq, proj_collarBand hps]
      have hz : halfPoint (((χ i) q).1 0) 0 = (χ i) q := by
        apply Subtype.ext
        ext j
        fin_cases j
        · simp [halfPoint, hτ0]
        · simp [halfPoint, h1]
      change (χ i).symm (halfPoint (((χ i) q).1 0) 0) = q
      rw [hz, (χ i).left_inv hqs]

end IsRelBandGerm

end Skein.RelFibred
