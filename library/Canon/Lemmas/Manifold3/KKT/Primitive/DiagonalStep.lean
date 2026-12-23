/-
The correction at the diagonal.
-/
import Canon.Lemmas.Manifold3.KKT.Primitive.Contraction
import Canon.Lemmas.Manifold3.KKT.Primitive.Step
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The correction at the diagonal

An interpolation between the two points of a pair near the diagonal contracts a closed tame
two-form that vanishes near the lines at infinity onto the face over the diagonal.  So the form
is near the diagonal the exterior derivative of a flat one-form, and after a correction it
vanishes near the diagonal and the lines at infinity.

## Main results

* `Manifold3.KKT.IsReducible.exists_diagonalCorrection`: the correction.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT

open Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points of three-manifolds. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {e : E₃ → M} {r : ℝ} {o : Orientation (𝓡 3) M} {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- In the chart at `x₀` the interpolation `H` of nearby points moves the second point along the
chord by a family of injective maps. -/
def IsInterpolationInChart (H : (M × M) × ℝ → M × M) (x₀ : M) (W : Set E₃)
    (L : E₃ × ℝ × E₃ → E₃ →L[ℝ] E₃) : Prop :=
  IsOpen W ∧ W ⊆ (extChartAt (𝓡 3) x₀).target ∧ ContDiff ℝ ∞ L ∧
    ∀ z ∈ W, ∀ w ∈ W, ∀ t : ℝ, Function.Injective (L (z, t, w - z)) ∧
      z + Real.smoothTransition t • L (z, t, w - z) (w - z) ∈ (extChartAt (𝓡 3) x₀).target ∧
      H (((extChartAt (𝓡 3) x₀).symm z, (extChartAt (𝓡 3) x₀).symm w), t) =
        ((extChartAt (𝓡 3) x₀).symm z, (extChartAt (𝓡 3) x₀).symm
          (z + Real.smoothTransition t • L (z, t, w - z) (w - z)))

variable {H : (M × M) × ℝ → M × M} {δ : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ} {ρ : ℝ}
  (hs : IsStandardAtInfinity o e r τ)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The interpolated pair consists of distinct points at positive times. -/
theorem interpolation_ne {x₀ : M} {W : Set E₃} {L : E₃ × ℝ × E₃ → E₃ →L[ℝ] E₃}
    (hl : IsInterpolationInChart H x₀ W L) {z w : E₃} (hz : z ∈ W) (hw : w ∈ W) (hne : z ≠ w)
    {t : ℝ} (ht : 0 < t) :
    (H (((extChartAt (𝓡 3) x₀).symm z, (extChartAt (𝓡 3) x₀).symm w), t)).1 ≠
      (H (((extChartAt (𝓡 3) x₀).symm z, (extChartAt (𝓡 3) x₀).symm w), t)).2 := by
  obtain ⟨hinj, htgt, heq⟩ := hl.2.2.2 z hz w hw t
  rw [heq]
  intro h
  have h0 := (extChartAt (𝓡 3) x₀).symm.injOn (hl.2.1 hz) htgt h
  rw [left_eq_add, smul_eq_zero] at h0
  refine sub_ne_zero.2 hne.symm (hinj ?_)
  rw [h0.resolve_left (Real.smoothTransition.pos_of_pos ht).ne', map_zero]

include hs

/-- **A form that vanishes near infinity is flat along the whole map of the diagonal**, also
where the points are infinite. -/
theorem isFlatAlong_polarDomain (hδ : IsTame e r δ) (hρ : 0 < ρ) (hρr : ρ ≤ r)
    (hzero : ∀ p, p.1 ∈ e '' ball 0 ρ ∨ p.2 ∈ e '' ball 0 ρ → δ p = 0) (x₀ : M) :
    IsFlatAlong I₂ δ (diagonalMap x₀) (polarDomain x₀) diagonalDepth := by
  set φ := extChartAt (𝓡 3) x₀
  set Q : E₃ × ℝ × E₃ → M × M := diagonalMap x₀
  have hc : ContDiff ℝ ∞ fun q : E₃ × ℝ × E₃ => q.1 + q.2.1 • q.2.2 := by fun_prop
  set O : Set (E₃ × ℝ × E₃) := {q | q.1 ∈ φ.target ∧ q.1 + q.2.1 • q.2.2 ∈ φ.target ∧ q.2.2 ≠ 0}
  have hO : IsOpen O := ((isOpen_extChartAt_target x₀).preimage continuous_fst).inter
    (((isOpen_extChartAt_target x₀).preimage hc.continuous).inter
      (isOpen_compl_singleton.preimage continuous_snd.snd))
  have hmem : ∀ q, q ∈ polarDomain x₀ ↔ q ∈ O ∧ ∀ i, 0 ≤ diagonalDepth i q :=
    fun q => ⟨fun ⟨a, b, c, d⟩ => ⟨⟨a, b, d⟩, fun _ => c⟩, fun ⟨⟨a, b, d⟩, c⟩ => ⟨a, b, c 0, d⟩⟩
  have hQs : ∀ q ∈ O, ContMDiffAt 𝓘(ℝ, E₃ × ℝ × E₃) I₂ ∞ Q q := fun q hq =>
    ((contMDiffAt_chartInverse x₀ hq.1).comp q contDiff_fst.contMDiff.contMDiffAt).prodMk
      ((contMDiffAt_chartInverse x₀ hq.2.1).comp q hc.contMDiff.contMDiffAt)
  set B := e '' ball 0 ρ
  have hB : IsOpen B := hs.1.isOpen_image isOpen_ball (ball_subset_ball (hρr.trans hs.2.2.1))
  have hfar : ∀ q ∈ O, (Q q).1 ∈ B ∨ (Q q).2 ∈ B →
      IsFlatAt I₂ δ Q (polarDomain x₀) diagonalDepth q := fun q hq hqB =>
    IsFlatAt.of_eventually_eq_zero (((hQs q hq).continuousAt.eventually
      (((hB.preimage continuous_fst).union (hB.preimage continuous_snd)).eventually_mem hqB)).mono
        fun x hx _ _ => hzero _ hx)
  refine IsFlatAlong.of_isFlatAt ?_ fun q hq => ?_
  · intro q hq
    have hlim : Tendsto (fun s : ℝ => q + s • ((0, 1, 0) : E₃ × ℝ × E₃)) (𝓝[>] 0) (𝓝 q) := by
      have hc : Continuous fun s : ℝ => q + s • ((0, 1, 0) : E₃ × ℝ × E₃) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [hlim.eventually (hO.eventually_mem ((hmem q).1 hq).1), self_mem_nhdsWithin]
      with s hs' hs0
    have hpos : 0 < (q + s • ((0, 1, 0) : E₃ × ℝ × E₃)).2.1 := by
      have : (0 : ℝ) < s := hs0
      have := ((hmem q).1 hq).2 0
      have h0 : 0 ≤ q.2.1 := this
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_one]
      linarith
    exact ⟨(hmem _).2 ⟨hs', fun _ => hpos.le⟩, fun _ => hpos⟩
  obtain ⟨hqO, hnn⟩ := (hmem q).1 hq
  by_cases hqB : (Q q).1 ∈ B ∨ (Q q).2 ∈ B
  · exact hfar q hqO hqB
  have hfin : (Q q).1 ≠ e 0 ∧ (Q q).2 ≠ e 0 := by
    rw [not_or] at hqB
    exact ⟨fun h => hqB.1 ⟨0, mem_ball_self hρ, h.symm⟩,
      fun h => hqB.2 ⟨0, mem_ball_self hρ, h.symm⟩⟩
  have hm := isPolarMap_diagonal e x₀
  have hqD : q ∈ diagonalDomain e x₀ := ⟨hq, hfin⟩
  have hq' : q ∈ diagonalOpen e x₀ := ((hm.mem_iff q).1 hqD).1
  refine ((hδ.isFlatAlong_diagonal x₀).isFlatAt q).reparametrise (R := id) hm.isOpen hq'
    contDiffOn_id (fun x hx hp => ⟨hp, (hm.smooth x hx.2).mdifferentiableAt (by simp),
      Eventually.of_forall fun _ => rfl⟩)
    (fun x hx => (hm.mem_iff x).2 ⟨hx.2, ((hmem x).1 hx.1).2⟩)
    fun x _ i hi => ⟨i, hi, fun v hv => ?_⟩
  simpa using hv

/-- **The correction at the diagonal.** -/
theorem IsReducible.exists_diagonalCorrection [CompactSpace M] (h : IsReducible e r δ) (hρ : 0 < ρ)
    (hρr : ρ ≤ r)
    (hzero : ∀ p ∈ finitePairs e, p.1 ∈ e '' ball 0 ρ ∨ p.2 ∈ e '' ball 0 ρ → δ p = 0)
    {N : Set (M × M)} (hfst : ∀ p t, (H (p, t)).1 = p.1) (h1 : ∀ p ∈ N, H (p, 1) = p)
    (hH : ∀ p ∈ N, ∀ t : ℝ, ContMDiffAt (I₂.prod 𝓘(ℝ)) I₂ ∞ H (p, t))
    (hloc : ∀ x₀ : M, ∀ z₀ ∈ (extChartAt (𝓡 3) x₀).target, ∃ W L, z₀ ∈ W ∧
      IsInterpolationInChart H x₀ W L ∧ ∀ z ∈ W, ∀ w ∈ W,
        ((extChartAt (𝓡 3) x₀).symm z, (extChartAt (𝓡 3) x₀).symm w) ∈ N) :
    ∃ μ δ' N', IsCorrection e r δ μ δ' ∧ IsOpen N' ∧
      (∀ p : M × M, p.1 = p.2 ∨ p.1 = e 0 ∨ p.2 = e 0 → p ∈ N') ∧
      ∀ p ∈ N', p ∈ finitePairs e → δ' p = 0 := by
  classical
  -- extension of the form by zero
  set B := e '' ball 0 ρ
  have hB : IsOpen B := hs.1.isOpen_image isOpen_ball (ball_subset_ball (hρr.trans hs.2.2.1))
  have h0B : e 0 ∈ B := ⟨0, mem_ball_self hρ, rfl⟩
  set δ₀ : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ :=
    fun p => if p ∈ finitePairs e then δ p else 0 with hδ₀
  have hδeq : ∀ p ∈ finitePairs e, δ₀ p = δ p := fun p hp => if_pos hp
  have hδ₀t : IsTame e r δ₀ := h.tame.congr hs hδeq
  have hδ₀z : ∀ p : M × M, p.1 ∈ B ∨ p.2 ∈ B → δ₀ p = 0 := fun p hp => by
    by_cases hf : p ∈ finitePairs e
    · rw [hδeq p hf, hzero p hf hp]
    · exact if_neg hf
  set F : Set (M × M) := finitePairs e ∪ (Prod.fst ⁻¹' B ∪ Prod.snd ⁻¹' B)
  have hF : IsOpen F :=
    (isOpen_finitePairs e).union ((hB.preimage continuous_fst).union (hB.preimage continuous_snd))
  have hFne : ∀ p : M × M, p.1 ≠ p.2 → p ∈ F := fun p hp => by
    by_cases h1' : p.1 = e 0
    · exact Or.inr (Or.inl (show p.1 ∈ B by rw [h1']; exact h0B))
    by_cases h2' : p.2 = e 0
    · exact Or.inr (Or.inr (show p.2 ∈ B by rw [h2']; exact h0B))
    · exact Or.inl ⟨hp, h1', h2'⟩
  have hBz : ∀ p ∈ Prod.fst ⁻¹' B ∪ Prod.snd ⁻¹' B, δ₀ p =
      ((0 : ℝ) • δ₀ : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ) p := fun p hp => by
    rw [hδ₀z p hp, Pi.smul_apply, zero_smul]
  have hBo := (hB.preimage continuous_fst).union (hB.preimage (continuous_snd (X := M)))
  have hδ₀s : IsSmoothFormOn I₂ F δ₀ := fun p hp => hp.elim (fun h' => hδ₀t.smooth p h') fun h' =>
    (isSmoothFormOn_zero (U := Prod.fst ⁻¹' B ∪ Prod.snd ⁻¹' B)).congr hBo
      (fun y hy => hδ₀z y hy) p h'
  have hδ₀d : ∀ p ∈ F, Manifold.extDeriv I₂ δ₀ p = 0 := fun p hp => by
    rcases hp with hp | hp
    · rw [extDeriv_congr_of_eqOn (isOpen_finitePairs e) hδeq hp, h.closed p hp]
    · rw [extDeriv_congr_of_eqOn hBo hBz hp, Manifold.extDeriv_smul]
      simp
  -- the neighbourhood
  choose W L hzW hWL hWN using fun x : M => hloc x _ (mem_extChartAt_target x)
  set Ox : M → Set M := fun x => (extChartAt (𝓡 3) x).source ∩ extChartAt (𝓡 3) x ⁻¹' W x
  have hOx : ∀ x, IsOpen (Ox x) := fun x =>
    (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) (hWL x).1
  set O : Set (M × M) := ⋃ x, Ox x ×ˢ Ox x
  have hO : IsOpen O := isOpen_iUnion fun x => (hOx x).prod (hOx x)
  have hDO : ∀ x : M, (x, x) ∈ O := fun x =>
    mem_iUnion.2 ⟨x, ⟨mem_extChartAt_source x, hzW x⟩, mem_extChartAt_source x, hzW x⟩
  have hON : O ⊆ N := fun p hp => by
    obtain ⟨x, hp1, hp2⟩ := mem_iUnion.1 hp
    have := hWN x _ hp1.2 _ hp2.2
    rwa [(extChartAt (𝓡 3) x).left_inv hp1.1, (extChartAt (𝓡 3) x).left_inv hp2.1] at this
  set V : Set (M × M) := O ∩ {p | p.1 ≠ p.2}
  have hV : IsOpen V := hO.inter (isOpen_ne_fun continuous_fst continuous_snd)
  have hHV : ∀ p ∈ V, ∀ t : ℝ, ContMDiffAt (I₂.prod 𝓘(ℝ)) I₂ ∞ H (p, t) :=
    fun p hp t => hH p (hON hp.1) t
  have hHd : ∀ p ∈ V, ∀ t : ℝ, MDifferentiableAt (I₂.prod 𝓘(ℝ)) I₂ H (p, t) :=
    fun p hp t => (hHV p hp t).mdifferentiableAt (by simp)
  have hHF : ∀ p ∈ V, ∀ t : ℝ, 0 < t → H (p, t) ∈ F := by
    rintro ⟨x', y'⟩ ⟨hp, hne⟩ t ht
    obtain ⟨x, ⟨ha, ha'⟩, hb, hb'⟩ := mem_iUnion.1 hp
    refine hFne _ ?_
    have := interpolation_ne (hWL x) ha' hb'
      (fun he => hne ((extChartAt (𝓡 3) x).injOn ha hb he)) ht
    rwa [(extChartAt (𝓡 3) x).left_inv ha, (extChartAt (𝓡 3) x).left_inv hb] at this
  have hflatδ := fun x => isFlatAlong_polarDomain hs hδ₀t hρ hρr hδ₀z x
  have hnn : ∀ (x : M), ∀ y ∈ polarDomain x, ∀ j, 0 ≤ diagonalDepth j y := fun x y hy _ => hy.2.2.1
  have hQd : ∀ (x : M), ∀ y ∈ polarDomain x, (∀ j, 0 < diagonalDepth j y) →
      MDifferentiableAt 𝓘(ℝ, E₃ × ℝ × E₃) I₂ (diagonalMap x) y := fun x y hy _ =>
    (((contMDiffAt_chartInverse x hy.1).comp y contDiff_fst.contMDiff.contMDiffAt).prodMk
      ((contMDiffAt_chartInverse x hy.2.1).comp (f := fun q : E₃ × ℝ × E₃ => q.1 + q.2.1 • q.2.2) y
        (contDiff_fst.add (contDiff_snd.fst.smul contDiff_snd.snd)).contMDiff.contMDiffAt)
        ).mdifferentiableAt (by simp)
  -- lifts from the charts of pairs
  have hlift : HasLiftsFrom I₂ H δ₀ V (E₃ × ℝ × E₃) 1 := by
    intro p hp
    obtain ⟨x, hpx⟩ := mem_iUnion.1 hp.1
    set φ := extChartAt (𝓡 3) x
    set χ := extChartAt I₂ p
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
      ((continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p)
        (hV.inter ((hOx x).prod (hOx x)))) (χ p)
      ⟨mem_extChartAt_target p, by rw [mem_preimage, extChartAt_to_inv]; exact ⟨hp, hpx⟩⟩
    let a : E₃ × E₃ → E₃ := fun z => φ (χ.symm z).1
    let b : E₃ × E₃ → E₃ := fun z => φ (χ.symm z).2
    let R : (E₃ × E₃) × ℝ → E₃ × ℝ × E₃ := fun y =>
      (a y.1, Real.smoothTransition y.2, L x (a y.1, y.2, b y.1 - a y.1) (b y.1 - a y.1))
    have hab : ∀ z ∈ ball (χ p) ε, (a z ∈ W x ∧ φ.symm (a z) = (χ.symm z).1) ∧
        (b z ∈ W x ∧ φ.symm (b z) = (χ.symm z).2) ∧ b z - a z ≠ 0 ∧
        ContDiffAt ℝ ∞ a z ∧ ContDiffAt ℝ ∞ b z := by
      intro z hz
      obtain ⟨hzt, ⟨-, hne⟩, ⟨h1a, h1b⟩, h2a, h2b⟩ := hball hz
      have hz' : ContMDiffAt 𝓘(ℝ, E₃ × E₃) I₂ ∞ χ.symm z :=
        (contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds hzt)
      refine ⟨⟨h1b, φ.left_inv h1a⟩, ⟨h2b, φ.left_inv h2a⟩,
        sub_ne_zero.2 fun he => hne (φ.injOn h2a h1a he).symm, ?_, ?_⟩
      · exact contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt'
          (by rwa [← extChartAt_source (𝓡 3)])).comp z hz'.fst)
      · exact contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt'
          (by rwa [← extChartAt_source (𝓡 3)])).comp z hz'.snd)
    obtain ⟨-, hWt, hLs, hLp⟩ := hWL x
    refine ⟨diagonalMap x, polarDomain x, diagonalDepth, ball (χ p) ε, R, mem_ball_self hε,
      fun z hz => ⟨(hball hz).1, (hball hz).2.1⟩, hflatδ x, hnn x, hQd x,
      { isOpen := isOpen_ball
        convex := convex_ball _ _
        mem_dom_iff := fun z _ => ⟨fun _ i => i.elim0, fun _ => mem_univ z⟩
        smooth := fun y hy => ?_
        mapsTo := fun z hz _ t => ?_
        pos := fun z _ _ t ht j => Real.smoothTransition.pos_of_pos ht
        apply_eq := fun z hz _ t _ => ?_
        collapse := fun z _ _ t ht => ⟨0, Real.smoothTransition.zero_of_nonpos ht⟩
        face := fun i => i.elim0 }⟩
    · obtain ⟨-, -, -, ha, hb⟩ := hab y.1 hy.1
      have hc1 : ContDiffAt ℝ ∞ (fun y : (E₃ × E₃) × ℝ => b y.1 - a y.1) y :=
        (hb.comp y contDiffAt_fst).sub (ha.comp y contDiffAt_fst)
      exact ((ha.comp y contDiffAt_fst).prodMk
        (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).contDiffAt.comp y contDiffAt_snd).prodMk
          ((hLs.contDiffAt.comp y
            ((ha.comp y contDiffAt_fst).prodMk (contDiffAt_snd.prodMk hc1))).clm_apply
              hc1))).contDiffWithinAt
    · obtain ⟨⟨haW, -⟩, ⟨hbW, -⟩, hne, -⟩ := hab z hz
      obtain ⟨hinj, htgt, -⟩ := hLp _ haW _ hbW t
      exact ⟨hWt haW, htgt, Real.smoothTransition.nonneg t,
        fun h0 => hne (hinj (h0.trans (map_zero _).symm))⟩
    · obtain ⟨⟨haW, ha⟩, ⟨hbW, hb⟩, -⟩ := hab z hz
      obtain ⟨-, -, heq⟩ := hLp _ haW _ hbW t
      rw [ha, hb] at heq
      refine Eq.trans ?_ heq.symm
      exact Prod.ext ha rfl
  have hσ := isSmoothFormOn_contractedForm hHd hlift
  set μ₃ := contractionPrimitive I₂ H δ₀
  have hμ : IsSmoothFormOn I₂ V μ₃ := isSmoothFormOn_contractionPrimitive hV hσ
  have hμd : ∀ p ∈ V, Manifold.extDeriv I₂ μ₃ p = δ₀ p := fun p hp =>
    extDeriv_contractionPrimitive hV hHV (fun q hq => h1 q (hON hq.1)) hσ
      (extDeriv_contractedForm hV hHV hHF hδ₀s hδ₀d hσ) hp
  have hμ0 : ∀ p : M × M, p.1 ∈ B → μ₃ p = 0 := fun p hp => by
    refine timeIntegral_eq_zero fun t _ => ?_
    show contractedForm I₂ H δ₀ (p, t) = 0
    unfold contractedForm
    split_ifs
    · rfl
    · ext v
      rw [pullback_apply, hδ₀z _ (Or.inl (by rw [hfst]; exact hp))]
      rfl
  -- flatness over the diagonal
  have hflat : ∀ x₀ : M, ∀ q ∈ diagonalDomain e x₀, q.2.1 = 0 →
      IsFlatAt I₂ μ₃ (diagonalMap x₀) (diagonalDomain e x₀) diagonalDepth q := by
    rintro x₀ ⟨z₁, t₁, u₁⟩ hq (rfl : t₁ = 0)
    set φ := extChartAt (𝓡 3) x₀
    have hm := isPolarMap_diagonal e x₀
    obtain ⟨hqO, -⟩ := (hm.mem_iff _).1 hq
    obtain ⟨W', L', hzW', ⟨hW'o, hW't, hL's, hL'p⟩, -⟩ := hloc x₀ z₁ hqO.1.1
    have hc : Continuous fun q : E₃ × ℝ × E₃ => q.1 + q.2.1 • q.2.2 := by fun_prop
    have hev : ∀ᶠ q in 𝓝 (z₁, (0 : ℝ), u₁), q ∈ diagonalOpen e x₀ ∧ diagonalMap x₀ q ∈ O ∧
        q.1 ∈ W' ∧ q.1 + q.2.1 • q.2.2 ∈ W' := by
      filter_upwards [hm.isOpen.eventually_mem hqO,
        ((hm.smooth _ hqO).continuousAt).eventually (hO.eventually_mem (by
          show (φ.symm z₁, φ.symm (z₁ + (0 : ℝ) • u₁)) ∈ O
          rw [zero_smul, add_zero]
          exact hDO _)),
        continuous_fst.continuousAt.eventually (hW'o.eventually_mem hzW'),
        hc.continuousAt.eventually (hW'o.eventually_mem (by simpa using hzW'))] with q a b c d
      exact ⟨a, b, c, d⟩
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    obtain ⟨v, hv⟩ := hm.exists_inward
    have hlim : Tendsto (fun s : ℝ => (z₁, (0 : ℝ), u₁) + s • v) (𝓝[>] 0) (𝓝 (z₁, 0, u₁)) := by
      have hc : Continuous fun s : ℝ => (z₁, (0 : ℝ), u₁) + s • v := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨s, hsb, hs0⟩ :=
      ((hlim.eventually (ball_mem_nhds _ hε)).and self_mem_nhdsWithin).exists
    let R : (E₃ × ℝ × E₃) × ℝ → E₃ × ℝ × E₃ := fun y =>
      (y.1.1, Real.smoothTransition y.2 * y.1.2.1, L' (y.1.1, y.2, y.1.2.1 • y.1.2.2) y.1.2.2)
    have hpt : ∀ x ∈ ball (z₁, (0 : ℝ), u₁) ε, ∀ t : ℝ,
        Function.Injective (L' (x.1, t, x.2.1 • x.2.2)) ∧
        x.1 + (Real.smoothTransition t * x.2.1) • L' (x.1, t, x.2.1 • x.2.2) x.2.2 ∈ φ.target ∧
        H (diagonalMap x₀ x, t) = diagonalMap x₀ (R (x, t)) := by
      intro x hx t
      obtain ⟨-, -, hx1, hx2⟩ := hball x hx
      have := hL'p x.1 hx1 _ hx2 t
      rw [add_sub_cancel_left, map_smul, smul_smul] at this
      exact this
    refine isFlatAt_contractionPrimitive (U := ball (z₁, (0 : ℝ), u₁) ε) (R := R) hσ
      { isOpen := isOpen_ball
        convex := convex_ball _ _
        mem_dom_iff := fun x hx => ⟨fun hd => ((hm.mem_iff x).1 hd).2,
          fun hd => (hm.mem_iff x).2 ⟨(hball x hx).1, hd⟩⟩
        smooth := ?_
        mapsTo := fun x hx hd t => ?_
        pos := fun x _ hp t ht j => mul_pos (Real.smoothTransition.pos_of_pos ht) (hp 0)
        apply_eq := fun x hx _ t _ => ((hpt x hx t).2.2).symm
        collapse := fun x _ _ t ht => ⟨0, show Real.smoothTransition t * x.2.1 = 0 by
          rw [Real.smoothTransition.zero_of_nonpos ht, zero_mul]⟩
        face := fun i => ⟨i, fun x _ h0 t => show Real.smoothTransition t * x.2.1 = 0 by
          rw [show x.2.1 = 0 from h0, mul_zero]⟩ }
      (hflatδ x₀) (hnn x₀) (hQd x₀) hHd
      (fun x hx hp => ⟨⟨(hball x hx).2.1, (hm.mapsTo x (hball x hx).1 hp).1⟩,
        (hm.smooth x (hball x hx).1).mdifferentiableAt (by simp)⟩)
      (mem_ball_self hε) ⟨(z₁, 0, u₁) + s • v, hsb, fun i => ?_⟩
    · exact (contDiff_fst.fst.prodMk
        ((((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp contDiff_snd).mul
          contDiff_fst.snd.fst).prodMk ((hL's.comp (contDiff_fst.fst.prodMk (contDiff_snd.prodMk
            (contDiff_fst.snd.fst.smul contDiff_fst.snd.snd)))).clm_apply
              contDiff_fst.snd.snd))).contDiffOn
    · obtain ⟨hinj, htgt, -⟩ := hpt x hx t
      obtain ⟨hxO, hnn'⟩ := (hm.mem_iff x).1 hd
      exact ⟨hxO.1.1, htgt, mul_nonneg (Real.smoothTransition.nonneg t) (hnn' 0),
        fun h0 => hxO.2.2 (hinj (h0.trans (map_zero _).symm))⟩
    · rw [map_add, map_smul, smul_eq_mul]
      exact add_pos_of_nonneg_of_pos (le_refl (0 : ℝ)) (mul_pos hs0 (hv i))
  have hflat' : ∀ x₀ : M, ∀ q ∈ diagonalDomain e x₀, q.2.1 = 0 →
      IsFlatBothWays μ₃ (diagonalMap x₀) (diagonalDomain e x₀) diagonalDepth q := by
    intro x₀ q hq h0
    have hm := isPolarMap_diagonal e x₀
    refine ⟨hflat x₀ q hq h0, ?_⟩
    set R : E₃ × ℝ × E₃ → E₃ × ℝ × E₃ := fun x => (x.1 + x.2.1 • x.2.2, x.2.1, -x.2.2)
    have hR : ∀ x ∈ diagonalOpen e x₀, R x ∈ diagonalOpen e x₀ := fun x hx =>
      ⟨hx.2.1, by simpa [R] using hx.1, neg_ne_zero.2 hx.2.2⟩
    have hqO := ((hm.mem_iff q).1 hq).1
    have hRq : R q ∈ diagonalDomain e x₀ :=
      (hm.mem_iff _).2 ⟨hR q hqO, fun _ => show (0 : ℝ) ≤ q.2.1 by rw [h0]⟩
    refine (hflat x₀ _ hRq h0).reparametrise (R := R) hm.isOpen hqO
      (ContDiff.contDiffOn (by fun_prop)) (fun x hx hp => ⟨hp,
        (hm.smooth _ (hR x hx.2)).mdifferentiableAt (by simp),
        Eventually.of_forall fun y => ?_⟩)
      (fun x hx => (hm.mem_iff _).2 ⟨hR x hx.2, ((hm.mem_iff x).1 hx.1).2⟩)
      fun x hx i hi => ⟨i, hi, fun v hv => ?_⟩
    · simp [R, diagonalMap, polarMap]
    · exact depth_fderiv_eq_zero ((by fun_prop : Differentiable ℝ R) x) hi
        (Eventually.of_forall fun y hy => hy) hv
  -- the cut-off
  set K : Set (M × M) := {p | p.1 = p.2 ∧ p.1 ∉ B}
  have hK : IsClosed K := (isClosed_eq continuous_fst continuous_snd).inter
    (hB.preimage continuous_fst).isClosed_compl
  set O' : Set (M × M) := O ∩ {p | p.1 ≠ e 0 ∧ p.2 ≠ e 0}
  have hO' : IsOpen O' := hO.inter ((isOpen_compl_singleton.preimage continuous_fst).inter
    (isOpen_compl_singleton.preimage continuous_snd))
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I₂ (n := ⊤)
    hO'.isClosed_compl hK (disjoint_left.2 fun p hp hpK => hp (by
      obtain ⟨x, y⟩ := p
      obtain ⟨rfl : x = y, hxB⟩ := hpK
      exact ⟨hDO x, fun h' => hxB (show x ∈ B by rw [show x = e 0 from h']; exact h0B),
        fun h' => hxB (show x ∈ B by rw [show x = e 0 from h']; exact h0B)⟩))
  set χ : M × M → ℝ := fun p => f p
  have hχ : ContMDiff I₂ 𝓘(ℝ, ℝ) ∞ χ := f.contMDiff
  have hsupp : tsupport χ ⊆ O' := fun p hp => by
    by_contra hc
    exact (notMem_tsupport_iff_eventuallyEq.2 ((mem_nhdsSet_iff_forall.1 hf0 p hc))) hp
  set γ := fun p => χ p • μ₃ p
  have hγ : IsSmoothFormOn I₂ (finitePairs e) γ :=
    (hμ.mono fun p hp => ⟨(hp.2 : p ∈ O), hp.1.1⟩).fun_smul hχ fun p hp => (hsupp hp).1
  have hline : ∀ {p : M × M}, p.1 = e 0 ∨ p.2 = e 0 → p ∉ tsupport χ := fun hp hmem =>
    hp.elim (hsupp hmem).2.1 (hsupp hmem).2.2
  have hcut0 : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {m : ℕ} {Q : P → M × M}
      {dom Ω : Set P} {depth : Fin m → P →L[ℝ] ℝ} {q : P}, IsPolarMap e Q dom depth Ω → q ∈ dom →
      ((Q q).1 = e 0 ∨ (Q q).2 = e 0) →
      IsFlatBothWays γ Q dom depth q ∧
        IsFlatBothWays (Manifold.extDeriv I₂ γ) Q dom depth q := by
    intro P _ _ m Q dom Ω depth q hQ hq hl
    have c1 := IsFlatAt.cutoff (dom := dom) (depth := depth) hχ hμ hμd (hQ.eventually_smooth hq)
      fun hmem => absurd hmem (hline hl)
    have c2 := IsFlatAt.cutoff (dom := dom) (depth := depth) hχ hμ hμd
      (hQ.swap.eventually_smooth hq) fun hmem => absurd hmem (hline hl.symm)
    exact ⟨⟨c1.1, c2.1⟩, c1.2, c2.2⟩
  have hd : ∀ x₀ : M, ∀ q ∈ diagonalDomain e x₀, q.2.1 = 0 →
      IsFlatBothWays γ (diagonalMap x₀) (diagonalDomain e x₀) diagonalDepth q ∧
        IsFlatBothWays (Manifold.extDeriv I₂ γ) (diagonalMap x₀) (diagonalDomain e x₀)
          diagonalDepth q := by
    intro x₀ q hq h0
    have hm := isPolarMap_diagonal e x₀
    have hδf := (hδ₀t.diagonal x₀ q hq h0)
    have hqO : diagonalMap x₀ q ∈ O := by
      simpa [diagonalMap, polarMap, h0] using hDO ((extChartAt (𝓡 3) x₀).symm q.1)
    have hev : ∀ {Q : E₃ × ℝ × E₃ → M × M},
        IsPolarMap e Q (diagonalDomain e x₀) diagonalDepth (diagonalOpen e x₀) → Q q ∈ O →
        ∀ᶠ x in 𝓝 q, x ∈ diagonalDomain e x₀ → (∀ i, 0 < diagonalDepth i x) → Q x ∈ V :=
      fun {Q} hQ hmem => ((hQ.eventually_smooth hq).self_of_nhds.continuousAt.eventually
        (hO.eventually_mem hmem)).mono fun x hx hxd hp =>
          ⟨hx, (hQ.mapsTo x ((hQ.mem_iff x).1 hxd).1 hp).1⟩
    have hswapO : (Prod.swap ∘ diagonalMap x₀) q ∈ O := by
      simpa [diagonalMap, polarMap, h0] using hDO ((extChartAt (𝓡 3) x₀).symm q.1)
    have c1 := IsFlatAt.cutoff hχ hμ hμd (hm.eventually_smooth hq) fun _ =>
      ⟨(hflat' x₀ q hq h0).1, hδf.1, hev hm hqO⟩
    have c2 := IsFlatAt.cutoff hχ hμ hμd (hm.swap.eventually_smooth hq) fun _ =>
      ⟨(hflat' x₀ q hq h0).2, hδf.2, hev hm.swap hswapO⟩
    exact ⟨⟨c1.1, c2.1⟩, c1.2, c2.2⟩
  have h1' : ∀ x₀ q, q ∈ firstDomain e r x₀ → q.1 = 0 → _ := fun x₀ q hq (h0 : q.1 = 0) =>
    hcut0 (isPolarMap_first hs x₀) hq (Or.inl (show e (q.1 • q.2.1) = e 0 by rw [h0, zero_smul]))
  have h2' : ∀ q, q ∈ infinityDomain r → q.1 = 0 → _ := fun q hq (h0 : q.1 = 0) =>
    hcut0 (isPolarMap_infinity hs) hq (Or.inl (show e (q.1 • q.2.2.1) = e 0 by rw [h0, zero_smul]))
  have h3' : ∀ q, q ∈ fasterDomain r → q.1 = 0 → _ := fun q hq (h0 : q.1 = 0) =>
    hcut0 (isPolarMap_faster hs) hq
      (Or.inl (show e ((q.1 * q.2.1) • q.2.2.1) = e 0 by rw [h0, zero_mul, zero_smul]))
  have hcor := h.isCorrection_antisymmetrisation hs
    ⟨hγ, fun x q a b => (hd x q a b).1, fun x q a b => (h1' x q a b).1,
      fun q a b => (h2' q a b).1, fun q a b => (h3' q a b).1⟩
    ⟨hγ.extDeriv (isOpen_finitePairs e), fun x q a b => (hd x q a b).2,
      fun x q a b => (h1' x q a b).2, fun q a b => (h2' q a b).2, fun q a b => (h3' q a b).2⟩
    (1 / 2 : ℝ)
  -- where the new form vanishes
  set Z : Set (M × M) := Prod.fst ⁻¹' B ∪ (tsupport χ)ᶜ
  have hZ : IsOpen Z := (hB.preimage continuous_fst).union (isClosed_tsupport χ).isOpen_compl
  have hγ0 : ∀ p ∈ Z, γ p = 0 := fun p hp => hp.elim
    (fun h' => show χ p • μ₃ p = 0 by rw [hμ0 p h', smul_zero])
    fun h' => show χ p • μ₃ p = 0 by rw [image_eq_zero_of_notMem_tsupport h', zero_smul]
  have hdγ0 : ∀ p ∈ Z, Manifold.extDeriv I₂ γ p = 0 := fun p hp => by
    rw [extDeriv_congr_of_eqOn hZ
      (η' := ((0 : ℝ) • γ : (p : M × M) → TangentSpace I₂ p [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y hy => by rw [Pi.smul_apply, hγ0 y hy, smul_zero]) hp, Manifold.extDeriv_smul]
    simp
  set Y : Set (M × M) := interior {p | χ p = 1}
  have hdγ1 : ∀ p ∈ Y, p ∈ finitePairs e → Manifold.extDeriv I₂ γ p = δ p := fun p hp hf => by
    have hpO : p ∈ O := (hsupp (subset_tsupport χ (show χ p ≠ 0 by
      rw [show χ p = 1 from (interior_subset (s := {p | χ p = 1}) hp)]; exact one_ne_zero))).1
    rw [extDeriv_congr_of_eqOn isOpen_interior
      (fun y hy => show χ y • μ₃ y = μ₃ y by
        rw [show χ y = 1 from (interior_subset (s := {p | χ p = 1}) hy), one_smul]) hp,
      hμd p ⟨hpO, hf.1⟩, hδeq p hf]
  refine ⟨_, _, (Y ∩ Prod.swap ⁻¹' Y) ∪ ((Z ∩ Prod.swap ⁻¹' Z) ∩
    (Prod.fst ⁻¹' B ∪ Prod.snd ⁻¹' B)), hcor,
    (isOpen_interior.inter (isOpen_interior.preimage continuous_swap)).union
      ((hZ.inter (hZ.preimage continuous_swap)).inter hBo), fun p hp => ?_, fun p hp hf => ?_⟩
  · obtain ⟨x, y⟩ := p
    rcases hp with hp | hp | hp
    · obtain rfl : x = y := hp
      by_cases hxB : x ∈ B
      · exact Or.inr ⟨⟨Or.inl hxB, Or.inl hxB⟩, Or.inl hxB⟩
      · have : (x, x) ∈ Y := mem_interior_iff_mem_nhds.2
          (mem_nhdsSet_iff_forall.1 hf1 (x, x) ⟨rfl, hxB⟩)
        exact Or.inl ⟨this, this⟩
    · obtain rfl : x = e 0 := hp
      exact Or.inr ⟨⟨Or.inl h0B, Or.inr (hline (Or.inr rfl))⟩, Or.inl h0B⟩
    · obtain rfl : y = e 0 := hp
      exact Or.inr ⟨⟨Or.inr (hline (Or.inr rfl)), Or.inl h0B⟩, Or.inr h0B⟩
  · simp only [Pi.sub_apply, Pi.smul_apply]
    have hsw : ∀ c : TangentSpace I₂ p.swap [⋀^Fin 2]→L[ℝ] ℝ,
        Manifold.extDeriv I₂ γ p.swap = c →
        ∀ θ : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ, θ p.swap = c →
          pullback I₂ I₂ Prod.swap (Manifold.extDeriv I₂ γ) p = pullback I₂ I₂ Prod.swap θ p :=
      fun c hc θ hθ => ContinuousAlternatingMap.ext fun (v : Fin 2 → E₃ × E₃) => by
        rw [pullback_swap_apply, pullback_swap_apply, hc, hθ]
    rcases hp with ⟨hp1, hp2⟩ | ⟨⟨hp1, hp2⟩, hpB⟩
    · rw [hsw _ (hdγ1 _ hp2 (swap_mem_finitePairs hf)) δ rfl, h.antisymm p hf, hdγ1 p hp1 hf,
        sub_neg_eq_add]
      module
    · rw [hsw _ (hdγ0 _ hp2) 0 rfl, hzero p hf hpB, hdγ0 p hp1,
        show pullback I₂ I₂ Prod.swap (0 : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ) p = 0
          from congrFun (pullback_zero _) p]
      simp

end Manifold3.KKT

end
