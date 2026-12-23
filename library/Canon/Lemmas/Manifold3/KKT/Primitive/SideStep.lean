/-
The correction that clears a reducible form near the faces where one point is at infinity.
-/
import Canon.Lemmas.Manifold3.KKT.Primitive.Contraction
import Canon.Lemmas.Manifold3.KKT.Primitive.Step

/-!
# The step at the faces where one point is at infinity

A reducible two-form that vanishes on the pairs of points both near infinity has, on the pairs
whose first point is near infinity, the primitive obtained by pushing this point to infinity.  It
vanishes where the second point is near infinity, so, cut off in the first point and
antisymmetrised, it corrects the form to one that vanishes where either point is near infinity.

## Main definitions and results

* `Manifold3.KKT.sideDomain`, `Manifold3.KKT.sideContraction`: the parameters and the contraction.
* `Manifold3.KKT.restrictedForm`: a form on pairs of distinct finite points, extended by zero.
* `Manifold3.KKT.exists_sideCorrection`: the correction.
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

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] {n : ℕ}

/-- The parameters of the polar map of the first point at infinity with this point within the
radius and the second one anywhere in the chart. -/
def sideDomain (ρ : ℝ) (x₀ : M) : Set (ℝ × E₃ × E₃) :=
  {q | 0 ≤ q.1 ∧ q.2.1 ≠ 0 ∧ ‖q.1 • q.2.1‖ < ρ ∧ q.2.2 ∈ (extChartAt (𝓡 3) x₀).target}

/-- The contraction that pushes the first point to infinity. -/
def sideContraction (e : E₃ → M) (p : (M × M) × ℝ) : M × M :=
  (e (Real.smoothTransition p.2 • endCoord e p.1.1), p.1.2)

open Classical in
/-- The form at the pairs of distinct finite points, extended by zero. -/
def restrictedForm (e : E₃ → M) (α : (p : M × M) → TangentSpace I₂ p [⋀^Fin n]→L[ℝ] ℝ) :
    (p : M × M) → TangentSpace I₂ p [⋀^Fin n]→L[ℝ] ℝ :=
  fun p => if p ∈ finitePairs e then α p else 0

variable {e : E₃ → M} {r ρ σ : ℝ} {α : (p : M × M) → TangentSpace I₂ p [⋀^Fin n]→L[ℝ] ℝ}

/-- The extension at a pair of distinct finite points. -/
theorem restrictedForm_apply {p : M × M} (hp : p ∈ finitePairs e) :
    restrictedForm e α p = α p :=
  if_pos hp

/-- The extension vanishes where the form does. -/
theorem restrictedForm_eq_zero {p : M × M} (h : p ∈ finitePairs e → α p = 0) :
    restrictedForm e α p = 0 := by
  by_cases hp : p ∈ finitePairs e
  · rw [restrictedForm_apply hp, h hp]
  · exact if_neg hp

variable [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {d : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ}

section Form

variable (hs : IsStandardAtInfinity o e r τ)
  (hz : ∀ p ∈ finitePairs e, p.1 ∈ e '' ball 0 ρ → p.2 ∈ e '' ball 0 ρ → d p = 0)

include hs

/-- The image of a ball within the radius is open. -/
theorem isOpen_endBall (hρ : ρ ≤ r) : IsOpen (e '' ball 0 ρ) :=
  hs.1.isOpen_image isOpen_ball fun _ hw => hs.mem_ball ((mem_ball_zero_iff.1 hw).trans_le hρ)

include hz

/-- **The extension is smooth and closed** where the first point is finite and near infinity. -/
theorem isSmoothFormOn_restrictedForm [T2Space M] (hd : IsReducible e r d) (hρ0 : 0 < ρ)
    (hρ : ρ ≤ r) :
    IsSmoothFormOn I₂ ((e '' (ball 0 ρ \ {0})) ×ˢ univ) (restrictedForm e d) ∧
      ∀ p ∈ (e '' (ball 0 ρ \ {0})) ×ˢ (univ : Set M),
        Manifold.extDeriv I₂ (restrictedForm e d) p = 0 := by
  set K := e '' ball 0 ρ
  have hO : IsOpen (K ×ˢ K) := (isOpen_endBall hs hρ).prod (isOpen_endBall hs hρ)
  have hzero : ∀ p ∈ K ×ˢ K, restrictedForm e d p = 0 := fun p hp =>
    restrictedForm_eq_zero fun hp' => hz p hp' hp.1 hp.2
  have hcases : ∀ p ∈ (e '' (ball 0 ρ \ {0})) ×ˢ (univ : Set M),
      p ∈ K ×ˢ K ∨ p ∈ finitePairs e := by
    rintro p ⟨⟨w, ⟨hw, hw0⟩, hwp⟩, -⟩
    by_cases hp2 : p.2 ∈ K
    · exact Or.inl ⟨⟨w, hw, hwp⟩, hp2⟩
    · refine Or.inr ⟨fun h12 => hp2 (h12 ▸ ⟨w, hw, hwp⟩), ?_,
        fun h2 => hp2 (h2 ▸ mem_image_of_mem e (mem_ball_self hρ0))⟩
      rw [← hwp]
      exact apply_ne_infinity hs ((mem_ball_zero_iff.1 hw).trans_le hρ) hw0
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩ <;> rcases hcases p hp with h | h
  · exact ((isSmoothFormOn_zero (U := K ×ˢ K)).congr hO hzero) p h
  · exact (hd.tame.smooth.congr (isOpen_finitePairs e) fun _ => restrictedForm_apply) p h
  · rw [extDeriv_congr_of_eqOn hO (η' := (0 : ℝ) • restrictedForm e d)
      (fun y hy => by rw [Pi.smul_apply, hzero y hy, smul_zero]) h, Manifold.extDeriv_smul]
    simp
  · rw [extDeriv_congr_of_eqOn (isOpen_finitePairs e) (fun _ => restrictedForm_apply) h,
      hd.closed p h]

/-- **The extension is flat along the polar map** of the first point at infinity, the second
one anywhere. -/
theorem isFlatAlong_restrictedForm [T2Space M] (hd : IsReducible e r d) (hρ0 : 0 < ρ)
    (hρ : ρ ≤ r) (x₀ : M) :
    IsFlatAlong I₂ (restrictedForm e d) (firstMap e x₀) (sideDomain ρ x₀) (firstDepth _) := by
  set φ := extChartAt (𝓡 3) x₀
  refine IsFlatAlong.of_isFlatAt ?_ fun q hq => ?_
  · intro q hq
    have hlim : Tendsto (fun s : ℝ => q + s • ((1, 0, 0) : ℝ × E₃ × E₃)) (𝓝[>] 0) (𝓝 q) := by
      have hc : Continuous fun s : ℝ => q + s • ((1, 0, 0) : ℝ × E₃ × E₃) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    have hn : Continuous fun x : ℝ × E₃ × E₃ => ‖x.1 • x.2.1‖ := by fun_prop
    filter_upwards [hlim.eventually (hn.continuousAt.eventually (gt_mem_nhds hq.2.2.1)),
      self_mem_nhdsWithin] with s hs' (hs0 : (0 : ℝ) < s)
    have h1 : 0 < (q + s • ((1, 0, 0) : ℝ × E₃ × E₃)).1 := by
      simpa using add_pos_of_nonneg_of_pos hq.1 hs0
    refine ⟨⟨h1.le, ?_, hs', ?_⟩, fun _ => h1⟩
    · simpa using hq.2.1
    · simpa using hq.2.2.2
  · obtain ⟨hq1, hq2, hq3, hq4⟩ := hq
    by_cases hy : φ.symm q.2.2 ∈ e '' ball 0 ρ
    · refine IsFlatAt.of_eventually_eq_zero ?_
      have hc : ContinuousAt (fun x : ℝ × E₃ × E₃ => φ.symm x.2.2) q :=
        ContinuousAt.comp (g := φ.symm) (f := fun x : ℝ × E₃ × E₃ => x.2.2)
          (contMDiffAt_chartInverse x₀ hq4).continuousAt continuous_snd.snd.continuousAt
      filter_upwards [hc.eventually ((isOpen_endBall hs hρ).eventually_mem hy)] with x hx hxd _
      exact restrictedForm_eq_zero fun hp =>
        hz _ hp (mem_image_of_mem e (mem_ball_zero_iff.2 hxd.2.2.1)) hx
    · have hm := isPolarMap_first hs x₀
      have hqO : q ∈ firstOpen e r x₀ := ⟨⟨hq2, hq3.trans_le hρ⟩, hq4,
        fun h => hy (h ▸ mem_image_of_mem e (mem_ball_self hρ0)),
        fun h => hy (h ▸ mem_image_of_mem e (mem_ball_zero_iff.2 hq3))⟩
      have hR : IsFlatAt I₂ d (firstMap e x₀) (sideDomain ρ x₀) (firstDepth _) q :=
        IsFlatAt.reparametrise (R := id) ((hd.tame.isFlatAlong_first hs x₀).isFlatAt q) hm.isOpen
          hqO contDiffOn_id
          (fun x hx hp => ⟨hp, (hm.smooth x hx.2).mdifferentiableAt (by simp), EventuallyEq.rfl⟩)
          (fun x hx => (hm.mem_iff x).2 ⟨hx.2, fun _ => hx.1.1⟩)
          fun x hx i hi => ⟨i, hi, fun v hv => by rwa [fderiv_id, ContinuousLinearMap.id_apply]⟩
      exact hR.congr ((hm.isOpen.eventually_mem hqO).mono fun x hx _ hp =>
        restrictedForm_apply (hm.mapsTo x hx hp))

/-- **The contraction lifts** from the coordinates at each pair with the first point finite and
near infinity. -/
theorem hasLiftsFrom_sideContraction [T2Space M] (hd : IsReducible e r d) (hρ0 : 0 < ρ)
    (hρ : ρ ≤ r) (hσ : σ ≤ ρ) :
    HasLiftsFrom I₂ (sideContraction e) (restrictedForm e d)
      ((e '' (ball 0 σ \ {0})) ×ˢ univ) (ℝ × E₃ × E₃) 1 := by
  rintro ⟨x, y⟩ ⟨⟨w, ⟨hw, hw0 : w ≠ 0⟩, rfl : e w = x⟩, -⟩
  have hwσ : ‖w‖ < σ := mem_ball_zero_iff.1 hw
  set φ := extChartAt (𝓡 3) (e w)
  set ψ := extChartAt (𝓡 3) y
  set a : E₃ → E₃ := fun z => endCoord e (φ.symm z)
  have hza : a (φ (e w)) = w := by
    show endCoord e (φ.symm (φ (e w))) = w
    rw [φ.left_inv (mem_extChartAt_source _),
      hs.1.endCoord_apply (hs.mem_ball (hwσ.trans_le (hσ.trans hρ)))]
  have hloc : ∀ᶠ z in 𝓝 (φ (e w)), z ∈ φ.target ∧ e (a z) = φ.symm z ∧
      ContDiffAt ℝ ∞ a z ∧ ‖a z‖ < σ ∧ a z ≠ 0 := by
    have hzt := mem_extChartAt_target (I := 𝓡 3) (e w)
    have hc := (contMDiffAt_chartInverse (e w) hzt).continuousAt
    have h1 : ∀ᶠ z in 𝓝 (φ (e w)), z ∈ φ.target ∧ e (a z) = φ.symm z ∧ ContDiffAt ℝ ∞ a z := by
      have h2 : φ.symm (φ (e w)) = e w := φ.left_inv (mem_extChartAt_source _)
      filter_upwards [(isOpen_extChartAt_target (I := 𝓡 3) (e w)).mem_nhds hzt,
        hc.eventually (h2 ▸ eventually_endCoord hs (hwσ.trans_le (hσ.trans hρ)))] with z hz' h3
      exact ⟨hz', h3.1,
        contMDiffAt_iff_contDiffAt.1 (h3.2.1.comp z (contMDiffAt_chartInverse (e w) hz'))⟩
    filter_upwards [h1, h1.self_of_nhds.2.2.continuousAt.norm.eventually
      (gt_mem_nhds (hza.symm ▸ hwσ)), h1.self_of_nhds.2.2.continuousAt.eventually_ne
        (hza.symm ▸ hw0)] with z hz' h4 h5
    exact ⟨hz'.1, hz'.2.1, hz'.2.2, h4, h5⟩
  have hloc2 : ∀ᶠ z in 𝓝 (φ (e w), ψ y), (z.1 ∈ φ.target ∧ e (a z.1) = φ.symm z.1 ∧
      ContDiffAt ℝ ∞ a z.1 ∧ ‖a z.1‖ < σ ∧ a z.1 ≠ 0) ∧ z.2 ∈ ψ.target :=
    ((continuousAt_fst (p := (φ (e w), ψ y))).eventually hloc).and
      ((continuousAt_snd (p := (φ (e w), ψ y))).eventually
        ((isOpen_extChartAt_target y).eventually_mem (mem_extChartAt_target y)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hloc2
  have hlt : ∀ t : ℝ, ∀ u : E₃, ‖Real.smoothTransition t • u‖ ≤ ‖u‖ := fun t u => by
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg t)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one t)
  have hchart : extChartAt I₂ (e w, y) = φ.prod ψ := extChartAt_prod _
  refine ⟨firstMap e y, sideDomain ρ y, firstDepth _, ball (φ (e w), ψ y) ε,
    fun z => (Real.smoothTransition z.2, a z.1.1, z.1.2), ?_, fun z hz' => ?_,
    isFlatAlong_restrictedForm hs hz hd hρ0 hρ y, fun q hq _ => hq.1, fun q hq _ => ?_, ?_⟩
  · rw [hchart]
    exact mem_ball_self hε
  · obtain ⟨⟨h1, h2, -, h4, h5⟩, h6⟩ := hball z hz'
    rw [hchart]
    exact ⟨⟨h1, h6⟩, ⟨a z.1, ⟨mem_ball_zero_iff.2 h4, h5⟩, h2⟩, mem_univ _⟩
  · exact (((hs.1.contMDiffAt (hs.mem_ball (hq.2.2.1.trans_le hρ))).comp q
      ((contDiff_fst.smul contDiff_snd.fst).contMDiff.contMDiffAt)).prodMk
        ((contMDiffAt_chartInverse y hq.2.2.2).comp q
          contDiff_snd.snd.contMDiff.contMDiffAt)).mdifferentiableAt (by simp)
  · refine ⟨isOpen_ball, convex_ball _ _, fun z _ => iff_of_true (mem_univ z) fun i => i.elim0,
      fun z hz' => ?_, fun z hz' _ t => ?_, fun z hz' _ t ht _ => ?_, fun z hz' _ t ht => ?_,
      fun z hz' _ t ht => ⟨0, Real.smoothTransition.zero_of_nonpos ht⟩, fun i => i.elim0⟩
    · have ha : ContDiffAt ℝ ∞ a z.1.1 := (hball z.1 hz'.1).1.2.2.1
      exact (Real.smoothTransition.contDiff.contDiffAt.comp z contDiffAt_snd).contDiffWithinAt.prodMk
        ((ha.comp z (contDiffAt_fst.comp z contDiffAt_fst)).prodMk
          (contDiffAt_snd.comp z contDiffAt_fst)).contDiffWithinAt
    · obtain ⟨⟨-, -, -, h4, h5⟩, h6⟩ := hball z hz'
      exact ⟨Real.smoothTransition.nonneg t, h5, ((hlt t _).trans_lt h4).trans_le hσ, h6⟩
    · exact Real.smoothTransition.pos_of_pos ht
    · obtain ⟨⟨h1, h2, -, -, -⟩, h6⟩ := hball z hz'
      rw [hchart]
      rfl

end Form

variable [T2Space M]

/-- **The step at the faces where one point is at infinity.** A reducible form vanishing on the
pairs of points near infinity is corrected to one that vanishes where either point is near
infinity. -/
theorem exists_sideCorrection (hs : IsStandardAtInfinity o e r τ) (hd : IsReducible e r d)
    (hρ0 : 0 < ρ) (hρ : ρ ≤ r)
    (hz : ∀ p ∈ finitePairs e, p.1 ∈ e '' ball 0 ρ → p.2 ∈ e '' ball 0 ρ → d p = 0) :
    ∃ μ d' ρ', 0 < ρ' ∧ ρ' ≤ ρ ∧ IsCorrection e r d μ d' ∧
      ∀ p ∈ finitePairs e, p.1 ∈ e '' ball 0 ρ' ∨ p.2 ∈ e '' ball 0 ρ' → d' p = 0 := by
  -- the primitive on the pairs with first point near infinity
  set σ := ρ / 4 with hσdef
  have hσρ : σ ≤ ρ := by linarith
  have hσ0 : 0 < σ := by linarith
  have hin : ∀ w : E₃, ‖w‖ < σ → w ∈ ball (0 : E₃) 1 := fun w hw =>
    hs.mem_ball (hw.trans_le (hσρ.trans hρ))
  set δ := restrictedForm e d
  set V := (e '' (ball 0 σ \ {0})) ×ˢ (univ : Set M)
  set F := (e '' (ball 0 ρ \ {0})) ×ˢ (univ : Set M)
  set K := e '' ball 0 ρ
  set H := sideContraction e
  have hV : IsOpen V :=
    (hs.1.isOpen_image (isOpen_ball.sdiff isClosed_singleton)
      fun w hw => hin w (mem_ball_zero_iff.1 hw.1)).prod isOpen_univ
  have hlt : ∀ (t : ℝ) (u : E₃), ‖Real.smoothTransition t • u‖ ≤ ‖u‖ := fun t u => by
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg t)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one t)
  have hHs : ∀ p ∈ V, ∀ t : ℝ, ContMDiffAt (I₂.prod 𝓘(ℝ)) I₂ ∞ H (p, t) := by
    rintro ⟨x, y⟩ ⟨⟨w, ⟨hw, -⟩, rfl : e w = x⟩, -⟩ t
    have hw' := mem_ball_zero_iff.1 hw
    refine ContMDiffAt.prodMk ?_ (contMDiffAt_snd.comp _ contMDiffAt_fst)
    have h1 : ContMDiffAt (I₂.prod 𝓘(ℝ)) 𝓘(ℝ, E₃) ∞
        (fun p : (M × M) × ℝ => Real.smoothTransition p.2 • endCoord e p.1.1) ((e w, y), t) :=
      (Real.smoothTransition.contDiff.contDiffAt.contMDiffAt.comp _ contMDiffAt_snd).smul
        ((hs.1.contMDiffAt_endCoord (hin w hw')).comp_of_eq (contMDiffAt_fst.comp _ contMDiffAt_fst)
          rfl)
    refine (hs.1.contMDiffAt ?_).comp_of_eq h1 rfl
    rw [hs.1.endCoord_apply (hin w hw')]
    exact hin _ ((hlt t w).trans_lt hw')
  have hHK : ∀ p ∈ V, ∀ t : ℝ, (H (p, t)).1 ∈ K ∧ (0 < t → H (p, t) ∈ F) := by
    rintro ⟨x, y⟩ ⟨⟨w, ⟨hw, hw0 : w ≠ 0⟩, rfl : e w = x⟩, -⟩ t
    have hw' := mem_ball_zero_iff.1 hw
    have hb : Real.smoothTransition t • w ∈ ball (0 : E₃) ρ :=
      mem_ball_zero_iff.2 (((hlt t w).trans_lt hw').trans_le hσρ)
    have he : endCoord e (e w) = w := hs.1.endCoord_apply (hin w hw')
    refine ⟨⟨_, hb, ?_⟩, fun ht => ⟨⟨_, ⟨hb,
      smul_ne_zero (Real.smoothTransition.pos_of_pos ht).ne' hw0⟩, ?_⟩, mem_univ _⟩⟩
    all_goals show e _ = e (Real.smoothTransition t • endCoord e (e w))
    all_goals rw [he]
  have hH1 : ∀ p ∈ V, H (p, 1) = p := by
    rintro ⟨x, y⟩ ⟨⟨w, ⟨hw, -⟩, rfl : e w = x⟩, -⟩
    show (e (Real.smoothTransition (1 : ℝ) • endCoord e (e w)), y) = (e w, y)
    rw [Real.smoothTransition.one, one_smul,
      hs.1.endCoord_apply (hin w (mem_ball_zero_iff.1 hw))]
  have hHd : ∀ p ∈ V, ∀ t : ℝ, MDifferentiableAt (I₂.prod 𝓘(ℝ)) I₂ H (p, t) :=
    fun p hp t => (hHs p hp t).mdifferentiableAt (by simp)
  obtain ⟨hδ, hδd⟩ := isSmoothFormOn_restrictedForm hs hz hd hρ0 hρ
  have hsm := isSmoothFormOn_contractedForm hHd
    (hasLiftsFrom_sideContraction hs hz hd hρ0 hρ hσρ)
  have hcl := extDeriv_contractedForm hV hHs (fun p hp t ht => (hHK p hp t).2 ht) hδ hδd hsm
  set μ₀ := contractionPrimitive I₂ H δ
  have hμ₀ : IsSmoothFormOn I₂ V μ₀ := isSmoothFormOn_contractionPrimitive hV hsm
  have hμ₀d : ∀ p ∈ V, Manifold.extDeriv I₂ μ₀ p = δ p := fun p hp =>
    extDeriv_contractionPrimitive hV hHs hH1 hsm hcl hp
  have hμ₀z : ∀ p ∈ V, p.2 ∈ K → μ₀ p = 0 := by
    intro p hp hp2
    refine ContinuousAlternatingMap.ext fun (v : Fin 1 → E₃ × E₃) => ?_
    refine (timeIntegral_apply hsm hp v).trans
      ((intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t _ => ?_).trans intervalIntegral.integral_zero)
    show (if t ≤ 0 then 0 else pullback (I₂.prod 𝓘(ℝ)) I₂ H δ (p, t)) _ = 0
    split_ifs
    · rfl
    · rw [pullback_apply, show δ (H (p, t)) = 0 from
        restrictedForm_eq_zero fun h' => hz _ h' (hHK p hp t).1 hp2]
      rfl
  -- the cut-off
  let b : ContDiffBump (0 : E₃) := ⟨σ / 4, σ / 2, by linarith, by linarith⟩
  set A := e '' closedBall 0 (σ / 2)
  have hσ2 : σ / 2 < 1 := by linarith [hs.2.2.1]
  have hA : IsClosed A := hs.1.isClosed_image_closedBall hσ2
  have hb0 : ∀ w ∈ ball (0 : E₃) 1, w ∉ closedBall (0 : E₃) (σ / 2) → b w = 0 := fun w _ hw =>
    b.zero_of_le_dist (not_le.1 fun h => hw (mem_closedBall.2 h)).le
  set χ : M × M → ℝ := fun p => endExtension e b p.1
  have hχ : ContMDiff I₂ 𝓘(ℝ, ℝ) ∞ χ := fun p =>
    (hs.1.contMDiffAt_endExtension hσ2 hb0 fun _ _ _ => b.contDiff.contDiffAt).comp p
      contMDiffAt_fst
  have hχ0 : ∀ p : M × M, p.1 ∉ A → χ p = 0 := fun p hp =>
    (hs.1.endExtension_eventuallyEq_zero hσ2 hb0 hp).self_of_nhds
  have hAσ : A ⊆ e '' ball 0 σ := image_mono (closedBall_subset_ball (by linarith))
  have hAK : A ⊆ K := hAσ.trans (image_mono (ball_subset_ball hσρ))
  have hsupp : tsupport χ ⊆ A ×ˢ univ := closure_minimal
    (fun p hp => ⟨by_contra fun h => hp (hχ0 p h), mem_univ _⟩) (hA.prod isClosed_univ)
  have hfp : ∀ p ∈ finitePairs e, p.1 ∈ e '' ball 0 σ → p ∈ V := by
    rintro p hp ⟨w, hw, hwp⟩
    exact ⟨⟨w, ⟨hw, fun h0 => hp.2.1 (by rw [← hwp, mem_singleton_iff.1 h0])⟩, hwp⟩, mem_univ _⟩
  set γ : (p : M × M) → TangentSpace I₂ p [⋀^Fin 1]→L[ℝ] ℝ := fun p => χ p • μ₀ p with hγdef
  have hγ : IsSmoothFormOn I₂ (finitePairs e) γ :=
    (hμ₀.mono fun p hp => hfp p hp.1 hp.2.1).fun_smul (U := (e '' ball 0 σ) ×ˢ univ) hχ
      (hsupp.trans (prod_mono hAσ Subset.rfl))
  -- where it vanishes
  set Z : Set (M × M) := finitePairs e ∩ (Aᶜ ×ˢ univ ∪ univ ×ˢ K) with hZdef
  have hZo : IsOpen Z := (isOpen_finitePairs e).inter
    ((hA.isOpen_compl.prod isOpen_univ).union (isOpen_univ.prod (isOpen_endBall hs hρ)))
  have hγZ : ∀ p ∈ Z, γ p = 0 := by
    rintro p ⟨hp, h⟩
    show χ p • μ₀ p = 0
    by_cases hp1 : p.1 ∈ A
    · have hp2 : p.2 ∈ K := h.resolve_left (fun h' => h'.1 hp1) |>.2
      rw [hμ₀z p (hfp p hp (hAσ hp1)) hp2, smul_zero]
    · rw [hχ0 p hp1, zero_smul]
  have hdγZ : ∀ p ∈ Z, Manifold.extDeriv I₂ γ p = 0 := fun p hp => by
    rw [extDeriv_congr_of_eqOn hZo (η' := (0 : ℝ) • γ)
      (fun y hy => by rw [Pi.smul_apply, hγZ y hy, smul_zero]) hp, Manifold.extDeriv_smul]
    simp
  have hboth : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {m : ℕ} {Q : P → M × M}
      {dom O : Set P} {depth : Fin m → P →L[ℝ] ℝ} {q : P}, IsPolarMap e Q dom depth O →
      q ∈ dom → Q q ∈ Aᶜ ×ˢ univ ∪ univ ×ˢ K →
      IsFlatAt I₂ γ Q dom depth q ∧ IsFlatAt I₂ (Manifold.extDeriv I₂ γ) Q dom depth q := by
    intro P _ _ m Q dom O depth q hQ hq hqZ
    have hev : ∀ᶠ x in 𝓝 q, x ∈ dom → (∀ i, 0 < depth i x) → Q x ∈ Z := by
      filter_upwards [((hQ.eventually_smooth hq).self_of_nhds).continuousAt.eventually
        (((hA.isOpen_compl.prod isOpen_univ).union
          (isOpen_univ.prod (isOpen_endBall hs hρ))).eventually_mem hqZ)] with x hx hxd hpos
      exact ⟨hQ.mapsTo x ((hQ.mem_iff x).1 hxd).1 hpos, hx⟩
    exact ⟨IsFlatAt.of_eventually_eq_zero (hev.mono fun x h h1 h2 => hγZ _ (h h1 h2)),
      IsFlatAt.of_eventually_eq_zero (hev.mono fun x h h1 h2 => hdγZ _ (h h1 h2))⟩
  have he0 : e 0 ∈ K := mem_image_of_mem e (mem_ball_self hρ0)
  -- the first point at infinity
  have hfirst : ∀ (x₀ : M), ∀ q ∈ firstDomain e r x₀, q.1 = 0 →
      IsFlatAt I₂ γ (firstMap e x₀) (firstDomain e r x₀) (firstDepth _) q ∧
      IsFlatAt I₂ (Manifold.extDeriv I₂ γ) (firstMap e x₀) (firstDomain e r x₀)
        (firstDepth _) q := by
    intro x₀ q hq hq0
    have hm := isPolarMap_first hs x₀
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((hm.isOpen.eventually_mem ((hm.mem_iff q).1 hq).1).and
        ((show Continuous fun x : ℝ × E₃ × E₃ => ‖x.1 • x.2.1‖ by fun_prop).continuousAt.eventually
          (gt_mem_nhds (show ‖q.1 • q.2.1‖ < σ by rw [hq0, zero_smul, norm_zero]; exact hσ0))))
    have hQ' : ∀ x ∈ ball q ε, (∀ i, 0 < firstDepth (E₃ × E₃) i x) →
        firstMap e x₀ x ∈ V ∧ MDifferentiableAt 𝓘(ℝ, ℝ × E₃ × E₃) I₂ (firstMap e x₀) x :=
      fun x hx hp => ⟨⟨⟨_, ⟨mem_ball_zero_iff.2 (hball x hx).2,
          smul_ne_zero (hp 0).ne' (hball x hx).1.1.1⟩, rfl⟩, mem_univ _⟩,
        (hm.smooth x (hball x hx).1).mdifferentiableAt (by simp)⟩
    have hl : IsLift H (firstMap e x₀) (sideDomain ρ x₀) (firstDepth _) (firstMap e x₀)
        (firstDomain e r x₀) (firstDepth _) (ball q ε)
        (fun z : (ℝ × E₃ × E₃) × ℝ => (Real.smoothTransition z.2 * z.1.1, z.1.2)) := by
      have hbd : ∀ x ∈ ball q ε, ∀ t : ℝ, ‖(Real.smoothTransition t * x.1) • x.2.1‖ < σ :=
        fun x hx t => by
          rw [mul_smul]
          exact (hlt t _).trans_lt (hball x hx).2
      refine ⟨isOpen_ball, convex_ball _ _, fun x hx => (hm.mem_iff x).trans
        (and_iff_right (hball x hx).1), ?_, fun x hx hxd t => ?_, fun x _ hp t ht _ => ?_,
        fun x hx hp t ht => ?_, fun x _ _ t ht => ⟨0, ?_⟩, fun i => ⟨0, fun x _ h0 t => ?_⟩⟩
      · exact ContDiff.contDiffOn (((Real.smoothTransition.contDiff.comp contDiff_snd).mul
          contDiff_fst.fst).prodMk contDiff_fst.snd)
      · exact ⟨mul_nonneg (Real.smoothTransition.nonneg t) hxd.1, (hball x hx).1.1.1,
          (hbd x hx t).trans_le hσρ, (hball x hx).1.2.1⟩
      · exact mul_pos (Real.smoothTransition.pos_of_pos ht) (hp 0)
      · show (e ((Real.smoothTransition t * x.1) • x.2.1), _) =
          (e (Real.smoothTransition t • endCoord e (e (x.1 • x.2.1))), _)
        rw [hs.1.endCoord_apply (hin _ (hball x hx).2), mul_smul]
        rfl
      · show Real.smoothTransition t * x.1 = 0
        rw [Real.smoothTransition.zero_of_nonpos ht, zero_mul]
      · show Real.smoothTransition t * x.1 = 0
        rw [show x.1 = 0 from h0, mul_zero]
    have hflat : IsFlatAt I₂ μ₀ (firstMap e x₀) (firstDomain e r x₀) (firstDepth _) q := by
      refine isFlatAt_contractionPrimitive hsm hl (isFlatAlong_restrictedForm hs hz hd hρ0 hρ x₀)
        (fun y hy _ => hy.1) (fun y hy _ => ?_) hHd hQ' (mem_ball_self hε) ?_
      · exact (((hs.1.contMDiffAt (hs.mem_ball (hy.2.2.1.trans_le hρ))).comp y
          ((contDiff_fst.smul contDiff_snd.fst).contMDiff.contMDiffAt)).prodMk
            ((contMDiffAt_chartInverse x₀ hy.2.2.2).comp y
              contDiff_snd.snd.contMDiff.contMDiffAt)).mdifferentiableAt (by simp)
      · refine ⟨q + (ε / 2) • ((1, 0, 0) : ℝ × E₃ × E₃), ?_, fun _ => ?_⟩
        · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (by linarith)]
          have h1 : ‖((1, 0, 0) : ℝ × E₃ × E₃)‖ = 1 := by simp [Prod.norm_def]
          rw [h1, mul_one]
          linarith
        · show 0 < q.1 + (ε / 2) • (1 : ℝ)
          simp [hq0, hε]
    have hW : ∀ᶠ x in 𝓝 q, x ∈ firstDomain e r x₀ → (∀ i, 0 < firstDepth (E₃ × E₃) i x) →
        firstMap e x₀ x ∈ V :=
      eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hε))
        fun x hx _ hp => (hQ' x hx hp).1
    have hδf : IsFlatAt I₂ δ (firstMap e x₀) (firstDomain e r x₀) (firstDepth _) q :=
      ((hd.tame.isFlatAlong_first hs x₀).isFlatAt q).congr (Eventually.of_forall fun x hx hp =>
        restrictedForm_apply (hm.mapsTo x ((hm.mem_iff x).1 hx).1 hp))
    exact IsFlatAt.cutoff hχ hμ₀ hμ₀d (hm.eventually_smooth hq) fun _ => ⟨hflat, hδf, hW⟩
  have hds : IsSmoothFormOn I₂ (finitePairs e) (Manifold.extDeriv I₂ γ) :=
    hγ.extDeriv (isOpen_finitePairs e)
  have hdiag : ∀ (x₀ : M), ∀ q ∈ diagonalDomain e x₀, q.2.1 = 0 →
      diagonalMap x₀ q ∈ Aᶜ ×ˢ univ ∪ univ ×ˢ K ∧
        Prod.swap (diagonalMap x₀ q) ∈ Aᶜ ×ˢ univ ∪ univ ×ˢ K := by
    intro x₀ q _ h0
    have h12 : (diagonalMap x₀ q).2 = (diagonalMap x₀ q).1 := by
      show (extChartAt (𝓡 3) x₀).symm (q.1 + q.2.1 • q.2.2) = (extChartAt (𝓡 3) x₀).symm q.1
      rw [h0, zero_smul, add_zero]
    have key : ∀ p : M × M, p.2 = p.1 → p ∈ Aᶜ ×ˢ univ ∪ univ ×ˢ K := fun p hp =>
      (em (p.1 ∈ A)).symm.imp (fun h => ⟨h, mem_univ _⟩) fun h => ⟨mem_univ _, hp ▸ hAK h⟩
    exact ⟨key _ h12, key _ h12.symm⟩
  have hinf : ∀ a b : E₃, (e ((0 : ℝ) • a), e ((0 : ℝ) • b)) ∈ Aᶜ ×ˢ univ ∪ univ ×ˢ K :=
    fun a b => Or.inr ⟨mem_univ _, show e ((0 : ℝ) • b) ∈ K by rw [zero_smul]; exact he0⟩
  -- the tameness of the one-form and of its derivative
  have htame : IsTame e r γ ∧ IsTame e r (Manifold.extDeriv I₂ γ) := by
    have hI := isPolarMap_infinity hs
    have hF := isPolarMap_faster hs
    have hqi : ∀ q ∈ infinityDomain r, q.1 = 0 → infinityMap e q ∈ Aᶜ ×ˢ univ ∪ univ ×ˢ K ∧
        Prod.swap (infinityMap e q) ∈ Aᶜ ×ˢ univ ∪ univ ×ˢ K := fun q _ h0 => by
      show (e (q.1 • _), e (q.1 • _)) ∈ _ ∧ (e (q.1 • _), e (q.1 • _)) ∈ _
      rw [h0]
      exact ⟨hinf _ _, hinf _ _⟩
    have hqf : ∀ q ∈ fasterDomain r, q.1 = 0 → fasterMap e q ∈ Aᶜ ×ˢ univ ∪ univ ×ˢ K ∧
        Prod.swap (fasterMap e q) ∈ Aᶜ ×ˢ univ ∪ univ ×ˢ K := fun q _ h0 => by
      show (e ((q.1 * q.2.1) • _), e (q.1 • _)) ∈ _ ∧ (e (q.1 • _), e ((q.1 * q.2.1) • _)) ∈ _
      rw [h0, zero_mul]
      exact ⟨hinf _ _, hinf _ _⟩
    have hqs : ∀ (x₀ : M) (q : ℝ × E₃ × E₃), q.1 = 0 →
        Prod.swap (firstMap e x₀ q) ∈ Aᶜ ×ˢ univ ∪ univ ×ˢ K := fun x₀ q h0 => by
      refine Or.inr ⟨mem_univ _, ?_⟩
      show e (q.1 • q.2.1) ∈ K
      rw [h0, zero_smul]
      exact he0
    refine ⟨⟨hγ, fun x q hq h0 => ⟨(hboth (isPolarMap_diagonal e x) hq (hdiag x q hq h0).1).1,
        (hboth (isPolarMap_diagonal e x).swap hq (hdiag x q hq h0).2).1⟩,
      fun x q hq h0 => ⟨(hfirst x q hq h0).1,
        (hboth (isPolarMap_first hs x).swap hq (hqs x q h0)).1⟩,
      fun q hq h0 => ⟨(hboth hI hq (hqi q hq h0).1).1, (hboth hI.swap hq (hqi q hq h0).2).1⟩,
      fun q hq h0 => ⟨(hboth hF hq (hqf q hq h0).1).1, (hboth hF.swap hq (hqf q hq h0).2).1⟩⟩,
      ⟨hds, fun x q hq h0 => ⟨(hboth (isPolarMap_diagonal e x) hq (hdiag x q hq h0).1).2,
        (hboth (isPolarMap_diagonal e x).swap hq (hdiag x q hq h0).2).2⟩,
      fun x q hq h0 => ⟨(hfirst x q hq h0).2,
        (hboth (isPolarMap_first hs x).swap hq (hqs x q h0)).2⟩,
      fun q hq h0 => ⟨(hboth hI hq (hqi q hq h0).1).2, (hboth hI.swap hq (hqi q hq h0).2).2⟩,
      fun q hq h0 => ⟨(hboth hF hq (hqf q hq h0).1).2, (hboth hF.swap hq (hqf q hq h0).2).2⟩⟩⟩
  have hcor := hd.isCorrection_antisymmetrisation hs htame.1 htame.2 1
  -- the corrected form near infinity
  have hone : ∀ p ∈ finitePairs e, p.1 ∈ e '' ball 0 (σ / 4) →
      (d - (1 : ℝ) • (Manifold.extDeriv I₂ γ - pullback I₂ I₂ Prod.swap
        (Manifold.extDeriv I₂ γ))) p = 0 := by
    intro p hp hp1
    have hp1K : p.1 ∈ K := image_mono (ball_subset_ball (by linarith)) hp1
    have hswap : pullback I₂ I₂ Prod.swap (Manifold.extDeriv I₂ γ) p = 0 := by
      refine ContinuousAlternatingMap.ext fun (v : Fin 2 → E₃ × E₃) => ?_
      rw [pullback_swap_apply,
        hdγZ p.swap ⟨swap_mem_finitePairs hp, Or.inr ⟨mem_univ _, hp1K⟩⟩]
      rfl
    rw [Pi.sub_apply, one_smul, Pi.sub_apply, hswap, sub_zero]
    by_cases hp2 : p.2 ∈ K
    · rw [hdγZ p ⟨hp, Or.inr ⟨mem_univ _, hp2⟩⟩, hz p hp hp1K hp2, sub_zero]
    · set O : Set (M × M) := finitePairs e ∩ (e '' ball 0 (σ / 4)) ×ˢ univ with hOdef
      have hO : IsOpen O := (isOpen_finitePairs e).inter
        ((isOpen_endBall hs (ρ := σ / 4) (by linarith)).prod isOpen_univ)
      have heq : ∀ y ∈ O, γ y = μ₀ y := by
        rintro y ⟨-, ⟨w, hw, hwy⟩, -⟩
        show endExtension e b y.1 • μ₀ y = μ₀ y
        have hw' := mem_ball_zero_iff.1 hw
        rw [← hwy, hs.1.endExtension_apply _ (hin w (by linarith)),
          b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hw'.le), one_smul]
      rw [extDeriv_congr_of_eqOn hO heq ⟨hp, hp1, mem_univ _⟩,
        hμ₀d p (hfp p hp (image_mono (ball_subset_ball (by linarith)) hp1)),
        show δ p = d p from restrictedForm_apply hp, sub_self]
  refine ⟨_, _, σ / 4, by linarith, by linarith, hcor, fun p hp h => h.elim (hone p hp) fun h2 => ?_⟩
  have h' := hcor.reducible.antisymm p.swap (swap_mem_finitePairs hp)
  rw [hone p.swap (swap_mem_finitePairs hp) h2, neg_zero] at h'
  refine ContinuousAlternatingMap.ext fun (v : Fin 2 → E₃ × E₃) => ?_
  exact (pullback_swap_apply _ p.swap fun i => ((v i).2, (v i).1)).symm.trans
    (congrArg (fun L : (E₃ × E₃) [⋀^Fin 2]→L[ℝ] ℝ => L fun i => ((v i).2, (v i).1)) h')

end Manifold3.KKT

end
