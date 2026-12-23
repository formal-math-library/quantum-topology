/-
Normalised solutions of the Beltrami equations of a family.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Families.Regularity
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.FamilyClosed

/-!
# Smooth families of solutions

Along a family of complex structures, a smooth family of forms of type `(0, 1)` has solutions
`(∂̄u + k̄) - μ (∂u + k)` with `u` vanishing at one point of each component.  Then `k` is smooth
in the parameter and `u` is smooth in parameter and point together: its derivatives in the point
are, by the regularity of both parts, and along segments in charts they give it from one value.

## Main results

* `FarTopology.ConformalBlocks.contDiffOn_of_wirtinger`: smoothness from the derivatives.
* `FarTopology.ConformalBlocks.contDiffOn_linearMap_solution`: the forms `k` are smooth.
* `FarTopology.ConformalBlocks.exists_normalised_solution`: the solutions.
-/

noncomputable section

open Set Filter Metric StableMappingClass.Moduli RiemannSurface
open scoped Manifold ContDiff Topology ComplexConjugate

namespace FarTopology.ConformalBlocks

/-- **Smoothness in parameter and point from the derivatives in the point**: a family of
functions on a disc with smooth Wirtinger derivatives and smooth values at one point is smooth. -/
theorem contDiffOn_of_wirtinger {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {v : P → ℂ → ℂ} {U : Set P} (hU : IsOpen U) {z₀ : ℂ} {r : ℝ}
    (hr : 0 < r) (hv : ∀ p ∈ U, ContDiffOn ℝ ∞ (v p) (ball z₀ (6 * r)))
    (hd : ContDiffOn ℝ ∞ (fun q : P × ℂ => wirtinger (v q.1) q.2) (U ×ˢ ball z₀ (6 * r)))
    (hdb : ContDiffOn ℝ ∞ (fun q : P × ℂ => wirtingerBar (v q.1) q.2) (U ×ˢ ball z₀ (6 * r)))
    {z₁ : ℂ} (hz₁ : z₁ ∈ ball z₀ r) (h₁ : ContDiffOn ℝ ∞ (fun p => v p z₁) U) :
    ContDiffOn ℝ ∞ (fun q : P × ℂ => v q.1 q.2) (U ×ˢ ball z₀ r) := by
  intro q₀ hq₀
  obtain ⟨ε, hε, hsub⟩ := nhds_basis_closedBall.mem_iff.1
    ((hU.prod isOpen_ball).mem_nhds hq₀)
  let β : ContDiffBump q₀ := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  let τ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2, 3 / 2, by norm_num, by norm_num⟩
  set g : P × ℂ → ℂ := fun a => wirtinger (v a.1) a.2
  set gb : P × ℂ → ℂ := fun a => wirtingerBar (v a.1) a.2
  let seg : (P × ℂ) × ℝ → P × ℂ := fun a => (a.1.1, z₁ + a.2 • (a.1.2 - z₁))
  let D : (P × ℂ) × ℝ → ℂ := fun a =>
    g (seg a) * (a.1.2 - z₁) + gb (seg a) * conj (a.1.2 - z₁)
  have hseg : ContDiff ℝ ∞ seg := contDiff_fst.fst.prodMk
    (contDiff_const.add (contDiff_snd.smul (contDiff_fst.snd.sub contDiff_const)))
  set W := seg ⁻¹' (U ×ˢ ball z₀ (6 * r))
  have hW : IsOpen W := (hU.prod isOpen_ball).preimage hseg.continuous
  have hD : ContDiffOn ℝ ∞ D W :=
    ((hd.comp hseg.contDiffOn fun a ha => ha).mul
      (contDiff_fst.snd.sub contDiff_const).contDiffOn).add
    ((hdb.comp hseg.contDiffOn fun a ha => ha).mul
      (Complex.conjCLE.contDiff.comp (contDiff_fst.snd.sub contDiff_const)).contDiffOn)
  have hCW : closedBall q₀ ε ×ˢ closedBall (1 / 2 : ℝ) (3 / 2) ⊆ W := by
    rintro ⟨a, t⟩ ⟨ha, ht⟩
    obtain ⟨haU, haz⟩ := hsub ha
    refine ⟨haU, ?_⟩
    rw [mem_closedBall, Real.dist_eq] at ht
    have h2 : |t| ≤ 2 := abs_le.2 ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩
    rw [mem_ball, dist_eq_norm] at haz hz₁ ⊢
    show ‖z₁ + t • (a.2 - z₁) - z₀‖ < 6 * r
    calc ‖z₁ + t • (a.2 - z₁) - z₀‖ = ‖(z₁ - z₀) + t • ((a.2 - z₀) - (z₁ - z₀))‖ := by
          congr 1; simp only [sub_sub_sub_cancel_right]; abel
      _ ≤ ‖z₁ - z₀‖ + |t| * (‖a.2 - z₀‖ + ‖z₁ - z₀‖) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs]
          gcongr
          exact norm_sub_le _ _
      _ < 6 * r := by nlinarith [norm_nonneg (z₁ - z₀), norm_nonneg (a.2 - z₀), abs_nonneg t]
  let ψ : P × ℂ → ℝ → ℂ := fun a t => ((β a : ℂ) * (τ t : ℂ)) * D (a, t)
  have hψ : ContDiff ℝ ∞ (Function.uncurry ψ) :=
    Beltrami.contDiff_mul_of_eq_zero
      ((Complex.ofRealCLM.contDiff.comp (β.contDiff.comp contDiff_fst)).mul
        (Complex.ofRealCLM.contDiff.comp (τ.contDiff.comp contDiff_snd)))
      (isClosed_closedBall.prod isClosed_closedBall) hCW hW
      (fun a ha => by
        show ((β a.1 : ℝ) : ℂ) * ((τ a.2 : ℝ) : ℂ) = 0
        by_cases h : a.1 ∈ closedBall q₀ ε
        · rw [Beltrami.bump_eq_zero τ fun h' => ha ⟨h, h'⟩, mul_zero]
        · rw [Beltrami.bump_eq_zero β h, zero_mul]) hD
  refine (((h₁.contDiffAt (hU.mem_nhds hq₀.1)).comp q₀ contDiffAt_fst).add
    (contDiff_intervalIntegral_of_contDiff hψ).contDiffAt).congr_of_eventuallyEq ?_
      |>.contDiffWithinAt
  filter_upwards [closedBall_mem_nhds q₀ (half_pos hε)] with a ha
  have ha' : a ∈ closedBall q₀ ε := closedBall_subset_closedBall (half_le_self hε.le) ha
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (a, t) ∈ W ∧ τ t = 1 := fun t ht => by
    have h1 : t ∈ closedBall (1 / 2 : ℝ) (1 / 2) := by
      rw [mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    exact ⟨hCW ⟨ha', closedBall_subset_closedBall (by norm_num) h1⟩, τ.one_of_mem_closedBall h1⟩
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => v a.1 (z₁ + t • (a.2 - z₁))) (D (a, t)) t := fun t ht => by
    obtain ⟨hp, hz⟩ := (hmem t ht).1
    have hf := (((hv a.1 hp).differentiableOn (by simp)).differentiableAt
      (isOpen_ball.mem_nhds hz)).hasFDerivAt
    have hl : HasDerivAt (fun t : ℝ => z₁ + t • (a.2 - z₁)) (a.2 - z₁) t := by
      simpa using ((hasDerivAt_id' t).smul_const (a.2 - z₁)).const_add z₁
    have h := hf.comp_hasDerivAt t hl
    rw [fderiv_apply_eq] at h
    exact h
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun t => D (a, t))
    (fun t ht => hderiv t (by rwa [uIcc_of_le zero_le_one] at ht))
    ((hD.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht => (hmem t (by rwa [uIcc_of_le zero_le_one] at ht)).1).intervalIntegrable)
  have hval : ∫ t in (0 : ℝ)..1, ψ a t = ∫ t in (0 : ℝ)..1, D (a, t) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      simp [ψ, β.one_of_mem_closedBall ha, (hmem t ht).2]
  show v a.1 a.2 = v a.1 z₁ + ∫ t in (0 : ℝ)..1, ψ a t
  rw [hval, hint]
  simp

section Curve

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Holomorphic forms which depend smoothly on a parameter have smooth coefficients. -/
theorem contDiffOn_coeff_of_linearMap [RiemannSurface X] [CompactSpace X] {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} {k : P → holomorphicOneForms X}
    (hk : ∀ φ : holomorphicOneForms X →ₗ[ℝ] ℝ, ContDiffOn ℝ ∞ (fun p => φ (k p)) U)
    (e : atlas ℂ X) :
    ContDiffOn ℝ ∞ (fun q : P × ℂ => (k q.1).1 e q.2) (U ×ˢ e.1.target) := by
  have := Module.Finite.trans (R := ℝ) ℂ (holomorphicOneForms X)
  let b := Module.finBasis ℝ (holomorphicOneForms X)
  refine (ContDiffOn.sum (s := Finset.univ) fun i _ => ?_).congr (fun q _ => ?_)
    (f := fun q : P × ℂ => ∑ i, ((b.coord i (k q.1) : ℝ) : ℂ) * (b i).1 e q.2)
  · exact (Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((hk (b.coord i)).comp contDiffOn_fst fun q hq => hq.1)).mul
      ((((b i).2 e e).1.contDiffOn e.1.open_target).restrict_scalars ℝ |>.comp contDiffOn_snd
        fun q hq => hq.2)
  · have h := congrArg (fun x : holomorphicOneForms X => x.1 e q.2) (b.sum_repr (k q.1))
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
      Complex.real_smul] at h
    exact h.symm

/-- A locally constant function is smooth, with zero derivatives. -/
theorem isSmoothFunction_of_isLocallyConstant {v : X → ℂ} (hv : IsLocallyConstant v) :
    IsSmoothFunction v ∧ del v = 0 ∧ dbar v = 0 := by
  have hev : ∀ (e : atlas ℂ X) z, z ∈ e.1.target →
      v ∘ e.1.symm =ᶠ[𝓝 z] fun _ => v (e.1.symm z) := fun e z hz => by
    filter_upwards [(e.1.continuousAt_symm hz).preimage_mem_nhds
      ((hv.isOpen_fiber (v (e.1.symm z))).mem_nhds rfl)] with x hx using hx
  refine ⟨fun e z hz => ((contDiffAt_const).congr_of_eventuallyEq (hev e z hz)).contDiffWithinAt,
    funext fun e => funext fun z => ?_, funext fun e => funext fun z => ?_⟩ <;>
  · by_cases hz : z ∈ e.1.target
    · simp [del, dbar, indicator_of_mem hz, (wirtinger_congr (hev e z hz)).1,
        (wirtinger_congr (hev e z hz)).2,
        (wirtinger_of_differentiableAt (differentiableAt_const (v (e.1.symm z)))).1,
        (wirtinger_of_differentiableAt (differentiableAt_const (v (e.1.symm z)))).2]
    · simp [del, dbar, indicator_of_notMem hz]

end Curve

variable {S : BordismB.ClosedOrientedManifold 2}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {C : P → ComplexStructure S}

/-- **The forms `k` of solutions of a smooth family are smooth**, read by any linear map. -/
theorem contDiffOn_linearMap_solution (hC : HasCoordinateFamilies C) (p₀ : P) {U : Set P}
    (hU : IsOpen U) {σ : P → atlas ℂ (C p₀).Curve → ℂ → ℂ}
    (hσ : ∀ p, σ p ∈ zeroOneForms (C p₀).Curve) (hσs : Beltrami.IsSmoothFamilyOn σ U)
    (w : P → Beltrami.smoothFunctions (C p₀).Curve × holomorphicOneForms (C p₀).Curve)
    (hw : ∀ p ∈ U, σ p = fun e z => dbar (w p).1.1 e z + conj ((w p).2.1 e z) -
      coefficientFamily C p₀ p e z * (del (w p).1.1 e z + (w p).2.1 e z))
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (φ : holomorphicOneForms (C p₀).Curve →ₗ[ℝ] Z) :
    ContDiffOn ℝ ∞ (fun p => φ (w p).2) U :=
  Beltrami.contDiffOn_linearMap_snd (Beltrami.contDiffOn_parts (N := LinearMap.id) (fun _ => rfl)
    hU (fun p => Beltrami.isCoefficient_coefficientOf ((C p₀).isPositiveChange_change (C p)))
    (fun e => (isSmoothFamilyOn_coefficientFamily hC p₀ e).mono
      (Set.prod_mono (subset_univ U) Subset.rfl))
    (fun p _ => Beltrami.exists_norm_coefficientOf_le ((C p₀).isPositiveChange_change (C p)))
    hσ hσs w hw).1 φ

/-- **Normalised solutions**: the functions vanish at one point of each component and are smooth
in parameter and point together. -/
theorem exists_normalised_solution (hC : HasCoordinateFamilies C) (p₀ : P) {U : Set P}
    (hU : IsOpen U) {σ : P → atlas ℂ (C p₀).Curve → ℂ → ℂ}
    (hσ : ∀ p, σ p ∈ zeroOneForms (C p₀).Curve) (hσs : Beltrami.IsSmoothFamilyOn σ U) :
    ∃ w : P → Beltrami.smoothFunctions (C p₀).Curve × holomorphicOneForms (C p₀).Curve,
      (∀ p, σ p = fun e z => dbar (w p).1.1 e z + conj ((w p).2.1 e z) -
        coefficientFamily C p₀ p e z * (del (w p).1.1 e z + (w p).2.1 e z)) ∧
      ∀ e : atlas ℂ (C p₀).Curve,
        ContDiffOn ℝ ∞ (fun q : P × ℂ => (w q.1).1.1 (e.1.symm q.2)) (U ×ˢ e.1.target) := by
  set X := (C p₀).Curve
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  choose w₀ hw₀ using fun p => Beltrami.exists_eq_parts_sub
    ((C p₀).isPositiveChange_change (C p)) (hσ p)
  let b : X → X := fun y => (y : ConnectedComponents X).out
  have hbl : ∀ v : X → ℂ, IsLocallyConstant fun y => -v (b y) := fun v =>
    (IsLocallyConstant.iff_exists_open _).2 fun y =>
      ⟨connectedComponent y, isOpen_connectedComponent, mem_connectedComponent,
        fun y' hy' => by simp only [b, ConnectedComponents.coe_eq_coe'.2 hy']⟩
  have hbb : ∀ y, b (b y) = b y := fun y => by
    show ((b y : X) : ConnectedComponents X).out = _
    rw [show ((b y : X) : ConnectedComponents X) = y from Quotient.out_eq _]
  let w : P → Beltrami.smoothFunctions X × holomorphicOneForms X := fun p =>
    (⟨fun y => (w₀ p).1.1 y + -(w₀ p).1.1 (b y),
      (w₀ p).1.2.add (isSmoothFunction_of_isLocallyConstant (hbl (w₀ p).1.1)).1⟩, (w₀ p).2)
  have hw : ∀ p, σ p = fun e z => dbar (w p).1.1 e z + conj ((w p).2.1 e z) -
      coefficientFamily C p₀ p e z * (del (w p).1.1 e z + (w p).2.1 e z) := fun p => by
    obtain ⟨hs, h1, h2⟩ := isSmoothFunction_of_isLocallyConstant (hbl (w₀ p).1.1)
    obtain ⟨ha, hb⟩ := dbar_add (w₀ p).1.2 hs
    rw [h2, add_zero] at ha
    rw [h1, add_zero] at hb
    show σ p = fun e z => dbar ((w₀ p).1.1 + fun y => -(w₀ p).1.1 (b y)) e z + _ -
      _ * (del ((w₀ p).1.1 + fun y => -(w₀ p).1.1 (b y)) e z + _)
    rw [ha, hb]
    exact hw₀ p
  refine ⟨w, hw, ?_⟩
  have hk := fun φ => contDiffOn_linearMap_solution hC p₀ hU hσ hσs w (fun p _ => hw p)
    (Z := ℝ) φ
  -- the derivatives in the point
  have hder : ∀ e : atlas ℂ X,
      ContDiffOn ℝ ∞ (fun q : P × ℂ => del (w q.1).1.1 e q.2) (U ×ˢ e.1.target) ∧
        ContDiffOn ℝ ∞ (fun q : P × ℂ => dbar (w q.1).1.1 e q.2) (U ×ˢ e.1.target) := fun e => by
    obtain ⟨h1, h2⟩ := contDiffOn_jointParts hC p₀ hU hσ hσs w (fun p _ => hw p) e
    exact ⟨(h1.sub (contDiffOn_coeff_of_linearMap hk e)).congr fun q _ => by ring,
      (h2.sub (Complex.conjCLE.contDiff.comp_contDiffOn
        (contDiffOn_coeff_of_linearMap hk e))).congr fun q _ => by simp⟩
  -- from one point of a disc to all of it
  have hdisc : ∀ (e : atlas ℂ X) (z₀ : ℂ) (r : ℝ), 0 < r → ball z₀ (6 * r) ⊆ e.1.target →
      ∀ z₁ ∈ ball z₀ r, ContDiffOn ℝ ∞ (fun p => (w p).1.1 (e.1.symm z₁)) U →
      ContDiffOn ℝ ∞ (fun q : P × ℂ => (w q.1).1.1 (e.1.symm q.2)) (U ×ˢ ball z₀ r) := by
    intro e z₀ r hr hsub z₁ hz₁ h₁
    exact contDiffOn_of_wirtinger (v := fun p z => (w p).1.1 (e.1.symm z)) hU hr
      (fun p _ => ((w p).1.2 e).mono hsub)
      (((hder e).1.mono (Set.prod_mono Subset.rfl hsub)).congr fun q hq =>
        (indicator_of_mem (hsub hq.2) _).symm)
      (((hder e).2.mono (Set.prod_mono Subset.rfl hsub)).congr fun q hq =>
        (indicator_of_mem (hsub hq.2) _).symm) hz₁ h₁
  set T : Set X := {y | ContDiffOn ℝ ∞ (fun p => (w p).1.1 y) U}
  have hnb : ∀ y : X, ∃ W ∈ 𝓝 y, ∀ y₁ ∈ W, y₁ ∈ T → W ⊆ T := fun y => by
    let e : atlas ℂ X := chartMem y
    have hy : y ∈ e.1.source := mem_chart_source ℂ y
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 e.1.open_target _ (e.1.map_source hy)
    refine ⟨e.1.source ∩ e.1 ⁻¹' ball (e.1 y) (R / 6),
      inter_mem (e.1.open_source.mem_nhds hy) ((e.1.continuousAt hy).preimage_mem_nhds
        (ball_mem_nhds _ (by linarith))), fun y₁ hy₁ h₁ y₂ hy₂ => ?_⟩
    have h := hdisc e (e.1 y) (R / 6) (by linarith) (by rwa [mul_div_cancel₀ R (by norm_num)])
      (e.1 y₁) hy₁.2 (by rwa [e.1.left_inv hy₁.1])
    refine (h.comp (contDiffOn_id.prodMk contDiffOn_const) fun p hp => ⟨hp, hy₂.2⟩).congr
      fun p _ => ?_
    simp [e.1.left_inv hy₂.1]
  have hT : IsClopen T := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun y hy => ?_⟩, isOpen_iff_mem_nhds.2 fun y hy => ?_⟩ <;>
      obtain ⟨W, hW, hWT⟩ := hnb y
    · exact mem_of_superset hW fun y₁ hy₁ h => hy (hWT y₁ hy₁ h (mem_of_mem_nhds hW))
    · exact mem_of_superset hW (hWT y (mem_of_mem_nhds hW) hy)
  have hall : ∀ y, y ∈ T := fun y => by
    refine hT.connectedComponent_subset (x := b y) ?_ (ConnectedComponents.coe_eq_coe'.1
      (Quotient.out_eq (y : ConnectedComponents X)).symm)
    refine (contDiffOn_const (c := (0 : ℂ))).congr fun p _ => ?_
    show (w₀ p).1.1 (b y) + -(w₀ p).1.1 (b (b y)) = 0
    rw [hbb, add_neg_cancel]
  intro e q hq
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 e.1.open_target q.2 hq.2
  refine ((hdisc e q.2 (R / 6) (by linarith) (by rwa [mul_div_cancel₀ R (by norm_num)]) q.2
    (mem_ball_self (by linarith)) (hall _)).contDiffAt ((hU.prod isOpen_ball).mem_nhds
      ⟨hq.1, mem_ball_self (by linarith)⟩)).contDiffWithinAt

end FarTopology.ConformalBlocks

end
