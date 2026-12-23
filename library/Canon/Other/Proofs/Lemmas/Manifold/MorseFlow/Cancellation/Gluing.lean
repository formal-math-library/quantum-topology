import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Cancellation.Slice

/-!
# Gluing the charts at the two ends of a branch

The interpolated coordinates near the source and the saddle chart moved to the point `4` agree
where both are defined and together give one chart about the closed branch.

## Main definitions

* `shiftSaddle`: the saddle chart moved to the point `4` of the axis;
* `axisTube a b ρ`: an open tube about a piece of the axis.

## Main results

* `LinearZeroFlow.IsBranchCharts.exists_gluedChart`: the chart.
-/

noncomputable section

open Set Filter Metric Real
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon

open MorseDynamics

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

namespace MorseDynamics

/-- An open tube about a piece of the first axis. -/
def axisTube (a b ρ : ℝ) : Set Space := {y | y 0 ∈ Ioo a b ∧ ‖perp y‖ < ρ}

/-- An open tube is open. -/
theorem isOpen_axisTube (a b ρ : ℝ) : IsOpen (axisTube a b ρ) :=
  (isOpen_Ioo.preimage (by fun_prop : Continuous fun y : Space => y 0)).inter
    (isOpen_lt continuous_perp.norm continuous_const)

/-- The chart at the saddle moved to the point `4` of the axis. -/
def shiftSaddle (a : Space) : Space := EuclideanSpace.single 0 (4 - a 0) + perp a

/-- The axial coordinate of the moved saddle chart. -/
@[simp]
theorem shiftSaddle_apply_zero (a : Space) : shiftSaddle a 0 = 4 - a 0 := by
  simp [shiftSaddle, perp_apply_zero]

/-- The part off the axis of the moved saddle chart. -/
@[simp]
theorem perp_shiftSaddle (a : Space) : perp (shiftSaddle a) = perp a := by
  simp [shiftSaddle, perp_add]

/-- Moving twice changes nothing. -/
@[simp]
theorem shiftSaddle_shiftSaddle (a : Space) : shiftSaddle (shiftSaddle a) = a := by
  rw [shiftSaddle, shiftSaddle_apply_zero, perp_shiftSaddle, sub_sub_cancel,
    ← smul_single_one, smul_single_add_perp]

/-- The linear part of the moved saddle chart. -/
def shiftLinear : Space →L[ℝ] Space :=
  perpMap - (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1)

/-- The moved saddle chart is affine. -/
theorem shiftSaddle_eq :
    shiftSaddle = fun a => EuclideanSpace.single 0 4 + shiftLinear a := by
  funext a
  simp only [shiftSaddle, shiftLinear, sub_apply, perpMap_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, smul_single_one]
  ext l
  fin_cases l <;> simp [perp] <;> ring

/-- The moved saddle chart is smooth. -/
theorem contDiff_shiftSaddle : ContDiff ℝ ∞ shiftSaddle := by
  rw [shiftSaddle_eq]
  exact contDiff_const.add shiftLinear.contDiff

/-- The derivative of the moved saddle chart. -/
theorem hasFDerivAt_shiftSaddle (a : Space) : HasFDerivAt shiftSaddle shiftLinear a := by
  rw [shiftSaddle_eq]
  exact shiftLinear.hasFDerivAt.const_add _

end MorseDynamics

namespace LinearZeroFlow.IsBranchCharts

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M} {p q p' : M.carrier}
  {e f : OpenPartialHomeomorph M.carrier Space} {g : Space → ℝ} {k : Space → Space}
  {B : Space →L[ℝ] Space}

/-- One chart about the closed branch, made of the interpolated coordinates in a tube about the
axis at the source and of the moved saddle chart. -/
theorem exists_gluedChart {x' : M.carrier} (hc : IsBranchCharts H p q e f) (hne : p ≠ p')
    (hp : p ∈ H.zeros 0) (hp' : p' ∈ H.zeros 0) (hq : q ∈ H.zeros 1)
    (hx'p : Tendsto (fun t => H.flow t x') atBot (𝓝 p'))
    (hx'q : Tendsto (fun t => H.flow t x') atTop (𝓝 q)) :
    ∃ g k B W ρ E, IsSliceData g k B W ∧ E ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier ∧
      (∀ y ∈ axisTube (-1) 2 ρ, ContDiffAt ℝ ∞ (interpolationMap g k B) y) ∧
      (∀ y ∈ axisTube (-1) 2 ρ, perp y ≠ 0 → ⟪perp (interpolationMap g k B y),
        perp (fderiv ℝ (interpolationMap g k B) y y)⟫ > 0) ∧ ρ ≤ 1 ∧
      E.source ⊆ e.source ∩ e ⁻¹' axisTube (-1) 2 ρ ∪ f.source ∩ f ⁻¹' axisTube (-1) (4 / 5) ρ ∧
      (∀ x ∈ E.source, x ∈ e.source ∩ e ⁻¹' axisTube (-1) 2 ρ →
        E x = interpolationMap g k B (e x)) ∧
      (∀ x ∈ E.source, x ∈ f.source ∩ f ⁻¹' axisTube (-1) (4 / 5) ρ → E x = shiftSaddle (f x)) ∧
      (∀ t ∈ Icc (-(1 / 4) : ℝ) (4 + 1 / 4), (EuclideanSpace.single 0 t : Space) ∈ E.target) ∧
      p ∈ E.source ∧ E p = 0 ∧
      q ∈ E.source ∩ (f.source ∩ f ⁻¹' axisTube (-1) (4 / 5) ρ) := by
  have hnM : Nonempty M.carrier := ⟨p⟩
  obtain ⟨g, k, B, W, hS, hkey'⟩ := hc.exists_sliceData
  have hdisj := hc.disjoint_axes hne hp hp' hq hx'p hx'q
  obtain ⟨he, hf, hebox, hfbox, -⟩ := id hc
  have hbox1 : ∀ {c : ℝ}, |c| ≤ 4 → (EuclideanSpace.single 0 c : Space) ∈ coordBox 4 :=
    fun h => single_mem_coordBox h
  have h0W : (0 : Space) ∈ W := hS.zero_mem
  set P := interpolationMap g k B
  set τ := fun z : ℝ => z + ramp (1 / 2) (2 / 3) z * (4 - 1 / z - z)
  -- thinning the pieces
  obtain ⟨ρ₀, hρ₀, hinner⟩ := hS.inner_pos_radial
  obtain ⟨ρW, hρW, hballW⟩ := Metric.isOpen_iff.1 hS.isOpen 0 h0W
  set A₁ := (fun z : ℝ => e.symm (EuclideanSpace.single 0 z)) '' Icc (-1) 1
  set A₂ := (fun z : ℝ => f.symm (EuclideanSpace.single 0 z)) '' Icc (-1) (4 / 5)
  have hb4 : ∀ {z a b : ℝ}, -4 ≤ a → b ≤ 4 → z ∈ Icc a b → |z| ≤ 4 := fun ha hb hz =>
    abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hA₁ : IsCompact A₁ := isCompact_Icc.image_of_continuousOn (e.continuousOn_symm.comp
    continuous_single_zero.continuousOn fun z hz =>
      hebox (hbox1 (hb4 (by norm_num) (by norm_num) hz)))
  have hA₂ : IsCompact A₂ := isCompact_Icc.image_of_continuousOn (f.continuousOn_symm.comp
    continuous_single_zero.continuousOn fun z hz =>
      hfbox (hbox1 (hb4 (by norm_num) (by norm_num) hz)))
  obtain ⟨V₁, V₂, hV₁, hV₂, hAV₁, hAV₂, hVdisj⟩ :=
    SeparatedNhds.of_isCompact_isCompact hA₁ hA₂ hdisj
  have hev₁ := exists_tube_subset (a := -1) (b := 1) (e.isOpen_inter_preimage_symm hV₁)
    fun z hz => ⟨hebox (hbox1 (hb4 (by norm_num) (by norm_num) hz)), hAV₁ ⟨z, hz, rfl⟩⟩
  have hev₂ := exists_tube_subset (a := -1) (b := 4 / 5) (f.isOpen_inter_preimage_symm hV₂)
    fun z hz => ⟨hfbox (hbox1 (hb4 (by norm_num) (by norm_num) hz)), hAV₂ ⟨z, hz, rfl⟩⟩
  obtain ⟨ρ, hρ, ⟨hρ₁, hρ₂⟩, hρm⟩ := (eventually_mem_nhdsWithin.and ((hev₁.and hev₂).and
    (nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < min (min ρ₀ (ρW / 4)) 1 by
      positivity))))).exists
  rw [mem_Ioi] at hρ
  simp only [lt_min_iff] at hρm
  set D₁ : Set Space := axisTube (-1) 2 ρ
  set D₂ : Set Space := axisTube (-1) (4 / 5) ρ
  have hDo : ∀ a b : ℝ, IsOpen (axisTube a b ρ) := fun a b => isOpen_axisTube a b ρ
  set S₁ := e.source ∩ e ⁻¹' D₁
  set S₂ := f.source ∩ f ⁻¹' D₂
  have hS₁o : IsOpen S₁ := e.isOpen_inter_preimage (hDo _ _)
  have hS₂o : IsOpen S₂ := f.isOpen_inter_preimage (hDo _ _)
  have hWmem : ∀ {y : Space}, 1 / 3 ≤ y 0 → ‖perp y‖ < ρ → (y 0)⁻¹ • perp y ∈ W := by
    intro y hy hy'
    refine hballW (mem_ball_zero_iff.2 ?_)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (by linarith)]
    have : (y 0)⁻¹ ≤ 3 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    nlinarith [norm_nonneg (perp y), inv_nonneg.2 (show (0 : ℝ) ≤ y 0 by linarith)]
  have hoverlap : ∀ x ∈ S₁ ∩ S₂, 1 < e x 0 := by
    rintro x ⟨⟨hxe, hx0, hx1⟩, hxf, hxa, hxb⟩
    by_contra h
    push Not at h
    have h1 := (hρ₁ _ ⟨hx0.1.le, h⟩ hx1.le).2
    have h2 := (hρ₂ _ ⟨hxa.1.le, hxa.2.le⟩ hxb.le).2
    rw [mem_preimage, e.left_inv hxe] at h1
    rw [mem_preimage, f.left_inv hxf] at h2
    exact hVdisj.le_bot ⟨h1, h2⟩
  classical
  set F : M.carrier → Space := fun x => if x ∈ S₂ then shiftSaddle (f x) else P (e x)
  have hF₂ : ∀ x ∈ S₂, F x = shiftSaddle (f x) := fun x hx => if_pos hx
  have hF₁ : ∀ x ∈ S₁, F x = P (e x) := by
    intro x hx
    by_cases hx2 : x ∈ S₂
    · have h1 := hoverlap x ⟨hx, hx2⟩
      obtain ⟨hk, -, hT⟩ := hkey' (e x) ⟨by linarith, by linarith [hx.2.1.2]⟩
        (hWmem (by linarith) hx.2.2)
      rw [e.left_inv hx.1] at hT
      rw [hF₂ x hx2, hT]
      change _ = interpolationMap g k B (e x)
      rw [interpolationMap_eq_of_ge (by linarith : (2 : ℝ) / 3 ≤ e x 0), shiftSaddle,
        ← hk, single_add_apply_zero, perp_single_add, perp_perp]
    · exact if_neg hx2
  have hPc : ∀ y ∈ D₁, ContDiffAt ℝ ∞ P y := fun y hy =>
    hS.contDiffAt_interpolationMap ((lt_or_ge (y 0) (1 / 2)).imp id fun h =>
      hWmem (by linarith) hy.2)
  have hPax : ∀ z, P (EuclideanSpace.single 0 z) = EuclideanSpace.single 0 (τ z) :=
    fun z => hS.interpolationMap_single_zero z
  have hax₁ : ∀ {z : ℝ}, z ∈ Ioo (-1 : ℝ) 2 →
      e.symm (EuclideanSpace.single 0 z) ∈ S₁ ∧ e (e.symm (EuclideanSpace.single 0 z)) =
        EuclideanSpace.single 0 z := fun {z} hz => by
    have ht := hebox (hbox1 (hb4 (z := z) (by norm_num) (by norm_num) ⟨hz.1.le, hz.2.le⟩))
    refine ⟨⟨e.map_target ht, ?_⟩, e.right_inv ht⟩
    rw [mem_preimage, e.right_inv ht]
    exact ⟨by simpa using hz, by simpa using hρ⟩
  have hax₂ : ∀ {a : ℝ}, a ∈ Ioo (-1 : ℝ) (4 / 5) →
      f.symm (EuclideanSpace.single 0 a) ∈ S₂ ∧ f (f.symm (EuclideanSpace.single 0 a)) =
        EuclideanSpace.single 0 a := fun {a} ha => by
    have ht := hfbox (hbox1 (hb4 (z := a) (by norm_num) (by norm_num) ⟨ha.1.le, ha.2.le⟩))
    refine ⟨⟨f.map_target ht, ?_⟩, f.right_inv ht⟩
    rw [mem_preimage, f.right_inv ht]
    exact ⟨by simpa using ha, by simpa using hρ⟩
  -- the closed branch
  set A := (fun z : ℝ => e.symm (EuclideanSpace.single 0 z)) '' Icc (-(1 / 2)) (3 / 2) ∪
    (fun z : ℝ => f.symm (EuclideanSpace.single 0 z)) '' Icc (-(1 / 2)) (3 / 4)
  have hAc : IsCompact A := (isCompact_Icc.image_of_continuousOn (e.continuousOn_symm.comp
      continuous_single_zero.continuousOn fun z hz =>
        hebox (hbox1 (hb4 (by norm_num) (by norm_num) hz)))).union
    (isCompact_Icc.image_of_continuousOn (f.continuousOn_symm.comp
      continuous_single_zero.continuousOn fun z hz =>
        hfbox (hbox1 (hb4 (by norm_num) (by norm_num) hz))))
  have hAe : ∀ {z : ℝ}, z ∈ Icc (-(1 / 2) : ℝ) (3 / 2) →
      e.symm (EuclideanSpace.single 0 z) ∈ S₁ ∧
        F (e.symm (EuclideanSpace.single 0 z)) = EuclideanSpace.single 0 (τ z) := fun {z} hz => by
    obtain ⟨h1, h2⟩ := hax₁ (z := z) ⟨by linarith [hz.1], by linarith [hz.2]⟩
    exact ⟨h1, by rw [hF₁ _ h1, h2, hPax]⟩
  have hAf : ∀ {a : ℝ}, a ∈ Icc (-(1 / 2) : ℝ) (3 / 4) →
      f.symm (EuclideanSpace.single 0 a) ∈ S₂ ∧
        F (f.symm (EuclideanSpace.single 0 a)) = EuclideanSpace.single 0 (4 - a) := fun {a} ha => by
    obtain ⟨h1, h2⟩ := hax₂ (a := a) ⟨by linarith [ha.1], by linarith [ha.2]⟩
    exact ⟨h1, by rw [hF₂ _ h1, h2]; simp [shiftSaddle]⟩
  have hmono := strictMonoOn_axis
  have hlt : (1 : ℝ) / 2 < 2 / 3 := by norm_num
  have hτ : ∀ {z : ℝ}, 2 / 3 ≤ z → τ z = 4 - 1 / z := fun {z} hz => by
    simp only [τ]
    rw [ramp_eq_one hlt hz]
    ring
  have hsingle : ∀ {a b : ℝ}, (EuclideanSpace.single 0 a : Space) = EuclideanSpace.single 0 b →
      a = b := fun h => by simpa using congrArg (fun w : Space => w 0) h
  have hmix : ∀ {z a : ℝ}, z ∈ Icc (-(1 / 2) : ℝ) (3 / 2) → a ∈ Icc (-(1 / 2) : ℝ) (3 / 4) →
      τ z = 4 - a → e.symm (EuclideanSpace.single 0 z) = f.symm (EuclideanSpace.single 0 a) := by
    intro z a hz ha h
    have hz23 : 2 / 3 ≤ z := by
      by_contra hlt'
      have hlt'' := hmono ⟨by linarith [hz.1], by linarith [hz.2]⟩
        (show (2 / 3 : ℝ) ∈ Icc (-1) 2 by norm_num) (not_le.1 hlt')
      have h23 := hτ (le_refl (2 / 3 : ℝ))
      change τ z < τ (2 / 3) at hlt''
      norm_num at h23
      linarith [ha.2]
    rw [hτ hz23] at h
    obtain rfl : a = 1 / z := by linarith
    obtain ⟨-, hsrc, hT⟩ := hkey' (EuclideanSpace.single 0 z)
      (by constructor <;> simp <;> linarith [hz.2]) (by simpa using h0W)
    have hfz : f (e.symm (EuclideanSpace.single 0 z)) = EuclideanSpace.single 0 (1 / z) := by
      simpa [hS.axial_zero, hS.transversal_zero] using hT
    rw [← hfz, f.left_inv hsrc]
  have hinjA : InjOn F A := by
    rintro _ (⟨z, hz, rfl⟩ | ⟨a, ha, rfl⟩) _ (⟨z', hz', rfl⟩ | ⟨a', ha', rfl⟩) heq <;>
      dsimp only at heq ⊢
    · rw [(hAe hz).2, (hAe hz').2] at heq
      rw [hmono.injOn ⟨by linarith [hz.1], by linarith [hz.2]⟩
        ⟨by linarith [hz'.1], by linarith [hz'.2]⟩ (hsingle heq)]
    · rw [(hAe hz).2, (hAf ha').2] at heq
      exact hmix hz ha' (hsingle heq)
    · rw [(hAf ha).2, (hAe hz').2] at heq
      exact (hmix hz' ha (hsingle heq).symm).symm
    · rw [(hAf ha).2, (hAf ha').2] at heq
      rw [sub_right_inj.1 (hsingle heq)]
  have hdiffA : ∀ x ∈ A, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F x := by
    rintro _ (⟨z, hz, rfl⟩ | ⟨a, ha, rfl⟩) <;> dsimp only
    · obtain ⟨h1, h2⟩ := hax₁ (z := z) ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hP : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ P (EuclideanSpace.single 0 z) :=
        isLocalDiffeomorphAt_of_bijective_mfderiv (hDo _ _)
          (fun y hy => (hPc y hy).contMDiffAt.contMDiffWithinAt)
          (show (EuclideanSpace.single 0 z : Space) ∈ D₁ from h2 ▸ h1.2)
          (by rw [mfderiv_eq_fderiv]
              exact hS.bijective_fderiv_interpolationMap
                ⟨by linarith [hz.1], by linarith [hz.2]⟩)
      rw [← h2] at hP
      exact ((isLocalDiffeomorphAt_of_mem_maximalAtlas he.mem_atlas h1.1).comp (𝓡 3) Space
        hP).congr_of_eventuallyEq (eventually_of_mem (hS₁o.mem_nhds h1) hF₁)
    · obtain ⟨h1, h2⟩ := hax₂ (a := a) ⟨by linarith [ha.1], by linarith [ha.2]⟩
      have hsh : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ shiftSaddle
          (f (f.symm (EuclideanSpace.single 0 a))) :=
        isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
          contDiff_shiftSaddle.contMDiff.contMDiffOn (mem_univ _) (by
            rw [mfderiv_eq_fderiv, (hasFDerivAt_shiftSaddle _).fderiv]
            have hinv : Function.LeftInverse shiftLinear shiftLinear := fun v => by
              ext l
              fin_cases l <;> simp [shiftLinear, perp]
            exact ⟨hinv.injective, hinv.surjective⟩)
      exact ((isLocalDiffeomorphAt_of_mem_maximalAtlas hf.mem_atlas h1.1).comp (𝓡 3) Space
        hsh).congr_of_eventuallyEq (eventually_of_mem (hS₂o.mem_nhds h1) hF₂)
  set D := {x | IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F x}
  have hDo' : IsOpen D := by
    refine isOpen_iff_mem_nhds.2 fun x ⟨Φ, hx, hΦ⟩ => ?_
    exact mem_of_superset (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, hΦ⟩
  obtain ⟨V, hAV, hVinj⟩ := hinjA.exists_mem_nhdsSet hAc
    (fun x hx => (hdiffA x hx).contMDiffAt.continuousAt) fun x hx => by
      obtain ⟨Φ, hxΦ, hΦ⟩ := hdiffA x hx
      exact ⟨Φ.source, Φ.open_source.mem_nhds hxΦ, Φ.toPartialEquiv.injOn.congr hΦ.symm⟩
  obtain ⟨V', hV'o, hAV', hV'V⟩ := mem_nhdsSet_iff_exists.1 hAV
  set S := V' ∩ D ∩ (S₁ ∪ S₂)
  have hSo : IsOpen S := (hV'o.inter hDo').inter (hS₁o.union hS₂o)
  have hinjS : InjOn F S := hVinj.mono fun x hx => hV'V hx.1.1
  have hFs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ F S := fun x hx =>
    hx.1.2.contMDiffAt.contMDiffWithinAt
  have hinv := fun x (hx : x ∈ S) => map_nhds_and_contMDiffAt_invFunOn hSo hFs hinjS hx
    (by rw [← hx.1.2.mfderivToContinuousLinearEquiv_coe (by simp)]
        exact (hx.1.2.mfderivToContinuousLinearEquiv (by simp)).bijective)
  have hFSo : IsOpen (F '' S) := isOpen_iff_mem_nhds.2 fun _ ⟨x, hx, hxy⟩ => by
    rw [← hxy, ← (hinv x hx).1]
    exact image_mem_map (hSo.mem_nhds hx)
  have hinvs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (Function.invFunOn F S) (F '' S) :=
    fun _ ⟨x, hx, hxy⟩ => hxy ▸ (hinv x hx).2.contMDiffWithinAt
  let E : OpenPartialHomeomorph M.carrier Space :=
    { toPartialEquiv := hinjS.toPartialEquiv F S
      open_source := hSo
      open_target := hFSo
      continuousOn_toFun := hFs.continuousOn
      continuousOn_invFun := hinvs.continuousOn }
  have hEat : E ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier :=
    E.mem_maximalAtlas_of_contMDiffOn hFs hinvs
  have hEsymm : ∀ {x}, x ∈ S → E.symm (F x) = x := fun hx => E.left_inv hx
  have hAS : A ⊆ S := fun x hx => ⟨⟨hAV' hx, hdiffA x hx⟩, by
    rcases hx with ⟨z, hz, rfl⟩ | ⟨a, ha, rfl⟩
    exacts [Or.inl (hAe hz).1, Or.inr (hAf ha).1]⟩
  have haxis : ∀ t ∈ Icc (-(1 / 4) : ℝ) (4 + 1 / 4),
      (EuclideanSpace.single 0 t : Space) ∈ E.target := by
    intro t ht
    by_cases h : 13 / 4 ≤ t
    · refine ⟨_, hAS (Or.inr ⟨4 - t, ?_, rfl⟩), ?_⟩
      · constructor <;> linarith [ht.2]
      · rw [(hAf (a := 4 - t) (by constructor <;> linarith [ht.2])).2, sub_sub_cancel]
    · have hc : ContinuousOn (fun z : ℝ => F (e.symm (EuclideanSpace.single 0 z)) 0)
          (Icc (-(1 / 2)) (3 / 2)) :=
        (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).continuous.comp_continuousOn
          ((hFs.continuousOn.comp (e.continuousOn_symm.comp continuous_single_zero.continuousOn
            fun z hz => hebox (hbox1 (hb4 (by norm_num) (by norm_num) hz)))
            fun z hz => hAS (Or.inl ⟨z, hz, rfl⟩)))
      have hτ0 : τ (-(1 / 2)) = -(1 / 2) := by
        simp only [τ]
        rw [ramp_eq_zero hlt (by norm_num)]
        ring
      have hτ32 := hτ (show (2 / 3 : ℝ) ≤ 3 / 2 by norm_num)
      norm_num at hτ32
      obtain ⟨z, hz, hzt⟩ := intermediate_value_Icc (by norm_num) hc (show t ∈ Icc _ _ by
        rw [(hAe (by norm_num)).2, (hAe (by norm_num)).2]
        simp only [PiLp.single_apply, if_true, hτ0, hτ32]
        constructor <;> linarith [ht.1, not_le.1 h])
      refine ⟨_, hAS (Or.inl ⟨z, hz, rfl⟩), ?_⟩
      dsimp only at hzt ⊢
      rw [(hAe hz).2] at hzt ⊢
      simp only [PiLp.single_apply, if_true] at hzt
      rw [hzt]
  refine ⟨g, k, B, W, ρ, E, hS, hEat, hPc, fun y hy => hinner y hy.1
    (hy.2.le.trans hρm.1.1.le), hρm.2.le, fun x hx => hx.2, fun x _ hx => hF₁ x hx,
    fun x _ hx => hF₂ x hx, haxis, ?_⟩
  have hp0 : e.symm (EuclideanSpace.single 0 (0 : ℝ)) = p := by
    rw [show (EuclideanSpace.single 0 (0 : ℝ) : Space) = 0 by ext l; simp, ← he.map_center,
      e.left_inv he.mem_source]
  refine ⟨hp0 ▸ hAS (Or.inl ⟨0, by norm_num, rfl⟩), ?_,
    hc.symm_saddle_zero ▸ ⟨hAS (Or.inr ⟨0, by norm_num, rfl⟩), (hAf (a := 0) (by norm_num)).1⟩⟩
  rw [← hp0]
  change F _ = 0
  rw [(hAe (z := 0) (by norm_num)).2]
  simp only [τ]
  rw [ramp_eq_zero hlt (by norm_num)]
  ext l
  simp

end LinearZeroFlow.IsBranchCharts

end Canon
