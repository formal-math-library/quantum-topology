import Canon.Other.Proofs.Lemmas.Knot.Alexander.SlabPiece
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A sheared slab near a bordering circle

Near the image of a circle bordering a piece within a slab the sheared surface rises, seen from the
plane, to one side of the image, and that side is the one on which the region of the piece lies.

## Main definitions

* `Canon.Alexander.Slicing.SlabShear.frame`
* `Canon.Alexander.Slicing.SlabShear.IsModel`

## Main results

* `Canon.Alexander.Slicing.SlabShear.exists_model`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon.Alexander.Slicing.SlabShear

variable {S : Set (ℂ × ℝ)} {D : Slicing S} {T : Set (ℂ × ℝ)} (P : D.SlabShear T)
  {j : Fin D.numCircles}

/-- Coordinates at a bordering circle: its image is the unit circle and the height runs into the
piece. -/
def frame (j : Fin D.numCircles) : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) where
  toEquiv :=
    { toFun := fun q => (P.image j q.1, D.height j + D.side T j * q.2)
      invFun := fun q => ((P.image j).symm q.1, D.side T j * (q.2 - D.height j))
      left_inv := fun q => by
        have h : D.side T j * D.side T j = 1 := by unfold side; split_ifs <;> norm_num
        simp [← mul_assoc, h]
      right_inv := fun q => by
        have h : D.side T j * D.side T j = 1 := by unfold side; split_ifs <;> norm_num
        simp [← mul_assoc, h] }
  contMDiff_toFun := (((P.image j).contDiff.comp contDiff_fst).prodMk
    (contDiff_const.add (contDiff_const.mul contDiff_snd))).contMDiff
  contMDiff_invFun := (((P.image j).symm.contDiff.comp contDiff_fst).prodMk
    (contDiff_const.mul (contDiff_snd.sub contDiff_const))).contMDiff

/-- The defining function of the sheared surface in the coordinates at a circle. -/
def local' (j : Fin D.numCircles) (q : ℂ × ℝ) : ℝ := P.sheared.toFun (P.frame j q)

/-- The radial derivative of the local function. -/
def radial (j : Fin D.numCircles) (q : ℂ × ℝ) : ℝ := fderiv ℝ (P.local' j) q (q.1, 0)

/-- The vertical derivative of the local function. -/
def vertical (j : Fin D.numCircles) (q : ℂ × ℝ) : ℝ := fderiv ℝ (P.local' j) q (0, 1)

/-- Near the image of a circle the sheared surface is a graph rising to the side `s`, within the
height `ι` and the distance `κ`. -/
structure IsModel (j : Fin D.numCircles) (s ι κ : ℝ) : Prop where
  sign : ∀ y t, |‖y‖ - 1| ≤ κ → |t| ≤ ι →
    P.frame j (y, t) ∈ P.sheared.dom ∧ s * (P.radial j (y, t) * P.vertical j (y, t)) < 0
  near : ∀ p ∈ P.inSlab, ∀ y, |‖y‖ - 1| ≤ κ → P.image j y = (P.shear p).1 →
    p ∈ D.collar j (Icc (-ι) ι) ∧ D.side T j * (p.2 - D.height j) ∈ Icc 0 ι
  side_subset : ∀ y, 0 < s * (‖y‖ - 1) → |‖y‖ - 1| ≤ κ → P.image j y ∈ P.region

/-- A continuous function without zeros on a connected set has a constant sign. -/
lemma exists_sign {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsPreconnected K)
    {f : X → ℝ} (hf : ContinuousOn f K) (h0 : ∀ x ∈ K, f x ≠ 0) :
    ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ ∀ x ∈ K, 0 < c * f x := by
  by_cases h : ∀ x ∈ K, 0 < f x
  · exact ⟨1, Or.inl rfl, fun x hx => by simpa using h x hx⟩
  · obtain ⟨x, hx, hxf⟩ : ∃ x ∈ K, ¬ 0 < f x := by simpa using h
    refine ⟨-1, Or.inr rfl, fun y hy => ?_⟩
    by_contra hn
    have hyf : 0 ≤ f y := by linarith [not_lt.1 hn]
    obtain ⟨w, hw, hw0⟩ := hK.intermediate_value hx hy hf ⟨not_lt.1 hxf, hyf⟩
    exact h0 w hw hw0

/-- Points near the unit circle at small heights are close to the circle. -/
lemma mem_cthickening_circle {δ : ℝ} {y : ℂ} {t : ℝ} (hδ : δ < 1) (hy : |‖y‖ - 1| ≤ δ)
    (ht : |t| ≤ δ) : (y, t) ∈ cthickening δ (sphere (0 : ℂ) 1 ×ˢ ({0} : Set ℝ)) := by
  have h0 : 0 < ‖y‖ := by linarith [abs_le.1 hy]
  refine mem_cthickening_of_dist_le _ (‖y‖⁻¹ • y, (0 : ℝ)) _ _
    ⟨by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne'],
      rfl⟩ ?_
  rw [Prod.dist_eq, max_le_iff]
  refine ⟨?_, by simpa [Real.dist_eq] using ht⟩
  show dist y (‖y‖⁻¹ • y) ≤ δ
  rw [dist_eq_norm, show y - ‖y‖⁻¹ • y = (1 - ‖y‖⁻¹) • y by rw [sub_smul, one_smul], norm_smul,
    Real.norm_eq_abs, ← abs_of_pos h0, ← abs_mul, sub_mul, one_mul, abs_of_pos h0,
    inv_mul_cancel₀ h0.ne']
  exact hy

/-- Near the image of a bordering circle the sheared surface has a model, for all small widths. -/
theorem exists_model (hj : D.Borders T j) {ι₀ : ℝ} (hι₀ : 0 < ι₀) :
    ∃ s ι : ℝ, (s = 1 ∨ s = -1) ∧ 0 < ι ∧ ι ≤ ι₀ ∧ ∀ᶠ κ in 𝓝[>] (0 : ℝ), P.IsModel j s ι κ := by
  have hw := D.width_pos
  set u := D.defFun
  have hlin : ∀ y : ℂ, P.frame j (y, 0) = P.shear (D.chart j y, D.height j) := fun y => by
    rw [P.shear_apply]
    exact Prod.ext rfl (show D.height j + D.side T j * 0 = D.height j by ring)
  set O : Set (ℂ × ℝ) := P.frame j ⁻¹' P.sheared.dom
  have hO : IsOpen O := P.sheared.isOpen_dom.preimage (P.frame j).continuous
  have hvs : ContDiffOn ℝ ∞ (P.local' j) O :=
    P.sheared.contDiffOn.comp (P.frame j).contDiff.contDiffOn fun q hq => hq
  have hder : ∀ c : ℂ × ℝ → ℂ × ℝ, Continuous c →
      ContinuousOn (fun q => fderiv ℝ (P.local' j) q (c q)) O := fun c hc =>
    (hvs.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply hc.continuousOn
  have hradc : ContinuousOn (P.radial j) O := hder _ (continuous_fst.prodMk continuous_const)
  have hverc : ContinuousOn (P.vertical j) O := hder _ continuous_const
  have hcircS : ∀ y ∈ sphere (0 : ℂ) 1, (D.chart j y, D.height j) ∈ P.inSlab := fun y hy =>
    P.circle_subset_inSlab hj ⟨⟨y, hy, rfl⟩, sub_self _⟩
  have hKO : sphere (0 : ℂ) 1 ×ˢ ({0} : Set ℝ) ⊆ O := by
    rintro ⟨y, t⟩ ⟨hy, rfl : t = 0⟩
    show P.frame j (y, 0) ∈ P.sheared.dom
    rw [hlin]
    exact P.sheared.subset_dom ⟨_, (hcircS y hy).1, rfl⟩
  -- the local function on the plane of the circle is that of the original surface
  have hplane : ∀ y, P.local' j (y, 0) = u.toFun (D.chart j y, D.height j) := fun y => by
    show u.toFun (P.shear.symm (P.frame j (y, 0))) = _
    rw [hlin, P.shear.symm_apply_apply]
  have hne : ∀ q ∈ sphere (0 : ℂ) 1 ×ˢ ({0} : Set ℝ),
      P.radial j q ≠ 0 ∧ P.vertical j q ≠ 0 := by
    rintro ⟨y, t⟩ ⟨hy, rfl : t = 0⟩
    have hv := ((hvs.contDiffAt (hO.mem_nhds (hKO ⟨hy, rfl⟩))).differentiableAt (by simp)).hasFDerivAt
    refine ⟨fun hr => ?_, fun h0 => ?_⟩
    · set x := D.chart j y
      have hxS : (x, D.height j) ∈ S := (hcircS y hy).1
      have hu := ((u.contDiffAt (u.subset_dom hxS)).differentiableAt (by simp)).hasFDerivAt
      -- the surface is vertical at the circle
      have hvert : fderiv ℝ u.toFun (x, D.height j) (0, 1) = 0 := by
        have hu' : HasFDerivAt u.toFun (fderiv ℝ u.toFun (x, D.height j)) (x, D.height j + 0) := by
          rw [add_zero]; exact hu
        have h1 : HasDerivAt (fun t : ℝ => u.toFun (x, D.height j + t))
            (fderiv ℝ u.toFun (x, D.height j) (0, 1)) 0 :=
          hu'.comp_hasDerivAt (0 : ℝ)
            ((hasDerivAt_const (0 : ℝ) x).prodMk ((hasDerivAt_id (0 : ℝ)).const_add (D.height j)))
        refine h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
        filter_upwards [Icc_mem_nhds (neg_neg_of_pos hw) hw] with t ht
        have hm : (x, D.height j + t) ∈ D.collar j (Icc (-D.width) D.width) :=
          ⟨⟨y, hy, rfl⟩, by simpa using ht⟩
        exact (u.mem_iff _ (u.subset_dom (D.collar_subset Subset.rfl j hm))).1
          (D.collar_subset Subset.rfl j hm)
      have hl : HasFDerivAt (fun w => P.local' j (w, 0))
          ((fderiv ℝ (P.local' j) (y, 0)).comp (.inl ℝ ℂ ℝ)) y :=
        hv.comp (f := fun w : ℂ => (w, (0 : ℝ))) y (hasFDerivAt_prodMk_left y (0 : ℝ))
      -- the circle is in the zero set
      have htang : fderiv ℝ (P.local' j) (y, 0) (Complex.I * y, 0) = 0 := by
        have hc : HasDerivAt (fun θ : ℝ => Complex.exp (θ * Complex.I) * y) (Complex.I * y) 0 := by
          simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp.mul_const y)
        have hl' : HasFDerivAt (fun w => P.local' j (w, 0))
            ((fderiv ℝ (P.local' j) (y, 0)).comp (.inl ℝ ℂ ℝ))
            (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * y) := by simpa using hl
        have h1 := hl'.comp_hasDerivAt (0 : ℝ) hc
        refine (show _ = _ from h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun θ => ?_)))
        have hθ : Complex.exp ((θ : ℂ) * Complex.I) * y ∈ sphere (0 : ℂ) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
            mem_sphere_zero_iff_norm.1 hy]
        show P.local' j (Complex.exp ((θ : ℂ) * Complex.I) * y, 0) = 0
        rw [hplane]
        exact (u.mem_iff _ (u.subset_dom (hcircS _ hθ).1)).1 (hcircS _ hθ).1
      refine u.fderiv_ne_zero _ hxS (ContinuousLinearMap.ext fun a => ?_)
      have hy0 : y ≠ 0 := fun h => by simp [h] at hy
      have hzero : ∀ w : ℂ, fderiv ℝ (P.local' j) (y, 0) (w, 0) = 0 := fun w => by
        have e : ((w, 0) : ℂ × ℝ) = (w / y).re • (y, (0 : ℝ)) + (w / y).im • (Complex.I * y, (0 : ℝ)) := by
          refine Prod.ext ?_ (by simp)
          simp only [Prod.fst_add, Prod.smul_fst, Complex.real_smul]
          have e1 := Complex.re_add_im (w / y)
          calc w = (w / y) * y := by rw [div_mul_cancel₀ _ hy0]
            _ = _ := by conv_lhs => rw [← e1]
                        ring
        rw [e, map_add, map_smul, map_smul, htang,
          show fderiv ℝ (P.local' j) (y, 0) (y, 0) = 0 from hr]
        simp
      have hchain : ∀ w, fderiv ℝ u.toFun (x, D.height j) (w, 0) = 0 := fun w => by
        have h2 : HasFDerivAt (fun b => u.toFun (D.chart j b, D.height j))
            ((fderiv ℝ u.toFun (x, D.height j)).comp
              (((fderiv ℝ (D.chart j) y)).prod 0)) y :=
          hu.comp y (((D.chart j).contDiff.differentiable (by simp) y).hasFDerivAt.prodMk
            (hasFDerivAt_const _ y))
        have h3 := (hl.congr_of_eventuallyEq (Eventually.of_forall fun b => (hplane b).symm)).unique h2
        obtain ⟨b, rfl⟩ : ∃ b, fderiv ℝ (D.chart j) y b = w := by
          have hid : (fderiv ℝ (D.chart j) ((D.chart j).symm x)).comp
              (fderiv ℝ (D.chart j).symm x) = ContinuousLinearMap.id ℝ ℂ :=
            (((D.chart j).contDiff.differentiable (by simp) _).hasFDerivAt.comp x
              ((D.chart j).symm.contDiff.differentiable (by simp) x).hasFDerivAt).unique
              ((hasFDerivAt_id x).congr_of_eventuallyEq
                (Eventually.of_forall (D.chart j).apply_symm_apply))
          refine ⟨fderiv ℝ (D.chart j).symm x w, ?_⟩
          have := DFunLike.congr_fun hid w
          rwa [show (D.chart j).symm x = y from (D.chart j).symm_apply_apply y] at this
        have h4 := DFunLike.congr_fun h3 b
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at h4
        rw [hzero] at h4
        exact h4.symm
      rw [show a = (a.1, (0 : ℝ)) + a.2 • ((0 : ℂ), (1 : ℝ)) by simp, map_add, map_smul, hchain,
        hvert]
      simp
    · have hs : D.side T j ≠ 0 := by unfold side; split_ifs <;> norm_num
      have hmem : P.shear (D.chart j y, D.height j) ∈ P.shear '' S := ⟨_, (hcircS y hy).1, rfl⟩
      have hu := ((P.sheared.contDiffAt (P.sheared.subset_dom hmem)).differentiableAt
        (by simp)).hasFDerivAt
      have hu' : HasFDerivAt P.sheared.toFun (fderiv ℝ P.sheared.toFun
          (P.shear (D.chart j y, D.height j))) (P.frame j (y, 0)) := by rw [hlin]; exact hu
      have h1 : HasDerivAt (fun t : ℝ => P.local' j (y, t))
          (fderiv ℝ P.sheared.toFun (P.shear (D.chart j y, D.height j)) (0, D.side T j)) 0 :=
        hu'.comp_hasDerivAt (0 : ℝ)
          ((hasDerivAt_const (0 : ℝ) (P.image j y)).prodMk
            (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (D.side T j)).const_add (D.height j)))
      have h2 : HasDerivAt (fun t : ℝ => P.local' j (y, t))
          (fderiv ℝ (P.local' j) (y, 0) (0, 1)) 0 :=
        hv.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) y).prodMk (hasDerivAt_id (0 : ℝ)))
      have h3 := h2.unique h1
      rw [show fderiv ℝ (P.local' j) (y, 0) (0, 1) = 0 from h0,
        show ((0 : ℂ), D.side T j) = D.side T j • ((0 : ℂ), (1 : ℝ)) by simp, map_smul,
        smul_eq_mul] at h3
      exact P.vertical_ne_zero (hcircS y hy) ((mul_eq_zero.1 h3.symm).resolve_left hs)
  have hKconn : IsPreconnected (sphere (0 : ℂ) 1 ×ˢ ({0} : Set ℝ)) :=
    (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 1).prod
      isPreconnected_singleton
  obtain ⟨cR, hcR, hR⟩ := exists_sign hKconn (hradc.mono hKO) fun q hq => (hne q hq).1
  obtain ⟨cU, hcU, hU⟩ := exists_sign hKconn (hverc.mono hKO) fun q hq => (hne q hq).2
  have hcR2 : cR * cR = 1 := by rcases hcR with rfl | rfl <;> norm_num
  have hcU2 : cU * cU = 1 := by rcases hcU with rfl | rfl <;> norm_num
  obtain ⟨δ, hδ, hδsub⟩ := (((isCompact_sphere (0 : ℂ) 1).prod
    (isCompact_singleton (x := (0 : ℝ))))).exists_cthickening_subset_open
    (((continuousOn_const.mul hradc).prodMk (continuousOn_const.mul hverc)).isOpen_inter_preimage
      hO ((isOpen_Ioi (a := (0 : ℝ))).prod (isOpen_Ioi (a := (0 : ℝ)))))
    (fun q hq => ⟨hKO hq, hR q hq, hU q hq⟩)
  set ι := min (min ι₀ δ) (min (D.width / 2) (1 / 2)) with hιdef
  have hι : 0 < ι := lt_min (lt_min hι₀ hδ) (lt_min (by linarith) (by norm_num))
  have hιw : ι ≤ D.width / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hι1 : ι ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hbox : ∀ y t, |‖y‖ - 1| ≤ ι → |t| ≤ ι → (y, t) ∈ O ∧ 0 < cR * P.radial j (y, t) ∧
      0 < cU * P.vertical j (y, t) := fun y t hy ht => by
    have := hδsub (cthickening_mono ((min_le_left _ _).trans (min_le_right _ _)) _
      (mem_cthickening_circle (by linarith) hy ht))
    exact ⟨this.1, this.2.1, this.2.2⟩
  refine ⟨-(cR * cU), ι, ?_, hι, (min_le_left _ _).trans (min_le_left _ _), ?_⟩
  · rcases hcR with rfl | rfl <;> rcases hcU with rfl | rfl <;> norm_num
  -- the part of the slab away from the collar stays off the circle
  obtain ⟨N, hN, hNS⟩ := D.exists_open_collar (I := Ioo (-ι) ι) isOpen_Ioo
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) j
  have hC : IsClosed (P.image j ⁻¹' ((fun p => (P.shear p).1) '' (P.inSlab \ N))) :=
    ((((D.isCompact.inter_right (isClosed_Icc.preimage continuous_snd)).diff hN)).image
      (continuous_fst.comp P.shear.continuous)).isClosed.preimage (P.image j).continuous
  have hCd : sphere (0 : ℂ) 1 ⊆ (P.image j ⁻¹' ((fun p => (P.shear p).1) '' (P.inSlab \ N)))ᶜ := by
    rintro y hy ⟨p, ⟨hp, hpN⟩, e⟩
    have he : p = (D.chart j y, D.height j) := P.injOn hp (hcircS y hy) e
    refine hpN (hNS.symm.subset ?_).2
    rw [he]
    exact ⟨⟨y, hy, rfl⟩, by simp [hι]⟩
  obtain ⟨δ₂, hδ₂, hδ₂sub⟩ :=
    (isCompact_sphere (0 : ℂ) 1).exists_cthickening_subset_open hC.isOpen_compl hCd
  -- the sign one step along the height
  have hup : ∀ y ∈ sphere (0 : ℂ) 1, 0 < cU * P.local' j (y, ι) := by
    intro y hy
    have hy' : |‖y‖ - 1| ≤ ι := by rw [mem_sphere_zero_iff_norm.1 hy]; simpa using hι.le
    have hd : ∀ t ∈ Icc 0 ι, HasDerivAt (fun t => cU * P.local' j (y, t))
        (cU * P.vertical j (y, t)) t := fun t ht => by
      have ht' : |t| ≤ ι := by rw [abs_of_nonneg ht.1]; exact ht.2
      exact ((((hvs.contDiffAt (hO.mem_nhds (hbox y t hy' ht').1)).differentiableAt
        (by simp)).hasFDerivAt).comp_hasDerivAt t
          ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))).const_mul cU
    have hmono : StrictMonoOn (fun t => cU * P.local' j (y, t)) (Icc 0 ι) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 ι)
        (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => by
          rw [(hd t (interior_subset ht)).deriv]
          rw [interior_Icc] at ht
          exact (hbox y t hy' (by rw [abs_of_pos ht.1]; exact ht.2.le)).2.2
    have h := hmono (left_mem_Icc.2 hι.le) (right_mem_Icc.2 hι.le) hι
    have h0 : P.local' j (y, 0) = 0 := by
      rw [hplane]
      exact (u.mem_iff _ (u.subset_dom (hcircS y hy).1)).1 (hcircS y hy).1
    simpa [h0] using h
  have hO' : IsOpen {y : ℂ | (y, ι) ∈ O ∧ 0 < cU * P.local' j (y, ι)} :=
    (continuousOn_const.mul (hvs.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun y hy => hy)).isOpen_inter_preimage (hO.preimage (Continuous.prodMk_left ι)) isOpen_Ioi
  obtain ⟨δ₃, hδ₃, hδ₃sub⟩ := (isCompact_sphere (0 : ℂ) 1).exists_cthickening_subset_open hO'
    fun y hy => ⟨(hbox y ι (by rw [mem_sphere_zero_iff_norm.1 hy]; simpa using hι.le)
      (by rw [abs_of_pos hι])).1, hup y hy⟩
  have hthick : ∀ {δ : ℝ} {y : ℂ}, δ < 1 → |‖y‖ - 1| ≤ δ → y ∈ cthickening δ (sphere (0 : ℂ) 1) := by
    intro δ y hδ hy
    have h0 : 0 < ‖y‖ := by linarith [abs_le.1 hy]
    refine mem_cthickening_of_dist_le _ (‖y‖⁻¹ • y) _ _
      (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']) ?_
    rw [dist_eq_norm, show y - ‖y‖⁻¹ • y = (1 - ‖y‖⁻¹) • y by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs, ← abs_of_pos h0, ← abs_mul, sub_mul, one_mul, abs_of_pos h0,
      inv_mul_cancel₀ h0.ne']
    exact hy
  filter_upwards [Ioo_mem_nhdsGT (lt_min hι (lt_min hδ₂ hδ₃))] with κ hκ
  have hκι : κ ≤ ι := hκ.2.le.trans (min_le_left _ _)
  have hnear : ∀ p ∈ P.inSlab, ∀ y, |‖y‖ - 1| ≤ κ → P.image j y = (P.shear p).1 →
      p ∈ D.collar j (Icc (-ι) ι) ∧ D.side T j * (p.2 - D.height j) ∈ Icc 0 ι := by
    intro p hp y hy e
    have hpN : p ∈ N := by
      by_contra hn
      exact hδ₂sub (cthickening_mono (hκ.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))) _
        (hthick (by linarith) hy)) ⟨p, ⟨hp, hn⟩, e.symm⟩
    obtain ⟨h1, h2, h3⟩ := hNS.subset ⟨hp.1, hpN⟩
    refine ⟨⟨h1, h2.le, h3.le⟩, ?_⟩
    have hs := hp.2
    simp only [mem_preimage, mem_Icc] at hs
    rcases P.side_of_borders hj with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ <;> rw [e1, mem_Icc] <;>
      constructor <;> linarith
  refine ⟨fun y t hy ht => ?_, hnear, fun y hs hy => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hbox y t (hy.trans hκι) ht
    refine ⟨h1, ?_⟩
    rw [show -(cR * cU) * (P.radial j (y, t) * P.vertical j (y, t)) =
      -((cR * P.radial j (y, t)) * (cU * P.vertical j (y, t))) by ring]
    linarith [mul_pos h2 h3]
  · -- the sign on the plane of the circle
    set r := ‖y‖
    have hr0 : 0 < r := by linarith [abs_le.1 hy]
    set e : ℂ := r⁻¹ • y
    have he : ‖e‖ = 1 := by
      rw [show e = r⁻¹ • y from rfl, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le]
      exact inv_mul_cancel₀ hr0.ne'
    have hye : r • e = y := by
      rw [show e = r⁻¹ • y from rfl, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
    have hin : ∀ ρ ∈ Icc (1 - κ) (1 + κ), (ρ • e, (0 : ℝ)) ∈ O ∧
        0 < cR * P.radial j (ρ • e, 0) := fun ρ hρ => by
      have hn : ‖ρ • e‖ = ρ := by
        rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by linarith [hρ.1])]
      obtain ⟨h1, h2, -⟩ := hbox (ρ • e) 0
        (by rw [hn, abs_le]; constructor <;> linarith [hρ.1, hρ.2]) (by simpa using hι.le)
      exact ⟨h1, h2⟩
    have hd : ∀ ρ ∈ Icc (1 - κ) (1 + κ), HasDerivAt (fun ρ : ℝ => cR * P.local' j (ρ • e, 0))
        (cR * fderiv ℝ (P.local' j) (ρ • e, 0) (e, 0)) ρ := fun ρ hρ => by
      have h1 : HasFDerivAt (P.local' j) (fderiv ℝ (P.local' j) (ρ • e, 0)) (ρ • e, 0) :=
        ((hvs.contDiffAt (hO.mem_nhds (hin ρ hρ).1)).differentiableAt (by simp)).hasFDerivAt
      have h2 : HasDerivAt (fun ρ : ℝ => (ρ • e, (0 : ℝ))) (e, 0) ρ := by
        simpa using ((hasDerivAt_id ρ).smul_const e).prodMk (hasDerivAt_const ρ (0 : ℝ))
      exact (h1.comp_hasDerivAt (f := fun ρ : ℝ => (ρ • e, (0 : ℝ))) ρ h2).const_mul cR
    have hmono : StrictMonoOn (fun ρ : ℝ => cR * P.local' j (ρ • e, 0)) (Icc (1 - κ) (1 + κ)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun ρ hρ => (hd ρ hρ).continuousAt.continuousWithinAt) fun ρ hρ => by
          rw [(hd ρ (interior_subset hρ)).deriv]
          have h := (hin ρ (interior_subset hρ)).2
          rw [interior_Icc] at hρ
          have hρ0 : 0 < ρ := by linarith [hρ.1]
          have e1 : P.radial j (ρ • e, 0) = ρ * fderiv ℝ (P.local' j) (ρ • e, 0) (e, 0) := by
            show fderiv ℝ (P.local' j) (ρ • e, 0) (ρ • e, 0) = _
            rw [show ((ρ • e, 0) : ℂ × ℝ) = ρ • (e, (0 : ℝ)) by simp, map_smul, smul_eq_mul]
          rw [e1, ← mul_assoc, mul_comm cR ρ, mul_assoc] at h
          exact (mul_pos_iff_of_pos_left hρ0).1 h
    have hrI : r ∈ Icc (1 - κ) (1 + κ) := ⟨by linarith [abs_le.1 hy], by linarith [abs_le.1 hy]⟩
    have h1I : (1 : ℝ) ∈ Icc (1 - κ) (1 + κ) := ⟨by linarith [hκ.1], by linarith [hκ.1]⟩
    have h10 : P.local' j ((1 : ℝ) • e, 0) = 0 := by
      rw [one_smul, hplane]
      exact (u.mem_iff _ (u.subset_dom (hcircS e (mem_sphere_zero_iff_norm.2 he)).1)).1
        (hcircS e (mem_sphere_zero_iff_norm.2 he)).1
    have hv0 : cU * P.local' j (y, 0) < 0 := by
      set v0 := P.local' j (y, 0)
      rcases lt_trichotomy r 1 with hlt | heq | hlt
      · have h := hmono hrI h1I hlt
        simp only [h10, mul_zero, hye] at h
        have hsc : 0 < cR * cU := by nlinarith
        nlinarith [mul_neg_of_neg_of_pos h hsc, hcR2, show cU * v0 = (cR * v0) * (cR * cU) by
          linear_combination (-(cU * v0)) * hcR2]
      · simp [heq] at hs
      · have h := hmono h1I hrI hlt
        simp only [h10, mul_zero, hye] at h
        have hsc : cR * cU < 0 := by nlinarith
        nlinarith [mul_neg_of_pos_of_neg h hsc, hcR2, show cU * v0 = (cR * v0) * (cR * cU) by
          linear_combination (-(cU * v0)) * hcR2]
    have hvι : 0 < cU * P.local' j (y, ι) :=
      (hδ₃sub (cthickening_mono (hκ.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))) _
        (hthick (by linarith) hy))).2
    have hc : ContinuousOn (fun t => cU * P.local' j (y, t)) (Icc 0 ι) :=
      continuousOn_const.mul (hvs.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn fun t ht =>
          (hbox y t (hy.trans hκι) (by rw [abs_of_nonneg ht.1]; exact ht.2)).1)
    obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ := intermediate_value_Ioo hι.le hc ⟨hv0, hvι⟩
    have hct : cU ≠ 0 := fun h => by rw [h] at hcU2; norm_num at hcU2
    have hz : P.local' j (y, t) = 0 := (mul_eq_zero.1 ht).resolve_left hct
    have hO2 : (y, t) ∈ O := (hbox y t (hy.trans hκι) (by rw [abs_of_pos ht0]; exact ht1.le)).1
    obtain ⟨p, hp, hpe⟩ := (P.sheared.mem_iff _ hO2).2 hz
    have hp2 : p.2 = D.height j + D.side T j * t := by
      rw [← P.shear_snd p, hpe]
      rfl
    have hslab : p ∈ P.inSlab := ⟨hp, by
      rw [mem_preimage, hp2, mem_Icc]
      have := P.gap
      rcases P.side_of_borders hj with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ <;> rw [e1, e2] <;>
        constructor <;> linarith⟩
    obtain ⟨⟨hc1, -⟩, -⟩ := hnear p hslab y hy (by rw [hpe]; rfl)
    refine ⟨p, ?_, by show (P.shear p).1 = _; rw [hpe]; rfl⟩
    rcases P.side_of_borders hj with ⟨e1, -, h⟩ | ⟨e1, -, h⟩ <;> rw [e1] at hp2 <;>
      refine h ⟨hc1, ?_, ?_⟩ <;> linarith

end Canon.Alexander.Slicing.SlabShear

end
