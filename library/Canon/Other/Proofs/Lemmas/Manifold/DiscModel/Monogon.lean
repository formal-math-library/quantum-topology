import Canon.Other.Proofs.Lemmas.Manifold.DiscModel.Chart
import Canon.Other.Proofs.Lemmas.Manifold.DiscModel.ComplexMaps
import Canon.Other.Proofs.Lemmas.Skein.Bigon.Charts
import Canon.Other.Proofs.Lemmas.Skein.TangleMap

/-!
# The monogon inside the bigon

In coordinates of a half plane, `(x, y) ↦ (x, exp y)` embeds the monogon as an open piece of the
bigon, its edge going into one edge.

## Main results

* `Canon.MarkedSurface.exists_monogon_embedding`
-/

noncomputable section

open Set Metric Function Filter Complex
open scoped Manifold ContDiff Topology

namespace Canon

open SmoothDisc

namespace MonogonEmbedding

/-- The half plane coordinate of the disc with the point `p` at infinity. -/
private def lineCoord (p z : ℂ) : ℂ := (1 + z / p) / (1 - z / p)

/-- The disc coordinate of a point of the half plane. -/
private def discCoord (p w : ℂ) : ℂ := p * ((w - 1) / (w + 1))

/-- The half plane folded onto the part above the real axis. -/
private def expImag (w : ℂ) : ℂ := (w.re : ℂ) + (Real.exp w.im : ℝ) * I

private lemma re_lineCoord {p z : ℂ} (hp : ‖p‖ = 1) (hz : ‖z‖ ≤ 1) : 0 ≤ (lineCoord p z).re := by
  have hζ : ‖z / p‖ ≤ 1 := by rwa [norm_div, hp, div_one]
  set ζ := z / p
  have h2 : ζ.re * ζ.re + ζ.im * ζ.im ≤ 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) hζ
  show 0 ≤ ((1 + ζ) / (1 - ζ)).re
  rw [div_re, ← add_div]
  refine div_nonneg ?_ (normSq_nonneg _)
  simp
  nlinarith

private lemma norm_cayley_le {w : ℂ} (hw : 0 ≤ w.re) : ‖(w - 1) / (w + 1)‖ ≤ 1 := by
  rw [norm_div]
  refine div_le_one_of_le₀ ?_ (norm_nonneg _)
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
    normSq_apply, normSq_apply]
  simp
  nlinarith

private lemma add_one_ne_zero {w : ℂ} (hw : 0 ≤ w.re) : w + 1 ≠ 0 := fun h => by
  have := congrArg Complex.re h
  simp at this
  linarith

private lemma discCoord_lineCoord {p z : ℂ} (hp : p ≠ 0) (hz : z ≠ p) :
    discCoord p (lineCoord p z) = z := by
  have h : (1 : ℂ) - z / p ≠ 0 := sub_ne_zero.2 fun h => hz ((div_eq_one_iff_eq hp).1 h.symm)
  rw [discCoord, lineCoord, div_sub_one h, div_add_one h, div_div_div_cancel_right₀ h,
    show 1 + z / p - (1 - z / p) = z / p * 2 by ring, show 1 + z / p + (1 - z / p) = 2 by ring]
  field_simp

private lemma lineCoord_discCoord {p w : ℂ} (hp : p ≠ 0) (hw : w + 1 ≠ 0) :
    lineCoord p (discCoord p w) = w := by
  have e : discCoord p w / p = (w - 1) / (w + 1) := by rw [discCoord, mul_div_cancel_left₀ _ hp]
  rw [lineCoord, e, one_add_div hw, one_sub_div hw, div_div_div_cancel_right₀ hw]
  rw [show w + 1 - (w - 1) = 2 by ring]
  ring

private lemma contDiffAt_embeddingMap {a z : ℂ} (ha : ‖a‖ = 1) (hz : ‖z‖ ≤ 1) (hza : z ≠ a) :
    ContDiffAt ℝ ∞ (fun v => discCoord I (expImag (lineCoord a v))) z ∧
      0 < LinearMap.det (fderiv ℝ (fun v => discCoord I (expImag (lineCoord a v))) z :
        ℂ →ₗ[ℝ] ℂ) := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have h1 : (1 : ℂ) - z / a ≠ 0 := sub_ne_zero.2 fun h => hza ((div_eq_one_iff_eq ha0).1 h.symm)
  set w := lineCoord a z
  have h3 : expImag w + 1 ≠ 0 := add_one_ne_zero
    (by simpa [expImag, w, exp_ofReal_re] using re_lineCoord ha hz)
  have d1 : HasDerivAt (lineCoord a) (2 / (a * (1 - z / a) ^ 2)) z :=
    ((((hasDerivAt_id z).div_const a).const_add 1).div
      (((hasDerivAt_id z).div_const a).const_sub 1) h1).congr_deriv (by
        simp only [id]; field_simp; ring)
  have d3 : HasDerivAt (discCoord I) (I * (2 / (expImag w + 1) ^ 2)) (expImag w) :=
    ((((hasDerivAt_id (expImag w)).sub_const 1).div
      ((hasDerivAt_id (expImag w)).add_const 1) h3).const_mul I).congr_deriv (by
        simp only [id]; ring)
  have c1 : ContDiffAt ℝ ∞ (lineCoord a) z :=
    (contDiffAt_const.add (contDiffAt_id.div_const a)).mul
      ((contDiffAt_const.sub (contDiffAt_id.div_const a)).inv h1)
  have c2 : ContDiff ℝ ∞ expImag :=
    (ofRealCLM.contDiff.comp reCLM.contDiff).add
      ((ofRealCLM.contDiff.comp (Real.contDiff_exp.comp imCLM.contDiff)).mul contDiff_const)
  have c3 : ContDiffAt ℝ ∞ (discCoord I) (expImag w) :=
    contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).mul
      ((contDiffAt_id.add contDiffAt_const).inv h3))
  refine ⟨show ContDiffAt ℝ ∞ (discCoord I ∘ (expImag ∘ lineCoord a)) z from
    c3.comp z (c2.contDiffAt.comp z c1), ?_⟩
  set E : ℂ →L[ℝ] ℂ := reCLM.smulRight (1 : ℂ) + (Real.exp w.im • imCLM).smulRight I
  have d2 : HasFDerivAt expImag E w := by
    have he : HasFDerivAt (fun v : ℂ => Real.exp v.im) (Real.exp w.im • imCLM) w :=
      (Real.hasDerivAt_exp w.im).comp_hasFDerivAt w imCLM.hasFDerivAt
    have h : HasFDerivAt (fun v : ℂ => v.re • (1 : ℂ) + Real.exp v.im • I) E w :=
      (reCLM.hasFDerivAt.smul_const (1 : ℂ)).fun_add (he.smul_const I)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
    simp [expImag]
  have hM : HasFDerivAt (discCoord I ∘ (expImag ∘ lineCoord a))
      ((fderiv ℝ (discCoord I) (expImag w)).comp
      (E.comp (fderiv ℝ (lineCoord a) z))) z :=
    ((c3.differentiableAt (by simp)).hasFDerivAt).comp z
      (d2.comp z (c1.differentiableAt (by simp)).hasFDerivAt)
  rw [show (fun v => discCoord I (expImag (lineCoord a v))) = discCoord I ∘ (expImag ∘ lineCoord a)
    from rfl, hM.fderiv, ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp, LinearMap.det_comp]
  refine mul_pos (det_fderiv_pos_of_hasDerivAt d3 ?_) (mul_pos ?_
    (det_fderiv_pos_of_hasDerivAt d1 ?_))
  · simp [h3]
  · rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, E, exp_ofReal_re, Real.exp_pos]
  · simp [ha0, h1]

end MonogonEmbedding

open MonogonEmbedding

/-- The boundary of the disc with one marked point on the circle, that point left out, is one
edge. -/
theorem SmoothDisc.sameBoundaryEdge_of_monogon {p : SmoothDisc} (hp : ‖p.val‖ = 1)
    {P : Finset SmoothDisc} (hP : ∀ z, z ∈ P ↔ z = p) {x y : (discSurface P).punctured}
    (hx : (𝓡∂ 2).IsBoundaryPoint x) (hy : (𝓡∂ 2).IsBoundaryPoint y) :
    Skein.SameBoundaryEdge x y := by
  set a := planeToComplex p.val
  have ha : ‖a‖ = 1 := (norm_planeToComplex _).trans hp
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hne : ∀ {z : SmoothDisc}, z ∉ P → planeToComplex z.val ≠ a := fun {z} hz e =>
    hz ((hP z).2 (val_injective (planeToComplex.injective e)))
  set c : ℝ → ℂ := fun t => discCoord a (t * I)
  have hre0 : ∀ t : ℝ, (0 : ℝ) ≤ ((t : ℂ) * I).re := fun t => by simp
  have hc : ∀ t : ℝ, ‖planeToComplex.symm (c t)‖ = 1 := fun t => by
    rw [← norm_planeToComplex, ContinuousLinearEquiv.apply_symm_apply]
    simp only [c, discCoord, norm_mul, ha, norm_div, one_mul]
    rw [div_eq_one_iff_eq (norm_ne_zero_iff.2 (add_one_ne_zero (hre0 t))),
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
      normSq_apply, normSq_apply]
    simp
  have hcP : ∀ t : ℝ, clamp (planeToComplex.symm (c t)) ∈ (discSurface P).punctured := by
    intro t hm
    have := congrArg (fun z => planeToComplex z.val) ((hP _).1 hm)
    simp only [val_clamp (hc t).le, ContinuousLinearEquiv.apply_symm_apply] at this
    have h' : ((t : ℂ) * I - 1) / ((t : ℂ) * I + 1) = 1 :=
      mul_left_cancel₀ ha0 (this.trans (mul_one a).symm)
    rw [div_eq_one_iff_eq (add_one_ne_zero (hre0 t))] at h'
    have := congrArg Complex.re h'
    simp only [sub_re, add_re, one_re] at this
    linarith
  set γ : ℝ → (discSurface P).punctured := fun t => ⟨_, hcP t⟩
  have hγ : Continuous γ := by
    refine (continuous_clamp.comp (planeToComplex.symm.continuous.comp ?_)).subtype_mk _
    exact continuous_const.mul ((continuous_ofReal.mul continuous_const).sub continuous_const |>.div
      ((continuous_ofReal.mul continuous_const).add continuous_const)
        fun t => add_one_ne_zero (hre0 t))
  have hcov : ∀ z : (discSurface P).punctured, (𝓡∂ 2).IsBoundaryPoint z → z ∈ range γ := by
    intro z hz
    have hz1 : ‖(planeToComplex z.1.val)‖ = 1 := (norm_planeToComplex _).trans
      (mem_boundary_iff.1 (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1 hz))
    set w := lineCoord a (planeToComplex z.1.val) with hwdef
    have hw0 : w.re = 0 := by
      have hζ : ‖planeToComplex z.1.val / a‖ = 1 := by rw [norm_div, ha, hz1, div_one]
      set ζ := planeToComplex z.1.val / a
      have h2 : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
        rw [← normSq_apply, normSq_eq_norm_sq, hζ, one_pow]
      show ((1 + ζ) / (1 - ζ)).re = 0
      rw [div_re, ← add_div]
      simp
      left
      nlinarith
    refine ⟨w.im, Subtype.ext (val_injective (planeToComplex.injective ?_))⟩
    show planeToComplex (clamp (planeToComplex.symm (c w.im))).val = _
    rw [val_clamp (hc _).le, ContinuousLinearEquiv.apply_symm_apply]
    show discCoord a _ = _
    rw [show ((w.im : ℝ) : ℂ) * I = w from Complex.ext (by simp [hw0]) (by simp), hwdef,
      discCoord_lineCoord ha0 (hne z.2)]
  refine (isPreconnected_range hγ).subset_connectedComponentIn (hcov x hx) ?_ (hcov y hy)
  rintro _ ⟨t, rfl⟩
  refine ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.2 (mem_boundary_iff.2 ?_)
  show ‖(clamp (planeToComplex.symm (c t))).val‖ = 1
  rw [val_clamp (hc t).le]
  exact hc t

/-- The disc with one marked point on the circle embeds openly in the bigon. -/
theorem SmoothDisc.exists_monogon_embedding {p : SmoothDisc} (hp : ‖p.val‖ = 1)
    {P : Finset SmoothDisc} (hP : ∀ z, z ∈ P ↔ z = p) :
    ∃ f : (discSurface P).punctured → Skein.bigon.punctured, Topology.IsOpenEmbedding f ∧
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f ∧
      IsOrientationPreserving (discSurface P).puncturedOrientation
        Skein.bigon.puncturedOrientation f ∧
      ∀ x y : (discSurface P).punctured, (𝓡∂ 2).IsBoundaryPoint x → (𝓡∂ 2).IsBoundaryPoint y →
        Skein.SameBoundaryEdge x y := by
  classical
  set a := planeToComplex p.val
  have ha : ‖a‖ = 1 := (norm_planeToComplex _).trans hp
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hI0 : (I : ℂ) ≠ 0 := I_ne_zero
  set M : ℂ → ℂ := fun z => discCoord I (expImag (lineCoord a z))
  have hre : ∀ z : ℂ, ‖z‖ ≤ 1 → 0 ≤ (expImag (lineCoord a z)).re := fun z hz => by
    simpa [expImag, exp_ofReal_re] using re_lineCoord ha hz
  have hmaps : MapsTo M (closedBall 0 1) (closedBall 0 1) := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    simpa [M, discCoord] using norm_cayley_le (hre z hz)
  have hne : ∀ {z : SmoothDisc}, z ∉ P → planeToComplex z.val ≠ a := fun {z} hz e =>
    hz ((hP z).2 (val_injective (planeToComplex.injective e)))
  -- the marked points of the bigon are not reached
  have hmarked : ∀ y : SmoothDisc, y ∈ Skein.bigon.marked ↔
      planeToComplex y.val = I ∨ planeToComplex y.val = -I := fun y => by
    show y ∈ ({clamp (Canon.planePoint 0 1), clamp (Canon.planePoint 0 (-1))} : Finset SmoothDisc) ↔
      _
    rw [Finset.mem_insert, Finset.mem_singleton, ← val_injective.eq_iff,
      ← val_injective.eq_iff (b := clamp (Canon.planePoint 0 (-1))),
      ← planeToComplex.injective.eq_iff,
      ← planeToComplex.injective.eq_iff (b := (clamp (Canon.planePoint 0 (-1))).val),
      Skein.Bigon.val_clamp_planePoint (by norm_num),
      Skein.Bigon.val_clamp_planePoint (by norm_num)]
    simp [planeToComplex_apply]
  have hnotMem : ∀ z : SmoothDisc, discMapOf M z ∉ Skein.bigon.marked := fun z hm => by
    have hg := hre _ (mem_closedBall_zero_iff.1 (planeToComplex_val_mem z))
    set g := expImag (lineCoord a (planeToComplex z.val))
    have him : g.im ≠ 0 := by simp [g, expImag, exp_ofReal_re, Real.exp_ne_zero]
    rcases (hmarked _).1 hm with h | h <;> rw [planeToComplex_val_discMapOf hmaps] at h
    · have h' : (g - 1) / (g + 1) = 1 := mul_left_cancel₀ hI0 (h.trans (mul_one I).symm)
      rw [div_eq_one_iff_eq (add_one_ne_zero hg)] at h'
      have := congrArg Complex.re h'
      simp only [sub_re, add_re, one_re] at this
      linarith
    · have h' : (g - 1) / (g + 1) = -1 := mul_left_cancel₀ hI0 (h.trans (by simp))
      rw [div_eq_iff (add_one_ne_zero hg)] at h'
      have := congrArg Complex.im h'
      simp at this
      exact him (by linarith)
  have hd : ∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ a → ContDiffAt ℝ ∞ M z ∧
      0 < LinearMap.det (fderiv ℝ M z : ℂ →ₗ[ℝ] ℂ) := fun z hz hza =>
    contDiffAt_embeddingMap ha hz hza
  set F : (discSurface P).carrier → Skein.bigon.carrier := discMapOf M
  set f : (discSurface P).punctured → Skein.bigon.punctured := fun x => ⟨F x.1, hnotMem x.1⟩
  have hsm : ∀ x : (discSurface P).punctured,
      ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ F x.1 ∧
        PreservesOrientationAt (discSurface P).orientation Skein.bigon.orientation F x.1 :=
    fun x =>
      contMDiffAt_discMapOf hmaps (hd _ (mem_closedBall_zero_iff.1 (planeToComplex_val_mem _))
      (hne x.2)).1 (hd _ (mem_closedBall_zero_iff.1 (planeToComplex_val_mem _)) (hne x.2)).2
  have hf : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f := fun x =>
    (ContMDiffAt.subtypeVal_comp_iff _ _ x).1
      ((hsm x).1.comp x contMDiff_subtype_val.contMDiffAt)
  -- the image and the inverse
  set g : Skein.bigon.punctured → ℂ := fun y => lineCoord I (planeToComplex y.1.val)
  have hgre : ∀ y, 0 ≤ (g y).re := fun y =>
    re_lineCoord (by simp) (mem_closedBall_zero_iff.1 (planeToComplex_val_mem _))
  have hg : Continuous g := by
    have hv : Continuous fun y : Skein.bigon.punctured => planeToComplex y.1.val :=
      planeToComplex.continuous.comp (continuous_val.comp continuous_subtype_val)
    refine (continuous_const.add (hv.div_const I)).div (continuous_const.sub (hv.div_const I))
      fun y => sub_ne_zero.2 fun h => y.2 ((hmarked _).2 (.inl ?_))
    exact (div_eq_one_iff_eq hI0).1 h.symm
  have hgf : ∀ x, g (f x) = expImag (lineCoord a (planeToComplex x.1.val)) := fun x => by
    refine (congrArg (lineCoord I) (planeToComplex_val_discMapOf hmaps x.1)).trans ?_
    exact lineCoord_discCoord hI0 (add_one_ne_zero (hre _
      (mem_closedBall_zero_iff.1 (planeToComplex_val_mem _))))
  set N : Skein.bigon.punctured → ℂ := fun y =>
    discCoord a ((g y).re + (Real.log (g y).im : ℝ) * I)
  have hN : ∀ y, ‖N y‖ ≤ 1 ∧ N y ≠ a := fun y => by
    set w : ℂ := (g y).re + (Real.log (g y).im : ℝ) * I
    have hw : 0 ≤ w.re := by simpa [w] using hgre y
    refine ⟨by simpa [N, discCoord, ha] using norm_cayley_le hw, fun h => ?_⟩
    have h' : (w - 1) / (w + 1) = 1 := mul_left_cancel₀ ha0 (h.trans (mul_one a).symm)
    rw [div_eq_one_iff_eq (add_one_ne_zero hw)] at h'
    have := congrArg Complex.re h'
    simp only [sub_re, add_re, one_re] at this
    linarith
  set U : Set Skein.bigon.punctured := {y | 0 < (g y).im}
  have hN' : ∀ y, clamp (planeToComplex.symm (N y)) ∈ (discSurface P).punctured := fun y hm => by
    have := congrArg (fun z => planeToComplex z.val) ((hP _).1 hm)
    simp only [val_clamp (show ‖planeToComplex.symm (N y)‖ ≤ 1 by
      rw [← norm_planeToComplex]; simpa using (hN y).1),
      ContinuousLinearEquiv.apply_symm_apply] at this
    exact (hN y).2 this
  set finv : Skein.bigon.punctured → (discSurface P).punctured := fun y =>
    ⟨clamp (planeToComplex.symm (N y)), hN' y⟩
  have hfinv : ∀ y, planeToComplex (finv y).1.val = N y := fun y => by
    show planeToComplex (clamp (planeToComplex.symm (N y))).val = _
    rw [val_clamp (by rw [← norm_planeToComplex]; simpa using (hN y).1),
      ContinuousLinearEquiv.apply_symm_apply]
  have hleft : ∀ x, finv (f x) = x := fun x => by
    refine Subtype.ext (val_injective (planeToComplex.injective ?_))
    rw [hfinv]
    simp only [N, hgf]
    simp [expImag, exp_ofReal_re, Real.log_exp, re_add_im, discCoord_lineCoord ha0 (hne x.2)]
  have hright : ∀ y ∈ U, f (finv y) = y := fun y hy => by
    refine Subtype.ext (val_injective (planeToComplex.injective ?_))
    show planeToComplex (discMapOf M (finv y).1).val = _
    rw [planeToComplex_val_discMapOf hmaps, hfinv]
    show discCoord I (expImag (lineCoord a (discCoord a _))) = _
    rw [lineCoord_discCoord ha0 (add_one_ne_zero (by simpa using hgre y))]
    have e : expImag ((g y).re + (Real.log (g y).im : ℝ) * I) = g y :=
      Complex.ext (by simp [expImag, exp_ofReal_re])
        (by simp [expImag, Real.exp_log hy])
    rw [e]
    exact discCoord_lineCoord hI0 fun h => y.2 ((hmarked _).2 (.inl h))
  have hrange : range f = U := Subset.antisymm
    (range_subset_iff.2 fun x => show 0 < (g (f x)).im by
      simp [hgf, expImag, exp_ofReal_re, Real.exp_pos]) fun y hy => ⟨finv y, hright y hy⟩
  have hUo : IsOpen U := isOpen_lt continuous_const (continuous_im.comp hg)
  have hinvc : ContinuousOn finv U := by
    refine (Topology.IsInducing.subtypeVal.continuousOn_iff).2 ?_
    refine continuous_clamp.comp_continuousOn (planeToComplex.symm.continuous.comp_continuousOn ?_)
    have hw : ContinuousOn (fun y => ((g y).re : ℂ) + (Real.log (g y).im : ℝ) * I) U :=
      ((continuous_ofReal.comp (continuous_re.comp hg)).continuousOn).add
        ((continuous_ofReal.comp_continuousOn ((continuous_im.comp hg).continuousOn.log
          fun y hy => ne_of_gt hy)).mul continuousOn_const)
    exact continuousOn_const.mul ((hw.sub continuousOn_const).div (hw.add continuousOn_const)
      fun y _ => add_one_ne_zero (by simpa using hgre y))
  refine ⟨f, Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hf.continuous
    (LeftInverse.injective hleft) (fun W hW => ?_), hf, fun x => ?_, fun x y hx hy => ?_⟩
  · have : f '' W = U ∩ finv ⁻¹' W := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hrange ▸ mem_range_self x, by rwa [mem_preimage, hleft]⟩
      · exact fun h => ⟨finv y, h.2, hright y h.1⟩
    rw [this]
    exact hinvc.isOpen_inter_preimage hUo hW
  · refine PreservesOrientationAt.of_comp_left (g := (Subtype.val : Skein.bigon.punctured → _))
      (o'' := Skein.bigon.orientation)
      (ManifoldOrientation.isOrientationPreserving_restrict _ _ _) ?_
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp))
    exact PreservesOrientationAt.comp (g := F)
      (f := (Subtype.val : (discSurface P).punctured → _)) (hsm x).2
      (ManifoldOrientation.isOrientationPreserving_restrict _ _ _)
      ((hsm x).1.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  · exact sameBoundaryEdge_of_monogon hp hP hx hy

namespace MarkedSurface

variable {S : MarkedSurface}

/-- A disc with one marked point on the boundary embeds openly in the bigon, the points of its
boundary lying on one edge. -/
theorem exists_monogon_embedding (e : S.carrier ≃ₜ closedBall (0 : ℂ) 1) (hM : S.BoundaryMarked)
    (hc : S.marked.card = 1) :
    ∃ f : S.punctured → Skein.bigon.punctured, Topology.IsOpenEmbedding f ∧
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f ∧
      IsOrientationPreserving S.puncturedOrientation Skein.bigon.puncturedOrientation f ∧
      ∀ x y : S.punctured, (𝓡∂ 2).IsBoundaryPoint x → (𝓡∂ 2).IsBoundaryPoint y →
        Skein.SameBoundaryEdge x y := by
  classical
  obtain ⟨P, φ, d, hφ, hPn, -, ho⟩ := exists_discModel e hM (Finset.card_pos.1 (by omega))
  obtain ⟨p, hp⟩ : ∃ p, P = {p} := by
    refine Finset.card_eq_one.1 (Eq.trans ?_ hc)
    exact Finset.card_bij (fun z _ => φ z) (fun z hz => (hφ z).2 hz)
      (fun _ _ _ _ h => φ.injective h) fun y hy =>
      ⟨φ.symm y, (hφ _).1 (by rwa [φ.apply_symm_apply]), φ.apply_symm_apply y⟩
  obtain ⟨f, hfo, hfs, hfp, hfe⟩ := SmoothDisc.exists_monogon_embedding (P := P)
    (hPn p (by simp [hp])) (fun z => by simp [hp])
  refine ⟨f ∘ d.symm, hfo.comp d.symm.toHomeomorph.isOpenEmbedding, hfs.comp d.symm.contMDiff,
    hfp.comp ho.symm_diffeomorph (hfs.mdifferentiable (by simp))
      (d.symm.mdifferentiable (by simp)), fun x y hx hy => ?_⟩
  have h := (hfe _ _ ((Skein.isBoundaryPoint_diffeomorph d.symm x).2 hx)
    ((Skein.isBoundaryPoint_diffeomorph d.symm y).2 hy)).map d
  rwa [d.apply_symm_apply, d.apply_symm_apply] at h

end MarkedSurface

end Canon

end
