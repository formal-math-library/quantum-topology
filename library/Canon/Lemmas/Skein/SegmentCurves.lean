/-
The curves of the plane in which every point off one open segment is marked.
-/
import Canon.Lemmas.Skein.PlaneMarkedCurves
import Canon.Skein.MulticurveLinkRelations
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# One segment in the plane

In the plane let every point be marked which is not on the open segment from `0` to `1`.  The only
curves are then the arcs which run through the segment from end to end, and any two of them are
homotopic.
-/

open Set
open scoped Manifold ContDiff

namespace Skein.SegmentCurves

open HomotopicMulticurves

noncomputable section

attribute [local instance] Complex.finrank_real_complex_fact

/-- The marked points: all points but those of the open segment from `0` to `1`. -/
def marked : Set ℂ := {z | z.im = 0 → z.re ∉ Ioo (0 : ℝ) 1}

/-- The point `x` of the line is marked exactly when it is not on the segment. -/
theorem ofReal_mem {x : ℝ} : (x : ℂ) ∈ marked ↔ x ∉ Ioo (0 : ℝ) 1 := by
  simp [marked]

/-- The points which are not marked. -/
theorem notMem_marked {z : ℂ} : z ∉ marked ↔ z.im = 0 ∧ z.re ∈ Ioo (0 : ℝ) 1 := by
  simp [marked]

/-- A function which runs through the segment from end to end, as an arc. -/
def arc (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (Icc 0 1))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin f (Icc 0 1) t ≠ 0)
    (h0 : f 0 ∉ Ioo (0 : ℝ) 1) (h1 : f 1 ∉ Ioo (0 : ℝ) 1) (hm : MapsTo f (Ioo 0 1) (Ioo 0 1)) :
    MarkedCurve 𝓘(ℝ, ℂ) ℂ marked :=
  ⟨(false, fun t => (f (projIcc (0 : ℝ) 1 zero_le_one t) : ℂ)), by
    have he : ∀ t ∈ Icc (0 : ℝ) 1, (f (projIcc (0 : ℝ) 1 zero_le_one t) : ℂ) = (f t : ℂ) :=
      fun t ht => by rw [projIcc_of_mem zero_le_one ht]
    have hc : ContDiffOn ℝ ∞ (fun t => (f t : ℂ)) (Icc 0 1) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn hf
    refine ⟨fun h => absurd h Bool.false_ne_true, fun _ t => ?_, ?_, ?_, fun _ => ⟨?_, ?_⟩, ?_⟩
    · show (f _ : ℂ) = f _
      rw [projIcc_val]
    · rw [PlaneMarkedCurve.domain_false, contMDiffOn_iff_contDiffOn]
      exact hc.congr he
    · intro t ht h
      rw [PlaneMarkedCurve.domain_false] at ht h
      rw [mfderivWithin_eq_fderivWithin, fderivWithin_congr he (he t ht)] at h
      have h2 : HasDerivWithinAt f (derivWithin f (Icc 0 1) t) (Icc 0 1) t :=
        ((hf.differentiableOn (by simp)) t ht).hasDerivWithinAt
      have h3 := (h2.ofReal_comp).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
      have h4 : derivWithin (fun t => (f t : ℂ)) (Icc 0 1) t = 0 := by
        rw [derivWithin, h]; rfl
      rw [h4] at h3
      exact hd t ht (by exact_mod_cast h3.symm)
    · show (f _ : ℂ) ∈ marked
      rw [projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one)]
      exact ofReal_mem.2 h0
    · show (f _ : ℂ) ∈ marked
      rw [projIcc_of_mem zero_le_one (right_mem_Icc.2 zero_le_one)]
      exact ofReal_mem.2 h1
    · rintro t (h | ht)
      · exact absurd h Bool.false_ne_true
      · show (f _ : ℂ) ∉ marked
        rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht), ofReal_mem, not_not]
        exact hm ht⟩

/-- There is no loop. -/
theorem loop_eq_false (c : MarkedCurve 𝓘(ℝ, ℂ) ℂ marked) : c.loop = false := by
  by_contra hl
  rw [Bool.not_eq_false] at hl
  have hper : Function.Periodic c.toFun 1 := c.2.1 hl
  have hdom : MarkedCurve.domain c.loop = univ := by rw [hl, PlaneMarkedCurve.domain_true]
  have hc : ContDiff ℝ ∞ c.toFun := by
    have h := c.2.2.2.1
    change ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ c.toFun (MarkedCurve.domain c.loop) at h
    rw [hdom, contMDiffOn_univ, contMDiff_iff_contDiff] at h
    exact h
  have hz : ∀ t, (c.toFun t).im = 0 ∧ (c.toFun t).re ∈ Ioo (0 : ℝ) 1 := fun t =>
    notMem_marked.1 (c.2.2.2.2.2.2 t (Or.inl hl))
  let f : ℝ → ℝ := fun t => (c.toFun t).re
  have hf : ContDiff ℝ ∞ f := Complex.reCLM.contDiff.comp hc
  have hcf : c.toFun = fun t => (f t : ℂ) := funext fun t => Complex.ext (by simp [f])
    (by simp [(hz t).1])
  obtain ⟨t₀, -, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one (α := ℝ)))
    hf.continuous.continuousOn
  have hmax' : ∀ t, f t ≤ f t₀ := fun t => by
    obtain ⟨u, hu, hut⟩ := hper.exists_mem_Ico₀ one_pos t
    have : f t = f u := congrArg Complex.re hut
    rw [this]
    exact hmax (Ico_subset_Icc_self hu)
  have hd : deriv f t₀ = 0 := IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall hmax')
  have h := c.2.2.2.2.1 t₀
  change t₀ ∈ MarkedCurve.domain c.loop →
    mfderivWithin 𝓘(ℝ) 𝓘(ℝ, ℂ) c.toFun (MarkedCurve.domain c.loop) t₀ ≠ 0 at h
  rw [hdom, mfderivWithin_univ, mfderiv_eq_fderiv] at h
  refine h (mem_univ _) (ContinuousLinearMap.ext_ring ?_)
  show deriv c.toFun t₀ = 0
  rw [hcf, ((hf.differentiable (by simp) t₀).hasDerivAt.ofReal_comp).deriv, hd]
  simp

/-- **Every curve runs through the segment from end to end.** -/
theorem exists_eq_arc (c : MarkedCurve 𝓘(ℝ, ℂ) ℂ marked) :
    ∃ f : ℝ → ℝ, ContDiffOn ℝ ∞ f (Icc 0 1) ∧
      (∀ t, c.toFun t = (f (projIcc (0 : ℝ) 1 zero_le_one t) : ℂ)) ∧
      ((f 0 = 0 ∧ f 1 = 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin f (Icc 0 1) t) ∨
        (f 0 = 1 ∧ f 1 = 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, derivWithin f (Icc 0 1) t < 0)) := by
  have hl := loop_eq_false c
  have hdom : MarkedCurve.domain c.loop = Icc 0 1 := by rw [hl, PlaneMarkedCurve.domain_false]
  have hc : ContDiffOn ℝ ∞ c.toFun (Icc 0 1) := by
    have h := c.2.2.2.1
    change ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ c.toFun (MarkedCurve.domain c.loop) at h
    rw [hdom, contMDiffOn_iff_contDiffOn] at h
    exact h
  have hz : ∀ t ∈ Ioo (0 : ℝ) 1, (c.toFun t).im = 0 ∧ (c.toFun t).re ∈ Ioo (0 : ℝ) 1 :=
    fun t ht => notMem_marked.1 (c.2.2.2.2.2.2 t (Or.inr ht))
  let f : ℝ → ℝ := fun t => (c.toFun t).re
  have hf : ContDiffOn ℝ ∞ f (Icc 0 1) := Complex.reCLM.contDiff.comp_contDiffOn hc
  have hcl : Icc (0 : ℝ) 1 ⊆ closure (Ioo 0 1) := by rw [closure_Ioo zero_ne_one]
  have him : ∀ t ∈ Icc (0 : ℝ) 1, (c.toFun t).im = 0 :=
    EqOn.of_subset_closure (s := Ioo 0 1) (f := fun t => (c.toFun t).im) (g := fun _ => 0)
      (fun t ht => (hz t ht).1) (Complex.continuous_im.comp_continuousOn hc.continuousOn)
      continuousOn_const Ioo_subset_Icc_self hcl
  have hcf : ∀ t ∈ Icc (0 : ℝ) 1, c.toFun t = (f t : ℂ) := fun t ht =>
    Complex.ext (by simp [f]) (by simp [him t ht])
  have hcf' : ∀ t, c.toFun t = (f (projIcc (0 : ℝ) 1 zero_le_one t) : ℂ) := fun t => by
    rw [← hcf _ (projIcc (0 : ℝ) 1 zero_le_one t).2]
    exact c.2.2.1 hl t
  have hd0 : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin f (Icc 0 1) t ≠ 0 := by
    intro t ht h0
    have h := c.2.2.2.2.1 t
    change t ∈ MarkedCurve.domain c.loop →
      mfderivWithin 𝓘(ℝ) 𝓘(ℝ, ℂ) c.toFun (MarkedCurve.domain c.loop) t ≠ 0 at h
    rw [hdom, mfderivWithin_eq_fderivWithin] at h
    refine h ht (ContinuousLinearMap.ext_ring ?_)
    have h2 : HasDerivWithinAt f (derivWithin f (Icc 0 1) t) (Icc 0 1) t :=
      ((hf.differentiableOn (by simp)) t ht).hasDerivWithinAt
    have h3 := (h2.ofReal_comp).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    rw [h0] at h3
    show derivWithin c.toFun (Icc 0 1) t = 0
    rw [derivWithin_congr hcf (hcf t ht), h3]
    simp
  have hcont : ContinuousOn (derivWithin f (Icc 0 1)) (Icc 0 1) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp)
  have h01 : ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ Icc (0 : ℝ) 1 := fun t ht => by
    have h := MapsTo.closure_of_continuousOn (f := f) (s := Ioo 0 1) (t := Ioo 0 1)
      (fun u hu => (hz u hu).2) (by rw [closure_Ioo zero_ne_one]; exact hf.continuousOn)
    rw [closure_Ioo zero_ne_one] at h
    exact h ht
  have hend : ∀ t, c.toFun t ∈ marked → t ∈ Icc (0 : ℝ) 1 → f t = 0 ∨ f t = 1 := by
    intro t hm ht
    rw [hcf t ht, ofReal_mem] at hm
    by_contra h
    rw [not_or] at h
    exact hm ⟨lt_of_le_of_ne (h01 t ht).1 (Ne.symm h.1), lt_of_le_of_ne (h01 t ht).2 h.2⟩
  have e0 := hend 0 (c.2.2.2.2.2.1 hl).1 (left_mem_Icc.2 zero_le_one)
  have e1 := hend 1 (c.2.2.2.2.2.1 hl).2 (right_mem_Icc.2 zero_le_one)
  have hsign : (∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin f (Icc 0 1) t) ∨
      ∀ t ∈ Icc (0 : ℝ) 1, derivWithin f (Icc 0 1) t < 0 := by
    by_contra h
    push Not at h
    obtain ⟨⟨t, ht, h1⟩, u, hu, h2⟩ := h
    obtain ⟨v, hv, h3⟩ := (isPreconnected_Icc.image _ hcont).ordConnected.out
      (mem_image_of_mem _ ht) (mem_image_of_mem _ hu) ⟨h1, h2⟩
    exact hd0 v hv h3
  have hint : ∀ t ∈ interior (Icc (0 : ℝ) 1), deriv f t = derivWithin f (Icc 0 1) t :=
    fun t ht => (derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 ht)).symm
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  refine ⟨f, hf, hcf', hsign.imp (fun h => ?_) fun h => ?_⟩
  · have := strictMonoOn_of_deriv_pos (convex_Icc 0 1) hf.continuousOn (fun t ht => by
      rw [hint t ht]; exact h t (interior_subset ht)) h0 h1 zero_lt_one
    rcases e0 with e0 | e0 <;> rcases e1 with e1 | e1 <;> rw [e0, e1] at this <;>
      first
      | exact ⟨e0, e1, h⟩
      | exact absurd this (by norm_num)
  · have := strictAntiOn_of_deriv_neg (convex_Icc 0 1) hf.continuousOn (fun t ht => by
      rw [hint t ht]; exact h t (interior_subset ht)) h0 h1 zero_lt_one
    rcases e0 with e0 | e0 <;> rcases e1 with e1 | e1 <;> rw [e0, e1] at this <;>
      first
      | exact ⟨e0, e1, h⟩
      | exact absurd this (by norm_num)

/-- The segment itself, as an arc. -/
def edge : MarkedCurve 𝓘(ℝ, ℂ) ℂ marked :=
  arc id contDiff_id.contDiffOn
    (fun t ht => by rw [derivWithin_id t _ (uniqueDiffOn_Icc zero_lt_one t ht)]; exact one_ne_zero)
    (fun h => lt_irrefl _ h.1) (fun h => lt_irrefl _ h.2) fun _ ht => ht

/-- The homotopy through the combinations `(1 - s) f + s g` of two functions which run through the
segment in the same direction, the second being an affine one. -/
theorem exists_homotopy {f g : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc 0 1)) (hg : ContDiff ℝ ∞ g)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h0' : g 0 ∉ Ioo (0 : ℝ) 1) (h1' : g 1 ∉ Ioo (0 : ℝ) 1)
    (hm : MapsTo f (Ioo 0 1) (Ioo 0 1)) (hm' : MapsTo g (Ioo 0 1) (Ioo 0 1))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin f (Icc 0 1) t * deriv g t)
    {c : MarkedCurve 𝓘(ℝ, ℂ) ℂ marked}
    (hc : ∀ t, c.toFun t = (f (projIcc (0 : ℝ) 1 zero_le_one t) : ℂ)) :
    ∃ F : unitInterval → MarkedCurve 𝓘(ℝ, ℂ) ℂ marked, MarkedCurve.IsRegularHomotopy F ∧ F 0 = c ∧
      ∀ t, (F 1).toFun t = (g (projIcc (0 : ℝ) 1 zero_le_one t) : ℂ) := by
  let h : ℝ → ℝ → ℝ := fun s t => (1 - s) * f t + s * g t
  have hh : ∀ s, ContDiffOn ℝ ∞ (h s) (Icc 0 1) := fun s =>
    (contDiffOn_const.mul hf).add (contDiffOn_const.mul hg.contDiffOn)
  have hdh : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (h s) (Icc 0 1) t ≠ 0 := by
    intro s hs t ht h0
    have h1 : HasDerivWithinAt (h s) ((1 - s) * derivWithin f (Icc 0 1) t + s * deriv g t)
        (Icc 0 1) t :=
      (((hf.differentiableOn (by simp)) t ht).hasDerivWithinAt.const_mul _).add
        (((hg.differentiable (by simp)) t).hasDerivAt.hasDerivWithinAt.const_mul _)
    rw [h1.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)] at h0
    have h2 := hd t ht
    have h3 : deriv g t ≠ 0 := fun h => by rw [h, mul_zero] at h2; exact lt_irrefl _ h2
    have h4 : (1 - s) * (derivWithin f (Icc 0 1) t * deriv g t) + s * (deriv g t) ^ 2 = 0 := by
      linear_combination (deriv g t) * h0
    have h5 : 0 < (deriv g t) ^ 2 := by positivity
    rcases hs.1.eq_or_lt with rfl | hs0
    · simp at h4
      rcases h4 with h4 | h4
      · rw [h4, zero_mul] at h2; exact lt_irrefl _ h2
      · exact h3 h4
    · nlinarith [mul_pos hs0 h5, mul_nonneg (sub_nonneg.2 hs.2) h2.le]
  have he0 : ∀ s, h s 0 = g 0 := fun s => by simp only [h]; rw [h0]; ring
  have he1 : ∀ s, h s 1 = g 1 := fun s => by simp only [h]; rw [h1]; ring
  have hmh : ∀ s ∈ Icc (0 : ℝ) 1, MapsTo (h s) (Ioo 0 1) (Ioo 0 1) := fun s hs t ht =>
    convex_Ioo (0 : ℝ) 1 (hm ht) (hm' ht) (sub_nonneg.2 hs.2) hs.1 (by ring)
  let F : unitInterval → MarkedCurve 𝓘(ℝ, ℂ) ℂ marked := fun s =>
    arc (h s) (hh s) (hdh s s.2) (by rw [he0]; exact h0') (by rw [he1]; exact h1') (hmh s s.2)
  refine ⟨F, ⟨fun s => rfl, ?_, fun _ s => ?_⟩, ?_, fun t => ?_⟩
  · have hdom : MarkedCurve.domain (F 0).loop = Icc 0 1 := PlaneMarkedCurve.domain_false
    rw [hdom, contMDiffOn_iff_contDiffOn]
    have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (1 - p.1) * f p.2 + p.1 * g p.2)
        (Icc 0 1 ×ˢ Icc 0 1) :=
      ((contDiff_const.sub contDiff_fst).contDiffOn.mul
        (hf.comp contDiff_snd.contDiffOn fun p hp => hp.2)).add
        (contDiff_fst.mul (hg.comp contDiff_snd)).contDiffOn
    refine (Complex.ofRealCLM.contDiff.comp_contDiffOn h2).congr fun p hp => ?_
    show ((h (projIcc (0 : ℝ) 1 zero_le_one p.1) (projIcc (0 : ℝ) 1 zero_le_one p.2) : ℝ) : ℂ) = _
    rw [projIcc_of_mem zero_le_one hp.1, projIcc_of_mem zero_le_one hp.2]
    rfl
  · have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, (F s).toFun t = (h s t : ℂ) := fun t ht s => by
      show ((h s (projIcc (0 : ℝ) 1 zero_le_one t) : ℝ) : ℂ) = _
      rw [projIcc_of_mem zero_le_one ht]
    rw [key 0 (left_mem_Icc.2 zero_le_one), key 0 (left_mem_Icc.2 zero_le_one),
      key 1 (right_mem_Icc.2 zero_le_one), key 1 (right_mem_Icc.2 zero_le_one), he0, he0, he1, he1]
    exact ⟨rfl, rfl⟩
  · refine Subtype.ext (Prod.ext (loop_eq_false c).symm (funext fun t => ?_))
    show ((h 0 (projIcc (0 : ℝ) 1 zero_le_one t) : ℝ) : ℂ) = c.toFun t
    rw [hc]
    simp [h]
  · show ((h 1 (projIcc (0 : ℝ) 1 zero_le_one t) : ℝ) : ℂ) = _
    simp [h]

/-- **Every curve is deformed to the segment**, run forwards or backwards. -/
theorem exists_homotopy_edge (c : MarkedCurve 𝓘(ℝ, ℂ) ℂ marked) :
    ∃ (rev : Bool) (F : unitInterval → MarkedCurve 𝓘(ℝ, ℂ) ℂ marked),
      MarkedCurve.IsRegularHomotopy F ∧ F 0 = c ∧
        (F 1).toFun = fun t => edge.toFun (MulticurveLink.revParam rev t) := by
  obtain ⟨f, hf, hc, h⟩ := exists_eq_arc c
  have hm : MapsTo f (Ioo 0 1) (Ioo 0 1) := fun t ht => by
    have h1 : c.toFun t ∉ marked := c.2.2.2.2.2.2 t (Or.inr ht)
    rwa [hc, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht), ofReal_mem, not_not] at h1
  rcases h with ⟨h0, h1, hd⟩ | ⟨h0, h1, hd⟩
  · obtain ⟨F, hF, hF0, hF1⟩ := exists_homotopy hf contDiff_id h0 h1 (by simp) (by simp) hm
      (fun _ ht => ht) (fun t ht => by rw [deriv_id, mul_one]; exact hd t ht) hc
    exact ⟨false, F, hF, hF0, funext hF1⟩
  · obtain ⟨F, hF, hF0, hF1⟩ := exists_homotopy (g := fun t => 1 - t) hf
      (contDiff_const.sub contDiff_id) (by simpa using h0) (by simpa using h1) (by simp) (by simp)
      hm (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (fun t ht => by simpa using hd t ht) hc
    refine ⟨true, F, hF, hF0, funext fun t => (hF1 t).trans ?_⟩
    show _ = ((projIcc (0 : ℝ) 1 zero_le_one (1 - t) : ℝ) : ℂ)
    rw [PlaneMarkedCurve.projIcc_one_sub]

/-- A curve does not meet itself. -/
theorem injOn_toFun (c : MarkedCurve 𝓘(ℝ, ℂ) ℂ marked) : InjOn c.toFun (Icc 0 1) := by
  obtain ⟨f, hf, hc, h⟩ := exists_eq_arc c
  have hint : ∀ t ∈ interior (Icc (0 : ℝ) 1), deriv f t = derivWithin f (Icc 0 1) t :=
    fun t ht => (derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 ht)).symm
  have hinj : InjOn f (Icc 0 1) := by
    rcases h with ⟨-, -, h⟩ | ⟨-, -, h⟩
    · exact (strictMonoOn_of_deriv_pos (convex_Icc 0 1) hf.continuousOn fun t ht => by
        rw [hint t ht]; exact h t (interior_subset ht)).injOn
    · exact (strictAntiOn_of_deriv_neg (convex_Icc 0 1) hf.continuousOn fun t ht => by
        rw [hint t ht]; exact h t (interior_subset ht)).injOn
  intro t ht u hu e
  rw [hc, hc, projIcc_of_mem zero_le_one ht, projIcc_of_mem zero_le_one hu] at e
  exact hinj ht hu (Complex.ofReal_injective e)

/-- A curve passes through the midpoint of the segment, along it. -/
theorem exists_midpoint (c : MarkedCurve 𝓘(ℝ, ℂ) ℂ marked) :
    ∃ t ∈ Icc (0 : ℝ) 1, c.toFun t = (1 / 2 : ℝ) ∧ ∃ r : ℝ, r ≠ 0 ∧ c.outward t = (r : ℂ) := by
  obtain ⟨f, hf, hc, h⟩ := exists_eq_arc c
  obtain ⟨t, ht, h2, hd⟩ : ∃ t ∈ Icc (0 : ℝ) 1, f t = 1 / 2 ∧ derivWithin f (Icc 0 1) t ≠ 0 := by
    rcases h with ⟨h0, h1, h⟩ | ⟨h0, h1, h⟩
    · obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one hf.continuousOn
        (show (1 / 2 : ℝ) ∈ Icc (f 0) (f 1) by rw [h0, h1]; norm_num)
      exact ⟨t, ht, e, (h t ht).ne'⟩
    · obtain ⟨t, ht, e⟩ := intermediate_value_Icc' zero_le_one hf.continuousOn
        (show (1 / 2 : ℝ) ∈ Icc (f 1) (f 0) by rw [h0, h1]; norm_num)
      exact ⟨t, ht, e, (h t ht).ne⟩
  have hcf : ∀ t ∈ Icc (0 : ℝ) 1, c.toFun t = (f t : ℂ) := fun t ht => by
    rw [hc, projIcc_of_mem zero_le_one ht]
  refine ⟨t, ht, by rw [hcf t ht, h2], derivWithin f (Icc 0 1) t, hd, ?_⟩
  have h3 : mfderivWithin 𝓘(ℝ) 𝓘(ℝ, ℂ) c.toFun (MarkedCurve.domain c.loop) t (1 : ℝ) =
      ((derivWithin f (Icc 0 1) t : ℝ) : ℂ) := by
    rw [loop_eq_false c, PlaneMarkedCurve.domain_false, mfderivWithin_eq_fderivWithin,
      fderivWithin_congr hcf (hcf t ht)]
    exact ((hf.differentiableOn (by simp)) t ht).hasDerivWithinAt.ofReal_comp.derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht)
  have h4 : t ≠ 1 := by
    rintro rfl
    rcases h with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ <;> rw [h1] at h2 <;> norm_num at h2
  exact (if_neg h4).trans h3

open Classical in
/-- A transverse multicurve has at most one curve. -/
theorem subsingleton_of_isTransverse {X : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ marked)}
    (hX : IsTransverseMulticurve X) : Subsingleton X := by
  refine ⟨fun x y => ?_⟩
  by_contra hne
  obtain ⟨t, ht, hxt, r, hr, hx⟩ := exists_midpoint x.1
  obtain ⟨u, hu, hyu, q, hq, hy⟩ := exists_midpoint y.1
  have hp : ((1 / 2 : ℝ) : ℂ) ∉ marked := by rw [ofReal_mem]; norm_num
  have hpar : ∀ z : MarkedCurve 𝓘(ℝ, ℂ) ℂ marked, MarkedCurve.params z.loop = Icc 0 1 := fun z => by
    rw [loop_eq_false z]; rfl
  refine ((hX ((1 / 2 : ℝ) : ℂ)).1 (x, t) ⟨by rw [hpar]; exact ht, hxt⟩ (y, u)
    ⟨by rw [hpar]; exact hu, hyu⟩ fun e => hne (congrArg Prod.fst e)).2 hp ?_
  have key : ∀ r : ℝ, r ≠ 0 → Submodule.span ℝ {(r : ℂ)} = Submodule.span ℝ {(1 : ℂ)} := by
    intro r hr
    have : (r : ℂ) = r • (1 : ℂ) := by simp
    rw [this]
    exact Submodule.span_singleton_smul_eq hr.isUnit 1
  show Submodule.span ℝ {x.1.outward t} = Submodule.span ℝ {y.1.outward u}
  rw [hx, hy, key r hr, key q hq]

open Classical in
/-- A multicurve of at most one curve is transverse. -/
theorem strand_eq {X : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ marked)} [Subsingleton X] {p : ℂ}
    {a b : X × ℝ} (ha : a ∈ multicurveStrands X p) (hb : b ∈ multicurveStrands X p) : a = b := by
  have h1 : a.1 = b.1 := Subsingleton.elim _ _
  have hpar : ∀ z : MarkedCurve 𝓘(ℝ, ℂ) ℂ marked, MarkedCurve.params z.loop = Icc 0 1 := fun z => by
    rw [loop_eq_false z]; rfl
  refine Prod.ext h1 (injOn_toFun a.1.1 (hpar a.1.1 ▸ ha.1) (hpar b.1.1 ▸ hb.1) ?_)
  rw [ha.2, h1, hb.2]

open Classical in
/-- A multicurve of at most one curve is transverse. -/
theorem isTransverse_of_subsingleton (X : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ marked))
    [Subsingleton X] : IsTransverseMulticurve X := fun p =>
  ⟨fun _ ha _ hb hne => absurd (strand_eq ha hb) hne, fun _ =>
    (encard_le_one_iff.2 fun _ _ ha hb => strand_eq ha hb).trans (by norm_num)⟩

open Classical in
/-- A multicurve of at most one curve is simple. -/
theorem isSimple_of_subsingleton (X : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ marked))
    [Subsingleton X] : IsSimpleMulticurve X :=
  ⟨isTransverse_of_subsingleton X, fun _ _ _ ha _ hb => strand_eq ha hb, fun c _ =>
    ⟨fun h => Bool.false_ne_true ((loop_eq_false c).symm.trans h.1), fun h => zero_ne_one
      (injOn_toFun c (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) h.2.2.1)⟩⟩

open Classical in
/-- A multiset of at most one element has at most one member. -/
theorem subsingleton_of_card {α : Type*} {X : Multiset α} (h : Multiset.card X ≤ 1) :
    Subsingleton X :=
  Fintype.card_le_one_iff_subsingleton.1 (by rwa [Multiset.card_coe])

open Classical in
/-- A link is deformed to one which has the segment in the place of its curves. -/
theorem homotopic_of_eq_edge {L L' : MulticurveLink 𝓘(ℝ, ℂ) marked}
    (hcard : Multiset.card L.curves = Multiset.card L'.curves) (h : ∀ y : L'.curves, y.1 = edge) :
    L.Homotopic L' := by
  have := subsingleton_of_isTransverse L.transverse
  have := subsingleton_of_isTransverse L'.transverse
  choose rev F hF hF0 hF1 using exists_homotopy_edge
  let e : L.curves ≃ L'.curves := Fintype.equivOfCardEq (by
    rw [Multiset.card_coe, Multiset.card_coe, hcard])
  have hself : ∀ (K : MulticurveLink 𝓘(ℝ, ℂ) marked) (x y : K.curves) (t : ℝ), x = y →
      t ∈ Icc (0 : ℝ) 1 → K.Over (MulticurveLink.strandAt x t) (MulticurveLink.strandAt y t) := by
    rintro K x _ t rfl ht
    have hs : MulticurveLink.strandAt x t ∈ multicurveStrands K.curves (x.1.toFun t) := by
      simp only [MulticurveLink.strandAt, MulticurveLink.normParam, loop_eq_false x.1,
        Bool.false_eq_true, if_false]
      exact ⟨by rw [loop_eq_false x.1]; exact ht, rfl⟩
    exact (K.over_total _ _ hs _ hs).elim id id
  have hdom : ∀ c : MarkedCurve 𝓘(ℝ, ℂ) ℂ marked, MarkedCurve.domain c.loop = Icc 0 1 := fun c => by
    rw [loop_eq_false c, PlaneMarkedCurve.domain_false]
  refine ⟨e, fun x => F x.1, fun x => rev x.1, fun x => ⟨hF x.1, hF0 x.1, ?_⟩, fun s => ?_,
    fun x y t u htu => ?_⟩
  · rw [hF1, h (e x)]
  · have : Subsingleton (Finset.univ.val.map fun x : L.curves => F x.1 s :
        Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ marked)) := subsingleton_of_card (by
      rw [Multiset.card_map, Finset.card_val, Finset.card_univ]
      exact Fintype.card_le_one_iff_subsingleton.2 inferInstance)
    exact isTransverse_of_subsingleton _
  · obtain rfl : x = y := Subsingleton.elim _ _
    have htu' : ∀ s, t s = u s := fun s => injOn_toFun (F x.1 s) (hdom x.1 ▸ (htu s).1)
      (hdom x.1 ▸ (htu s).2.1) (htu s).2.2
    have hrev : ∀ r : Bool, MulticurveLink.revParam r (t 1) ∈ Icc (0 : ℝ) 1 := fun r => by
      have h1 : t 1 ∈ Icc (0 : ℝ) 1 := hdom x.1 ▸ (htu 1).1
      cases r
      · exact h1
      · exact ⟨sub_nonneg.2 h1.2, sub_le_self _ h1.1⟩
    rw [← htu' 0, ← htu' 1]
    exact iff_of_true (hself L x x _ rfl (hdom x.1 ▸ (htu 0).1)) (hself L' _ _ _ rfl (hrev _))

open Classical in
open Classical in
/-- **The links.** Two links with equal numbers of curves, none or one, have the same class. -/
theorem mk_eq_mk {L L' : MulticurveLink 𝓘(ℝ, ℂ) marked}
    (hcard : Multiset.card L.curves = Multiset.card L'.curves) :
    MulticurveLinkClass.mk L = MulticurveLinkClass.mk L' := by
  let X : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ marked) :=
    Multiset.replicate (Multiset.card L.curves) edge
  have : Subsingleton X := subsingleton_of_card (by
    rw [Multiset.card_replicate, ← Multiset.card_coe]
    exact Fintype.card_le_one_iff_subsingleton.2 (subsingleton_of_isTransverse L.transverse))
  have key : ∀ K : MulticurveLink 𝓘(ℝ, ℂ) marked, Multiset.card L.curves = Multiset.card K.curves →
      MulticurveLinkClass.mk K =
        MulticurveLinkClass.mk (.ofSimple X (isSimple_of_subsingleton X)) := fun K hK =>
    Quot.sound (homotopic_of_eq_edge (hK.symm.trans (Multiset.card_replicate _ _).symm)
      fun y => Multiset.eq_of_mem_replicate (Multiset.coe_mem (x := y)))
  exact (key L rfl).trans (key L' hcard).symm

/-- **There are no relations.** -/
theorem skeinRelations_eq_empty (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) (R : Type*) [CommRing R]
    (v : Rˣ) : MulticurveLink.skeinRelations 𝓘(ℝ, ℂ) marked o R v = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro x (((⟨L, LA, LB, ⟨e, ⟨he, -, he', -⟩, hd, -⟩, -⟩ | ⟨L, L₀, n, ⟨p, -, hp, -⟩, -⟩) |
    ⟨L, L', ⟨c, -, hc, -⟩, -⟩) | ⟨L, ⟨c, -, hc, -⟩, -⟩)
  · have h0 : e.symm 0 ∈ e.source := e.map_target (he' ⟨by simp, mem_univ _⟩)
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 he _ h0
    have h1 : e.symm 0 + (ε / 2 : ℝ) * Complex.I ∈ e.source := hb (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity)]
      linarith)
    have h2 := (notMem_marked.1 (disjoint_left.1 hd h0)).1
    have h3 := (notMem_marked.1 (disjoint_left.1 hd h1)).1
    simp [h2] at h3
    exact hε.ne' h3
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hp
    exact hp
  · exact Bool.false_ne_true ((loop_eq_false c).symm.trans hc.1)
  · have := injOn_toFun c (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) hc.2.2.1
    exact zero_ne_one this

open Classical in
/-- The number of curves of a link, on the free module and so modulo the skein relations. -/
theorem exists_linearMap_card (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) (R : Type*) [CommRing R]
    (v : Rˣ) :
    ∃ φ : ((MulticurveLinkClass 𝓘(ℝ, ℂ) marked →₀ R) ⧸
        Submodule.span R (MulticurveLink.skeinRelations 𝓘(ℝ, ℂ) marked o R v)) →ₗ[R] (ℕ →₀ R),
      ∀ L, φ (Submodule.Quotient.mk (.single (.mk L) 1)) =
        .single (Multiset.card L.curves) 1 := by
  let n : MulticurveLinkClass 𝓘(ℝ, ℂ) marked → ℕ :=
    Quot.lift (fun L => Multiset.card L.curves) fun L L' ⟨e, _⟩ => by
      rw [← Multiset.card_coe, ← Multiset.card_coe, Fintype.card_congr e]
  refine ⟨Submodule.liftQ _ (Finsupp.lmapDomain R R n) ?_, fun L => ?_⟩
  · rw [skeinRelations_eq_empty, Submodule.span_empty]
    exact bot_le
  · exact (Submodule.liftQ_apply _ _ _).trans Finsupp.mapDomain_single

end

end Skein.SegmentCurves
