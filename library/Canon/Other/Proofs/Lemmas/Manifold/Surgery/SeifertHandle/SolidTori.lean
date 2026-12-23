import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertHandle.Infinity

/-!
# The new solid tori of the handle

In the drawn-in coordinates a point of a tube is given by its radius, the angle across and the
place along the ellipse, and these formulas make sense at radius zero: there they give the core,
at the point fixed by the angle. So the identification of the complements extends over the solid
tori with the two circles exchanged, which gives the filling.

## Main definitions

* `Canon.SeifertHandle.filling`: the filling.
-/

noncomputable section

open Set Metric Topology

namespace Canon.SeifertHandle

/-- The radii in use. -/
abbrev Radii : Type := Icc (0 : ℝ) (1 / 40)

/-- The sum of the absolute coordinates of a point of the circle. -/
def diamondNorm (w : Circle) : ℝ := |(w : ℂ).re| + |(w : ℂ).im|

theorem diamondNorm_mem (w : Circle) : diamondNorm w ∈ Icc (1 : ℝ) 2 := by
  have h0 := (Complex.abs_re_le_norm w).trans (Circle.norm_coe w).le
  have h1 := (Complex.abs_im_le_norm w).trans (Circle.norm_coe w).le
  refine ⟨?_, by rw [diamondNorm]; linarith⟩
  have h : ‖(w : ℂ)‖ ≤ |(w : ℂ).re| + |(w : ℂ).im| := Complex.norm_le_abs_re_add_abs_im _
  rwa [Circle.norm_coe] at h

/-- The place across, from `-1` to `1`, of a direction. -/
def acrossAngle (w : Circle) : ℝ := (w : ℂ).re / diamondNorm w

theorem abs_acrossAngle_le (w : Circle) : |acrossAngle w| ≤ 1 := by
  have h := (diamondNorm_mem w).1
  rw [acrossAngle, abs_div, abs_of_pos (show 0 < diamondNorm w by linarith),
    div_le_one (by linarith), diamondNorm]
  linarith [abs_nonneg (w : ℂ).im]

/-- The point of a tube with given places in the drawn-in coordinates. -/
def tentModel (x : Circle × Circle × Radii) : ℝ × ℝ × ℝ :=
  tentPoint (20 * (x.2.2 : ℝ) * diamondNorm x.2.1) (acrossAngle x.2.1) |(x.1 : ℂ).im|

theorem tentModel_bounds (x : Circle × Circle × Radii) :
    20 * (x.2.2 : ℝ) * diamondNorm x.2.1 ∈ Icc (0 : ℝ) 1 ∧ |(x.1 : ℂ).im| ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := diamondNorm_mem x.2.1
  obtain ⟨r0, r1⟩ := x.2.2.2
  exact ⟨⟨by positivity, by nlinarith⟩, abs_nonneg _,
    (Complex.abs_im_le_norm _).trans (Circle.norm_coe _).le⟩

theorem tentModel_mem (x : Circle × Circle × Radii) : tentModel x ∈ halfSpace := by
  obtain ⟨⟨h0, -⟩, h2, h3⟩ := tentModel_bounds x
  have hw := abs_acrossAngle_le x.2.1
  have hD : |(|(x.1 : ℂ).im|) - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h0 (by linarith)) (by linarith))

/-- The flips of the half-space for the two tubes. -/
def modelFlip : Fin 2 → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := ![id, halfExchange]

/-- The relabellings of the signs for the two tubes. -/
def signFlip : Fin 2 → (Fin 3 → Bool) → Fin 3 → Bool := ![id, fun σ => σ ∘ exchangeWall]

/-- The exchanges of the quadrant domain for the two tubes. -/
def domainFlip : Fin 2 → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := ![id, boxExchange]

theorem modelFlip_mem (i : Fin 2) {q : ℝ × ℝ × ℝ} (hq : q ∈ halfSpace) :
    modelFlip i q ∈ halfSpace := by
  fin_cases i <;> exact hq

theorem tube_eq_planeSheet {σ : Fin 3 → Bool} {z w : Circle} {r : ℝ}
    (h0 : if σ 0 then (z : ℂ).re ≤ 0 else 0 ≤ (z : ℂ).re)
    (h1 : if σ 1 then (w : ℂ).im ≤ 0 else 0 ≤ (w : ℂ).im)
    (h2 : if σ 2 then (z : ℂ).im ≤ 0 else 0 ≤ (z : ℂ).im) (i : Fin 2) :
    tube i (z, r * w) = planeSheet (signFlip i σ) (domainFlip i
      ((1 + r * (w : ℂ).re) * |(z : ℂ).re|, r * |(w : ℂ).im|,
        3 / 4 * (1 + r * (w : ℂ).re) * |(z : ℂ).im|)) := by
  have key : firstTube (z, r * w) = planeSheet σ ((1 + r * (w : ℂ).re) * |(z : ℂ).re|,
      r * |(w : ℂ).im|, 3 / 4 * (1 + r * (w : ℂ).re) * |(z : ℂ).im|) := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_
    · show (1 + ((r : ℂ) * w).re) * (z : ℂ).re =
        signed (σ 0) ((1 + r * (w : ℂ).re) * |(z : ℂ).re|)
      rw [Complex.re_ofReal_mul]
      conv_lhs => rw [← signed_abs h0]
      cases σ 0 <;> simp [signed]
    · show ((r : ℂ) * w).im = signed (σ 1) (r * |(w : ℂ).im|)
      rw [Complex.im_ofReal_mul]
      conv_lhs => rw [← signed_abs h1]
      cases σ 1 <;> simp [signed]
    · show Circle.exp (3 * Real.pi / 4 * ((1 + ((r : ℂ) * w).re) * (z : ℂ).im)) = _
      rw [Complex.re_ofReal_mul]
      conv_lhs => rw [← signed_abs h2]
      show _ = Circle.exp (signed (σ 2) (Real.pi * (3 / 4 * (1 + r * (w : ℂ).re) * |(z : ℂ).im|)))
      congr 1
      cases σ 2 <;> simp [signed] <;> ring
  fin_cases i
  · exact key
  · show exchange (firstTube (z, r * w)) = _
    rw [key, exchange_planeSheet]
    rfl

theorem tubePoint_spec (z w : Circle) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 40) (i : Fin 2) :
    domainFlip i ((1 + r * (w : ℂ).re) * |(z : ℂ).re|, r * |(w : ℂ).im|,
        3 / 4 * (1 + r * (w : ℂ).re) * |(z : ℂ).im|) ∈ sourceDomain ∧
      sourceMap (domainFlip i ((1 + r * (w : ℂ).re) * |(z : ℂ).re|, r * |(w : ℂ).im|,
        3 / 4 * (1 + r * (w : ℂ).re) * |(z : ℂ).im|)) =
        modelFlip i (tentModel (z, w, ⟨r, hr.le, hr'⟩)) := by
  have hre := (Complex.abs_re_le_norm w).trans (Circle.norm_coe w).le
  have him := (Complex.abs_im_le_norm w).trans (Circle.norm_coe w).le
  have hzim := (Complex.abs_im_le_norm z).trans (Circle.norm_coe z).le
  obtain ⟨hre0, hre1⟩ := abs_le.1 hre
  set N := 1 + r * (w : ℂ).re with hNdef
  set p : ℝ × ℝ × ℝ := (N * |(z : ℂ).re|, r * |(w : ℂ).im|, 3 / 4 * N * |(z : ℂ).im|) with hp
  have hN0 : 39 / 40 ≤ N := by nlinarith
  have hN1 : N ≤ 41 / 40 := by nlinarith
  have hb : p ∈ box := ⟨mul_nonneg (by linarith) (abs_nonneg _), mul_nonneg hr.le (abs_nonneg _),
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (abs_nonneg _),
    show 3 / 4 * N * |(z : ℂ).im| ≤ 1 by nlinarith [abs_nonneg (z : ℂ).im]⟩
  have hsize : ellipseSize p.1 p.2.2 = N := by
    show ellipseSize (N * |(z : ℂ).re|) (3 / 4 * N * |(z : ℂ).im|) = N
    rw [ellipseSize, show (N * |(z : ℂ).re|) ^ 2 + (4 * (3 / 4 * N * |(z : ℂ).im|) / 3) ^ 2 =
      N ^ 2 * ((z : ℂ).re ^ 2 + (z : ℂ).im ^ 2) by
        rw [← sq_abs (z : ℂ).re, ← sq_abs (z : ℂ).im]; ring,
      re_sq_add_im_sq, mul_one, Real.sqrt_sq (by linarith)]
  obtain ⟨hd1, hd2⟩ := diamondNorm_mem w
  have hsum : |ellipseSize p.1 p.2.2 - 1| + p.2.1 = r * diamondNorm w := by
    rw [hsize, hNdef, add_sub_cancel_left, abs_mul, abs_of_pos hr, diamondNorm]
    show _ + r * |(w : ℂ).im| = _
    ring
  have ht : p ∈ diamondTube :=
    show |ellipseSize p.1 p.2.2 - 1| + p.2.1 ≤ 1 / 20 by rw [hsum]; nlinarith
  have hA : p ∉ firstArc := fun ⟨h1, h2⟩ => by
    rw [h1, h2, sub_self, abs_zero] at hsum
    nlinarith
  have hpos : 0 < (ellipseChartFun p).1 := ellipseChartFun_pos (u := p.1) (v := p.2.1)
    (φ := p.2.2) hb (by show r * |(w : ℂ).im| ≤ 1 / 10; nlinarith)
    (by rw [hsize]; exact ⟨by linarith, by linarith⟩)
  have hneg : (ellipseChartFun (boxExchange p)).1 < 0 := by
    rw [ellipseChartFun_boxExchange]
    show -(ellipseChartFun p).1 < 0
    linarith
  have hA' := (firstMap_eq_ellipseChartFun (boxExchange_mem hb) hneg.le).1
  have hmap : firstMap p = tentModel (z, w, ⟨r, hr.le, hr'⟩) := by
    rw [firstMap, if_pos ht, collapse, hsum, hsize]
    show tentPoint _ _ (3 / 4 * N * |(z : ℂ).im| / (3 / 4 * N)) = _
    rw [mul_div_cancel_left₀ _ (by linarith : 3 / 4 * N ≠ 0)]
    show _ = tentPoint (20 * r * diamondNorm w) (acrossAngle w) |(z : ℂ).im|
    congr 1
    · ring
    · rw [hNdef, add_sub_cancel_left, mul_div_mul_left _ _ hr.ne', acrossAngle]
  fin_cases i
  · refine ⟨⟨hb, fun h => h.elim hA hA'⟩, ?_⟩
    show sourceMap p = _
    rw [sourceMap, if_pos hpos.le, hmap]
    rfl
  · refine ⟨⟨boxExchange_mem hb, fun h => h.elim hA' fun h => hA ?_⟩, ?_⟩
    · show p ∈ firstArc
      rw [← boxExchange_boxExchange p]
      exact h
    · show sourceMap (boxExchange p) = _
      rw [sourceMap, if_neg hneg.not_ge, boxExchange_boxExchange, hmap]
      rfl

/-- The point of the product over a place in a tube, on given signs. -/
def solidSheet (i : Fin 2) (σ : Fin 3 → Bool) (x : Circle × Circle × Radii) : Product :=
  productSheet (signFlip i σ)
    ⟨targetInv (modelFlip i (tentModel x)), targetInv_mem (modelFlip_mem i (tentModel_mem x))⟩

/-- The place on the first core over the middle of a direction. -/
def coreHeight (w : Circle) : ℝ := (1 - acrossAngle w) / 2

theorem coreHeight_mem (w : Circle) : coreHeight w ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := abs_le.1 (abs_acrossAngle_le w)
  exact ⟨by rw [coreHeight]; linarith, by rw [coreHeight]; linarith⟩

theorem solidSheet_zero (i : Fin 2) (σ : Fin 3 → Bool) {x : Circle × Circle × Radii}
    (hx : (x.2.2 : ℝ) = 0) :
    solidSheet i σ x = core i (arcPoint (σ 1) (coreHeight x.2.1)) := by
  obtain ⟨z, w, r⟩ := x
  simp only at hx
  have hb := coreHeight_mem w
  set b := coreHeight w with hbdef
  have hX : |bandAcross (43 / 120 - b / 20)| ≤ 1 / 2 := by
    rw [bandAcross, abs_le]; constructor <;> linarith [hb.1, hb.2]
  have hm : tentModel (z, w, r) = (43 / 120 - b / 20, lowerLevel (43 / 120 - b / 20), 0) := by
    rw [lowerLevel_eq_half hX, tentModel, tentPoint]
    have e : 1 / 3 + acrossAngle w * (1 + 20 * (r : ℝ) * diamondNorm w) / 40 =
        43 / 120 - b / 20 := by rw [hx, hbdef, coreHeight]; ring
    simp only [e]
    rw [hx]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only <;> ring
  have hk : ∀ (i : Fin 2), modelFlip i (tentModel (z, w, r)) =
      targetMap (domainFlip i (1, b, 0)) := by
    intro i
    fin_cases i
    · show tentModel (z, w, r) = targetMap (1, b, 0)
      rw [targetMap_firstEdge hb, hm]
    · show halfExchange (tentModel (z, w, r)) = targetMap (b, 1, 1 - 0)
      rw [sub_zero, targetMap_secondEdge hb, hm]
      obtain ⟨eL, -, -⟩ := levels_neg (b / 20 - 43 / 120)
      rw [show -(b / 20 - 43 / 120) = 43 / 120 - b / 20 by ring] at eL
      show (-(43 / 120 - b / 20), 1 - lowerLevel (43 / 120 - b / 20), (0 : ℝ)) = _
      refine Prod.ext (by simp) (Prod.ext ?_ rfl)
      show 1 - lowerLevel (43 / 120 - b / 20) = upperLevel (b / 20 - 43 / 120)
      linarith
  have hsq : ((1 : ℝ), b, (0 : ℝ)) ∈ squareBox :=
    ⟨⟨zero_le_one, le_rfl⟩, hb, lt_max_of_lt_left one_pos, ⟨le_rfl, zero_le_one⟩⟩
  have hcore : productSheet σ ⟨(1, b, 0), hsq⟩ = core 0 (arcPoint (σ 1) b) := by
    refine Prod.ext (Subtype.ext (Prod.ext ?_ rfl)) ?_
    · show arcPoint (σ 0) 1 = Circle.exp Real.pi
      cases σ 0 <;> simp [arcPoint, signed, inv_exp_pi]
    · show arcPoint (σ 2) 0 = 1
      cases σ 2 <;> simp [arcPoint, signed]
  fin_cases i
  · refine Eq.trans ?_ hcore
    show productSheet σ _ = productSheet σ _
    congr 1
    refine Subtype.ext ?_
    show targetInv (modelFlip 0 (tentModel (z, w, r))) = _
    rw [hk 0]
    exact targetInv_targetMap hsq
  · refine Eq.trans ?_ (congrArg exchangeProduct hcore)
    rw [exchangeProduct_productSheet]
    show productSheet (σ ∘ exchangeWall) _ = productSheet (σ ∘ exchangeWall) _
    congr 1
    refine Subtype.ext ?_
    show targetInv (modelFlip 1 (tentModel (z, w, r))) = boxExchange (1, b, 0)
    rw [hk 1]
    exact targetInv_targetMap (squareBox_exchange_mem hsq)

theorem exteriorHomeomorph_tube {σ : Fin 3 → Bool} {z w : Circle} {r : ℝ} (hr : 0 < r)
    (hr' : r ≤ 1 / 40) (h0 : if σ 0 then (z : ℂ).re ≤ 0 else 0 ≤ (z : ℂ).re)
    (h1 : if σ 1 then (w : ℂ).im ≤ 0 else 0 ≤ (w : ℂ).im)
    (h2 : if σ 2 then (z : ℂ).im ≤ 0 else 0 ≤ (z : ℂ).im) (i : Fin 2) :
    ∃ h : tube i (z, r * w) ∈ curvesᶜ,
      (exteriorHomeomorph ⟨_, h⟩ : Product) = solidSheet i σ (z, w, ⟨r, hr.le, hr'⟩) := by
  have e := tube_eq_planeSheet (r := r) h0 h1 h2 i
  obtain ⟨hk, hmap⟩ := tubePoint_spec z w hr hr' i
  set K : sourceDomain := ⟨_, hk⟩
  have hmem : tube i (z, r * w) ∈ curvesᶜ := e ▸ (planeFolding.sheet (signFlip i σ) K).2
  refine ⟨hmem, ?_⟩
  rw [show (⟨tube i (z, r * w), hmem⟩ : ↥curvesᶜ) = planeFolding.sheet (signFlip i σ) K from
    Subtype.ext e, exteriorHomeomorph_sheet]
  show productSheet _ _ = productSheet _ _
  congr 1
  refine Subtype.ext ?_
  show targetInv (sourceMap K) = _
  rw [hmap]

/-- The point of the product over a place in a tube. -/
def solidModel (i : Fin 2) (x : Circle × Circle × Radii) : Product :=
  solidSheet i (Classical.choose (exists_signs (x.1 : ℂ).re (x.2.1 : ℂ).im (x.1 : ℂ).im)) x

theorem solidModel_eq {σ : Fin 3 → Bool} {x : Circle × Circle × Radii}
    (h0 : if σ 0 then (x.1 : ℂ).re ≤ 0 else 0 ≤ (x.1 : ℂ).re)
    (h1 : if σ 1 then (x.2.1 : ℂ).im ≤ 0 else 0 ≤ (x.2.1 : ℂ).im)
    (h2 : if σ 2 then (x.1 : ℂ).im ≤ 0 else 0 ≤ (x.1 : ℂ).im) (i : Fin 2) :
    solidModel i x = solidSheet i σ x := by
  obtain ⟨c0, c1, c2⟩ :=
    Classical.choose_spec (exists_signs (x.1 : ℂ).re (x.2.1 : ℂ).im (x.1 : ℂ).im)
  rw [solidModel]
  set τ := Classical.choose (exists_signs (x.1 : ℂ).re (x.2.1 : ℂ).im (x.1 : ℂ).im)
  rcases x.2.2.2.1.eq_or_lt with h | h
  · rw [solidSheet_zero i τ h.symm, solidSheet_zero i σ h.symm]
    congr 1
    rw [arcPoint_eq_iff (coreHeight_mem _)]
    by_cases hb : τ 1 = σ 1
    · exact Or.inl hb
    have hi : (x.2.1 : ℂ).im = 0 := by
      cases hτ1 : τ 1 <;> cases hσ1 : σ 1 <;> simp [hτ1, hσ1] at hb c1 h1 <;> linarith
    have hd : diamondNorm x.2.1 = |(x.2.1 : ℂ).re| := by rw [diamondNorm, hi]; simp
    have hne : (x.2.1 : ℂ).re ≠ 0 := fun h0 => by
      have := (diamondNorm_mem x.2.1).1
      rw [hd, h0] at this; norm_num at this
    refine Or.inr ?_
    rw [coreHeight, acrossAngle, hd]
    rcases abs_choice (x.2.1 : ℂ).re with e | e <;> rw [e]
    · left; rw [div_self hne]; ring
    · right; rw [div_neg, div_self hne]; ring
  · obtain ⟨_, e1⟩ := exteriorHomeomorph_tube (r := x.2.2) h x.2.2.2.2 c0 c1 c2 i
    obtain ⟨_, e2⟩ := exteriorHomeomorph_tube (r := x.2.2) h x.2.2.2.2 h0 h1 h2 i
    exact e1.symm.trans e2

theorem continuous_tentModel : Continuous tentModel := by
  have hd : Continuous diamondNorm := by unfold diamondNorm; fun_prop
  have hω : Continuous acrossAngle := by
    refine Continuous.div (by fun_prop) hd fun w => ?_
    linarith [(diamondNorm_mem w).1]
  have hT : Continuous fun x : ℝ × ℝ × ℝ => tentPoint x.1 x.2.1 x.2.2 := by
    unfold tentPoint bandHeight; fun_prop
  exact hT.comp (((continuous_const.mul (continuous_subtype_val.comp
    (continuous_snd.comp continuous_snd))).mul
      (hd.comp (continuous_fst.comp continuous_snd))).prodMk
      ((hω.comp (continuous_fst.comp continuous_snd)).prodMk (by fun_prop)))

theorem continuous_solidSheet (i : Fin 2) (σ : Fin 3 → Bool) : Continuous (solidSheet i σ) := by
  have hflip : Continuous (modelFlip i) := by
    fin_cases i
    · exact continuous_id
    · exact continuous_halfExchange
  have h : Continuous fun x => targetInv (modelFlip i (tentModel x)) :=
    continuousOn_targetInv.comp_continuous (hflip.comp continuous_tentModel)
      fun x => modelFlip_mem i (tentModel_mem x)
  exact (((continuous_arcPoint _).comp (continuous_fst.comp h)).prodMk
    ((continuous_arcPoint _).comp
      ((continuous_fst.comp continuous_snd).comp h))).subtype_mk _ |>.prodMk
      ((continuous_arcPoint _).comp ((continuous_snd.comp continuous_snd).comp h))

theorem continuous_solidModel (i : Fin 2) : Continuous (solidModel i) := by
  set C : (Fin 3 → Bool) → Set (Circle × Circle × Radii) := fun σ =>
    {x | (if σ 0 then (x.1 : ℂ).re ≤ 0 else 0 ≤ (x.1 : ℂ).re) ∧
      (if σ 1 then (x.2.1 : ℂ).im ≤ 0 else 0 ≤ (x.2.1 : ℂ).im) ∧
        (if σ 2 then (x.1 : ℂ).im ≤ 0 else 0 ≤ (x.1 : ℂ).im)}
  have hsign : ∀ (b : Bool) (f : Circle × Circle × Radii → ℝ), Continuous f →
      IsClosed {x | if b then f x ≤ 0 else 0 ≤ f x} := fun b f hf => by
    cases b
    · exact isClosed_le continuous_const hf
    · exact isClosed_le hf continuous_const
  refine (locallyFinite_of_finite C).continuous (eq_univ_of_forall fun x => mem_iUnion.2
    (exists_signs _ _ _)) (fun σ => ?_) fun σ => ?_
  · exact (hsign _ _ (by fun_prop)).inter
      ((hsign _ _ (by fun_prop)).inter (hsign _ _ (by fun_prop)))
  · exact (continuous_solidSheet i σ).continuousOn.congr fun x hx =>
      solidModel_eq hx.1 hx.2.1 hx.2.2 i

/-- The new solid tori. -/
def solid (i : Fin 2) (p : Circle × ℂ) : Product :=
  if h : ‖p.2‖ ≤ 1 / 40 then
    solidModel i (Circle.exp p.2.arg, p.1, ⟨‖p.2‖, norm_nonneg _, h⟩)
  else core i 1

theorem solid_polar (i : Fin 2) (z w : Circle) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (1 / 40)) :
    solid i (w, r * z) = solidModel i (z, w, ⟨r, hr⟩) := by
  have hn : ‖(r : ℂ) * z‖ = r := by
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.1]
  rw [solid, dif_pos (show ‖((r : ℂ) * z)‖ ≤ 1 / 40 by rw [hn]; exact hr.2)]
  rcases hr.1.eq_or_lt with h | h
  · obtain ⟨σ, h0, h1, h2⟩ := exists_signs (z : ℂ).re (w : ℂ).im (z : ℂ).im
    obtain ⟨τ, k0, k1, k2⟩ := exists_signs (Circle.exp ((r : ℂ) * z).arg : ℂ).re (w : ℂ).im
      (Circle.exp ((r : ℂ) * z).arg : ℂ).im
    rw [solidModel_eq (σ := τ) k0 k1 k2 i, solidModel_eq (σ := σ) h0 h1 h2 i,
      solidSheet_zero i τ (show ‖(r : ℂ) * z‖ = 0 by rw [hn, h]), solidSheet_zero i σ h.symm]
    congr 1
    have := solidModel_eq (x := (z, w, ⟨r, hr⟩)) (σ := ![σ 0, τ 1, σ 2]) h0 k1 h2 i
    rw [solidModel_eq (σ := σ) h0 h1 h2 i, solidSheet_zero i _ h.symm,
      solidSheet_zero i _ h.symm] at this
    have hinj : Function.Injective (core i) := by
      fin_cases i
      · exact fun a b e => congrArg (fun q : Product => (q.1 : Circle × Circle).2) e
      · exact fun a b e => congrArg (fun q : Product => (q.1 : Circle × Circle).1) e
    exact (hinj this).symm
  · congr 2
    · show Circle.exp ((r : ℂ) * z).arg = z
      rw [Complex.arg_real_mul _ h]
      exact Circle.exp_arg z
    · exact congrArg _ (Subtype.ext hn)

/-- The polar coordinates on a closed solid torus. -/
def polarMap (x : Circle × Circle × Radii) :
    ↥((univ : Set Circle) ×ˢ closedBall (0 : ℂ) (1 / 40)) :=
  ⟨(x.2.1, (x.2.2 : ℝ) * (x.1 : ℂ)), mem_univ _, by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg x.2.2.2.1]
    exact x.2.2.2.2⟩

theorem surjective_polarMap : Function.Surjective polarMap := by
  rintro ⟨⟨w, y⟩, -, hy⟩
  refine ⟨(Circle.exp y.arg, w, ⟨‖y‖, norm_nonneg _, by simpa using hy⟩), Subtype.ext ?_⟩
  refine Prod.ext rfl ?_
  show (‖y‖ : ℂ) * (Circle.exp y.arg : ℂ) = y
  rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

theorem continuousOn_solid (i : Fin 2) :
    ContinuousOn (solid i) (univ ×ˢ closedBall 0 (1 / 40)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous polarMap := by unfold polarMap; fun_prop
  have hq : IsQuotientMap polarMap := hc.isClosedMap.isQuotientMap hc surjective_polarMap
  rw [hq.continuous_iff]
  refine (continuous_solidModel i).congr fun x => ?_
  exact (solid_polar i x.1 x.2.1 x.2.2.2).symm

theorem injective_coreAngle {w w' : Circle} {b b' : Bool}
    (hb : if b then (w : ℂ).im ≤ 0 else 0 ≤ (w : ℂ).im)
    (hb' : if b' then (w' : ℂ).im ≤ 0 else 0 ≤ (w' : ℂ).im)
    (h : arcPoint b (coreHeight w) = arcPoint b' (coreHeight w')) : w = w' := by
  have he : coreHeight w = coreHeight w' := by
    have := congrArg halfAngle h
    rwa [halfAngle_arcPoint _ (coreHeight_mem w), halfAngle_arcPoint _ (coreHeight_mem w')] at this
  have hω : acrossAngle w = acrossAngle w' := by
    rw [coreHeight, coreHeight] at he; linarith
  have e : ∀ u : Circle, (u : ℂ).re = acrossAngle u * diamondNorm u ∧
      |(u : ℂ).im| = (1 - |acrossAngle u|) * diamondNorm u := fun u => by
    have hd : 0 < diamondNorm u := by linarith [(diamondNorm_mem u).1]
    refine ⟨by rw [acrossAngle, div_mul_cancel₀ _ hd.ne'], ?_⟩
    rw [acrossAngle, abs_div, abs_of_pos hd, sub_mul, one_mul, div_mul_cancel₀ _ hd.ne',
      diamondNorm, add_sub_cancel_left]
  have hsq : ∀ u : Circle,
      diamondNorm u ^ 2 * (acrossAngle u ^ 2 + (1 - |acrossAngle u|) ^ 2) = 1 := fun u => by
    linear_combination re_sq_add_im_sq u + (sq_abs (u : ℂ).im) -
      ((u : ℂ).re + acrossAngle u * diamondNorm u) * (e u).1 -
      (|(u : ℂ).im| + (1 - |acrossAngle u|) * diamondNorm u) * (e u).2
  have hd : diamondNorm w = diamondNorm w' := by
    refine (sq_eq_sq₀ (by linarith [(diamondNorm_mem w).1])
      (by linarith [(diamondNorm_mem w').1])).1 ?_
    have h1 := hsq w
    have h2 := hsq w'
    rw [hω] at h1
    have hne : acrossAngle w' ^ 2 + (1 - |acrossAngle w'|) ^ 2 ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at h2; norm_num at h2
    exact mul_right_cancel₀ hne (h1.trans h2.symm)
  have him : |(w : ℂ).im| = |(w' : ℂ).im| := by rw [(e w).2, (e w').2, hω, hd]
  refine Circle.ext (Complex.ext (by rw [(e w).1, (e w').1, hω, hd]) ?_)
  rcases (arcPoint_eq_iff (coreHeight_mem w)).1 (he.symm ▸ h) with hbb | hbb
  · subst hbb
    rw [← signed_abs hb, ← signed_abs hb', him]
  · have hzero : |(w : ℂ).im| = 0 := by
      rw [(e w).2]
      rcases hbb with h0 | h0 <;> rw [coreHeight] at h0
      · rw [show acrossAngle w = 1 by linarith]; simp
      · rw [show acrossAngle w = -1 by linarith]; simp
    rw [abs_eq_zero.1 hzero, abs_eq_zero.1 (him.symm.trans hzero)]

theorem surjective_coreAngle (ζ : Circle) : ∃ (w : Circle) (b : Bool),
    (if b then (w : ℂ).im ≤ 0 else 0 ≤ (w : ℂ).im) ∧ arcPoint b (coreHeight w) = ζ := by
  obtain ⟨σ, -, -, h2⟩ := exists_signs 0 0 (ζ : ℂ).im
  set ω := 1 - 2 * halfAngle ζ with hω
  obtain ⟨a0, a1⟩ := halfAngle_mem ζ
  have hω1 : |ω| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  set c : ℂ := ⟨ω, signed (σ 2) (1 - |ω|)⟩ with hc
  have hne : c ≠ 0 := fun h0 => by
    have h3 := congrArg Complex.re h0
    have h4 := congrArg Complex.im h0
    simp only [hc, Complex.zero_re] at h3
    simp only [hc, Complex.zero_im, h3, abs_zero, sub_zero] at h4
    cases hb : σ 2 <;> simp [signed, hb] at h4
  have hn : 0 < ‖c‖ := norm_pos_iff.2 hne
  refine ⟨⟨(‖c‖⁻¹ : ℝ) * c, mem_sphere_zero_iff_norm.2 (by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne'])⟩,
    σ 2, ?_, ?_⟩
  · show if σ 2 then ((‖c‖⁻¹ : ℝ) * c).im ≤ 0 else 0 ≤ ((‖c‖⁻¹ : ℝ) * c).im
    rw [Complex.im_ofReal_mul]
    have := mul_nonneg (inv_nonneg.2 hn.le) (sub_nonneg.2 hω1)
    cases hb : σ 2 <;> simp [hc, signed, hb] at this ⊢ <;> linarith
  · conv_rhs => rw [← arcPoint_halfAngle h2]
    congr 1
    show (1 - ((‖c‖⁻¹ : ℝ) * c).re / (|((‖c‖⁻¹ : ℝ) * c).re| + |((‖c‖⁻¹ : ℝ) * c).im|)) / 2 = _
    rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_mul,
      abs_of_pos (inv_pos.2 hn), ← mul_add, mul_div_mul_left _ _ (inv_ne_zero hn.ne'), hc]
    simp only [abs_signed, abs_of_nonneg (sub_nonneg.2 hω1)]
    rw [add_sub_cancel, div_one, hω]
    ring

theorem solid_zero (i : Fin 2) {w : Circle} {b : Bool}
    (hb : if b then (w : ℂ).im ≤ 0 else 0 ≤ (w : ℂ).im) :
    solid i (w, 0) = core i (arcPoint b (coreHeight w)) := by
  obtain ⟨σ, h0, -, h2⟩ := exists_signs ((1 : Circle) : ℂ).re 0 ((1 : Circle) : ℂ).im
  have h := solid_polar i 1 w (r := 0) ⟨le_rfl, by norm_num⟩
  rw [Complex.ofReal_zero, zero_mul] at h
  rw [h, solidModel_eq (x := (1, w, ⟨0, le_rfl, by norm_num⟩)) (σ := ![σ 0, b, σ 2]) h0 hb h2 i,
    solidSheet_zero i _ rfl]
  rfl

theorem solid_ne_core {i : Fin 2} {p : Circle × ℂ} (hp : ‖p.2‖ ≤ 1 / 40) (hne : p.2 ≠ 0) :
    ∃ (h : tube i (Circle.exp p.2.arg, ‖p.2‖ * p.1) ∈ curvesᶜ),
      (exteriorHomeomorph ⟨_, h⟩ : Product) = solid i p := by
  obtain ⟨σ, h0, h1, h2⟩ := exists_signs (Circle.exp p.2.arg : ℂ).re (p.1 : ℂ).im
    (Circle.exp p.2.arg : ℂ).im
  obtain ⟨h, e⟩ := exteriorHomeomorph_tube (norm_pos_iff.2 hne) hp h0 h1 h2 i
  refine ⟨h, e.trans ?_⟩
  rw [solid, dif_pos hp, solidModel_eq (σ := σ) h0 h1 h2 i]

theorem injOn_solid (i : Fin 2) : InjOn (solid i) (univ ×ˢ closedBall 0 (1 / 40)) := by
  rintro ⟨w, y⟩ ⟨-, hy⟩ ⟨w', y'⟩ ⟨-, hy'⟩ h
  rw [mem_closedBall_zero_iff] at hy hy'
  have hinj : Function.Injective (core i) := by
    fin_cases i
    · exact fun a b e => congrArg (fun q : Product => (q.1 : Circle × Circle).2) e
    · exact fun a b e => congrArg (fun q : Product => (q.1 : Circle × Circle).1) e
  have hmix : ∀ (w : Circle) (p : Circle × ℂ), ‖p.2‖ ≤ 1 / 40 → p.2 ≠ 0 →
      solid i (w, 0) ≠ solid i p := fun w p hp hne he => by
    obtain ⟨h', e⟩ := solid_ne_core (i := i) hp hne
    obtain ⟨σ, -, h1, -⟩ := exists_signs 0 (w : ℂ).im 0
    rw [solid_zero i h1, ← e] at he
    exact (exteriorHomeomorph ⟨_, h'⟩).2 (mem_iUnion.2 ⟨i, _, he⟩)
  by_cases h0 : y = 0 <;> by_cases h0' : y' = 0
  · subst h0; subst h0'
    obtain ⟨σ, -, h1, -⟩ := exists_signs 0 (w : ℂ).im 0
    obtain ⟨τ, -, h1', -⟩ := exists_signs 0 (w' : ℂ).im 0
    rw [solid_zero i h1, solid_zero i h1'] at h
    rw [injective_coreAngle h1 h1' (hinj h)]
  · subst h0; exact absurd h (hmix w (w', y') hy' h0')
  · subst h0'; exact absurd h.symm (hmix w' (w, y) hy h0)
  · obtain ⟨m, e⟩ := solid_ne_core (i := i) (p := (w, y)) hy h0
    obtain ⟨m', e'⟩ := solid_ne_core (i := i) (p := (w', y')) hy' h0'
    rw [← e, ← e'] at h
    have ht := congrArg Subtype.val (exteriorHomeomorph.injective (Subtype.ext h))
    simp only at ht
    obtain ⟨hz, hw⟩ := Prod.mk.inj ((injOn_tube i).mono
      (prod_mono subset_rfl (closedBall_subset_ball (by norm_num : (1 / 40 : ℝ) < 1 / 5)))
      ⟨mem_univ _, by simpa [Circle.norm_coe] using hy⟩
      ⟨mem_univ _, by simpa [Circle.norm_coe] using hy'⟩ ht)
    have hn : ‖y‖ = ‖y'‖ := by
      have := congrArg norm hw
      simpa [Circle.norm_coe] using this
    have hww : (w : ℂ) = w' := by
      rw [hn] at hw
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0')) hw
    refine Prod.ext (Circle.ext hww) ?_
    rw [← Complex.norm_mul_exp_arg_mul_I y, ← Complex.norm_mul_exp_arg_mul_I y', hn,
      ← Circle.coe_exp, ← Circle.coe_exp, hz]

/-- The filling of the handle: surgery with framing zero on the two ellipses in the product of
the plane with the circle gives the product of the punctured torus with the circle. -/
def filling : Filling where
  radius := 1 / 40
  solid := solid
  exterior := exteriorHomeomorph
  radius_pos := by norm_num
  injOn_tube i := (injOn_tube i).mono <|
    prod_mono subset_rfl (closedBall_subset_ball (by norm_num))
  continuousOn_solid := continuousOn_solid
  injOn_solid := injOn_solid
  range_core i := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨w, rfl⟩
      obtain ⟨σ, -, h1, -⟩ := exists_signs 0 (w : ℂ).im 0
      exact ⟨_, (solid_zero i h1).symm⟩
    · rintro _ ⟨ζ, rfl⟩
      obtain ⟨w, b, hb, rfl⟩ := surjective_coreAngle ζ
      exact ⟨w, solid_zero i hb⟩
  gluing i z w r hr hr' := by
    obtain ⟨σ, h0, h1, h2⟩ := exists_signs (z : ℂ).re (w : ℂ).im (z : ℂ).im
    obtain ⟨h, e⟩ := exteriorHomeomorph_tube hr hr' h0 h1 h2 i
    exact ⟨h, e.trans (by rw [solid_polar i z w ⟨hr.le, hr'⟩, solidModel_eq h0 h1 h2 i])⟩
  eq_endCoord := ⟨1 / 100, by norm_num, fun _ hp ζ hs => exteriorHomeomorph_endCoord hp hs ζ⟩

end Canon.SeifertHandle

end
