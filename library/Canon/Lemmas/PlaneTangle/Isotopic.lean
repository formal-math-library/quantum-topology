/-
Isotopic plane tangles draw the same words.
-/
import Canon.Lemmas.PlaneTangle.Diffeo
import Canon.Lemmas.PlaneTangle.Turns
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Regions

/-!
# Isotopic plane tangles draw the same words

A diffeomorphism of the plane carries a framed tangle to an isotopic one, with the sides to which
the normal vectors point.  The regions of the two tangles, coloured alternately, correspond.  So do
the directions of the strands in the two words, since these are known from the colours beside the
strands.

## Main results

* `PlaneTangle.inner_nor`: the normal vectors at regular points.
* `PlaneTangle.Draws.eventually_isShadedAt_iff`: the colour on the side of the normal vector.
* `PlaneTangle.Draws.same_of_isIsotopic`: isotopic framed tangles draw the same words.
-/

open Set Filter Topology ShadedPlanar FurtherTheorems FurtherTheorems.FramedCurves Autonomous.WordCat
  FurtherNotions.PlanarIsotopy
open scoped RealInnerProductSpace

noncomputable section

namespace PlaneTangle

variable {a b : List Bool} {ω χ : List (Slab strandSig)} {M N : FramedCurves 0 a b} {q : ℂ}
  {g : ℝ → ℝ}

open scoped ContDiff in
/-- The normal vector at a regular point. -/
theorem inner_nor (hq : q ∈ pic M) (hg : ContDiff ℝ ∞ g)
    (hS : ∀ᶠ w in 𝓝 q, w ∈ pic M ↔ w.re = g w.im) (v : ℂ) :
    ⟪nor M q, v⟫ = (nor M q).re * (v.re - deriv g q.im * v.im) := by
  have hd : HasFDerivAt (fun z : ℂ => z.re - g z.im)
      (Complex.reCLM - deriv g q.im • Complex.imCLM) q := by
    have h1 := (hg.differentiable (by simp) q.im).hasDerivAt.comp_hasFDerivAt q
      Complex.imCLM.hasFDerivAt
    exact Complex.reCLM.hasFDerivAt.sub h1
  have h1 := inner_nor_eq_zero (G := fun z => z.re - g z.im) hq
    (Complex.reCLM.contDiff.sub (hg.comp Complex.imCLM.contDiff))
    (hS.mono fun w hw => hw.trans sub_eq_zero.symm) (fun h0 => by
      have h2 := DFunLike.congr_fun (hd.fderiv.symm.trans h0) 1
      simp at h2) (v := ⟨deriv g q.im, 1⟩) (by rw [hd.fderiv]; simp)
  simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im] at h1 ⊢
  linear_combination v.im * h1

open scoped ContDiff in
/-- The shading beside a strand. -/
theorem eventually_isShadedAt_iff {X : Empty → Colour} {v : Empty → ℂ} {s t r : ℝ} {A B : Set ℝ}
    {w : List (Slice Empty)} {S : Set ℂ} (hD : IsDrawing X v s t r A w B S) (hq : q ∈ S)
    (hreg : ∀ a ∈ FurtherNotions.PlanarIsotopy.row S q.im, IsRegularAt S ⟨a, q.im⟩)
    (hg : ContDiff ℝ ∞ g) (hS : ∀ᶠ w in 𝓝 q, w ∈ S ↔ w.re = g w.im) : ∀ᶠ z in 𝓝 q, z.re ≠ g z.im →
      (IsShadedAt false S z ↔ ((leftCount S q).bodd ^^ decide (g z.im < z.re)) = true) := by
  have hx : HasLegs S q (𝓝 q.im) 1 fun _ => g := by
    refine ⟨fun j _ => ?_, fun i j hi hj => by omega, ?_⟩
    · rw [hS.self_of_nhds.1 hq]
      exact hg.continuous.tendsto _
    · filter_upwards [(tendsto_mk q le_rfl).eventually hS] with p hp
      rw [hp]
      exact ⟨fun h => ⟨0, one_pos, h⟩, fun ⟨_, _, h⟩ => h⟩
  have ht : Tendsto (fun z : ℂ => (z.re, z.im)) (𝓝 q) (𝓝 q.re ×ˢ 𝓝 q.im) :=
    (Complex.continuous_re.tendsto q).prodMk (Complex.continuous_im.tendsto q)
  have hcount : ∀ᶠ z in 𝓝 q, leftCount S z = leftCount S q + {j | j < 1 ∧ g z.im < z.re}.ncard :=
    ht.eventually (eventually_leftCount_event hD.isClosed hD.abs_re_lt le_rfl (hD.finite_level _) hx
      (fun a ha _ => hreg a ha) hq)
  filter_upwards [eventually_eventually_nhds.2 hcount] with z h1 h2
  have h3 : ∀ᶠ z' in 𝓝 z, (g z'.im < z'.re ↔ g z.im < z.re) := by
    have h4 : Continuous fun z : ℂ => g z.im := hg.continuous.comp Complex.continuous_im
    rcases lt_or_gt_of_ne h2 with h | h
    · filter_upwards [Complex.continuous_re.continuousAt.eventually_lt h4.continuousAt h] with z' h'
      exact iff_of_false h'.not_gt h.not_gt
    · filter_upwards [h4.continuousAt.eventually_lt Complex.continuous_re.continuousAt h] with z' h'
      exact iff_of_true h' h
  have h4 : Tendsto (fun y => (⟨z.re, y⟩ : ℂ)) (𝓝[>] z.im) (𝓝 z) :=
    (tendsto_mk z nhdsWithin_le_nhds).comp (tendsto_const_nhds.prodMk tendsto_id)
  have h5 : ∀ᶠ y in 𝓝[>] z.im, shade false (leftCount S ⟨z.re, y⟩) =
      ((leftCount S q).bodd ^^ decide (g z.im < z.re)) := by
    filter_upwards [h4.eventually (h1.and h3)] with y h
    rw [h.1, shade, h.2]
    by_cases h' : g z.im < z.re
    · simp [h']
    · simp [h']
  exact (eventually_congr (h5.mono fun y h => by rw [h])).trans eventually_const

/-- **The shading on the side of the normal vector** of a framed tangle that draws a word. -/
theorem Draws.eventually_isShadedAt_iff (hM : Draws M ω) (hq : q ∈ pic M)
    (hy : q.im ∉ turns (pic M)) {c : ℝ → ℂ} {v : ℂ} (hc : HasDerivAt c v 0) (hc0 : c 0 = q)
    (hv : 0 < ⟪nor M q, v⟫) : ∀ᶠ t in 𝓝[>] 0, c t ∉ pic M ∧ (IsShadedAt false (pic M) (c t) ↔
      side a ω (turns (pic M) ∩ Iio q.im).ncard (leftCount (pic M) q) = true) := by
  have hreg : ∀ x ∈ FurtherNotions.PlanarIsotopy.row (pic M) q.im, IsRegularAt (pic M) ⟨x, q.im⟩ :=
    fun x hx => isRegularAt_of_notMem_turns (z := ⟨x, q.im⟩) hx hy
  obtain ⟨g, hg, hS⟩ := hreg q.re hq
  obtain ⟨X, v', A, B, hD⟩ := hM.isDrawing
  have hct : Tendsto c (𝓝[>] 0) (𝓝 q) := hc0 ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  -- the curve leaves the strand on the side of the normal vector
  have h1 : ∀ᶠ t in 𝓝[>] 0, (c t).re ≠ g (c t).im ∧ (g (c t).im < (c t).re ↔ 0 < (nor M q).re) := by
    have h2 : HasDerivAt (fun t => (nor M q).re * ((c t).re - g (c t).im)) ⟪nor M q, v⟫ 0 := by
      rw [inner_nor hq hg hS]
      have h3 := (hg.differentiable (by simp) q.im).hasDerivAt
      rw [← hc0] at h3 ⊢
      exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hc).sub (HasDerivAt.comp 0 h3
        (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hc))).const_mul _
    have h3 : (nor M q).re * ((c 0).re - g (c 0).im) = 0 := by
      rw [hc0, hS.self_of_nhds.1 hq, sub_self, mul_zero]
    filter_upwards [nhdsWithin_le_nhds (eventually_nhdsWithin_sign_eq_of_deriv_pos
      (h2.deriv.trans_gt hv) h3), self_mem_nhdsWithin] with t h4 h5
    rw [sub_zero, sign_pos (mem_Ioi.1 h5), sign_eq_one_iff] at h4
    refine ⟨fun h => ?_, ?_⟩
    · rw [h, sub_self, mul_zero] at h4
      exact lt_irrefl _ h4
    · rw [← sub_pos]
      exact ⟨fun h => pos_of_mul_pos_left h4 h.le, fun h => pos_of_mul_pos_right h4 h.le⟩
  have h2 : side a ω (turns (pic M) ∩ Iio q.im).ncard (leftCount (pic M) q) =
      ((leftCount (pic M) q).bodd ^^ decide (0 < (nor M q).re)) := by
    rw [side, List.getD_eq_getElem?_getD, hM.direction q hq hy, Bool.xor_comm]
    rfl
  filter_upwards [h1, hct.eventually hS, hct.eventually
    (PlaneTangle.eventually_isShadedAt_iff hD hq hreg hg hS)] with t h3 h4 h5
  refine ⟨fun h => h3.1 (h4.1 h), ?_⟩
  rw [h5 h3.1, h2]
  simp only [h3.2]

/-! ### Drawings without discs -/

section Drawings

variable {X : Empty → Colour} {v v' : Empty → ℂ} {s t r : ℝ} {A A' B B' : Set ℝ}
  {w w' : List (Slice Empty)} {S S' : Set ℂ} {z z' : ℕ → ℂ} {θ : ℂ ≃ₜ ℂ}

/-- A homeomorphism of the plane that keeps the heights far up and moves no point far to the left or
right is increasing on the rows far up. -/
theorem exists_orderIso (h : ∀ z : ℂ, 2 < z.im → (θ z).im = z.im)
    (h' : ∀ z : ℂ, 2 < |z.re| → θ z = z) {y : ℝ} (hy : 2 < y) :
    ∃ κ : ℝ ≃o ℝ, ∀ x, θ ⟨x, y⟩ = ⟨κ x, y⟩ := by
  let κ : ℝ → ℝ := fun x => (θ ⟨x, y⟩).re
  have hκ : ∀ x, θ ⟨x, y⟩ = ⟨κ x, y⟩ := fun x => Complex.ext rfl (h ⟨x, y⟩ hy)
  have hout : ∀ x, 2 < |x| → κ x = x := fun x hx => congrArg Complex.re (h' ⟨x, y⟩ hx)
  have hc : Continuous κ := Complex.continuous_re.comp (θ.continuous.comp
    (Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)))
  have hinj : Function.Injective κ := fun x x' hxx => by
    have h1 := θ.injective ((hκ x).trans (hxx ▸ (hκ x').symm))
    exact congrArg Complex.re h1
  have hmono : StrictMono κ := (hc.strictMono_of_inj hinj).resolve_right fun h1 => by
    have h2 := h1 (show (3 : ℝ) < 4 by norm_num)
    rw [hout 3 (by norm_num), hout 4 (by norm_num)] at h2
    norm_num at h2
  refine ⟨hmono.orderIsoOfSurjective κ (hc.surjective ?_ ?_), hκ⟩
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_gt_atTop 2] with x hx
    exact (hout x (hx.trans_le (le_abs_self x))).symm
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_lt_atBot (-2)] with x hx
    exact (hout x (by linarith [neg_le_abs x])).symm

/-- The number of points on the left is kept. -/
theorem leftCount_image {κ : ℝ ≃o ℝ} {y : ℝ} (h : ∀ x, θ ⟨x, y⟩ = ⟨κ x, y⟩) (x : ℝ) :
    leftCount (θ '' S) ⟨κ x, y⟩ = leftCount S ⟨x, y⟩ := by
  have h1 : FurtherNotions.PlanarIsotopy.row (θ '' S) y ∩ Iio (κ x) =
      κ '' (FurtherNotions.PlanarIsotopy.row S y ∩ Iio x) := by
    ext u
    obtain ⟨u, rfl⟩ := κ.surjective u
    rw [κ.injective.mem_set_image]
    change (⟨κ u, y⟩ : ℂ) ∈ θ '' S ∧ κ u < κ x ↔ _
    rw [← h, θ.injective.mem_set_image, κ.lt_iff_lt]
    rfl
  rw [leftCount_eq, leftCount_eq]
  exact (congrArg ncard h1).trans (ncard_image_of_injective _ κ.injective)

/-- A homeomorphism of the plane that carries one drawing onto another one and is increasing on the
rows far up carries colourings along. -/
theorem carries_of_homeomorph (hD : IsDrawing X v s t r ∅ w B S) (hz : HasEvents X v w S z)
    (hD' : IsDrawing X v' s t r ∅ w' B' S') (hz' : HasEvents X v' w' S' z') (hS : θ '' S = S')
    (hθ : ∀ y > 2, ∃ κ : ℝ ≃o ℝ, ∀ x, θ ⟨x, y⟩ = ⟨κ x, y⟩) :
    Carries X w w' (matchedPlace w w' S S' z z' ∅ θ.toEquiv) := by
  subst hS
  have hmem : ∀ q, θ q ∈ θ '' S ↔ q ∈ S := fun q => θ.injective.mem_set_image
  refine carries_of_equiv hD hz hD' hz' hmem (by simp) (fun q _ => θ.map_nhds_eq q)
    fun {K d e c h} hh => ⟨fun q _ => ?_, nofun, nofun, nofun, ?_⟩
  · filter_upwards [(θ.symm.continuous.tendsto q).eventually
      (hh.eventually_eq (θ.symm q) nofun)] with q' h1 h2
    refine h1 ?_
    rwa [← hmem, ← hmem (θ.symm q), θ.apply_symm_apply, θ.apply_symm_apply]
  · filter_upwards [hh.top, eventually_gt_atTop 2] with y h1 h2 x
    obtain ⟨κ, hκ⟩ := hθ y h2
    obtain ⟨x, rfl⟩ := κ.surjective x
    rw [leftCount_image hκ, ← hκ]
    change h (θ.symm (θ _)) = _
    rw [θ.symm_apply_apply, h1, propext (hmem _)]

/-- No point far to the left is shaded. -/
theorem not_isShadedAt_left (hD : IsDrawing X v s t (1 / 2) A w B S) {x : ℝ} (hx : x ≤ -1 / 2)
    (y : ℝ) : ¬IsShadedAt false S ⟨x, y⟩ := fun h => by
  obtain ⟨y', h1⟩ := h.exists
  have h2 : FurtherNotions.PlanarIsotopy.row S y' ∩ Iio x = ∅ :=
    eq_empty_of_forall_notMem fun u hu => by
      have h3 := (abs_lt.1 (hD.abs_re_lt _ hu.1)).1
      have h4 : u < x := hu.2
      change -(1 / 2) < u at h3
      linarith
  rw [leftCount_eq] at h1
  change shade false (FurtherNotions.PlanarIsotopy.row S y' ∩ Iio x).ncard = true at h1
  rw [h2, ncard_empty] at h1
  exact Bool.false_ne_true h1

end Drawings

/-- The drawing of a framed tangle without lower ends. -/
theorem Draws.exists_isDrawing {M : FramedCurves 0 [] b} (hM : Draws M ω) (X : Empty → Colour)
    (v : Empty → ℂ) : ∃ B, IsDrawing X v 0 1 (1 / 2) ∅ (ω.map slice) B (pic M) := by
  obtain ⟨X', v', A, B, hD⟩ := hM.isDrawing
  obtain rfl := Subsingleton.elim X X'
  obtain rfl := Subsingleton.elim v v'
  obtain rfl : A = ∅ := eq_empty_of_forall_notMem fun x hx => by
    obtain ⟨l, hl, -, h⟩ := (isMovie_still M).bottom 0
    obtain rfl := List.map_eq_nil_iff.1 hl
    have h1 : (⟨x, 0⟩ : ℂ) ∈ pic M := (hD.below ⟨x, 0⟩ le_rfl).2 hx
    obtain ⟨p, hp, -⟩ := (h ⟨x, 0⟩ self_mem_Iic).1.1 h1
    exact absurd hp List.not_mem_nil
  exact ⟨B, hD⟩

/-- **Isotopic framed tangles draw the same words.** -/
theorem Draws.same_of_isIsotopic {M N : FramedCurves 0 [] b} (hM : Draws M ω) (hN : Draws N χ)
    (h : M.IsIsotopic N) : Same [] ω χ b := by
  obtain ⟨θ, hθ, hθS, hhigh, hside, hnor⟩ := exists_diffeo h
  have hmem : ∀ q, θ q ∈ pic N ↔ q ∈ pic M := fun q => by rw [← hθS, θ.injective.mem_set_image]
  have hκ : ∀ y > 2, ∃ κ : ℝ ≃o ℝ, ∀ x, θ ⟨x, y⟩ = ⟨κ x, y⟩ := fun y =>
    exists_orderIso hhigh hside
  have hκ' : ∀ y > 2, ∃ κ : ℝ ≃o ℝ, ∀ x, θ.symm ⟨x, y⟩ = ⟨κ x, y⟩ := fun y hy => by
    obtain ⟨κ, hκ⟩ := hκ y hy
    exact ⟨κ.symm, fun x => by rw [θ.symm_apply_eq, hκ, κ.apply_symm_apply]⟩
  obtain ⟨B, hD⟩ := hM.exists_isDrawing nofun nofun
  obtain ⟨B', hD'⟩ := hN.exists_isDrawing nofun nofun
  obtain ⟨z, hz⟩ := hD.exists_hasEvents
  obtain ⟨z', hz'⟩ := hD'.exists_hasEvents
  have hcar := carries_of_homeomorph hD hz hD' hz' hθS hκ
  have hcar' := carries_of_homeomorph hD' hz' hD hz (by
    rw [← hθS, ← image_comp, θ.symm_comp_self, image_id]) hκ'
  refine same_of_carries (d := nofun) hcar (by
    rw [flip_matchedPlace hmem fun _ => Iff.rfl]
    exact hcar') (reads_iff_map.2 ⟨hM.isPath, rfl⟩) (reads_iff_map.2 ⟨hN.isPath, rfl⟩) ?_
  rintro _ _ ⟨q, ⟨hq, -⟩, h1, h2, rfl, rfl⟩
  have hy : q.im ∉ turns (pic M) := by
    rw [mem_turns_iff hz]
    rintro ⟨k, hk, hkq⟩
    exact h1 k hk hkq
  have hy' : (θ q).im ∉ turns (pic N) := by
    rw [mem_turns_iff hz']
    rintro ⟨k, hk, hkq⟩
    exact h2 k hk hkq
  obtain ⟨r, hr, hrq⟩ := hnor q hq
  -- a curve that leaves the strand on the side of the normal vector
  have hc : HasDerivAt (fun t : ℝ => q + t • nor M q) (nor M q) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (nor M q)).const_add q
  have hc0 : q + (0 : ℝ) • nor M q = q := by rw [zero_smul, add_zero]
  have hθc : HasDerivAt (fun t : ℝ => θ (q + t • nor M q)) (fderiv ℝ θ q (nor M q)) 0 :=
    (hθ q).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc0.symm
  have hpos : 0 < ⟪nor M q, nor M q⟫ := real_inner_self_pos.2 (nor_ne_zero hq)
  obtain ⟨t, ⟨h3, h4⟩, -, h5⟩ := ((hM.eventually_isShadedAt_iff hq hy hc hc0 hpos).and
    (hN.eventually_isShadedAt_iff ((hmem q).2 hq) hy' hθc (congrArg θ hc0)
      (by rw [hrq]; exact mul_pos hr hpos))).exists
  have h6 : θ ⟨-3, 0⟩ = ⟨-3, 0⟩ := hside _ (by norm_num)
  have h7 := hD.isShadedAt_apply_iff hD' (σ := false) nofun nofun hθS nofun (a := ⟨-3, 0⟩)
    (fun h => by
      have := abs_lt.1 (hD.abs_re_lt _ h)
      norm_num at this) (iff_of_false (not_isShadedAt_left hD (by norm_num) 0) (by
        rw [h6]
        exact not_isShadedAt_left hD' (by norm_num) 0)) h3
  rw [Bool.eq_iff_iff, ← ncard_turns hz, ← ncard_turns hz']
  exact h5.symm.trans (h7.symm.trans h4)

end PlaneTangle
