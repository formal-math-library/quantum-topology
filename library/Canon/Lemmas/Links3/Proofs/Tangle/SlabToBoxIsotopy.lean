import Canon.Lemmas.Links3.Proofs.Tangle.SlabIsotopy
import Canon.Lemmas.Tangle.MapImage
import Canon.Lemmas.Tangle.TensorIsotopy

/-!
# Isotopy of tangles in the slab, in boxes given by bounds

`Published3.Links.Slab.toBox` puts a tangle of the slab into a box by an affine map that depends on
a bound of the tangle, and `Published3.Links.Slab.toOriented` compresses the whole slab to one box.
The two tangles in boxes are isotopic. So isotopy in the slab is isotopy of the tangles in the boxes
given by any bounds.

## Main results

* `Published3.Links.Slab.isotopicB_toBox`: the two tangles in boxes are isotopic.
* `Published3.Links.Slab.isIsotopic_iff_toBox`: isotopy in the slab in terms of `toBox`.
-/

noncomputable section

open Set MonotoneInterpolation
open scoped ContDiff

namespace Published3.Links.Slab

/-- An increasing function with values in `(0, w')` agrees, on an interval inside `(0, w)`, with an
increasing diffeomorphism of the line that carries `0` to `0` and `w` to `w'`. -/
theorem exists_isIncrDiffeo_eqOn {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hd : ∀ t, 0 < deriv u t)
    {w w' δ : ℝ} (hr : ∀ t, u t ∈ Ioo 0 w') (hδ : 0 < δ) (hδw : 2 * δ ≤ w) :
    ∃ f : ℝ → ℝ, TangleB.IsIncrDiffeo f ∧ f 0 = 0 ∧ f w = w' ∧
      ∀ t ∈ Icc δ (w - δ), f t = u t := by
  have hm := (strictMono_of_deriv_pos hd).monotone
  have k₀ : 0 < u 0 / δ := div_pos (hr 0).1 hδ
  have k₁ : 0 < (w' - u w) / δ := div_pos (sub_pos.2 (hr w).2) hδ
  have h₀ : ∀ t, HasDerivAt (fun t => u 0 / δ * t) (u 0 / δ) t := fun t => by
    simpa using (hasDerivAt_id t).const_mul (u 0 / δ)
  have h₁ : ∀ t, HasDerivAt (fun t => w' - (w' - u w) / δ * (w - t)) ((w' - u w) / δ) t :=
    fun t => by
      simpa using (((hasDerivAt_id t).const_sub w).const_mul ((w' - u w) / δ)).const_sub w'
  obtain ⟨φ, hφ, hφd, hφl, hφr⟩ := exists_contDiff_deriv_pos_of_le (half_lt_self hδ) isOpen_univ
    isOpen_univ (subset_univ _) (subset_univ _) (f₀ := fun t => u 0 / δ * t) (f₁ := u)
    (by fun_prop) hu.contDiffOn (fun t _ => by rw [(h₀ t).deriv]; exact k₀) (fun t _ => hd t)
    fun t ht => by
      have h1 : u 0 / δ * t ≤ u 0 / δ * δ := mul_le_mul_of_nonneg_left ht.2 k₀.le
      rw [div_mul_cancel₀ _ hδ.ne'] at h1
      exact h1.trans (hm (by linarith [ht.1]))
  obtain ⟨f, hf, hfd, hfl, hfr⟩ := exists_contDiff_deriv_pos_of_le
    (show w - δ < w - δ / 2 by linarith) isOpen_univ
    isOpen_univ (subset_univ _) (subset_univ _) (f₀ := φ)
    (f₁ := fun t => w' - (w' - u w) / δ * (w - t)) hφ.contDiffOn (by fun_prop) (fun t _ => hφd t)
    (fun t _ => by rw [(h₁ t).deriv]; exact k₁) fun t ht => by
      have h1 : (w' - u w) / δ * (w - t) ≤ (w' - u w) / δ * δ :=
        mul_le_mul_of_nonneg_left (by linarith [ht.1]) k₁.le
      rw [div_mul_cancel₀ _ hδ.ne'] at h1
      rw [hφr t (by linarith [ht.1])]
      linarith [hm (show t ≤ w by linarith [ht.2])]
  have hlow : ∀ t ≤ δ / 2, f t = u 0 / δ * t := fun t ht => by
    rw [hfl t (by linarith), hφl t ht]
  refine ⟨f, ⟨hf, hfd, fun y => ?_⟩, by rw [hlow 0 (by linarith), mul_zero],
    by rw [hfr w (by linarith), sub_self, mul_zero, sub_zero],
    fun t ht => by rw [hfl t ht.2, hφr t ht.1]⟩
  refine mem_range_of_exists_le_of_exists_ge hf.continuous ⟨min (δ / 2) (y / (u 0 / δ)), ?_⟩
    ⟨max (w - δ / 2) (w - (w' - y) / ((w' - u w) / δ)), ?_⟩
  · rw [hlow _ (min_le_left _ _)]
    have := mul_le_mul_of_nonneg_left (min_le_right (δ / 2) (y / (u 0 / δ))) k₀.le
    rwa [mul_div_cancel₀ _ k₀.ne'] at this
  · rw [hfr _ (le_max_left _ _)]
    have := mul_le_mul_of_nonneg_left (sub_le_sub_left
      (le_max_right (w - δ / 2) (w - (w' - y) / ((w' - u w) / δ))) w) k₁.le
    rw [sub_sub_cancel, mul_div_cancel₀ _ k₁.ne'] at this
    linarith

/-- An increasing change of the coordinate `y` with values in `(-1, 1)` does not change a tangle up
to fixed-end isotopy. -/
theorem fixedEndIsotopic_of_coordinate {a c : ℕ} {S S' : TangleB a c} {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (hd : ∀ t, 0 < deriv v t) (hr : ∀ t, v t ∈ Ioo (-1 : ℝ) 1) (h0 : v 0 = 0)
    (hw : S.width = S'.width) (hh : S.height = S'.height)
    (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      S'.arc i t = ((S.arc i t).1, v (S.arc i t).2.1, (S.arc i t).2.2))
    (hcirc : ∀ j t, S'.circle j t = ((S.circle j t).1, v (S.circle j t).2.1, (S.circle j t).2.2)) :
    S.FixedEndIsotopic S' := by
  let H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun s p => (p.1, p.2.1 + s * (v p.2.1 - p.2.1), p.2.2)
  have hH : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => H p.1 p.2 := by
    have hy : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1 := by fun_prop
    exact (contDiff_fst.comp contDiff_snd).prodMk ((hy.add (contDiff_fst.mul
      ((hv.comp hy).sub hy))).prodMk (by fun_prop))
  have hκ : ∀ s y, HasDerivAt (fun y => y + s * (v y - y)) (1 + s * (deriv v y - 1)) y := fun s y =>
    (hasDerivAt_id' y).add (((hasDerivAt_of_contDiff hv y).sub (hasDerivAt_id' y)).const_mul s)
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, 0 < 1 + s * (deriv v y - 1) := fun s hs y => by
    rcases hs.2.eq_or_lt with rfl | h
    · linarith [hd y]
    · nlinarith [mul_nonneg hs.1 (hd y).le]
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (H s) := fun s hs p q h => by
    have hm : StrictMono fun y => y + s * (v y - y) := strictMono_of_deriv_pos fun y => by
      rw [(hκ s y).deriv]
      exact hpos s hs y
    simp only [H, Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext (hm.injective h.2.1) h.2.2)
  have hend : ∀ s, ∀ p ∈ TangleB.endLines S.width S.height, H s p = p := fun s p hp =>
    Prod.ext rfl (Prod.ext (by simp [H, hp.2.2.1, h0]) rfl)
  have hc : ∀ s ∈ Icc (0 : ℝ) 1, S.IsCarriedBy (H s) := fun s hs =>
    { contDiff := hH.comp (contDiff_const.prodMk contDiff_id)
      injOn := (hinj s hs).injOn
      fderiv_ne_zero := fun q hq h => by
        let Y := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
        let Z := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
        have h1 := HasDerivAt.comp_hasFDerivAt (f := Y) q.1 (hκ s (Y q.1)) Y.hasFDerivAt
        have h2 : HasFDerivAt (H s) ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
            (((1 + s * (deriv v (Y q.1) - 1)) • Y).prod Z)) q.1 :=
          hasFDerivAt_fst.prodMk (h1.prodMk Z.hasFDerivAt)
        rw [h2.fderiv] at h
        simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at h
        exact S.snd_ne_zero_of_mem_orientedCarrier hq (Prod.ext h.1 (Prod.ext
          ((smul_eq_zero.1 h.2.1).resolve_left (hpos s hs _).ne') h.2.2))
      mem_openBox := fun p _ hp => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := hp
        have h := (convex_Ioo (-1 : ℝ) 1).add_smul_sub_mem ⟨h3, h4⟩ (hr p.2.1) hs
        exact ⟨h1, h2, h.1, h.2, h5⟩
      arc_zero := fun i => hend s _ (S.arc_zero_mem i)
      arc_one := fun i => hend s _ (S.arc_one_mem i) }
  refine (S.fixedEndIsotopic_image hH (fun p _ => ?_) hc).trans
    (TangleB.isReparam_of_eqOn (T := (hc 1 ⟨zero_le_one, le_rfl⟩).image) hw hh (fun i t ht => ?_)
      fun j t => ?_).fixedEndIsotopic
  · simp [H]
  · rw [harc i t ht]
    simp [H]
  · rw [hcirc]
    simp [H]

variable {n m : ℕ} {T : Canon.Tangle n m} {R : ℝ}

/-- The tangle in the box given by a bound is isotopic to the compressed tangle. -/
theorem isotopicB_toBox (h : IsBound T R) : (toBox h).IsotopicB (place T isPlacement_chart) := by
  obtain ⟨δ₀, hδ₀, -, hm⟩ := (toBox h).exists_margin
  have hw : (toBox h).width = 2 * R := rfl
  have hx : ∀ {δ}, δ ≤ δ₀ → ∀ p ∈ T.image, p 0 + R ∈ Icc δ (2 * R - δ) := fun {δ} hδ p hp => by
    obtain ⟨h1, h2⟩ := hm _ (toBox_carrier h ▸ mem_image_of_mem _ hp)
    rw [hw] at h2
    exact ⟨hδ.trans h1, h2.trans (by linarith)⟩
  have hc := chartX_spec n m
  obtain ⟨f, hf, hf0, hfw, hfe⟩ := exists_isIncrDiffeo_eqOn (u := fun x => chartX n m (x - R))
    (w := 2 * R) (w' := max (n : ℝ) m + 1) (δ := min δ₀ R) (hc.1.comp (by fun_prop))
    (fun t => by rw [deriv_comp_sub_const]; exact hc.2.1 _) (fun t => hc.2.2.2 ▸ mem_range_self _)
    (lt_min hδ₀ h.1) (by linarith [min_le_right δ₀ R])
  have key : ∀ p ∈ T.image, chart n m p = (f (boxMap R p).1, chartY (R * (boxMap R p).2.1), p 2) :=
    fun p hp => by
      have h1 := hfe _ (hx (min_le_left _ _) p hp)
      simp only [add_sub_cancel_right] at h1
      simp [chart, boxMap, h1, mul_div_cancel₀ _ h.1.ne']
  refine (TangleB.IsRescaling.isotopic ⟨f, fun z => z, (toBox h).isRescalingVia_rescale hf
    TangleB.isIncrDiffeo_id hf0 rfl⟩).trans (TangleB.FixedEndIsotopic.isotopic
      (fixedEndIsotopic_of_coordinate (v := fun y => chartY (R * y))
        (chartY_spec.1.comp (by fun_prop)) (fun t => ?_) (fun t => ?_) ?_ hfw rfl
          (fun i t ht => key _ (arc_mem_image T i ht)) fun j t => key _ (circle_mem_image T j t)))
  · rw [deriv_comp_mul_left]
    exact mul_pos h.1 (chartY_spec.2.1 _)
  · exact chartY_spec.2.2.2 ▸ mem_range_self _
  · rw [mul_zero]
    exact chartY_spec.2.2.1 0 ⟨le_rfl, le_rfl⟩

/-- **Isotopy in boxes given by bounds.** Two tangles in the slab are isotopic exactly when the
tangles in the boxes given by any bounds of them have the same numbers of components and are
isotopic. -/
theorem isIsotopic_iff_toBox {T' : Canon.Tangle n m} {R' : ℝ} (h : IsBound T R)
    (h' : IsBound T' R') : T.IsIsotopic T' ↔ ∃ (a c : ℕ) (S S' : TangleB a c),
      (⟨_, _, toBox h⟩ : Σ a c : ℕ, TangleB a c) = ⟨a, c, S⟩ ∧
        (⟨_, _, toBox h'⟩ : Σ a c : ℕ, TangleB a c) = ⟨a, c, S'⟩ ∧ S.IsotopicB S' := by
  let Rel : (Σ a c : ℕ, TangleB a c) → (Σ a c : ℕ, TangleB a c) → Prop := fun x y =>
    ∃ (a c : ℕ) (S S' : TangleB a c), x = ⟨a, c, S⟩ ∧ y = ⟨a, c, S'⟩ ∧ S.IsotopicB S'
  have symm : ∀ {x y}, Rel x y → Rel y x := fun ⟨a, c, S, S', hx, hy, hi⟩ =>
    ⟨a, c, S', S, hy, hx, hi.symm⟩
  have trans : ∀ {x y z}, Rel x y → Rel y z → Rel x z := by
    rintro x y z ⟨a, c, S, S', hx, rfl, hi⟩ ⟨a₂, c₂, S₂, S₂', h₂, hz, hi₂⟩
    cases h₂
    exact ⟨a, c, S, S₂', hx, hz, hi.trans hi₂⟩
  have key : ∀ {T : Canon.Tangle n m} {R : ℝ} (h : IsBound T R),
      Rel ⟨_, _, toBox h⟩ (toOriented T).toSigma := fun h =>
    ⟨_, _, _, _, rfl, rfl, isotopicB_toBox h⟩
  rw [isIsotopic_iff]
  exact ⟨fun hi => trans (key h) (trans hi (symm (key h'))),
    fun hi => trans (symm (key h)) (trans hi (key h'))⟩

end Published3.Links.Slab
