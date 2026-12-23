import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.Links3.Proofs.Tangle.EndFraming
import Canon.Lemmas.Links3.Proofs.Tangle.SlabOfBox
import Canon.Lemmas.Links3.Tangle.StandardEnds
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabStraightening
import Canon.Published3.Tangle.FramedIsotopy
import Canon.Published3.Tangle.StandardEnds

/-!
# Framed bands in the slab as framed tangles in a box

A framed band in the slab `ℝ² × [0, 1]` is given by curves and fields along them. When it ends at
the standard points, framed there by the line of sight, an affine map puts it into a box, where it
is an official framed tangle.

## Main definitions

* `Published3.Links.Slab.IsBandOf R γ W S`: the framed tangle `S` in a box is the band with the
  curves `γ` and the field `W`.
* `Published3.Links.Slab.ofBand`: the framed tangle of a band.

## Main results

* `Published3.Links.Slab.toTangleB_ofBand`: the tangle of a straight band is the tangle under its
  framed tangle.
* `Published3.Links.Slab.exists_isStraightBand_iff`: the straight bands are the framed tangles that
  are straight near their ends; `Published3.Links.Slab.hasStandardEnds` says that these have the
  official standard ends.
* `Published3.Links.Slab.isSlabFamily_iff`: the smooth families of bands with fixed ends are the
  isotopies of framed tangles.
-/

noncomputable section

open Set Function Filter Topology Canon
open scoped ContDiff

namespace Published3.Links.Slab

/-- Space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {n m a l : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → Space} {R : ℝ}
  {S : FramedTangleB a l}

/-- The framing vectors of a framed tangle along a component. -/
def frame (S : FramedTangleB a l) (c : Fin a ⊕ Fin l) : ℝ → ℝ × ℝ × ℝ :=
  Sum.elim S.arcFrame S.circleFrame c

/-- The framed tangle `S` in the box `[0, 2 R] × [-1, 1] × [0, 1]` is the band in the slab with the
curves `γ` and the field `W`: the affine map `boxMap R` carries the curves to the components, and
the vectors of the field belong to the framing vectors. -/
structure IsBandOf (R : ℝ) (γ W : Fin a ⊕ Fin l → ℝ → Space) (S : FramedTangleB a l) : Prop where
  width_eq : S.width = 2 * R
  height_eq : S.height = 1
  curve_eq : ∀ c, ∀ t ∈ slabTimes c, S.curve c t = boxMap R (γ c t)
  frame_eq : ∀ c, ∀ t ∈ slabTimes c, frame S c t = boxVector R (W c t)

/-- The components of a framed tangle are smooth. -/
theorem contDiff_curve (S : FramedTangleB a l) (c : Fin a ⊕ Fin l) : ContDiff ℝ ∞ (S.curve c) := by
  rcases c with i | j
  exacts [S.arc_contDiff i, S.circle_contDiff j]

/-- The framing vectors depend smoothly on the parameter. -/
theorem contDiff_frame (S : FramedTangleB a l) (c : Fin a ⊕ Fin l) : ContDiff ℝ ∞ (frame S c) := by
  rcases c with i | j
  exacts [S.arcFrame_contDiff i, S.circleFrame_contDiff j]

/-- The components are regular curves. -/
theorem deriv_curve_ne_zero (S : FramedTangleB a l) (c : Fin a ⊕ Fin l) {t : ℝ}
    (ht : t ∈ slabTimes c) : deriv (S.curve c) t ≠ 0 := by
  rcases c with i | j
  exacts [S.arc_deriv_ne_zero i t ht, S.circle_deriv_ne_zero j t]

/-- The framing vectors are not tangent to the components. -/
theorem frame_ne_smul (S : FramedTangleB a l) (c : Fin a ⊕ Fin l) {t : ℝ} (ht : t ∈ slabTimes c)
    (r : ℝ) : frame S c t ≠ r • deriv (S.curve c) t := by
  rcases c with i | j
  exacts [S.arcFrame_not_tangent i t ht r, S.circleFrame_not_tangent j t r]

/-- The box is not empty. -/
theorem IsBandOf.pos (h : IsBandOf R γ W S) : 0 < R := by
  linarith [S.width_pos, h.width_eq]

/-- Only the values on the parameters matter. -/
theorem IsBandOf.congr {γ' W' : Fin a ⊕ Fin l → ℝ → Space} (h : IsBandOf R γ W S)
    (hγ : ∀ c, EqOn (γ' c) (γ c) (slabTimes c)) (hW : ∀ c, EqOn (W' c) (W c) (slabTimes c)) :
    IsBandOf R γ' W' S where
  width_eq := h.width_eq
  height_eq := h.height_eq
  curve_eq c t ht := by rw [hγ c ht]; exact h.curve_eq c t ht
  frame_eq c t ht := by rw [hW c ht]; exact h.frame_eq c t ht

/-- The framed tangle determines the curves of the band. -/
theorem IsBandOf.eqOn_curve (h : IsBandOf R γ W S) (c : Fin a ⊕ Fin l) :
    EqOn (γ c) (fun t => slabMap R (S.curve c t)) (slabTimes c) := fun t ht => by
  simp only [h.curve_eq c t ht, slabMap_boxMap h.pos]

/-- The framed tangle determines the field of the band. -/
theorem IsBandOf.eqOn_frame (h : IsBandOf R γ W S) (c : Fin a ⊕ Fin l) :
    EqOn (W c) (fun t => slabVector R (frame S c t)) (slabTimes c) := fun t ht => by
  simp only [h.frame_eq c t ht, slabVector_boxVector h.pos]

/-- An arc of the slab that crosses a face transversally runs into the slab there. -/
theorem transverse_of_ne_zero {f : ℝ → ℝ} {f' : ℝ} {b : Fin 2} {p : Fin n ⊕ Fin m}
    (hf : HasDerivAt f f' ((b : ℕ) : ℝ)) (hb : f ((b : ℕ) : ℝ) = tangleBoundaryPoint p 2)
    (hI : ∀ t ∈ Ioo (0 : ℝ) 1, f t ∈ Ioo (0 : ℝ) 1) (h0 : f' ≠ 0) :
    0 < faceSign p * (endDir b * f') := by
  have hmin : IsLocalMinOn (fun t => faceSign p * f t) (Ioo 0 1) ((b : ℕ) : ℝ) := by
    refine eventually_of_mem self_mem_nhdsWithin fun t ht => ?_
    obtain ⟨h1, h2⟩ := hI t ht
    simp only [hb]
    rcases p with j | j <;> simp [faceSign, tangleBoundaryPoint] <;> linarith
  have hseg : openSegment ℝ ((b : ℕ) : ℝ) (1 - ((b : ℕ) : ℝ)) ⊆ Ioo 0 1 := by
    fin_cases b
    · simp
    · simp [openSegment_symm ℝ (1 : ℝ)]
  have h := hmin.hasFDerivWithinAt_nonneg (hf.const_mul (faceSign p)).hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_openSegment_subset hseg)
  have h1 : 0 ≤ faceSign p * (endDir b * f') := by
    refine h.trans_eq ?_
    simp [endDir]
    ring
  exact h1.lt_of_ne' (mul_ne_zero (left_ne_zero_of_mul_eq_one (faceSign_mul_self p))
    (mul_ne_zero (left_ne_zero_of_mul_eq_one (endDir_mul_self b)) h0))

/-- The rate of ascent of the band is that of the framed tangle. -/
theorem IsBandOf.derivWithin_two (h : IsBandOf R γ W S) (c : Fin a ⊕ Fin l) {t : ℝ}
    (ht : t ∈ slabTimes c) :
    derivWithin (γ c) (slabTimes c) t 2 = (deriv (S.curve c) t).2.2 := by
  have hd : DifferentiableAt ℝ (fun t => slabMap R (S.curve c t)) t :=
    (contDiff_slabMap.comp (contDiff_curve S c)).differentiable (by simp) t
  have hb := (hasDerivAt_boxMap (R := R) hd.hasDerivAt).deriv
  simp only [boxMap_slabMap h.pos] at hb
  rw [derivWithin_congr (h.eqOn_curve c) (h.eqOn_curve c ht),
    hd.derivWithin (uniqueDiffOn_slabTimes c t ht)]
  exact (congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) hb).symm

/-- **From the box to the slab.** A framed tangle in a box that ends at the standard points and
crosses the faces transversally is a slab band. -/
theorem IsBandOf.isSlabBand (h : IsBandOf R γ W S)
    (hend : ∀ i (b : Fin 2), γ (.inl i) ((b : ℕ) : ℝ) = tangleBoundaryPoint (e (i, b)))
    (htr : ∀ i (b : Fin 2), derivWithin (γ (.inl i)) (Icc 0 1) ((b : ℕ) : ℝ) 2 ≠ 0) :
    IsSlabBand e γ W := by
  have hR := h.pos
  have hbI : ∀ b : Fin 2, ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun b => by fin_cases b <;> simp
  have hs : ∀ c, ContDiff ℝ ∞ fun t => slabMap R (S.curve c t) := fun c =>
    contDiff_slabMap.comp (contDiff_curve S c)
  have hγ : ∀ c, ∀ t ∈ slabTimes c, γ c t = slabMap R (S.curve c t) := h.eqOn_curve
  refine
    { smooth := fun c => (hs c).contDiffOn.congr (h.eqOn_curve c)
      smooth_field := fun c =>
        (contDiff_slabVector.comp (contDiff_frame S c)).contDiffOn.congr (h.eqOn_frame c)
      periodic := fun j t => ?_
      periodic_field := fun j t => ?_
      independent := fun c t ht => ?_
      eq_imp := fun c d s hs t ht he => ?_
      arc_mem_slab := fun i t ht => ?_
      circle_mem_slab := fun j t => ?_
      end_height := fun i b => by rw [hend]
      bottom_strictMono := fun j k hjk => ?_
      top_strictMono := fun j k hjk => ?_
      transverse := fun i b => ?_
      end_field := fun i b => ?_ }
  · rw [hγ (.inr j) _ (mem_univ _), hγ (.inr j) _ (mem_univ _)]
    exact congrArg (slabMap R) (S.circle_periodic j t)
  · rw [h.eqOn_frame (.inr j) (mem_univ _), h.eqOn_frame (.inr j) (mem_univ _)]
    exact congrArg (slabVector R) (S.circleFrame_periodic j t)
  · rw [derivWithin_congr (h.eqOn_curve c) (h.eqOn_curve c ht), h.eqOn_frame c ht,
      ((hs c).differentiable (by simp) t).derivWithin (uniqueDiffOn_slabTimes c t ht)]
    refine (LinearIndependent.pair_iff' (deriv_slabMap_ne_zero hR (contDiff_curve S c)
      (deriv_curve_ne_zero S c ht))).2 fun r hr => ?_
    obtain ⟨r', hr'⟩ := (exists_boxVector_eq_iff hR ((hs c).differentiable (by simp) t)).2
      ⟨r, hr.symm⟩
    simp only [boxVector_slabVector hR, boxMap_slabMap hR] at hr'
    exact frame_ne_smul S c ht r' hr'
  · have he' : S.curve c s = S.curve d t := by rw [h.curve_eq c s hs, he, h.curve_eq d t ht]
    rcases c with i | i <;> rcases d with j | j
    · obtain ⟨rfl, rfl⟩ := S.arc_injective i j s hs t ht he'
      exact ⟨rfl, .inl rfl⟩
    · exact (S.arc_ne_circle i j s hs t he').elim
    · exact (S.arc_ne_circle j i t ht s he'.symm).elim
    · obtain ⟨rfl, k, hk⟩ := S.circle_eq_imp he'.symm
      exact ⟨rfl, .inr ⟨⟨_, rfl⟩, k, by linarith⟩⟩
  · rw [hγ (.inl i) t (Ioo_subset_Icc_self ht)]
    exact h.height_eq ▸ (S.arc_mem_openBox i t ht).2.2.2.2
  · rw [hγ (.inr j) t (mem_univ t)]
    exact h.height_eq ▸ (S.circle_mem_openBox j t).2.2.2.2
  · simp only [hend, Prod.mk.eta, Equiv.apply_symm_apply]
    simpa [tangleBoundaryPoint] using hjk
  · simp only [hend, Prod.mk.eta, Equiv.apply_symm_apply]
    simpa [tangleBoundaryPoint] using hjk
  · have hd := h.derivWithin_two (.inl i) (hbI b)
    rw [show Icc (0 : ℝ) 1 = slabTimes (.inl i : Fin a ⊕ Fin l) from rfl] at htr ⊢
    rw [hd]
    refine transverse_of_ne_zero
      ((contDiff_curve S (.inl i)).differentiable (by simp) _).hasDerivAt.snd.snd ?_
      (fun t ht => h.height_eq ▸ (S.arc_mem_openBox i t ht).2.2.2.2) (hd ▸ htr i b)
    rw [h.curve_eq (.inl i) _ (hbI b), hend]
    rfl
  · have hf : frame S (.inl i) ((b : ℕ) : ℝ) = (0, -1, 0) := by
      fin_cases b
      · simpa [frame] using S.arcFrame_zero i
      · simpa [frame] using S.arcFrame_one i
    rw [h.eqOn_frame (.inl i) (hbI b)]
    simp [hf, slabVector]

/-- The band with the curves `γ` and the field `W` ends at the standard points numbered by `e`, is
framed there by the line of sight, and the coordinates `x` and `y` of its points are smaller than
`R`. -/
structure FitsBox (e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m) (R : ℝ) (γ W : Fin a ⊕ Fin l → ℝ → Space) :
    Prop where
  pos : 0 < R
  end_eq : ∀ i (b : Fin 2), γ (.inl i) ((b : ℕ) : ℝ) = tangleBoundaryPoint (e (i, b))
  field_end_eq : ∀ i (b : Fin 2), W (.inl i) ((b : ℕ) : ℝ) = sightVector
  lt : ∀ c, ∀ t ∈ slabTimes c, |γ c t 0| < R ∧ |γ c t 1| < R

/-- The conditions depend only on the values on the parameters. -/
theorem FitsBox.congr {γ' W' : Fin a ⊕ Fin l → ℝ → Space} (h : FitsBox e R γ W)
    (hγ : ∀ c, EqOn (γ' c) (γ c) (slabTimes c)) (hW : ∀ c, EqOn (W' c) (W c) (slabTimes c)) :
    FitsBox e R γ' W' where
  pos := h.pos
  end_eq i b := (hγ (.inl i) (by fin_cases b <;> simp [slabTimes])).trans (h.end_eq i b)
  field_end_eq i b := (hW (.inl i) (by fin_cases b <;> simp [slabTimes])).trans (h.field_end_eq i b)
  lt c t ht := by rw [hγ c ht]; exact h.lt c t ht

/-- The framed tangle in the box of a slab band whose curves and field are smooth on the line. -/
def ofBand (h : IsSlabBand e γ W) (hf : FitsBox e R γ W) (hγ : ∀ c, ContDiff ℝ ∞ (γ c))
    (hW : ∀ c, ContDiff ℝ ∞ (W c)) : FramedTangleB a l :=
  have hd : ∀ c t, DifferentiableAt ℝ (γ c) t := fun c t => (hγ c).differentiable (by simp) t
  have hdw : ∀ c, ∀ t ∈ slabTimes c, derivWithin (γ c) (slabTimes c) t = deriv (γ c) t :=
    fun c t ht => (hd c t).derivWithin (uniqueDiffOn_slabTimes c t ht)
  have h0 : ∀ c, ∀ t ∈ slabTimes c, deriv (fun t => boxMap R (γ c t)) t ≠ 0 := fun c t ht =>
    deriv_boxMap_ne_zero hf.pos (hd c t) (hdw c t ht ▸ h.deriv_ne_zero c ht)
  have hne : ∀ c, ∀ t ∈ slabTimes c, ∀ r : ℝ,
      boxVector R (W c t) ≠ r • deriv (fun t => boxMap R (γ c t)) t := fun c t ht r hr => by
    obtain ⟨r', hr'⟩ := (exists_boxVector_eq_iff hf.pos (hd c t)).1 ⟨r, hr⟩
    exact h.ne_smul c ht r' (hdw c t ht ▸ hr')
  have hbox : ∀ c, ∀ t ∈ slabTimes c, γ c t 2 ∈ Ioo (0 : ℝ) 1 →
      boxMap R (γ c t) ∈ TangleB.openBox (2 * R) 1 := fun c t ht hz => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (hf.lt c t ht).imp abs_lt.1 abs_lt.1
    refine ⟨?_, ?_, (lt_div_iff₀ hf.pos).2 ?_, (div_lt_one hf.pos).2 h4, hz⟩ <;>
      simp only [boxMap] <;> linarith
  have hline : ∀ i (b : Fin 2), boxMap R (γ (.inl i) ((b : ℕ) : ℝ)) ∈ TangleB.endLines (2 * R) 1 :=
    fun i b => by
      have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
      obtain ⟨h1, h2⟩ := abs_lt.1 (hf.lt (.inl i) _ hb).1
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [boxMap]
      · linarith
      · linarith
      all_goals rw [hf.end_eq]; rcases e (i, b) with k | k <;> simp [tangleBoundaryPoint]
  { width := 2 * R
    height := 1
    width_pos := by linarith [hf.pos]
    height_pos := one_pos
    arc := fun i t => boxMap R (γ (.inl i) t)
    circle := fun j t => boxMap R (γ (.inr j) t)
    arc_contDiff := fun i => contDiff_boxMap.comp (hγ (.inl i))
    circle_contDiff := fun j => contDiff_boxMap.comp (hγ (.inr j))
    circle_periodic := fun j t => congrArg (boxMap R) (h.periodic j t)
    arc_deriv_ne_zero := fun i t ht => h0 (.inl i) t ht
    circle_deriv_ne_zero := fun j t => h0 (.inr j) t (mem_univ t)
    arc_injective := fun i i' t ht t' ht' he => by
      simpa using h.eq_imp (.inl i) (.inl i') t ht t' ht' (boxMap_injective hf.pos he)
    circle_injective := fun j j' t ht t' ht' he => by
      obtain ⟨h1, h2⟩ := h.eq_imp (.inr j) (.inr j') t (mem_univ t) t' (mem_univ t')
        (boxMap_injective hf.pos he)
      refine ⟨Sum.inr_injective h1, h2.elim id ?_⟩
      rintro ⟨-, k, hk⟩
      have hlt : |(k : ℝ)| < 1 := abs_lt.2 ⟨by linarith [ht.2, ht'.1], by linarith [ht.1, ht'.2]⟩
      obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
      simpa using hk.symm
    arc_ne_circle := fun i j t ht t' he => by
      simpa using (h.eq_imp (.inl i) (.inr j) t ht t' (mem_univ t') (boxMap_injective hf.pos he)).1
    arc_mem_openBox := fun i t ht =>
      hbox (.inl i) t (Ioo_subset_Icc_self ht) (h.arc_mem_slab i t ht)
    circle_mem_openBox := fun j t => hbox (.inr j) t (mem_univ t) (h.circle_mem_slab j t)
    arc_zero_mem := fun i => by simpa using hline i 0
    arc_one_mem := fun i => by simpa using hline i 1
    arcFrame := fun i t => boxVector R (W (.inl i) t)
    circleFrame := fun j t => boxVector R (W (.inr j) t)
    arcFrame_not_tangent := fun i t ht => hne (.inl i) t ht
    arcFrame_zero := fun i => by
      simpa using (congrArg (boxVector R) (hf.field_end_eq i 0)).trans boxVector_sightVector
    arcFrame_one := fun i => by
      simpa using (congrArg (boxVector R) (hf.field_end_eq i 1)).trans boxVector_sightVector
    arcFrame_contDiff := fun i => contDiff_boxVector.comp (hW (.inl i))
    circleFrame_not_tangent := fun j t => hne (.inr j) t (mem_univ t)
    circleFrame_periodic := fun j t => congrArg (boxVector R) (h.periodic_field j t)
    circleFrame_contDiff := fun j => contDiff_boxVector.comp (hW (.inr j)) }

/-- The framed tangle in the box is the band. -/
theorem isBandOf_ofBand (h : IsSlabBand e γ W) (hf : FitsBox e R γ W) (hγ : ∀ c, ContDiff ℝ ∞ (γ c))
    (hW : ∀ c, ContDiff ℝ ∞ (W c)) : IsBandOf R γ W (ofBand h hf hγ hW) where
  width_eq := rfl
  height_eq := rfl
  curve_eq c _ _ := by rcases c with i | j <;> rfl
  frame_eq c _ _ := by rcases c with i | j <;> rfl

/-- A straight band fits into every box that is wide enough. -/
theorem fitsBox_of_lt (h : IsStraightBand e γ W) (hR : 0 < R)
    (hlt : ∀ c, ∀ t ∈ slabTimes c, |γ c t 0| < R ∧ |γ c t 1| < R) : FitsBox e R γ W where
  pos := hR
  end_eq i b := h.tangle.arc_endpoint i b
  field_end_eq i b := by
    obtain ⟨η, hη, hs⟩ := h.straight
    exact (hs i b _ (by simpa using hη)).2
  lt := hlt

/-- A straight band fits into the box given by a bound of its tangle. -/
theorem fitsBox_of_isBound (h : IsStraightBand e γ W) (hR : IsBound h.tangle R) :
    FitsBox e R γ W := by
  refine fitsBox_of_lt h hR.1 fun c t ht => ?_
  rcases c with i | j
  exacts [hR.2 _ (arc_mem_image h.tangle i ht), hR.2 _ (circle_mem_image h.tangle j t)]

/-- **The tangle of a straight band.** The framed tangle in a box of a straight band has as its
underlying tangle that of the tangle of the band. -/
theorem toTangleB_ofBand (h : IsStraightBand e γ W) (hR : IsBound h.tangle R) :
    (ofBand h.toIsSlabBand (fitsBox_of_isBound h hR) h.contDiff h.contDiff_field).toTangleB =
      toBox (T := h.tangle) hR :=
  rfl

/-- A family of curves that is smooth on the parameters has a smooth continuation. -/
theorem exists_extension {c : Fin a ⊕ Fin l} {f : ℝ × ℝ → Space}
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ slabTimes c)) :
    ∃ g : ℝ × ℝ → Space, ContDiff ℝ ∞ g ∧ ∀ u, ∀ t ∈ slabTimes c, g (u, t) = f (u, t) := by
  rcases c with i | j
  · obtain ⟨g, hg, he⟩ := SeeleyExtension.exists_contDiffOn_extension_strip_of_convex convex_univ
      (by simp) isClosed_univ zero_lt_one hf
    exact ⟨g, contDiffOn_univ.1 (by simpa using hg), fun u => he u (mem_univ u)⟩
  · exact ⟨f, contDiffOn_univ.1 (by simpa [slabTimes] using hf), fun _ _ _ => rfl⟩

/-- **From the slab to the box.** The members of a smooth family of bands in one box, with fixed
ends at the standard points, form an official isotopy. -/
theorem exists_isIsotopy {F G : Fin a ⊕ Fin l → ℝ × ℝ → Space} (h : IsSlabFamily e F G)
    (hf : ∀ u, FitsBox e R (fun c t => F c (u, t)) fun c t => G c (u, t)) :
    ∃ T : ℝ → FramedTangleB a l, FramedTangle.IsIsotopy T ∧
      ∀ u, IsBandOf R (fun c t => F c (u, t)) (fun c t => G c (u, t)) (T u) := by
  choose F' hF' hFe using fun c => exists_extension (h.smooth c)
  choose G' hG' hGe using fun c => exists_extension (h.smooth_field c)
  have hs : ∀ u, ContDiff ℝ ∞ fun t : ℝ => ((u, t) : ℝ × ℝ) := fun u =>
    contDiff_const.prodMk contDiff_id
  have hend : ∀ u i (b : Fin 2), boxMap R (F' (.inl i) (u, ((b : ℕ) : ℝ))) =
      boxMap R (tangleBoundaryPoint (e (i, b))) := fun u i b => congrArg (boxMap R)
    ((hFe (.inl i) u _ (by fin_cases b <;> simp [slabTimes])).trans ((hf u).end_eq i b))
  refine ⟨fun u => ofBand ((h.band u).congr (fun c => hFe c u) fun c => hGe c u)
    ((hf u).congr (fun c => hFe c u) fun c => hGe c u) (fun c => (hF' c).comp (hs u))
      fun c => (hG' c).comp (hs u), ⟨⟨⟨fun _ => rfl, fun _ => rfl,
        fun i => contDiff_boxMap.comp (hF' (.inl i)), fun j => contDiff_boxMap.comp (hF' (.inr j))⟩,
        fun i => contDiff_boxVector.comp (hG' (.inl i)),
        fun j => contDiff_boxVector.comp (hG' (.inr j))⟩, fun u i => ⟨?_, ?_⟩⟩, fun u => ?_⟩
  · change boxMap R (F' (.inl i) (u, 0)) = boxMap R (F' (.inl i) (0, 0))
    simpa using (hend u i 0).trans (hend 0 i 0).symm
  · change boxMap R (F' (.inl i) (u, 1)) = boxMap R (F' (.inl i) (0, 1))
    simpa using (hend u i 1).trans (hend 0 i 1).symm
  · exact (isBandOf_ofBand _ _ _ _).congr (fun c t ht => (hFe c u t ht).symm)
      fun c t ht => (hGe c u t ht).symm

/-- The bands of a smooth family of framed tangles in a box form a smooth family as soon as they end
at the standard points and cross the faces transversally. -/
theorem isSlabFamily_of_isSmoothFamily {F G : Fin a ⊕ Fin l → ℝ × ℝ → Space}
    {T : ℝ → FramedTangleB a l} (hT : FramedTangleB.IsSmoothFamily T)
    (h : ∀ u, IsBandOf R (fun c t => F c (u, t)) (fun c t => G c (u, t)) (T u))
    (hend : ∀ u i (b : Fin 2), F (.inl i) (u, ((b : ℕ) : ℝ)) = tangleBoundaryPoint (e (i, b)))
    (htr : ∀ u i (b : Fin 2),
      derivWithin (fun t => F (.inl i) (u, t)) (Icc 0 1) ((b : ℕ) : ℝ) 2 ≠ 0) :
    IsSlabFamily e F G := by
  obtain ⟨⟨-, -, harc, hcirc⟩, harcF, hcircF⟩ := hT
  refine ⟨fun c => ?_, fun c => ?_, fun u => (h u).isSlabBand (hend u) (htr u)⟩
  · have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => (T p.1).curve c p.2 := by
      rcases c with i | j
      exacts [harc i, hcirc j]
    exact (contDiff_slabMap.comp hc).contDiffOn.congr fun p hp => (h p.1).eqOn_curve c hp.2
  · have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => frame (T p.1) c p.2 := by
      rcases c with i | j
      exacts [harcF i, hcircF j]
    exact (contDiff_slabVector.comp hc).contDiffOn.congr fun p hp => (h p.1).eqOn_frame c hp.2

/-- **Families of bands and isotopies.** Let bands in the slab be given for all real times, with
fixed ends at the standard points and in one box, that cross the faces transversally. They form a
smooth family exactly when they belong to the members of an official isotopy. -/
theorem isSlabFamily_iff {F G : Fin a ⊕ Fin l → ℝ × ℝ → Space}
    (hf : ∀ u, FitsBox e R (fun c t => F c (u, t)) fun c t => G c (u, t))
    (htr : ∀ u i (b : Fin 2),
      derivWithin (fun t => F (.inl i) (u, t)) (Icc 0 1) ((b : ℕ) : ℝ) 2 ≠ 0) :
    IsSlabFamily e F G ↔ ∃ T : ℝ → FramedTangleB a l, FramedTangle.IsIsotopy T ∧
      ∀ u, IsBandOf R (fun c t => F c (u, t)) (fun c t => G c (u, t)) (T u) :=
  ⟨fun h => exists_isIsotopy h hf, fun ⟨_, hT, h⟩ =>
    isSlabFamily_of_isSmoothFamily hT.1 h (fun u => (hf u).end_eq) htr⟩

/-- A band that is straight near its ends on the unit interval continues to a straight band. -/
theorem exists_isStraightBand (h : IsSlabBand e γ W) (hs : IsStraightNear e γ W) :
    ∃ γ' W', IsStraightBand e γ' W' ∧ (∀ c, EqOn (γ' c) (γ c) (slabTimes c)) ∧
      ∀ c, EqOn (W' c) (W c) (slabTimes c) := by
  obtain ⟨F, G, hF, h0⟩ := SlabHomotopic.refl (p := (γ, W)) h
  obtain ⟨F', G', -, -, -, hb, hh⟩ := hF.exists_straightened
  have key := (hh 0 (by simp)).2 (hs.congr (fun c t ht => (h0 c t ht).1.1)
    fun c t ht => (h0 c t ht).1.2)
  exact ⟨_, _, hb 0, fun c t ht => (key c t ht).1.trans (h0 c t ht).1.1,
    fun c t ht => (key c t ht).2.trans (h0 c t ht).1.2⟩

/-- A curve that only runs up or down with unit speed is a line. -/
theorem eq_add_smul_deriv {c : ℝ → ℝ × ℝ × ℝ} (hc : ContDiff ℝ ∞ c) {p q s t : ℝ}
    (h : ∀ x ∈ Icc p q, deriv c x = (0, 0, 1) ∨ deriv c x = (0, 0, -1)) (hs : s ∈ Icc p q)
    (ht : t ∈ Icc p q) : c t = c s + (t - s) • deriv c s := by
  have hconst : ∀ x ∈ Icc p q, deriv c x = deriv c s := fun x hx =>
    isPreconnected_Icc.constant_of_mapsTo (T := {(0, 0, 1), (0, 0, -1)}) (toFinite _).isDiscrete
      (hc.continuous_deriv (by simp)).continuousOn (fun y hy => h y hy) hx hs
  have hd : ∀ x ∈ Icc p q, HasDerivWithinAt (fun x => c x - x • deriv c s) 0 (Icc p q) x :=
    fun x hx => ((hc.differentiable (by simp) x).hasDerivAt.fun_sub
      ((hasDerivAt_id' x).smul_const (deriv c s))).hasDerivWithinAt.congr_deriv
        (by simp [hconst x hx])
  have := (convex_Icc p q).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd (by simp) hs ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, sub_eq_iff_eq_add] at this
  rw [this]
  module

/-- **Straight ends.** A framed tangle in the box `[0, 2 R] × [-1, 1] × [0, 1]` belongs to a
straight band exactly when it is straight near its ends and these are the standard points. -/
theorem exists_isStraightBand_iff (hw : S.width = 2 * R) (hh : S.height = 1) :
    (∃ γ W, IsStraightBand e γ W ∧ IsBandOf R γ W S) ↔ StandardEnds.IsStraightNearEnds S ∧
      ∀ i (b : Fin 2), S.arc i ((b : ℕ) : ℝ) = boxMap R (tangleBoundaryPoint (e (i, b))) := by
  have hR : 0 < R := by linarith [S.width_pos]
  have hbI : ∀ b : Fin 2, ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun b => by fin_cases b <;> simp
  constructor
  · rintro ⟨γ, W, h, hS⟩
    obtain ⟨η, hη, hs⟩ := h.straight
    refine ⟨fun i x hx => ?_, fun i b => (hS.curve_eq (.inl i) _ (hbI b)).trans
      (congrArg (boxMap R) (h.tangle.arc_endpoint i b))⟩
    obtain ⟨b, rfl⟩ : ∃ b : Fin 2, x = ((b : ℕ) : ℝ) := by
      rcases hx with rfl | rfl
      exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hη)]
      with t ht htb
    refine ⟨?_, ?_⟩
    · have h1 : HasDerivAt (γ (.inl i))
          (endDir b • EuclideanSpace.single 2 (faceSign (e (i, b)))) t := by
        have hlin : HasDerivAt (fun x => endLine (e (i, b)) (slabEndParam b x))
            (endDir b • EuclideanSpace.single 2 (faceSign (e (i, b)))) t := by
          simp only [endLine, single_two_mul]
          exact ((hasDerivAt_slabEndParam b t).smul_const _).const_add _
        refine hlin.congr_of_eventuallyEq ?_
        filter_upwards [Metric.isOpen_ball.mem_nhds htb] with x hx
        exact (hs i b x hx).1
      have h2 := hasDerivAt_boxMap (R := R) h1
      have h3 : deriv (S.arc i) t = deriv (fun s => boxMap R (γ (.inl i) s)) t := by
        have hI := uniqueDiffOn_Icc_zero_one t ht
        rw [← ((S.arc_contDiff i).differentiable (by simp) t).derivWithin hI,
          ← h2.differentiableAt.derivWithin hI]
        exact derivWithin_congr (hS.curve_eq (.inl i)) (hS.curve_eq (.inl i) t ht)
      rw [h3, h2.deriv]
      have hσ : endDir b * faceSign (e (i, b)) = 1 ∨ endDir b * faceSign (e (i, b)) = -1 := by
        rcases e (i, b) with k | k <;> fin_cases b <;> norm_num [faceSign, endDir]
      simpa using hσ
    · have := hS.frame_eq (.inl i) t ht
      rwa [(hs i b t htb).2, boxVector_sightVector] at this
  · rintro ⟨hS, hend⟩
    have hB : IsBandOf R (fun c t => slabMap R (S.curve c t))
        (fun c t => slabVector R (frame S c t)) S :=
      ⟨hw, hh, fun c t _ => (boxMap_slabMap hR _).symm,
        fun c t _ => (boxVector_slabVector hR _).symm⟩
    have hend' : ∀ i (b : Fin 2), slabMap R (S.arc i ((b : ℕ) : ℝ)) =
      tangleBoundaryPoint (e (i, b)) := fun i b => by rw [hend, slabMap_boxMap hR]
    choose ε hε h using fun i => StandardEnds.eventually_ends_iff.1 (hS i)
    have hv : ∀ i (b : Fin 2), deriv (S.arc i) ((b : ℕ) : ℝ) =
        (0, 0, faceSign (e (i, b)) * endDir b) := fun i b => by
      have hb : ((b : ℕ) : ℝ) ∈ Icc 0 (ε i) ∪ Icc (1 - ε i) 1 := by
        fin_cases b
        exacts [.inl ⟨by simp, by simpa using (hε i).le⟩, .inr ⟨by simpa using (hε i).le, by simp⟩]
      have hd := (h i _ hb).1
      have hpos := transverse_of_ne_zero (p := e (i, b))
        ((S.arc_contDiff i).differentiable (by simp) ((b : ℕ) : ℝ)).hasDerivAt.snd.snd
        (by rw [hend]; rfl) (fun t ht => hh ▸ (S.arc_mem_openBox i t ht).2.2.2.2)
        (by rcases hd with hd | hd <;> simp [hd])
      rcases hd with hd | hd <;> rw [hd] at hpos ⊢ <;> revert hpos <;>
        rcases e (i, b) with k | k <;> fin_cases b <;> norm_num [faceSign, endDir]
    have hst : IsStraightNear e (fun c t => slabMap R (S.curve c t))
        fun c t => slabVector R (frame S c t) := by
      obtain ⟨η, hη, hη0⟩ := ((eventually_all.2 fun i => nhdsWithin_le_nhds
        (eventually_lt_nhds (hε i)) : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i, η < ε i).and
          self_mem_nhdsWithin).exists
      refine ⟨η, hη0, fun i b t ht htb => ?_⟩
      obtain ⟨hmem, key⟩ : t ∈ Icc 0 (ε i) ∪ Icc (1 - ε i) 1 ∧
          S.arc i t = S.arc i ((b : ℕ) : ℝ) +
            (t - ((b : ℕ) : ℝ)) • deriv (S.arc i) ((b : ℕ) : ℝ) := by
        have h1 := abs_lt.1 (htb.trans (hη i))
        fin_cases b
        · have ht' : t ∈ Icc 0 (ε i) := ⟨ht.1, by simpa using h1.2.le⟩
          exact ⟨.inl ht', eq_add_smul_deriv (S.arc_contDiff i) (fun x hx => (h i x (.inl hx)).1)
            ⟨by simp, by simpa using (hε i).le⟩ ht'⟩
        · have ht' : t ∈ Icc (1 - ε i) 1 := ⟨by have := h1.1; simp at this; linarith, ht.2⟩
          exact ⟨.inr ht', eq_add_smul_deriv (S.arc_contDiff i) (fun x hx => (h i x (.inr hx)).1)
            ⟨by simpa using (hε i).le, by simp⟩ ht'⟩
      constructor
      · show slabMap R (S.arc i t) = _
        rw [key, hend, hv]
        ext k
        fin_cases k
        · simp [slabMap, boxMap, endLine]
        · simp [slabMap, boxMap, endLine, mul_div_cancel₀ _ hR.ne']
        · simp [slabMap, boxMap, endLine, slabEndParam]
          ring
      · show slabVector R (S.arcFrame i t) = _
        rw [(h i t hmem).2, ← boxVector_sightVector, slabVector_boxVector hR]
    have htr : ∀ i (b : Fin 2), derivWithin (fun t => slabMap R (S.curve (.inl i) t)) (Icc 0 1)
        ((b : ℕ) : ℝ) 2 ≠ 0 := fun i b =>
      ((hB.derivWithin_two (.inl i) (hbI b)).trans
        (congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) (hv i b))).trans_ne
        (mul_ne_zero (left_ne_zero_of_mul_eq_one (faceSign_mul_self _))
          (left_ne_zero_of_mul_eq_one (endDir_mul_self b)))
    obtain ⟨γ', W', h', hγ, hW⟩ := exists_isStraightBand (hB.isSlabBand hend' htr) hst
    exact ⟨γ', W', h', hB.congr hγ hW⟩

/-- The framed tangle of a straight band has the official standard ends. -/
theorem hasStandardEnds (h : IsStraightBand e γ W) (hS : IsBandOf R γ W S) :
    FramedTangle.HasStandardEnds S := fun i x hx =>
  (((exists_isStraightBand_iff hS.width_eq hS.height_eq).1 ⟨γ, W, h, hS⟩).1 i x hx).mono
    fun t ht => by rcases ht.1 with h1 | h1 <;> rw [h1] <;> exact ⟨rfl, rfl⟩

end Published3.Links.Slab
