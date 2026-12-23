/-
A round circle that is born and dies, alone in its box.
-/
import Canon.KhovanovRozansky.CobordismMap.Witnesses.Circles
import Canon.Models.FurtherTheorems.TangleMovie.CircleMovie

/-!
# The sphere as a movie of tangles without end points

The frames `roundFrame 0` and `roundFrame 1` are the empty tangle and a round circle with one mark.
In the movie `roundSphere` the circle is born and dies: it presents a sphere.
-/

open Set KhovanovRozansky
open KhovanovRozansky.Test (circles circleMarking)
open scoped ContDiff Topology

namespace FurtherTheorems.TangleMovieMap

open FurtherTheorems.TangleMovie

section Tangle

variable {l : ℕ} (hl : l ≤ 1)

/-- The `l ≤ 1` circles of the tangle `strandTangle l`, without the strand. -/
noncomputable def roundTangle : TangleB 0 l where
  width := 4
  height := 1
  width_pos := by norm_num
  height_pos := one_pos
  arc i := i.elim0
  circle := (strandTangle l hl).circle
  arc_contDiff i := i.elim0
  circle_contDiff := (strandTangle l hl).circle_contDiff
  circle_periodic := (strandTangle l hl).circle_periodic
  arc_deriv_ne_zero i := i.elim0
  circle_deriv_ne_zero := (strandTangle l hl).circle_deriv_ne_zero
  arc_injective i := i.elim0
  circle_injective := (strandTangle l hl).circle_injective
  arc_ne_circle i := i.elim0
  arc_mem_openBox i := i.elim0
  circle_mem_openBox := (strandTangle l hl).circle_mem_openBox
  arc_zero_mem i := i.elim0
  arc_one_mem i := i.elim0

theorem hasStraightEnds_roundTangle : HasStraightEnds (roundTangle hl) :=
  ⟨1, one_pos, fun i => i.elim0⟩

theorem roundTangle_flat (i : Fin 0 ⊕ Fin l) (s : ℝ) : ((roundTangle hl).curve i s).2.1 = 0 := by
  rcases i with i | i
  · exact i.elim0
  · rfl

theorem mem_longCarrier_roundTangle (x : ℝ × ℝ × ℝ) : x ∈ longCarrier (roundTangle hl) ↔
    x.2.1 = 0 ∧ l = 1 ∧ (x.1 - 3) ^ 2 + (x.2.2 - 1 / 2) ^ 2 = 1 / 16 := by
  rw [longCarrier, mem_iUnion]
  constructor
  · rintro ⟨i | j, s, rfl⟩
    · exact i.elim0
    · refine ⟨rfl, hl.antisymm j.pos, ?_⟩
      show (3 + 1 / 4 * Real.cos (2 * Real.pi * s) - 3) ^ 2 +
        (1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * s) - 1 / 2) ^ 2 = 1 / 16
      linear_combination (1 / 16) * Real.cos_sq_add_sin_sq (2 * Real.pi * s)
  · rintro ⟨hy, rfl, hx⟩
    obtain ⟨s, hs⟩ := exists_circle_eq (cx := 3) (cz := 1 / 2) (r := 1 / 4) (by norm_num) hy
      (hx.trans (by norm_num))
    exact ⟨Sum.inr 0, s, hs⟩

end Tangle

section Surface

/-- The equation of the surface of revolution with the squared radius `q`. -/
noncomputable def roundFun (q : ℝ → ℝ) (P : ℝ × ℝ × ℝ) : ℝ :=
  (P.1 - 3) ^ 2 + (P.2.1 - 1 / 2) ^ 2 - q P.2.2

variable {q : ℝ → ℝ} (hq : IsSquaredRadius q)

theorem mem_flatSurface_roundFun (p : (ℝ × ℝ × ℝ) × ℝ) : p ∈ flatSurface (roundFun q) ↔
    p.1.2.1 = 0 ∧ (p.1.1 - 3) ^ 2 + (p.1.2.2 - 1 / 2) ^ 2 = q p.2 :=
  and_congr_right fun _ => sub_eq_zero

include hq

theorem contDiff_roundFun : ContDiff ℝ ∞ (roundFun q) := by
  have h := hq.contDiff
  unfold roundFun
  fun_prop

theorem gradient3_roundFun (P : ℝ × ℝ × ℝ) : gradient3 (roundFun q) P =
    (2 * (P.1 - 3), 2 * (P.2.1 - 1 / 2), -deriv q P.2.2) := by
  have hx : HasFDerivAt (fun P : ℝ × ℝ × ℝ => P.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) P :=
    hasFDerivAt_fst
  have hz : HasFDerivAt (fun P : ℝ × ℝ × ℝ => P.2.1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) P :=
    HasFDerivAt.comp (f := fun P : ℝ × ℝ × ℝ => P.2) P hasFDerivAt_fst hasFDerivAt_snd
  have ht : HasFDerivAt (fun P : ℝ × ℝ × ℝ => P.2.2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) P :=
    HasFDerivAt.comp (f := fun P : ℝ × ℝ × ℝ => P.2) P hasFDerivAt_snd hasFDerivAt_snd
  have hqd : HasDerivAt q (deriv q P.2.2) P.2.2 :=
    (hq.contDiff.differentiable (by simp) _).hasDerivAt
  have h := (((hx.sub_const 3).pow 2).add ((hz.sub_const (1 / 2)).pow 2)).sub
    (hqd.comp_hasFDerivAt P ht)
  have h' : fderiv ℝ (roundFun q) P = _ := h.fderiv
  rw [gradient3, h']
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp

theorem fderiv_roundFun_ne_zero {P : ℝ × ℝ × ℝ} (h : roundFun q P = 0) :
    fderiv ℝ (roundFun q) P ≠ 0 := by
  intro h0
  have hg : gradient3 (roundFun q) P = 0 := by
    rw [gradient3, h0]
    rfl
  rw [gradient3_roundFun hq] at hg
  obtain ⟨h1, h23⟩ := Prod.ext_iff.1 hg
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h23
  simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2 h3
  refine hq.deriv_ne_zero _ ?_ (neg_eq_zero.1 h3)
  have e1 : P.1 - 3 = 0 := by linarith
  have e2 : P.2.1 - 1 / 2 = 0 := by linarith
  rw [roundFun, e1, e2] at h
  linarith

/-- The level of the surface at a time at which it shows `roundTangle l`. -/
theorem isLevel_roundFun {l : ℕ} (hl : l ≤ 1) {t : ℝ} (h : ShowsCircle q l t) :
    IsLevel 4 1 (flatSurface (roundFun q)) (flatCoframe (roundFun q)) (roundTangle hl) t := by
  refine ⟨rfl, rfl, hasStraightEnds_roundTangle hl, fun x => ?_, fun i s => ?_⟩
  · rw [mem_flatSurface_roundFun, mem_longCarrier_roundTangle]
    refine and_congr_right fun _ => ?_
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · refine ⟨fun h' => ?_, fun h' => absurd h'.1 (by norm_num)⟩
      nlinarith [sq_nonneg (x.1 - 3), sq_nonneg (x.2.2 - 1 / 2)]
    · show _ = q t ↔ _
      rw [h]
      simp
  · rw [wedge_flatCoframe, gradient3_roundFun hq]
    rcases i with i | j
    · exact i.elim0
    · have hd : deriv ((roundTangle hl).curve (Sum.inr j)) s = _ :=
        TangleB.Curve.deriv_circle 3 (1 / 2) (1 / 4) s
      have hc : (roundTangle hl).curve (Sum.inr j) s =
          TangleB.Curve.circle 3 (1 / 2) (1 / 4) s := rfl
      rw [hd, hc]
      have h1 := Real.cos_sq_add_sin_sq (2 * Real.pi * s)
      have h2 := Real.pi_pos
      simp only [det3, flatCoord_apply, TangleB.Curve.circle_fst, TangleB.Curve.circle_snd_snd,
        Prod.fst_zero, Prod.snd_zero]
      generalize Real.cos (2 * Real.pi * s) = C at h1 ⊢
      generalize Real.sin (2 * Real.pi * s) = D at h1 ⊢
      have h3 : (0 : ℝ) < Real.pi * (1 / 4) := by positivity
      refine h3.trans_eq ?_
      linear_combination (-(Real.pi * (1 / 4))) * h1

/-- The surface of revolution with squared radius `q`, as a cobordism. -/
noncomputable def roundCobordism {l₀ l₁ : ℕ} (hl₀ : l₀ ≤ 1) (hl₁ : l₁ ≤ 1)
    (h₀ : ∃ δ > 0, ∀ t < δ, ShowsCircle q l₀ t) (h₁ : ∃ δ > 0, ∀ t > 1 - δ, ShowsCircle q l₁ t) :
    TangleCobordism (roundTangle hl₀) (roundTangle hl₁) where
  carrier := flatSurface (roundFun q)
  coframe := flatCoframe (roundFun q)
  isClosed' := isClosed_flatSurface (contDiff_roundFun hq).continuous
  exists_chart' _ hp := exists_isPositiveChart_flatSurface (contDiff_roundFun hq) hp
    (fderiv_roundFun_ne_zero hq hp.2)
  side' := by
    refine ⟨{x | x.2.1 = 0 ∧ (x.1 - 3) ^ 2 + (x.2.2 - 1 / 2) ^ 2 ≤ 1 / 8}, ?_, ?_, fun x hx t => ?_⟩
    · exact fun x hx => mem_openBox_of_circle hx.1 hx.2
    · have hc : Continuous fun x : ℝ × ℝ × ℝ => (x.1 - 3) ^ 2 + (x.2.2 - 1 / 2) ^ 2 := by fun_prop
      refine ((isCompact_Icc (a := (0 : ℝ)) (b := 4)).prod
        ((isCompact_singleton (x := (0 : ℝ))).prod
          (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).of_isClosed_subset
        ((isClosed_eq (continuous_fst.comp continuous_snd) continuous_const).inter
          (isClosed_le hc continuous_const)) ?_
      rintro x ⟨hy, h⟩
      obtain ⟨h1, h2, -, -, h3, h4⟩ := mem_openBox_of_circle hy h
      exact ⟨⟨h1.le, h2.le⟩, hy, h3.le, h4.le⟩
    · rw [mem_flatSurface_roundFun, mem_longCarrier_roundTangle]
      refine and_congr_right fun hy => ⟨fun h => ?_, fun h => ?_⟩
      · exact (hx ⟨hy, h.le.trans (hq.le t)⟩).elim
      · exact (hx ⟨hy, h.2.le.trans (by norm_num)⟩).elim
  bottom' := h₀.imp fun _ h => ⟨h.1, fun t ht => isLevel_roundFun hq hl₀ (h.2 t ht)⟩
  top' := h₁.imp fun _ h => ⟨h.1, fun t ht => isLevel_roundFun hq hl₁ (h.2 t ht)⟩

end Surface

section Frames

/-- The frame of `l ≤ 1` circles with one mark each, in a box without end points. -/
noncomputable def roundFrame {l : ℕ} (hl : l ≤ 1) :
    Frame fun p : Fin 0 ⊕ Fin 0 => isEmptyElim p where
  numArcs := 0
  numCircles := l
  tangle := roundTangle hl
  diagram :=
    { code := TangleB.PD.ofLinkCode (circles l).1
      orientation := linkOrientation (circles l).1 (circles l).2
      marking := circleMarking l 1
      out_eq := fun p => isEmptyElim p }
  place _ := TangleB.Curve.circle 3 (1 / 2) (1 / 4) 0
  isPlaced := by
    have : IsEmpty (TangleB.PD.ofLinkCode (circles l).1).Crossing :=
      inferInstanceAs (IsEmpty (Fin 0))
    exact isPlaced_of_crossings_eq_empty (E := Equiv.equivOfIsEmpty _ _)
      (hasStraightEnds_roundTangle hl) (hasGenericProjection_of_flat (roundTangle_flat hl))
      ⟨fun p => isEmptyElim p, fun i => i.elim0, fun i => i.elim0, Subsingleton.strictMono _,
        Subsingleton.strictMono _⟩ (crossings_eq_empty (roundTangle_flat hl))
      (fun p => isEmptyElim p) rfl (fun _ => rfl) (fun p => isEmptyElim p) (fun p => isEmptyElim p)
      (fun p => isEmptyElim p) (fun p => isEmptyElim p) (fun p => isEmptyElim p) fun _ _ => rfl
  loopDir_iff _ _ _ _ := iff_of_true rfl (isCounterclockwise_circle _ _ (by norm_num))

/-- The frame without circles has no marks. -/
instance : IsEmpty (roundFrame zero_le_one).diagram.Mark := ⟨by
  rintro (p | ⟨⟨x | p, -⟩, -⟩ | ⟨j, -⟩)
  · exact isEmptyElim p
  · exact x.1.elim0
  · exact isEmptyElim p
  · exact j.elim0⟩

/-- The circle has one mark. -/
instance : Unique (roundFrame le_rfl).diagram.Mark where
  default := .inr (.inr ⟨(0 : Fin 1), (0 : Fin 1)⟩)
  uniq := by
    rintro (p | ⟨⟨x | p, -⟩, -⟩ | ⟨j, r⟩)
    · exact isEmptyElim p
    · exact x.1.elim0
    · exact isEmptyElim p
    · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : r = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl

/-- Between the times `r` and `t` a circle is born or dies, if its squared radius changes its
sign. -/
theorem isCircleStep_roundFun {q : ℝ → ℝ} (hq : IsSquaredRadius q) {r t t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo r t) {lt : ℝ → ℝ → Prop}
    (h : ∀ τ ∈ Icc r t, (lt τ t₀ → q τ < 0) ∧ (lt t₀ τ → 0 < q τ)) :
    IsCircleStep (flatSurface (roundFun q)) (roundFrame zero_le_one) (roundFrame le_rfl) r t
      (fun _ _ => False) lt := by
  have hmark : ∀ y, TangleB.proj ((roundFrame le_rfl).place y) ∈ openDisc (3, 1 / 2) (3 / 8) := by
    intro y
    show (3 + 1 / 4 * Real.cos (2 * Real.pi * 0) - 3) ^ 2 +
      (1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * 0) - 1 / 2) ^ 2 < (3 / 8 : ℝ) ^ 2
    rw [mul_zero, Real.cos_zero, Real.sin_zero]
    norm_num
  have hlong : ∀ x, x ∉ longCarrier (roundFrame zero_le_one).tangle := fun x hx =>
    absurd ((mem_longCarrier_roundTangle zero_le_one x).1 hx).2.1 zero_ne_one
  refine ⟨(3, 1 / 2), 3 / 8, 0, t₀, q, ht₀, by norm_num, ⟨?_, fun τ _ x hx => ?_⟩,
    fun τ _ x _ => mem_flatSurface_roundFun _,
    fun τ hτ => ⟨(h τ hτ).1, fun hlt => ⟨(h τ hτ).2 hlt, (hq.le τ).trans_lt (by norm_num)⟩⟩,
    ⟨fun x => isEmptyElim x, fun x => isEmptyElim x, fun y hy => (hy (hmark y)).elim,
      fun p hp => ?_⟩, default, hmark _, fun y _ => Unique.eq_default y⟩
  · intro p hp
    have hd : (p.1 - 3) ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ (3 / 8) ^ 2 := hp
    have h1 := abs_lt.1 (abs_lt_of_sq_lt_sq (a := p.1 - 3) (b := 1 / 2)
      (by nlinarith [sq_nonneg (p.2 - 1 / 2)]) (by norm_num))
    have h2 := abs_lt.1 (abs_lt_of_sq_lt_sq (a := p.2 - 1 / 2) (b := 1 / 2)
      (by nlinarith [sq_nonneg (p.1 - 3)]) (by norm_num))
    show p ∈ Ioo (0 : ℝ) 4 ×ˢ Ioo (0 : ℝ) 1
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩
  · refine iff_of_false (fun h' => hx ?_) (hlong x)
    have := hq.le τ
    show (x.1 - 3) ^ 2 + (x.2.2 - 1 / 2) ^ 2 ≤ (3 / 8) ^ 2
    rw [((mem_flatSurface_roundFun (q := q) _).1 h').2]
    linarith
  · rcases hp with hp | hp
    · exact (mem_iUnion.1 hp).elim fun i => i.elim0
    · exact (mem_iUnion.1 hp).elim fun i => i.elim0

end Frames

section Movie

/-- A circle is born and dies: a sphere. -/
noncomputable def roundSphere :
    TangleCobordism (roundTangle zero_le_one) (roundTangle zero_le_one) :=
  roundCobordism isSquaredRadius_sphereRadius zero_le_one zero_le_one
    ⟨1 / 4, by norm_num, fun _ ht => Or.inl ⟨rfl, sphereRadius_neg (Or.inl ht)⟩⟩
    ⟨1 / 4, by norm_num, fun _ ht => Or.inl ⟨rfl, sphereRadius_neg (Or.inr (by linarith))⟩⟩

/-- Before and after the circle the sphere shows nothing. -/
theorem hasLevel_roundSphere {τ : ℝ} (h : τ < 1 / 4 ∨ 3 / 4 < τ) :
    roundSphere.HasLevel (roundTangle zero_le_one) τ :=
  isLevel_roundFun isSquaredRadius_sphereRadius _ (Or.inl ⟨rfl, sphereRadius_neg h⟩)

/-- The sphere shows the birth of a circle up to the time `1/2`, and then its death. -/
theorem shows_roundSphere :
    roundSphere.Shows (roundFrame zero_le_one) (roundFrame le_rfl) (some .birth) (fun _ _ => False)
        0 (1 / 2) ∧
      roundSphere.Shows (roundFrame le_rfl) (roundFrame zero_le_one) (some .death)
        (fun _ _ => False) (1 / 2) 1 := by
  have hq := isSquaredRadius_sphereRadius
  have h1 : ∀ᶠ τ in 𝓝 (1 / 2 : ℝ), roundSphere.HasLevel (roundTangle le_rfl) τ := by
    filter_upwards [Ioo_mem_nhds (show (3 / 10 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 7 / 10 by norm_num)] with τ hτ
    refine isLevel_roundFun hq _ (Or.inr ⟨rfl, ?_⟩)
    rw [sphereRadius_of_le hτ.2.le, bornRadius_of_ge (by linarith [hτ.1])]
  refine ⟨⟨by norm_num, ?_, h1, isCircleStep_roundFun hq (t₀ := 1 / 4) (by norm_num) fun τ hτ =>
      ⟨fun h => sphereRadius_neg (Or.inl h), fun h => sphereRadius_pos h (by linarith [hτ.2])⟩⟩,
    by norm_num, h1, ?_, isCircleStep_roundFun hq (t₀ := 3 / 4) (by norm_num) fun τ hτ =>
      ⟨fun h => sphereRadius_neg (Or.inr h), fun h => sphereRadius_pos (by linarith [hτ.1]) h⟩⟩
  · filter_upwards [isOpen_Iio.mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with τ hτ
    exact hasLevel_roundSphere (Or.inl hτ)
  · filter_upwards [isOpen_Ioi.mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num)] with τ hτ
    exact hasLevel_roundSphere (Or.inr hτ)

/-- The birth of a circle. -/
noncomputable def roundBirth : Step (roundFrame zero_le_one) (roundFrame le_rfl) :=
  ⟨some .birth, fun _ _ => False, roundFrame zero_le_one, roundFrame zero_le_one, roundSphere, 0,
    1 / 2, shows_roundSphere.1⟩

/-- The death of a circle. -/
noncomputable def roundDeath : Step (roundFrame le_rfl) (roundFrame zero_le_one) :=
  ⟨some .death, fun _ _ => False, roundFrame zero_le_one, roundFrame zero_le_one, roundSphere,
    1 / 2, 1, shows_roundSphere.2⟩

/-- The movie in which a circle is born and dies. -/
noncomputable def roundMovie : Movie (roundFrame zero_le_one) (roundFrame zero_le_one) :=
  @Quiver.Path.cons _ (movieQuiver _) _ _ _ (@Quiver.Path.cons _ (movieQuiver _) _ _ _
    (@Quiver.Path.nil _ (movieQuiver _) _) roundBirth) roundDeath

/-- The movie in which a circle is born and dies presents a sphere. -/
theorem presents_roundMovie : roundMovie.Presents roundSphere :=
  ⟨_, TangleCobordism.IsotopicB.refl _, 1 / 2, ⟨0, fun τ (hτ : τ ≤ 0) =>
    hasLevel_roundSphere (Or.inl (by linarith)), shows_roundSphere.1⟩, shows_roundSphere.2⟩

end Movie

end FurtherTheorems.TangleMovieMap
