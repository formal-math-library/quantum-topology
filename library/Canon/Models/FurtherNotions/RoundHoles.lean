/-
Discs with round holes as surfaces from circles to a circle.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.CollarPieces
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.HolomorphicMaps

/-!
# Discs with round holes

A disc with `m` round holes is a surface from `m` circles to one.  If a disc with one hole is glued
to its outer circle, the result is again a disc with `m` round holes.

## Main definitions

* `FurtherNotions.OpenClosedModuli.RoundHoles`: the positions of the holes and their collars.
* `FurtherNotions.OpenClosedModuli.RoundHoles.family`: the surface.
* `FurtherNotions.OpenClosedModuli.RoundHoles.comp`: the positions in the glued surface.

## Main results

* `FurtherNotions.OpenClosedModuli.RoundHoles.isComposite`
-/

open Set Filter Topology TopologicalSpace Manifold Function StatementNotions.OpenModuli
open StatementNotions.OpenModuli.ThinAnnulus (fullAnnulus)
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

/-- The positions of `m` round holes in the disc of radius `8`.  The hole `i` and its collar are the
image of the disc of radius `8` under `w ↦ point i + factor i * w`; the hole alone is the image of
the unit disc.  The points with `1 < ‖w‖ < 8` are the collar of the outer circle, so the holes lie
in the unit disc. -/
structure RoundHoles (m : ℕ) where
  /-- The centres of the holes. -/
  point : Fin m → ℂ
  /-- The radii of the holes and the angles by which their collars are turned. -/
  factor : Fin m → ℂ
  factor_ne_zero : ∀ i, factor i ≠ 0
  /-- The hole does not meet the collar of the outer circle. -/
  norm_add_norm_le : ∀ i, ‖point i‖ + ‖factor i‖ ≤ 1
  /-- The collars of two holes do not meet. -/
  le_norm_sub : ∀ i j, i ≠ j → 8 * (‖factor i‖ + ‖factor j‖) ≤ ‖point i - point j‖

namespace RoundHoles

variable {m : ℕ} (D : RoundHoles m)

/-- Small round holes in a row. -/
def row (m : ℕ) : RoundHoles m where
  point i := i / m
  factor _ := 1 / (16 * m)
  factor_ne_zero i :=
    one_div_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 i.pos.ne'))
  norm_add_norm_le i := by
    have hm : (0 : ℝ) < m := Nat.cast_pos.2 i.pos
    have hi : (i : ℝ) + 1 ≤ m := by exact_mod_cast i.2
    simp only [norm_div, norm_mul, RCLike.norm_natCast, norm_one, Complex.norm_ofNat]
    rw [div_add_div _ _ hm.ne' (by positivity), div_le_one (by positivity)]
    nlinarith
  le_norm_sub i j h := by
    have hm : (0 : ℝ) < m := Nat.cast_pos.2 i.pos
    have h1 : (1 : ℤ) ≤ |(i : ℤ) - j| :=
      Int.one_le_abs (sub_ne_zero.2 fun e => h (Fin.ext (Int.ofNat_inj.1 e)))
    have h2 : ‖(i : ℂ) - j‖ = ((|(i : ℤ) - j| : ℤ) : ℝ) := by
      rw [Int.cast_abs, ← Complex.norm_intCast]
      simp
    have h3 : ‖(1 / (16 * m) : ℂ)‖ = 1 / (16 * m) := by simp
    rw [h3, ← sub_div, norm_div, h2, Complex.norm_natCast, le_div_iff₀ hm]
    refine le_trans (le_of_eq ?_) (Int.cast_le.2 h1)
    field_simp
    norm_num

theorem norm_factor_pos (i : Fin m) : 0 < ‖D.factor i‖ := norm_pos_iff.2 (D.factor_ne_zero i)

/-- The disc of radius `8` without the holes. -/
def region : Opens (EuclideanHalfSpace 2) where
  carrier := {x | ‖centred x‖ < 8} ∩ ⋂ i, {x | ‖D.factor i‖ < ‖centred x - D.point i‖}
  is_open' := (isOpen_lt continuous_centred.norm continuous_const).inter <|
    isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const (continuous_centred.sub continuous_const).norm

theorem mem_region {x : EuclideanHalfSpace 2} : x ∈ D.region ↔
    ‖centred x‖ < 8 ∧ ∀ i, ‖D.factor i‖ < ‖centred x - D.point i‖ :=
  and_congr_right fun _ => mem_iInter

theorem isEmpty_boundary : IsEmpty ((𝓡∂ 2).boundary D.region) := ⟨fun x => by
  have h0 := HalfDiscs.mem_boundary_iff.1 x.2
  have h := PiLp.norm_apply_le (x.1.1.1 - !₂[9, 0]) 0
  have h8 := (D.mem_region.1 x.1.2).1
  rw [norm_centred] at h8
  rw [PiLp.sub_apply, h0] at h
  norm_num at h
  linarith⟩

/-- The image of a point in the collar of the hole `i`. -/
def place (i : Fin m) (w : ℂ) : ℂ := D.point i + D.factor i * w

variable {D} in
theorem norm_place_lt {i : Fin m} {w : ℂ} (hw : ‖w‖ < 8) : ‖D.place i w‖ < 8 := by
  have h := norm_add_le (D.point i) (D.factor i * w)
  have h1 := D.norm_add_norm_le i
  have h2 := mul_lt_mul_of_pos_left hw (D.norm_factor_pos i)
  have h3 := norm_nonneg (D.point i)
  rw [norm_mul] at h
  exact h.trans_lt (by linarith)

theorem place_mem_region (i : Fin m) {w : ℂ} (h1 : 1 < ‖w‖) (h8 : ‖w‖ < 8) :
    ofCentred (D.place i w) ∈ D.region := by
  have h := norm_place_lt (D := D) (i := i) h8
  refine D.mem_region.2 ?_
  rw [centred_ofCentred (h.le.trans (by norm_num))]
  refine ⟨h, fun j => ?_⟩
  obtain rfl | hj := eq_or_ne i j
  · rw [place, add_sub_cancel_left, norm_mul]
    exact lt_mul_of_one_lt_right (D.norm_factor_pos i) h1
  · have h2 := D.le_norm_sub i j hj
    have h3 := norm_sub_le (D.place i w - D.point j) (D.factor i * w)
    rw [show D.place i w - D.point j - D.factor i * w = D.point i - D.point j by
      rw [place]; ring, norm_mul] at h3
    have h4 := mul_lt_mul_of_pos_left h8 (D.norm_factor_pos i)
    have h5 := D.norm_factor_pos j
    linarith

/-- The collar of the incoming circle `i`. -/
def incoming (i : Fin m) (z : fullAnnulus) : D.region :=
  ⟨ofCentred (D.place i (centred z.1)),
    D.place_mem_region i (one_lt_norm_centred z) (norm_centred_lt z)⟩

theorem centred_incoming (i : Fin m) (z : fullAnnulus) :
    centred (D.incoming i z).1 = D.place i (centred z.1) :=
  centred_ofCentred ((norm_place_lt (norm_centred_lt z)).le.trans (by norm_num))

/-- The collar of the outgoing circle. -/
def outgoing (z : fullAnnulus) : D.region :=
  ⟨z.1, D.mem_region.2 ⟨norm_centred_lt z, fun i => by
    have h := norm_sub_norm_le (centred z.1) (D.point i)
    have h1 := one_lt_norm_centred z
    have h2 := D.norm_add_norm_le i
    linarith⟩⟩

theorem place_injective (i : Fin m) : Injective (D.place i) := fun _ _ h =>
  mul_left_cancel₀ (D.factor_ne_zero i) (add_left_cancel h)

theorem analyticAt_place (i : Fin m) (w : ℂ) : AnalyticAt ℂ (D.place i) w := by
  unfold place
  fun_prop

theorem deriv_place (i : Fin m) (w : ℂ) : deriv (D.place i) w = D.factor i := by
  have h : HasDerivAt (D.place i) (D.factor i * 1) w :=
    ((hasDerivAt_id w).const_mul (D.factor i)).const_add (D.point i)
  rw [h.deriv, mul_one]

theorem incoming_injective (i : Fin m) : Injective (D.incoming i) := fun z w h =>
  Subtype.ext (centred_injective (D.place_injective i
    (((D.centred_incoming i z).symm.trans (congrArg (fun x => centred x.1) h)).trans
      (D.centred_incoming i w))))

theorem isCollar_incoming (i : Fin m) (n : ℕ) (E : Set fullAnnulus) : IsCollar (n := n)
    (fun _ (x : D.region) => (planeI : TangentSpace (𝓡∂ 2) x →L[ℝ] _)) (fun _ => D.incoming i) E :=
  isCollar_of_analyticAt (D.centred_incoming i) (fun _ => D.analyticAt_place i _)
    (fun _ => (D.deriv_place i _).trans_ne (D.factor_ne_zero i)) (D.incoming_injective i) n E

theorem isCollar_outgoing (n : ℕ) (E : Set fullAnnulus) : IsCollar (n := n)
    (fun _ (x : D.region) => (planeI : TangentSpace (𝓡∂ 2) x →L[ℝ] _)) (fun _ => D.outgoing) E :=
  isCollar_of_analyticAt (f := D.outgoing) (G := id) (fun _ => rfl) (fun _ => analyticAt_id)
    (fun _ => (deriv_id _).trans_ne one_ne_zero)
    (fun _ _ h => Subtype.ext (congrArg (fun x : D.region => x.1) h)) n E

theorem norm_centred_incoming_sub (i : Fin m) (z : fullAnnulus) :
    ‖centred (D.incoming i z).1 - D.point i‖ = ‖D.factor i‖ * ‖centred z.1‖ := by
  rw [centred_incoming, place, add_sub_cancel_left, norm_mul]

variable {D} in
theorem exists_incoming_eq {i : Fin m} {x : D.region}
    (h : ‖centred x.1 - D.point i‖ < 8 * ‖D.factor i‖) : ∃ z, D.incoming i z = x := by
  let w : ℂ := (centred x.1 - D.point i) / D.factor i
  have hw : ‖w‖ = ‖centred x.1 - D.point i‖ / ‖D.factor i‖ := norm_div _ _
  have h8 : ‖w‖ < 8 := hw ▸ (div_lt_iff₀ (D.norm_factor_pos i)).2 h
  have h1 : 1 < ‖w‖ := hw ▸ (one_lt_div (D.norm_factor_pos i)).2 ((D.mem_region.1 x.2).2 i)
  obtain ⟨z, hz⟩ := exists_centred_eq h1 h8
  refine ⟨z, Subtype.ext (centred_injective ?_)⟩
  rw [centred_incoming, hz, place, mul_div_cancel₀ _ (D.factor_ne_zero i), add_sub_cancel]

theorem incoming_ne {i j : Fin m} (h : i ≠ j) (z w : fullAnnulus) :
    D.incoming i z ≠ D.incoming j w := fun e => by
  have h1 := D.norm_centred_incoming_sub i z
  have h2 := D.norm_centred_incoming_sub j w
  have h3 := norm_sub_le_norm_sub_add_norm_sub (D.point i) (centred (D.incoming i z).1) (D.point j)
  have h4 := D.le_norm_sub i j h
  have h5 := mul_lt_mul_of_pos_left (norm_centred_lt z) (D.norm_factor_pos i)
  have h6 := mul_lt_mul_of_pos_left (norm_centred_lt w) (D.norm_factor_pos j)
  rw [norm_sub_rev (D.point i) (centred _), h1, e, h2] at h3
  linarith

variable {D} in
/-- The length of an annulus is not negative. -/
theorem radius_le_radius {i : Fin m} {z w : fullAnnulus} (h : D.incoming i z = D.outgoing w) :
    ThinAnnulus.radius w ≤ ThinAnnulus.radius z := by
  have h1 : D.place i (centred z.1) = centred w.1 :=
    (D.centred_incoming i z).symm.trans (congrArg (fun x : D.region => centred x.1) h)
  have h2 := norm_add_le (D.point i) (D.factor i * centred z.1)
  have h3 := mul_le_mul_of_nonneg_right (D.norm_add_norm_le i) (norm_nonneg (centred z.1))
  have h4 := mul_le_mul_of_nonneg_left (one_lt_norm_centred z).le (norm_nonneg (D.point i))
  change ‖D.place i (centred z.1)‖ ≤ _ at h2
  rw [h1, norm_mul] at h2
  have h5 : ‖centred w.1‖ ≤ ‖centred z.1‖ := by linarith
  rwa [norm_centred, norm_centred] at h5

theorem continuous_centred_val : Continuous fun x : D.region => centred x.1 :=
  continuous_centred.comp continuous_subtype_val

theorem tendsto_incoming (i : Fin m) :
    Tendsto (D.incoming i) (comap ThinAnnulus.radius (𝓝[>] 1)) (cocompact D.region) := by
  have hp := D.norm_factor_pos i
  refine HalfDiscs.tendsto_cocompact_of_comp
    (F := fun x => ‖centred x.1 - D.point i‖ / ‖D.factor i‖) _
    ((D.continuous_centred_val.sub continuous_const).norm.div_const _) (fun x => ?_) fun z => ?_
  · exact ((one_lt_div hp).2 ((D.mem_region.1 x.2).2 i)).ne'
  · rw [norm_centred_incoming_sub, mul_div_cancel_left₀ _ hp.ne']
    exact norm_centred z.1

theorem tendsto_outgoing :
    Tendsto D.outgoing (comap ThinAnnulus.radius (𝓝[<] 8)) (cocompact D.region) :=
  HalfDiscs.tendsto_cocompact_of_comp (F := fun x => ‖centred x.1‖) _
    D.continuous_centred_val.norm (fun x => (D.mem_region.1 x.2).1.ne) fun z => norm_centred z.1

theorem isCompact_core : IsCompact ((⋃ i, D.incoming i '' {z | ThinAnnulus.radius z < 2}) ∪
    D.outgoing '' {z | 4 < ThinAnnulus.radius z})ᶜ := by
  let K : Set ℂ := Metric.closedBall 0 4 ∩ ⋂ i, {w | 2 * ‖D.factor i‖ ≤ ‖w - D.point i‖}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right <| isClosed_iInter fun i =>
    isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  have hι : IsInducing fun x : D.region => centred x.1 :=
    (Homeomorph.subRight (9 * Complex.I)).isInducing.comp
      (toComplex.toHomeomorph.isInducing.comp (.comp .subtypeVal .subtypeVal))
  have ho : IsOpen ((⋃ i, D.incoming i '' {z | ThinAnnulus.radius z < 2}) ∪
      D.outgoing '' {z | 4 < ThinAnnulus.radius z}) :=
    (isOpen_iUnion fun i => ((D.isCollar_incoming i 0 ∅).1.isOpenEmbedding
      (Classical.arbitrary _)).isOpenMap _ (isOpen_lt ThinAnnulus.continuous_radius
        continuous_const)).union (((D.isCollar_outgoing 0 ∅).1.isOpenEmbedding
      (Classical.arbitrary _)).isOpenMap _ (isOpen_lt continuous_const
        ThinAnnulus.continuous_radius))
  refine ((hι.isCompact_preimage_iff fun w hw => ?_).2 hK).of_isClosed_subset ho.isClosed_compl
    fun x hx => ⟨?_, mem_iInter.2 fun i => ?_⟩
  · have h4 : ‖w‖ ≤ 4 := mem_closedBall_zero_iff.1 hw.1
    have hc : centred (ofCentred w) = w := centred_ofCentred (h4.trans (by norm_num))
    refine ⟨⟨ofCentred w, D.mem_region.2 ?_⟩, hc⟩
    rw [hc]
    exact ⟨h4.trans_lt (by norm_num), fun i => (lt_mul_of_one_lt_left (D.norm_factor_pos i)
      one_lt_two).trans_le (mem_iInter.1 hw.2 i)⟩
  · refine mem_closedBall_zero_iff.2 (not_lt.1 fun h => hx (.inr ?_))
    have h' := h
    have h8 := (D.mem_region.1 x.2).1
    rw [norm_centred] at h h8
    exact ⟨⟨x.1, lt_trans (by norm_num) h, h8⟩, h, rfl⟩
  · change 2 * ‖D.factor i‖ ≤ ‖centred x.1 - D.point i‖
    refine not_lt.1 fun h => hx (.inl (mem_iUnion.2 ⟨i, ?_⟩))
    obtain ⟨z, rfl⟩ := exists_incoming_eq (h.trans (mul_lt_mul_of_pos_right (by norm_num)
      (D.norm_factor_pos i)))
    refine ⟨z, ?_, rfl⟩
    rw [norm_centred_incoming_sub, mul_comm, norm_centred] at h
    exact lt_of_mul_lt_mul_right h (norm_nonneg _)

/-- Every component has an incoming circle: the straight way to the nearest hole meets no other. -/
theorem exists_incoming_mem [NeZero m] (x : D.region) :
    ∃ i z, D.incoming i z ∈ connectedComponent x := by
  obtain ⟨i, hi⟩ := Finite.exists_min fun i : Fin m => ‖centred x.1 - D.point i‖
  let w := centred x.1
  by_cases hx : ‖w - D.point i‖ < 8 * ‖D.factor i‖
  · obtain ⟨z, hz⟩ := exists_incoming_eq hx
    exact ⟨i, z, hz ▸ mem_connectedComponent⟩
  have hp := D.norm_factor_pos i
  have hw : 0 < ‖w - D.point i‖ := (mul_pos (by norm_num) hp).trans_le (not_lt.1 hx)
  let r : ℝ := 2 * ‖D.factor i‖ / ‖w - D.point i‖
  have hr : r * ‖w - D.point i‖ = 2 * ‖D.factor i‖ := div_mul_cancel₀ _ hw.ne'
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := (div_le_one hw).2 (by linarith [not_lt.1 hx])
  let f (c : ℝ) : ℂ := D.point i + c * (w - D.point i)
  have hf1 (c : ℝ) (hc : c ∈ Icc r 1) : ‖f c - D.point i‖ = c * ‖w - D.point i‖ := by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hr0.trans_le hc.1).le]
  have hf2 (c : ℝ) (hc : c ∈ Icc r 1) : ‖w - f c‖ = (1 - c) * ‖w - D.point i‖ := by
    rw [show w - f c = ((1 - c : ℝ) : ℂ) * (w - D.point i) by push_cast; ring, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 hc.2)]
  have hf8 (c : ℝ) (hc : c ∈ Icc r 1) : ‖f c‖ < 8 := by
    have h1 := norm_add_le (((1 - c : ℝ) : ℂ) * D.point i) (c * w)
    rw [show ((1 - c : ℝ) : ℂ) * D.point i + c * w = f c by push_cast; ring, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 hc.2),
      Real.norm_of_nonneg (hr0.trans_le hc.1).le] at h1
    have h2 : ‖D.point i‖ ≤ 1 := by linarith [D.norm_add_norm_le i]
    have h3 := mul_lt_mul_of_pos_left (D.mem_region.1 x.2).1 (hr0.trans_le hc.1)
    have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hc.2)
    have h5 := hc.2
    change c * ‖w‖ < _ at h3
    linarith
  have hf (c : ℝ) (hc : c ∈ Icc r 1) : ofCentred (f c) ∈ D.region := by
    refine D.mem_region.2 ?_
    rw [centred_ofCentred ((hf8 c hc).le.trans (by norm_num))]
    refine ⟨hf8 c hc, fun j => ?_⟩
    have h1 : 2 * ‖D.factor i‖ ≤ c * ‖w - D.point i‖ :=
      hr.symm.trans_le (mul_le_mul_of_nonneg_right hc.1 hw.le)
    obtain rfl | hj := eq_or_ne i j
    · rw [hf1 c hc]
      linarith
    · by_contra! h
      have h2 := norm_sub_le_norm_sub_add_norm_sub w (f c) (D.point j)
      have h3 := norm_sub_le_norm_sub_add_norm_sub (D.point i) (f c) (D.point j)
      rw [norm_sub_rev (D.point i) (f c), hf1 c hc] at h3
      rw [hf2 c hc] at h2
      have h4 : ‖w - D.point i‖ ≤ ‖w - D.point j‖ := hi j
      have h5 := D.le_norm_sub i j hj
      have h6 := D.norm_factor_pos j
      linarith
  let g (c : Icc r 1) : D.region := ⟨ofCentred (f c), hf c c.2⟩
  have hg : Continuous g := (continuous_ofCentred.comp (by fun_prop)).subtype_mk _
  have hg1 : g ⟨1, hr1, le_rfl⟩ = x := Subtype.ext (by
    rw [show (g ⟨1, hr1, le_rfl⟩).1 = ofCentred (f 1) from rfl,
      show f 1 = w by simp [f], ofCentred_centred])
  obtain ⟨z, hz⟩ := exists_incoming_eq (i := i) (x := g ⟨r, le_rfl, hr1⟩) (by
    rw [centred_ofCentred ((hf8 r ⟨le_rfl, hr1⟩).le.trans (by norm_num)), hf1 r ⟨le_rfl, hr1⟩, hr]
    linarith)
  have := Subtype.preconnectedSpace (isPreconnected_Icc (a := r) (b := 1))
  exact ⟨i, z, hz ▸ (isPreconnected_range hg).subset_connectedComponent ⟨_, hg1⟩ ⟨_, rfl⟩⟩

theorem iUnion_eq {k : ℕ} (f : Fin k ⊕ Fin 0 → Set D.region) :
    ⋃ i, f i = ⋃ i, f (.inl i) := by
  rw [iUnion_sum, iUnion_of_empty fun i : Fin 0 => f (.inr i), union_empty]

/-- The disc with round holes as a surface from circles to a circle. -/
def family (L : Type u) [NeZero m] (n : ℕ) :
    OpenClosedFamily (⟨m, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary L)
      ⟨1, 0, Fin.elim0, Fin.elim0⟩ n :=
  have := borderedRiemannSurface_opens D.region
  have := D.isEmpty_boundary
  { carrier := D.region
    J := fun _ _ => planeI
    isComplexFamily := isComplexFamily_of_borderedRiemannSurface _ n
    incoming := fun
      | .inl i, _, z => D.incoming i z
      | .inr i, _, _ => i.elim0
    isCollar_incoming := fun
      | .inl i => D.isCollar_incoming i n _
      | .inr i => i.elim0
    tendsto_incoming := fun
      | .inl i, _ => D.tendsto_incoming i
      | .inr i, _ => i.elim0
    incoming_ne := fun
      | .inl _, .inl _, h, _, z, w => D.incoming_ne (fun e => h (congrArg Sum.inl e)) z w
      | .inr i, _, _, _, _, _ => i.elim0
      | .inl _, .inr i, _, _, _, _ => i.elim0
    outgoing := fun
      | .inl _, _, z => D.outgoing z
      | .inr i, _, _ => i.elim0
    isCollar_outgoing := fun
      | .inl _ => D.isCollar_outgoing n _
      | .inr i => i.elim0
    tendsto_outgoing := fun
      | .inl _, _ => D.tendsto_outgoing
      | .inr i, _ => i.elim0
    outgoing_ne := fun
      | .inl _, .inl _, h => absurd (congrArg Sum.inl (Subsingleton.elim (α := Fin 1) _ _)) h
      | .inr i, _, _ => i.elim0
      | .inl _, .inr i, _ => i.elim0
    radius_le_radius := fun
      | .inl _, .inl _, _, _, _, h => D.radius_le_radius h
      | .inr i, _, _, _, _, _ => i.elim0
      | .inl _, .inr i, _, _, _, _ => i.elim0
    isCompact_core := fun _ => (congrArg₂ (fun s t => IsCompact (s ∪ t)ᶜ) (D.iUnion_eq _)
      ((D.iUnion_eq _).trans (iSup_unique (ι := Fin 1) _))).mpr D.isCompact_core
    nonempty_boundary := fun _ x => .inr (D.exists_incoming_mem x)
    label := isEmptyElim
    isLocallyConstant_label := IsLocallyConstant.of_discrete _
    label_incoming := fun i => i.elim0
    label_outgoing := fun i => i.elim0 }

section Gluing

variable (E : RoundHoles 1)

/-- The holes after a disc with one hole is glued to the outer circle. -/
def comp : RoundHoles m where
  point i := E.place 0 (D.point i)
  factor i := E.factor 0 * D.factor i
  factor_ne_zero i := mul_ne_zero (E.factor_ne_zero 0) (D.factor_ne_zero i)
  norm_add_norm_le i := by
    have h1 := norm_add_le (E.point 0) (E.factor 0 * D.point i)
    have h2 := mul_le_mul_of_nonneg_left (D.norm_add_norm_le i) (norm_nonneg (E.factor 0))
    have h3 := E.norm_add_norm_le 0
    rw [norm_mul] at h1
    rw [place, norm_mul]
    linarith
  le_norm_sub i j h := by
    have h1 := mul_le_mul_of_nonneg_left (D.le_norm_sub i j h) (norm_nonneg (E.factor 0))
    rw [place, place, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, norm_mul, norm_mul]
    linarith

theorem comp_point (i : Fin m) : (D.comp E).point i = E.place 0 (D.point i) := rfl

theorem comp_factor (i : Fin m) : (D.comp E).factor i = E.factor 0 * D.factor i := rfl

theorem place_comp (i : Fin m) (w : ℂ) : (D.comp E).place i w = E.place 0 (D.place i w) := by
  simp only [place, comp_point, comp_factor]
  ring

theorem place_mem_comp (x : D.region) :
    ofCentred (E.place 0 (centred x.1)) ∈ (D.comp E).region := by
  have hx := D.mem_region.1 x.2
  have h := norm_place_lt (D := E) (i := 0) hx.1
  refine (D.comp E).mem_region.2 ?_
  rw [centred_ofCentred (h.le.trans (by norm_num))]
  refine ⟨h, fun i => ?_⟩
  rw [comp_point, comp_factor, place, place, add_sub_add_left_eq_sub, ← mul_sub, norm_mul,
    norm_mul]
  exact mul_lt_mul_of_pos_left (hx.2 i) (E.norm_factor_pos 0)

/-- The first surface as a part of the glued one. -/
def first (x : D.region) : (D.comp E).region :=
  ⟨ofCentred (E.place 0 (centred x.1)), D.place_mem_comp E x⟩

theorem centred_first (x : D.region) : centred (D.first E x).1 = E.place 0 (centred x.1) :=
  centred_ofCentred ((norm_place_lt (D.mem_region.1 x.2).1).le.trans (by norm_num))

theorem region_le_comp : E.region ≤ (D.comp E).region := fun x hx => by
  have hx := E.mem_region.1 hx
  refine (D.comp E).mem_region.2 ⟨hx.1, fun i => ?_⟩
  have h1 := norm_sub_le_norm_sub_add_norm_sub (centred x) ((D.comp E).point i) (E.point 0)
  have h2 := mul_le_mul_of_nonneg_left (D.norm_add_norm_le i) (norm_nonneg (E.factor 0))
  have h3 := hx.2 0
  rw [comp_point, place, add_sub_cancel_left, norm_mul] at h1
  rw [comp_point, comp_factor, place, norm_mul]
  linarith

/-- The second surface as a part of the glued one. -/
def second (x : E.region) : (D.comp E).region := ⟨x.1, D.region_le_comp E x.2⟩

variable (L : Type u) [NeZero m] (n : ℕ)

/-- A disc with one hole is glued to the outer circle of a disc with holes. -/
theorem isComposite : (D.family L n).IsComposite (E.family L n) ((D.comp E).family L n)
    (fun _ => D.first E) fun _ => D.second E where
  left := by
    have h := isEmbeddingFamily_of_analyticAt (f := D.first E) D.isEmpty_boundary
      (D.centred_first E) (fun _ => E.analyticAt_place 0 _)
      (fun _ => (E.deriv_place 0 _).trans_ne (E.factor_ne_zero 0)) (fun x y h => ?_) n
    · exact isEmbedding_of_isEmpty h.1 D.isEmpty_boundary fun _ => h.2
    · exact Subtype.ext (centred_injective (E.place_injective 0 (((D.centred_first E x).symm.trans
        (congrArg (fun x => centred x.1) h)).trans (D.centred_first E y))))
  right := by
    have h := isEmbeddingFamily_of_analyticAt (f := D.second E) (G := id) E.isEmpty_boundary
      (fun _ => rfl) (fun _ => analyticAt_id) (fun _ => (deriv_id _).trans_ne one_ne_zero)
      (fun _ _ h => Subtype.ext (congrArg (fun x : (D.comp E).region => x.1) h)) n
    exact isEmbedding_of_isEmpty h.1 E.isEmpty_boundary fun _ => h.2
  mem_range _ z := by
    have hz := (D.comp E).mem_region.1 z.2
    by_cases h : ‖E.factor 0‖ < ‖centred z.1 - E.point 0‖
    · exact .inr ⟨⟨z.1, E.mem_region.2 ⟨hz.1, fun i => Subsingleton.elim 0 i ▸ h⟩⟩, rfl⟩
    let w : ℂ := (centred z.1 - E.point 0) / E.factor 0
    have hw : E.place 0 w = centred z.1 := by
      rw [place, mul_div_cancel₀ _ (E.factor_ne_zero 0), add_sub_cancel]
    have h1 : ‖w‖ ≤ 1 := (norm_div _ _).trans_le ((div_le_one (E.norm_factor_pos 0)).2 (not_lt.1 h))
    have hc : centred (ofCentred w) = w := centred_ofCentred (h1.trans (by norm_num))
    refine .inl ⟨⟨ofCentred w, D.mem_region.2 ?_⟩, Subtype.ext (centred_injective ?_)⟩
    · rw [hc]
      refine ⟨h1.trans_lt (by norm_num), fun i => ?_⟩
      have h2 := hz.2 i
      rw [← hw, comp_point, comp_factor, place, place, add_sub_add_left_eq_sub, ← mul_sub, norm_mul,
        norm_mul] at h2
      exact lt_of_mul_lt_mul_left h2 (norm_nonneg _)
    · rw [centred_first, hc, hw]
  eq_iff _ x y := by
    refine ⟨fun h => ?_, ?_⟩
    · have h1 : E.place 0 (centred x.1) = centred y.1 :=
        (D.centred_first E x).symm.trans (congrArg (fun x => centred x.1) h)
      have h2 := (E.mem_region.1 y.2).2 0
      rw [← h1, place, add_sub_cancel_left, norm_mul] at h2
      have h3 := (lt_mul_iff_one_lt_right (E.norm_factor_pos 0)).1 h2
      have h8 := (D.mem_region.1 x.2).1
      rw [norm_centred] at h3 h8
      exact ⟨.inl (0 : Fin 1), ⟨x.1, h3, h8⟩, rfl, Subtype.ext (centred_injective
        ((E.centred_incoming 0 _).trans h1))⟩
    · rintro ⟨k | k, z, rfl, rfl⟩
      · obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        rfl
      · exact k.elim0
  incoming k _ z := by
    obtain k | k := k
    · exact Subtype.ext (congrArg ofCentred ((D.place_comp E k _).trans
        (congrArg (E.place 0) (D.centred_incoming k z).symm)))
    · exact k.elim0
  outgoing k _ z := by
    obtain k | k := k
    · rfl
    · exact k.elim0

end Gluing

end RoundHoles

end FurtherNotions.OpenClosedModuli

end
