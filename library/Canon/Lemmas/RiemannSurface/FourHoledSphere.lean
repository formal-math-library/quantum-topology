import Canon.Lemmas.RiemannSurface.Bordered
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The sphere minus four discs

The closed unit disc without three open discs of radius `1/8` around `-1/2`, `0` and `1/2` is a
compact connected Riemann surface with boundary, with four boundary circles. Away from the circles
the chart is a translation into the upper half-plane; near a circle it is the coordinate in which
the circle is the unit circle and the surface lies inside, followed by a Cayley transform. The
speed of a loop round a circle is computed up to a positive factor.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.Models.FourHoledSphere

open EuclideanHalfSpace BorderedRiemannSurface

/-- The centres of the four circles, the last being the outer one. -/
def centre : Fin 4 → ℝ := ![-(1 / 2), 0, 1 / 2, 0]

/-- The radii of the four circles. -/
def radius : Fin 4 → ℝ := ![1 / 8, 1 / 8, 1 / 8, 1]

/-- `1` for the outer circle, whose counterclockwise sense has the surface on its left, and `-1`
for the three inner ones. -/
def sense : Fin 4 → ℝ := ![-1, -1, -1, 1]

theorem radius_pos (k : Fin 4) : 0 < radius k := by
  fin_cases k <;> norm_num [radius]

/-- The signed distance to the circle `k`, non-negative on the side of the surface. -/
def gap (k : Fin 4) (z : ℂ) : ℝ := sense k * (radius k - ‖z - centre k‖)

theorem continuous_gap (k : Fin 4) : Continuous (gap k) :=
  continuous_const.mul (continuous_const.sub (continuous_id.sub continuous_const).norm)

/-- The disc without three discs, as a set. -/
def dom : Set ℂ := {z | ∀ k, 0 ≤ gap k z}

theorem mem_dom_iff {z : ℂ} : z ∈ dom ↔ ‖z‖ ≤ 1 ∧ 1 / 8 ≤ ‖z + 1 / 2‖ ∧ 1 / 8 ≤ ‖z‖ ∧
    1 / 8 ≤ ‖z - 1 / 2‖ := by
  simp [dom, gap, Fin.forall_fin_succ, sense, radius, centre]
  constructor <;> rintro ⟨a, b, c, d⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> assumption

theorem norm_sub_centre {z : ℂ} {k : Fin 4} (h : gap k z = 0) : ‖z - centre k‖ = radius k := by
  have h' : radius k - ‖z - centre k‖ = 0 := by
    refine (mul_eq_zero.1 h).resolve_left ?_
    fin_cases k <;> norm_num [sense]
  linarith

theorem eq_of_norm_sub_centre {z : ℂ} {j k : Fin 4} (hj : gap j z = 0) (hk : gap k z = 0) :
    j = k := by
  have key : ∀ i l : Fin 4, i < l → gap i z = 0 → gap l z = 0 → False := by
    intro i l hil hi hl
    have hd : |centre l - centre i| ≤ radius i + radius l := by
      rw [← norm_sub_centre hi, ← norm_sub_centre hl]
      have h := norm_sub_le (z - centre i) (z - centre l)
      rwa [show z - (centre i : ℂ) - (z - centre l) = ((centre l - centre i : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs] at h
    have hn : radius l ≤ radius i + |centre l - centre i| := by
      rw [← norm_sub_centre hi, ← norm_sub_centre hl]
      have h := norm_sub_le (z - centre i) ((centre l - centre i : ℝ) : ℂ)
      rwa [show z - (centre i : ℂ) - ((centre l - centre i : ℝ) : ℂ) = z - centre l by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs] at h
    fin_cases i <;> fin_cases l <;> norm_num [radius, centre] at *
  rcases lt_trichotomy j k with h | h | h
  exacts [(key _ _ h hj hk).elim, h, (key _ _ h hk hj).elim]

theorem ne_centre {z : ℂ} (hz : z ∈ dom) (k : Fin 4) : z ≠ centre k := by
  rintro rfl
  obtain ⟨-, h0, h1, h2⟩ := mem_dom_iff.1 hz
  fin_cases k <;> norm_num [centre] at *

/-- The coordinate in which the circle `k` is the unit circle and the surface lies inside. -/
def toDisc (k : Fin 4) (z : ℂ) : ℂ :=
  if k = 3 then z else (radius k : ℂ) / (z - centre k)

/-- The inverse of `toDisc k`. -/
def fromDisc (k : Fin 4) (w : ℂ) : ℂ :=
  if k = 3 then w else (centre k : ℂ) + (radius k : ℂ) / w

theorem fromDisc_toDisc {k : Fin 4} {z : ℂ} (hz : z ≠ centre k) :
    fromDisc k (toDisc k z) = z := by
  unfold fromDisc toDisc
  split_ifs with h
  · rfl
  · rw [div_div_cancel₀ (by exact_mod_cast (radius_pos k).ne')]
    ring

theorem toDisc_fromDisc {k : Fin 4} {w : ℂ} (hw : w ≠ 0) :
    toDisc k (fromDisc k w) = w ∧ fromDisc k w ≠ centre k := by
  unfold fromDisc toDisc
  split_ifs with h
  · subst h
    exact ⟨rfl, by simpa [centre] using hw⟩
  · have hr : (radius k : ℂ) ≠ 0 := by exact_mod_cast (radius_pos k).ne'
    rw [add_sub_cancel_left, div_div_cancel₀ hr]
    exact ⟨rfl, by simpa using div_ne_zero hr hw⟩

theorem toDisc_ne_zero {k : Fin 4} {z : ℂ} (hz : z ≠ centre k) : toDisc k z ≠ 0 := by
  unfold toDisc
  split_ifs with h
  · subst h
    simpa [centre] using hz
  · exact div_ne_zero (by exact_mod_cast (radius_pos k).ne') (sub_ne_zero.2 hz)

theorem sense_eq (k : Fin 4) : sense k = if k = 3 then 1 else -1 := by
  fin_cases k <;> simp [sense]

theorem gap_iff {k : Fin 4} {z : ℂ} (hz : z ≠ centre k) :
    (0 ≤ gap k z ↔ ‖toDisc k z‖ ≤ 1) ∧ (gap k z = 0 ↔ ‖toDisc k z‖ = 1) := by
  have hpos : 0 < ‖z - centre k‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  unfold gap toDisc
  rw [sense_eq]
  split_ifs with h
  · subst h
    simp [radius, centre]
    exact ⟨fun e => by linarith, fun e => by linarith⟩
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (radius_pos k),
      div_le_one hpos, div_eq_one_iff_eq hpos.ne']
    exact ⟨⟨fun e => by linarith, fun e => by linarith⟩,
      ⟨fun e => by linarith, fun e => by linarith⟩⟩

/-! ### The Cayley transforms -/

/-- `1` or `-1`: the point of the circle opposite to the one left out of a chart. -/
def pm (b : Bool) : ℂ := if b then 1 else -1

theorem pm_mul_self (b : Bool) : pm b * pm b = 1 := by cases b <;> simp [pm]

theorem norm_pm (b : Bool) : ‖pm b‖ = 1 := by cases b <;> simp [pm]

/-- The Cayley transform of the disc onto the upper half-plane which omits `-pm b`. -/
def cay (b : Bool) (w : ℂ) : ℂ := Complex.I * (1 - pm b * w) / (1 + pm b * w)

/-- The inverse of `cay b`. -/
def uncay (b : Bool) (ζ : ℂ) : ℂ := pm b * (Complex.I - ζ) / (Complex.I + ζ)

theorem one_add_ne_zero {b : Bool} {w : ℂ} (hw : w ≠ -pm b) : 1 + pm b * w ≠ 0 := fun h => hw <| by
  linear_combination pm b * h - w * pm_mul_self b

theorem uncay_cay {b : Bool} {w : ℂ} (hw : w ≠ -pm b) :
    uncay b (cay b w) = w ∧ cay b w ≠ -Complex.I := by
  have h := one_add_ne_zero hw
  have h2 : Complex.I + cay b w = 2 * Complex.I / (1 + pm b * w) := by
    rw [cay]; field_simp; ring
  refine ⟨?_, fun e => ?_⟩
  · rw [uncay, h2, cay]
    field_simp
    linear_combination (2 * w) * pm_mul_self b
  · rw [e, add_neg_cancel] at h2
    exact div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) h h2.symm

theorem cay_uncay {b : Bool} {ζ : ℂ} (hζ : ζ ≠ -Complex.I) :
    cay b (uncay b ζ) = ζ ∧ uncay b ζ ≠ -pm b := by
  have h : Complex.I + ζ ≠ 0 := fun e => hζ (by linear_combination e)
  have h1 : pm b * uncay b ζ = (Complex.I - ζ) / (Complex.I + ζ) := by
    rw [uncay, mul_div_assoc', ← mul_assoc, pm_mul_self, one_mul]
  refine ⟨?_, fun e => ?_⟩
  · rw [cay, h1]
    field_simp
    ring
  · have : (Complex.I - ζ) / (Complex.I + ζ) = -1 := by rw [← h1, e, mul_neg, pm_mul_self]
    rw [div_eq_iff h] at this
    exact mul_ne_zero two_ne_zero Complex.I_ne_zero (by linear_combination this)

theorem norm_uncay {b : Bool} {ζ : ℂ} (hζ : ζ ≠ -Complex.I) :
    (‖uncay b ζ‖ ≤ 1 ↔ 0 ≤ ζ.im) ∧ (‖uncay b ζ‖ = 1 ↔ ζ.im = 0) := by
  have h : 0 < ‖Complex.I + ζ‖ := norm_pos_iff.2 fun e => hζ (by linear_combination e)
  have hs : ‖Complex.I + ζ‖ ^ 2 - ‖Complex.I - ζ‖ ^ 2 = 4 * ζ.im := by
    rw [Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply]
    ring
  rw [uncay, norm_div, norm_mul, norm_pm, one_mul, div_le_one h, div_eq_one_iff_eq h.ne']
  have h0 := norm_nonneg (Complex.I - ζ)
  refine ⟨⟨fun e => ?_, fun e => ?_⟩, ⟨fun e => ?_, fun e => ?_⟩⟩
  · nlinarith
  · nlinarith
  · rw [e] at hs; linarith
  · nlinarith

theorem im_cay {b : Bool} {w : ℂ} (hw : w ≠ -pm b) :
    (0 ≤ (cay b w).im ↔ ‖w‖ ≤ 1) ∧ ((cay b w).im = 0 ↔ ‖w‖ = 1) := by
  obtain ⟨e, hne⟩ := uncay_cay hw
  have h := norm_uncay (b := b) hne
  rw [e] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem uncay_ne_zero {b : Bool} {ζ : ℂ} (h : ζ ≠ -Complex.I) (h' : ζ ≠ Complex.I) :
    uncay b ζ ≠ 0 := by
  refine div_ne_zero (mul_ne_zero ?_ (sub_ne_zero.2 h'.symm)) fun e => h (by linear_combination e)
  intro e
  simpa [e] using norm_pm b

/-! ### The charts -/

/-- The coordinate of the chart `i`. -/
def coord : Option (Fin 4 × Bool) → ℂ → ℂ
  | none, z => z + 2 * Complex.I
  | some (k, b), z => cay b (toDisc k z)

/-- The inverse of the coordinate of the chart `i`. -/
def coordInv : Option (Fin 4 × Bool) → ℂ → ℂ
  | none, ζ => ζ - 2 * Complex.I
  | some (k, b), ζ => fromDisc k (uncay b ζ)

/-- Where the chart `i` lives in the plane. -/
def coordSource : Option (Fin 4 × Bool) → Set ℂ
  | none => {z | ∀ k, 0 < gap k z}
  | some (k, b) => {z | (∀ j, j ≠ k → 0 < gap j z) ∧ z ≠ centre k ∧ toDisc k z ≠ -pm b}

/-- Where the inverse coordinate of the chart `i` is holomorphic. -/
def coordTarget : Option (Fin 4 × Bool) → Set ℂ
  | none => univ
  | some _ => {ζ | ζ ≠ -Complex.I ∧ ζ ≠ Complex.I}

theorem differentiableOn_toDisc (k : Fin 4) :
    DifferentiableOn ℂ (toDisc k) {z | z ≠ centre k} := by
  unfold toDisc
  split_ifs with h
  · exact differentiableOn_id
  · intro z hz
    have hz' : z - (centre k : ℂ) ≠ 0 := sub_ne_zero.2 hz
    exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := assumption))

theorem differentiableOn_fromDisc (k : Fin 4) :
    DifferentiableOn ℂ (fromDisc k) {w | w ≠ 0} := by
  unfold fromDisc
  split_ifs with h
  · exact differentiableOn_id
  · intro z hz
    have hz' : z ≠ 0 := hz
    exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := assumption))

theorem differentiableAt_cay {b : Bool} {w : ℂ} (hw : w ≠ -pm b) :
    DifferentiableAt ℂ (cay b) w :=
  (((differentiableAt_id.const_mul _).const_sub 1).const_mul _).div
    ((differentiableAt_id.const_mul _).const_add 1) (one_add_ne_zero hw)

theorem isOpen_coordSource (i : Option (Fin 4 × Bool)) : IsOpen (coordSource i) := by
  rcases i with _ | ⟨k, b⟩
  · rw [show coordSource none = ⋂ k, {z | 0 < gap k z} by ext; simp [coordSource]]
    exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (continuous_gap k)
  · rw [show coordSource (some (k, b)) = (⋂ j ∈ {j | j ≠ k}, {z | 0 < gap j z}) ∩
        ({z | z ≠ centre k} ∩ toDisc k ⁻¹' {-pm b}ᶜ) by ext; simp [coordSource]]
    refine IsOpen.inter (Set.Finite.isOpen_biInter (Set.toFinite _) fun j _ =>
      isOpen_lt continuous_const (continuous_gap j)) ?_
    exact (differentiableOn_toDisc k).continuousOn.isOpen_inter_preimage isOpen_ne
      isOpen_compl_singleton

theorem isOpen_coordTarget (i : Option (Fin 4 × Bool)) : IsOpen (coordTarget i) := by
  rcases i with _ | p
  · exact isOpen_univ
  · exact isOpen_ne.inter isOpen_ne

theorem differentiableOn_coord (i : Option (Fin 4 × Bool)) :
    DifferentiableOn ℂ (coord i) (coordSource i) := by
  rcases i with _ | ⟨k, b⟩
  · exact differentiableOn_id.add_const _
  · exact fun z hz => ((differentiableAt_cay hz.2.2).comp_differentiableWithinAt z
      ((differentiableOn_toDisc k z hz.2.1).mono fun x hx => hx.2.1))

theorem differentiableOn_coordInv (i : Option (Fin 4 × Bool)) :
    DifferentiableOn ℂ (coordInv i) (coordTarget i) := by
  rcases i with _ | ⟨k, b⟩
  · exact differentiableOn_id.sub_const _
  · refine (differentiableOn_fromDisc k).comp ?_ fun ζ hζ => uncay_ne_zero hζ.1 hζ.2
    exact fun ζ hζ => (((differentiableAt_id.const_sub _).const_mul _).div
      (differentiableAt_id.const_add _) fun e => hζ.1 (by linear_combination e)).differentiableWithinAt

theorem coord_spec {i : Option (Fin 4 × Bool)} {z : ℂ} (hz : z ∈ dom) (hi : z ∈ coordSource i) :
    0 ≤ (coord i z).im ∧ coord i z ∈ coordTarget i ∧ coordInv i (coord i z) = z := by
  rcases i with _ | ⟨k, b⟩
  · refine ⟨?_, trivial, by simp [coord, coordInv]⟩
    have h1 := (mem_dom_iff.1 hz).1
    have h2 := abs_le.1 (Complex.abs_im_le_norm z)
    simp [coord]
    linarith
  · obtain ⟨hu, hne⟩ := uncay_cay hi.2.2
    refine ⟨(im_cay hi.2.2).1.2 ((gap_iff hi.2.1).1.1 (hz k)), ⟨hne, fun e => ?_⟩, ?_⟩
    · rw [show cay b (toDisc k z) = Complex.I from e] at hu
      exact toDisc_ne_zero hi.2.1 (by rw [← hu]; simp [uncay])
    · simp only [coord, coordInv, hu, fromDisc_toDisc hi.2.1]

theorem coordInv_spec {i : Option (Fin 4 × Bool)} {ζ : ℂ} (h0 : 0 ≤ ζ.im) (hζ : ζ ∈ coordTarget i)
    (hi : coordInv i ζ ∈ coordSource i) :
    coordInv i ζ ∈ dom ∧ coord i (coordInv i ζ) = ζ := by
  rcases i with _ | ⟨k, b⟩
  · exact ⟨fun k => (hi k).le, by simp [coord, coordInv]⟩
  · obtain ⟨hd, hc⟩ := toDisc_fromDisc (k := k) (uncay_ne_zero (b := b) hζ.1 hζ.2)
    refine ⟨fun j => ?_, by simp only [coord, coordInv, hd, (cay_uncay hζ.1).1]⟩
    by_cases hj : j = k
    · subst hj
      refine (gap_iff hi.2.1).1.2 ?_
      show ‖toDisc j (fromDisc j (uncay b ζ))‖ ≤ 1
      rw [hd]
      exact (norm_uncay hζ.1).1.2 h0
    · exact (hi.1 j hj).le

/-- The sphere minus four discs. -/
def Surface : Type := dom

instance : TopologicalSpace Surface := inferInstanceAs (TopologicalSpace dom)

instance : T2Space Surface := inferInstanceAs (T2Space dom)

/-- The point of the plane of a point of the surface. -/
def val (z : Surface) : ℂ := Subtype.val (p := (· ∈ dom)) z

theorem val_mem (z : Surface) : val z ∈ dom := Subtype.property (p := (· ∈ dom)) z

theorem isEmbedding_val : IsEmbedding val := IsEmbedding.subtypeVal

instance : CompactSpace Surface := by
  refine isCompact_iff_compactSpace.1 (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
  · rw [show dom = ⋂ k, gap k ⁻¹' Ici 0 by ext; simp [dom]]
    exact isClosed_iInter fun k => isClosed_Ici.preimage (continuous_gap k)
  · exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset fun z hz => by
      simpa using (mem_dom_iff.1 hz).1

/-- A point, namely `i`. -/
def basePoint : Surface := ⟨Complex.I, mem_dom_iff.2 ⟨by simp, by
    have := Complex.abs_im_le_norm (Complex.I + 1 / 2); simp at this ⊢; linarith, by norm_num, by
    have := Complex.abs_im_le_norm (Complex.I - 1 / 2); simp at this ⊢; linarith⟩⟩

theorem continuous_toComplex : Continuous toComplex := by
  have h : ∀ i, Continuous fun v : EuclideanHalfSpace 2 => v.val i := fun i =>
    (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
  exact Complex.equivRealProdCLM.symm.continuous.comp ((h 1).prodMk (h 0))

/-- The point with coordinate `v` in the chart `i`, the base point where there is none. -/
def pointOf (i : Option (Fin 4 × Bool)) (v : EuclideanHalfSpace 2) : Surface :=
  haveI := Classical.propDecidable (coordInv i (toComplex v) ∈ dom)
  if h : coordInv i (toComplex v) ∈ dom then ⟨_, h⟩ else basePoint

theorem val_pointOf {i : Option (Fin 4 × Bool)} {v : EuclideanHalfSpace 2}
    (h : coordInv i (toComplex v) ∈ dom) : val (pointOf i v) = coordInv i (toComplex v) := by
  unfold pointOf
  exact congrArg val (dif_pos h)

theorem toComplex_im_nonneg (v : EuclideanHalfSpace 2) : 0 ≤ (toComplex v).im := v.2

/-- The charts of the sphere minus four discs. -/
def chart (i : Option (Fin 4 × Bool)) : OpenPartialHomeomorph Surface (EuclideanHalfSpace 2) where
  toFun z := ofComplex (coord i (val z))
  invFun := pointOf i
  source := val ⁻¹' coordSource i
  target := toComplex ⁻¹' (coordTarget i ∩ coordInv i ⁻¹' coordSource i)
  map_source' z hz := by
    obtain ⟨h0, ht, he⟩ := coord_spec (val_mem z) hz
    rw [mem_preimage, toComplex_ofComplex h0]
    exact ⟨ht, by rw [mem_preimage, he]; exact hz⟩
  map_target' v hv := by
    rw [mem_preimage, val_pointOf (coordInv_spec (toComplex_im_nonneg v) hv.1 hv.2).1]
    exact hv.2
  left_inv' z hz := by
    obtain ⟨h0, -, he⟩ := coord_spec (val_mem z) hz
    refine isEmbedding_val.injective ?_
    rw [val_pointOf (by rw [toComplex_ofComplex h0, he]; exact val_mem z), toComplex_ofComplex h0,
      he]
  right_inv' v hv := by
    obtain ⟨hd, he⟩ := coordInv_spec (toComplex_im_nonneg v) hv.1 hv.2
    rw [val_pointOf hd, he, ofComplex_toComplex]
  open_source := (isOpen_coordSource i).preimage isEmbedding_val.continuous
  open_target := ((differentiableOn_coordInv i).continuousOn.isOpen_inter_preimage
    (isOpen_coordTarget i) (isOpen_coordSource i)).preimage continuous_toComplex
  continuousOn_toFun := continuous_ofComplex.comp_continuousOn
    ((differentiableOn_coord i).continuousOn.comp isEmbedding_val.continuous.continuousOn
      fun _ h => h)
  continuousOn_invFun := by
    refine isEmbedding_val.isInducing.continuousOn_iff.2 ?_
    refine (((differentiableOn_coordInv i).continuousOn.comp continuous_toComplex.continuousOn
      fun v hv => hv.1)).congr fun v hv => ?_
    exact val_pointOf (coordInv_spec (toComplex_im_nonneg v) hv.1 hv.2).1

open Classical in
/-- The chart around a point: that of its circle if it lies on one, the translation otherwise. -/
def chartIndex (z : ℂ) : Option (Fin 4 × Bool) :=
  if h : ∃ k, gap k z = 0 then some (h.choose, decide (0 ≤ (toDisc h.choose z).re)) else none

theorem chartIndex_of_gap {z : ℂ} {k : Fin 4} (hk : gap k z = 0) :
    chartIndex z = some (k, decide (0 ≤ (toDisc k z).re)) := by
  have h : ∃ k, gap k z = 0 := ⟨k, hk⟩
  rw [chartIndex, dif_pos h, eq_of_norm_sub_centre h.choose_spec hk]

theorem chartIndex_eq_none {z : ℂ} (h : ∀ k, gap k z ≠ 0) : chartIndex z = none :=
  dif_neg fun ⟨k, hk⟩ => h k hk

theorem mem_coordSource_chartIndex (z : Surface) : val z ∈ coordSource (chartIndex (val z)) := by
  have hz := val_mem z
  by_cases h : ∃ k, gap k (val z) = 0
  · obtain ⟨k, hk⟩ := h
    rw [chartIndex_of_gap hk]
    refine ⟨fun j hj => (hz j).lt_of_ne fun e => hj (eq_of_norm_sub_centre e.symm hk),
      ne_centre hz k, fun e => ?_⟩
    by_cases hre : 0 ≤ (toDisc k (val z)).re
    · rw [decide_eq_true hre] at e
      rw [e] at hre
      norm_num [pm] at hre
    · rw [decide_eq_false hre] at e
      rw [e] at hre
      norm_num [pm] at hre
  · rw [chartIndex_eq_none fun k hk => h ⟨k, hk⟩]
    exact fun k => (hz k).lt_of_ne fun e => h ⟨k, e.symm⟩

instance : ChartedSpace (EuclideanHalfSpace 2) Surface where
  atlas := range chart
  chartAt z := chart (chartIndex (val z))
  mem_chart_source := mem_coordSource_chartIndex
  chart_mem_atlas z := ⟨_, rfl⟩

/-- Where the change from the chart `i` to the chart `j` is holomorphic. -/
def transDomain (i j : Option (Fin 4 × Bool)) : Set ℂ :=
  coordTarget i ∩ coordInv i ⁻¹' (coordSource i ∩ coordSource j)

theorem differentiableOn_trans (i j : Option (Fin 4 × Bool)) :
    DifferentiableOn ℂ (coord j ∘ coordInv i) (transDomain i j) :=
  (differentiableOn_coord j).comp ((differentiableOn_coordInv i).mono inter_subset_left)
    fun _ h => h.2.2

theorem isOpen_transDomain (i j : Option (Fin 4 × Bool)) : IsOpen (transDomain i j) :=
  (differentiableOn_coordInv i).continuousOn.isOpen_inter_preimage (isOpen_coordTarget i)
    ((isOpen_coordSource i).inter (isOpen_coordSource j))

theorem trans_spec {i j : Option (Fin 4 × Bool)} {v : EuclideanHalfSpace 2}
    (hv : v ∈ ((chart i).symm ≫ₕ chart j).source) :
    toComplex v ∈ transDomain i j ∧ 0 ≤ (coord j (coordInv i (toComplex v))).im ∧
      chart j ((chart i).symm v) = ofComplex (coord j (coordInv i (toComplex v))) := by
  rw [OpenPartialHomeomorph.trans_source] at hv
  obtain ⟨⟨ht, hs⟩, hj⟩ := hv
  have hd := (coordInv_spec (toComplex_im_nonneg v) ht hs).1
  have e : val ((chart i).symm v) = coordInv i (toComplex v) := val_pointOf hd
  have hj' : coordInv i (toComplex v) ∈ coordSource j := e ▸ hj
  refine ⟨⟨ht, hs, hj'⟩, (coord_spec hd hj').1, ?_⟩
  show ofComplex (coord j (val ((chart i).symm v))) = _
  rw [e]

/-- The complex coordinate of the model plane, as a linear map. -/
def planeCoord : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight Complex.I

theorem planeCoord_apply (w : EuclideanSpace ℝ (Fin 2)) : planeCoord w = ⟨w 1, w 0⟩ := by
  apply Complex.ext <;> simp [planeCoord]

instance : IsManifold (𝓡∂ 2) ∞ Surface := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  have hg : ContDiffOn ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) =>
      (WithLp.toLp 2 ![(coord j (coordInv i (planeCoord w))).im,
        (coord j (coordInv i (planeCoord w))).re] : EuclideanSpace ℝ (Fin 2)))
      (planeCoord ⁻¹' transDomain i j) := by
    have h : ContDiffOn ℝ ∞ (fun w => coord j (coordInv i (planeCoord w)))
        (planeCoord ⁻¹' transDomain i j) :=
      ((((differentiableOn_trans i j).contDiffOn (isOpen_transDomain i j))).restrict_scalars ℝ).comp
        planeCoord.contDiff.contDiffOn fun _ h => h
    exact (contDiffOn_piLp 2).2 <| Fin.forall_fin_two.2
      ⟨by simpa [Function.comp_def] using! (Complex.imCLM.contDiff.comp_contDiffOn h),
        by simpa [Function.comp_def] using! (Complex.reCLM.contDiff.comp_contDiffOn h)⟩
  intro w hw
  obtain ⟨hs, hr⟩ := hw
  have key : ∀ u ∈ (𝓡∂ 2).symm ⁻¹' ((chart i).symm ≫ₕ chart j).source ∩ range (𝓡∂ 2),
      planeCoord u ∈ transDomain i j ∧
        ((𝓡∂ 2) ∘ ((chart i).symm ≫ₕ chart j) ∘ (𝓡∂ 2).symm) u =
          (WithLp.toLp 2 ![(coord j (coordInv i (planeCoord u))).im,
            (coord j (coordInv i (planeCoord u))).re] : EuclideanSpace ℝ (Fin 2)) := by
    rintro u ⟨hu, hur⟩
    obtain ⟨h1, h2, h3⟩ := trans_spec hu
    have hv : toComplex ((𝓡∂ 2).symm u) = planeCoord u := by
      have h := (𝓡∂ 2).right_inv hur
      simp only [modelWithCornersEuclideanHalfSpace_toFun] at h
      rw [planeCoord_apply, toComplex, h]
    rw [hv] at h1 h2 h3
    refine ⟨h1, ?_⟩
    show (chart j ((chart i).symm ((𝓡∂ 2).symm u))).val = _
    rw [h3]
    exact PiLp.ext <| Fin.forall_fin_two.2
      ⟨by simpa using (ofComplex_val h2).1, by simpa using (ofComplex_val h2).2⟩
  exact (hg w (key w ⟨hs, hr⟩).1).mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (((isOpen_transDomain i j).preimage planeCoord.continuous).mem_nhds (key w ⟨hs, hr⟩).1))
    |>.congr (fun u hu => (key u hu).2) (key w ⟨hs, hr⟩).2

instance : BorderedRiemannSurface Surface where
  toIsManifold := inferInstance
  toT2Space := inferInstance
  isHolomorphicInside := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    refine isHolomorphicInside_of_eventuallyEq fun z hz hs => ⟨coord j ∘ coordInv i, ?_, ?_⟩
    · have h := (trans_spec hs).1
      rw [toComplex_ofComplex hz.le] at h
      exact (differentiableOn_trans i j).differentiableAt ((isOpen_transDomain i j).mem_nhds h)
    · filter_upwards [continuous_ofComplex.continuousAt.eventually
        (((chart i).symm ≫ₕ chart j).open_source.mem_nhds hs),
        Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with u hu hu0
      obtain ⟨-, h2, h3⟩ := trans_spec hu
      show toComplex (chart j ((chart i).symm (ofComplex u))) = _
      rw [h3, toComplex_ofComplex h2, toComplex_ofComplex hu0.le]
      rfl

/-! ### The boundary circles -/

theorem circle_mem_dom (k : Fin 4) (ζ : Circle) :
    (centre k : ℂ) + radius k * ζ ∈ dom ∧ gap k ((centre k : ℂ) + radius k * ζ) = 0 := by
  refine ⟨fun j => ?_, by simp [gap, abs_of_pos (radius_pos k), Circle.norm_coe]⟩
  have e : (centre k : ℂ) + radius k * ζ - centre j =
      ((centre k - centre j : ℝ) : ℂ) - -((radius k : ℂ) * ζ) := by push_cast; ring
  have h := abs_norm_sub_norm_le ((centre k - centre j : ℝ) : ℂ) (-((radius k : ℂ) * ζ))
  have h' := norm_sub_le ((centre k - centre j : ℝ) : ℂ) (-((radius k : ℂ) * ζ))
  rw [← e, norm_neg, norm_mul, Complex.norm_real, Complex.norm_real, Circle.norm_coe, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (radius_pos k)] at h h'
  rw [abs_le] at h
  unfold gap
  generalize ‖(centre k : ℂ) + radius k * ζ - centre j‖ = x at h h' ⊢
  fin_cases j <;> fin_cases k <;> norm_num [sense, radius, centre] at h h' ⊢ <;>
    linarith [h.1, h.2]

/-- The point `centre k + radius k * ζ` of the circle `k`. -/
def circlePoint (k : Fin 4) (ζ : Circle) : Surface := ⟨_, (circle_mem_dom k ζ).1⟩

theorem val_circlePoint (k : Fin 4) (ζ : Circle) :
    val (circlePoint k ζ) = (centre k : ℂ) + radius k * ζ :=
  rfl

theorem gap_circlePoint (k : Fin 4) (ζ : Circle) : gap k (val (circlePoint k ζ)) = 0 :=
  (circle_mem_dom k ζ).2

theorem circlePoint_injective :
    Function.Injective fun p : Fin 4 × Circle => circlePoint p.1 p.2 := by
  rintro ⟨j, ζ⟩ ⟨k, ξ⟩ h
  obtain rfl : j = k := eq_of_norm_sub_centre (gap_circlePoint j ζ)
    (by rw [show circlePoint j ζ = circlePoint k ξ from h]; exact gap_circlePoint k ξ)
  have h' : (centre j : ℂ) + radius j * ζ = centre j + radius j * ξ := congrArg val h
  exact Prod.ext rfl (Circle.ext (mul_left_cancel₀ (by exact_mod_cast (radius_pos j).ne')
    (add_left_cancel h')))

theorem continuous_circlePoint (k : Fin 4) : Continuous (circlePoint k) :=
  isEmbedding_val.continuous_iff.2
    (continuous_const.add (continuous_const.mul continuous_subtype_val))

theorem exists_circlePoint {z : Surface} {k : Fin 4} (h : gap k (val z) = 0) :
    ∃ ζ, circlePoint k ζ = z := by
  have hn : ‖(val z - centre k) / (radius k : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (radius_pos k),
      norm_sub_centre h, div_self (radius_pos k).ne']
  refine ⟨⟨_, mem_sphere_zero_iff_norm.2 hn⟩, isEmbedding_val.injective ?_⟩
  show (centre k : ℂ) + radius k * ((val z - centre k) / (radius k : ℂ)) = val z
  rw [mul_div_cancel₀ _ (by exact_mod_cast (radius_pos k).ne')]
  ring

theorem mem_boundary_iff (z : Surface) :
    z ∈ (𝓡∂ 2).boundary Surface ↔ ∃ k, gap k (val z) = 0 := by
  show (𝓡∂ 2).IsBoundaryPoint z ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  show 0 = (ofComplex (coord (chartIndex (val z)) (val z))).val 0 ↔ _
  have hs := mem_coordSource_chartIndex z
  obtain ⟨h0, -, -⟩ := coord_spec (val_mem z) hs
  rw [(ofComplex_val h0).1]
  constructor
  · intro e
    by_contra h
    rw [chartIndex_eq_none fun k hk => h ⟨k, hk⟩] at e
    have h1 := (mem_dom_iff.1 (val_mem z)).1
    have h2 := abs_le.1 (Complex.abs_im_le_norm (val z))
    simp [coord] at e
    linarith
  · rintro ⟨k, hk⟩
    rw [chartIndex_of_gap hk] at hs ⊢
    exact ((im_cay hs.2.2).2.2 ((gap_iff hs.2.1).2.1 hk)).symm

theorem boundary_eq : (𝓡∂ 2).boundary Surface = ⋃ k, range (circlePoint k) := by
  ext z
  rw [mem_boundary_iff, mem_iUnion]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, exists_circlePoint hk⟩
  · rintro ⟨k, ζ, rfl⟩
    exact ⟨k, gap_circlePoint k ζ⟩

/-- Each of the four circles is a component of the boundary. -/
theorem connectedComponentIn_boundary (k : Fin 4) (ζ : Circle) :
    connectedComponentIn ((𝓡∂ 2).boundary Surface) (circlePoint k ζ) = range (circlePoint k) := by
  have hsub : range (circlePoint k) ⊆ (𝓡∂ 2).boundary Surface := by
    rw [boundary_eq]; exact subset_iUnion (fun k => range (circlePoint k)) k
  refine Subset.antisymm ?_ ((isPreconnected_range (continuous_circlePoint k))
    |>.subset_connectedComponentIn ⟨ζ, rfl⟩ hsub)
  set C := connectedComponentIn ((𝓡∂ 2).boundary Surface) (circlePoint k ζ)
  set B : Set Surface := ⋃ j ∈ {j | j ≠ k}, range (circlePoint j)
  have hB : IsClosed B := (Set.toFinite _).isClosed_biUnion fun j _ =>
    (isCompact_range (continuous_circlePoint j)).isClosed
  have hd : Disjoint (range (circlePoint k)) B := by
    refine disjoint_left.2 ?_
    rintro _ ⟨ξ, rfl⟩ h
    obtain ⟨j, hj, η, e⟩ := mem_iUnion₂.1 h
    exact hj (Prod.ext_iff.1 (@circlePoint_injective (j, η) (k, ξ) e)).1
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
      (range (circlePoint k)) B (isCompact_range (continuous_circlePoint k)).isClosed hB (by
        intro x hx
        have hx' : x ∈ (𝓡∂ 2).boundary Surface := connectedComponentIn_subset _ _ hx
        rw [boundary_eq] at hx'
        obtain ⟨j, hj⟩ := mem_iUnion.1 hx'
        by_cases h : j = k
        · exact Or.inl (h ▸ hj)
        · exact Or.inr (mem_iUnion₂.2 ⟨j, h, hj⟩))
      (by rw [hd.inter_eq, inter_empty]) with h | h
  · exact h
  · exact absurd (h (mem_connectedComponentIn (hsub ⟨ζ, rfl⟩)))
      (disjoint_left.1 hd ⟨ζ, rfl⟩)

/-- The surface is connected. -/
instance : PreconnectedSpace Surface := by
  refine preconnectedSpace_iff_connectedComponent.2 ?_
  suffices h : ∀ z : Surface, ∃ ζ, circlePoint 3 ζ ∈ connectedComponent z by
    intro z
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨ζ, hζ⟩ := h z
    obtain ⟨ξ, hξ⟩ := h y
    have h1 := (isPreconnected_range (continuous_circlePoint 3)).subset_connectedComponent
      ⟨ζ, rfl⟩ (⟨ξ, rfl⟩ : circlePoint 3 ξ ∈ range (circlePoint 3))
    rw [connectedComponent_eq hζ, connectedComponent_eq h1, ← connectedComponent_eq hξ]
    exact mem_connectedComponent
  intro z
  obtain ⟨h1, h0, hc, h2⟩ := mem_dom_iff.1 (val_mem z)
  set x := (val z).re with hx
  set y := (val z).im with hy
  have hxy : x ^ 2 + y ^ 2 ≤ 1 := by
    have := Complex.sq_norm (val z)
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg (val z)]
  set m := Real.sqrt (1 - x ^ 2) with hm
  have hm2 : m ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith)
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  set t : ℝ := if 0 ≤ y then m else -m with ht
  have hseg : ∀ s ∈ uIcc y t, y ^ 2 ≤ s ^ 2 ∧ s ^ 2 ≤ 1 - x ^ 2 := by
    intro s hs
    have hym : |y| ≤ m := Real.abs_le_sqrt (by nlinarith)
    rw [abs_le] at hym
    by_cases h : 0 ≤ y
    · rw [ht, if_pos h, uIcc_of_le hym.2] at hs
      exact ⟨by nlinarith [hs.1], by nlinarith [hs.1, hs.2]⟩
    · rw [ht, if_neg h, uIcc_of_ge hym.1] at hs
      exact ⟨by nlinarith [hs.2], by nlinarith [hs.1, hs.2]⟩
  have hmem : (fun s : ℝ => (⟨x, s⟩ : ℂ)) '' uIcc y t ⊆ dom := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨hs1, hs2⟩ := hseg s hs
    have key : ∀ c : ℝ, 1 / 8 ≤ ‖val z - (c : ℂ)‖ → 1 / 8 ≤ ‖(⟨x, s⟩ : ℂ) - (c : ℂ)‖ := fun c h =>
      h.trans <| by
        rw [Complex.norm_def, Complex.norm_def]
        refine Real.sqrt_le_sqrt ?_
        simp [Complex.normSq_apply, ← hx, ← hy]
        nlinarith
    refine mem_dom_iff.2 ⟨?_, ?_, ?_, ?_⟩
    · rw [Complex.norm_def]
      refine Real.sqrt_le_one.2 ?_
      simp [Complex.normSq_apply]
      nlinarith
    · simpa using key (-(1 / 2)) (by simpa using h0)
    · simpa using key 0 (by simpa using hc)
    · simpa using key (1 / 2) (by simpa using h2)
  have hcont : Continuous fun s : ℝ => (⟨x, s⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have hpre : IsPreconnected (val ⁻¹' ((fun s : ℝ => (⟨x, s⟩ : ℂ)) '' uIcc y t)) := by
    rw [← isEmbedding_val.isInducing.isPreconnected_image, image_preimage_eq_of_subset]
    · exact isPreconnected_uIcc.image _ hcont.continuousOn
    · exact fun w hw => ⟨⟨w, hmem hw⟩, rfl⟩
  have hend : (⟨x, t⟩ : ℂ) ∈ (fun s : ℝ => (⟨x, s⟩ : ℂ)) '' uIcc y t := ⟨t, right_mem_uIcc, rfl⟩
  have hn : ‖(⟨x, t⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Real.sqrt_eq_one]
    have : t ^ 2 = m ^ 2 := by rw [ht]; split_ifs <;> ring
    simp [Complex.normSq_apply]
    nlinarith
  obtain ⟨ζ, hζ⟩ := exists_circlePoint (z := (⟨_, hmem hend⟩ : Surface)) (k := 3) (by
    show gap 3 (⟨x, t⟩ : ℂ) = 0
    simp [gap, sense, radius, centre, hn])
  refine ⟨ζ, hζ ▸ hpre.subset_connectedComponent ?_ hend⟩
  exact ⟨y, left_mem_uIcc, Complex.ext hx hy⟩

/-! ### Loops round the circles -/

/-- The loop round the circle `k` at angle `p u + q`. -/
def loop (k : Fin 4) (p q u : ℝ) : Surface := circlePoint k (Circle.exp (p * u + q))

theorem toDisc_circlePoint (k : Fin 4) (θ : ℝ) :
    toDisc k (val (circlePoint k (Circle.exp θ))) = Complex.exp ((sense k * θ : ℝ) * Complex.I) := by
  rw [val_circlePoint, Circle.coe_exp]
  fin_cases k <;>
    simp [toDisc, sense, radius, centre, Complex.exp_neg, div_mul_cancel_left₀]

theorem continuous_loop (k : Fin 4) (p q : ℝ) : Continuous (loop k p q) :=
  (continuous_circlePoint k).comp (Circle.exp.continuous.comp
    ((continuous_const.mul continuous_id).add continuous_const))

/-- In the chart at one of its points a loop round a circle is real, and moves at `sense k * p`
times a positive factor. -/
theorem loop_coord (k : Fin 4) (p q t : ℝ) :
    (∀ u, ((chartAt (EuclideanHalfSpace 2) (loop k p q t)) (loop k p q u)).val 0 = 0) ∧
    ∃ F : ℝ → ℝ, ContDiffAt ℝ ∞ F t ∧ (∃ c, 0 < c ∧ HasDerivAt F (sense k * p * c) t) ∧
      ∀ u, ((chartAt (EuclideanHalfSpace 2) (loop k p q t)) (loop k p q u)).val 1 = F u := by
  set W : ℝ → ℂ := fun u => Complex.exp ((sense k * (p * u + q) : ℝ) * Complex.I) with hW
  set b := decide (0 ≤ (toDisc k (val (loop k p q t))).re) with hb
  have hchart : ∀ u, (chartAt (EuclideanHalfSpace 2) (loop k p q t)) (loop k p q u) =
      ofComplex (cay b (W u)) := fun u => by
    show ofComplex (coord (chartIndex (val (loop k p q t))) (val (loop k p q u))) = _
    rw [chartIndex_of_gap (show gap k (val (loop k p q t)) = 0 from gap_circlePoint k _), ← hb]
    exact congrArg (fun w => ofComplex (cay b w)) (toDisc_circlePoint k (p * u + q))
  have hn : ∀ u, ‖W u‖ = 1 := fun u => Complex.norm_exp_ofReal_mul_I _
  have him : ∀ u, (cay b (W u)).im = 0 := fun u => by
    by_cases h : W u = -pm b
    · simp [cay, h, pm_mul_self]
    · exact (im_cay h).2.2 (hn u)
  have hne : W t ≠ -pm b := by
    intro e
    have e' : toDisc k (val (loop k p q t)) = -pm b := (toDisc_circlePoint k _).trans e
    have hs := (mem_coordSource_chartIndex (loop k p q t))
    rw [chartIndex_of_gap (show gap k (val (loop k p q t)) = 0 from gap_circlePoint k _), ← hb]
      at hs
    exact hs.2.2 e'
  refine ⟨fun u => by rw [hchart, (ofComplex_val (him u).ge).1, him u],
    fun u => (cay b (W u)).re, ?_, ?_, fun u => by rw [hchart, (ofComplex_val (him u).ge).2]⟩
  · have h1 : ContDiffAt ℂ ∞ (cay b) (W t) :=
      (contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))).div
        (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)) (one_add_ne_zero hne)
    have h2 : ContDiff ℝ ∞ W :=
      (((Complex.ofRealCLM.contDiff).comp (contDiff_const.mul
        ((contDiff_const.mul contDiff_id).add contDiff_const))).mul contDiff_const).cexp
    exact Complex.reCLM.contDiff.contDiffAt.comp t ((h1.restrict_scalars ℝ).comp t h2.contDiffAt)
  · have hd := one_add_ne_zero hne
    refine ⟨2 / ‖1 + pm b * W t‖ ^ 2, by positivity, ?_⟩
    have hW' : HasDerivAt W (W t * (((sense k * p : ℝ) : ℂ) * Complex.I)) t := by
      have := ((((((hasDerivAt_id t).const_mul p).add_const q).const_mul
        (sense k)).ofReal_comp).mul_const Complex.I).cexp
      simpa [hW] using this
    have hcay : HasDerivAt (cay b) (-2 * Complex.I * pm b / (1 + pm b * W t) ^ 2) (W t) := by
      have := (((((hasDerivAt_id (W t)).const_mul (pm b)).const_sub 1).const_mul Complex.I)).div
        (((hasDerivAt_id (W t)).const_mul (pm b)).const_add 1) hd
      convert! this using 1
      simp only [id]
      field_simp
      ring
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hcay.comp t hW')
    refine h.congr_deriv ?_
    have hsq : (1 + pm b * W t) ^ 2 = pm b * W t * ((‖1 + pm b * W t‖ ^ 2 : ℝ) : ℂ) := by
      have hm : pm b * W t * (starRingEnd ℂ) (pm b * W t) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, norm_pm, hn]
        norm_num
      rw [Complex.sq_norm, ← Complex.mul_conj, map_add, map_one]
      linear_combination (-(1 + pm b * W t)) * hm
    have hv : -2 * Complex.I * pm b / (1 + pm b * W t) ^ 2 *
        (W t * (((sense k * p : ℝ) : ℂ) * Complex.I)) =
        ((sense k * p * (2 / ‖1 + pm b * W t‖ ^ 2) : ℝ) : ℂ) := by
      have hne0 : pm b * W t ≠ 0 := by
        rw [← norm_ne_zero_iff, norm_mul, norm_pm, hn]; norm_num
      have hN : ((‖1 + pm b * W t‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 hd)
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne0
      rw [hsq]
      push_cast
      push_cast at hN
      field_simp
      linear_combination (-(sense k : ℂ) * (p : ℂ) * ((‖1 + pm b * W t‖ : ℂ))⁻¹ ^ 2) *
        Complex.I_sq
    rw [hv]
    exact Complex.ofReal_re _

theorem contMDiff_loop (k : Fin 4) (p q : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (loop k p q) := fun t => by
  obtain ⟨h0, F, hF, -, hF'⟩ := loop_coord k p q t
  rw [contMDiffAt_iff]
  refine ⟨(continuous_loop k p q).continuousAt, ?_⟩
  have h : ContDiffAt ℝ ∞ (fun u => (WithLp.toLp 2 ![(0 : ℝ), F u] : EuclideanSpace ℝ (Fin 2))) t :=
    (contDiffAt_piLp 2).2 <| Fin.forall_fin_two.2 ⟨by simpa using contDiffAt_const, by simpa using hF⟩
  refine h.contDiffWithinAt.congr_of_mem (fun u _ => ?_) (by simp)
  show ((chartAt (EuclideanHalfSpace 2) (loop k p q t)) (loop k p q u)).val = _
  exact PiLp.ext <| Fin.forall_fin_two.2 ⟨by simpa using h0 u, by simpa using hF' u⟩

/-- A loop round the circle `k` follows the boundary orientation exactly when `sense k * p` is
positive. -/
theorem boundarySpeed_loop (k : Fin 4) (p q : ℝ) {s : Set ℝ} {t : ℝ}
    (hs : UniqueDiffWithinAt ℝ s t) :
    ∃ c, 0 < c ∧ boundarySpeed (loop k p q) s t = sense k * p * c := by
  obtain ⟨-, F, -, ⟨c, hc, hd⟩, hF⟩ := loop_coord k p q t
  refine ⟨c, hc, ?_⟩
  rw [boundarySpeed, funext hF]
  exact hd.hasDerivWithinAt.derivWithin hs

end Canon.Models.FourHoledSphere

end
