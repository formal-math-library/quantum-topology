/-
A bounding pair of genus one on a closed surface of genus three.
-/
import Canon.Lemmas.Surface.HomologyByCircleMaps
import Canon.Lemmas.Surface.RoundDouble
import Canon.Lemmas.Surface.TorusTunnel
import Canon.Lemmas.Topology.Bruschlinsky
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Two homologous circles which cut a surface of genus three into two tori

Remove from the closed unit disc the open discs of radii `1/3`, `1/20`, `1/36` about `(0, 0)`,
`(7/10, 0)`, `(11/18, 0)`.  The double of what is left is a closed surface of genus three.  The
last two holes are the images of the outside of the unit disc and of the first hole under the
inversion `σ` in the circle `K` of radius `1/6` about `(2/3, 0)`, so `σ` lifts to an involution
of the surface, which fixes the two circles over `K` and exchanges the part over the outside of
`K` with the part over its inside.  Over the outside of `K` the surface is the torus of
revolution without two caps, with the heights rescaled.

## Main results

* `Surface.GenusThreePair.isOfType_carrier`: the double has type `(3, 0, 0)`;
* `Surface.GenusThreePair.isOfType_outerSide`, `isOfType_innerSide`: the two parts have type
  `(1, 2, 0)`, and their frontiers consist of the two circles;
* `Surface.GenusThreePair.isConnected_compl_seam`: neither circle separates;
* `Surface.GenusThreePair.exists_homologous_loops`: the two circles are homologous, since the
  quotient of the values of a map to the circle on the two sheets extends by `1` to the plane
  without the open disc bounded by `K`, and so has degree zero on `K`;
* `Surface.GenusThreePair.not_homotopic_seamMap`: no loop in the lower circle is homotopic to
  the upper circle.  Fold the surface onto the outer part; a homotopy has a continuous square
  root of the direction from the origin, and one of the two lifts of the upper circle to this
  double cover is seen by a map to the circle which is constant on all lifts of the lower one.

This file contains lemmas only; the definitions are auxiliary constructions for them.
-/

open Set Metric Topology AlgebraicTopology

noncomputable section

namespace Surface.GenusThreePair

/-- The centres of the three holes. -/
def centres : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![planePoint 0 0, planePoint (7 / 10) 0, planePoint (11 / 18) 0]

/-- The radii of the three holes. -/
def radii : Fin 3 → ℝ :=
  ![1 / 3, 1 / 20, 1 / 36]

/-- The profile of the surface: it is `z² = height (x, y)`. -/
def height : EuclideanSpace ℝ (Fin 2) → ℝ :=
  roundProfile centres radii

/-- The squared distance from the centre `(2/3, 0)` of the circle `K`. -/
def dist' (w : EuclideanSpace ℝ (Fin 2)) : ℝ := (w 0 - 2 / 3) ^ 2 + w 1 ^ 2

/-- The product of the factors of the two holes inside `K`. -/
def inner' (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((w 0 - 7 / 10) ^ 2 + w 1 ^ 2 - 1 / 400) * ((w 0 - 11 / 18) ^ 2 + w 1 ^ 2 - 1 / 1296)

/-- The profile is that of the torus of revolution times the factors of the holes inside `K`. -/
theorem height_eq (w : EuclideanSpace ℝ (Fin 2)) :
    height w = TorusTunnel.profile (w 0) (w 1) * inner' w := by
  simp only [height, roundProfile, centres, radii, Fin.prod_univ_three, norm_sq_fin_two,
    TorusTunnel.profile, inner', PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, planePoint_zero, planePoint_one, Matrix.tail_cons, Matrix.head_cons,
    sub_zero]
  ring

/-- The profile is continuous. -/
theorem continuous_height : Continuous height := continuous_roundProfile _ _

/-- The coordinates of the plane are continuous. -/
theorem continuous_coord₂ (i : Fin 2) : Continuous fun w : EuclideanSpace ℝ (Fin 2) => w i :=
  (EuclideanSpace.proj i).continuous

/-- The squared distance from the centre of `K` is continuous. -/
theorem continuous_dist' : Continuous dist' :=
  (((continuous_coord₂ 0).sub continuous_const).pow 2).add ((continuous_coord₂ 1).pow 2)

/-- The product of the factors of the inner holes is continuous. -/
theorem continuous_inner' : Continuous inner' := by
  have h0 := continuous_coord₂ 0
  have h1 := continuous_coord₂ 1
  unfold inner'
  fun_prop

/-- Off the open disc bounded by `K` the factors of the inner holes are positive. -/
theorem inner'_pos {w : EuclideanSpace ℝ (Fin 2)} (h : 1 / 36 ≤ dist' w) : 0 < inner' w := by
  unfold dist' at h
  refine mul_pos ?_ ?_
  · nlinarith [sq_nonneg (w 0 - 2 / 3 - 1 / 15), sq_nonneg (w 1)]
  · nlinarith [sq_nonneg (w 0 - 2 / 3 + 1 / 9), sq_nonneg (w 1)]

/-- The surface. -/
abbrev carrier : Set (EuclideanSpace ℝ (Fin 3)) := doubleSet height

/-- The centres and radii of the holes have the properties of a round-holed disc. -/
theorem radii_pos (i : Fin 3) : 0 < radii i := by
  fin_cases i <;> norm_num [radii]

/-- The surface has genus three. -/
theorem isOfType_carrier : IsOfType ↥carrier 3 0 0 := by
  have hn : ∀ a : ℝ, ‖planePoint a 0‖ = |a| := fun a => by
    rw [← Real.sqrt_sq (norm_nonneg (planePoint a 0)), norm_sq_fin_two, planePoint_zero,
      planePoint_one]
    norm_num [Real.sqrt_sq_eq_abs]
  have hd : ∀ a b : ℝ, dist (planePoint a 0) (planePoint b 0) = |a - b| := fun a b => by
    have e : planePoint a 0 - planePoint b 0 = planePoint (a - b) 0 := by
      ext i
      fin_cases i <;> simp [planePoint]
    rw [dist_eq_norm, e, hn]
  have hin : ∀ i, ‖centres i‖ + radii i < 1 := by
    intro i
    fin_cases i <;> simp [centres, radii, hn] <;> norm_num
  have hdisj : Pairwise fun i j => radii i + radii j < dist (centres i) (centres j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [centres, radii, hd] at hij ⊢ <;> norm_num
  obtain ⟨e⟩ := nonempty_homeomorph_doubleSet_roundProfile centres radii radii_pos hin hdisj
  have hstd : IsOfType (standard 3) 3 0 0 := by
    refine ⟨fun j => j.elim0, ∅, fun j => j.elim0, fun i => i.elim0, fun j => j.elim0, rfl, ⟨?_⟩⟩
    refine (Homeomorph.Set.univ (standard 3)).symm.trans (Homeomorph.setCongr ?_)
    simp
  exact hstd.of_homeomorph e.symm

instance : CompactSpace ↥carrier := isOfType_carrier.compactSpace

/-- The defining equation of the surface at one of its points. -/
theorem sq_two (q : ↥carrier) :
    (q : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = height (doubleBase q) := q.2

/-- The profile is non-negative under the points of the surface. -/
theorem height_base_nonneg (q : ↥carrier) : 0 ≤ height (doubleBase q) := (doubleBase q).2

/-- The squared horizontal distance of a point from the vertical line through `(2/3, 0)`. -/
abbrev axis (q : ↥carrier) : ℝ := TorusTunnel.axisDist (q : EuclideanSpace ℝ (Fin 3))

/-- The distance function on the surface is that of the point under it. -/
theorem axis_eq (q : ↥carrier) : axis q = dist' (doubleBase q) := rfl

/-- The distance function is continuous on the surface. -/
theorem continuous_axis : Continuous axis :=
  TorusTunnel.continuous_axisDist.comp continuous_subtype_val

/-- The surface has no point over the centre of `K`. -/
theorem axis_pos (q : ↥carrier) : 0 < axis q := by
  by_contra hle
  have h := height_base_nonneg q
  rw [height_eq] at h
  rw [axis_eq, dist'] at hle
  set x := (doubleBase q : EuclideanSpace ℝ (Fin 2)) 0
  set y := (doubleBase q : EuclideanSpace ℝ (Fin 2)) 1
  have hx : x = 2 / 3 := by nlinarith
  have hy : y = 0 := by nlinarith
  revert h
  simp only [TorusTunnel.profile, inner', x, y] at hx hy ⊢
  rw [hx, hy]
  norm_num

/-- The profile is positive on `K`. -/
theorem height_pos_of_eq {w : EuclideanSpace ℝ (Fin 2)} (h : dist' w = 1 / 36) : 0 < height w := by
  rw [height_eq]
  refine mul_pos (TorusTunnel.profile_pos ?_) (inner'_pos h.ge)
  unfold dist' at h
  linarith

/-- The surface has no point in the horizontal plane over `K`. -/
theorem two_ne_zero_of_axis_eq {q : ↥carrier} (h : axis q = 1 / 36) :
    (q : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0 := fun h0 => by
  have h1 := height_pos_of_eq (w := doubleBase q) (by rw [← axis_eq]; exact h)
  rw [← sq_two, h0] at h1
  norm_num at h1

/-! ### The two circles and the two parts -/

/-- The circle over `K` on the sheet of sign `s`. -/
def seam (s : ℝ) : Set ↥carrier :=
  {q | axis q = 1 / 36 ∧ 0 < s * (q : EuclideanSpace ℝ (Fin 3)) 2}

/-- The part over the outside of `K`. -/
def outerSide : Set ↥carrier := {q | 1 / 36 ≤ axis q}

/-- The part over the inside of `K`. -/
def innerSide : Set ↥carrier := {q | axis q ≤ 1 / 36}

/-- The two circles make up what lies over `K`. -/
theorem mem_seams_iff (q : ↥carrier) : q ∈ seam 1 ∪ seam (-1) ↔ axis q = 1 / 36 := by
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    rcases lt_or_gt_of_ne (two_ne_zero_of_axis_eq h) with h' | h'
    · exact Or.inr ⟨h, by linarith⟩
    · exact Or.inl ⟨h, by linarith⟩

/-- The two circles are disjoint. -/
theorem disjoint_seams : Disjoint (seam 1) (seam (-1)) :=
  disjoint_left.2 fun q h h' => by
    have := h.2
    have := h'.2
    linarith

/-- The part over the outside of `K` is compact. -/
theorem isCompact_outerSide : IsCompact outerSide :=
  (isClosed_le continuous_const continuous_axis).isCompact

/-- The part over the outside of `K` is the torus without two caps. -/
theorem isOfType_outerSide : IsOfType ↥outerSide 1 2 0 := by
  have e1 := doubleRescale (Φ := height)
    (Ψ := fun w => TorusTunnel.profile (w 0) (w 1)) (A := {w | 1 / 36 ≤ dist' w})
    continuous_inner'.continuousOn (fun w hw => inner'_pos hw)
    fun w _ => by rw [height_eq, mul_comm]
  have hS : doubleSet (fun w : EuclideanSpace ℝ (Fin 2) => TorusTunnel.profile (w 0) (w 1)) =
      standard 1 := by
    ext q
    exact TorusTunnel.mem_standard_one.symm
  have e2 : ↥{q : ↥(doubleSet fun w : EuclideanSpace ℝ (Fin 2) =>
        TorusTunnel.profile (w 0) (w 1)) |
        (doubleBase q : EuclideanSpace ℝ (Fin 2)) ∈ {w | 1 / 36 ≤ dist' w}} ≃ₜ
      ↥{q : standard 1 | 1 / 36 ≤ TorusTunnel.axisDist q} :=
    (Homeomorph.setCongr hS).subtype fun _ => Iff.rfl
  exact TorusTunnel.isOfType_torusPart_standard.of_homeomorph (e1.trans e2).symm

/-- A point of the surface on the sheet of sign `s` over a point where the profile is not
negative. -/
def lift (s : ℝ) (hs : s * s = 1) (w : ↥{w | 0 ≤ height w}) : ↥carrier :=
  ⟨point₃ ((w : EuclideanSpace ℝ (Fin 2)) 0) ((w : EuclideanSpace ℝ (Fin 2)) 1)
    (s * √(height w)), by
    change _ ^ 2 = height (planePoint _ _)
    simp only [point₃_zero, point₃_one, point₃_two]
    rw [planePoint_eta, mul_pow, pow_two, hs, one_mul, Real.sq_sqrt w.2]⟩

/-- The lift is continuous. -/
theorem continuous_lift (s : ℝ) (hs : s * s = 1) : Continuous (lift s hs) :=
  (continuous_point₃ ((continuous_coord₂ 0).comp continuous_subtype_val)
    ((continuous_coord₂ 1).comp continuous_subtype_val)
    (continuous_const.mul (continuous_height.comp continuous_subtype_val).sqrt)).subtype_mk _

/-- The lift lies over the point that it lifts. -/
theorem base_lift (s : ℝ) (hs : s * s = 1) (w : ↥{w | 0 ≤ height w}) :
    (doubleBase (lift s hs w) : EuclideanSpace ℝ (Fin 2)) = w := planePoint_eta _

/-- A point on the sheet of sign `s` is the lift of the point under it. -/
theorem lift_base {s : ℝ} (hs : s * s = 1) {q : ↥carrier}
    (h : 0 ≤ s * (q : EuclideanSpace ℝ (Fin 3)) 2) : lift s hs (doubleBase q) = q := by
  refine Subtype.ext (Eq.trans ?_ (point₃_eta _))
  change point₃ _ _ _ = point₃ _ _ _
  congr 1
  rw [← sq_two q]
  have e : (q : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 =
      (s * (q : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 := by
    rw [mul_pow, pow_two s, hs, one_mul]
  rw [e, Real.sqrt_sq h, ← mul_assoc, hs, one_mul]

/-- The frontier of the outer part consists of the two circles. -/
theorem frontier_outerSide : frontier outerSide = seam 1 ∪ seam (-1) := by
  have hclosed : IsClosed outerSide := isClosed_le continuous_const continuous_axis
  refine subset_antisymm (fun q hq => (mem_seams_iff q).2 ?_) fun q hq => ?_
  · have h := (frontier_le_subset_eq continuous_const continuous_axis hq)
    exact h.symm
  · rw [hclosed.frontier_eq]
    have hd : axis q = 1 / 36 := (mem_seams_iff q).1 hq
    refine ⟨hd.ge, fun hint => ?_⟩
    obtain ⟨s, hs, hsz⟩ : ∃ s : ℝ, s * s = 1 ∧ 0 ≤ s * (q : EuclideanSpace ℝ (Fin 3)) 2 := by
      rcases le_total 0 ((q : EuclideanSpace ℝ (Fin 3)) 2) with h | h
      · exact ⟨1, one_mul 1, by linarith⟩
      · exact ⟨-1, by norm_num, by linarith⟩
    -- the points of the segment from `q` to the centre of `K`, near `q`
    let w : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => planePoint
      (2 / 3 + t * ((q : EuclideanSpace ℝ (Fin 3)) 0 - 2 / 3))
      (t * (q : EuclideanSpace ℝ (Fin 3)) 1)
    have hw : Continuous w := continuous_planePoint
      (continuous_const.add (continuous_id.mul continuous_const))
      (continuous_id.mul continuous_const)
    have hw1 : w 1 = doubleBase q := by
      simp only [w, one_mul, add_sub_cancel]
      rfl
    have hpos : ∀ᶠ t in 𝓝 (1 : ℝ), 0 < height (w t) :=
      (continuous_height.comp hw).continuousAt.eventually_const_lt (by
        rw [Function.comp_apply, hw1]
        exact height_pos_of_eq (by rw [← axis_eq]; exact hd))
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hpos
    let T := {t : ℝ // dist t 1 < δ}
    let g : T → ↥carrier := fun t => lift s hs ⟨w t, (hδ' t.2).le⟩
    have hg : Continuous g :=
      (continuous_lift s hs).comp ((hw.comp continuous_subtype_val).subtype_mk _)
    have hg1 : g ⟨1, by simpa using hδ⟩ = q := by
      refine Eq.trans ?_ (lift_base hs hsz)
      exact congrArg (lift s hs) (Subtype.ext hw1)
    have hev : g ⁻¹' interior outerSide ∈ 𝓝 (⟨1, by simpa using hδ⟩ : T) :=
      (isOpen_interior.preimage hg).mem_nhds (by rw [mem_preimage, hg1]; exact hint)
    obtain ⟨ε, hε, hε'⟩ := Metric.mem_nhds_iff.1 hev
    have hm : min (min ε δ) 1 / 2 < ε ∧ min (min ε δ) 1 / 2 < δ ∧
        min (min ε δ) 1 / 2 < 1 ∧ 0 < min (min ε δ) 1 / 2 := by
      have h0 : 0 < min (min ε δ) 1 := lt_min (lt_min hε hδ) one_pos
      have h1 := min_le_left (min ε δ) 1
      have h2 := min_le_right (min ε δ) 1
      have h3 := min_le_left ε δ
      have h4 := min_le_right ε δ
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    set m := min (min ε δ) 1 / 2
    have hmem : dist (1 - m) 1 < δ := by
      rw [Real.dist_eq, show (1 : ℝ) - m - 1 = -m by ring, abs_neg, abs_of_pos hm.2.2.2]
      exact hm.2.1
    have hball : (⟨1 - m, hmem⟩ : T) ∈ ball (⟨1, by simpa using hδ⟩ : T) ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
        show (1 : ℝ) - m - 1 = -m by ring, abs_neg, abs_of_pos hm.2.2.2]
      exact hm.1
    have h := interior_subset (hε' hball)
    change 1 / 36 ≤ axis (g _) at h
    rw [axis_eq, base_lift] at h
    simp only [w, dist', planePoint_zero, planePoint_one] at h
    rw [axis_eq, dist'] at hd
    have e0 : (doubleBase q : EuclideanSpace ℝ (Fin 2)) 0 = (q : EuclideanSpace ℝ (Fin 3)) 0 := rfl
    have e1 : (doubleBase q : EuclideanSpace ℝ (Fin 2)) 1 = (q : EuclideanSpace ℝ (Fin 3)) 1 := rfl
    rw [e0, e1] at hd
    have h5 : (1 - m) ^ 2 * (1 / 36) < 1 / 36 := by nlinarith [hm.2.2.1, hm.2.2.2]
    nlinarith

/-! ### The involution -/

/-- The inversion in `K`, lifted to the surface. -/
def invert (q : ↥carrier) : ↥carrier :=
  ⟨point₃ (2 / 3 + ((q : EuclideanSpace ℝ (Fin 3)) 0 - 2 / 3) / (36 * axis q))
    ((q : EuclideanSpace ℝ (Fin 3)) 1 / (36 * axis q))
    ((q : EuclideanSpace ℝ (Fin 3)) 2 / (1296 * axis q ^ 2)), by
    change _ ^ 2 = height (planePoint _ _)
    simp only [point₃_zero, point₃_one, point₃_two]
    have hd := axis_pos q
    have h2 := sq_two q
    rw [height_eq] at h2
    rw [height_eq]
    have e0 : (doubleBase q : EuclideanSpace ℝ (Fin 2)) 0 = (q : EuclideanSpace ℝ (Fin 3)) 0 := rfl
    have e1 : (doubleBase q : EuclideanSpace ℝ (Fin 2)) 1 = (q : EuclideanSpace ℝ (Fin 3)) 1 := rfl
    simp only [TorusTunnel.profile, inner', e0, e1] at h2
    simp only [TorusTunnel.profile, inner', planePoint_zero, planePoint_one]
    have hD : axis q = ((q : EuclideanSpace ℝ (Fin 3)) 0 - 2 / 3) ^ 2 +
        (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 := rfl
    generalize (q : EuclideanSpace ℝ (Fin 3)) 0 = x at *
    generalize (q : EuclideanSpace ℝ (Fin 3)) 1 = y at *
    generalize axis q = D at *
    have a0 : 1 - (2 / 3 + (x - 2 / 3) / (36 * D)) ^ 2 - (y / (36 * D)) ^ 2 =
        5 / 9 * ((x - 7 / 10) ^ 2 + y ^ 2 - 1 / 400) / D := by
      field_simp
      rw [hD]
      ring
    have a1 : (2 / 3 + (x - 2 / 3) / (36 * D)) ^ 2 + (y / (36 * D)) ^ 2 - 1 / 9 =
        1 / 3 * ((x - 11 / 18) ^ 2 + y ^ 2 - 1 / 1296) / D := by
      field_simp
      rw [hD]
      ring
    have a2 : (2 / 3 + (x - 2 / 3) / (36 * D) - 7 / 10) ^ 2 + (y / (36 * D)) ^ 2 - 1 / 400 =
        1 / 720 * (1 - x ^ 2 - y ^ 2) / D := by
      field_simp
      rw [hD]
      ring
    have a3 : (2 / 3 + (x - 2 / 3) / (36 * D) - 11 / 18) ^ 2 + (y / (36 * D)) ^ 2 - 1 / 1296 =
        1 / 432 * (x ^ 2 + y ^ 2 - 1 / 9) / D := by
      field_simp
      rw [hD]
      ring
    rw [a0, a1, a2, a3, div_pow, h2]
    field_simp
    ring⟩

/-- The inversion sends the squared distance `d` to `1 / (1296 d)`. -/
theorem axis_invert (q : ↥carrier) : axis (invert q) = 1 / (1296 * axis q) := by
  have hd := axis_pos q
  have hD : axis q = ((q : EuclideanSpace ℝ (Fin 3)) 0 - 2 / 3) ^ 2 +
      (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 := rfl
  change (point₃ _ _ _ 0 - 2 / 3) ^ 2 + point₃ _ _ _ 1 ^ 2 = _
  simp only [point₃_zero, point₃_one]
  generalize axis q = D at *
  field_simp
  rw [hD]
  ring

/-- The inversion is an involution. -/
theorem invert_invert (q : ↥carrier) : invert (invert q) = q := by
  have hd := axis_pos q
  refine Subtype.ext (Eq.trans ?_ (point₃_eta _))
  change point₃ _ _ _ = point₃ _ _ _
  rw [axis_invert]
  simp only [invert, point₃_zero, point₃_one, point₃_two]
  generalize axis q = D at *
  congr 1
  · field_simp
    ring
  · field_simp
    ring
  · field_simp

/-- The inversion is continuous. -/
theorem continuous_invert : Continuous invert := by
  have hc : ∀ i, Continuous fun q : ↥carrier => (q : EuclideanSpace ℝ (Fin 3)) i := fun i =>
    (TorusTunnel.continuous_coord i).comp continuous_subtype_val
  have h0 := fun q : ↥carrier => (mul_pos (by norm_num : (0 : ℝ) < 36) (axis_pos q)).ne'
  refine (continuous_point₃ ?_ ?_ ?_).subtype_mk _
  · exact continuous_const.add
      (((hc 0).sub continuous_const).div (continuous_const.mul continuous_axis) h0)
  · exact (hc 1).div (continuous_const.mul continuous_axis) h0
  · exact (hc 2).div (continuous_const.mul (continuous_axis.pow 2)) fun q =>
      (mul_pos (by norm_num : (0 : ℝ) < 1296) (pow_pos (axis_pos q) 2)).ne'

/-- The inversion as a homeomorphism of the surface. -/
def inversion : ↥carrier ≃ₜ ↥carrier where
  toFun := invert
  invFun := invert
  left_inv := invert_invert
  right_inv := invert_invert
  continuous_toFun := continuous_invert
  continuous_invFun := continuous_invert

/-- The inversion fixes the points over `K`. -/
theorem inversion_of_axis_eq {q : ↥carrier} (h : axis q = 1 / 36) : inversion q = q := by
  refine Subtype.ext (Eq.trans ?_ (point₃_eta _))
  change point₃ _ _ _ = point₃ _ _ _
  rw [h]
  norm_num

/-- The inversion exchanges the two parts. -/
theorem inversion_preimage_outerSide : inversion ⁻¹' outerSide = innerSide := by
  ext q
  have hd := axis_pos q
  change 1 / 36 ≤ axis (invert q) ↔ axis q ≤ 1 / 36
  rw [axis_invert, le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- The part over the inside of `K` is a torus with two holes as well. -/
theorem isOfType_innerSide : IsOfType ↥innerSide 1 2 0 :=
  isOfType_outerSide.of_homeomorph
    ((inversion.subtype (p := fun q => q ∈ innerSide) (q := fun q => q ∈ outerSide) fun q => by
      rw [← inversion_preimage_outerSide]; rfl)).symm

/-! ### Neither circle separates -/

/-- The heights of the torus rescaled by the factors of the inner holes. -/
def scaled (q : standard 1) : EuclideanSpace ℝ (Fin 3) :=
  point₃ ((q : EuclideanSpace ℝ (Fin 3)) 0) ((q : EuclideanSpace ℝ (Fin 3)) 1)
    ((q : EuclideanSpace ℝ (Fin 3)) 2 *
      √(inner' (planePoint ((q : EuclideanSpace ℝ (Fin 3)) 0)
        ((q : EuclideanSpace ℝ (Fin 3)) 1))))

/-- The rescaling is continuous. -/
theorem continuous_scaled : Continuous scaled := by
  have hc : ∀ i, Continuous fun q : standard 1 => (q : EuclideanSpace ℝ (Fin 3)) i := fun i =>
    (TorusTunnel.continuous_coord i).comp continuous_subtype_val
  exact continuous_point₃ (hc 0) (hc 1)
    ((hc 2).mul (continuous_inner'.comp (continuous_planePoint (hc 0) (hc 1))).sqrt)

/-- The outer part without the circle on the sheet of sign `s` is connected. -/
theorem isConnected_outerSide_diff {s : ℝ} (hs : s * s = 1) :
    IsConnected (outerSide \ seam s) := by
  set A := {q : standard 1 |
      (0 < s * (q : EuclideanSpace ℝ (Fin 3)) 2 → 1 / 36 < TorusTunnel.axisDist q) ∧
      (s * (q : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0 → 1 / 36 ≤ TorusTunnel.axisDist q)}
  have hA : IsConnected (scaled '' A) :=
    (TorusTunnel.isConnected_torusPart_diff_rim hs).image _ continuous_scaled.continuousOn
  have hdist : ∀ q ∈ A, 1 / 36 ≤ TorusTunnel.axisDist (q : EuclideanSpace ℝ (Fin 3)) :=
    fun q hq => (lt_or_ge 0 (s * (q : EuclideanSpace ℝ (Fin 3)) 2)).elim
      (fun h => (hq.1 h).le) hq.2
  have hsub : scaled '' A ⊆ carrier := by
    rintro _ ⟨q, hq, rfl⟩
    change _ ^ 2 = height (planePoint _ _)
    simp only [scaled, point₃_zero, point₃_one, point₃_two]
    rw [height_eq, planePoint_zero, planePoint_one, mul_pow,
      Real.sq_sqrt (inner'_pos (w := planePoint _ _) (hdist q hq)).le, TorusTunnel.mem_standard_one.1 q.2]
  have heq : outerSide \ seam s = Subtype.val ⁻¹' (scaled '' A) := by
    ext x
    constructor
    · rintro ⟨hx, hxs⟩
      have hin : 0 < inner' (doubleBase x) := inner'_pos hx
      have hs0 := Real.sqrt_pos.2 hin
      have hq : point₃ ((x : EuclideanSpace ℝ (Fin 3)) 0) ((x : EuclideanSpace ℝ (Fin 3)) 1)
          ((x : EuclideanSpace ℝ (Fin 3)) 2 / √(inner' (doubleBase x))) ∈ standard 1 := by
        rw [TorusTunnel.mem_standard_one]
        simp only [point₃_zero, point₃_one, point₃_two]
        rw [div_pow, sq_two, Real.sq_sqrt hin.le, height_eq, mul_div_assoc, div_self hin.ne',
          mul_one]
        rfl
      refine ⟨⟨_, hq⟩, ⟨fun h => ?_, fun _ => hx⟩, ?_⟩
      · refine lt_of_le_of_ne hx fun he => hxs ⟨he.symm, ?_⟩
        change 0 < s * (_ / _) at h
        rw [← mul_div_assoc] at h
        exact (div_pos_iff_of_pos_right hs0).1 h
      · refine Eq.trans ?_ (point₃_eta _)
        simp only [scaled, point₃_zero, point₃_one, point₃_two]
        congr 1
        exact div_mul_cancel₀ _ hs0.ne'
    · rintro ⟨q, hq, hqx⟩
      have e0 : TorusTunnel.axisDist (x : EuclideanSpace ℝ (Fin 3)) =
          TorusTunnel.axisDist (q : EuclideanSpace ℝ (Fin 3)) := by rw [← hqx]; rfl
      refine ⟨?_, ?_⟩
      · exact (hdist q hq).trans_eq e0.symm
      · rintro ⟨he, hpos⟩
        rw [← hqx] at hpos
        change 0 < s * (_ * √_) at hpos
        rw [← mul_assoc] at hpos
        have h1 := hq.1 (pos_of_mul_pos_left hpos (Real.sqrt_nonneg _))
        change TorusTunnel.axisDist (x : EuclideanSpace ℝ (Fin 3)) = _ at he
        linarith
  rw [heq]
  exact TorusTunnel.isConnected_preimage_val hsub hA

/-- Neither circle separates the surface. -/
theorem isConnected_compl_seam {s : ℝ} (hs : s * s = 1) : IsConnected (seam s)ᶜ := by
  have h := isConnected_outerSide_diff hs
  have h' := h.image inversion inversion.continuous.continuousOn
  obtain ⟨w, hw⟩ : ∃ w : ↥{w | 0 ≤ height w},
      dist' (w : EuclideanSpace ℝ (Fin 2)) = 1 / 36 := by
    have hK : dist' (planePoint (5 / 6) 0) = 1 / 36 := by norm_num [dist']
    exact ⟨⟨_, (height_pos_of_eq hK).le⟩, hK⟩
  have hs' : -s * -s = 1 := by linarith
  let q := lift (-s) hs' w
  have hax : axis q = 1 / 36 := by rw [axis_eq, base_lift]; exact hw
  have hqs : q ∉ seam s := fun hq => by
    have h1 := hq.2
    change 0 < s * (-s * √_) at h1
    have h2 := Real.sqrt_nonneg (height w)
    nlinarith
  have hset : (seam s)ᶜ = outerSide \ seam s ∪ inversion '' (outerSide \ seam s) := by
    have hfix : ∀ x, x ∈ seam s → inversion x = x := fun x hx => inversion_of_axis_eq hx.1
    ext x
    constructor
    · intro hx
      rcases le_total (1 / 36) (axis x) with hd | hd
      · exact Or.inl ⟨hd, hx⟩
      · refine Or.inr ⟨inversion x, ⟨?_, fun hm => hx ?_⟩, invert_invert x⟩
        · have : x ∈ inversion ⁻¹' outerSide := by rw [inversion_preimage_outerSide]; exact hd
          exact this
        · have e : inversion (inversion x) = inversion x := hfix _ hm
          rw [show inversion (inversion x) = x from invert_invert x] at e
          rw [e]; exact hm
    · rintro (hx | ⟨y, hy, rfl⟩) hx'
      · exact hx.2 hx'
      · apply hy.2
        have e : inversion (inversion y) = inversion y := hfix _ hx'
        rw [show inversion (inversion y) = y from invert_invert y] at e
        rw [e]; exact hx'
  rw [hset]
  exact h.union ⟨q, ⟨hax.ge, hqs⟩, ⟨q, ⟨hax.ge, hqs⟩, inversion_of_axis_eq hax⟩⟩ h'

/-! ### The circles as loops -/

/-- The point `(2/3, 0) + z / 6` of `K`. -/
def circlePoint (z : Circle) : ↥{w | 0 ≤ height w} :=
  ⟨planePoint (2 / 3 + (z : ℂ).re / 6) ((z : ℂ).im / 6), (height_pos_of_eq (by
    have h := Complex.normSq_apply (z : ℂ)
    rw [Circle.normSq_coe] at h
    simp only [dist', planePoint_zero, planePoint_one]
    nlinarith)).le⟩

/-- The circle over `K` on the sheet of sign `s`, as a loop. -/
def seamMap (s : ℝ) (hs : s * s = 1) : C(Circle, ↥carrier) :=
  ⟨fun z => lift s hs (circlePoint z), (continuous_lift s hs).comp
    ((continuous_planePoint
      (continuous_const.add ((Complex.continuous_re.comp continuous_subtype_val).div_const 6))
      ((Complex.continuous_im.comp continuous_subtype_val).div_const 6)).subtype_mk _)⟩

/-- The loop is an embedding. -/
theorem isEmbedding_seamMap (s : ℝ) (hs : s * s = 1) : IsEmbedding (seamMap s hs) := by
  refine ((seamMap s hs).continuous.isClosedEmbedding fun z z' h => ?_).isEmbedding
  have h' := congrArg (fun q : ↥carrier => (doubleBase q : EuclideanSpace ℝ (Fin 2))) h
  simp only [seamMap, ContinuousMap.coe_mk, base_lift, circlePoint] at h'
  have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h'
  have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h'
  simp only [planePoint_zero, planePoint_one] at h0 h1
  exact Subtype.ext (Complex.ext (by linarith) (by linarith))

/-- The loop runs round its circle. -/
theorem range_seamMap (s : ℝ) (hs : s * s = 1) : range (seamMap s hs) = seam s := by
  ext q
  constructor
  · rintro ⟨z, rfl⟩
    have hK : dist' (circlePoint z : EuclideanSpace ℝ (Fin 2)) = 1 / 36 := by
      have h := Complex.normSq_apply (z : ℂ)
      rw [Circle.normSq_coe] at h
      simp only [dist', circlePoint, planePoint_zero, planePoint_one]
      nlinarith
    refine ⟨by rw [axis_eq]; exact (congrArg dist' (base_lift s hs _)).trans hK, ?_⟩
    change 0 < s * (s * √_)
    rw [← mul_assoc, hs, one_mul]
    exact Real.sqrt_pos.2 (height_pos_of_eq hK)
  · rintro ⟨hd, hz⟩
    rw [axis_eq, dist'] at hd
    set x := (doubleBase q : EuclideanSpace ℝ (Fin 2)) 0
    set y := (doubleBase q : EuclideanSpace ℝ (Fin 2)) 1
    have hn : Complex.mk (6 * (x - 2 / 3)) (6 * y) ∈ Submonoid.unitSphere ℂ := by
      change _ ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, ← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm,
        Complex.normSq_mk, show (6 * (x - 2 / 3)) * (6 * (x - 2 / 3)) + 6 * y * (6 * y) = 1 by
          linarith, Real.sqrt_one]
    refine ⟨⟨_, hn⟩, Eq.trans ?_ (lift_base hs hz.le)⟩
    refine congrArg (lift s hs) (Subtype.ext (Eq.trans ?_ (planePoint_eta _)))
    simp only [circlePoint]
    congr 1
    · ring
    · ring

/-! ### The circles are homologous -/

/-- The plane without the open disc bounded by `K`. -/
abbrev outside : Set (EuclideanSpace ℝ (Fin 2)) := {w | 1 / 36 ≤ dist' w}

/-- The quotient of the values of a map to the circle on the two sheets, extended by `1`. -/
def sheetRatio (u : C(↥carrier, Circle)) (w : ↥outside) : Circle :=
  if h : 0 ≤ height (w : EuclideanSpace ℝ (Fin 2)) then
    u (lift 1 (one_mul 1) ⟨w, h⟩) / u (lift (-1) (by norm_num) ⟨w, h⟩)
  else 1

/-- The quotient is `1` where the profile is not positive. -/
theorem sheetRatio_of_nonpos (u : C(↥carrier, Circle)) {w : ↥outside}
    (h : height (w : EuclideanSpace ℝ (Fin 2)) ≤ 0) : sheetRatio u w = 1 := by
  unfold sheetRatio
  split_ifs with h'
  · rw [show lift 1 (one_mul 1) ⟨w, h'⟩ = lift (-1) (by norm_num) ⟨w, h'⟩ from Subtype.ext (by
      simp only [lift]
      rw [le_antisymm h h', Real.sqrt_zero, mul_zero, mul_zero]), div_self']
  · rfl

/-- The quotient is continuous. -/
theorem continuous_sheetRatio (u : C(↥carrier, Circle)) : Continuous (sheetRatio u) := by
  have hh : Continuous fun w : ↥outside => height (w : EuclideanSpace ℝ (Fin 2)) :=
    continuous_height.comp continuous_subtype_val
  rw [← continuousOn_univ, show (univ : Set (↥outside)) =
    {w : ↥outside | 0 ≤ height (w : EuclideanSpace ℝ (Fin 2))} ∪
      {w : ↥outside | height (w : EuclideanSpace ℝ (Fin 2)) ≤ 0} from
    (Set.eq_univ_of_forall fun w : ↥outside =>
      le_total 0 (height (w : EuclideanSpace ℝ (Fin 2)))).symm]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le continuous_const hh)
    (isClosed_le hh continuous_const)
  · rw [continuousOn_iff_continuous_domRestrict]
    let j : ↥{w : ↥outside | 0 ≤ height (w : EuclideanSpace ℝ (Fin 2))} →
        ↥{w | 0 ≤ height w} := fun w => ⟨w.1.1, w.2⟩
    have hj : Continuous j :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have e : Set.domRestrict {w : ↥outside | 0 ≤ height (w : EuclideanSpace ℝ (Fin 2))}
        (sheetRatio u) = fun w => u (lift 1 (one_mul 1) (j w)) /
          u (lift (-1) (by norm_num) (j w)) := funext fun w => dif_pos w.2
    rw [e]
    exact ((u.continuous.comp (continuous_lift _ _)).comp hj).div'
      ((u.continuous.comp (continuous_lift _ _)).comp hj)
  · exact continuousOn_const.congr fun w hw => sheetRatio_of_nonpos u hw

/-- The values of a map to the circle along the two circles are homotopic. -/
theorem comp_seamMap_homotopic (u : C(↥carrier, Circle)) :
    (u.comp (seamMap 1 (one_mul 1))).Homotopic (u.comp (seamMap (-1) (by norm_num))) := by
  let R : unitInterval → ℝ := fun t => 1 / 6 + 17 / 6 * (t : ℝ)
  have hR : ∀ t, 1 / 6 ≤ R t := fun t => by
    have := t.2.1
    simp only [R]
    linarith
  let P : unitInterval × Circle → ↥outside := fun p =>
    ⟨planePoint (2 / 3 + R p.1 * (p.2 : ℂ).re) (R p.1 * (p.2 : ℂ).im), by
      have h := Complex.normSq_apply (p.2 : ℂ)
      rw [Circle.normSq_coe] at h
      have := hR p.1
      simp only [mem_ofPred_eq, dist', planePoint_zero, planePoint_one]
      have e : (2 / 3 + R p.1 * (p.2 : ℂ).re - 2 / 3) ^ 2 + (R p.1 * (p.2 : ℂ).im) ^ 2 =
          R p.1 ^ 2 * ((p.2 : ℂ).re * (p.2 : ℂ).re + (p.2 : ℂ).im * (p.2 : ℂ).im) := by ring
      rw [e, ← h, mul_one]
      nlinarith⟩
  have hP : Continuous P := by
    refine (continuous_planePoint ?_ ?_).subtype_mk _
    · exact continuous_const.add (((continuous_const.add (continuous_const.mul
        (continuous_subtype_val.comp continuous_fst)))).mul
        (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)))
    · exact (continuous_const.add (continuous_const.mul
        (continuous_subtype_val.comp continuous_fst))).mul
        (Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd))
  refine ⟨⟨⟨fun p => sheetRatio u (P p) * u (seamMap (-1) (by norm_num) p.2),
    ((continuous_sheetRatio u).comp hP).mul
      ((u.comp (seamMap (-1) (by norm_num))).continuous.comp continuous_snd)⟩, ?_, ?_⟩⟩
  · intro z
    change sheetRatio u (P (0, z)) * _ = u (seamMap 1 (one_mul 1) z)
    have hPz : (P (0, z) : EuclideanSpace ℝ (Fin 2)) = circlePoint z := by
      simp only [P, R, circlePoint, Set.Icc.coe_zero]
      congr 1 <;> ring
    have h : 0 ≤ height (P (0, z) : EuclideanSpace ℝ (Fin 2)) := by
      rw [hPz]
      exact (circlePoint z).2
    rw [show sheetRatio u (P (0, z)) = _ from dif_pos h,
      show (⟨(P (0, z)).1, h⟩ : ↥{w | 0 ≤ height w}) = circlePoint z from Subtype.ext hPz]
    exact div_mul_cancel _ _
  · intro z
    change sheetRatio u (P (1, z)) * _ = u (seamMap (-1) _ z)
    rw [sheetRatio_of_nonpos, one_mul]
    have h := Complex.normSq_apply (z : ℂ)
    rw [Circle.normSq_coe] at h
    rw [height_eq]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (inner'_pos (P (1, z)).2).le
    simp only [P, R, TorusTunnel.profile, planePoint_zero, planePoint_one, Set.Icc.coe_one]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ ?_ <;>
      nlinarith [sq_nonneg ((z : ℂ).re + 1)]

/-- The loop in the complement of the empty set. -/
def seamLoop (s : ℝ) (hs : s * s = 1) : C(Circle, ↥(∅ : Set ↥carrier)ᶜ) :=
  ⟨fun z => ⟨seamMap s hs z, Set.notMem_empty _⟩, (seamMap s hs).continuous.subtype_mk _⟩

/-- The loop runs round its circle. -/
theorem range_seamLoop (s : ℝ) (hs : s * s = 1) :
    range (seamLoop s hs) = Subtype.val ⁻¹' seam s := by
  ext x
  rw [mem_preimage, ← range_seamMap s hs]
  exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩, fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩

/-- The two circles are homologous. -/
theorem exists_homologous_loops :
    ∃ σ τ : C(stdSimplex ℝ (Fin 2), ↥(∅ : Set ↥carrier)ᶜ),
      (σ (stdSimplex.vertex 0) = σ (stdSimplex.vertex 1) ∧
        (∀ s t, σ s = σ t → s = t ∨ (s = stdSimplex.vertex 0 ∧ t = stdSimplex.vertex 1) ∨
          (s = stdSimplex.vertex 1 ∧ t = stdSimplex.vertex 0)) ∧
        range σ = Subtype.val ⁻¹' seam 1) ∧
      (τ (stdSimplex.vertex 0) = τ (stdSimplex.vertex 1) ∧
        (∀ s t, τ s = τ t → s = t ∨ (s = stdSimplex.vertex 0 ∧ t = stdSimplex.vertex 1) ∨
          (s = stdSimplex.vertex 1 ∧ t = stdSimplex.vertex 0)) ∧
        range τ = Subtype.val ⁻¹' seam (-1)) ∧
      cycleClass ℤ (singularChainComplexB ℤ ↥(∅ : Set ↥carrier)ᶜ) 1
          (singularChainComplexB.ofSimplex ℤ 1 σ) =
        cycleClass ℤ (singularChainComplexB ℤ ↥(∅ : Set ↥carrier)ᶜ) 1
          (singularChainComplexB.ofSimplex ℤ 1 τ) := by
  have hinj : ∀ s hs, Function.Injective (seamLoop s hs) := fun s hs z z' h =>
    (isEmbedding_seamMap s hs).injective (congrArg Subtype.val h)
  refine ⟨(seamLoop 1 (one_mul 1)).comp Circle.loopSimplex,
    (seamLoop (-1) (by norm_num)).comp Circle.loopSimplex, ?_, ?_, ?_⟩
  · rw [← range_seamLoop 1 (one_mul 1)]
    exact Circle.loopSimplex_comp_spec _ (hinj 1 _)
  · rw [← range_seamLoop (-1) (by norm_num)]
    exact Circle.loopSimplex_comp_spec _ (hinj (-1) _)
  · have hT : IsOfType ↥(∅ : Set ↥carrier)ᶜ 3 0 0 := isOfType_carrier.of_homeomorph
      ((Homeomorph.setCongr compl_empty).trans (Homeomorph.Set.univ _)).symm
    refine hT.cycleClass_eq_of_forall_comp_homotopic fun u => ?_
    exact comp_seamMap_homotopic (u.comp ⟨fun x => ⟨x, Set.notMem_empty _⟩,
      continuous_id.subtype_mk _⟩)

/-! ### The circles are not homotopic -/

/-- A continuous integer-valued real function on a connected space is constant. -/
theorem eq_of_forall_exists_int {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {f : Y → ℝ} (hf : Continuous f) (h : ∀ y, ∃ n : ℤ, f y = n) (y y' : Y) : f y = f y' := by
  choose n hn using h
  have hn' : Continuous n :=
    Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2
      (hf.congr fun y => hn y)
  rw [hn, hn, PreconnectedSpace.constant ‹_› hn' (x := y) (y := y')]

/-- The step from `0` to `1` over the band `1/2 ≤ r ≤ 5/6`. -/
def step (r : ℝ) : ℝ := max 0 (min 1 (3 * (r - 1 / 2)))

/-- The step is continuous. -/
theorem continuous_step : Continuous step := by
  unfold step
  fun_prop

/-- The point of the circle at the step. -/
def wind (r : ℝ) : Circle := Circle.exp (2 * Real.pi * step r)

/-- Below the band the step winds nowhere. -/
theorem wind_of_le {r : ℝ} (h : r ≤ 1 / 2) : wind r = 1 := by
  rw [wind, step, max_eq_left (by
    refine le_trans (min_le_right _ _) ?_
    linarith), mul_zero, Circle.exp_zero]

/-- Above the band the step winds nowhere. -/
theorem wind_of_ge {r : ℝ} (h : 5 / 6 ≤ r) : wind r = 1 := by
  rw [wind, step, min_eq_left (by linarith), max_eq_right zero_le_one, mul_one,
    Circle.exp_two_pi]

/-- The fold of the surface onto its outer part. -/
def fold (q : ↥carrier) : ↥carrier := if 1 / 36 ≤ axis q then q else invert q

/-- The fold is continuous. -/
theorem continuous_fold : Continuous fold :=
  Continuous.if_le continuous_id continuous_invert continuous_const continuous_axis
    fun _ hq => (inversion_of_axis_eq hq.symm).symm

/-- The fold takes values in the outer part. -/
theorem le_axis_fold (q : ↥carrier) : 1 / 36 ≤ axis (fold q) := by
  unfold fold
  split_ifs with h
  · exact h
  · have h' : q ∈ innerSide := (not_le.1 h).le
    rw [← inversion_preimage_outerSide] at h'
    exact h'

/-- The point under a point of the surface, as a complex number. -/
def flat (q : ↥carrier) : ℂ :=
  ⟨(q : EuclideanSpace ℝ (Fin 3)) 0, (q : EuclideanSpace ℝ (Fin 3)) 1⟩

/-- The projection to the complex plane is continuous. -/
theorem continuous_flat : Continuous flat :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (((TorusTunnel.continuous_coord 0).comp continuous_subtype_val).prodMk
      ((TorusTunnel.continuous_coord 1).comp continuous_subtype_val))

/-- Over the outside of `K` the projection stays between the circles of radii `1/3` and `1`. -/
theorem norm_flat_mem {q : ↥carrier} (h : 1 / 36 ≤ axis q) :
    1 / 3 ≤ ‖flat q‖ ∧
      ((q : EuclideanSpace ℝ (Fin 3)) 2 = 0 → ‖flat q‖ = 1 / 3 ∨ 1 ≤ ‖flat q‖) := by
  have hin : 0 < inner' (doubleBase q) := inner'_pos h
  have h2 := sq_two q
  rw [height_eq] at h2
  set n := ‖flat q‖ with hn
  have hn0 : 0 ≤ n := norm_nonneg _
  have hsq : n ^ 2 = (q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
      (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 := by
    rw [hn, Complex.sq_norm, Complex.normSq_apply]
    simp only [flat]
    ring
  have hp : TorusTunnel.profile ((doubleBase q : EuclideanSpace ℝ (Fin 2)) 0)
      ((doubleBase q : EuclideanSpace ℝ (Fin 2)) 1) = (1 - n ^ 2) * (n ^ 2 - 1 / 9) := by
    rw [hsq]
    change TorusTunnel.profile ((q : EuclideanSpace ℝ (Fin 3)) 0)
      ((q : EuclideanSpace ℝ (Fin 3)) 1) = _
    rw [TorusTunnel.profile]
    ring
  rw [hp] at h2
  constructor
  · by_contra hlt
    have h3 : n ^ 2 < 1 / 9 := by nlinarith
    have h4 : (1 - n ^ 2) * (n ^ 2 - 1 / 9) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have h5 := mul_neg_of_neg_of_pos h4 hin
    nlinarith [sq_nonneg ((q : EuclideanSpace ℝ (Fin 3)) 2)]
  · intro h0
    rw [h0] at h2
    have h3 : (1 - n ^ 2) * (n ^ 2 - 1 / 9) = 0 := by
      rcases mul_eq_zero.1 (show (1 - n ^ 2) * (n ^ 2 - 1 / 9) * inner' (doubleBase q) = 0 by
        linarith) with h' | h'
      · exact h'
      · exact absurd h' hin.ne'
    rcases mul_eq_zero.1 h3 with h' | h'
    · exact Or.inr (by nlinarith)
    · exact Or.inl (by nlinarith)

/-- No loop in the lower circle is homotopic to the upper circle. -/
theorem not_homotopic_seamMap {δ : C(Circle, ↥carrier)} (hδ : range δ ⊆ seam (-1)) :
    ¬ (seamMap 1 (one_mul 1)).Homotopic δ := by
  rintro ⟨H₀⟩
  let H : C(unitInterval × Circle, ↥carrier) :=
    ⟨fun p => fold (H₀ p), continuous_fold.comp H₀.continuous⟩
  have hH : ∀ p, 1 / 36 ≤ axis (H p) := fun p => le_axis_fold _
  have hfix : ∀ q, axis q = 1 / 36 → fold q = q := fun q hq => if_pos hq.ge
  have hH0 : ∀ z, H (0, z) = seamMap 1 (one_mul 1) z := fun z => by
    change fold (H₀ (0, z)) = _
    rw [H₀.apply_zero]
    exact hfix _ (range_seamMap 1 (one_mul 1) ▸ mem_range_self z : _ ∈ seam 1).1
  have hH1 : ∀ z, H (1, z) = δ z := fun z => by
    change fold (H₀ (1, z)) = _
    rw [H₀.apply_one]
    exact hfix _ (hδ (mem_range_self z)).1
  -- the direction from the origin and its logarithm
  have hne : ∀ p, flat (H p) ≠ 0 := fun p h0 => by
    have := (norm_flat_mem (hH p)).1
    rw [h0, norm_zero] at this
    linarith
  have hunit : ∀ p, flat (H p) / ‖flat (H p)‖ ∈ Submonoid.unitSphere ℂ := fun p => by
    change _ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 (hne p))]
  let dir : C(unitInterval × Circle, Circle) :=
    ⟨fun p => ⟨flat (H p) / ‖flat (H p)‖, hunit p⟩,
      ((continuous_flat.comp H.continuous).div
        (Complex.continuous_ofReal.comp (continuous_flat.comp H.continuous).norm) fun p =>
          Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne p))).subtype_mk hunit⟩
  have hre : ∀ z, 0 < (flat (H (0, z))).re := fun z => by
    rw [hH0]
    change 0 < (circlePoint z : EuclideanSpace ℝ (Fin 2)) 0
    simp only [circlePoint, planePoint_zero]
    have := Circle.norm_coe z
    have h1 := Complex.abs_re_le_norm (z : ℂ)
    rw [this, abs_le] at h1
    linarith
  have hexp : ∀ z, Circle.exp (Complex.arg (flat (H (0, z)))) = dir (0, z) := fun z => by
    apply Subtype.ext
    rw [Circle.coe_exp]
    change _ = flat (H (0, z)) / ‖flat (H (0, z))‖
    rw [eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne _))), mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I _
  have harg : Continuous fun z : Circle => Complex.arg (flat (H (0, z))) :=
    continuous_iff_continuousAt.2 fun z =>
      (Complex.continuousAt_arg (Or.inl (hre z))).comp (f := fun z : Circle => flat (H (0, z)))
        (continuous_flat.comp
          (H.continuous.comp (continuous_const.prodMk continuous_id))).continuousAt
  obtain ⟨θ₀, hθ₀⟩ : Bruschlinsky.IsNull dir := by
    let sl : C(unitInterval × Circle, unitInterval × Circle) :=
      ⟨fun p => (0, p.2), continuous_const.prodMk continuous_snd⟩
    have hh : (dir.comp sl).Homotopic dir := by
      refine ⟨⟨⟨fun p => dir (p.1 * p.2.1, p.2.2), dir.continuous.comp
        ((continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd))⟩, fun p => ?_, fun p => ?_⟩⟩
      · change dir (0 * p.1, p.2) = dir (0, p.2)
        rw [zero_mul]
      · change dir (1 * p.1, p.2) = dir p
        rw [one_mul]
    exact (Bruschlinsky.isNull_iff_of_homotopic hh).1
      ⟨⟨fun p => Complex.arg (flat (H (0, p.2))), harg.comp continuous_snd⟩, fun p => (hexp p.2).symm⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ z, θ₀ (0, z) - Complex.arg (flat (H (0, z))) = k * (2 * Real.pi) := by
    have hint : ∀ z, ∃ n : ℤ, (θ₀ (0, z) - Complex.arg (flat (H (0, z)))) / (2 * Real.pi) = n := by
      intro z
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hθ₀ (0, z)).symm.trans (hexp z).symm)
      exact ⟨m, by rw [hm]; field_simp; ring⟩
    obtain ⟨k, hk⟩ := hint 1
    refine ⟨k, fun z => ?_⟩
    have e := eq_of_forall_exists_int (((θ₀.continuous.comp
      (continuous_const.prodMk continuous_id)).sub harg).div_const _) hint z 1
    simp only [Pi.sub_apply, Function.comp_apply, id] at e
    rw [hk, div_eq_iff (by positivity)] at e
    exact e
  let θ : C(unitInterval × Circle, ℝ) := θ₀ - ContinuousMap.const _ (k * (2 * Real.pi))
  have hθ : ∀ p, Circle.exp (θ p) = dir p := fun p => by
    change Circle.exp (θ₀ p - k * (2 * Real.pi)) = _
    rw [hθ₀ p, Circle.exp_eq_exp]
    exact ⟨-k, by push_cast; ring⟩
  -- the map to the circle on the cylinder
  let g : unitInterval × Circle → Circle := fun p =>
    if 0 ≤ Real.sin (θ p / 2) then wind ‖flat (H p)‖ else 1
  have hwind : Continuous fun p => wind ‖flat (H p)‖ :=
    Circle.exp.continuous.comp (continuous_const.mul
      (continuous_step.comp (continuous_flat.comp H.continuous).norm))
  have hg : Continuous g := by
    refine Continuous.if_le hwind continuous_const continuous_const
      (Real.continuous_sin.comp (θ.continuous.div_const 2)) fun p hp => ?_
    -- there the point lies over the positive real axis
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hp.symm
    have h1 : dir p = 1 := by
      rw [← hθ p, ← Circle.exp_zero, Circle.exp_eq_exp]
      exact ⟨n, by linarith⟩
    have h2 : flat (H p) = (‖flat (H p)‖ : ℂ) := by
      have h3 : flat (H p) / ‖flat (H p)‖ = 1 := congrArg Subtype.val h1
      exact (div_eq_one_iff_eq (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne p)))).1 h3
    have h3 := hH p
    have ex : ((H p : ↥carrier) : EuclideanSpace ℝ (Fin 3)) 0 = ‖flat (H p)‖ :=
      (congrArg Complex.re h2).trans (Complex.ofReal_re _)
    have ey : ((H p : ↥carrier) : EuclideanSpace ℝ (Fin 3)) 1 = 0 :=
      (congrArg Complex.im h2).trans (Complex.ofReal_im _)
    change 1 / 36 ≤ (_ - 2 / 3) ^ 2 + _ ^ 2 at h3
    rw [ex, ey] at h3
    rcases le_or_gt ‖flat (H p)‖ (2 / 3) with h | h
    · exact wind_of_le (by nlinarith)
    · exact wind_of_ge (by nlinarith)
  let G : C(unitInterval × Circle, Circle) :=
    ⟨fun p => if 0 ≤ ((H p : ↥carrier) : EuclideanSpace ℝ (Fin 3)) 2 then g p else 1,
      Continuous.if_le hg continuous_const continuous_const
        ((TorusTunnel.continuous_coord 2).comp (continuous_subtype_val.comp H.continuous))
        fun p hp => by
          have hw : wind ‖flat (H p)‖ = 1 := by
            rcases (norm_flat_mem (hH p)).2 hp.symm with h | h
            · exact wind_of_le (by linarith)
            · exact wind_of_ge (by linarith)
          simp only [g, hw, ite_self]⟩
  -- at time one the map is constant
  have hnull1 : Bruschlinsky.IsNull (G.comp ⟨fun z => ((1 : unitInterval), z), by fun_prop⟩) :=
    ⟨0, fun z => by
      change (if 0 ≤ ((H (1, z) : ↥carrier) : EuclideanSpace ℝ (Fin 3)) 2 then g (1, z) else 1) =
        Circle.exp 0
      rw [hH1, Circle.exp_zero, if_neg]
      have := (hδ (mem_range_self z)).2
      linarith⟩
  -- so it is null at time zero
  have hnull0 : Bruschlinsky.IsNull (G.comp ⟨fun z => ((0 : unitInterval), z), by fun_prop⟩) :=
    (Bruschlinsky.isNull_iff_of_homotopic
      ⟨⟨G, fun _ => rfl, fun _ => rfl⟩⟩).2 hnull1
  obtain ⟨F, hF⟩ := hnull0
  have : PreconnectedSpace ↥(Icc (-1 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  let arc : ℝ → Icc (-1 : ℝ) 1 → Circle := fun ε x =>
    ⟨⟨(x : ℝ), (if 0 ≤ ε then 1 else -1) * √(1 - (x : ℝ) ^ 2)⟩, by
      have h : (x : ℝ) ^ 2 ≤ 1 := by nlinarith [x.2.1, x.2.2]
      change _ ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, ← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm,
        Complex.normSq_mk, ← pow_two, ← pow_two, mul_pow, Real.sq_sqrt (by linarith)]
      split_ifs <;> norm_num⟩
  have harc : ∀ ε, Continuous (arc ε) := fun ε => by
    refine Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_subtype_val.prodMk (continuous_const.mul
        ((continuous_const.sub (continuous_subtype_val.pow 2)).sqrt)))) _
  have hat0 : ∀ z, (G (0, z) : Circle) = if 0 ≤ (z : ℂ).im then wind ‖flat (H (0, z))‖ else 1 := by
    intro z
    change (if 0 ≤ _ then g (0, z) else 1) = _
    rw [if_pos (by
      rw [hH0]
      change 0 ≤ (1 : ℝ) * √_
      rw [one_mul]
      exact Real.sqrt_nonneg _)]
    have hth : θ (0, z) = Complex.arg (flat (H (0, z))) := by
      change θ₀ (0, z) - k * (2 * Real.pi) = _
      linarith [hk z]
    have him : (flat (H (0, z))).im = (z : ℂ).im / 6 := by
      rw [hH0]
      rfl
    have hsign : 0 ≤ Real.sin (θ (0, z) / 2) ↔ 0 ≤ (z : ℂ).im := by
      rw [hth]
      have h1 := Complex.neg_pi_lt_arg (flat (H (0, z)))
      have h2 := Complex.arg_le_pi (flat (H (0, z)))
      have hpi := Real.pi_pos
      constructor
      · intro h
        by_contra hneg
        have h3 : Complex.arg (flat (H (0, z))) < 0 :=
          Complex.arg_neg_iff.2 (by rw [him]; linarith)
        have h4 := Real.sin_neg_of_neg_of_neg_pi_lt (x := Complex.arg (flat (H (0, z))) / 2)
          (by linarith) (by linarith)
        linarith
      · intro h
        have h3 : 0 ≤ Complex.arg (flat (H (0, z))) :=
          Complex.arg_nonneg_iff.2 (by rw [him]; linarith)
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    simp only [g, hsign]
  have hpi := Real.pi_pos
  have hone : ∀ ε : ℝ, arc ε ⟨1, by norm_num⟩ = 1 := fun ε => by
    apply Subtype.ext
    apply Complex.ext <;> simp [arc]
  have hneg : ∀ ε : ℝ, (arc ε ⟨-1, by norm_num⟩ : ℂ) = -1 := fun ε => by
    apply Complex.ext <;> simp [arc]
  have hmeq : arc (-1) ⟨-1, by norm_num⟩ = arc 1 ⟨-1, by norm_num⟩ :=
    Subtype.ext ((hneg _).trans (hneg _).symm)
  have hup := eq_of_forall_exists_int
    (f := fun x : Icc (-1 : ℝ) 1 => (F (arc 1 x) - 2 * Real.pi *
      step ‖flat (H (0, arc 1 x))‖) / (2 * Real.pi))
    ((((F.continuous.comp (harc 1)).sub (continuous_const.mul (continuous_step.comp
      ((continuous_flat.comp (H.continuous.comp
        (continuous_const.prodMk (harc 1)))).norm))))).div_const _)
    (fun x => by
      have h : Circle.exp _ = G (0, arc 1 x) := (hF (arc 1 x)).symm
      rw [hat0, if_pos (by simp [arc]), wind, Circle.exp_eq_exp] at h
      obtain ⟨m, hm⟩ := h
      exact ⟨m, by rw [hm]; field_simp; ring⟩) ⟨1, by norm_num⟩ ⟨-1, by norm_num⟩
  have hdown := eq_of_forall_exists_int
    (f := fun x : Icc (-1 : ℝ) 1 => F (arc (-1) x) / (2 * Real.pi))
    ((F.continuous.comp (harc (-1))).div_const _)
    (fun x => by
      have h : Circle.exp _ = G (0, arc (-1) x) := (hF (arc (-1) x)).symm
      have hG1 : G (0, arc (-1) x) = 1 := by
        rw [hat0]
        split_ifs with him
        · -- then `x = ±1`
          have him' : √(1 - (x : ℝ) ^ 2) = 0 := by
            change 0 ≤ (if (0 : ℝ) ≤ -1 then 1 else -1) * √(1 - (x : ℝ) ^ 2) at him
            rw [if_neg (by norm_num)] at him
            exact le_antisymm (by linarith) (Real.sqrt_nonneg _)
          rw [Real.sqrt_eq_zero'] at him'
          rw [hH0]
          have hz : (arc (-1) x : ℂ).re = x := rfl
          have hi : (arc (-1) x : ℂ).im = 0 := by
            simp [arc, Real.sqrt_eq_zero'.2 him']
          have hn : ‖flat (seamMap 1 (one_mul 1) (arc (-1) x))‖ = |2 / 3 + (x : ℝ) / 6| := by
            rw [show flat (seamMap 1 (one_mul 1) (arc (-1) x)) = ((2 / 3 + (x : ℝ) / 6 : ℝ) : ℂ)
              from Complex.ext (by
                change 2 / 3 + (arc (-1) x : ℂ).re / 6 = _
                rw [hz, Complex.ofReal_re]) (by
                change (arc (-1) x : ℂ).im / 6 = _
                rw [hi, Complex.ofReal_im, zero_div]), Complex.norm_real, Real.norm_eq_abs]
          rw [hn, abs_of_nonneg (by nlinarith [x.2.1])]
          rcases le_or_gt (x : ℝ) 0 with hx | hx
          · exact wind_of_le (by nlinarith [x.2.1])
          · exact wind_of_ge (by nlinarith [x.2.2])
        · rfl
      rw [hG1, ← Circle.exp_zero, Circle.exp_eq_exp] at h
      obtain ⟨m, hm⟩ := h
      exact ⟨m, by rw [hm]; field_simp; ring⟩) ⟨1, by norm_num⟩ ⟨-1, by norm_num⟩
  have hv : ∀ (z : Circle) (x : ℝ), (z : ℂ) = (x : ℂ) →
      ‖flat (H (0, z))‖ = |2 / 3 + x / 6| := fun z x hz => by
    rw [hH0, show flat (seamMap 1 (one_mul 1) z) = ((2 / 3 + x / 6 : ℝ) : ℂ) from Complex.ext
      (by
        change 2 / 3 + (z : ℂ).re / 6 = _
        rw [hz, Complex.ofReal_re, Complex.ofReal_re])
      (by
        change (z : ℂ).im / 6 = _
        rw [hz, Complex.ofReal_im, Complex.ofReal_im, zero_div]), Complex.norm_real,
      Real.norm_eq_abs]
  simp only [hone, hmeq] at hup hdown
  rw [hv 1 1 (by simp), hv _ (-1) (by simp [hneg])] at hup
  norm_num [step] at hup
  field_simp at hup hdown
  linarith

end Surface.GenusThreePair
