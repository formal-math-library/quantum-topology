/-
The self-map of Euclidean space which turns the standard pictures of ribbons in the standard ball
into the pictures of thin ribbons in the box of half-side `5/2`.
-/
import Canon.Lemmas.Skein.Bridge.Defs
import Canon.Lemmas.Skein.Bridge.Squeeze
import Canon.Lemmas.Skein.RibbonPictures
import Canon.Lemmas.Skein.Kauffman.StandardCrossing

/-!
# The map of the thin ribbons

For a function `k` of the line as in `Skein.Bridge.exists_squeeze` and a height function `ζ` on
`ℝ³`, the map `Θ (x, y, z) = (k x, k y, k (ζ (x, y, z)))` is studied: it is smooth with positive
Jacobian determinant, injective, and it maps the standard ball into the box of half-side `5 / 2`.
If `ζ` moves the heights of the points of the ribbons of the standard pictures towards the heights
of their middle lines by the factor `w`, then `Θ` maps each of the three standard pictures of
ribbons in the standard ball onto the picture of the ribbons of half-width `w / 4` in the box.

## Main definitions and results

* `Skein.Bridge.thinMap k ζ`: the map `Θ`.
* `Skein.Bridge.det_fderiv_thinMap`: its Jacobian determinant.
* `Skein.Bridge.image_thinMap_ribbonCrossing`, `Skein.Bridge.image_thinMap_ribbonASmoothing`,
  `Skein.Bridge.image_thinMap_ribbonBSmoothing`: the images of the three standard pictures.
-/

open scoped ContDiff
open Set Function

noncomputable section

namespace Skein.Bridge

open KauffmanSphere

/-- The map `(x, y, z) ↦ (k x, k y, k (ζ (x, y, z)))` of `ℝ³`: the height is changed by `ζ`, then
the three coordinates are changed by `k`. -/
def thinMap (k : ℝ → ℝ) (ζ : EuclideanSpace ℝ (Fin 3) → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[k (p 0), k (p 1), k (ζ p)]

variable {k : ℝ → ℝ} {ζ : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- Third coordinate of `Skein.Bridge.thinMap`. -/
@[simp]
theorem thinMap_apply_two (p : EuclideanSpace ℝ (Fin 3)) : thinMap k ζ p 2 = k (ζ p) := rfl

/-- A point of `ℝ³` is the point of its three coordinates. -/
theorem eq_of_coords (p : EuclideanSpace ℝ (Fin 3)) : !₂[p 0, p 1, p 2] = p := by
  ext i
  fin_cases i <;> rfl

/-- The map `Skein.Bridge.thinMap` is smooth. -/
theorem contDiff_thinMap (hk : ContDiff ℝ ∞ k) (hζ : ContDiff ℝ ∞ ζ) :
    ContDiff ℝ ∞ (thinMap k ζ) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hk.comp (contDiff_euclidean.1 contDiff_id 0)
  · exact hk.comp (contDiff_euclidean.1 contDiff_id 1)
  · exact hk.comp hζ

/-- The Jacobian determinant of `Skein.Bridge.thinMap`. -/
theorem det_fderiv_thinMap (hk : ContDiff ℝ ∞ k) (hζ : ContDiff ℝ ∞ ζ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        (fun j => fderiv ℝ (thinMap k ζ) p (EuclideanSpace.single j (1 : ℝ))) =
      deriv k (p 0) * deriv k (p 1) *
        (deriv k (ζ p) * fderiv ℝ ζ p (EuclideanSpace.single 2 1)) := by
  have hΘ : DifferentiableAt ℝ (thinMap k ζ) p :=
    ((contDiff_thinMap hk hζ).differentiable (by simp)).differentiableAt
  have hcoord : ∀ (i : Fin 3) (v : EuclideanSpace ℝ (Fin 3)),
      fderiv ℝ (thinMap k ζ) p v i = fderiv ℝ (fun q => thinMap k ζ q i) p v := by
    intro i v
    have h := ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp p
      hΘ.hasFDerivAt).fderiv
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h).symm
  have hdk : ∀ x, HasDerivAt k (deriv k x) x := fun x =>
    ((hk.differentiable (by simp)).differentiableAt).hasDerivAt
  have h0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => thinMap k ζ q 0)
      (deriv k (p 0) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) p :=
    (hdk (p 0)).comp_hasFDerivAt p
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => thinMap k ζ q 1)
      (deriv k (p 1) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) p :=
    (hdk (p 1)).comp_hasFDerivAt p
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => thinMap k ζ q 2)
      (deriv k (ζ p) • fderiv ℝ ζ p) p :=
    (hdk (ζ p)).comp_hasFDerivAt p
      ((hζ.differentiable (by simp)).differentiableAt).hasFDerivAt
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, hcoord, h0.fderiv, h1.fderiv, h2.fderiv]
  simp

/-- The map `Skein.Bridge.thinMap` is injective when `k` is and `ζ` is strictly increasing in the
third coordinate. -/
theorem injective_thinMap (hk : Injective k) (hmono : ∀ x y, StrictMono fun z => ζ !₂[x, y, z]) :
    Injective (thinMap k ζ) := by
  intro p q h
  have h0 : p 0 = q 0 := hk (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h)
  have h1 : p 1 = q 1 := hk (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h)
  have h2 : ζ p = ζ q := hk (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h)
  rw [← eq_of_coords p, ← eq_of_coords q, ← h0, ← h1] at h2
  have h2' : p 2 = q 2 := (hmono (p 0) (p 1)).injective h2
  rw [← eq_of_coords p, ← eq_of_coords q, h0, h1, h2']

/-- A point of the box of half-side `5 / 2`, by coordinates. -/
theorem mem_crossBox_iff (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ crossBox ↔ |p 0| ≤ 5 / 2 ∧ |p 1| ≤ 5 / 2 ∧ |p 2| ≤ 5 / 2 := by
  unfold crossBox
  simp only [mem_ofPred_eq, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  rfl

section Squeeze

variable (hk : ∀ x, 0 < deriv k x) (h2 : ∀ x, |x| ≤ 2 → k x = x)
  (h3 : ∀ x, 14 / 5 ≤ |x| → k x = 5 / 6 * x)

include hk h3 in
/-- The map `Skein.Bridge.thinMap` maps the standard ball into the box of half-side `5 / 2`, when
`ζ` keeps the heights in `[-3, 3]`. -/
theorem mapsTo_thinMap (hζ : ∀ p, |p 2| ≤ 3 → |ζ p| ≤ 3) :
    MapsTo (thinMap k ζ) standardBall crossBox := by
  intro p hp
  rw [mem_standardBall_iff] at hp
  rw [mem_crossBox_iff]
  exact ⟨(abs_squeeze_le_iff hk h3).2 hp.1, (abs_squeeze_le_iff hk h3).2 hp.2.1,
    (abs_squeeze_le_iff hk h3).2 (hζ p hp.2.2)⟩

include h3 in
/-- A function as in `Skein.Bridge.exists_squeeze` maps `[-3, 3]` onto `[-5/2, 5/2]`. -/
theorem exists_squeeze_eq (hkc : Continuous k) {x' : ℝ} (hx' : |x'| ≤ 5 / 2) :
    ∃ x, |x| ≤ 3 ∧ k x = x' := by
  have hp : k 3 = 5 / 2 := by rw [h3 3 (by norm_num)]; norm_num
  have hm : k (-3) = -(5 / 2) := by rw [h3 (-3) (by norm_num)]; norm_num
  have h := intermediate_value_Icc (show (-3 : ℝ) ≤ 3 by norm_num) hkc.continuousOn
  rw [hp, hm] at h
  obtain ⟨x, hx, hxx'⟩ := h (abs_le.1 hx')
  exact ⟨x, abs_le.2 hx, hxx'⟩

variable {w : ℝ}

include hk h2 in
/-- The map `Skein.Bridge.thinMap` on the upper ribbon of the standard crossing. -/
theorem thinMap_overRibbon (hw : 0 < w) (hw1 : w ≤ 1)
    (hover : ∀ x s, |s| ≤ 1 → ζ !₂[x, 0, hill x + s / 4] = hill x + w * s / 4) {x s : ℝ}
    (hs : |s| ≤ 1) :
    thinMap k ζ (overRibbon (x, s)) = !₂[k x, 0, hill (k x) + w * s / 4] := by
  have hs' := abs_le.1 hs
  have hz : |hill x + w * s / 4| ≤ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [hill_nonneg x, hill_le_one x]
  have h0 : k 0 = 0 := h2 0 (by norm_num)
  unfold thinMap overRibbon
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hover x s hs, h2 _ hz, h0, hill_squeeze hk h2]

include hk h2 in
/-- The map `Skein.Bridge.thinMap` on the lower ribbon of the standard crossing. -/
theorem thinMap_underRibbon (hw : 0 < w) (hw1 : w ≤ 1)
    (hunder : ∀ y s, |s| ≤ 1 → ζ !₂[0, y, -hill y + s / 4] = -hill y + w * s / 4) {y s : ℝ}
    (hs : |s| ≤ 1) :
    thinMap k ζ (underRibbon (y, s)) = !₂[0, k y, -hill (k y) + w * s / 4] := by
  have hs' := abs_le.1 hs
  have hz : |-hill y + w * s / 4| ≤ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [hill_nonneg y, hill_le_one y]
  have h0 : k 0 = 0 := h2 0 (by norm_num)
  unfold thinMap underRibbon
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hunder y s hs, h2 _ hz, h0, hill_squeeze hk h2]

include hk h2 h3 in
/-- The image of the standard crossing of ribbons in the standard ball under
`Skein.Bridge.thinMap`: the crossing of two thin ribbons in the box of half-side `5 / 2`. -/
theorem image_thinMap_ribbonCrossing (hkc : Continuous k) (hw : 0 < w) (hw1 : w ≤ 1)
    (hζ : ∀ p, |p 2| ≤ 3 → |ζ p| ≤ 3)
    (hover : ∀ x s, |s| ≤ 1 → ζ !₂[x, 0, hill x + s / 4] = hill x + w * s / 4)
    (hunder : ∀ y s, |s| ≤ 1 → ζ !₂[0, y, -hill y + s / 4] = -hill y + w * s / 4) :
    thinMap k ζ '' (ribbonCrossing ∩ standardBall) = thinCrossing w ∩ crossBox := by
  rw [ribbonCrossing_inter_standardBall, image_union]
  ext q
  constructor
  · rintro (⟨_, ⟨⟨x, s⟩, hxs, rfl⟩, rfl⟩ | ⟨_, ⟨⟨y, s⟩, hys, rfl⟩, rfl⟩)
    · have hs : |s| ≤ 1 := abs_le.2 hxs.2
      refine ⟨?_, mapsTo_thinMap hk h3 hζ (overRibbon_mem_standardBall hxs)⟩
      rw [thinMap_overRibbon hk h2 hw hw1 hover hs]
      refine Or.inl ⟨rfl, ?_⟩
      show |hill (k x) + w * s / 4 - hill (k x)| ≤ w / 4
      rw [add_sub_cancel_left, abs_le]
      constructor <;> nlinarith [hxs.2.1, hxs.2.2]
    · have hs : |s| ≤ 1 := abs_le.2 hys.2
      refine ⟨?_, mapsTo_thinMap hk h3 hζ (underRibbon_mem_standardBall hys)⟩
      rw [thinMap_underRibbon hk h2 hw hw1 hunder hs]
      refine Or.inr ⟨rfl, ?_⟩
      show |-hill (k y) + w * s / 4 + hill (k y)| ≤ w / 4
      rw [neg_add_cancel_comm, abs_le]
      constructor <;> nlinarith [hys.2.1, hys.2.2]
  · rintro ⟨⟨h1, h2'⟩ | ⟨h1, h2'⟩, hbox⟩
    · rw [mem_crossBox_iff] at hbox
      obtain ⟨x, hx, hxq⟩ := exists_squeeze_eq h3 hkc hbox.1
      have h2'' := abs_le.1 h2'
      have hs : |4 * (q 2 - hill (q 0)) / w| ≤ 1 := by
        rw [abs_le, le_div_iff₀ hw, div_le_iff₀ hw]
        constructor <;> linarith
      refine Or.inl ⟨overRibbon (x, 4 * (q 2 - hill (q 0)) / w),
        ⟨_, ⟨abs_le.1 hx, abs_le.1 hs⟩, rfl⟩, ?_⟩
      rw [thinMap_overRibbon hk h2 hw hw1 hover hs, hxq]
      ext i
      fin_cases i
      · rfl
      · exact h1.symm
      · show hill (q 0) + w * (4 * (q 2 - hill (q 0)) / w) / 4 = q 2
        field_simp
        ring
    · rw [mem_crossBox_iff] at hbox
      obtain ⟨y, hy, hyq⟩ := exists_squeeze_eq h3 hkc hbox.2.1
      have h2'' := abs_le.1 h2'
      have hs : |4 * (q 2 + hill (q 1)) / w| ≤ 1 := by
        rw [abs_le, le_div_iff₀ hw, div_le_iff₀ hw]
        constructor <;> linarith
      refine Or.inr ⟨underRibbon (y, 4 * (q 2 + hill (q 1)) / w),
        ⟨_, ⟨abs_le.1 hy, abs_le.1 hs⟩, rfl⟩, ?_⟩
      rw [thinMap_underRibbon hk h2 hw hw1 hunder hs, hyq]
      ext i
      fin_cases i
      · exact h1.symm
      · rfl
      · show -hill (q 1) + w * (4 * (q 2 + hill (q 1)) / w) / 4 = q 2
        field_simp
        ring

include hk h2 h3 in
/-- The image under `Skein.Bridge.thinMap` of the upright ribbons in the standard ball over a
plane curve `P x y` which is invariant under `k` and stays away from the middle parts of the two
axes: the thin ribbons over the same curve in the box of half-side `5 / 2`. -/
theorem image_thinMap_ribbon (hkc : Continuous k) (hw : 0 < w) (hw1 : w ≤ 1)
    (hζ : ∀ p, |p 2| ≤ 3 → |ζ p| ≤ 3)
    (hflat : ∀ x y z, (1 ≤ |x| ∨ 1 / 4 ≤ |y|) → (1 ≤ |y| ∨ 1 / 4 ≤ |x|) →
      ζ !₂[x, y, z] = w * z)
    {P : ℝ → ℝ → Prop} (hP : ∀ x y, P (k x) (k y) ↔ P x y)
    (hoff : ∀ x y, P x y → (1 ≤ |x| ∨ 1 / 4 ≤ |y|) ∧ (1 ≤ |y| ∨ 1 / 4 ≤ |x|)) :
    thinMap k ζ '' ({p | |p 2| ≤ 1 / 4 ∧ P (p 0) (p 1)} ∩ standardBall) =
      {q | |q 2| ≤ w / 4 ∧ P (q 0) (q 1)} ∩ crossBox := by
  ext q
  constructor
  · rintro ⟨p, ⟨⟨hp2, hpP⟩, hball⟩, rfl⟩
    refine ⟨⟨?_, (hP _ _).2 hpP⟩, mapsTo_thinMap hk h3 hζ hball⟩
    have hz : ζ p = w * p 2 := by
      have := hflat (p 0) (p 1) (p 2) (hoff _ _ hpP).1 (hoff _ _ hpP).2
      rwa [eq_of_coords] at this
    have hp2' := abs_le.1 hp2
    have hwz : |w * p 2| ≤ w / 4 := by
      rw [abs_le]
      constructor <;> nlinarith
    rw [thinMap_apply_two, hz, h2 _ (by linarith)]
    exact hwz
  · rintro ⟨⟨hq2, hqP⟩, hbox⟩
    rw [mem_crossBox_iff] at hbox
    obtain ⟨x, hx, hxq⟩ := exists_squeeze_eq h3 hkc hbox.1
    obtain ⟨y, hy, hyq⟩ := exists_squeeze_eq h3 hkc hbox.2.1
    have hq2' := abs_le.1 hq2
    have hz : |q 2 / w| ≤ 1 / 4 := by
      rw [abs_le, le_div_iff₀ hw, div_le_iff₀ hw]
      constructor <;> linarith
    have hPxy : P x y := (hP x y).1 (by rw [hxq, hyq]; exact hqP)
    refine ⟨!₂[x, y, q 2 / w], ⟨⟨hz, hPxy⟩, ?_⟩, ?_⟩
    · rw [mem_standardBall_iff]
      exact ⟨hx, hy, hz.trans (by norm_num)⟩
    · have hζq : ζ !₂[x, y, q 2 / w] = q 2 := by
        rw [hflat x y _ (hoff _ _ hPxy).1 (hoff _ _ hPxy).2]
        field_simp
      ext i
      fin_cases i
      · exact hxq
      · exact hyq
      · show k (ζ !₂[x, y, q 2 / w]) = q 2
        rw [hζq, h2 _ (by linarith)]

include hk h2 h3 in
/-- The image of the standard `A`-smoothing of ribbons in the standard ball under
`Skein.Bridge.thinMap`: the thin ribbons over the arcs of the `0`-smoothing in the box. -/
theorem image_thinMap_ribbonASmoothing (hkc : Continuous k) (hw : 0 < w) (hw1 : w ≤ 1)
    (hζ : ∀ p, |p 2| ≤ 3 → |ζ p| ≤ 3)
    (hflat : ∀ x y z, (1 ≤ |x| ∨ 1 / 4 ≤ |y|) → (1 ≤ |y| ∨ 1 / 4 ≤ |x|) →
      ζ !₂[x, y, z] = w * z) :
    thinMap k ζ '' (ribbonASmoothing ∩ standardBall) = thinRibbon w zeroArcs ∩ crossBox := by
  have h := image_thinMap_ribbon hk h2 h3 hkc hw hw1 hζ hflat
    (P := fun x y => |y - x| = smoothAbs (x + y)) (fun x y => zeroArc_squeeze_iff hk h2)
    (fun x y => zeroArc_off_middle)
  have hR : thinRibbon w zeroArcs = {q | |q 2| ≤ w / 4 ∧ |q 1 - q 0| = smoothAbs (q 0 + q 1)} := by
    ext q
    exact ⟨fun hq => ⟨hq.1, hq.2.2⟩, fun hq => ⟨hq.1, rfl, hq.2⟩⟩
  rw [hR]
  exact h

include hk h2 h3 in
/-- The image of the standard `B`-smoothing of ribbons in the standard ball under
`Skein.Bridge.thinMap`: the thin ribbons over the arcs of the `∞`-smoothing in the box. -/
theorem image_thinMap_ribbonBSmoothing (hkc : Continuous k) (hw : 0 < w) (hw1 : w ≤ 1)
    (hζ : ∀ p, |p 2| ≤ 3 → |ζ p| ≤ 3)
    (hflat : ∀ x y z, (1 ≤ |x| ∨ 1 / 4 ≤ |y|) → (1 ≤ |y| ∨ 1 / 4 ≤ |x|) →
      ζ !₂[x, y, z] = w * z) :
    thinMap k ζ '' (ribbonBSmoothing ∩ standardBall) = thinRibbon w inftyArcs ∩ crossBox := by
  have h := image_thinMap_ribbon hk h2 h3 hkc hw hw1 hζ hflat
    (P := fun x y => |x + y| = smoothAbs (y - x)) (fun x y => inftyArc_squeeze_iff hk h2)
    (fun x y => inftyArc_off_middle)
  have hR : thinRibbon w inftyArcs =
      {q | |q 2| ≤ w / 4 ∧ |q 0 + q 1| = smoothAbs (q 1 - q 0)} := by
    ext q
    exact ⟨fun hq => ⟨hq.1, hq.2.2⟩, fun hq => ⟨hq.1, rfl, hq.2⟩⟩
  rw [hR]
  exact h

end Squeeze

end Skein.Bridge
