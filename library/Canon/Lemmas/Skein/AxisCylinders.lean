/-
Round cylinders in the thickened plane and in the complement of its vertical axis.
-/
import Canon.Lemmas.Skein.BandLog
import Canon.Lemmas.Skein.BandFamilyOpens
import Canon.Lemmas.Skein.CircleBand

/-!
# Cylinders around and beside the vertical axis

In the thickened plane `ℂ × ℝ` the cylinder `‖z - c‖ = 1`, `|h| ≤ 1` over the circle of centre
`c` is a framed link, and translating the centre is an isotopy: any two of these cylinders are
isotopic.  In the complement of the vertical axis `z = 0` this fails: the cylinder around the
axis (`c = 0`) is not isotopic to the cylinder beside it (`c = 3`), because the coordinate `z`
has a continuous logarithm on the second and none on the first.

## Main results

* `Skein.AxisCylinders.isBandFamily_cylinder`, `Skein.AxisCylinders.bandSet_cylinder`: the
  cylinder over the circle of centre `c` as a band family, and the set that it sweeps out.
* `Skein.AxisCylinders.bandIsotopic_cylinders`: two such cylinders are joined by an isotopy of
  bands of `ℂ × ℝ`.
* `Skein.AxisCylinders.not_isotopic_of_forall_ne`: in an open subset that misses the axis, the
  cylinders of centres `0` and `3` are not isotopic.
* `Skein.AxisCylinders.exists_homeomorph_image_eq_not_isotopic`: in the complement of the two
  axes `z = 0` and `z = 3`, a homeomorphism of the manifold carries the first of these cylinders
  onto the second, which is not isotopic to it.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.AxisCylinders

open CircleBand

/-- The circle of centre `c` and radius `1` as a closed curve of period `1`. -/
def circle (c : ℂ) (t : ℝ) : ℂ := c + curve t

/-- The circle of centre `c` has period `1`. -/
theorem periodic_circle (c : ℂ) : Function.Periodic (circle c) 1 := fun t => by
  show c + curve (t + 1) = c + curve t
  rw [periodic_curve t]

/-- The derivative of the circle of centre `c` vanishes nowhere. -/
theorem mfderiv_circle_ne_zero (c : ℂ) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (circle c) t ≠ 0 := by
  have h := mfderiv_curve_ne_zero t
  rw [mfderiv_eq_fderiv] at h ⊢
  have e : fderiv ℝ (circle c) t = fderiv ℝ curve t := fderiv_const_add c
  rwa [e]

/-- A circle of radius `1` whose centre is not at distance `1` from the origin misses the
origin. -/
theorem circle_ne_zero {c : ℂ} (hc : ‖c‖ ≠ 1) (t : ℝ) : circle c t ≠ 0 := fun h => by
  have h1 : c = -curve t := eq_neg_of_add_eq_zero_left h
  rw [h1, norm_neg, norm_curve] at hc
  exact hc rfl

/-- Parameters with the same point on the circle of centre `c` differ by an integer. -/
theorem circle_eq_imp {c : ℂ} {t t' : ℝ} (h : circle c t = circle c t') :
    ∃ k : ℤ, t' = t + k :=
  curve_eq_imp (add_left_cancel h)

/-- The image of the circle of centre `c` is the set of the points at distance `1` from `c`. -/
theorem range_circle (c : ℂ) : range (circle c) = {z : ℂ | ‖z - c‖ = 1} := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    show ‖c + curve t - c‖ = 1
    rw [add_sub_cancel_left, norm_curve]
  · intro hz
    have h1 : z - c ∈ range curve := by
      rw [range_curve]
      exact hz
    obtain ⟨t, ht⟩ := h1
    exact ⟨t, by rw [circle, ht, add_sub_cancel]⟩

/-- The product of the circle of centre `c` with the interval `[-1, 1]` of heights. -/
theorem iUnion_range_circle_prod (c : ℂ) :
    (⋃ _ : Fin 1, range (circle c)) ×ˢ Icc (-1 : ℝ) 1 =
      {x : ℂ × ℝ | ‖x.1 - c‖ = 1 ∧ |x.2| ≤ 1} := by
  rw [iUnion_const, range_circle]
  ext x
  simp [abs_le]

/-- The cylinder over the circle of centre `c`, between the heights `-1` and `1`, is a family of
one band of the thickened plane. -/
theorem isBandFamily_cylinder (c : ℂ) :
    IsBandFamily (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 =>
      verticalBand (circle c) (fun _ => 0) 1 :=
  isBandFamily_verticalBand_const (γ := fun _ : Fin 1 => circle c) (m := fun _ => 0)
    (r := fun _ => 1) (fun _ => one_pos)
    (fun _ => contMDiff_iff_contDiff.2 (contDiff_const.add contDiff_curve))
    (fun _ => periodic_circle c) (fun _ t => mfderiv_circle_ne_zero c t)
    (fun _ _ _ h => circle_eq_imp h) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun _ _ => BoundarylessManifold.isInteriorPoint)

/-- The cylinder over the circle of centre `c` sweeps out the set `‖z - c‖ = 1`, `|h| ≤ 1`. -/
theorem bandSet_cylinder (c : ℂ) :
    bandSet (fun _ : Fin 1 => verticalBand (circle c) (fun _ => 0) 1) =
      {x : ℂ × ℝ | ‖x.1 - c‖ = 1 ∧ |x.2| ≤ 1} := by
  rw [bandSet_verticalBand_const_const (fun _ : Fin 1 => circle c) 0 one_pos,
    ← iUnion_range_circle_prod c]
  congr 2 <;> norm_num

/-- Any two cylinders over circles of radius `1` of the thickened plane are joined by an isotopy
of bands: translate the centre. -/
theorem bandIsotopic_cylinders {L L' : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ)} {c c' : ℂ}
    (hL : (L : Set (ℂ × ℝ)) = {x : ℂ × ℝ | ‖x.1 - c‖ = 1 ∧ |x.2| ≤ 1})
    (hL' : (L' : Set (ℂ × ℝ)) = {x : ℂ × ℝ | ‖x.1 - c'‖ = 1 ∧ |x.2| ≤ 1}) :
    L.BandIsotopic L' := by
  refine FramedLink.bandIsotopic_of_curve_family (n := 1)
    (γ := fun u _ => circle (c + (u : ℂ) * (c' - c))) (a := -1) (b := 1) (by norm_num)
    (fun _ => contMDiff_iff_contDiff.2 ?_) (fun u _ => periodic_circle _)
    (fun u _ _ t => mfderiv_circle_ne_zero _ t)
    (fun u _ i j t t' h => ⟨Subsingleton.elim i j, circle_eq_imp h⟩)
    (fun _ _ _ _ => BoundarylessManifold.isInteriorPoint) ?_ ?_
  · have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    exact (contDiff_const.add (h1.mul contDiff_const)).add (contDiff_curve.comp contDiff_snd)
  · rw [hL, ← iUnion_range_circle_prod c]
    simp
  · rw [hL', ← iUnion_range_circle_prod c']
    simp

/-- In an open subset of the thickened plane that misses the vertical axis, the cylinder around
the axis is not isotopic to the cylinder of centre `3` beside it: the first coordinate has a
continuous logarithm on the second cylinder and none on the first. -/
theorem not_isotopic_of_forall_ne {U : TopologicalSpace.Opens (ℂ × ℝ)}
    (hU : ∀ x ∈ U, x.1 ≠ 0) {L L' : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) U}
    (hL : Subtype.val '' (L : Set U) = {x : ℂ × ℝ | ‖x.1‖ = 1 ∧ |x.2| ≤ 1})
    (hL' : Subtype.val '' (L' : Set U) = {x : ℂ × ℝ | ‖x.1 - 3‖ = 1 ∧ |x.2| ≤ 1}) :
    ¬L.IsotopicB L' := by
  intro h
  have hmem : ∀ {K : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) U} {x : U},
      x ∈ (K : Set U) ↔ (x : ℂ × ℝ) ∈ Subtype.val '' (K : Set U) := fun {K x} =>
    ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => Subtype.val_injective hyx ▸ hy⟩
  have key := h.forall_hasLogOn_iff (f := fun x : U => (x : ℂ × ℝ).1)
    (continuous_fst.comp continuous_subtype_val) (fun x => hU x x.2)
  -- the coordinate has a logarithm on the cylinder beside the axis
  have h2 : ∀ x ∈ (L' : Set U), HasLogOn (connectedComponentIn (L' : Set U) x)
      fun x : U => (x : ℂ × ℝ).1 := by
    intro x _
    have hre : ∀ y ∈ connectedComponentIn (L' : Set U) x, 0 < (y : ℂ × ℝ).1.re := by
      intro y hy
      have hy' := hmem.1 (connectedComponentIn_subset _ _ hy)
      rw [hL'] at hy'
      have h3 : |((y : ℂ × ℝ).1 - 3).re| ≤ 1 := hy'.1 ▸ Complex.abs_re_le_norm _
      have h4 : ((y : ℂ × ℝ).1 - 3).re = (y : ℂ × ℝ).1.re - 3 := by simp
      have h5 := (abs_le.1 h3).1
      linarith
    refine ⟨fun y => Complex.log (y : ℂ × ℝ).1,
      (continuous_fst.comp continuous_subtype_val).continuousOn.clog fun y hy =>
        Complex.mem_slitPlane_iff.2 (Or.inl (hre y hy)), fun y hy => Complex.exp_log ?_⟩
    exact hU y y.2
  -- and none on the cylinder around the axis
  have hx₀ : ((1 : ℂ), (0 : ℝ)) ∈ Subtype.val '' (L : Set U) := by
    rw [hL]
    simp
  obtain ⟨x₀, hx₀L, hx₀⟩ := hx₀
  obtain ⟨l, hl, hexp⟩ := key.2 h2 x₀ hx₀L
  have hcore : ∀ w : Circle, ((w : ℂ), (0 : ℝ)) ∈ Subtype.val '' (L : Set U) := fun w => by
    rw [hL]
    exact ⟨Circle.norm_coe w, by simp⟩
  let κ : Circle → U := fun w => ⟨((w : ℂ), (0 : ℝ)), by
    obtain ⟨y, -, hy⟩ := hcore w
    exact hy ▸ y.2⟩
  have hκ : Continuous κ :=
    Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) _
  have hκ1 : κ 1 = x₀ := Subtype.ext (by simp [κ, hx₀])
  have hκL : ∀ w, κ w ∈ (L : Set U) := fun w => hmem.2 (hcore w)
  have hrange : range κ ⊆ connectedComponentIn (L : Set U) x₀ := by
    have h3 : IsPreconnected (range κ) := by
      rw [← Circle.exp_surjective.range_comp κ]
      exact isPreconnected_range (hκ.comp Circle.exp.continuous)
    exact h3.subset_connectedComponentIn ⟨1, hκ1⟩ (range_subset_iff.2 hκL)
  refine CircleLog.not_exists_log_sq ⟨fun w => 2 * l (κ w), ?_, fun w => ?_⟩
  · exact continuous_const.mul (hl.comp_continuous hκ fun w => hrange (mem_range_self w))
  · show Complex.exp (2 * l (κ w)) = (w : ℂ) ^ 2
    rw [two_mul, Complex.exp_add, hexp _ (hrange (mem_range_self w))]
    show (w : ℂ) * (w : ℂ) = (w : ℂ) ^ 2
    ring

/-- A circle of radius `1` whose centre is not at distance `1` from a point misses the point. -/
theorem circle_ne {c a : ℂ} (hc : ‖c - a‖ ≠ 1) (t : ℝ) : circle c t ≠ a := fun h => by
  have h1 : c - a = -curve t := by
    rw [← h, circle]
    ring
  rw [h1, norm_neg, norm_curve] at hc
  exact hc rfl

/-- Isotopy is finer than equivalence under the symmetries of the manifold.  In the complement
`U` of the two vertical axes `z = 0` and `z = 3` of the thickened plane, the cylinder around the
first axis and the cylinder around the second are framed links, the half-turn
`(z, h) ↦ (3 - z, h)` is a homeomorphism of `U` onto itself that carries the first onto the
second, and they are not isotopic. -/
theorem exists_homeomorph_image_eq_not_isotopic {U : TopologicalSpace.Opens (ℂ × ℝ)}
    (hU : ∀ x, x ∈ U ↔ x.1 ≠ 0 ∧ x.1 ≠ 3) :
    ∃ L L' : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) U,
      Subtype.val '' (L : Set U) = {x : ℂ × ℝ | ‖x.1‖ = 1 ∧ |x.2| ≤ 1} ∧
      Subtype.val '' (L' : Set U) = {x : ℂ × ℝ | ‖x.1 - 3‖ = 1 ∧ |x.2| ≤ 1} ∧
      (∃ φ : U ≃ₜ U, φ '' (L : Set U) = L') ∧ ¬L.IsotopicB L' := by
  have key : ∀ c : ℂ, ‖c‖ ≠ 1 → ‖c - 3‖ ≠ 1 → ∃ L : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) U,
      Subtype.val '' (L : Set U) = {x : ℂ × ℝ | ‖x.1 - c‖ = 1 ∧ |x.2| ≤ 1} := by
    intro c hc hc'
    obtain ⟨L, hL⟩ := FramedLink.exists_of_forall_mem_opens (U := U) (isBandFamily_cylinder c)
      fun _ p => (hU _).2 ⟨circle_ne_zero hc p.1, circle_ne hc' p.1⟩
    exact ⟨L, hL.trans (bandSet_cylinder c)⟩
  obtain ⟨L, hL⟩ := key 0 (by simp) (by norm_num)
  obtain ⟨L', hL'⟩ := key 3 (by norm_num) (by simp)
  have hL0 : Subtype.val '' (L : Set U) = {x : ℂ × ℝ | ‖x.1‖ = 1 ∧ |x.2| ≤ 1} := by
    simpa using hL
  have hmem : ∀ {K : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) U} {x : U},
      x ∈ (K : Set U) ↔ (x : ℂ × ℝ) ∈ Subtype.val '' (K : Set U) := fun {K x} =>
    ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => Subtype.val_injective hyx ▸ hy⟩
  let e : ℂ × ℝ ≃ₜ ℂ × ℝ := (Homeomorph.subLeft (3 : ℂ)).prodCongr (Homeomorph.refl ℝ)
  have he : ∀ x : ℂ × ℝ, x ∈ U ↔ e x ∈ U := by
    intro x
    rw [hU, hU]
    show x.1 ≠ 0 ∧ x.1 ≠ 3 ↔ 3 - x.1 ≠ 0 ∧ 3 - x.1 ≠ 3
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => h2 (by linear_combination -h),
        fun h => h1 (by linear_combination -h)⟩,
      fun ⟨h1, h2⟩ => ⟨fun h => h2 (by rw [h, sub_zero]), fun h => h1 (by rw [h, sub_self])⟩⟩
  refine ⟨L, L', hL0, hL', ⟨e.subtype he, ?_⟩, not_isotopic_of_forall_ne
    (fun x hx => ((hU x).1 hx).1) hL0 hL'⟩
  ext y
  rw [hmem, hL']
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' := hmem.1 hx
    rw [hL0] at hx'
    show ‖(3 - (x : ℂ × ℝ).1) - 3‖ = 1 ∧ |(x : ℂ × ℝ).2| ≤ 1
    rw [sub_sub_cancel_left, norm_neg]
    exact hx'
  · intro hy
    refine ⟨e.subtype he y, ?_, Subtype.ext (Prod.ext (sub_sub_cancel 3 _) rfl)⟩
    rw [hmem, hL0]
    show ‖3 - (y : ℂ × ℝ).1‖ = 1 ∧ |(y : ℂ × ℝ).2| ≤ 1
    rw [norm_sub_rev]
    exact hy

end Skein.AxisCylinders
