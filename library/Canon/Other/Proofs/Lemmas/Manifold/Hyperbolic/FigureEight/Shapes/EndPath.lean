import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.BentCusp
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.CuspChart
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.Continuity
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain

/-!
# Developed slices along a path from the complete structure

Along a path of positive pairs leaving the regular one, with logarithms `u` and `w` of the squared
eigenvalues of the meridian and the longitude, the number `1 + (m - 1/m) z` of the developed slice
points is never zero: the parameters at which a slice meets the axis form an open and closed set
which misses the regular pair.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.Parameters.IsEndPath`
* `Canon.UpperHalfSpace3.FigureEight.Parameters.IsEndPath.endFactor_ne_zero`
-/

noncomputable section

open Matrix Set Filter Topology
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3.FigureEight.Parameters

open EisensteinInt LatticeCusp
open scoped QuadraticAlgebra

/-- A continuous path of positive pairs which is regular up to parameter zero, with logarithms of
the squared eigenvalues of the meridian and the longitude, the meridian not parabolic afterwards. -/
structure IsEndPath (Q : ℝ → Parameters) (u w : ℝ → ℂ) : Prop where
  isPositive : ∀ t, (Q t).IsPositive
  continuous_eigen : Continuous fun t => (Q t).eigen
  continuous_root : Continuous fun t => (Q t).root
  continuous_length : Continuous u
  continuous_longitude : Continuous w
  eigen_eq : ∀ t, (Q t).eigen = Complex.exp (u t / 2)
  longitude_sq : ∀ t, (Q t).longitudeLift 0 0 ^ 2 = Complex.exp (w t)
  of_nonpos : ∀ t ≤ 0, Q t = regular ∧ u t = 0 ∧ w t = 0
  length_ne_zero : ∀ t > 0, Complex.exp (u t) ≠ 1

/-- The developed point of the slice point of given depth and horizontal coordinate. -/
def sliceImage (Q : ℝ → Parameters) (t e : ℝ) (z : ℂ) : UpperHalfSpace3 :=
  (Q t).developing (slicePoint e z)

/-- An upper triangular matrix of squared corner `exp a` multiplies heights by `exp (re a)`. -/
theorem height_smul_of_sq_eq_exp {g : SL(2, ℂ)} (h10 : g 1 0 = 0) {a : ℂ}
    (ha : g 0 0 ^ 2 = Complex.exp a) (y : UpperHalfSpace3) :
    (g • y).height = Real.exp a.re * y.height := by
  have hdet := g.det_coe
  rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hdet
  rw [← Complex.norm_exp, ← ha, norm_pow, ← Complex.normSq_eq_norm_sq]
  simp [UpperHalfSpace3.smul_def, poincareExtension, heightFactor, h10,
    eq_inv_of_mul_eq_one_right hdet]
  field_simp

namespace IsEndPath

variable {Q : ℝ → Parameters} {u w : ℝ → ℂ} (hQ : IsEndPath Q u w)
include hQ

/-- The developing maps of the path are continuous in parameter and point together. -/
theorem continuous_developing :
    Continuous fun x : ℝ × UpperHalfSpace3 => (Q x.1).developing x.2 :=
  continuous_developing_family (fun t => (hQ.isPositive t).toIsRiley) hQ.continuous_eigen
    hQ.continuous_root

/-- The developed slices are continuous in parameter, depth and coordinate together. -/
theorem continuousOn_sliceImage :
    ContinuousOn (fun x : ℝ × ℝ × ℂ => sliceImage Q x.1 x.2.1 x.2.2)
      (univ ×ˢ Ioo 0 sliceBound ×ˢ univ) :=
  hQ.continuous_developing.comp_continuousOn (continuousOn_fst.prodMk
    (continuousOn_slicePoint.comp continuousOn_snd fun _ hx => hx.2))

/-- Cusp shifts act on the developed slices by the representation. -/
theorem sliceImage_add (t : ℝ) {e : ℝ} (he : e ∈ Ioo 0 sliceBound) (z : ℂ) :
    sliceImage Q t e (z + 1) = (Q t).meridianMatrix • sliceImage Q t e z ∧
      sliceImage Q t e (z + toComplex longitude) = (Q t).longitudeLift • sliceImage Q t e z := by
  have hP := (hQ.isPositive t).toIsRiley
  obtain ⟨hm, hl⟩ := hP.holonomy_meridian_longitude
  have h1 := slicePoint_add he z 1 0
  have h2 := slicePoint_add he z 0 1
  rw [← toGroup_cuspShift_smul] at h1 h2
  simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero, zero_add] at h1 h2
  constructor
  · rw [sliceImage, h1, developing_smul hP, hm]; rfl
  · rw [sliceImage, h2, developing_smul hP, hl]; rfl

/-- The translations multiply the number and the height by the eigenvalues. -/
theorem endFactor_sliceImage_add (t : ℝ) {e : ℝ} (he : e ∈ Ioo 0 sliceBound) (z : ℂ) :
    (Q t).endFactor (sliceImage Q t e (z + 1)).base =
        Complex.exp (u t) * (Q t).endFactor (sliceImage Q t e z).base ∧
      (sliceImage Q t e (z + 1)).height = Real.exp (u t).re * (sliceImage Q t e z).height ∧
    (Q t).endFactor (sliceImage Q t e (z + toComplex longitude)).base =
        Complex.exp (w t) * (Q t).endFactor (sliceImage Q t e z).base ∧
      (sliceImage Q t e (z + toComplex longitude)).height =
        Real.exp (w t).re * (sliceImage Q t e z).height := by
  have hP := (hQ.isPositive t).toIsRiley
  obtain ⟨h1, h2⟩ := hQ.sliceImage_add t he z
  obtain ⟨g1, g2⟩ := hP.endFactor_smul (sliceImage Q t e z)
  have hm : (Q t).eigen ^ 2 = Complex.exp (u t) := by
    rw [hQ.eigen_eq, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hm] at g1
  rw [hQ.longitude_sq] at g2
  rw [h1, h2]
  exact ⟨g1, height_smul_of_sq_eq_exp (by simp [hP.coe_meridianMatrix])
      (by simp [hP.coe_meridianMatrix, hm]) _, g2,
    height_smul_of_sq_eq_exp hP.longitudeLift_triangular.1 (hQ.longitude_sq t) _⟩

/-- Up to parameter zero the developed slices are the slices. -/
theorem sliceImage_of_nonpos {t : ℝ} (ht : t ≤ 0) (e : ℝ) (z : ℂ) :
    sliceImage Q t e z = slicePoint e z := by
  rw [sliceImage, (hQ.of_nonpos t ht).1, developing_regular]; rfl

/-- Near each point the horizontal coordinates of one developed slice are injective, at all
parameters at once. -/
theorem exists_nhds_injOn {e : ℝ} (he : e ∈ Ioo 0 sliceBound) (z : ℂ) :
    ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ ∀ t, InjOn (fun y => (sliceImage Q t e y).base) V := by
  obtain ⟨U, hU, hslice⟩ := exists_nhds_slice (x := slicePoint e z)
    (by linarith [(slicePoint_spec he z).1])
  have hc : ContinuousAt (fun y => slicePoint e y) z :=
    ((continuousOn_slicePoint.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (show (e, z) ∈ Ioo 0 sliceBound ×ˢ univ from ⟨he, trivial⟩))).comp
      (f := fun y : ℂ => (e, y)) (by fun_prop))
  obtain ⟨V, hV, hVo, hzV⟩ := mem_nhds_iff.1 (hc hU)
  refine ⟨V, hVo, hzV, fun t a ha b hb h => ?_⟩
  obtain ⟨-, ha2, ha3⟩ := slicePoint_spec he a
  obtain ⟨-, hb2, hb3⟩ := slicePoint_spec he b
  exact ha2.symm.trans ((congrArg UpperHalfSpace3.base
    (hslice _ (hQ.isPositive t) _ (hV ha) _ (hV hb) (ha3.trans hb3.symm) h)).trans hb2)

/-- After parameter zero the difference of the meridian's eigenvalue and its inverse is not zero. -/
theorem eigen_sub_inv_ne_zero {t : ℝ} (ht : 0 < t) : (Q t).eigen - (Q t).eigen⁻¹ ≠ 0 := by
  intro h
  refine hQ.length_ne_zero t ht ?_
  have hm := (hQ.isPositive t).eigen_ne_zero
  field_simp at h
  rw [show Complex.exp (u t) = (Q t).eigen ^ 2 by
    rw [hQ.eigen_eq, ← Complex.exp_nat_mul]; congr 1; push_cast; ring]
  linear_combination h

/-- No developed slice point of small depth lies over the finite fixed point of the meridian. -/
theorem endFactor_ne_zero (t : ℝ) {e : ℝ} (he : e ∈ Ioo 0 sliceBound) (z : ℂ) :
    (Q t).endFactor (sliceImage Q t e z).base ≠ 0 := by
  let F : ℝ × ℂ → ℂ := fun x => (Q x.1).endFactor (sliceImage Q x.1 e x.2).base
  have hFc : Continuous F := by
    have hs : Continuous fun x : ℝ × ℂ => sliceImage Q x.1 e x.2 :=
      hQ.continuousOn_sliceImage.comp_continuous
        (f := fun x : ℝ × ℂ => (x.1, e, x.2)) (by fun_prop) fun x => ⟨trivial, he, trivial⟩
    have hm : Continuous fun x : ℝ × ℂ => (Q x.1).eigen :=
      hQ.continuous_eigen.comp continuous_fst
    exact continuous_const.add ((hm.sub (hm.inv₀ fun x => (hQ.isPositive x.1).eigen_ne_zero)).mul
      (continuous_base.comp hs))
  -- a zero has a translate in a compact box
  set lam := toComplex longitude with hlam
  have hper : ∀ s, Function.Periodic (fun y => F (s, y) = 0) 1 ∧
      Function.Periodic (fun y => F (s, y) = 0) lam := fun s =>
    ⟨fun y => propext (by simp [F, (hQ.endFactor_sliceImage_add s he y).1]),
      fun y => propext (by simp [F, lam, (hQ.endFactor_sliceImage_add s he y).2.2.1])⟩
  let box : Set ℂ := (fun x : ℝ × ℝ => (x.1 : ℂ) + x.2 * lam) '' (Icc 0 1 ×ˢ Icc 0 1)
  have hbox : IsCompact box := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hmove : ∀ s y, F (s, y) = 0 → ∃ y' ∈ box, F (s, y') = 0 := by
    intro s y hy
    set b := y.im / (2 * √3)
    set a := y.re with ha
    refine ⟨Int.fract a + Int.fract b * lam,
      ⟨(Int.fract a, Int.fract b), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
        Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩, ?_⟩
    have hye : (y : ℂ) = (Int.fract a + Int.fract b * lam) + ⌊a⌋ * 1 + ⌊b⌋ * lam := by
      have h3 : √3 ≠ 0 := by positivity
      have hb : y.im = (Int.fract b + ⌊b⌋) * (2 * √3) := by
        rw [Int.fract_add_floor]; simp only [b]; field_simp
      apply Complex.ext <;> simp [lam, toComplex_longitude, a]
      linear_combination hb
    rw [hye] at hy
    have h := ((hper s).2.int_mul ⌊b⌋) (Int.fract a + Int.fract b * lam + ⌊a⌋ * 1)
    have h' := ((hper s).1.int_mul ⌊a⌋) (Int.fract a + Int.fract b * lam)
    exact Eq.mp h' (Eq.mp h hy)
  set S : Set ℝ := {s | ∃ y, F (s, y) = 0} with hS
  have hclosed : IsClosed S := by
    have : CompactSpace box := isCompact_iff_compactSpace.1 hbox
    have hS' : S = Prod.fst '' {x : ℝ × box | F (x.1, x.2) = 0} := by
      ext s
      refine ⟨fun ⟨y, hy⟩ => ?_, fun ⟨x, hx, hxs⟩ => ⟨x.2, hxs ▸ hx⟩⟩
      obtain ⟨y', hy', h⟩ := hmove s y hy
      exact ⟨(s, ⟨y', hy'⟩), h, rfl⟩
    rw [hS']
    exact isClosedMap_fst_of_compactSpace _ (isClosed_eq (hFc.comp (by fun_prop)) continuous_const)
  have hopen : IsOpen S := by
    refine isOpen_iff_mem_nhds.2 fun s ⟨y, hy⟩ => ?_
    have hs : 0 < s := not_le.1 fun hle => by
      obtain ⟨h1, -, -⟩ := hQ.of_nonpos s hle
      simp [F, endFactor, h1, regular] at hy
    obtain ⟨V, hVo, hyV, hinj⟩ := hQ.exists_nhds_injOn he y
    have hopen : IsOpen ((fun x : ℝ × ℂ => (x.1, F x)) '' (Ioi 0 ×ˢ V)) := by
      refine isOpen_image_of_continuousOn_injOn (isOpen_Ioi.prod hVo)
        (continuous_fst.prodMk hFc).continuousOn fun a ha b hb hab => ?_
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hab
      simp only at h1 h2
      refine Prod.ext h1 (hinj a.1 ha.2 hb.2 ?_)
      simp only [F, endFactor, ← h1, add_right_inj] at h2
      exact mul_left_cancel₀ (hQ.eigen_sub_inv_ne_zero ha.1) h2
    have hmem := hopen.mem_nhds ⟨(s, y), ⟨hs, hyV⟩, rfl⟩
    simp only [hy] at hmem
    filter_upwards [(Continuous.prodMk_left (0 : ℂ)).continuousAt.preimage_mem_nhds hmem]
      with r hr
    obtain ⟨x, -, hx⟩ := hr
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hx
    exact ⟨x.2, by rwa [← (show x.1 = r from h1)]⟩
  intro hzero
  have hempty : S = ∅ := (isClopen_iff.1 ⟨hclosed, hopen⟩).resolve_right fun h => by
    obtain ⟨y, hy⟩ : (0 : ℝ) ∈ S := h ▸ mem_univ _
    obtain ⟨h1, -, -⟩ := hQ.of_nonpos 0 le_rfl
    simp [F, endFactor, h1, regular] at hy
  exact (hempty ▸ notMem_empty t : t ∉ S) ⟨z, hzero⟩

end IsEndPath

end Canon.UpperHalfSpace3.FigureEight.Parameters

end
