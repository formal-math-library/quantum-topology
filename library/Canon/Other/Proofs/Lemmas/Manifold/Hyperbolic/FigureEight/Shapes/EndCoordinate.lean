import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.EndPath
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Homotopy.Lifting

/-!
# The bent coordinate of the developed slices

Along a path from the complete structure the developed slices, scaled so that the number
`1 + (m - 1/m) z` reads `1 + u z`, are bent images of a coordinate `K`, continuous in parameter,
depth and point, which is the horizontal coordinate at the regular pair; the meridian adds one to
it and the longitude a number `T` with `u T = w`.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.Parameters.IsEndPath.exists_endCoordinate`
-/

noncomputable section

open Matrix Set Filter Topology
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3.FigureEight.Parameters

open EisensteinInt LatticeCusp
open scoped QuadraticAlgebra

/-- The number `(exp (u / 2) - exp (-u / 2)) / u`, completed at zero. -/
def endScale (u : ℂ) : ℂ := Complex.exp (-u / 2) * expSlope u

/-- The defining equation of the scale. -/
theorem mul_endScale (u : ℂ) :
    u * endScale u = Complex.exp (u / 2) - Complex.exp (-u / 2) := by
  rw [endScale, mul_left_comm, mul_expSlope, mul_sub, mul_one, ← Complex.exp_add]
  congr 2
  ring

/-- The scale is continuous. -/
theorem continuous_endScale : Continuous endScale := by
  have := continuous_expSlope
  unfold endScale
  fun_prop

/-- The scale is one at zero. -/
theorem endScale_zero : endScale 0 = 1 := by simp [endScale, expSlope]

/-- The domain of parameters, depths and horizontal coordinates. -/
abbrev endDomain : Set (ℝ × ℝ × ℂ) := univ ×ˢ Ioo 0 sliceBound ×ˢ univ

/-- The scaled horizontal coordinate of the developed slice point. -/
def scaledBase (Q : ℝ → Parameters) (u : ℝ → ℂ) (x : ℝ × ℝ × ℂ) : ℂ :=
  endScale (u x.1) * (sliceImage Q x.1 x.2.1 x.2.2).base

/-- A coordinate of the slices whose bent image is the scaled horizontal coordinate, equal to the
coordinate at the regular pairs and equivariant for the two translations. -/
structure IsEndCoordinate (Q : ℝ → Parameters) (u w : ℝ → ℂ) (K : ℝ × ℝ × ℂ → ℂ) (T : ℝ → ℂ) :
    Prop where
  continuousOn : ContinuousOn K endDomain
  continuous_modulus : Continuous T
  of_nonpos : ∀ t ≤ 0, T t = toComplex longitude ∧ ∀ e ∈ Ioo 0 sliceBound, ∀ z, K (t, e, z) = z
  mul_modulus : ∀ t, u t * T t = w t
  bendBase_eq : ∀ t, ∀ e ∈ Ioo 0 sliceBound, ∀ z,
    bendBase (u t) (K (t, e, z)) = scaledBase Q u (t, e, z)
  add_one : ∀ t, ∀ e ∈ Ioo 0 sliceBound, ∀ z, K (t, e, z + 1) = K (t, e, z) + 1
  add_longitude : ∀ t, ∀ e ∈ Ioo 0 sliceBound, ∀ z,
    K (t, e, z + toComplex longitude) = K (t, e, z) + T t

namespace IsEndPath

variable {Q : ℝ → Parameters} {u w : ℝ → ℂ} (hQ : IsEndPath Q u w)
include hQ

/-- The scaled coordinate is continuous. -/
theorem continuousOn_scaledBase : ContinuousOn (scaledBase Q u) endDomain :=
  (continuous_endScale.comp (hQ.continuous_length.comp continuous_fst)).continuousOn.mul
    (continuous_base.comp_continuousOn hQ.continuousOn_sliceImage)

/-- The number of the developed slice point in terms of the scaled coordinate. -/
theorem endFactor_eq (x : ℝ × ℝ × ℂ) :
    (Q x.1).endFactor (sliceImage Q x.1 x.2.1 x.2.2).base = 1 + u x.1 * scaledBase Q u x := by
  rw [endFactor, scaledBase, ← mul_assoc, mul_endScale, hQ.eigen_eq, ← Complex.exp_neg, neg_div]

/-- The developed slices have such a coordinate. -/
theorem exists_endCoordinate : ∃ K T, IsEndCoordinate Q u w K T := by
  let depthAt : ℝ → ℝ := fun s => sliceBound / (1 + Real.exp s)
  have hB : (0 : ℝ) < sliceBound := by norm_num [sliceBound]
  have hdm : ∀ s, depthAt s ∈ Ioo 0 sliceBound := fun s =>
    ⟨div_pos hB (by positivity), div_lt_self hB (lt_add_of_pos_right 1 (Real.exp_pos s))⟩
  have hdc : Continuous depthAt := continuous_const.div (by fun_prop) fun s => by positivity
  let G : C(ℝ × ℂ × ℝ, {z : ℂ // z ≠ 0}) :=
    ⟨fun x => ⟨_, hQ.endFactor_ne_zero x.1 (hdm x.2.2) x.2.1⟩, by
      refine Continuous.subtype_mk ?_ _
      have hm : Continuous fun x : ℝ × ℂ × ℝ => (Q x.1).eigen :=
        hQ.continuous_eigen.comp continuous_fst
      exact continuous_const.add ((hm.sub (hm.inv₀ fun x => (hQ.isPositive x.1).eigen_ne_zero)).mul
        (continuous_base.comp (hQ.continuousOn_sliceImage.comp_continuous
          (f := fun x : ℝ × ℂ × ℝ => (x.1, depthAt x.2.2, x.2.1)) (by fun_prop)
          fun x => ⟨trivial, hdm _, trivial⟩)))⟩
  have hG0 : ∀ x : ℝ × ℂ × ℝ, x.1 ≤ 0 → (G x : ℂ) = 1 := fun x hx => by
    show (Q x.1).endFactor _ = 1
    rw [(hQ.of_nonpos x.1 hx).1]
    simp [endFactor, regular]
  obtain ⟨L₀, ⟨hL00, hL₀⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts G
    (0, 0, 0) 0 (Subtype.ext (by simp [hG0]))
  have hexp : ∀ x, Complex.exp (L₀ x) = G x := fun x =>
    congrArg Subtype.val (congrFun hL₀ x)
  have unique : ∀ {F F' : ℝ × ℂ × ℝ → ℂ}, Continuous F → Continuous F' →
      (∀ x, Complex.exp (F x) = Complex.exp (F' x)) → F (0, 0, 0) = F' (0, 0, 0) → F = F' :=
    fun hF hF' hee h0 => Complex.isCoveringMap_exp.eq_of_comp_eq hF hF'
      (funext fun x => Subtype.ext (hee x)) _ h0
  have hzero : ∀ x : ℝ × ℂ × ℝ, x.1 ≤ 0 → L₀ x = 0 := fun x hx => by
    have h := congrFun (unique (F := fun y : ℝ × ℂ × ℝ => L₀ (min y.1 0, y.2)) (F' := fun _ => 0)
      (by fun_prop) continuous_const (fun y => by
        rw [hexp, hG0 _ (min_le_right _ _), Complex.exp_zero]) (by simpa using hL00)) x
    simpa [min_eq_left hx] using h
  -- translations shift the logarithm
  have shiftEq : ∀ (a : ℂ) (k : ℝ → ℂ), Continuous k → k 0 = 0 →
      (∀ t, ∀ e ∈ Ioo 0 sliceBound, ∀ z, (Q t).endFactor (sliceImage Q t e (z + a)).base =
        Complex.exp (k t) * (Q t).endFactor (sliceImage Q t e z).base) →
      ∀ t z s, L₀ (t, z + a, s) = L₀ (t, z, s) + k t := by
    intro a k hk hk0 hmul t z s
    refine congrFun (unique (F := fun x : ℝ × ℂ × ℝ => L₀ (x.1, x.2.1 + a, x.2.2))
      (F' := fun x => L₀ x + k x.1) (by fun_prop) (by fun_prop) (fun x => ?_) ?_) (t, z, s)
    · rw [Complex.exp_add, hexp, hexp, mul_comm]
      exact hmul x.1 _ (hdm _) x.2.1
    · simp [hzero, hk0]
  let L : ℝ × ℝ × ℂ → ℂ := fun x => L₀ (x.1, x.2.2, Real.log (sliceBound / x.2.1 - 1))
  have hpos : ∀ e ∈ Ioo 0 sliceBound, 0 < sliceBound / e - 1 := fun e he =>
    sub_pos.2 ((one_lt_div he.1).2 he.2)
  have hLc : ContinuousOn L endDomain := by
    refine L₀.continuous.comp_continuousOn (continuousOn_fst.prodMk
      ((continuousOn_snd.comp continuousOn_snd (mapsTo_univ _ _)).prodMk
        (ContinuousOn.log ?_ fun x hx => (hpos _ hx.2.1).ne')))
    exact (continuousOn_const.div (continuousOn_fst.comp continuousOn_snd (mapsTo_univ _ _))
      fun x hx => hx.2.1.1.ne').sub continuousOn_const
  have hinv : ∀ e ∈ Ioo 0 sliceBound, depthAt (Real.log (sliceBound / e - 1)) = e := fun e he => by
    simp only [depthAt, Real.exp_log (hpos e he), add_sub_cancel]
    field_simp
  have hLexp : ∀ x ∈ endDomain, Complex.exp (L x) = 1 + u x.1 * scaledBase Q u x := fun x hx => by
    rw [← hQ.endFactor_eq, ← show depthAt (Real.log (sliceBound / x.2.1 - 1)) = x.2.1 from
      hinv _ hx.2.1]
    exact hexp _
  set Y := scaledBase Q u
  let K : ℝ × ℝ × ℂ → ℂ := fun x => if u x.1 = 0 then Y x else L x / u x.1
  have hY0 : ∀ x : ℝ × ℝ × ℂ, x.1 ≤ 0 → x.2.1 ∈ Ioo 0 sliceBound → Y x = x.2.2 := fun x hx he => by
    simp only [Y, scaledBase, sliceImage_of_nonpos hQ hx, (hQ.of_nonpos x.1 hx).2.1, endScale_zero,
      (slicePoint_spec he x.2.2).2.1, one_mul]
  have hne : ∀ t, 0 < t → u t ≠ 0 := fun t ht h =>
    hQ.length_ne_zero t ht (by rw [h, Complex.exp_zero])
  have hKc : ContinuousOn K endDomain := by
    have hopen : IsOpen endDomain := isOpen_univ.prod (isOpen_Ioo.prod isOpen_univ)
    have huc : Continuous fun x : ℝ × ℝ × ℂ => u x.1 := hQ.continuous_length.comp continuous_fst
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    have hLx := hLc.continuousAt (hopen.mem_nhds hx)
    rcases lt_or_ge 0 x.1 with ht | ht
    · refine (hLx.div huc.continuousAt (hne _ ht)).congr ?_
      filter_upwards [huc.continuousAt.eventually_ne (hne _ ht)] with y hy
      simp [K, hy]
    · -- near the regular pairs the coordinate is the slope of the principal logarithm
      let slope : ℂ → ℂ := dslope (fun y => Complex.log (1 + y)) 0
      have hd : DifferentiableAt ℂ (fun y => Complex.log (1 + y)) 0 :=
        (differentiableAt_id.const_add 1).clog (by simp)
      have hs1 : slope 0 = 1 := by
        rw [show slope 0 = deriv (fun y => Complex.log (1 + y)) 0 from dslope_same _ _]
        have h := ((hasDerivAt_id (0 : ℂ)).const_add 1).clog (show 1 + (0 : ℂ) ∈ _ by simp)
        simpa using h.deriv
      have hslope : ContinuousAt slope 0 := continuousAt_dslope_same.2 hd
      have hYx := hQ.continuousOn_scaledBase.continuousAt (hopen.mem_nhds hx)
      have hu0 : u x.1 = 0 := (hQ.of_nonpos x.1 ht).2.1
      have hp : ContinuousAt (fun y => u y.1 * Y y) x := huc.continuousAt.mul hYx
      have hL0 : L x = 0 := hzero _ ht
      have hcomp : ContinuousAt (fun y => Y y * slope (u y.1 * Y y)) x :=
        hYx.mul (ContinuousAt.comp_of_eq hslope hp (by simp [hu0]))
      refine hcomp.congr ?_
      filter_upwards [hopen.mem_nhds hx,
        (Complex.continuous_im.continuousAt.comp hLx).preimage_mem_nhds
          (Ioo_mem_nhds (a := -Real.pi) (b := Real.pi) (by simp [hL0, Real.pi_pos])
            (by simp [hL0, Real.pi_pos]))] with y hy hy'
      by_cases h0 : u y.1 = 0
      · simp [K, h0, hs1]
      · have hlog : Complex.log (1 + u y.1 * Y y) = L y := by
          rw [← hLexp y hy, Complex.log_exp hy'.1 hy'.2.le]
        have hs := sub_smul_dslope (fun y => Complex.log (1 + y)) 0 (u y.1 * Y y)
        simp only [sub_zero, add_zero, Complex.log_one, smul_eq_mul, hlog] at hs
        simp only [K, h0, if_false]
        rw [eq_div_iff h0]
        linear_combination hs
  set lam := toComplex longitude with hlam
  have hB2 : sliceBound / 2 ∈ Ioo 0 sliceBound := ⟨half_pos hB, half_lt_self hB⟩
  let T : ℝ → ℂ := fun t => K (t, sliceBound / 2, lam) - K (t, sliceBound / 2, 0)
  have hK0 : ∀ t ≤ 0, ∀ e ∈ Ioo 0 sliceBound, ∀ z, K (t, e, z) = z := fun t ht e he z => by
    simp only [K, (hQ.of_nonpos t ht).2.1, if_true]
    exact hY0 _ ht he
  have hT0 : ∀ t ≤ 0, T t = lam := fun t ht => by simp [T, hK0 t ht _ hB2]
  have hLshift : ∀ t, ∀ e ∈ Ioo 0 sliceBound, ∀ z, L (t, e, z + 1) = L (t, e, z) + u t ∧
      L (t, e, z + lam) = L (t, e, z) + w t := fun t e _ z =>
    ⟨shiftEq 1 u hQ.continuous_length (hQ.of_nonpos 0 le_rfl).2.1
        (fun t e he z => (hQ.endFactor_sliceImage_add t he z).1) t z _,
      shiftEq lam w hQ.continuous_longitude (hQ.of_nonpos 0 le_rfl).2.2
        (fun t e he z => (hQ.endFactor_sliceImage_add t he z).2.2.1) t z _⟩
  have huT : ∀ t, u t * T t = w t := fun t => by
    rcases lt_or_ge 0 t with ht | ht
    · have h := (hLshift t _ hB2 0).2
      simp only [zero_add] at h
      simp only [T, K, hne t ht, if_false, h]
      rw [← sub_div, add_sub_cancel_left, mul_div_cancel₀ _ (hne t ht)]
    · rw [(hQ.of_nonpos t ht).2.1, (hQ.of_nonpos t ht).2.2, zero_mul]
  refine ⟨K, T, hKc, ?_, fun t ht => ⟨hT0 t ht, hK0 t ht⟩, huT, fun t e he z => ?_,
    fun t e he z => ?_, fun t e he z => ?_⟩
  · exact (hKc.comp_continuous (f := fun t => (t, sliceBound / 2, lam)) (by fun_prop)
      fun _ => ⟨trivial, hB2, trivial⟩).sub (hKc.comp_continuous
        (f := fun t => (t, sliceBound / 2, (0 : ℂ))) (by fun_prop) fun _ => ⟨trivial, hB2, trivial⟩)
  · rcases eq_or_ne (u t) 0 with h0 | h0
    · simp [K, h0, bendBase_zero, Y]
    · refine mul_left_cancel₀ h0 ?_
      rw [mul_bendBase]
      simp only [K, h0, if_false, mul_div_cancel₀ _ h0]
      rw [hLexp _ ⟨trivial, he, trivial⟩]
      ring
  · rcases lt_or_ge 0 t with ht | ht
    · simp only [K, hne t ht, if_false, (hLshift t e he z).1]
      have := hne t ht
      field_simp
    · rw [hK0 t ht e he, hK0 t ht e he]
  · rcases lt_or_ge 0 t with ht | ht
    · have h := huT t
      have h0 := hne t ht
      simp only [K, h0, if_false, ← hlam, (hLshift t e he z).2, ← h]
      field_simp
    · rw [hK0 t ht e he, hK0 t ht e he, hT0 t ht]

end IsEndPath

end Canon.UpperHalfSpace3.FigureEight.Parameters

end
