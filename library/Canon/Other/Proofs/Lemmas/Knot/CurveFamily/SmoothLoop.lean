import Canon.Other.Proofs.Knot.Sphere.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Smooth loops in the complement of a closed subset of the sphere

Every loop in an open subset of the three-sphere is homotopic to a continuously differentiable
loop; if the base point is not the north pole, the latter may avoid the north pole.
-/

noncomputable section

open MeasureTheory Metric Set
open scoped Topology

namespace Canon

/-- A continuous function of period one is close to a smooth one with the same period and the same
value at zero. -/
lemma exists_periodic_contDiff_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : Continuous f) (hfp : Function.Periodic f 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ g : ℝ → E, ContDiff ℝ 1 g ∧ Function.Periodic g 1 ∧ g 0 = f 0 ∧ ∀ t, dist (g t) (f t) ≤ ε := by
  obtain ⟨δ, hδ, hclose⟩ := uniformContinuousOn_iff_le.1
    (isCompact_Icc (a := (-1 : ℝ)) (b := 2) |>.uniformContinuousOn_of_continuous hf.continuousOn)
    (ε / 2) (half_pos hε)
  set r := min δ 1
  have hr : 0 < r := lt_min hδ one_pos
  let φ : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  set G : ℝ → E := convolution (φ.normed volume) f (ContinuousLinearMap.lsmul ℝ ℝ) volume with hG
  have hGp : Function.Periodic G 1 := fun t => by
    simp only [hG, convolution_lsmul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [show t + 1 - u = t - u + 1 by ring, hfp (t - u)]
  have hG1 : ContDiff ℝ 1 G :=
    φ.hasCompactSupport_normed.contDiff_convolution_left (n := 1) _ φ.contDiff_normed
      hf.locallyIntegrable
  have hGf : ∀ t, dist (G t) (f t) ≤ ε / 2 := fun t => by
    refine φ.dist_normed_convolution_le hf.aestronglyMeasurable fun y hy => ?_
    have hy' : dist y t < r := mem_ball.1 hy
    set m : ℤ := ⌊t⌋
    have h1 := Int.floor_le t
    have h2 := Int.lt_floor_add_one t
    have hr1 : r ≤ 1 := min_le_right δ 1
    rw [Real.dist_eq, abs_lt] at hy'
    rw [← hfp.sub_int_mul_eq m (x := y), ← hfp.sub_int_mul_eq m (x := t), mul_one]
    refine hclose _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩ ?_
    rw [Real.dist_eq, sub_sub_sub_cancel_right, abs_le]
    constructor <;> linarith [min_le_left δ 1]
  refine ⟨fun t => G t - (G 0 - f 0), hG1.sub contDiff_const, fun t => ?_, by simp, fun t => ?_⟩
  · simp only [hGp t]
  · calc dist (G t - (G 0 - f 0)) (f t) ≤ dist (G t - (G 0 - f 0)) (G t) + dist (G t) (f t) :=
          dist_triangle _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, ← dist_eq_norm]
          exact hGf 0) (hGf t)
      _ = ε := add_halves ε

/-- The radial projection of a non-zero vector of `ℝ⁴` to the sphere. -/
def radialPoint (v : EuclideanSpace ℝ (Fin 4)) (hv : v ≠ 0) : SphereThree :=
  ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hv)⟩

/-- Every loop in an open subset of the sphere based off the north pole is homotopic to the image
of a continuously differentiable loop of `ℝ³`. -/
theorem exists_contDiff_loop {U : Set SphereThree} (hU : IsOpen U) {x : ↥U}
    (hx : (x : SphereThree) ≠ SphereThree.northPole) (p : Path x x) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ 1 γ ∧ Function.Periodic γ 1 ∧
      (∀ t, toSphereThree (γ t) ∈ U) ∧ ∃ q : Path x x,
        (∀ t : unitInterval, (q t : SphereThree) = toSphereThree (γ t)) ∧ p.Homotopic q := by
  set W : Set (EuclideanSpace ℝ (Fin 4)) := {v | ∃ hv : v ≠ 0, radialPoint v hv ∈ U} with hW
  have hW' : IsOpen W := by
    have hc : Continuous fun v : {v : EuclideanSpace ℝ (Fin 4) // v ≠ 0} => radialPoint v.1 v.2 :=
      ((continuous_subtype_val.norm.inv₀ fun v => norm_ne_zero_iff.2 v.2).smul
        continuous_subtype_val).subtype_mk _
    have h := (isOpen_compl_singleton (x := (0 : EuclideanSpace ℝ (Fin 4)))).isOpenEmbedding_subtypeVal
      |>.isOpenMap _ (hU.preimage hc)
    convert h using 1
    ext v
    exact ⟨fun ⟨hv, h⟩ => ⟨⟨v, hv⟩, h, rfl⟩, fun ⟨⟨w, hw⟩, h, e⟩ => e ▸ ⟨hw, h⟩⟩
  have hrad : ∀ q : SphereThree, ∀ hq, radialPoint (q : EuclideanSpace ℝ (Fin 4)) hq = q :=
    fun q hq => Subtype.ext (by simp [radialPoint, mem_sphere_zero_iff_norm.1 q.2])
  set f : ℝ → EuclideanSpace ℝ (Fin 4) := fun t =>
    ((p.extend (Int.fract t) : ↥U) : SphereThree) with hf
  have hfc : Continuous f := ContinuousOn.comp_fract''
    (f := fun t => (((p.extend t : ↥U) : SphereThree) : EuclideanSpace ℝ (Fin 4)))
    ((continuous_subtype_val.comp (continuous_subtype_val.comp p.continuous_extend)).continuousOn)
    (by simp)
  have hfp : Function.Periodic f 1 := fun t => by simp only [hf, Int.fract_add_one]
  have hfI : ∀ t : unitInterval, f t = ((p t : ↥U) : SphereThree) := fun t => by
    rcases eq_or_lt_of_le t.2.2 with h | h
    · have ht : t = 1 := Subtype.ext h
      subst ht
      simp [hf]
    · simp only [hf, Int.fract_eq_self.2 ⟨t.2.1, h⟩, p.extend_apply t.2]
  have hsub : f '' Icc 0 1 ⊆ W := by
    rintro _ ⟨t, -, rfl⟩
    exact ⟨ne_zero_of_mem_unit_sphere _, by rw [hrad]; exact (p.extend _).2⟩
  obtain ⟨ε, hε, hεW⟩ := (isCompact_Icc.image hfc).exists_thickening_subset_open hW' hsub
  obtain ⟨g, hg, hgp, hg0, hgf⟩ := exists_periodic_contDiff_near hfc hfp
    (show 0 < ε / 4 by positivity)
  -- a small direction in which to leave the axis of the poles
  set N : EuclideanSpace ℝ (Fin 4) := SphereThree.northPole.1
  set σ : ℝ → ℝ := fun t => Real.sin (Real.pi * t) ^ 2 with hσ
  have hσc : ContDiff ℝ 1 σ := by simp only [hσ]; fun_prop
  have hσ1 : ∀ t, 0 ≤ σ t ∧ σ t ≤ 1 := fun t => ⟨sq_nonneg _, Real.sin_sq_le_one _⟩
  have hσpos : ∀ t ∈ Ioo (0 : ℝ) 1, σ t ≠ 0 := fun t ht => pow_ne_zero _
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1) (by nlinarith [Real.pi_pos, ht.2])).ne'
  have hF : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => (σ z.1)⁻¹ • (z.2 • N - g z.1))
      (Ioo (0 : ℝ) 1 ×ˢ univ) :=
    ((hσc.comp contDiff_fst).contDiffOn.inv fun z hz => hσpos _ hz.1).smul
      (((contDiff_snd.smul contDiff_const).sub (hg.comp contDiff_fst)).contDiffOn)
  obtain ⟨c, hc, hc'⟩ := (hF.dense_compl_image_of_dimH_lt_finrank
    ((convex_Ioo _ _).prod convex_univ) subset_rfl (lt_of_le_of_lt (dimH_mono (subset_univ _)) (by
      rw [Real.dimH_univ_eq_finrank]; simp; norm_num))).exists_dist_lt 0 (show 0 < ε / 4 by positivity)
  rw [dist_zero_left] at hc'
  set h : ℝ → EuclideanSpace ℝ (Fin 4) := fun t => g t + σ t • c with hh
  have hhf : ∀ t, dist (h t) (f t) < ε := fun t => by
    have h1 : ‖σ t • c‖ < ε / 4 := by
      refine lt_of_le_of_lt ?_ hc'
      rw [norm_smul, Real.norm_of_nonneg (hσ1 t).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hσ1 t).2
    have h2 := hgf t
    have h3 : dist (h t) (g t) = ‖σ t • c‖ := by simp [hh]
    linarith [dist_triangle (h t) (g t) (f t)]
  have hσp : Function.Periodic σ 1 := fun t => by
    simp only [hσ, mul_add, mul_one, Real.sin_add_pi, neg_sq]
  have hhp : Function.Periodic h 1 := fun t => by simp only [hh, hgp t, hσp t]
  have hball : ∀ (u t : ℝ), u ∈ Icc (0 : ℝ) 1 → (1 - u) • f t + u • h t ∈ W := fun u t hu => by
    refine hεW (mem_thickening_iff.2 ⟨f t, ?_, ?_⟩)
    · exact ⟨Int.fract t, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
        by simp only [hf, Int.fract_fract]⟩
    · rw [dist_eq_norm, show (1 - u) • f t + u • h t - f t = u • (h t - f t) by module, norm_smul,
        Real.norm_of_nonneg hu.1, ← dist_eq_norm]
      exact lt_of_le_of_lt (mul_le_of_le_one_left dist_nonneg hu.2) (hhf t)
  have hhW : ∀ t, h t ∈ W := fun t => by simpa using hball 1 t (right_mem_Icc.2 zero_le_one)
  have h0 : h 0 = ((x : SphereThree) : EuclideanSpace ℝ (Fin 4)) := by
    simp [hh, hσ, hg0, hf]
  set P : ℝ → SphereThree := fun t => radialPoint (h t) (hhW t).1 with hP
  have hPN : ∀ t, P t ≠ SphereThree.northPole := fun t e => by
    have ht : P (Int.fract t) = SphereThree.northPole := by
      rw [← e]
      refine Subtype.ext ?_
      have : h (Int.fract t) = h t := by
        rw [Int.fract, ← mul_one (⌊t⌋ : ℝ)]
        exact hhp.sub_int_mul_eq _
      simp [hP, radialPoint, this]
    rcases eq_or_lt_of_le (Int.fract_nonneg t) with h' | h'
    · refine hx ?_
      rw [← ht, ← h']
      refine Subtype.ext ?_
      simp [hP, radialPoint, h0, mem_sphere_zero_iff_norm.1 (x : SphereThree).2]
    · refine hc ⟨(Int.fract t, ‖h (Int.fract t)‖), ⟨⟨h', Int.fract_lt_one t⟩, trivial⟩, ?_⟩
      have hne := (hhW (Int.fract t)).1
      have hsN : ‖h (Int.fract t)‖ • N = h (Int.fract t) := by
        rw [show N = ‖h (Int.fract t)‖⁻¹ • h (Int.fract t) from
          (congrArg Subtype.val ht).symm, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hne),
          one_smul]
      simp only [hsN]
      simp only [hh, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hσpos _
        ⟨h', Int.fract_lt_one t⟩), one_smul]
  have hP4 : ContDiff ℝ 1 fun t => (P t : EuclideanSpace ℝ (Fin 4)) := by
    have hh1 : ContDiff ℝ 1 h := hg.add (hσc.smul contDiff_const)
    exact ((hh1.norm ℝ fun t => (hhW t).1).inv fun t => norm_ne_zero_iff.2 (hhW t).1).smul hh1
  have hP3 : ∀ t, (1 : ℝ) - (P t : EuclideanSpace ℝ (Fin 4)) 3 ≠ 0 := fun t =>
    sub_ne_zero.2 fun e => hPN t ((SphereThree.eq_northPole_iff _).2 e.symm)
  refine ⟨fun t => ofSphereThree (P t), ?_, fun t => ?_, fun t => ?_, ?_⟩
  · refine contDiff_euclidean.2 fun j => ?_
    have hcoord := fun k => (contDiff_euclidean.1 hP4) k
    fin_cases j <;> simp [ofSphereThree] <;>
      exact (hcoord _).div (contDiff_const.sub (hcoord 3)) hP3
  · refine congrArg ofSphereThree (Subtype.ext ?_)
    simp [hP, radialPoint, hhp t]
  · rw [toSphereThree_ofSphereThree (hPN t)]
    exact (hhW t).2
  · have hUP : ∀ t, P t ∈ U := fun t => (hhW t).2
    have hPc : Continuous P := hP4.continuous.subtype_mk _
    have he0 : P 0 = (x : SphereThree) := Subtype.ext <| by
      simp [hP, radialPoint, h0, mem_sphere_zero_iff_norm.1 (x : SphereThree).2]
    have he1 : P 1 = (x : SphereThree) := by
      rw [← he0]
      refine Subtype.ext ?_
      have := hhp 0
      rw [zero_add] at this
      simp [hP, radialPoint, this]
    let q : Path x x :=
      { toFun := fun t => ⟨P t, hUP t⟩
        continuous_toFun := (hPc.comp continuous_subtype_val).subtype_mk _
        source' := Subtype.ext he0
        target' := Subtype.ext he1 }
    refine ⟨q, fun t => (toSphereThree_ofSphereThree (hPN t)).symm, ⟨?_⟩⟩
    let H : unitInterval × unitInterval → EuclideanSpace ℝ (Fin 4) := fun z =>
      (1 - (z.1 : ℝ)) • f z.2 + (z.1 : ℝ) • h z.2
    have hHc : Continuous H := by
      have hh1 : Continuous h := (hg.add (hσc.smul contDiff_const)).continuous
      simp only [H]
      fun_prop
    have hHW : ∀ z, H z ∈ W := fun z => hball _ _ z.1.2
    have hend : ∀ z : unitInterval × unitInterval, z.2 = 0 ∨ z.2 = 1 →
        H z = ((x : SphereThree) : EuclideanSpace ℝ (Fin 4)) := fun z hz => by
      have e : f z.2 = ((x : SphereThree) : EuclideanSpace ℝ (Fin 4)) ∧
          h z.2 = ((x : SphereThree) : EuclideanSpace ℝ (Fin 4)) := by
        rcases hz with hz | hz <;> rw [hz]
        · exact ⟨by simp [hf], by simpa using h0⟩
        · refine ⟨by simp [hf], ?_⟩
          simpa [h0] using hhp 0
      simp only [H, e.1, e.2, ← add_smul, sub_add_cancel, one_smul]
    exact
      { toFun := fun z => ⟨radialPoint (H z) (hHW z).1, (hHW z).2⟩
        continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
          ((hHc.norm.inv₀ fun z => norm_ne_zero_iff.2 (hHW z).1).smul hHc) _) _
        map_zero_left := fun t => Subtype.ext <| Subtype.ext <| by
          simp [radialPoint, H, hfI]
        map_one_left := fun t => Subtype.ext <| Subtype.ext <| by
          simp [radialPoint, H, q, hP]
        prop' := fun u t ht => Subtype.ext <| Subtype.ext <| by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
          have := hend (u, t) ht
          simp only [radialPoint, ContinuousMap.coe_mk, this]
          rcases ht with rfl | rfl <;> simp }

end Canon
