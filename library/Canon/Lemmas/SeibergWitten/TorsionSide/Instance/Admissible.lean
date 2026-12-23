/-
The integral classes of regular data are admissible.
-/
import Canon.Lemmas.Manifold.PeriodExact
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Datum
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.EndPeriods
import Canon.Lemmas.SeibergWitten.TorsionSide.MonopoleValuation

/-!
# The classes of data are admissible

On an end the form of the class of a datum is the differential of the first of the linear
coordinates, so its values on the two circles of the torus are not both zero.  Without ends the
zero class is excluded by the chamber.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.isAdmissible`.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Manifold Module AlgebraicTopology CircleLattice SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.Data

open Cylinder

attribute [local instance] finrank_real_complex_fact'

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.Data b)

/-- The monomial of a coordinate map on an end, in linear coordinates and on the torus. -/
theorem exists_monomial (i : Fin P.numEnds) (j : Fin n) :
    ∃ (m k : ℤ) (g : Torus × ℝ → ℝ), ContMDiff endModel 𝓘(ℝ) ∞ g ∧
      (∀ y, d.circleMap j (P.endCollar i y) = turn (m * y 0 + k * y 1 + g (torusCover y))) ∧
      ∀ (p q : integralH1 Torus →+ ℤ), IsWindingHom (fun z : Torus => (z.1 : ℂ)) p →
        IsWindingHom (fun z : Torus => (z.2 : ℂ)) q → ∀ c : integralH1 Torus,
          b.coord j (P.classMap (integralH1.map (P.torus i) c)) = m * p c + k * q c := by
  obtain ⟨m, k, g, hg, hF⟩ := exists_monomial_mul_turn
    ((d.contMDiff_circleMap j).comp (P.isLocalDiffeomorph_torusEnd i).contMDiff)
    fun q => (d.isWindingHom_circleMap j).2.1 (P.torusEnd i q)
  refine ⟨m, k, g, hg, fun y => ?_, fun p q hp hq c => ?_⟩
  · have hturn : ∀ (t : ℝ) (l : ℤ), turn t ^ l = turn (l * t) := fun t l => by
      simp only [turn, ← Complex.exp_int_mul]
      congr 1
      push_cast
      ring
    show (d.circleMap j ∘ P.torusEnd i) (torusCover y) = _
    rw [hF, (coe_torusCover_fst y).1, (coe_torusCover_fst y).2, hturn, hturn, ← turn_add,
      ← turn_add]
  · have h := ((d.isWindingHom_circleMap j).comp_continuousMap (P.torus i))
    have hgc : Continuous fun z : Torus => -g (z, 0) :=
      (hg.continuous.comp (continuous_id.prodMk continuous_const)).neg
    have hprod := isWindingHom_mul h (FrameHodge.isWindingHom_turn hgc)
    have he : (fun z : Torus => d.circleMap j (P.torus i z) * turn (-g (z, 0))) =
        fun z => (z.1 : ℂ) ^ m * (z.2 : ℂ) ^ k := funext fun z => by
      show (d.circleMap j ∘ P.torusEnd i) (z, 0) * _ = _
      rw [hF, mul_assoc, ← turn_add, add_neg_cancel, show turn 0 = 1 by simp [turn], mul_one]
    rw [he, add_zero] at hprod
    exact winding_monomial_eq hprod hp hq c

/-- On each end some coordinate circle of the torus has non-zero value. -/
theorem exists_class_ne_zero (i : Fin P.numEnds) :
    ∃ c : integralH1 Torus, ∑ j, d.periods j *
      (b.coord j (P.classMap (integralH1.map (P.torus i) c)) : ℝ) ≠ 0 := by
  by_contra hne
  push Not at hne
  choose a ha₂ ha using d.exists_angularForm_eq i
  choose m k g hg hturn hclass using d.exists_monomial i
  obtain ⟨p, q, c₁, c₂, hp, hq, h₁₁, h₁₂, h₂₁, h₂₂⟩ := exists_torus_classes
  have hsum : ∀ c, ∑ j, d.periods j * ((m j * p c + k j * q c : ℤ) : ℝ) = 0 := fun c => by
    rw [← hne c]
    exact Finset.sum_congr rfl fun j _ => by rw [hclass j _ _ hp hq]
  have hm : ∑ j, d.periods j * (m j : ℝ) = 0 := by
    simpa [h₁₁, h₁₂] using hsum c₁
  have hk : ∑ j, d.periods j * (k j : ℝ) = 0 := by
    simpa [h₂₁, h₂₂] using hsum c₂
  set A := d.endCoord i with hA
  -- along a period the lift of each coordinate map moves linearly
  have hlin : ∀ (p q : ℤ) (j : Fin n), (m j * p + k j * q : ℝ) =
      ∑ l, A.symm ![(p : ℝ), q, 0] l * a j l := by
    intro p q j
    set v := A.symm ![(p : ℝ), q, 0] with hv
    set y₀ : Fin 3 → ℝ := Pi.single 2 1 with hy₀
    have hv2 : v 2 = 0 := by
      rw [← d.endCoord_two i v, hv, hA, ContinuousLinearEquiv.apply_symm_apply]
      simp
    have hpos : ∀ t : ℝ, 0 < (y₀ + t • v) 2 := fun t => by simp [hy₀, hv2]
    set h : (Fin 3 → ℝ) → ℝ := fun y => m j * A y 0 + k j * A y 1 + g j (torusCover (A y)) with hh
    have hA' : ∀ l, ContDiff ℝ ∞ fun y => A y l := fun l =>
      (contDiff_apply ℝ ℝ l).comp A.contDiff
    have hhs : ContDiff ℝ ∞ h :=
      ((contDiff_const.mul (hA' 0)).add (contDiff_const.mul (hA' 1))).add
        (contMDiff_iff_contDiff.1 (((hg j).comp contMDiff_torusCover).comp A.contDiff.contMDiff))
    have hd : ∀ t : ℝ, HasDerivAt (fun s => h (y₀ + s • v)) (∑ l, v l * a j l) t := fun t => by
      set y := y₀ + t • v
      have hΦ : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (P.endMap i A) y :=
        (((P.isLocalDiffeomorph_torusEnd i).contMDiff.comp contMDiff_torusCover).comp
          A.contDiff.contMDiff).mdifferentiableAt (by simp)
      have hform : ∀ l, fderiv ℝ h y (Pi.single l 1) = a j l := fun l => by
        have e1 := angularForm_comp_mfderiv (((d.contMDiff_circleMap j)).mdifferentiableAt (by simp))
          hΦ (Pi.single l 1 : Fin 3 → ℝ)
        rw [show d.circleMap j ∘ P.endMap i A = fun z => turn (h z) from
          funext fun z => hturn j (A z)] at e1
        have e2 := Manifold.angularForm_exp_apply 𝓘(ℝ, Fin 3 → ℝ)
          (g := h) (x := y) (hhs.contMDiff.mdifferentiableAt (by simp)) ![(Pi.single l 1 : Fin 3 → ℝ)]
        rw [mfderiv_eq_fderiv] at e2
        refine Eq.trans ?_ (ha j y (hpos t) l)
        refine e2.symm.trans (e1.symm.trans ?_)
        congr 1
        funext z
        fin_cases z
        exact d.mfderiv_endMap i y (hpos t) l
      have hval : fderiv ℝ h y v = ∑ l, v l * a j l := by
        conv_lhs => rw [pi_eq_sum_univ' v]
        simp only [map_sum, map_smul, smul_eq_mul, hform]
      rw [← hval]
      have := ((hhs.differentiable (by simp)) y).hasFDerivAt
      have hl : HasDerivAt (fun s : ℝ => y₀ + s • v) v t := by
        have h1 := ((hasDerivAt_id' t).smul_const v).const_add y₀
        rwa [one_smul] at h1
      exact this.comp_hasDerivAt t hl
    have hconst := is_const_of_deriv_eq_zero
      (f := fun s => h (y₀ + s • v) - s * ∑ l, v l * a j l)
      (fun t => ((hd t).sub ((hasDerivAt_id t).mul_const _)).differentiableAt)
      (fun t => ((hd t).sub ((hasDerivAt_id' t).mul_const (∑ l, v l * a j l))).deriv.trans
        (by simp)) 1 0
    have hAv : A v = ![(p : ℝ), q, 0] := A.apply_symm_apply _
    have hper : torusCover (A (y₀ + v)) = torusCover (A y₀) := by
      have hexp : ∀ (l : ℤ) (t : ℝ),
          Circle.exp (2 * Real.pi * (t + l)) = Circle.exp (2 * Real.pi * t) :=
        fun l t => Circle.exp_eq_exp.2 ⟨l, by ring⟩
      simp [torusCover, map_add, hAv, hexp]
    simp only [hh, one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero, hper] at hconst
    simp [map_add, hAv] at hconst
    linarith
  have hdir : ∀ (p q : ℤ), A.symm ![(p : ℝ), q, 0] 0 = 0 := by
    intro p q
    set v := A.symm ![(p : ℝ), q, 0] with hv
    have hx : ∀ l, ∑ j, d.periods j * a j l = (Pi.single 0 1 : Fin 3 → ℝ) l := fun l => by
      set y₀ : Fin 3 → ℝ := Pi.single 2 1 with hy₀
      have hy : 0 < y₀ 2 := by simp [hy₀]
      have hx₀ : 0 < d.exhaustion (P.endMap i A y₀) := by rw [d.exhaustion_endMap i hy]; exact hy
      set x₀ := P.endMap i A y₀
      have e1 : ∀ j, a j l = ∑ s, axisTurn (direction d.isFrame d.endField x₀) l s *
          angularForm (𝓡 3) (d.circleMap j) x₀ (fun _ => d.frame s x₀) := fun j => by
        rw [← ha j y₀ hy l]
        set η := angularForm (𝓡 3) (d.circleMap j) x₀
        let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
          (ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ (0 : Fin 1)).symm η
        have hL : ∀ w, η (fun _ => w) = L w := fun w => rfl
        rw [hL]
        simp only [hL, flatField]
        exact (map_sum L _ _).trans (Finset.sum_congr rfl fun s _ =>
          (map_smul L _ _).trans (smul_eq_mul _ _))
      simp only [e1, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_left_comm (d.periods _), ← Finset.mul_sum, d.angularForm_eq x₀ hx₀]
      exact congrFun (axisTurn_mulVec (d.isRotatedFlatRegion.direction_two x₀ hx₀)
        (d.isRotatedFlatRegion.sum_direction_sq x₀ hx₀)) l
    have h0 : ∑ j, d.periods j * ∑ l, v l * a j l = 0 := by
      have hj : ∀ j, ∑ l, v l * a j l = m j * p + k j * q := fun j => (hlin p q j).symm
      simp only [hj, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, hm, hk,
        zero_mul, add_zero]
    simp only [Finset.mul_sum] at h0
    rw [Finset.sum_comm] at h0
    simp only [mul_left_comm (d.periods _), ← Finset.mul_sum, hx] at h0
    simpa [Fin.sum_univ_three] using h0
  set v := A.symm ![((1 : ℤ) : ℝ), (0 : ℤ), 0] with hv
  set w := A.symm ![((0 : ℤ) : ℝ), (1 : ℤ), 0] with hw
  have h2 : ∀ p q : ℤ, A.symm ![(p : ℝ), q, 0] 2 = 0 := fun p q => by
    have h := d.endCoord_two i (A.symm ![(p : ℝ), q, 0])
    rw [hA, ContinuousLinearEquiv.apply_symm_apply] at h
    rw [hA, ← h]
    simp
  have hdep : w 1 • v - v 1 • w = 0 := funext fun l => by
    fin_cases l
    · show w 1 * v 0 - v 1 * w 0 = 0
      rw [show v 0 = 0 from hdir 1 0, show w 0 = 0 from hdir 0 1]
      ring
    · show w 1 * v 1 - v 1 * w 1 = 0
      ring
    · show w 1 * v 2 - v 1 * w 2 = 0
      rw [show v 2 = 0 from h2 1 0, show w 2 = 0 from h2 0 1]
      ring
  have := congrArg A hdep
  rw [map_sub, map_smul, map_smul, hv, hw, A.apply_symm_apply, A.apply_symm_apply,
    map_zero] at this
  have hv1 : v 1 = 0 := by simpa [hv] using congrFun this 1
  have hv0 : v = 0 := funext fun l => by
    fin_cases l
    exacts [hdir 1 0, hv1, h2 1 0]
  have := congrFun (congrArg A hv0) 0
  rw [hv, A.apply_symm_apply, map_zero] at this
  simp at this

/-- **An integral class some multiple of which has data is admissible.** -/
theorem isAdmissible {α : P.H →+ ℤ} {c : ℝ} (h : d.periods = c • intClass b α) :
    P.IsAdmissible α := by
  have hval : ∀ g : P.H, c * (α g : ℝ) = ∑ j, d.periods j * (b.coord j g : ℝ) := fun g => by
    rw [← constr_intClass b α, h, Basis.constr_apply_fintype, Finset.mul_sum]
    simp [zsmul_eq_mul, Basis.equivFun_apply, Basis.coord_apply, mul_comm, mul_assoc]
  have hend : ∀ i, ∃ t : integralH1 Torus,
      α (P.classMap (integralH1.map (P.torus i) t)) ≠ 0 := fun i => by
    obtain ⟨t, ht⟩ := d.exists_class_ne_zero i
    exact ⟨t, fun h0 => ht (by rw [← hval, h0, Int.cast_zero, mul_zero])⟩
  refine ⟨fun h0 => ?_, hend⟩
  rcases P.numEnds.eq_zero_or_pos with hn | hn
  · have hp : d.periods = 0 := funext fun j => by simp [h, intClass, h0]
    have := d.chamber hn d.endField d.isEndField
    simp [hp] at this
  · obtain ⟨t, ht⟩ := hend ⟨0, hn⟩
    exact ht (by simp [h0])

end SeibergWitten.TorsionSide.TorusManifold.Data

end
