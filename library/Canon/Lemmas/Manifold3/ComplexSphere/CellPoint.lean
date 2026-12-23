import Canon.Lemmas.Manifold3.ComplexSphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.UnitInterval

/-!
# The three-sphere as a family of discs turning about a circle

The map `(φ, w) ↦ (√(1 - ‖w‖²) exp (2πiφ), w)` presents the unit sphere of `ℂ²` as the quotient of
`ℝ × D`, `D` the closed unit disc, by the translation `φ ↦ φ + 1` and the collapse of the lines
over the boundary circle. A map on `T × ℝ × D` that respects this descends to `T × S³`. The strips
`[n, n + 1] × D` are glued back to `ℝ × D` by a second lemma.

## Main definitions and results

* `Manifold3.ComplexSphere.cellPoint`: the map.
* `Manifold3.ComplexSphere.exists_comp_cellPoint`: descent, with a compact parameter space.
* `exists_continuousMap_intervals`: gluing of maps on the strips `[n, n + 1] × X`.
-/

open Metric Set Filter
open scoped unitInterval

/-- Maps on `[0, 1] × X`, one for each integer, with matching ends, glue to a map on `ℝ × X`. -/
theorem exists_continuousMap_intervals {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (ψ : ℤ → C(I × X, Y)) (h : ∀ n x, ψ n (1, x) = ψ (n + 1) (0, x)) :
    ∃ Ψ : C(ℝ × X, Y), ∀ (n : ℤ) (s : I) (x : X), Ψ (n + s, x) = ψ n (s, x) := by
  let g : ℝ × X → Y := fun p => ψ ⌊p.1⌋ (projIcc 0 1 zero_le_one (Int.fract p.1), p.2)
  have hg : ∀ (n : ℤ) (s : I) (x : X), g (n + s, x) = ψ n (s, x) := by
    intro n s x
    rcases eq_or_lt_of_le s.2.2 with hs | hs
    · have e : s = 1 := Subtype.ext hs
      subst e
      have e : ((n : ℝ) + ((1 : I) : ℝ)) = ((n + 1 : ℤ) : ℝ) := by simp
      simp only [g]
      rw [e, Int.floor_intCast, Int.fract_intCast, projIcc_left, h]
      rfl
    · simp only [g]
      rw [Int.floor_intCast_add, Int.fract_intCast_add, Int.floor_eq_zero_iff.2 ⟨s.2.1, hs⟩,
        Int.fract_eq_self.2 ⟨s.2.1, hs⟩, add_zero, projIcc_val]
  have hlf : LocallyFinite fun n : ℤ => Icc (n : ℝ) (n + 1) :=
    locallyFinite_Icc_of_tendsto tendsto_intCast_atTop_atTop
      (tendsto_atBot_add_const_right _ 1 (tendsto_intCast_atBot_iff.2 tendsto_id))
  have hc : Continuous g := by
    refine (hlf.preimage_continuous (continuous_fst (Y := X))).continuous
      (eq_univ_of_forall fun p => mem_iUnion.2
        ⟨⌊p.1⌋, Int.floor_le p.1, (Int.lt_floor_add_one p.1).le⟩)
      (fun n => isClosed_Icc.preimage continuous_fst) fun n => ?_
    have hn : Continuous fun p : ℝ × X => ψ n (projIcc 0 1 zero_le_one (p.1 - n), p.2) :=
      (ψ n).continuous.comp ((continuous_projIcc.comp
        (continuous_fst.sub continuous_const)).prodMk continuous_snd)
    refine hn.continuousOn.congr fun p hp => ?_
    rw [mem_preimage] at hp
    have hm : p.1 - (n : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
    have := hg n ⟨_, hm⟩ p.2
    rw [add_sub_cancel] at this
    simp only [projIcc_of_mem _ hm]
    exact this
  exact ⟨⟨g, hc⟩, hg⟩

namespace Manifold3.ComplexSphere

/-- The product of a point of the circle and a point of the closed unit disc. -/
noncomputable def cellDiscRot (b : Circle) (w : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 :=
  ⟨b * (w : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.1 w.2⟩

/-- The rotations of the disc are continuous. -/
theorem continuous_discRot (b : Circle) : Continuous (cellDiscRot b) :=
  Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _

/-- The rotation of a product is the composite of the rotations. -/
theorem discRot_mul (a b : Circle) (w : closedBall (0 : ℂ) 1) :
    cellDiscRot (a * b) w = cellDiscRot a (cellDiscRot b w) :=
  Subtype.ext (by simp only [cellDiscRot, Circle.coe_mul, mul_assoc])

/-- The rotation by `1` is the identity of the disc. -/
theorem discRot_one (w : closedBall (0 : ℂ) 1) : cellDiscRot 1 w = w :=
  Subtype.ext (by simp only [cellDiscRot, Circle.coe_one, one_mul])

/-- A rotated point of the disc has the same norm. -/
theorem norm_discRot (b : Circle) (w : closedBall (0 : ℂ) 1) : ‖(cellDiscRot b w : ℂ)‖ = ‖(w : ℂ)‖ := by
  simp only [cellDiscRot, norm_mul, Circle.norm_coe, one_mul]

/-- The point `(√(1 - ‖w‖²) exp (2πiφ), w)` of the unit sphere of `ℂ²`. -/
noncomputable def cellPoint :
    C(ℝ × closedBall (0 : ℂ) 1, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) where
  toFun p := mk ((Real.sqrt (1 - ‖(p.2 : ℂ)‖ ^ 2) : ℝ) * Circle.exp (2 * Real.pi * p.1)) p.2 (by
    have h : ‖(p.2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2.2
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by nlinarith [norm_nonneg (p.2 : ℂ)]), sub_add_cancel])
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact (Complex.continuous_ofReal.comp
        (continuous_const.sub ((continuous_subtype_val.comp continuous_snd).norm.pow 2)).sqrt).mul
        (continuous_subtype_val.comp
          (Circle.exp.continuous.comp (continuous_const.mul continuous_fst)))
    · exact continuous_subtype_val.comp continuous_snd

/-- The first coordinate of `cellPoint (φ, w)`. -/
theorem cellPoint_zero (φ : ℝ) (w : closedBall (0 : ℂ) 1) :
    (cellPoint (φ, w) : EuclideanSpace ℂ (Fin 2)) 0 =
      (Real.sqrt (1 - ‖(w : ℂ)‖ ^ 2) : ℝ) * Circle.exp (2 * Real.pi * φ) :=
  rfl

/-- The second coordinate of `cellPoint (φ, w)` is `w`. -/
theorem cellPoint_one (φ : ℝ) (w : closedBall (0 : ℂ) 1) :
    (cellPoint (φ, w) : EuclideanSpace ℂ (Fin 2)) 1 = w :=
  rfl

/-- Shifting the angle and rotating the disc rotates the point of the sphere. -/
theorem cellPoint_add (φ θ : ℝ) (b : Circle) (w : closedBall (0 : ℂ) 1) :
    cellPoint (φ + θ, cellDiscRot b w) = rot (Circle.exp (2 * Real.pi * θ)) b (cellPoint (φ, w)) := by
  refine ext ?_ ?_
  · rw [rot_zero, cellPoint_zero, cellPoint_zero, norm_discRot, mul_add, Circle.exp_add,
      Circle.coe_mul]
    ring
  · rw [rot_one, cellPoint_one, cellPoint_one]
    rfl

/-- Every point of the sphere is `cellPoint (φ, w)` with `φ` in the unit interval. -/
theorem exists_cellPoint_eq (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    ∃ (φ : I) (w : closedBall (0 : ℂ) 1), cellPoint (φ, w) = x := by
  set z := (x : EuclideanSpace ℂ (Fin 2)) 0 with hz
  set w := (x : EuclideanSpace ℂ (Fin 2)) 1 with hw'
  have hx : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1 := norm_sq_add x
  have hw : ‖w‖ ≤ 1 := by nlinarith [norm_nonneg w, sq_nonneg ‖z‖]
  let φ : ℝ := Int.fract (z.arg / (2 * Real.pi))
  refine ⟨⟨φ, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ⟨w, mem_closedBall_zero_iff.2 hw⟩, ?_⟩
  refine ext ?_ rfl
  have hs : Real.sqrt (1 - ‖w‖ ^ 2) = ‖z‖ := by
    rw [← hx, add_sub_cancel_right, Real.sqrt_sq (norm_nonneg z)]
  have he : Circle.exp (2 * Real.pi * φ) = Circle.exp z.arg := by
    have e : 2 * Real.pi * φ = z.arg - (⌊z.arg / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by
      simp only [φ, Int.fract]
      field_simp
    rw [e, Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one]
  rw [cellPoint_zero, hs, he, Circle.coe_exp, ← hz, Complex.norm_mul_exp_arg_mul_I]

/-- **Descent along `cellPoint`.** A map on `T × (ℝ × D)`, `T` compact, with period `1` in the
real variable and independent of it over the boundary circle of the disc, descends to
`T × S³`. -/
theorem exists_comp_cellPoint {T Y : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    [TopologicalSpace Y] (Ψ : C(T × ℝ × closedBall (0 : ℂ) 1, Y))
    (hper : ∀ t φ w, Ψ (t, φ + 1, w) = Ψ (t, φ, w))
    (hbd : ∀ t φ (w : closedBall (0 : ℂ) 1), ‖(w : ℂ)‖ = 1 → Ψ (t, φ, w) = Ψ (t, 0, w)) :
    ∃ K : C(T × sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, Y),
      ∀ t φ w, K (t, cellPoint (φ, w)) = Ψ (t, φ, w) := by
  let π : C(T × I × closedBall (0 : ℂ) 1, T × sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    ⟨fun p => (p.1, cellPoint ((p.2.1 : ℝ), p.2.2)), continuous_fst.prodMk
      (cellPoint.continuous.comp (((continuous_subtype_val.comp continuous_fst).prodMk
        continuous_snd).comp continuous_snd))⟩
  have hπs : Function.Surjective π := by
    rintro ⟨t, x⟩
    obtain ⟨φ, w, rfl⟩ := exists_cellPoint_eq x
    exact ⟨(t, φ, w), rfl⟩
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hπ : Topology.IsQuotientMap π :=
    π.continuous.isClosedMap.isQuotientMap π.continuous hπs
  -- the fibres of `cellPoint`
  have key : ∀ t φ φ' w w', cellPoint (φ, w) = cellPoint (φ', w') →
      Ψ (t, φ, w) = Ψ (t, φ', w') := by
    intro t φ φ' w w' h
    obtain rfl : w = w' := Subtype.ext
      (congrArg (fun x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
        (x : EuclideanSpace ℂ (Fin 2)) 1) h)
    rcases eq_or_ne ‖(w : ℂ)‖ 1 with hw | hw
    · rw [hbd t φ w hw, hbd t φ' w hw]
    · have hw1 : ‖(w : ℂ)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 w.2) hw
      have hne : ((Real.sqrt (1 - ‖(w : ℂ)‖ ^ 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
        (Real.sqrt_ne_zero'.2 (by nlinarith [norm_nonneg (w : ℂ)]))
      have he : Circle.exp (2 * Real.pi * φ) = Circle.exp (2 * Real.pi * φ') :=
        Circle.ext (mul_left_cancel₀ hne
          (congrArg (fun x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
            (x : EuclideanSpace ℂ (Fin 2)) 0) h))
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
      have hm' : φ = φ' + m := by
        have hπ0 : (2 * Real.pi) ≠ 0 := by positivity
        apply mul_left_cancel₀ hπ0
        linarith [hm]
      have hP : Function.Periodic (fun φ => Ψ (t, φ, w)) 1 := fun φ => hper t φ w
      have := hP.int_mul m φ'
      rw [mul_one] at this
      rw [hm']
      exact this
  let Ψ' : C(T × I × closedBall (0 : ℂ) 1, Y) :=
    Ψ.comp ⟨fun p => (p.1, ((p.2.1 : ℝ), p.2.2)), continuous_fst.prodMk
      (((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).comp continuous_snd)⟩
  have hfac : Function.FactorsThrough Ψ' π := by
    rintro ⟨t, φ, w⟩ ⟨t', φ', w'⟩ h
    obtain rfl : t = t' := congrArg Prod.fst h
    exact key t φ φ' w w' (congrArg Prod.snd h)
  refine ⟨hπ.lift Ψ' hfac, fun t φ w => ?_⟩
  obtain ⟨φ', w', h⟩ := exists_cellPoint_eq (cellPoint (φ, w))
  rw [← key t φ' φ w' w h, ← h]
  exact congrArg (fun F : C(T × I × closedBall (0 : ℂ) 1, Y) => F (t, φ', w'))
    (hπ.lift_comp Ψ' hfac)

end Manifold3.ComplexSphere
