/-
Annuli that are parallel or compressible, for the tests of essential annuli.
-/
import Canon.Lemmas.Brouwer.FixedPoint
import Canon.Lemmas.Manifold3.CharacteristicPairExamples
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# An arch over a floor and a tube in the cylinder

In the half space `S¹ × {y ≥ 0}` the arch `x² + y² = 1` is a two-sided π₁-injective annulus with
both ends on the floor; in the cylinder `D² × [0, 1]` the tube `|z| = 1/2` is a two-sided annulus
with an end on each end of the cylinder, which is compressible and not parallel into the ends.

## Main results

* `Manifold3.ParallelAnnuli.exists_arch_neighbourhood`, `isPi1Injective_arch`,
  `boundary_halfSpace_subset_floor`.
* `Manifold3.ParallelAnnuli.exists_tube_neighbourhood`, `not_isPi1Injective_tube`,
  `not_parallel_into_ends`, `boundary_cylinder_diff_ends`.
-/

open Set Topology Metric TopManifold Manifold3.CharacteristicPairExamples

noncomputable section

namespace Manifold3.ParallelAnnuli

/-- The upper half plane. -/
abbrev HalfPlane : Type := {q : ℝ × ℝ // 0 ≤ q.2}

/-- The floor `y = 0` of the half space. -/
def floor : Set (Circle × HalfPlane) := {p | p.2.1.2 = 0}

/-- The arch `x² + y² = 1`. -/
def arch : Set (Circle × HalfPlane) := {p | p.2.1.1 ^ 2 + p.2.1.2 ^ 2 = 1}

/-- The tube `|z| = 1/2` of the cylinder. -/
def tube : Set Cylinder := {p | ‖(p.1 : ℂ)‖ = 1 / 2}

/-! ### The arch -/

/-- Boundary points of the half space lie on the floor. -/
theorem boundary_halfSpace_subset_floor : boundary 3 (Circle × HalfPlane) ⊆ floor := by
  intro p hp
  by_contra hne
  have hpos : 0 < p.2.1.2 := lt_of_le_of_ne p.2.2 (Ne.symm hne)
  let e : ℝ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).trans
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).symm.toHomeomorph
  let φ : OpenPartialHomeomorph HalfPlane (EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun q => e q.1
      invFun := fun w => ⟨((e.symm w).1, |(e.symm w).2|), abs_nonneg _⟩
      source := {q | 0 < q.1.2}
      target := {w | 0 < (e.symm w).2}
      map_source' := fun q hq => by simpa using hq
      map_target' := fun w hw => show (0 : ℝ) < |(e.symm w).2| from abs_pos.2 (ne_of_gt hw)
      left_inv' := fun q hq => Subtype.ext (by
        simp only [Homeomorph.symm_apply_apply]
        exact Prod.ext rfl (abs_of_pos hq))
      right_inv' := fun w hw => by
        show e ((e.symm w).1, |(e.symm w).2|) = w
        rw [abs_of_pos hw, Prod.mk.eta, Homeomorph.apply_symm_apply]
      open_source := isOpen_lt continuous_const (by fun_prop)
      open_target := isOpen_lt continuous_const (by fun_prop)
      continuousOn_toFun := (e.continuous.comp continuous_subtype_val).continuousOn
      continuousOn_invFun := (Continuous.subtype_mk (by fun_prop) _).continuousOn }
  obtain ⟨Θ, hΘ⟩ := exists_chart_prod (k := 1) (m := 2) (exists_chart_circle p.1)
    ⟨φ, show 0 < p.2.1.2 from hpos⟩
  exact notMem_boundary_of_mem_source Θ hΘ hp

/-- The ends of the arch are interior points of the floor in the boundary. -/
theorem mem_floor_diff_closure {p : Circle × HalfPlane} (h : p ∈ floor) :
    p ∈ floor \ closure (boundary 3 (Circle × HalfPlane) \ floor) := by
  rw [sdiff_eq_empty.2 boundary_halfSpace_subset_floor, closure_empty, sdiff_empty]
  exact h

/-- The arch has a two-sided neighbourhood, swept by concentric arches. -/
theorem exists_arch_neighbourhood :
    ∃ c : (Circle × unitInterval) × ℝ → Circle × HalfPlane, IsOpenEmbedding c ∧
      range (fun p => c (p, 0)) = arch ∧
      ∀ z : Circle, c ((z, 0), 0) ∈ floor \ closure (boundary 3 (Circle × HalfPlane) \ floor) ∧
        c ((z, 1), 0) ∈ floor \ closure (boundary 3 (Circle × HalfPlane) \ floor) := by
  let O : Set (Circle × HalfPlane) := {p | 0 < p.2.1.1 ^ 2 + p.2.1.2 ^ 2}
  have hO : IsOpen O := isOpen_lt continuous_const (by fun_prop)
  have hsin : ∀ u : unitInterval, 0 ≤ Real.sin (Real.pi * u) := fun u =>
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le u.2.1)
      (mul_le_of_le_one_right Real.pi_pos.le u.2.2)
  let F : (Circle × unitInterval) × ℝ → Circle × HalfPlane := fun q =>
    (q.1.1, ⟨(Real.exp q.2 * Real.cos (Real.pi * q.1.2), Real.exp q.2 * Real.sin (Real.pi * q.1.2)),
      mul_nonneg (Real.exp_pos _).le (hsin _)⟩)
  have hnorm : ∀ q, (F q).2.1.1 ^ 2 + (F q).2.1.2 ^ 2 = Real.exp q.2 ^ 2 := fun q => by
    show (Real.exp q.2 * _) ^ 2 + (Real.exp q.2 * _) ^ 2 = _
    linear_combination Real.exp q.2 ^ 2 * Real.sin_sq_add_cos_sq (Real.pi * q.1.2)
  let ρ : Circle × HalfPlane → ℝ := fun p => Real.sqrt (p.2.1.1 ^ 2 + p.2.1.2 ^ 2)
  have hρ : ∀ p ∈ O, 0 < ρ p := fun p hp => Real.sqrt_pos.2 hp
  have hρF : ∀ q, ρ (F q) = Real.exp q.2 := fun q => by
    simp only [ρ, hnorm]
    exact Real.sqrt_sq (Real.exp_pos _).le
  have hang : ∀ p : Circle × HalfPlane,
      Real.arccos (p.2.1.1 / ρ p) / Real.pi ∈ Icc (0 : ℝ) 1 := fun p =>
    ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
      (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩
  let e : (Circle × unitInterval) × ℝ ≃ₜ O :=
    { toFun := fun q => ⟨F q, by
        show 0 < (F q).2.1.1 ^ 2 + (F q).2.1.2 ^ 2
        rw [hnorm]
        positivity⟩
      invFun := fun p => ((p.1.1, ⟨_, hang p.1⟩), Real.log (ρ p.1))
      left_inv := fun q => by
        refine Prod.ext (Prod.ext rfl (Subtype.ext ?_)) ?_
        · show Real.arccos (Real.exp q.2 * Real.cos (Real.pi * q.1.2) / ρ (F q)) / Real.pi = _
          rw [hρF, mul_div_cancel_left₀ _ (Real.exp_pos _).ne',
            Real.arccos_cos (mul_nonneg Real.pi_pos.le q.1.2.2.1)
              (mul_le_of_le_one_right Real.pi_pos.le q.1.2.2.2),
            mul_div_cancel_left₀ _ Real.pi_pos.ne']
        · show Real.log (ρ (F q)) = q.2
          rw [hρF, Real.log_exp]
      right_inv := fun p => by
        obtain ⟨⟨z, ⟨⟨x, y⟩, hy⟩⟩, hp⟩ := p
        have hr : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.2 hp
        have hsq : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (le_of_lt hp)
        have hy' : 0 ≤ y := hy
        have hx : -1 ≤ x / Real.sqrt (x ^ 2 + y ^ 2) ∧ x / Real.sqrt (x ^ 2 + y ^ 2) ≤ 1 := by
          rw [le_div_iff₀ hr, div_le_one hr]
          constructor <;> nlinarith
        refine Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext ?_ ?_)))
        · show Real.exp (Real.log _) * Real.cos (Real.pi * (Real.arccos _ / Real.pi)) = x
          rw [Real.exp_log hr, mul_div_cancel₀ _ Real.pi_pos.ne', Real.cos_arccos hx.1 hx.2,
            mul_div_cancel₀ _ hr.ne']
        · show Real.exp (Real.log _) * Real.sin (Real.pi * (Real.arccos _ / Real.pi)) = y
          rw [Real.exp_log hr, mul_div_cancel₀ _ Real.pi_pos.ne', Real.sin_arccos,
            show 1 - (x / Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 = (y / Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 by
              field_simp; rw [hsq]; ring,
            Real.sqrt_sq (div_nonneg hy' hr.le), mul_div_cancel₀ _ hr.ne']
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        fun_prop
      continuous_invFun := by
        have hρc : Continuous fun p : O => ρ p.1 := by fun_prop
        refine ((continuous_fst.comp continuous_subtype_val).prodMk
          (Continuous.subtype_mk ?_ _)).prodMk (hρc.log fun p => (hρ p.1 p.2).ne')
        refine (Real.continuous_arccos.comp (Continuous.div₀ ?_ hρc fun p => (hρ p.1 p.2).ne')).div_const _
        fun_prop }
  refine ⟨fun q => (e q).1, hO.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding, ?_, fun z => ?_⟩
  · refine Subset.antisymm ?_ fun p hp => ?_
    · rintro _ ⟨q, rfl⟩
      show (F (q, 0)).2.1.1 ^ 2 + (F (q, 0)).2.1.2 ^ 2 = 1
      rw [hnorm]
      simp
    · have hpO : p ∈ O := by
        show 0 < p.2.1.1 ^ 2 + p.2.1.2 ^ 2
        rw [show p.2.1.1 ^ 2 + p.2.1.2 ^ 2 = 1 from hp]
        exact one_pos
      refine ⟨(e.symm ⟨p, hpO⟩).1, ?_⟩
      have h0 : (e.symm ⟨p, hpO⟩).2 = 0 := by
        show Real.log (ρ p) = 0
        simp [ρ, show p.2.1.1 ^ 2 + p.2.1.2 ^ 2 = 1 from hp]
      have hq : ((e.symm ⟨p, hpO⟩).1, (0 : ℝ)) = e.symm ⟨p, hpO⟩ := Prod.ext rfl h0.symm
      show (e ((e.symm ⟨p, hpO⟩).1, 0)).1 = p
      rw [hq, e.apply_symm_apply]
  · constructor <;> refine mem_floor_diff_closure ?_
    · show Real.exp 0 * Real.sin (Real.pi * ((0 : unitInterval) : ℝ)) = 0
      simp
    · show Real.exp 0 * Real.sin (Real.pi * ((1 : unitInterval) : ℝ)) = 0
      simp

/-- The arch is a retract of the half space, so π₁-injective. -/
theorem isPi1Injective_arch : IsPi1Injective arch := by
  let cl : ℝ → ℝ := fun x => max (-1) (min x 1)
  have hcl : ∀ x, 0 ≤ 1 - cl x ^ 2 := fun x => by
    have h1 : -1 ≤ cl x := le_max_left _ _
    have h2 : cl x ≤ 1 := max_le (by norm_num) (min_le_right _ _)
    nlinarith
  refine isPi1Injective_of_retraction
    (fun p => (p.1, ⟨(cl p.2.1.1, Real.sqrt (1 - cl p.2.1.1 ^ 2)), Real.sqrt_nonneg _⟩))
    (continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _)) (fun p => ?_) fun p hp => ?_
  · show cl _ ^ 2 + Real.sqrt _ ^ 2 = 1
    rw [Real.sq_sqrt (hcl _)]
    ring
  · obtain ⟨z, ⟨⟨x, y⟩, hy⟩⟩ := p
    have he : x ^ 2 + y ^ 2 = 1 := hp
    have hcx : cl x = x := by
      have h1 : -1 ≤ x := by nlinarith
      have h2 : x ≤ 1 := by nlinarith
      simp [cl, h1, h2]
    refine Prod.ext rfl (Subtype.ext (Prod.ext hcx ?_))
    show Real.sqrt (1 - cl x ^ 2) = y
    rw [hcx, show 1 - x ^ 2 = y ^ 2 by linarith, Real.sqrt_sq hy]

/-! ### The tube -/

/-- Boundary points of the cylinder off its ends lie over the unit circle. -/
theorem boundary_cylinder_diff_ends :
    boundary 3 Cylinder \ ends _ ⊆ {p : Cylinder | ‖(p.1 : ℂ)‖ = 1} := by
  rintro ⟨x, t⟩ ⟨hp, hne⟩
  by_contra hx
  have hlt : ‖(x : ℂ)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.2) hx
  have hch : ∃ φ : OpenPartialHomeomorph (closedBall (0 : ℂ) 1) (EuclideanSpace ℝ (Fin 2)),
      x ∈ φ.source := by
    refine ⟨complexClosedBallHomeomorph.toOpenPartialHomeomorph.trans (closedBallInteriorChart 2),
      ?_⟩
    rw [OpenPartialHomeomorph.trans_source, closedBallInteriorChart_source]
    refine ⟨mem_univ _, ?_⟩
    show ‖(complexClosedBallHomeomorph x : EuclideanSpace ℝ (Fin 2))‖ < 1
    exact (LinearIsometryEquiv.norm_map Complex.orthonormalBasisOneI.repr (x : ℂ)).trans_lt hlt
  have h := mem_boundary_prod_iff' (k := 1) (m := 2) (y := t) hch
    ⟨chartAt (EuclideanHalfSpace 1) t, mem_chart_source _ t⟩
  rw [boundary_unitInterval] at h
  exact hne (h.1 hp)

/-- The tube has a two-sided neighbourhood, swept by concentric tubes. -/
theorem exists_tube_neighbourhood :
    ∃ c : (Circle × unitInterval) × ℝ → Cylinder, IsOpenEmbedding c ∧
      range (fun p => c (p, 0)) = tube ∧ (∀ p, (c (p, 0)).2 = p.2) ∧
      ∀ z : Circle, c ((z, 0), 0) ∈ ends _ \ closure (boundary 3 Cylinder \ ends _) ∧
        c ((z, 1), 0) ∈ ends _ \ closure (boundary 3 Cylinder \ ends _) := by
  let σ : ℝ → ℝ := fun r => 1 / (1 + Real.exp (-r))
  have hσ0 : ∀ r, 0 < σ r := fun r => div_pos one_pos (by positivity)
  have hσ1 : ∀ r, σ r < 1 := fun r => by
    rw [div_lt_one (by positivity)]
    linarith [Real.exp_pos (-r)]
  have hσl : ∀ r, Real.log (σ r / (1 - σ r)) = r := fun r => by
    have h := Real.exp_pos (-r)
    rw [show σ r / (1 - σ r) = (Real.exp (-r))⁻¹ by simp only [σ]; field_simp; ring,
      Real.log_inv, Real.log_exp, neg_neg]
  have hσr : ∀ a, 0 < a → a < 1 → σ (Real.log (a / (1 - a))) = a := fun a ha ha' => by
    simp only [σ]
    rw [Real.exp_neg, Real.exp_log (div_pos ha (by linarith))]
    field_simp
    ring
  let O : Set Cylinder := {p | 0 < ‖(p.1 : ℂ)‖ ∧ ‖(p.1 : ℂ)‖ < 1}
  have hz : Continuous fun p : Cylinder => ‖(p.1 : ℂ)‖ := by fun_prop
  have hO : IsOpen O :=
    (isOpen_lt continuous_const hz).inter (isOpen_lt hz continuous_const)
  have hn : ∀ (w : Circle) r, ‖(σ r : ℂ) * (w : ℂ)‖ = σ r := fun w r => by
    rw [norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg (hσ0 r).le, mul_one]
  let e : (Circle × unitInterval) × ℝ ≃ₜ O :=
    { toFun := fun q => ⟨(⟨(σ q.2 : ℂ) * q.1.1, mem_closedBall_zero_iff.2
          ((hn q.1.1 q.2).trans_le (hσ1 _).le)⟩, q.1.2),
        by show 0 < ‖_‖ ∧ ‖_‖ < 1; rw [hn]; exact ⟨hσ0 _, hσ1 _⟩⟩
      invFun := fun p => ((Circle.ofNormOne ((p.1.1 : ℂ) / (‖(p.1.1 : ℂ)‖ : ℂ)) (by
          rw [norm_div, Complex.norm_real, norm_norm, div_self p.2.1.ne']), p.1.2),
        Real.log (‖(p.1.1 : ℂ)‖ / (1 - ‖(p.1.1 : ℂ)‖)))
      left_inv := fun q => by
        refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) ?_
        · show (σ q.2 : ℂ) * q.1.1 / (‖(σ q.2 : ℂ) * (q.1.1 : ℂ)‖ : ℂ) = q.1.1
          rw [hn, mul_div_cancel_left₀]
          exact_mod_cast (hσ0 _).ne'
        · show Real.log (‖(σ q.2 : ℂ) * (q.1.1 : ℂ)‖ / (1 - ‖(σ q.2 : ℂ) * (q.1.1 : ℂ)‖)) = q.2
          rw [hn, hσl]
      right_inv := fun p => by
        refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
        show (σ (Real.log _) : ℂ) * ((p.1.1 : ℂ) / (‖(p.1.1 : ℂ)‖ : ℂ)) = p.1.1
        rw [hσr _ p.2.1 p.2.2, mul_div_cancel₀]
        exact_mod_cast p.2.1.ne'
      continuous_toFun := by
        have hc : Continuous σ := by
          refine continuous_const.div (by fun_prop) fun r => ?_
          positivity
        refine Continuous.subtype_mk ((Continuous.subtype_mk ?_ _).prodMk (by fun_prop)) _
        fun_prop
      continuous_invFun := by
        have hz : Continuous fun p : O => (p.1.1 : ℂ) := by fun_prop
        refine ((Continuous.subtype_mk ?_ _).prodMk (by fun_prop)).prodMk ?_
        · exact hz.div₀ (Complex.continuous_ofReal.comp hz.norm)
            fun p => by exact_mod_cast p.2.1.ne'
        · refine Continuous.log (hz.norm.div₀ (continuous_const.sub hz.norm)
            fun p => (sub_pos.2 p.2.2).ne') fun p => ?_
          exact (div_pos p.2.1 (sub_pos.2 p.2.2)).ne' }
  have hhalf : σ 0 = 1 / 2 := by norm_num [σ]
  refine ⟨fun q => (e q).1, hO.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding, ?_,
    fun p => rfl, fun z => ?_⟩
  · refine Subset.antisymm ?_ fun p hp => ?_
    · rintro _ ⟨q, rfl⟩
      show ‖(σ 0 : ℂ) * (q.1 : ℂ)‖ = 1 / 2
      rw [hn, hhalf]
    · have hp' : ‖(p.1 : ℂ)‖ = 1 / 2 := hp
      have hpO : p ∈ O := by constructor <;> rw [hp'] <;> norm_num
      refine ⟨(e.symm ⟨p, hpO⟩).1, ?_⟩
      have h0 : (e.symm ⟨p, hpO⟩).2 = 0 := by
        show Real.log _ = 0
        norm_num [hp']
      have hq : ((e.symm ⟨p, hpO⟩).1, (0 : ℝ)) = e.symm ⟨p, hpO⟩ := Prod.ext rfl h0.symm
      show (e ((e.symm ⟨p, hpO⟩).1, 0)).1 = p
      rw [hq, e.apply_symm_apply]
  · have key : ∀ t : unitInterval, (e ((z, t), 0)).1 ∉ closure (boundary 3 Cylinder \ ends _) := by
      intro t h
      have h1 : ‖(σ 0 : ℂ) * (z : ℂ)‖ = 1 := closure_minimal boundary_cylinder_diff_ends
        (isClosed_eq (by fun_prop) continuous_const) h
      rw [hn, hhalf] at h1
      norm_num at h1
    exact ⟨⟨Or.inl rfl, key 0⟩, ⟨Or.inr rfl, key 1⟩⟩

/-- The tube is compressible: the disc `|z| ≤ 1/2` at half height has no filling in the tube. -/
theorem not_isPi1Injective_tube : ¬ IsPi1Injective tube := by
  intro h
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  let d : closedBall (0 : ℂ) 1 → Cylinder := fun w => (⟨(w : ℂ) / 2, mem_closedBall_zero_iff.2
    (by rw [norm_div]; norm_num; linarith [mem_closedBall_zero_iff.1 w.2])⟩, ⟨1 / 2, hhalf⟩)
  have hd : Continuous d := by fun_prop
  have hinj : Function.Injective d := fun a b e => Subtype.ext (by
    have := congrArg (fun p : Cylinder => (p.1 : ℂ)) e
    simpa [d] using this)
  have hpre : d ⁻¹' tube = {w : closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ = 1} := by
    ext w
    show ‖(w : ℂ) / 2‖ = 1 / 2 ↔ ‖(w : ℂ)‖ = 1
    rw [norm_div]
    norm_num
  obtain ⟨g, hg, hgS, hgd⟩ :=
    h.isLoopContractible d (hd.isClosedEmbedding hinj).isEmbedding hpre
  classical
  let r : ℂ → ℂ := fun x => if hx : x ∈ closedBall (0 : ℂ) 1 then 2 * ((g ⟨x, hx⟩).1 : ℂ) else 0
  refine Brouwer.not_exists_retraction (E := ℂ) (r := r) ?_ (fun x hx => ?_) fun x hx => ?_
  · rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (f := fun w => 2 * ((g w).1 : ℂ)) (by fun_prop) fun w => ?_
    simp [r, domRestrict_apply, mem_closedBall_zero_iff.1 w.2]
  · have hm : x ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hx
    have := hgS (mem_range_self ⟨x, hm⟩)
    simp only [r, dif_pos hm, norm_mul]
    rw [show ‖((g ⟨x, hm⟩).1 : ℂ)‖ = 1 / 2 from this]
    norm_num
  · have hm : x ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hx.le
    simp only [r, dif_pos hm, hgd ⟨x, hm⟩ hx, d]
    ring

/-- An annulus running from one end of a product to the other is not parallel into the ends. -/
theorem not_parallel_into_ends {F : Type*} [TopologicalSpace F]
    (a : Circle × unitInterval → F × unitInterval) (ha : ∀ p, (a p).2 = p.2) :
    ¬ ∃ g : (Circle × unitInterval) × unitInterval → F × unitInterval, IsEmbedding g ∧
      (∀ p, g (p, 0) = a p) ∧ (∀ p s, (p.2 = 0 ∨ p.2 = 1) → g (p, s) ∈ ends F) ∧
      ∀ p, g (p, 1) ∈ ends F := by
  rintro ⟨g, hg, hg0, hside, htop⟩
  obtain ⟨e, -, he⟩ := exists_end_eq (f := fun p : Circle × unitInterval => g (p, 1))
    (hg.continuous.comp (by fun_prop)) htop
  have key : ∀ t : unitInterval, t = 0 ∨ t = 1 → t = e := fun t ht => by
    obtain ⟨e', -, he'⟩ := exists_end_eq (f := fun s : unitInterval => g (((1 : Circle), t), s))
      (hg.continuous.comp (by fun_prop)) fun s => hside _ _ ht
    have h0 := he' 0
    rw [hg0, ha] at h0
    exact (h0.trans (he' 1).symm).trans (he _)
  exact zero_ne_one ((key 0 (Or.inl rfl)).trans (key 1 (Or.inr rfl)).symm)

end Manifold3.ParallelAnnuli

end
