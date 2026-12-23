/-
The genus one splitting of the three-sphere along the Clifford torus.
-/
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Lemmas.Manifold3.SmoothHeegaard
import Canon.Lemmas.Manifold3.StabilisationImage

/-!
# The genus one splitting of the three-sphere

The model handlebody of genus one is cut out by `((9 s - 5) / 4)² + (9 z / 4)² ≤ 1`, where
`s = x² + y²`.  So the direction of `(x, y)` together with the two numbers `(9 s - 5) / 4` and
`9 z / 4`, scaled to length one, is a diffeomorphism of the complement of the axis onto an open
subset of the three-sphere carrying the model onto `x₂² + x₃² ≤ x₀² + x₁²`.  The exchange of the
two pairs of coordinates carries this solid torus onto the opposite one.

## Main results

* `Manifold3.isSmoothHeegaardSplitting_clifford`: the two solid tori on the sides of the Clifford
  torus are a smooth Heegaard splitting of genus one.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.CliffordSplitting

/-- The squared distance from the axis. -/
def axisDist (q : EuclideanSpace ℝ (Fin 3)) : ℝ := q 0 ^ 2 + q 1 ^ 2

/-- The direction about the axis and the two coordinates of the meridian disc. -/
def lift (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[q 0 / √(axisDist q), q 1 / √(axisDist q), (9 * axisDist q - 5) / 4, 9 * q 2 / 4]

/-- The lift vanishes nowhere, on the axis included. -/
theorem lift_ne_zero (q : EuclideanSpace ℝ (Fin 3)) : lift q ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
  simp [lift] at h0 h1 h2
  have hs : axisDist q = 5 / 9 := by linarith
  have hr : √(axisDist q) ≠ 0 := (Real.sqrt_pos.2 (by rw [hs]; norm_num)).ne'
  simp [hr] at h0 h1
  simp [axisDist, h0, h1] at hs
  norm_num at hs

/-- The parametrisation of the solid torus of the three-sphere. -/
def param (q : EuclideanSpace ℝ (Fin 3)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨‖lift q‖⁻¹ • lift q, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (lift_ne_zero q))]⟩

/-- The inverse of `param`, written on the ambient space. -/
def coord (p : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0 / √(p 0 ^ 2 + p 1 ^ 2) * √((4 * (p 2 / √(p 0 ^ 2 + p 1 ^ 2)) + 5) / 9),
    p 1 / √(p 0 ^ 2 + p 1 ^ 2) * √((4 * (p 2 / √(p 0 ^ 2 + p 1 ^ 2)) + 5) / 9),
    4 * (p 3 / √(p 0 ^ 2 + p 1 ^ 2)) / 9]

/-- The domain of `coord`. -/
def coordDomain : Set (EuclideanSpace ℝ (Fin 4)) :=
  {p | 0 < p 0 ^ 2 + p 1 ^ 2 ∧ 0 < 4 * p 2 + 5 * √(p 0 ^ 2 + p 1 ^ 2)}

/-- The domain of `coord` is open. -/
theorem isOpen_coordDomain : IsOpen coordDomain := by
  rw [coordDomain, ofPred_and]
  refine (isOpen_lt continuous_const ?_).inter (isOpen_lt continuous_const ?_) <;> fun_prop

/-- `coord` is smooth on its domain. -/
theorem contDiffOn_coord : ContDiffOn ℝ ∞ coord coordDomain := by
  intro p ⟨h₁, h₂⟩
  refine ContDiffAt.contDiffWithinAt ?_
  have hR : √(p 0 ^ 2 + p 1 ^ 2) ≠ 0 := (Real.sqrt_pos.2 h₁).ne'
  have ha : (4 * (p 2 / √(p 0 ^ 2 + p 1 ^ 2)) + 5) / 9 ≠ 0 := by
    have : 4 * (p 2 / √(p 0 ^ 2 + p 1 ^ 2)) + 5 =
        (4 * p 2 + 5 * √(p 0 ^ 2 + p 1 ^ 2)) / √(p 0 ^ 2 + p 1 ^ 2) := by
      field_simp
    rw [this]
    positivity
  have hc : ∀ i : Fin 4, ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) => x i) p := fun i =>
    (contDiff_piLp_apply (p := 2) (𝕜 := ℝ) (n := ∞) (i := i)).contDiffAt
  have hn : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) => √(x 0 ^ 2 + x 1 ^ 2)) p :=
    (((hc 0).pow 2).add ((hc 1).pow 2)).sqrt h₁.ne'
  have hρ : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) =>
      √((4 * (x 2 / √(x 0 ^ 2 + x 1 ^ 2)) + 5) / 9)) p :=
    (((contDiffAt_const.mul ((hc 2).div hn hR)).add contDiffAt_const).div_const 9).sqrt ha
  refine contDiffAt_piLp' 2 fun i => ?_
  fin_cases i
  · simpa [coord] using ((hc 0).div hn hR).mul hρ
  · simpa [coord] using ((hc 1).div hn hR).mul hρ
  · simpa [coord] using (contDiffAt_const.mul ((hc 3).div hn hR)).div_const 9

/-- Off the axis `param` is smooth. -/
theorem contMDiffOn_param :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ param {q | 0 < axisDist q} := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    Manifold.fact_finrank_euclideanSpace_succ 3
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => x i) := fun i =>
    contDiff_piLp_apply (p := 2) (i := i)
  have hs : ContDiff ℝ ∞ axisDist := ((hc 0).pow 2).add ((hc 1).pow 2)
  have ho : IsOpen {q | 0 < axisDist q} := isOpen_lt continuous_const hs.continuous
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) := ⟨_, ho⟩
  have hV : ∀ q ∈ U, ContDiffAt ℝ ∞ (fun x => ‖lift x‖⁻¹ • lift x) q := by
    intro q (hq : 0 < axisDist q)
    have hr : ContDiffAt ℝ ∞ (fun x => √(axisDist x)) q := hs.contDiffAt.sqrt hq.ne'
    have hr0 : √(axisDist q) ≠ 0 := (Real.sqrt_pos.2 hq).ne'
    have hl : ContDiffAt ℝ ∞ lift q := by
      refine contDiffAt_piLp' 2 fun i => ?_
      fin_cases i
      · simpa [lift, Pi.div_def] using (hc 0).contDiffAt.fun_div hr hr0
      · simpa [lift, Pi.div_def] using (hc 1).contDiffAt.fun_div hr hr0
      · simpa [lift] using ((contDiffAt_const.mul hs.contDiffAt).sub contDiffAt_const).div_const 4
      · simpa [lift] using (contDiffAt_const.mul (hc 2).contDiffAt).div_const 4
    exact ((hl.norm ℝ (lift_ne_zero q)).inv (norm_ne_zero_iff.2 (lift_ne_zero q))).smul hl
  have hU : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : U => param y := by
    refine ContMDiff.codRestrict_sphere (f := fun y : U => (param y : EuclideanSpace ℝ (Fin 4)))
      (fun y => ?_) fun y => (param y).2
    exact (hV y y.2).contMDiffAt.comp y (contMDiff_subtype_val (n := ∞) y)
  intro q hq
  exact ((contMDiffAt_subtype_iff (U := U) (x := ⟨q, hq⟩)).1 (hU _)).contMDiffWithinAt

/-- Off the axis the first pair of coordinates of the lift has length one. -/
theorem lift_fst_sq {q : EuclideanSpace ℝ (Fin 3)} (hq : 0 < axisDist q) :
    lift q 0 ^ 2 + lift q 1 ^ 2 = 1 := by
  simp [lift, div_pow, Real.sq_sqrt hq.le]
  rw [← add_div, div_eq_one_iff_eq hq.ne']
  rfl

/-- On its domain `coord` has the expected squared distance from the axis, which is positive. -/
theorem axisDist_coord {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ coordDomain) :
    0 < (4 * (p 2 / √(p 0 ^ 2 + p 1 ^ 2)) + 5) / 9 ∧
      axisDist (coord p) = (4 * (p 2 / √(p 0 ^ 2 + p 1 ^ 2)) + 5) / 9 := by
  obtain ⟨h₁, h₂⟩ := hp
  have hR : 0 < √(p 0 ^ 2 + p 1 ^ 2) := Real.sqrt_pos.2 h₁
  have ha : 0 < (4 * (p 2 / √(p 0 ^ 2 + p 1 ^ 2)) + 5) / 9 := by
    field_simp
    linarith
  refine ⟨ha, ?_⟩
  simp only [axisDist, coord, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_pow, mul_pow, div_pow, div_pow, Real.sq_sqrt h₁.le, Real.sq_sqrt ha.le, ← add_mul,
    ← add_div, div_self h₁.ne', one_mul]

/-- The map `param` as a diffeomorphism of the complement of the axis onto an open set of the
three-sphere. -/
def paramDiffeomorph : PartialDiffeomorph (𝓡 3) (𝓡 3) (EuclideanSpace ℝ (Fin 3))
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞ where
  toFun := param
  invFun p := coord p
  source := {q | 0 < axisDist q}
  target := Subtype.val ⁻¹' coordDomain
  map_source' q (hq : 0 < axisDist q) := by
    have hN : 0 < ‖lift q‖ := norm_pos_iff.2 (lift_ne_zero q)
    have h01 := lift_fst_sq hq
    have hn : ((param q : EuclideanSpace ℝ (Fin 4)) 0) ^ 2 +
        ((param q : EuclideanSpace ℝ (Fin 4)) 1) ^ 2 = (‖lift q‖⁻¹) ^ 2 := by
      simp only [param, PiLp.smul_apply, smul_eq_mul]
      linear_combination (‖lift q‖⁻¹) ^ 2 * h01
    refine ⟨by rw [hn]; positivity, ?_⟩
    rw [hn, Real.sqrt_sq (by positivity)]
    simp only [param, PiLp.smul_apply, smul_eq_mul]
    have h2 : lift q 2 = (9 * axisDist q - 5) / 4 := by simp [lift]
    rw [h2]
    have : 0 < ‖lift q‖⁻¹ * (9 * axisDist q) := by positivity
    linarith
  map_target' p hp := (axisDist_coord hp).1.trans_eq (axisDist_coord hp).2.symm
  left_inv' q (hq : 0 < axisDist q) := by
    have hN : 0 < ‖lift q‖ := norm_pos_iff.2 (lift_ne_zero q)
    have h01 := lift_fst_sq hq
    have hR : √(((param q : EuclideanSpace ℝ (Fin 4)) 0) ^ 2 +
        ((param q : EuclideanSpace ℝ (Fin 4)) 1) ^ 2) = ‖lift q‖⁻¹ := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
      simp only [param, PiLp.smul_apply, smul_eq_mul]
      linear_combination -(‖lift q‖⁻¹) ^ 2 * h01
    have hd : ∀ i, (param q : EuclideanSpace ℝ (Fin 4)) i / ‖lift q‖⁻¹ = lift q i := fun i => by
      simp only [param, PiLp.smul_apply, smul_eq_mul]
      field_simp
    have hρ : √((4 * lift q 2 + 5) / 9) = √(axisDist q) := by
      congr 1
      simp [lift]
      ring
    have hr : √(axisDist q) ≠ 0 := (Real.sqrt_pos.2 hq).ne'
    ext i
    fin_cases i <;> simp only [coord, hR, hd, hρ] <;> simp [lift, hr] <;> ring
  right_inv' p := by
    intro hp'
    obtain ⟨ha, hs⟩ := axisDist_coord hp'
    set R := √((p : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (p : EuclideanSpace ℝ (Fin 4)) 1 ^ 2)
    have hR : 0 < R := Real.sqrt_pos.2 hp'.1
    have hlift : lift (coord p) = R⁻¹ • (p : EuclideanSpace ℝ (Fin 4)) := by
      have hρ0 := (Real.sqrt_pos.2 ha).ne'
      ext i
      have e (x : ℝ) : x / R * √((4 * ((p : EuclideanSpace ℝ (Fin 4)) 2 / R) + 5) / 9) /
          √((4 * ((p : EuclideanSpace ℝ (Fin 4)) 2 / R) + 5) / 9) = R⁻¹ * x := by
        rw [mul_div_cancel_right₀ _ hρ0, div_eq_inv_mul]
      fin_cases i
      · show coord p 0 / √(axisDist (coord p)) = R⁻¹ * (p : EuclideanSpace ℝ (Fin 4)) 0
        rw [hs]
        exact e _
      · show coord p 1 / √(axisDist (coord p)) = R⁻¹ * (p : EuclideanSpace ℝ (Fin 4)) 1
        rw [hs]
        exact e _
      · show (9 * axisDist (coord p) - 5) / 4 = R⁻¹ * (p : EuclideanSpace ℝ (Fin 4)) 2
        rw [hs]
        ring
      · show 9 * coord p 2 / 4 = R⁻¹ * (p : EuclideanSpace ℝ (Fin 4)) 3
        show 9 * (4 * ((p : EuclideanSpace ℝ (Fin 4)) 3 / R) / 9) / 4 = _
        ring
    have hp : ‖(p : EuclideanSpace ℝ (Fin 4))‖ = 1 := norm_eq_of_mem_sphere p
    apply Subtype.ext
    show ‖lift (coord p)‖⁻¹ • lift (coord p) = _
    rw [hlift, norm_smul, hp, mul_one, norm_inv, inv_inv, Real.norm_of_nonneg hR.le, smul_smul,
      mul_inv_cancel₀ hR.ne', one_smul]
  open_source := isOpen_lt continuous_const (by unfold axisDist; fun_prop)
  open_target := isOpen_coordDomain.preimage continuous_subtype_val
  contMDiffOn_toFun := contMDiffOn_param
  contMDiffOn_invFun := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      Manifold.fact_finrank_euclideanSpace_succ 3
    exact contDiffOn_coord.contMDiffOn.comp
      (contMDiff_coe_sphere (m := ∞)).contMDiffOn (fun _ h => h)

/-- The defect of the genus one model is, up to a positive factor, the difference of the squared
lengths of the two pairs of coordinates. -/
theorem lift_sq (q : EuclideanSpace ℝ (Fin 3)) :
    lift q 2 ^ 2 + lift q 3 ^ 2 - 1 =
      81 / 16 * Surface.StandardModel.defect 1 q := by
  simp only [lift, axisDist, Surface.StandardModel.defect, Surface.StandardModel.profile,
    Fin.prod_univ_one, Fin.val_zero, Nat.cast_zero, Nat.cast_one]
  simp
  ring

/-- The model lies off the axis. -/
theorem axisDist_pos {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ smoothHandlebody 1) :
    0 < axisDist q := by
  simp only [smoothHandlebody, mem_ofPred_eq, Fin.prod_univ_one, Fin.val_zero, Nat.cast_zero,
    Nat.cast_one] at hq
  norm_num at hq
  unfold axisDist
  nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2)]

/-- The sign of the difference of the squared lengths of the pairs at a point of the image. -/
theorem param_sq {q : EuclideanSpace ℝ (Fin 3)} (hq : 0 < axisDist q) :
    (param q : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (param q : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 -
        ((param q : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (param q : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) =
      (‖lift q‖⁻¹) ^ 2 * (81 / 16 * Surface.StandardModel.defect 1 q) := by
  have h01 := lift_fst_sq hq
  rw [← lift_sq]
  simp only [param, PiLp.smul_apply, smul_eq_mul]
  linear_combination -(‖lift q‖⁻¹) ^ 2 * h01

/-- The solid torus where the first pair of coordinates is at least as long as the second. -/
def solidTorus : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
    (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}

/-- Each point of the solid torus is in the image of the chart. -/
theorem mem_target {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hp : p ∈ solidTorus) :
    p ∈ paramDiffeomorph.target := by
  have hsum := EuclideanSpace.real_norm_sq_eq (p : EuclideanSpace ℝ (Fin 4))
  rw [norm_eq_of_mem_sphere p, Fin.sum_univ_four] at hsum
  simp only [solidTorus, mem_ofPred_eq] at hp
  have h₁ : 0 < (p : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (p : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 := by
    linarith
  refine ⟨h₁, ?_⟩
  have := Real.sqrt_pos.2 h₁
  nlinarith [Real.sq_sqrt h₁.le, sq_nonneg ((p : EuclideanSpace ℝ (Fin 4)) 3)]

/-- The solid torus is a smooth handlebody of genus one, and its frontier is the Clifford torus. -/
theorem isSmoothHandlebody_solidTorus :
    IsSmoothHandlebody 1 solidTorus ∧ frontier solidTorus =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 =
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} := by
  have hpos : ∀ q, (0 : ℝ) < (‖lift q‖⁻¹) ^ 2 := fun q => by
    have := norm_pos_iff.2 (lift_ne_zero q)
    positivity
  have hf : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ param (smoothHandlebody 1) := fun q =>
    ⟨paramDiffeomorph, axisDist_pos q.2, fun _ _ => rfl⟩
  have hinj : InjOn param (smoothHandlebody 1) :=
    paramDiffeomorph.toPartialEquiv.injOn.mono fun q hq => axisDist_pos hq
  have himg : param '' smoothHandlebody 1 = solidTorus := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      have h := param_sq (axisDist_pos hq)
      rw [smoothHandlebody_eq] at hq
      simp only [solidTorus, mem_ofPred_eq]
      nlinarith [hpos q, show Surface.StandardModel.defect 1 q ≤ 0 from hq]
    · intro hp
      have hs : 0 < axisDist (coord p) := paramDiffeomorph.map_target' (mem_target hp)
      have hr : param (coord p) = p := paramDiffeomorph.right_inv' (mem_target hp)
      refine ⟨coord p, ?_, hr⟩
      have h := param_sq hs
      rw [hr] at h
      rw [smoothHandlebody_eq]
      show Surface.StandardModel.defect 1 (coord p) ≤ 0
      simp only [solidTorus, mem_ofPred_eq] at hp
      nlinarith [hpos (coord p)]
  refine ⟨⟨param, hf, hinj, himg⟩, ?_⟩
  rw [← himg, IsSmoothHandlebody.frontier_eq hf hinj]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq' : q ∈ smoothHandlebody 1 := by
      rw [← frontier_smoothHandlebody] at hq
      exact (isClosed_smoothHandlebody 1).frontier_subset hq
    have h0 : Surface.StandardModel.defect 1 q = 0 := sub_eq_zero.2 hq
    have h := param_sq (axisDist_pos hq')
    rw [h0, mul_zero, mul_zero, sub_eq_zero] at h
    exact h
  · intro hp
    have hp' : p ∈ solidTorus := le_of_eq hp
    have hr : param (coord p) = p := paramDiffeomorph.right_inv' (mem_target hp')
    refine ⟨coord p, ?_, hr⟩
    have h := param_sq (q := coord p) (paramDiffeomorph.map_target' (mem_target hp'))
    rw [hr, sub_eq_zero.2 hp] at h
    have h0 : Surface.StandardModel.defect 1 (coord p) = 0 := by
      rcases mul_eq_zero.1 h.symm with h | h
      · exact absurd h (hpos _).ne'
      · linarith
    exact sub_eq_zero.1 h0

end CliffordSplitting

/-- The two solid tori on the sides of the Clifford torus form a smooth Heegaard splitting of genus
one of the three-sphere. -/
theorem isSmoothHeegaardSplitting_clifford :
    IsSmoothHeegaardSplitting 1
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    Manifold.fact_finrank_euclideanSpace_succ 3
  obtain ⟨h, hfr⟩ := CliffordSplitting.isSmoothHandlebody_solidTorus
  let D : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    { toEquiv := Manifold.sphereEquiv Manifold.swapPairs
      contMDiff_toFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top
      contMDiff_invFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top }
  have hD : ∀ S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), D '' S =
      Manifold.sphereEquiv Manifold.swapPairs ⁻¹' S := fun S => by
    rw [show (D : _ → _) = Manifold.sphereEquiv Manifold.swapPairs from rfl,
      Equiv.image_eq_preimage_symm, Manifold.sphereEquiv_symm, Manifold.swapPairs_symm]
  have himg : D '' CliffordSplitting.solidTorus =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} := by
    rw [hD]
    ext x
    simp [CliffordSplitting.solidTorus, Manifold.swapPairs_apply]
  refine ⟨h, himg ▸ h.image D, eq_univ_of_forall fun x => ?_, ?_, ?_⟩
  · rw [mem_union, mem_ofPred_eq, mem_ofPred_eq]
    exact le_total _ _
  · show CliffordSplitting.solidTorus ∩ _ = frontier CliffordSplitting.solidTorus
    rw [hfr]
    ext x
    simp [CliffordSplitting.solidTorus, le_antisymm_iff]
  · rw [← himg, show frontier (D '' CliffordSplitting.solidTorus) =
      D '' frontier CliffordSplitting.solidTorus from (D.toHomeomorph.image_frontier _).symm,
      hfr, hD, hD]
    ext x
    simp [CliffordSplitting.solidTorus, Manifold.swapPairs_apply, le_antisymm_iff, and_comm]

end Manifold3
