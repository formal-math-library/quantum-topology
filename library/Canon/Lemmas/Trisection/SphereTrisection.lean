/-
The trisection of the 4-sphere of genus zero.
-/
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.RadialCollar
import Canon.Lemmas.Trisection.SectorOpening
import Canon.Lemmas.Trisection.SphereDiagram
import Canon.Trisection.Manifold

/-!
# The trisection of the 4-sphere of genus zero

In the 4-sphere of `ℝ⁵ = ℝ³ × ℝ²` the normal bundle of the 2-sphere `w = 0` is the set `x ≠ 0`,
and the three sectors of the plane of `w` cut the sphere into three 4-balls.  So the diagram of
genus zero is a diagram of the 4-sphere.

* `Trisection.SphereTrisection.exists_isDiagramOf`: this statement.
-/

open Set Metric Module Filter
open scoped Manifold ContDiff Real RealInnerProductSpace Topology

noncomputable section

namespace Trisection.SphereTrisection

/-- The 4-sphere. -/
abbrev S4 : Type := sphere (0 : EuclideanSpace ℝ (Fin 5)) 1

/-- The 2-sphere. -/
abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) := ⟨finrank_euclideanSpace_fin⟩

instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The point of the plane given by a complex number. -/
def plane (z : ℂ) : EuclideanSpace ℝ (Fin 2) := !₂[z.re, z.im]

/-- The complex number given by the last two coordinates of a point of the 4-sphere. -/
def planePart (p : S4) : ℂ :=
  ⟨(p : EuclideanSpace ℝ (Fin 5)) 3, (p : EuclideanSpace ℝ (Fin 5)) 4⟩

theorem norm_eq_one (p : S4) :
    (p : EuclideanSpace ℝ (Fin 5)) 0 ^ 2 + (p : EuclideanSpace ℝ (Fin 5)) 1 ^ 2 +
      (p : EuclideanSpace ℝ (Fin 5)) 2 ^ 2 + (p : EuclideanSpace ℝ (Fin 5)) 3 ^ 2 +
      (p : EuclideanSpace ℝ (Fin 5)) 4 ^ 2 = 1 := by
  have h : ‖(p : EuclideanSpace ℝ (Fin 5))‖ ^ 2 = 1 := by simp
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five] at h
  simpa using h

theorem mk_mem_sphere {x : EuclideanSpace ℝ (Fin 5)}
    (h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 = 1) :
    x ∈ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
  simpa using h

theorem norm_two (x : S2) :
    (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
      (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
  have h : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by simp
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
  simpa using h

/-- `(x, w) ↦ (x, w) / √(1 + ‖w‖²)`, before the sphere. -/
def tubeVal (p : S2 × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 5) :=
  (√(1 + p.2 0 ^ 2 + p.2 1 ^ 2))⁻¹ •
    !₂[(p.1 : EuclideanSpace ℝ (Fin 3)) 0, (p.1 : EuclideanSpace ℝ (Fin 3)) 1,
      (p.1 : EuclideanSpace ℝ (Fin 3)) 2, p.2 0, p.2 1]

theorem sqrt_pos' (w : EuclideanSpace ℝ (Fin 2)) : 0 < √(1 + w 0 ^ 2 + w 1 ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

theorem tubeVal_mem (p : S2 × EuclideanSpace ℝ (Fin 2)) :
    tubeVal p ∈ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 := by
  apply mk_mem_sphere
  have h := sqrt_pos' p.2
  simp only [tubeVal, PiLp.smul_apply, smul_eq_mul]
  simp
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  linarith [norm_two p.1]

/-- The tubular neighbourhood of the 2-sphere. -/
def tube (p : S2 × EuclideanSpace ℝ (Fin 2)) : S4 := ⟨tubeVal p, tubeVal_mem p⟩

/-- The image of the tube. -/
def tubeTarget : Set S4 :=
  {p | 0 < (p : EuclideanSpace ℝ (Fin 5)) 0 ^ 2 + (p : EuclideanSpace ℝ (Fin 5)) 1 ^ 2 +
    (p : EuclideanSpace ℝ (Fin 5)) 2 ^ 2}

theorem contMDiff_tube : ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ tube := by
  refine ContMDiff.codRestrict_sphere (f := tubeVal) ?_ tubeVal_mem
  have hx : ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      fun p : S2 × EuclideanSpace ℝ (Fin 2) => (p.1 : EuclideanSpace ℝ (Fin 3)) :=
    contMDiff_coe_sphere.comp contMDiff_fst
  have h : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) =>
      (√(1 + v.2 0 ^ 2 + v.2 1 ^ 2))⁻¹ • !₂[v.1 0, v.1 1, v.1 2, v.2 0, v.2 1] := by
    have hs : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) =>
        1 + v.2 0 ^ 2 + v.2 1 ^ 2 := by fun_prop
    refine ((hs.sqrt fun v => ?_).inv fun v => (sqrt_pos' v.2).ne').smul ?_
    · positivity
    · refine contDiff_piLp' 2 fun i => ?_
      fin_cases i <;> simp <;> fun_prop
  exact h.contMDiff.comp (hx.prodMk_space contMDiff_snd)

/-- The first three coordinates of a point of the 4-sphere. -/
def spacePart (p : S4) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(p : EuclideanSpace ℝ (Fin 5)) 0, (p : EuclideanSpace ℝ (Fin 5)) 1,
    (p : EuclideanSpace ℝ (Fin 5)) 2]

theorem norm_spacePart_sq (p : S4) :
    ‖spacePart p‖ ^ 2 = (p : EuclideanSpace ℝ (Fin 5)) 0 ^ 2 +
      (p : EuclideanSpace ℝ (Fin 5)) 1 ^ 2 + (p : EuclideanSpace ℝ (Fin 5)) 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [spacePart]

theorem mem_tubeTarget_iff (p : S4) : p ∈ tubeTarget ↔ spacePart p ≠ 0 := by
  rw [tubeTarget, mem_ofPred_eq, ← norm_spacePart_sq, ← norm_ne_zero_iff, sq_pos_iff]

/-- The inverse of the tube. -/
def tubeInv (p : S4) : S2 × EuclideanSpace ℝ (Fin 2) :=
  (Schoenflies.sphereRetraction 2 (spacePart p), ‖spacePart p‖⁻¹ • plane (planePart p))

theorem spacePart_tube (q : S2 × EuclideanSpace ℝ (Fin 2)) :
    spacePart (tube q) = (√(1 + q.2 0 ^ 2 + q.2 1 ^ 2))⁻¹ • (q.1 : EuclideanSpace ℝ (Fin 3)) := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [spacePart, tube, tubeVal]

theorem tubeInv_tube (q : S2 × EuclideanSpace ℝ (Fin 2)) :
    tube q ∈ tubeTarget ∧ tubeInv (tube q) = q := by
  have hpos := sqrt_pos' q.2
  have hne : (q.1 : EuclideanSpace ℝ (Fin 3)) ≠ 0 := ne_zero_of_mem_unit_sphere q.1
  have h : spacePart (tube q) ≠ 0 := by
    rw [spacePart_tube]
    exact smul_ne_zero (inv_ne_zero hpos.ne') hne
  have hn : ‖spacePart (tube q)‖ = (√(1 + q.2 0 ^ 2 + q.2 1 ^ 2))⁻¹ := by
    rw [spacePart_tube, norm_smul, norm_eq_of_mem_sphere q.1, mul_one, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hpos)]
  refine ⟨(mem_tubeTarget_iff _).2 h, Prod.ext (Subtype.ext ?_) ?_⟩
  · simp only [tubeInv]
    rw [Schoenflies.coe_sphereRetraction h, hn, spacePart_tube, smul_smul, inv_inv,
      mul_inv_cancel₀ hpos.ne', one_smul]
  · simp only [tubeInv, hn]
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [plane, planePart, tube, tubeVal] <;> field_simp

theorem tube_tubeInv {p : S4} (hp : p ∈ tubeTarget) : tube (tubeInv p) = p := by
  have h : spacePart p ≠ 0 := (mem_tubeTarget_iff p).1 hp
  have hn : 0 < ‖spacePart p‖ := norm_pos_iff.2 h
  have hs : √(1 + (tubeInv p).2 0 ^ 2 + (tubeInv p).2 1 ^ 2) = ‖spacePart p‖⁻¹ := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    have hsum := norm_eq_one p
    have hsp := norm_spacePart_sq p
    simp [tubeInv, plane, planePart]
    field_simp
    linarith
  refine Subtype.ext ?_
  change tubeVal (tubeInv p) = _
  rw [tubeVal, hs, inv_inv]
  refine PiLp.ext fun i => ?_
  have hc := Schoenflies.coe_sphereRetraction h
  fin_cases i <;> simp [tubeInv, plane, planePart, hc] <;> field_simp <;> simp [spacePart]

theorem contMDiffOn_tubeInv : ContMDiffOn (𝓡 4) ((𝓡 2).prod (𝓡 2)) ∞ tubeInv tubeTarget := by
  intro p hp
  have h := (mem_tubeTarget_iff p).1 hp
  have hco : ContMDiff (𝓡 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ∞ ((↑) : S4 → EuclideanSpace ℝ (Fin 5)) := contMDiff_coe_sphere
  have hsp : ContMDiff (𝓡 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ spacePart := by
    have h3 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 5) =>
        (!₂[v 0, v 1, v 2] : EuclideanSpace ℝ (Fin 3)) :=
      contDiff_piLp' 2 fun i => by fin_cases i <;> simp <;> fun_prop
    exact h3.contMDiff.comp hco
  have hpl : ContMDiff (𝓡 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ fun p => plane (planePart p) := by
    have h2 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 5) =>
        (!₂[v 3, v 4] : EuclideanSpace ℝ (Fin 2)) :=
      contDiff_piLp' 2 fun i => by fin_cases i <;> simp <;> fun_prop
    exact h2.contMDiff.comp hco
  refine (ContMDiffAt.prodMk ?_ ?_).contMDiffWithinAt
  · exact (Manifold.contMDiffAt_sphereRetraction h).comp p (hsp p)
  · have h4 : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) => ‖v‖⁻¹) (spacePart p) :=
      (contDiffAt_norm ℝ h).inv (norm_ne_zero_iff.2 h)
    exact (h4.contMDiffAt.comp p (hsp p)).smul (hpl p)

theorem isOpen_tubeTarget : IsOpen tubeTarget := by
  refine isOpen_lt continuous_const ?_
  fun_prop

/-- The tube as a partial diffeomorphism. -/
def tubeDiffeo :
    PartialDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡 4) (S2 × EuclideanSpace ℝ (Fin 2)) S4 ∞ where
  toFun := tube
  invFun := tubeInv
  source := univ
  target := tubeTarget
  map_source' q _ := (tubeInv_tube q).1
  map_target' _ _ := mem_univ _
  left_inv' q _ := (tubeInv_tube q).2
  right_inv' _ hp := tube_tubeInv hp
  open_source := isOpen_univ
  open_target := isOpen_tubeTarget
  contMDiffOn_toFun := contMDiff_tube.contMDiffOn
  contMDiffOn_invFun := contMDiffOn_tubeInv

theorem isLocalDiffeomorph_tube : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ tube :=
  fun _ => ⟨tubeDiffeo, mem_univ _, fun _ _ => rfl⟩

theorem isOpenEmbedding_tube : Topology.IsOpenEmbedding tube := by
  refine isLocalDiffeomorph_tube.isLocalHomeomorph.isOpenEmbedding_of_injective fun q q' h => ?_
  rw [← (tubeInv_tube q).2, h, (tubeInv_tube q').2]

/-- The angle `2π c/3` at which the sector `c` begins. -/
def startAngle (c : Fin 3) : ℝ := 2 * π * (c : ℝ) / 3

/-- The signed distance of a point from the line of the angle `2π c/3`. -/
def side (c : Fin 3) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -Real.sin (startAngle c) * w 0 + Real.cos (startAngle c) * w 1

theorem side_polar (c : Fin 3) (r θ : ℝ) :
    side c (polar r θ) = r * Real.sin (θ - startAngle c) := by
  rw [Real.sin_sub]
  simp [side, polar]
  ring

theorem sin_cos_third :
    Real.sin (2 * π / 3) = √3 / 2 ∧ Real.cos (2 * π / 3) = -(1 / 2) ∧
      Real.sin (4 * π / 3) = -(√3 / 2) ∧ Real.cos (4 * π / 3) = -(1 / 2) := by
  have h : (2 : ℝ) * π / 3 = π - π / 3 := by ring
  have h' : (4 : ℝ) * π / 3 = π / 3 + π := by ring
  rw [h, h', Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_add_pi, Real.cos_add_pi,
    Real.sin_pi_div_three, Real.cos_pi_div_three]
  simp

/-- The line where the sector `c` ends is the one where the next begins. -/
theorem side_succ_polar (c : Fin 3) (r t : ℝ) :
    side (c + 1) (polar r (startAngle c + t)) = r * Real.sin (t - 2 * π / 3) := by
  rw [side_polar]
  congr 1
  fin_cases c
  · simp [startAngle]
  · simp [startAngle]; ring_nf
  · simp [startAngle]
    rw [← Real.sin_sub_two_pi]
    ring_nf

theorem side_sum (w : EuclideanSpace ℝ (Fin 2)) : side 0 w + side 1 w + side 2 w = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := sin_cos_third
  have e1 : startAngle 1 = 2 * π / 3 := by simp [startAngle]
  have e2 : startAngle 2 = 4 * π / 3 := by simp [startAngle]; ring
  simp only [side, e1, e2, h1, h2, h3, h4, show startAngle 0 = 0 by simp [startAngle],
    Real.sin_zero, Real.cos_zero]
  ring

theorem plane_exp (r θ : ℝ) : plane ((r : ℂ) * Complex.exp (θ * Complex.I)) = polar r θ := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [plane, polar, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem mem_sector_iff (c : Fin 3) (w : EuclideanSpace ℝ (Fin 2)) :
    w ∈ sector c ↔ 0 ≤ side c w ∧ side (c + 1) w ≤ 0 := by
  have hpi := Real.pi_pos
  constructor
  · rintro ⟨r, θ, hr, h1, h2, rfl⟩
    obtain ⟨t, rfl⟩ : ∃ t, θ = startAngle c + t := ⟨θ - startAngle c, by ring⟩
    have ht : 0 ≤ t := by simp only [startAngle] at h1; linarith
    have ht' : t ≤ 2 * π / 3 := by
      have e : 2 * π * ((c : ℝ) + 1) / 3 = 2 * π * (c : ℝ) / 3 + 2 * π / 3 := by ring
      simp only [startAngle] at h2
      linarith
    rw [side_polar, side_succ_polar, add_sub_cancel_left]
    exact ⟨mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi ht (by linarith)),
      mul_nonpos_of_nonneg_of_nonpos hr
        (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))⟩
  · rintro ⟨h1, h2⟩
    let u : ℂ := (⟨w 0, w 1⟩ : ℂ) * Complex.exp (((-startAngle c : ℝ) : ℂ) * Complex.I)
    have hw : w = polar ‖u‖ (startAngle c + u.arg) := by
      rw [← plane_exp, Complex.ofReal_add, add_mul, Complex.exp_add,
        mul_left_comm, Complex.norm_mul_exp_arg_mul_I]
      simp only [u]
      rw [mul_left_comm, ← Complex.exp_add]
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [plane]
    rw [hw, side_polar, add_sub_cancel_left] at h1
    rw [hw, side_succ_polar] at h2
    rcases (norm_nonneg u).eq_or_lt with h | h
    · refine ⟨0, startAngle c, le_rfl, le_rfl, ?_, ?_⟩
      · have e : 2 * π * ((c : ℝ) + 1) / 3 = startAngle c + 2 * π / 3 := by
          simp only [startAngle]; ring
        linarith
      · rw [hw, ← h]; refine PiLp.ext fun i => ?_; fin_cases i <;> simp [polar]
    · refine ⟨‖u‖, startAngle c + u.arg, h.le, ?_, ?_, hw⟩
      · have : 0 ≤ u.arg := by
          by_contra! hlt
          nlinarith [Real.sin_neg_of_neg_of_neg_pi_lt hlt u.neg_pi_lt_arg]
        simp only [startAngle]
        linarith
      · have : u.arg ≤ 2 * π / 3 := by
          by_contra! hlt
          nlinarith [Real.sin_pos_of_pos_of_lt_pi (x := u.arg - 2 * π / 3) (by linarith)
            (by linarith [u.arg_le_pi])]
        have e : 2 * π * ((c : ℝ) + 1) / 3 = startAngle c + 2 * π / 3 := by
          simp only [startAngle]; ring
        linarith

theorem exists_mem_sector (w : EuclideanSpace ℝ (Fin 2)) : ∃ c, w ∈ sector c := by
  have h := side_sum w
  simp only [mem_sector_iff, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false]
  change (0 ≤ side 0 w ∧ side 1 w ≤ 0) ∨ (0 ≤ side 1 w ∧ side 2 w ≤ 0) ∨
    (0 ≤ side 2 w ∧ side 0 w ≤ 0)
  by_cases h0 : 0 ≤ side 0 w
  · by_cases h1 : side 1 w ≤ 0
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  · by_cases h2 : 0 ≤ side 2 w
    · exact Or.inr (Or.inr ⟨h2, by linarith⟩)
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)

theorem side_zero_iff (w : EuclideanSpace ℝ (Fin 2)) :
    (side 0 w = 0 ∧ side 1 w = 0) ↔ w = 0 := by
  obtain ⟨h1, h2, -, -⟩ := sin_cos_third
  have e1 : startAngle 1 = 2 * π / 3 := by simp [startAngle]
  simp only [side, e1, h1, h2, show startAngle 0 = 0 by simp [startAngle],
    Real.sin_zero, Real.cos_zero]
  constructor
  · rintro ⟨a, b⟩
    have a' : w 1 = 0 := by linarith
    have hs : 0 < √3 := by positivity
    have b' : w 0 = 0 := by
      rw [a'] at b
      nlinarith
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [a', b']
  · rintro rfl
    simp

theorem mem_sector_inter_iff (w : EuclideanSpace ℝ (Fin 2)) :
    w ∈ sector 0 ∧ w ∈ sector 1 ∧ w ∈ sector 2 ↔ w = 0 := by
  simp only [mem_sector_iff, ← side_zero_iff]
  have h := side_sum w
  constructor
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩
    change side 2 w ≤ 0 at d
    change side 0 w ≤ 0 at f
    constructor <;> linarith
  · rintro ⟨a, b⟩
    refine ⟨⟨a.ge, b.le⟩, ⟨b.ge, ?_⟩, ⟨?_, a.le⟩⟩
    · change side 2 w ≤ 0; linarith
    · linarith

/-- Two neighbouring sectors meet in the ray between them. -/
theorem mem_ray_iff (c : Fin 3) (w : EuclideanSpace ℝ (Fin 2)) :
    w ∈ sector (c + 2) ∧ w ∈ sector c ↔ ∃ r, 0 ≤ r ∧ w = polar r (startAngle c) := by
  have hpi := Real.pi_pos
  constructor
  · rintro ⟨h2, r, θ, hr, h1, h3, rfl⟩
    have hs := ((mem_sector_iff (c + 2) _).1 h2).2
    rw [show c + 2 + 1 = c by fin_cases c <;> rfl, side_polar] at hs
    rcases hr.eq_or_lt with rfl | hr
    · exact ⟨0, le_rfl, PiLp.ext fun i => by fin_cases i <;> simp [polar]⟩
    · refine ⟨r, hr.le, ?_⟩
      rcases (show startAngle c ≤ θ from h1).eq_or_lt with e | e
      · rw [← e]
      · have e' : 2 * π * ((c : ℝ) + 1) / 3 = startAngle c + 2 * π / 3 := by
          simp only [startAngle]; ring
        nlinarith [Real.sin_pos_of_pos_of_lt_pi (x := θ - startAngle c) (by linarith)
          (by linarith)]
  · rintro ⟨r, hr, rfl⟩
    refine ⟨(mem_sector_iff _ _).2 ⟨?_, ?_⟩, r, startAngle c, hr, le_rfl, ?_, rfl⟩
    · have e : startAngle c - startAngle (c + 2) = 2 * π / 3 ∨
          startAngle c - startAngle (c + 2) = -(2 * π) + 2 * π / 3 := by
        fin_cases c
        · exact Or.inr (by simp [startAngle]; ring)
        · exact Or.inl (by simp [startAngle])
        · exact Or.inl (by simp [startAngle]; ring)
      rw [side_polar]
      refine mul_nonneg hr ?_
      rcases e with e | e <;> rw [e]
      · exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      · rw [neg_add_eq_sub, Real.sin_sub_two_pi]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    · rw [show c + 2 + 1 = c by fin_cases c <;> rfl, side_polar, sub_self, Real.sin_zero,
        mul_zero]
    · have e' : 2 * π * ((c : ℝ) + 1) / 3 = startAngle c + 2 * π / 3 := by
        simp only [startAngle]; ring
      linarith

/-- The point of the plane of the last two coordinates. -/
def planePoint (p : S4) : EuclideanSpace ℝ (Fin 2) := plane (planePart p)

/-- The three pieces of the 4-sphere. -/
def piece (c : Fin 3) : Set S4 := planePoint ⁻¹' sector c

/-- The stereographic projection from the south pole of the last coordinate. -/
def capInv (p : S4) : EuclideanSpace ℝ (Fin 4) :=
  (1 + (p : EuclideanSpace ℝ (Fin 5)) 4)⁻¹ • !₂[(p : EuclideanSpace ℝ (Fin 5)) 0,
    (p : EuclideanSpace ℝ (Fin 5)) 1, (p : EuclideanSpace ℝ (Fin 5)) 2,
    (p : EuclideanSpace ℝ (Fin 5)) 3]

/-- The denominator of the inverse of the stereographic projection. -/
def capDen (q : EuclideanSpace ℝ (Fin 4)) : ℝ := 1 + q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2

theorem capDen_pos (q : EuclideanSpace ℝ (Fin 4)) : 0 < capDen q := by
  unfold capDen; positivity

/-- The inverse of the stereographic projection, before the sphere. -/
def capVal (q : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 5) :=
  (capDen q)⁻¹ • !₂[2 * q 0, 2 * q 1, 2 * q 2, 2 * q 3,
    1 - q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 - q 3 ^ 2]

theorem capVal_mem (q : EuclideanSpace ℝ (Fin 4)) :
    capVal q ∈ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 := by
  apply mk_mem_sphere
  have h := capDen_pos q
  simp only [capVal, PiLp.smul_apply, smul_eq_mul]
  simp
  field_simp
  unfold capDen
  ring

/-- The inverse of the stereographic projection. -/
def cap (q : EuclideanSpace ℝ (Fin 4)) : S4 := ⟨capVal q, capVal_mem q⟩

theorem cap_four (q : EuclideanSpace ℝ (Fin 4)) :
    (cap q : EuclideanSpace ℝ (Fin 5)) 4 =
      (1 - q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 - q 3 ^ 2) / capDen q := by
  simp [cap, capVal, div_eq_inv_mul]

theorem one_add_cap_four (q : EuclideanSpace ℝ (Fin 4)) :
    1 + (cap q : EuclideanSpace ℝ (Fin 5)) 4 = 2 / capDen q := by
  have h := capDen_pos q
  rw [cap_four, eq_div_iff h.ne', add_mul, div_mul_cancel₀ _ h.ne', one_mul]
  unfold capDen; ring

theorem capInv_cap (q : EuclideanSpace ℝ (Fin 4)) : capInv (cap q) = q := by
  have h := capDen_pos q
  rw [capInv, one_add_cap_four, inv_div]
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [cap, capVal] <;> field_simp

theorem capDen_capInv {p : S4} (hp : 0 < 1 + (p : EuclideanSpace ℝ (Fin 5)) 4) :
    capDen (capInv p) = 2 / (1 + (p : EuclideanSpace ℝ (Fin 5)) 4) := by
  have h := norm_eq_one p
  simp [capDen, capInv]
  field_simp
  linear_combination h

theorem cap_capInv {p : S4} (hp : 0 < 1 + (p : EuclideanSpace ℝ (Fin 5)) 4) :
    cap (capInv p) = p := by
  have h := norm_eq_one p
  refine Subtype.ext ?_
  change capVal _ = _
  rw [capVal, capDen_capInv hp, inv_div]
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [capInv] <;> field_simp
  linear_combination -h

theorem contMDiff_cap : ContMDiff (𝓡 4) (𝓡 4) ∞ cap := by
  refine ContMDiff.codRestrict_sphere (f := capVal) ?_ capVal_mem
  have h : ContDiff ℝ ∞ capVal := by
    have hd : ContDiff ℝ ∞ capDen := by unfold capDen; fun_prop
    refine (hd.inv fun q => (capDen_pos q).ne').smul (contDiff_piLp' 2 fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  exact h.contMDiff

theorem contMDiffOn_capInv :
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ capInv {p : S4 | 0 < 1 + (p : EuclideanSpace ℝ (Fin 5)) 4} := by
  intro p hp
  rw [mem_ofPred_eq] at hp
  have h : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 5) =>
      ((1 + v 4)⁻¹ • !₂[v 0, v 1, v 2, v 3] : EuclideanSpace ℝ (Fin 4)))
      (p : EuclideanSpace ℝ (Fin 5)) := by
    have hd : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 5) => 1 + v 4)
        (p : EuclideanSpace ℝ (Fin 5)) := by fun_prop
    have hn : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 5) =>
        (!₂[v 0, v 1, v 2, v 3] : EuclideanSpace ℝ (Fin 4)) :=
      contDiff_piLp' 2 fun i => by fin_cases i <;> simp <;> fun_prop
    exact (hd.inv (ne_of_gt hp)).smul hn.contDiffAt
  exact (h.contMDiffAt.comp p (contMDiff_coe_sphere p)).contMDiffWithinAt

/-- The stereographic projection as a partial diffeomorphism. -/
def capDiffeo : PartialDiffeomorph (𝓡 4) (𝓡 4) (EuclideanSpace ℝ (Fin 4)) S4 ∞ where
  toFun := cap
  invFun := capInv
  source := univ
  target := {p | 0 < 1 + (p : EuclideanSpace ℝ (Fin 5)) 4}
  map_source' q _ := by
    rw [mem_ofPred_eq, one_add_cap_four]
    exact div_pos two_pos (capDen_pos q)
  map_target' _ _ := mem_univ _
  left_inv' q _ := capInv_cap q
  right_inv' _ hp := cap_capInv hp
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const (by fun_prop)
  contMDiffOn_toFun := contMDiff_cap.contMDiffOn
  contMDiffOn_invFun := contMDiffOn_capInv

theorem cap_four_nonneg_iff (q : EuclideanSpace ℝ (Fin 4)) :
    (0 ≤ (cap q : EuclideanSpace ℝ (Fin 5)) 4 ↔ ‖q‖ ≤ 1) ∧
      ((cap q : EuclideanSpace ℝ (Fin 5)) 4 = 0 ↔ ‖q‖ = 1) := by
  have h : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp
  rw [cap_four, ← sq_le_one_iff₀ (norm_nonneg q), ← sq_eq_sq₀ (norm_nonneg q) zero_le_one, one_pow, h,
    div_nonneg_iff, div_eq_zero_iff]
  have hd := capDen_pos q
  constructor
  · constructor
    · rintro (⟨a, -⟩ | ⟨-, b⟩) <;> linarith
    · intro a; exact Or.inl ⟨by linarith, hd.le⟩
  · constructor
    · rintro (a | b) <;> linarith
    · intro a; exact Or.inl (by linarith)

theorem one_add_tube_four_pos (q : S2 × EuclideanSpace ℝ (Fin 2)) :
    0 < 1 + (tube q : EuclideanSpace ℝ (Fin 5)) 4 := by
  have h := norm_eq_one (tube q)
  have h' : tube q ∈ tubeTarget := (tubeInv_tube q).1
  rw [tubeTarget, mem_ofPred_eq] at h'
  nlinarith [sq_nonneg ((tube q : EuclideanSpace ℝ (Fin 5)) 3)]

/-- The half disc bundle of the 2-sphere inside the 4-ball. -/
def halfTube (q : S2 × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) := capInv (tube q)

theorem cap_halfTube (q : S2 × EuclideanSpace ℝ (Fin 2)) : cap (halfTube q) = tube q :=
  cap_capInv (one_add_tube_four_pos q)

theorem injective_halfTube : Function.Injective halfTube := fun q q' h =>
  isOpenEmbedding_tube.injective (by rw [← cap_halfTube, h, cap_halfTube])

theorem isLocalDiffeomorph_halfTube :
    IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ halfTube := fun q => by
  have h : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ capInv (tube q) :=
    ⟨capDiffeo.symm, one_add_tube_four_pos q, fun _ _ => rfl⟩
  exact IsLocalDiffeomorphAt.comp (𝓡 4) (EuclideanSpace ℝ (Fin 4)) (isLocalDiffeomorph_tube q) h

theorem planePart_tube (q : S2 × EuclideanSpace ℝ (Fin 2)) :
    planePart (tube q) = ((√(1 + q.2 0 ^ 2 + q.2 1 ^ 2))⁻¹ : ℝ) * (⟨q.2 0, q.2 1⟩ : ℂ) := by
  refine Complex.ext ?_ ?_ <;> simp [planePart, tube, tubeVal]

/-- The angle `2π c/3 + π/3` of the middle of the sector `c`. -/
def middle (c : Fin 3) : ℝ := startAngle c + π / 3

/-- Open the upper half of the last two coordinates to the sector `c`, before the sphere. -/
def twistVal (f : ℂ → ℂ) (p : S4) : EuclideanSpace ℝ (Fin 5) :=
  !₂[(p : EuclideanSpace ℝ (Fin 5)) 0, (p : EuclideanSpace ℝ (Fin 5)) 1,
    (p : EuclideanSpace ℝ (Fin 5)) 2, (f (planePart p)).re, (f (planePart p)).im]

theorem twistVal_mem {f : ℂ → ℂ} (hf : ∀ z, ‖f z‖ = ‖z‖) (p : S4) :
    twistVal f p ∈ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 := by
  apply mk_mem_sphere
  have h := norm_eq_one p
  have e : ‖f (planePart p)‖ ^ 2 = ‖planePart p‖ ^ 2 := by rw [hf]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at e
  simp only [planePart] at e
  simp [twistVal]
  simp only [planePart]
  linarith

/-- Apply a norm preserving map to the last two coordinates. -/
def twist (f : ℂ → ℂ) (hf : ∀ z, ‖f z‖ = ‖z‖) (p : S4) : S4 :=
  ⟨twistVal f p, twistVal_mem hf p⟩

theorem planePart_twist (f : ℂ → ℂ) (hf : ∀ z, ‖f z‖ = ‖z‖) (p : S4) :
    planePart (twist f hf p) = f (planePart p) := by
  refine Complex.ext ?_ ?_ <;> simp [planePart, twist, twistVal]

theorem twist_twist {f g : ℂ → ℂ} (hf : ∀ z, ‖f z‖ = ‖z‖) (hg : ∀ z, ‖g z‖ = ‖z‖) {p : S4}
    (h : f (g (planePart p)) = planePart p) : twist f hf (twist g hg p) = p := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  change twistVal f (twist g hg p) i = _
  rw [twistVal, planePart_twist, h]
  fin_cases i <;> rfl

theorem continuous_planePart : Continuous planePart := by
  have e : planePart = fun p : S4 => ((p : EuclideanSpace ℝ (Fin 5)) 3 : ℂ) +
      ((p : EuclideanSpace ℝ (Fin 5)) 4 : ℂ) * Complex.I := by
    funext p; refine Complex.ext ?_ ?_ <;> simp [planePart]
  rw [e]; fun_prop

theorem continuousAt_twist {f : ℂ → ℂ} (hf : ∀ z, ‖f z‖ = ‖z‖) {p : S4}
    (h : ContinuousAt f (planePart p)) : ContinuousAt (twist f hf) p := by
  refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
  have hF : Continuous fun v : EuclideanSpace ℝ (Fin 5) × ℂ =>
      (!₂[v.1 0, v.1 1, v.1 2, v.2.re, v.2.im] : EuclideanSpace ℝ (Fin 5)) := by fun_prop
  exact hF.continuousAt.comp (continuous_subtype_val.continuousAt.prodMk
    (h.comp continuous_planePart.continuousAt))

theorem contMDiffAt_twist {f : ℂ → ℂ} (hf : ∀ z, ‖f z‖ = ‖z‖) {p : S4}
    (h : ContDiffAt ℝ ∞ f (planePart p)) : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (twist f hf) p := by
  have hz : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 5) =>
      (v 3 : ℂ) + (v 4 : ℂ) * Complex.I :=
    ((Complex.ofRealCLM.contDiff).comp (by fun_prop)).add
      (((Complex.ofRealCLM.contDiff).comp (by fun_prop)).mul contDiff_const)
  have e : planePart p = ((p : EuclideanSpace ℝ (Fin 5)) 3 : ℂ) +
      ((p : EuclideanSpace ℝ (Fin 5)) 4 : ℂ) * Complex.I := by
    refine Complex.ext ?_ ?_ <;> simp [planePart]
  rw [e] at h
  have hw : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 5) =>
      f ((v 3 : ℂ) + (v 4 : ℂ) * Complex.I)) (p : EuclideanSpace ℝ (Fin 5)) :=
    h.comp (p : EuclideanSpace ℝ (Fin 5)) hz.contDiffAt
  have hF : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 5) × ℂ =>
      (!₂[v.1 0, v.1 1, v.1 2, Complex.reCLM v.2, Complex.imCLM v.2] :
        EuclideanSpace ℝ (Fin 5)) :=
    contDiff_piLp' 2 fun i => by
      fin_cases i
      · simp; fun_prop
      · simp; fun_prop
      · simp; fun_prop
      · exact Complex.reCLM.contDiff.comp contDiff_snd
      · exact Complex.imCLM.contDiff.comp contDiff_snd
  have hv : ContMDiffAt (𝓡 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ∞ (twistVal f) p := by
    have h' := hF.contDiffAt.comp (p : EuclideanSpace ℝ (Fin 5)) (contDiffAt_id.prodMk hw)
    refine (h'.contMDiffAt.comp p (contMDiff_coe_sphere p)).congr_of_eventuallyEq
      (Eventually.of_forall fun q => ?_)
    have eq : planePart q = ((q : EuclideanSpace ℝ (Fin 5)) 3 : ℂ) +
        ((q : EuclideanSpace ℝ (Fin 5)) 4 : ℂ) * Complex.I := by
      refine Complex.ext ?_ ?_ <;> simp [planePart]
    simp [twistVal, eq]
  have hn : ∀ q, twistVal f q ≠ 0 := fun q => ne_zero_of_mem_unit_sphere (twist f hf q)
  refine ((Manifold.contMDiffAt_sphereRetraction (hn p)).comp p hv).congr_of_eventuallyEq
    (Eventually.of_forall fun q => Subtype.ext ?_)
  rw [Function.comp_apply, Schoenflies.coe_sphereRetraction (hn q),
    mem_sphere_zero_iff_norm.1 (twistVal_mem hf q), inv_one, one_smul]
  rfl

/-- The opening of the last two coordinates as a partial diffeomorphism. -/
def twistDiffeo (c : Fin 3) : PartialDiffeomorph (𝓡 4) (𝓡 4) S4 S4 ∞ where
  toFun := twist (SectorOpening.opening (middle c)) (SectorOpening.norm_opening _)
  invFun := twist (SectorOpening.closing (middle c)) (SectorOpening.norm_closing _)
  source := {p | -Complex.I * planePart p ∈ Complex.slitPlane}
  target := {p | Complex.exp (-(middle c * Complex.I)) * planePart p ∈ SectorOpening.wide}
  map_source' p hp := by
    rw [mem_ofPred_eq] at hp ⊢
    rw [planePart_twist, SectorOpening.opening, ← mul_assoc, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, one_mul]
    exact SectorOpening.turn_mem_wide hp
  map_target' p hp := by
    rw [mem_ofPred_eq] at hp ⊢
    rw [planePart_twist, SectorOpening.closing, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg,
      one_mul]
    exact SectorOpening.turn_mem_slitPlane hp
  left_inv' p _ := twist_twist _ _ (SectorOpening.closing_opening _ _)
  right_inv' p hp := twist_twist _ _ (SectorOpening.opening_closing _ hp)
  open_source := Complex.isOpen_slitPlane.preimage (continuous_const.mul continuous_planePart)
  open_target := SectorOpening.isOpen_wide.preimage (continuous_const.mul continuous_planePart)
  contMDiffOn_toFun p hp :=
    (contMDiffAt_twist _ (SectorOpening.contDiffAt_opening _ hp)).contMDiffWithinAt
  contMDiffOn_invFun p hp :=
    (contMDiffAt_twist _ (SectorOpening.contDiffAt_closing _ hp)).contMDiffWithinAt

/-- The map of the 4-ball onto the piece `c`. -/
def ballMap (c : Fin 3) (q : EuclideanSpace ℝ (Fin 4)) : S4 :=
  twist (SectorOpening.opening (middle c)) (SectorOpening.norm_opening _) (cap q)

theorem injective_ballMap (c : Fin 3) : Function.Injective (ballMap c) := fun q q' h => by
  have h' := congrArg
    (twist (SectorOpening.closing (middle c)) (SectorOpening.norm_closing _)) h
  rw [ballMap, ballMap, twist_twist _ _ (SectorOpening.closing_opening _ _),
    twist_twist _ _ (SectorOpening.closing_opening _ _)] at h'
  rw [← capInv_cap q, h', capInv_cap]

theorem plane_opening (c : Fin 3) {r θ : ℝ} (hr : 0 ≤ r) (h : θ ∈ Icc 0 π) :
    plane (SectorOpening.opening (middle c) ((r : ℂ) * Complex.exp (θ * Complex.I))) =
      polar r (2 * π * (c : ℝ) / 3 + 2 * θ / 3) := by
  rw [SectorOpening.opening_polar _ hr h, plane_exp]
  congr 1
  simp only [middle, startAngle]
  ring

theorem ballMap_mem {c : Fin 3} {q : EuclideanSpace ℝ (Fin 4)} (hq : ‖q‖ ≤ 1) :
    ballMap c q ∈ piece c := by
  have h : 0 ≤ (planePart (cap q)).im := (cap_four_nonneg_iff q).1.2 hq
  have ha := Complex.arg_nonneg_iff.2 h
  rw [piece, mem_preimage, planePoint, ballMap, planePart_twist,
    ← Complex.norm_mul_exp_arg_mul_I (planePart (cap q)),
    plane_opening c (norm_nonneg _) ⟨ha, Complex.arg_le_pi _⟩]
  exact ⟨_, _, norm_nonneg _, by linarith, by
    have := Complex.arg_le_pi (planePart (cap q))
    linarith [show 2 * π * ((c : ℝ) + 1) / 3 = 2 * π * (c : ℝ) / 3 + 2 * π / 3 by ring], rfl⟩

theorem exists_ballMap_eq {c : Fin 3} {p : S4} (hp : p ∈ piece c) :
    ∃ q, ‖q‖ ≤ 1 ∧ ballMap c q = p := by
  obtain ⟨r, θ, hr, h1, h2, he⟩ := hp
  let t := (θ - 2 * π * (c : ℝ) / 3) * (3 / 2)
  have ht : t ∈ Icc 0 π := by
    constructor <;> simp only [t]
    · linarith
    · linarith [show 2 * π * ((c : ℝ) + 1) / 3 = 2 * π * (c : ℝ) / 3 + 2 * π / 3 by ring]
  have hw : SectorOpening.opening (middle c) ((r : ℂ) * Complex.exp (t * Complex.I)) =
      planePart p := by
    have e := plane_opening c hr ht
    rw [show 2 * π * (c : ℝ) / 3 + 2 * t / 3 = θ by simp only [t]; ring,
      ← show planePoint p = polar r θ from he] at e
    exact Complex.ext (by simpa [plane, planePoint] using congrArg (fun v => v.ofLp 0) e)
      (by simpa [plane, planePoint] using congrArg (fun v => v.ofLp 1) e)
  let p' := twist (SectorOpening.closing (middle c)) (SectorOpening.norm_closing _) p
  have hp' : planePart p' = (r : ℂ) * Complex.exp (t * Complex.I) := by
    rw [planePart_twist, ← hw, SectorOpening.closing_opening]
  have h4 : 0 ≤ (p' : EuclideanSpace ℝ (Fin 5)) 4 := by
    change 0 ≤ (planePart p').im
    rw [hp']
    simpa [Complex.exp_ofReal_mul_I_im] using
      mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)
  refine ⟨capInv p', ?_, ?_⟩
  · rw [← (cap_four_nonneg_iff _).1, cap_capInv (by linarith)]
    exact h4
  · rw [ballMap, cap_capInv (by linarith)]
    exact twist_twist _ _ (by rw [← hw, SectorOpening.closing_opening])

theorem image_ballMap (c : Fin 3) : ballMap c '' closedBall 0 1 = piece c := by
  ext p
  simp only [mem_image, mem_closedBall_zero_iff]
  exact ⟨fun ⟨_, hq, h⟩ => h ▸ ballMap_mem hq, exists_ballMap_eq⟩

theorem neg_I_mul_mem_slitPlane {w : ℂ} (h : 0 ≤ w.im) (h0 : w ≠ 0) :
    -Complex.I * w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im]
  rcases h.eq_or_lt with h | h
  · refine Or.inr ?_
    simpa using fun hre : w.re = 0 => h0 (Complex.ext hre h.symm)
  · exact Or.inl (by simpa using h)

theorem planePart_ne_zero {q : EuclideanSpace ℝ (Fin 4)}
    (hq : q ∉ halfTube '' (univ ×ˢ {0})) : planePart (cap q) ≠ 0 := by
  intro h
  have hn := norm_eq_one (cap q)
  have h3 : (cap q : EuclideanSpace ℝ (Fin 5)) 3 = 0 := congrArg Complex.re h
  have h4 : (cap q : EuclideanSpace ℝ (Fin 5)) 4 = 0 := congrArg Complex.im h
  rw [h3, h4] at hn
  have hT : cap q ∈ tubeTarget := by
    rw [tubeTarget, mem_ofPred_eq]
    linarith
  refine hq ⟨tubeInv (cap q), ⟨mem_univ _, ?_⟩, ?_⟩
  · rw [mem_singleton_iff]
    change _ • plane (planePart (cap q)) = 0
    rw [h]
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [plane]
  · rw [halfTube, tube_tubeInv hT, capInv_cap]

theorem isLocalDiffeomorphOn_ballMap (c : Fin 3) :
    IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ (ballMap c)
      (closedBall 0 1 \ halfTube '' (univ ×ˢ {0})) := by
  rintro ⟨q, hq, hq'⟩
  have h : 0 ≤ (planePart (cap q)).im :=
    (cap_four_nonneg_iff q).1.2 (mem_closedBall_zero_iff.1 hq)
  exact IsLocalDiffeomorphAt.comp (𝓡 4) S4 ⟨capDiffeo, mem_univ _, fun _ _ => rfl⟩
    ⟨twistDiffeo c, neg_I_mul_mem_slitPlane h (planePart_ne_zero hq'), fun _ _ => rfl⟩

theorem planePoint_tube (q : S2 × EuclideanSpace ℝ (Fin 2)) :
    planePoint (tube q) = (√(1 + q.2 0 ^ 2 + q.2 1 ^ 2))⁻¹ • q.2 := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [planePoint, plane, planePart, tube, tubeVal]

theorem smul_mem_sector {t : ℝ} (ht : 0 < t) (c : Fin 3) (w : EuclideanSpace ℝ (Fin 2)) :
    t • w ∈ sector c ↔ w ∈ sector c := by
  have e : ∀ d, side d (t • w) = t * side d w := fun d => by simp [side]; ring
  rw [mem_sector_iff, mem_sector_iff, e, e]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> nlinarith

theorem ballMap_halfTube (c : Fin 3) (x : S2) {r θ : ℝ} (hr : 0 ≤ r) (h0 : 0 ≤ θ) (h1 : θ ≤ π) :
    ballMap c (halfTube (x, polar r θ)) =
      tube (x, polar r (2 * π * (c : ℝ) / 3 + 2 * θ / 3)) := by
  have hn : ∀ α, polar r α 0 ^ 2 + polar r α 1 ^ 2 = r ^ 2 := fun α => by
    simp [polar]
    nlinarith [Real.sin_sq_add_cos_sq α]
  have hp : planePart (tube (x, polar r θ)) =
      (((√(1 + r ^ 2))⁻¹ * r : ℝ) : ℂ) * Complex.exp (θ * Complex.I) := by
    rw [planePart_tube, add_assoc, hn]
    refine Complex.ext ?_ ?_ <;>
      simp [polar, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> ring
  have ho : SectorOpening.opening (middle c) (planePart (tube (x, polar r θ))) =
      (((√(1 + r ^ 2))⁻¹ * r : ℝ) : ℂ) *
        Complex.exp (((2 * π * (c : ℝ) / 3 + 2 * θ / 3 : ℝ) : ℂ) * Complex.I) := by
    rw [hp, SectorOpening.opening_polar _ (by positivity) ⟨h0, h1⟩]
    congr 4
    simp only [middle, startAngle]
    ring
  have ht : ∀ α, tubeVal (x, polar r α) = (√(1 + r ^ 2))⁻¹ •
      !₂[(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1,
        (x : EuclideanSpace ℝ (Fin 3)) 2, r * Real.cos α, r * Real.sin α] := fun α => by
    simp only [tubeVal]
    rw [add_assoc, hn]
    rfl
  generalize 2 * π * (c : ℝ) / 3 + 2 * θ / 3 = β at ho ⊢
  rw [ballMap, cap_halfTube]
  refine Subtype.ext ?_
  change twistVal _ (tube (x, polar r θ)) = tubeVal _
  rw [twistVal, ho, ht]
  change !₂[tubeVal _ 0, tubeVal _ 1, tubeVal _ 2, _, _] = _
  rw [ht]
  refine PiLp.ext fun i => ?_
  fin_cases i <;>
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, mul_assoc]

theorem planePoint_eq_zero_iff (p : S4) :
    planePoint p = 0 ↔ ∃ x, tube (x, 0) = p := by
  constructor
  · intro h
    have h3 : (p : EuclideanSpace ℝ (Fin 5)) 3 = 0 := by
      simpa [planePoint, plane, planePart] using congrArg (fun v => v.ofLp 0) h
    have h4 : (p : EuclideanSpace ℝ (Fin 5)) 4 = 0 := by
      simpa [planePoint, plane, planePart] using congrArg (fun v => v.ofLp 1) h
    have hn := norm_eq_one p
    rw [h3, h4] at hn
    have hT : p ∈ tubeTarget := by
      rw [tubeTarget, mem_ofPred_eq]
      linarith
    have e : (tubeInv p).2 = 0 := by
      change _ • planePoint p = 0
      rw [h, smul_zero]
    refine ⟨(tubeInv p).1, ?_⟩
    rw [← e]
    exact tube_tubeInv hT
  · rintro ⟨x, rfl⟩
    simp [planePoint_tube]

/-- Keep the first three coordinates and replace the plane by the norm. -/
def toHemisphere (p : S4) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[(p : EuclideanSpace ℝ (Fin 5)) 0, (p : EuclideanSpace ℝ (Fin 5)) 1,
      (p : EuclideanSpace ℝ (Fin 5)) 2, ‖planePoint p‖], by
    have h := norm_eq_one p
    have e : ‖planePoint p‖ ^ 2 = (p : EuclideanSpace ℝ (Fin 5)) 3 ^ 2 +
        (p : EuclideanSpace ℝ (Fin 5)) 4 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [planePoint, plane, planePart]
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp
    linarith⟩

/-- Put the last coordinate on the ray of angle `α`. -/
def ofHemisphere (α : ℝ) (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : S4 :=
  ⟨!₂[(y : EuclideanSpace ℝ (Fin 4)) 0, (y : EuclideanSpace ℝ (Fin 4)) 1,
      (y : EuclideanSpace ℝ (Fin 4)) 2, (y : EuclideanSpace ℝ (Fin 4)) 3 * Real.cos α,
      (y : EuclideanSpace ℝ (Fin 4)) 3 * Real.sin α], by
    have h : ‖(y : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by simp
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at h
    simp at h
    apply mk_mem_sphere
    simp
    linear_combination h + ((y : EuclideanSpace ℝ (Fin 4)) 3) ^ 2 * Real.sin_sq_add_cos_sq α⟩

theorem norm_polar {r : ℝ} (hr : 0 ≤ r) (α : ℝ) : ‖polar r α‖ = r := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hr, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [polar, mul_pow, sq_abs]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq α

theorem planePoint_ofHemisphere (α : ℝ) (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    planePoint (ofHemisphere α y) = polar ((y : EuclideanSpace ℝ (Fin 4)) 3) α := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [planePoint, plane, planePart, ofHemisphere, polar]

theorem exists_homeomorph_piece_inter (c : Fin 3) :
    ∃ h : ↥(piece (c + 2) ∩ piece c) ≃ₜ Manifold3.handlebody 0,
      ∀ x : ↥(piece (c + 2) ∩ piece c), (x : S4) ∈ piece (c + 1) ↔
        (h x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody 0) := by
  let v : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 3 1
  obtain ⟨e, he⟩ := Manifold3.exists_homeomorph_upperHemisphere_handlebody_zero
    (E := EuclideanSpace ℝ (Fin 4)) (by simp) v (by simp [v])
  have hv : ∀ y : EuclideanSpace ℝ (Fin 4), ⟪y, v⟫ = y 3 := fun y => by
    simp [v, EuclideanSpace.inner_single_right]
  have hmem : ∀ p : S4, p ∈ piece (c + 2) ∩ piece c →
      planePoint p = polar ‖planePoint p‖ (startAngle c) := fun p hp => by
    obtain ⟨r, hr, hw⟩ := (mem_ray_iff c _).1 hp
    conv_lhs => rw [hw]
    rw [hw, norm_polar hr]
  let H : ↥(piece (c + 2) ∩ piece c) ≃ₜ
      {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ ⟪(y : EuclideanSpace ℝ (Fin 4)), v⟫} :=
    { toFun := fun p => ⟨toHemisphere p, by
        rw [mem_ofPred_eq, hv]; simp [toHemisphere]⟩
      invFun := fun y => ⟨ofHemisphere (startAngle c) y.1, by
        have hy := y.2
        rw [mem_ofPred_eq, hv] at hy
        exact (mem_ray_iff c _).2 ⟨_, hy, planePoint_ofHemisphere _ _⟩⟩
      left_inv := fun p => by
        refine Subtype.ext (Subtype.ext (PiLp.ext fun i => ?_))
        have h := hmem p p.2
        have h3 : ((p : S4) : EuclideanSpace ℝ (Fin 5)) 3 =
            ‖planePoint (p : S4)‖ * Real.cos (startAngle c) := by
          simpa [planePoint, plane, planePart, polar] using congrArg (fun v => v.ofLp 0) h
        have h4 : ((p : S4) : EuclideanSpace ℝ (Fin 5)) 4 =
            ‖planePoint (p : S4)‖ * Real.sin (startAngle c) := by
          simpa [planePoint, plane, planePart, polar] using congrArg (fun v => v.ofLp 1) h
        fin_cases i <;> simp [ofHemisphere, toHemisphere, h3, h4]
      right_inv := fun y => by
        refine Subtype.ext (Subtype.ext (PiLp.ext fun i => ?_))
        have hy := y.2
        rw [mem_ofPred_eq, hv] at hy
        have hn : ‖planePoint (ofHemisphere (startAngle c) y.1)‖ =
            (y.1 : EuclideanSpace ℝ (Fin 4)) 3 := by
          rw [planePoint_ofHemisphere, norm_polar hy]
        fin_cases i <;> simp [toHemisphere, hn] <;> simp [ofHemisphere]
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        have : Continuous planePoint := by unfold planePoint plane planePart; fun_prop
        fun_prop
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        fun_prop }
  refine ⟨H.trans e, fun p => ?_⟩
  rw [Homeomorph.trans_apply, ← he, mem_ofPred_eq, hv]
  change planePoint (p : S4) ∈ sector (c + 1) ↔ ‖planePoint (p : S4)‖ ≤ 0
  rw [norm_le_zero_iff, ← mem_sector_inter_iff]
  have h := p.2
  simp only [piece, mem_inter_iff, mem_preimage] at h
  fin_cases c
  · exact ⟨fun h1 => ⟨h.2, h1, h.1⟩, fun h1 => h1.2.1⟩
  · exact ⟨fun h1 => ⟨h.1, h.2, h1⟩, fun h1 => h1.2.2⟩
  · exact ⟨fun h1 => ⟨h1, h.1, h.2⟩, fun h1 => h1.1⟩

/-- The 4-sphere, oriented so that the tube preserves orientation, has the genus zero diagram. -/
theorem of_preserves {o : Manifold.Orientation (𝓡 4) S4}
    (ho : ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)).Preserves o
      tube) :
    IsDiagramOf SphereDiagram.diagram { carrier := S4, orientation := o } := by
  refine ⟨tube, piece, isOpenEmbedding_tube, isLocalDiffeomorph_tube, ho, ?_, fun c => ?_, ?_,
    fun c => ⟨⟨ballMap c, halfTube, ?_, (injective_ballMap c).injOn, ?_, ?_,
      fun q => isLocalDiffeomorph_halfTube _, injective_halfTube.injOn, fun x w hw => ?_,
      fun x r θ hr _ h0 h1 => ballMap_halfTube c x hr h0 h1⟩,
    exists_homeomorph_piece_inter c, fun i => i.elim0⟩⟩
  · exact eq_univ_of_forall fun p => mem_iUnion.2 (exists_mem_sector (planePoint p))
  · ext ⟨x, w⟩
    change planePoint (tube ((x : S2), w)) ∈ sector c ↔
      ((x : S2), w) ∈ (univ : Set S2) ×ˢ sector c
    rw [planePoint_tube]
    exact (smul_mem_sector (inv_pos.2 (sqrt_pos' w)) c w).trans
      ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩
  · ext p
    change (planePoint p ∈ sector 0 ∧ planePoint p ∈ sector 1) ∧ planePoint p ∈ sector 2 ↔
      ∃ q : S2 × EuclideanSpace ℝ (Fin 2), q ∈ univ ×ˢ {0} ∧ tube q = p
    rw [and_assoc, mem_sector_inter_iff, planePoint_eq_zero_iff]
    exact ⟨fun ⟨x, h⟩ => ⟨(x, 0), ⟨mem_univ _, rfl⟩, h⟩,
      fun ⟨⟨x, w⟩, ⟨_, e⟩, h⟩ => ⟨x, by rw [mem_singleton_iff] at e; subst e; exact h⟩⟩
  · intro q hq
    rw [show SphereDiagram.diagram.k c = 0 from rfl, TorusDiagram.model_zero,
      mem_closedBall_zero_iff] at hq
    exact (ContinuousAt.comp (g := twist (SectorOpening.opening (middle c))
      (SectorOpening.norm_opening _)) (f := cap) (x := q)
      (continuousAt_twist _ (SectorOpening.continuousAt_opening _
        (show 0 ≤ (planePart (cap q)).im from (cap_four_nonneg_iff q).1.2 hq)))
      contMDiff_cap.continuous.continuousAt).continuousWithinAt
  · rw [show SphereDiagram.diagram.k c = 0 from rfl, TorusDiagram.model_zero]
    exact image_ballMap c
  · rw [show SphereDiagram.diagram.k c = 0 from rfl, TorusDiagram.model_zero]
    exact isLocalDiffeomorphOn_ballMap c
  · obtain ⟨-, hw⟩ := hw
    change halfTube ((x : S2), w) ∈ model 0 ∧
      (halfTube ((x : S2), w) ∈ frontier (model 0) ↔ w 1 = 0)
    rw [TorusDiagram.frontier_model_zero, TorusDiagram.model_zero, mem_closedBall_zero_iff, mem_sphere_zero_iff_norm,
      ← (cap_four_nonneg_iff _).1, ← (cap_four_nonneg_iff _).2, cap_halfTube]
    have hs := inv_pos.2 (sqrt_pos' w)
    have e : (tube (x, w) : EuclideanSpace ℝ (Fin 5)) 4 = (√(1 + w 0 ^ 2 + w 1 ^ 2))⁻¹ * w 1 := by
      simp [tube, tubeVal]
    rw [e]
    exact ⟨mul_nonneg hs.le hw, by simp [hs.ne']⟩

/-- The genus zero diagram is a diagram of the 4-sphere with one of its orientations. -/
theorem exists_isDiagramOf :
    ∃ o : Manifold.Orientation (𝓡 4) S4,
      IsDiagramOf SphereDiagram.diagram { carrier := S4, orientation := o } := by
  have hS2 : IsPreconnected (univ : Set (S2 × EuclideanSpace ℝ (Fin 2))) := by
    have h : PreconnectedSpace S2 := Subtype.preconnectedSpace
      (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one).isPreconnected
    exact isPreconnected_univ
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg (n := ∞)
    ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2))
    (Manifold.sphereOrientation 4) (f := tube) (by simp) hS2
    (fun q _ => isLocalDiffeomorph_tube q) with h | h
  · exact ⟨Manifold.sphereOrientation 4, of_preserves fun q => h q (mem_univ q)⟩
  · exact ⟨-Manifold.sphereOrientation 4, of_preserves fun q => h q (mem_univ q)⟩

end Trisection.SphereTrisection

end
