/-
A side of the band of a core, glued from a closed solid torus.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.TubeOfFibred
import Canon.Lemmas.Manifold3.SeifertIsotopy.CoreBand.Band
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.BandSide

/-!
# A side of the band of a core

With `y = ξ / (4 σ) - 1` for the coordinate `ξ` at the cusp of the band the loop is `|y| = 1` and
the other two cusps are at `y = 0` and `y = ∞`. So a side of the band lies over `v = y` or `v = 1 / y`
in the open disc. It is the image of the solid torus: a point `(u, w)` goes over
`v = conj w ^ β u ^ (-b)` for the multiplicity `β` of its cusp, with the fibre coordinate of the
linear rule less `α i / β i` of the angle of `1 + v`; the latter makes the map continuous where the
boundary meets the core of the band.

## Main definitions

* `Manifold3.SeifertBlocks.IsOppositeCusp`: the cusp of a side, in the coordinate `v`.
* `Manifold3.SeifertBlocks.sideFun`, `Manifold3.SeifertBlocks.sideLift`: the map and the lift of
  the band to the boundary.

## Main results

* `Manifold3.SeifertBlocks.continuous_sideFun`
* `Manifold3.SeifertBlocks.isStripSide_coreBand`
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Real
open Jordan (dir)

noncomputable section

namespace Manifold3.SeifertBlocks

open Port SeifertIsotopy

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) {i j : Fin 3} {ε : ℤ} {κ : ℂ → ℂ}

/-- The coordinate at the cusp of the band of the point `v` of a side. -/
def sideCoord (i : Fin 3) (ε : ℤ) (v : ℂ) : ℂ :=
  4 * otherSign i * (1 + v ^ ε)

/-- The cusp `j` is at `v = 0` on the side `ε` of the band of `i`. -/
structure IsOppositeCusp (i j : Fin 3) (ε : ℤ) (κ : ℂ → ℂ) : Prop where
  sign : ε = 1 ∨ ε = -1
  ne : j ≠ i
  continuousOn : ContinuousOn κ (ball 0 1)
  ne_zero : ∀ v ∈ ball (0 : ℂ) 1, κ v ≠ 0
  cusp_eq : ∀ v ∈ ball (0 : ℂ) 1, v ≠ 0 → cusp j (v * κ v) = cusp i (sideCoord i ε v)

/-- The point over which a point of the solid torus lies. -/
def sideBase (β b : Fin 3 → ℤ) (j : Fin 3) (x : SolidTorus) : ℂ :=
  (starRingEnd ℂ) (x.2 : ℂ) ^ coreIndex β j * ((x.1 ^ (-b j) : Circle) : ℂ)

/-- The fibre coordinate of the linear rule. -/
def sideFibre (α a : Fin 3 → ℤ) (j : Fin 3) (x : SolidTorus) : Circle :=
  dir (x.2 : ℂ) ^ α j * x.1 ^ a j

/-- The correction of the fibre coordinate. -/
def sideTwist (α β : Fin 3 → ℤ) (i : Fin 3) (v : ℂ) : ℝ :=
  -((α i : ℝ) / β i * Complex.arg (1 + v))

open Classical in
/-- **The map of the closed solid torus onto a side and the band.** -/
def sideFun (i j : Fin 3) (ε : ℤ) (κ₀ : ℂ) (x : SolidTorus) : M :=
  if (x.2 : ℂ) = 0 then B.openTorus j (0, x.1 * dir κ₀ ^ (-α j))
  else if sideBase β b j x = -1 then
    B.openTorus i (0, sideFibre α a j x ^ (-β i) * dir (otherSign i * ε) ^ (-α i))
  else B.circleChart (sideFibre α a j x * Circle.exp (sideTwist α β i (sideBase β b j x)))
    (cusp i (sideCoord i ε (sideBase β b j x)))

theorem norm_x_le (x : SolidTorus) : ‖(x.2 : ℂ)‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 x.2.2

theorem norm_sideBase (x : SolidTorus) : ‖sideBase β b j x‖ = ‖(x.2 : ℂ)‖ ^ coreIndex β j := by
  rw [sideBase, norm_mul, norm_pow, Complex.norm_conj, Circle.norm_coe, mul_one]

theorem continuous_sideBase : Continuous (sideBase β b j) :=
  ((Complex.continuous_conj.comp (continuous_subtype_val.comp continuous_snd)).pow _).mul
    (continuous_subtype_val.comp ((continuous_zpow (G := Circle) _).comp continuous_fst))

theorem continuousAt_sideFibre {x : SolidTorus} (hx : (x.2 : ℂ) ≠ 0) :
    ContinuousAt (sideFibre α a j) x :=
  (((Jordan.continuousOn_dir.continuousAt (isOpen_compl_singleton.mem_nhds hx)).comp
    (f := fun y : SolidTorus => (y.2 : ℂ))
    (continuous_subtype_val.comp continuous_snd).continuousAt).zpow _).mul
    (continuousAt_fst.zpow _)

theorem re_one_add_pos {v : ℂ} (hv : ‖v‖ ≤ 1) (hv' : v ≠ -1) : 0 < (1 + v).re := by
  by_contra! hle
  rw [Complex.add_re, Complex.one_re] at hle
  have hre := (abs_le.1 ((Complex.abs_re_le_norm v).trans hv)).1
  have hre' : v.re = -1 := by linarith
  have hsq : v.re * v.re + v.im * v.im ≤ 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]
    exact (sq_le_one_iff₀ (norm_nonneg v)).2 hv
  rw [hre'] at hsq
  exact hv' (Complex.ext (by simpa using hre')
    (by simpa using mul_self_eq_zero.1 (le_antisymm (by linarith) (mul_self_nonneg v.im))))

theorem continuousAt_sideTwist {v : ℂ} (hv : ‖v‖ ≤ 1) (hv' : v ≠ -1) :
    ContinuousAt (sideTwist α β i) v :=
  (continuousAt_const.mul ((Complex.continuousAt_arg (Or.inl (re_one_add_pos hv hv'))).comp
    (f := fun y : ℂ => 1 + y) (continuousAt_const.add continuousAt_id))).neg

/-- A product of powers of circle elements is read by exponents. -/
theorem zpow_rule {α β a b : ℤ} (hd : α * b - β * a = 1) (D u F K : Circle) :
    (D ^ α * u ^ a * F) ^ b * (D ^ (-β) * u ^ (-b) * K) ^ a = D * (F ^ b * K ^ a) ∧
      (D ^ α * u ^ a * F) ^ (-β) * (D ^ (-β) * u ^ (-b) * K) ^ (-α) =
        u * (F ^ (-β) * K ^ (-α)) := by
  obtain ⟨p, rfl⟩ := Circle.exp_surjective D
  obtain ⟨q, rfl⟩ := Circle.exp_surjective u
  obtain ⟨r, rfl⟩ := Circle.exp_surjective F
  obtain ⟨s, rfl⟩ := Circle.exp_surjective K
  have hd' : (α : ℝ) * b - β * a = 1 := by exact_mod_cast hd
  simp only [← Circle.exp_intCast_mul, ← Circle.exp_add]
  constructor <;> congr 1 <;> push_cast
  · linear_combination p * hd'
  · linear_combination q * hd'

theorem dir_mul_of_ne {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) : dir (x * y) = dir x * dir y :=
  Circle.ext (by rw [Jordan.coe_dir (mul_ne_zero hx hy), Circle.coe_mul, Jordan.coe_dir hx,
    Jordan.coe_dir hy, norm_mul, Complex.ofReal_mul, div_mul_div_comm])

theorem dir_coe (z : Circle) : dir (z : ℂ) = z := by
  simpa using Jordan.dir_ofReal_mul one_pos z

variable (hβ : ∀ i, 0 < β i)

include hβ in
theorem dir_sideBase {x : SolidTorus} (hx : (x.2 : ℂ) ≠ 0) :
    dir (sideBase β b j x) = dir (x.2 : ℂ) ^ (-β j) * x.1 ^ (-b j) := by
  have hc : starRingEnd ℂ (x.2 : ℂ) = (‖(x.2 : ℂ)‖ : ℂ) * ((dir (x.2 : ℂ))⁻¹ : Circle) := by
    conv_lhs => rw [← Jordan.norm_mul_dir hx]
    rw [map_mul, Complex.conj_ofReal, Circle.coe_inv_eq_conj]
  rw [sideBase, hc, mul_pow, mul_assoc, ← Circle.coe_pow, ← Circle.coe_mul, ← Complex.ofReal_pow,
    Jordan.dir_ofReal_mul (pow_pos (norm_pos_iff.2 hx) _), inv_pow, ← zpow_natCast, coreIndex,
    Int.natAbs_of_nonneg (hβ j).le]
  simp only [zpow_neg]

include hβ in
theorem sideBase_eq_zero_iff {x : SolidTorus} : sideBase β b j x = 0 ↔ (x.2 : ℂ) = 0 := by
  rw [← norm_eq_zero, norm_sideBase, pow_eq_zero_iff (coreIndex_ne_zero hβ), norm_eq_zero]

variable (h : IsOppositeCusp i j ε κ)
include h

theorem sideCoord_ne_zero {v : ℂ} (hv : v ≠ -1) : sideCoord i ε v ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero (by norm_num) (norm_ne_zero_iff.1 (by simp [norm_otherSign]))) ?_
  intro h0
  have h1 : v ^ ε = -1 := eq_neg_of_add_eq_zero_right h0
  rcases h.sign with rfl | rfl
  · exact hv (by simpa using h1)
  · rw [zpow_neg_one, inv_eq_iff_eq_inv] at h1
    exact hv (h1.trans (by norm_num))

theorem cusp_sideCoord_mem {v : ℂ} (h0 : v ≠ 0) (hv : v ≠ -1) :
    cusp i (sideCoord i ε v) ∈ ({0, 1}ᶜ : Set ℂ) :=
  cusp_mem_of_ne (sideCoord_ne_zero h hv) fun he => by
    have hs : (4 : ℂ) * otherSign i ≠ 0 :=
      mul_ne_zero (by norm_num) (norm_ne_zero_iff.1 (by simp [norm_otherSign]))
    have : (4 : ℂ) * otherSign i * v ^ ε = 0 := by rw [sideCoord] at he; linear_combination he
    exact zpow_ne_zero ε h0 ((mul_eq_zero.1 this).resolve_left hs)

/-- The factor `1 + v ^ ε` near `v = -1`. -/
theorem one_add_zpow {v : ℂ} (h0 : v ≠ 0) :
    1 + v ^ ε = (if ε = 1 then 1 else v⁻¹) * (1 + v) := by
  rcases h.sign with rfl | rfl
  · simp
  · rw [if_neg (show ¬(-1 : ℤ) = 1 by norm_num), zpow_neg_one, mul_add, mul_one,
      inv_mul_cancel₀ h0, add_comm]

include hβ in
/-- **Near the core of the side the map is read in its solid torus.** -/
theorem sideFun_eq_openTorus_core {x : SolidTorus} (hv : sideBase β b j x ∈ ball (0 : ℂ) 1)
    (hsmall : ‖sideBase β b j x * κ (sideBase β b j x)‖ ≤ 1) :
    B.sideFun i j ε (κ 0) x = B.openTorus j
      (((‖κ (sideBase β b j x)‖ ^ (β j : ℝ)⁻¹ : ℝ) : ℂ) * (x.2 : ℂ) *
        ((Circle.exp (sideTwist α β i (sideBase β b j x)) ^ b j *
          dir (κ (sideBase β b j x)) ^ a j : Circle) : ℂ),
        x.1 * (Circle.exp (sideTwist α β i (sideBase β b j x)) ^ (-β j) *
          dir (κ (sideBase β b j x)) ^ (-α j))) := by
  set v := sideBase β b j x
  by_cases hw : (x.2 : ℂ) = 0
  · have hv0 : v = 0 := (sideBase_eq_zero_iff hβ).2 hw
    rw [sideFun, if_pos hw, hw, hv0, sideTwist, add_zero, Complex.arg_one]
    simp
  have hv0 : v ≠ 0 := mt (sideBase_eq_zero_iff hβ).1 hw
  have hvn : v ≠ -1 := fun he => by rw [he] at hv; simp at hv
  rw [sideFun, if_neg hw, if_neg hvn, ← h.cusp_eq v hv hv0,
    B.circleChart_cusp hβ j _ (mul_ne_zero hv0 (h.ne_zero v hv)) hsmall,
    dir_mul_of_ne hv0 (h.ne_zero v hv), dir_sideBase hβ hw, sideFibre]
  obtain ⟨h1, h2⟩ := zpow_rule (B.det j) (dir (x.2 : ℂ)) x.1
    (Circle.exp (sideTwist α β i v)) (dir (κ v))
  rw [h1, h2, Circle.coe_mul (dir (x.2 : ℂ))]
  congr 2
  rw [norm_mul, norm_sideBase, Real.mul_rpow (by positivity) (norm_nonneg _),
    ← cast_coreIndex hβ, Real.pow_rpow_inv_natCast (norm_nonneg _) (coreIndex_ne_zero hβ)]
  push_cast
  conv_rhs => rw [← Jordan.norm_mul_dir hw]
  ring

include hβ in
/-- **Near the core of the band the map is read in its solid torus.** -/
theorem sideFun_eq_openTorus_edge {x : SolidTorus} (hw : (x.2 : ℂ) ≠ 0)
    (hsmall : ‖sideCoord i ε (sideBase β b j x)‖ ≤ 1) :
    ∃ W : ℂ, ‖W‖ = ‖sideCoord i ε (sideBase β b j x)‖ ^ (β i : ℝ)⁻¹ ∧
      B.sideFun i j ε (κ 0) x = B.openTorus i (W, sideFibre α a j x ^ (-β i) *
        dir (otherSign i * if ε = 1 then 1 else (sideBase β b j x)⁻¹) ^ (-α i)) := by
  set v := sideBase β b j x
  have hk : (β i : ℝ) ≠ 0 := by exact_mod_cast (hβ i).ne'
  by_cases hv : v = -1
  · refine ⟨0, ?_, ?_⟩
    · rw [norm_zero, sideCoord, hv]
      rcases h.sign with rfl | rfl <;> simp [Real.zero_rpow (inv_ne_zero hk)]
    · rw [sideFun, if_neg hw, if_pos hv, hv]
      congr 4
      rcases h.sign with rfl | rfl <;> simp
  have hv0 : v ≠ 0 := mt (sideBase_eq_zero_iff hβ).1 hw
  set G : ℂ := if ε = 1 then 1 else v⁻¹
  have hG : G ≠ 0 := by simp only [G]; split_ifs <;> simp [hv0]
  have hσ : otherSign i ≠ 0 := norm_ne_zero_iff.1 (by simp [norm_otherSign])
  have h1v : 1 + v ≠ 0 := fun he => hv (eq_neg_of_add_eq_zero_right he)
  have hξ : sideCoord i ε v = ((4 : ℝ) : ℂ) * (otherSign i * G * (1 + v)) := by
    rw [sideCoord, one_add_zpow h hv0]
    push_cast
    ring
  have hdir : dir (sideCoord i ε v) = dir (otherSign i * G) * Circle.exp (Complex.arg (1 + v)) := by
    rw [hξ, dir_mul_of_ne (Complex.ofReal_ne_zero.2 (by norm_num))
      (mul_ne_zero (mul_ne_zero hσ hG) h1v),
      show dir ((4 : ℝ) : ℂ) = 1 by simpa using Jordan.dir_ofReal_mul (r := 4) (by norm_num) 1,
      one_mul, dir_mul_of_ne (mul_ne_zero hσ hG) h1v]
    congr 1
    nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I (1 + v)]
    rw [← Circle.coe_exp, Jordan.dir_ofReal_mul (norm_pos_iff.2 h1v)]
  refine ⟨((‖sideCoord i ε v‖ ^ (β i : ℝ)⁻¹ : ℝ) : ℂ) *
    (((sideFibre α a j x * Circle.exp (sideTwist α β i v)) ^ b i *
      dir (sideCoord i ε v) ^ a i : Circle) : ℂ), ?_, ?_⟩
  rotate_left
  · rw [sideFun, if_neg hw, if_neg hv,
      B.circleChart_cusp hβ i _ (sideCoord_ne_zero h hv) hsmall]
    congr 2
    rw [hdir, mul_zpow, mul_zpow]
    have hcancel : Circle.exp (sideTwist α β i v) ^ (-β i) *
        Circle.exp (Complex.arg (1 + v)) ^ (-α i) = 1 := by
      rw [← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, ← Circle.exp_add, sideTwist,
        ← Circle.exp_zero]
      congr 1
      push_cast
      field_simp
      ring
    calc sideFibre α a j x ^ (-β i) * Circle.exp (sideTwist α β i v) ^ (-β i) *
          (dir (otherSign i * G) ^ (-α i) * Circle.exp (Complex.arg (1 + v)) ^ (-α i))
        = sideFibre α a j x ^ (-β i) * dir (otherSign i * G) ^ (-α i) *
            (Circle.exp (sideTwist α β i v) ^ (-β i) *
              Circle.exp (Complex.arg (1 + v)) ^ (-α i)) := by
          simp only [mul_assoc, mul_left_comm]
      _ = _ := by rw [hcancel, mul_one]
  · rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

include hβ in
/-- **The map of the closed solid torus is continuous.** -/
theorem continuous_sideFun : Continuous (B.sideFun i j ε (κ 0)) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  have hwc : Continuous fun y : SolidTorus => (y.2 : ℂ) :=
    continuous_subtype_val.comp continuous_snd
  have hvc := continuous_sideBase (β := β) (b := b) (j := j)
  by_cases hw : (x₀.2 : ℂ) = 0
  · have hv0 : sideBase β b j x₀ = 0 := (sideBase_eq_zero_iff hβ).2 hw
    have hmem : sideBase β b j x₀ ∈ ball (0 : ℂ) 1 := by simp [hv0]
    have hκ : ContinuousAt (fun y => κ (sideBase β b j y)) x₀ :=
      (h.continuousOn.continuousAt (isOpen_ball.mem_nhds hmem)).comp
        (f := sideBase β b j) hvc.continuousAt
    have hF : ContinuousAt (fun y => Circle.exp (sideTwist α β i (sideBase β b j y))) x₀ :=
      Circle.exp.continuous.continuousAt.comp ((continuousAt_sideTwist (by simp [hv0])
        (by simp [hv0])).comp (f := sideBase β b j) hvc.continuousAt)
    have hK : ContinuousAt (fun y => dir (κ (sideBase β b j y))) x₀ :=
      (Jordan.continuousOn_dir.continuousAt
        (isOpen_compl_singleton.mem_nhds (h.ne_zero _ hmem))).comp
        (f := fun y => κ (sideBase β b j y)) hκ
    refine ContinuousAt.congr_of_eventuallyEq (f := fun y : SolidTorus => B.openTorus j
      (((‖κ (sideBase β b j y)‖ ^ (β j : ℝ)⁻¹ : ℝ) : ℂ) * (y.2 : ℂ) *
        ((Circle.exp (sideTwist α β i (sideBase β b j y)) ^ b j *
          dir (κ (sideBase β b j y)) ^ a j : Circle) : ℂ),
        y.1 * (Circle.exp (sideTwist α β i (sideBase β b j y)) ^ (-β j) *
          dir (κ (sideBase β b j y)) ^ (-α j)))) ?_ ?_
    rotate_left
    · filter_upwards [hvc.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hmem),
        (hvc.continuousAt.mul hκ).norm.eventually (gt_mem_nhds (show
          ‖sideBase β b j x₀ * κ (sideBase β b j x₀)‖ < 1 by simp [hv0]))] with y hy hy'
      exact B.sideFun_eq_openTorus_core hβ h hy (le_of_lt hy')
    · refine (B.isOpenEmbedding_openTorus j).continuous.continuousAt.comp
        (ContinuousAt.prodMk ?_ ?_)
      · exact ((Complex.continuous_ofReal.continuousAt.comp (hκ.norm.rpow_const (Or.inl
          (norm_ne_zero_iff.2 (h.ne_zero _ hmem))))).mul hwc.continuousAt).mul
          (continuous_subtype_val.continuousAt.comp ((hF.zpow _).mul (hK.zpow _)))
      · exact continuousAt_fst.mul ((hF.zpow _).mul (hK.zpow _))
  by_cases hv : sideBase β b j x₀ = -1
  · set g : SolidTorus → ℂ := fun y => sideCoord i ε (sideBase β b j y)
    have hg : ContinuousAt g x₀ :=
      continuousAt_const.mul (continuousAt_const.add
        (hvc.continuousAt.zpow₀ ε (Or.inl (by simp [hv]))))
    have hg0 : g x₀ = 0 := by
      simp only [g, sideCoord, hv]
      rcases h.sign with rfl | rfl <;> simp
    set S := {y : SolidTorus | (y.2 : ℂ) ≠ 0 ∧ ‖g y‖ ≤ 1}
    have hS : S ∈ 𝓝 x₀ := inter_mem ((isOpen_ne.preimage hwc).mem_nhds hw)
      (hg.norm.eventually (Iic_mem_nhds (show ‖g x₀‖ < 1 by simp [hg0])))
    choose W hWn hW using fun y : S => B.sideFun_eq_openTorus_edge hβ h y.2.1 y.2.2
    classical
    let W' : SolidTorus → ℂ := fun y => if hy : y ∈ S then W ⟨y, hy⟩ else 0
    let G : SolidTorus → Circle := fun y => sideFibre α a j y ^ (-β i) *
      dir (otherSign i * if ε = 1 then 1 else (sideBase β b j y)⁻¹) ^ (-α i)
    have hk : 0 < (β i : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hβ i)
    have hW0 : Tendsto W' (𝓝 x₀) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun y => ‖g y‖ ^ (β i : ℝ)⁻¹) ?_ ?_
      · filter_upwards [hS] with y hy
        simp only [W', dif_pos hy, hWn]
        exact le_rfl
      · have := (hg.norm.rpow_const (p := (β i : ℝ)⁻¹) (Or.inr hk.le)).tendsto
        rwa [hg0, norm_zero, Real.zero_rpow hk.ne'] at this
    have hWx : W' x₀ = 0 := by
      have hx : x₀ ∈ S := mem_of_mem_nhds hS
      simp only [W', dif_pos hx]
      rw [← norm_eq_zero, hWn ⟨x₀, hx⟩]
      show ‖g x₀‖ ^ (β i : ℝ)⁻¹ = 0
      rw [hg0, norm_zero, Real.zero_rpow hk.ne']
    have hGc : ContinuousAt G x₀ := by
      refine ((continuousAt_sideFibre hw).zpow _).mul (ContinuousAt.zpow ?_ _)
      have hne : otherSign i * (if ε = 1 then (1 : ℂ) else (sideBase β b j x₀)⁻¹) ≠ 0 :=
        mul_ne_zero (norm_ne_zero_iff.1 (by simp [norm_otherSign]))
          (by rw [hv]; split_ifs <;> norm_num)
      refine (Jordan.continuousOn_dir.continuousAt (isOpen_compl_singleton.mem_nhds hne)).comp
        (f := fun y => otherSign i * if ε = 1 then (1 : ℂ) else (sideBase β b j y)⁻¹) ?_
      split_ifs
      · exact continuousAt_const
      · exact continuousAt_const.mul (hvc.continuousAt.inv₀ (by simp [hv]))
    refine ContinuousAt.congr_of_eventuallyEq
      ((B.isOpenEmbedding_openTorus i).continuous.continuousAt.comp
        (ContinuousAt.prodMk (show ContinuousAt W' x₀ by rwa [ContinuousAt, hWx]) hGc)) ?_
    filter_upwards [hS] with y hy
    show _ = B.openTorus i (W' y, G y)
    simp only [W', dif_pos hy]
    exact hW ⟨y, hy⟩
  · have hv0 : sideBase β b j x₀ ≠ 0 := mt (sideBase_eq_zero_iff hβ).1 hw
    have hle : ‖sideBase β b j x₀‖ ≤ 1 := by
      rw [norm_sideBase]
      exact pow_le_one₀ (norm_nonneg _) (norm_x_le _)
    refine ContinuousAt.congr_of_eventuallyEq ((B.continuousAt_circleChart hβ
      (p := (sideFibre α a j x₀ * Circle.exp (sideTwist α β i (sideBase β b j x₀)),
        cusp i (sideCoord i ε (sideBase β b j x₀)))) (cusp_sideCoord_mem h hv0 hv)).comp
      (f := fun y => (sideFibre α a j y * Circle.exp (sideTwist α β i (sideBase β b j y)),
        cusp i (sideCoord i ε (sideBase β b j y)))) (ContinuousAt.prodMk ?_ ?_)) ?_
    · exact (continuousAt_sideFibre hw).mul (Circle.exp.continuous.continuousAt.comp
        ((continuousAt_sideTwist hle hv).comp (f := sideBase β b j) hvc.continuousAt))
    · have hs : ContinuousAt (fun y => sideCoord i ε (sideBase β b j y)) x₀ :=
        continuousAt_const.mul (continuousAt_const.add
          (hvc.continuousAt.zpow₀ ε (Or.inl hv0)))
      have h0 := sideCoord_ne_zero h hv
      fin_cases i
      · exact continuousAt_const.mul (hs.inv₀ h0)
      · exact hs.div_const 4
      · exact continuousAt_const.add (hs.div_const 4)
    · filter_upwards [(isOpen_ne.preimage hwc).mem_nhds hw,
        (isOpen_ne.preimage hvc).mem_nhds hv] with y hy hy'
      show B.sideFun i j ε (κ 0) y = B.circleChart _ _
      rw [sideFun, if_neg hy, if_neg hy']

omit h

/-- The points of a side: the core of its cusp and the fibres over the open disc. -/
def sideRegion (i j : Fin 3) (ε : ℤ) : Set M :=
  {p | (∃ u, B.openTorus j (0, u) = p) ∨
    ∃ e v, v ≠ 0 ∧ ‖v‖ < 1 ∧ B.circleChart e (cusp i (sideCoord i ε v)) = p}

/-- Half the angle round the base loop of a point of the strip. -/
def loopHalfAngle (β : Fin 3 → ℤ) (i : Fin 3) (x : ℝ) : ℝ :=
  Real.arcsin (profileSin (coreIndex β i) (stripReparam x))

/-- The fibre coordinate of the linear rule on the boundary, at a point of the strip. -/
def liftFibre (α β : Fin 3 → ℤ) (i : Fin 3) (ε : ℤ) (z : ℝ × ℝ) : ℝ :=
  bandFibre α β i z.2 + (α i : ℝ) / β i * ε * loopHalfAngle β i z.1

theorem continuous_loopHalfAngle : Continuous (loopHalfAngle β i) :=
  Real.continuous_arcsin.comp (continuous_profileSin.comp contDiff_stripReparam.continuous)

theorem continuous_liftFibre : Continuous (liftFibre α β i ε) := by
  have h1 := (continuous_loopHalfAngle (β := β) (i := i)).comp
    (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
  unfold liftFibre bandFibre
  exact ((continuous_const.mul continuous_snd).sub continuous_const).add
    (continuous_const.mul h1)

/-- **The lift of the strip to the boundary of a side.** -/
def sideLift (α β a b : Fin 3 → ℤ) (i j : Fin 3) (ε : ℤ) : C(ℝ × ℝ, Cover) where
  toFun z := ((α j : ℝ) * (-(2 * ε) * loopHalfAngle β i z.1) - β j * liftFibre α β i ε z,
    ⟨Circle.exp ((b j : ℝ) * liftFibre α β i ε z - a j * (-(2 * ε) * loopHalfAngle β i z.1)),
      mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩)
  continuous_toFun := by
    have h1 := (continuous_loopHalfAngle (β := β) (i := i)).comp
      (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
    have h2 := continuous_liftFibre (α := α) (β := β) (i := i) (ε := ε)
    exact ((continuous_const.mul (continuous_const.mul h1)).sub
      (continuous_const.mul h2)).prodMk ((continuous_subtype_val.comp (Circle.exp.continuous.comp
        ((continuous_const.mul h2).sub (continuous_const.mul (continuous_const.mul h1))))).subtype_mk
          _)

include hβ in
theorem loopHalfAngle_spec {x : ℝ} (hx : |x| ≤ 1) :
    Real.cos (loopHalfAngle β i x) = profileCos (coreIndex β i) (stripReparam x) ∧
      Real.sin (loopHalfAngle β i x) = profileSin (coreIndex β i) (stripReparam x) := by
  have hk : |stripReparam x| ≤ 1 := by
    rcases hx.eq_or_lt with h | h
    · rcases (abs_eq zero_le_one).1 h with rfl | rfl
      · rw [stripReparam_one, abs_one]
      · rw [stripReparam_neg_one, abs_neg, abs_one]
    · exact (abs_stripReparam_lt_one h).le
  have hsum := cos_sq_add_sin_sq (coreIndex_ne_zero (i := i) hβ) hk
  have hS : profileSin (coreIndex β i) (stripReparam x) ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> nlinarith
  have hC : 0 ≤ profileCos (coreIndex β i) (stripReparam x) :=
    pow_nonneg (sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 hk)) _
  refine ⟨?_, Real.sin_arcsin hS.1 hS.2⟩
  rw [loopHalfAngle, Real.cos_arcsin, show 1 - profileSin (coreIndex β i) (stripReparam x) ^ 2 =
    profileCos (coreIndex β i) (stripReparam x) ^ 2 by linarith, Real.sqrt_sq hC]

include hβ in
theorem loopHalfAngle_edge {x : ℝ} (hx : x = 1 ∨ x = -1) : loopHalfAngle β i x = x * (π / 2) := by
  have hn := coreIndex_ne_zero (i := i) hβ
  rcases hx with rfl | rfl
  · rw [loopHalfAngle, stripReparam_one, profileSin_one hn, Real.arcsin_one, one_mul]
  · rw [loopHalfAngle, stripReparam_neg_one, profileSin_neg_one hn, Real.arcsin_neg_one,
      neg_one_mul]

include hβ in
theorem abs_loopHalfAngle_lt {x : ℝ} (hx : |x| < 1) : |loopHalfAngle β i x| < π / 2 := by
  refine abs_lt.2 ⟨(Real.neg_pi_div_two_le_arcsin _).lt_of_ne fun h => ?_,
    (Real.arcsin_le_pi_div_two _).lt_of_ne fun h => ?_⟩ <;>
  · have h1 := (loopHalfAngle_spec (i := i) hβ hx.le).1
    rw [loopHalfAngle] at h1
    have hC := profileCos_pos (n := coreIndex β i) (abs_stripReparam_lt_one hx)
    first
      | (rw [h] at h1; simp at h1; linarith)
      | (rw [← h] at h1; simp at h1; linarith)

include B hβ in
/-- The point over which a point of the lift lies. -/
theorem sideBase_sideLift (z : ℝ × ℝ) :
    sideBase β b j (SeifertIsotopy.coverMap (sideLift α β a b i j ε z)) =
      (Circle.exp (2 * ε * loopHalfAngle β i z.1) : ℂ) := by
  have hd : (α j : ℝ) * b j - β j * a j = 1 := by exact_mod_cast B.det j
  show starRingEnd ℂ (Circle.exp _ : ℂ) ^ coreIndex β j * ((Circle.exp _ ^ (-b j) : Circle) : ℂ) = _
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_pow, ← Circle.coe_mul, ← Circle.exp_neg,
    ← zpow_natCast, ← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, ← Circle.exp_add,
    Int.cast_natCast, cast_coreIndex hβ]
  congr 2
  simp only [sideLift, ContinuousMap.coe_mk]
  push_cast
  linear_combination (2 * (ε : ℝ) * loopHalfAngle β i z.1) * hd

include B in
/-- The fibre coordinate of a point of the lift. -/
theorem sideFibre_sideLift (z : ℝ × ℝ) :
    sideFibre α a j (SeifertIsotopy.coverMap (sideLift α β a b i j ε z)) =
      Circle.exp (liftFibre α β i ε z) := by
  have hd : (α j : ℝ) * b j - β j * a j = 1 := by exact_mod_cast B.det j
  show dir (Circle.exp _ : ℂ) ^ α j * Circle.exp _ ^ a j = _
  rw [dir_coe, ← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, ← Circle.exp_add]
  congr 1
  simp only [sideLift, ContinuousMap.coe_mk]
  linear_combination (liftFibre α β i ε z) * hd

include h

include hβ in
/-- **The map takes the lift of the strip to the band.** -/
theorem sideFun_sideLift {z : ℝ × ℝ} (hz : z ∈ strip) :
    B.sideFun i j ε (κ 0) (SeifertIsotopy.coverMap (sideLift α β a b i j ε z)) = B.coreBand i z := by
  have hw : ((SeifertIsotopy.coverMap (sideLift α β a b i j ε z)).2 : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have hk : (β i : ℝ) ≠ 0 := by exact_mod_cast (hβ i).ne'
  have hεR : (ε : ℝ) = 1 ∨ (ε : ℝ) = -1 := by rcases h.sign with rfl | rfl <;> simp
  rw [sideFun, if_neg hw, B.sideBase_sideLift hβ, B.sideFibre_sideLift]
  rcases (show |z.1| ≤ 1 from hz).eq_or_lt with h1 | hlt
  · have hx := (abs_eq zero_le_one).1 h1
    have hneg : (Circle.exp (2 * ε * loopHalfAngle β i z.1) : ℂ) = -1 := by
      rw [loopHalfAngle_edge hβ hx]
      rcases hεR with he | he <;> rcases hx with hx | hx <;>
        simp [he, hx, Circle.coe_exp, mul_div_cancel₀]
    have hdir : dir (otherSign i * ε) = Circle.exp (otherTurn i + (1 - ε) / 2 * π) := by
      have he : ((Circle.exp (otherTurn i + (1 - ε) / 2 * π) : Circle) : ℂ) = otherSign i * ε := by
        rw [Circle.exp_add, Circle.coe_mul, exp_otherTurn]
        rcases h.sign with rfl | rfl
        · simp
        · rw [show (1 - ((-1 : ℤ) : ℝ)) / 2 * π = π by push_cast; ring, Circle.coe_exp,
            Complex.exp_pi_mul_I]
          simp
      rw [← he, dir_coe]
    rw [if_pos hneg, hdir, coreBand_edge_eq hβ hx, ← Circle.exp_intCast_mul,
      ← Circle.exp_intCast_mul, ← Circle.exp_add, B.openTorus_exp, liftFibre,
      loopHalfAngle_edge hβ hx]
    show B.torus i _ = B.torus i _
    refine (B.torus_eq_iff _ _ _ _ _ _).2 ⟨rfl, rfl, ?_⟩
    simp only [edgeTime, bandFibre]
    rcases hx with hx | hx <;> rw [hx] <;>
      simp only [show ¬(-1 : ℝ) = 1 by norm_num, if_true, if_false]
    · refine ⟨0, ?_⟩
      push_cast
      field_simp
      ring
    · rcases h.sign with rfl | rfl
      · refine ⟨0, ?_⟩
        push_cast
        field_simp
        ring
      · refine ⟨-α i, ?_⟩
        push_cast
        field_simp
        ring
  · have hA := abs_lt.1 (abs_loopHalfAngle_lt (i := i) hβ hlt)
    obtain ⟨hcos, hsin⟩ := loopHalfAngle_spec (i := i) hβ hlt.le
    set A := loopHalfAngle β i z.1
    have hεA : -(π / 2) < ε * A ∧ ε * A < π / 2 := by
      rcases hεR with he | he <;> rw [he] <;> constructor <;> linarith [hA.1, hA.2]
    have hcpos : 0 < Real.cos (ε * A) := Real.cos_pos_of_mem_Ioo hεA
    have hone : (1 : ℂ) + Circle.exp (2 * ε * A) =
        ((2 * Real.cos (ε * A) : ℝ) : ℂ) * (Real.cos (ε * A) + Real.sin (ε * A) * Complex.I) := by
      rw [show 2 * (ε : ℝ) * A = 2 * (ε * A) by ring, Circle.coe_exp]
      apply Complex.ext <;>
        simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_two_mul,
          Real.sin_two_mul, -Complex.ofReal_mul, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring
    have hne : (Circle.exp (2 * ε * A) : ℂ) ≠ -1 := fun he => by
      rw [he, add_neg_cancel, eq_comm, mul_eq_zero] at hone
      rcases hone with h0 | h0
      · exact absurd (Complex.ofReal_eq_zero.1 h0) (by positivity)
      · have := congrArg Complex.re h0
        simp [-Complex.ofReal_cos, -Complex.ofReal_sin] at this
        linarith
    have hξ : sideCoord i ε (Circle.exp (2 * ε * A) : ℂ) = loopCoord β i (stripReparam z.1) := by
      have he2 : ((Circle.exp (2 * ε * A) : Circle) : ℂ) ^ ε = (Circle.exp (2 * A) : ℂ) := by
        rw [← Circle.coe_zpow, ← Circle.exp_intCast_mul]
        congr 2
        rcases hεR with he | he <;> rw [he] <;> ring
      have hD : (Circle.exp A : ℂ) = profilePoint (coreIndex β i) (stripReparam z.1) := by
        rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos,
          hsin]
        rfl
      rw [sideCoord, he2, loopCoord, show 2 * A = A + A by ring, Circle.exp_add, Circle.coe_mul, hD,
        ← pow_two, ← two_mul_cos_mul_point (coreIndex_ne_zero hβ) (abs_stripReparam_lt_one hlt).le]
      ring
    rw [if_neg hne, hξ, ← Circle.exp_add, B.circleChart_exp hβ _
      (cusp_loopCoord_mem hβ (abs_stripReparam_lt_one hlt)), coreBand_eq_chart hβ hlt]
    congr 2
    rw [sideTwist, hone, Complex.ofReal_cos, Complex.ofReal_sin, Complex.arg_mul_cos_add_sin_mul_I (by positivity)
      ⟨by linarith [hεA.1, Real.pi_pos], by linarith [hεA.2, Real.pi_pos]⟩, liftFibre]
    ring

omit h in
include hβ in
/-- A point over the open disc. -/
theorem sideFun_of_mem {x : SolidTorus} (hx : x ∈ openSolidTorus) (hw : (x.2 : ℂ) ≠ 0) :
    sideBase β b j x ≠ 0 ∧ ‖sideBase β b j x‖ < 1 ∧
      B.sideFun i j ε (κ 0) x = B.circleChart (sideFibre α a j x *
        Circle.exp (sideTwist α β i (sideBase β b j x)))
          (cusp i (sideCoord i ε (sideBase β b j x))) := by
  have hlt : ‖sideBase β b j x‖ < 1 := by
    rw [norm_sideBase]
    exact pow_lt_one₀ (norm_nonneg _) hx (coreIndex_ne_zero hβ)
  refine ⟨mt (sideBase_eq_zero_iff hβ).1 hw, hlt, ?_⟩
  rw [sideFun, if_neg hw, if_neg fun he => by rw [he, norm_neg, norm_one] at hlt; linarith]

theorem sideCoord_injective {v v' : ℂ} (he : sideCoord i ε v = sideCoord i ε v') : v = v' := by
  have h2 : v ^ ε = v' ^ ε := add_left_cancel (mul_left_cancel₀
    (mul_ne_zero (by norm_num) (norm_ne_zero_iff.1 (by simp [norm_otherSign]))) he)
  rcases h.sign with rfl | rfl
  · simpa using h2
  · exact inv_injective (by simpa using h2)

include hβ in
/-- The open solid torus is embedded. -/
theorem isOpenEmbedding_sideFun [T2Space M] :
    IsOpenEmbedding fun x : openSolidTorus => B.sideFun i j ε (κ 0) x := by
  let e : ℂ × Circle ≃ₜ openSolidTorus :=
    { toFun := fun p => ⟨(p.2, ⟨(Homeomorph.unitBall p.1 : ℂ),
        ball_subset_closedBall (Homeomorph.unitBall p.1).2⟩),
          mem_ball_zero_iff.1 (Homeomorph.unitBall p.1).2⟩
      invFun := fun x => (Homeomorph.unitBall.symm ⟨(x.1.2 : ℂ), mem_ball_zero_iff.2 x.2⟩, x.1.1)
      left_inv := fun p => Prod.ext (Homeomorph.unitBall.symm_apply_apply p.1) rfl
      right_inv := fun x => Subtype.ext (Prod.ext rfl (Subtype.ext
        (congrArg (fun q : ball (0 : ℂ) 1 => (q : ℂ)) (Homeomorph.unitBall.apply_symm_apply
          ⟨(x.1.2 : ℂ), mem_ball_zero_iff.2 x.2⟩))))
      continuous_toFun := (continuous_snd.prodMk ((continuous_subtype_val.comp
        (Homeomorph.unitBall.continuous.comp continuous_fst)).subtype_mk _)).subtype_mk _
      continuous_invFun := (Homeomorph.unitBall.symm.continuous.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk
          _)).prodMk (continuous_fst.comp continuous_subtype_val) }
  have hi : Injective fun x : openSolidTorus => B.sideFun i j ε (κ 0) x := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ (hxy : B.sideFun i j ε (κ 0) x = B.sideFun i j ε (κ 0) y)
    refine Subtype.ext ?_
    by_cases hwx : (x.2 : ℂ) = 0
    · by_cases hwy : (y.2 : ℂ) = 0
      · rw [sideFun, sideFun, if_pos hwx, if_pos hwy] at hxy
        have := congrArg Prod.snd ((B.isOpenEmbedding_openTorus j).injective hxy)
        exact Prod.ext (mul_right_cancel this) (Subtype.ext (hwx.trans hwy.symm))
      · obtain ⟨h0, hlt, hy'⟩ := B.sideFun_of_mem hβ hy hwy
        rw [hy', sideFun, if_pos hwx] at hxy
        exact absurd hxy (B.openTorus_zero_ne_circleChart hβ _ _ _ (cusp_sideCoord_mem h h0
          fun he => by rw [he, norm_neg, norm_one] at hlt; linarith))
    obtain ⟨h0, hlt, hx'⟩ := B.sideFun_of_mem hβ hx hwx
    have hm := cusp_sideCoord_mem h h0 fun he => by rw [he, norm_neg, norm_one] at hlt; linarith
    by_cases hwy : (y.2 : ℂ) = 0
    · rw [hx', sideFun, if_pos hwy] at hxy
      exact absurd hxy.symm (B.openTorus_zero_ne_circleChart hβ _ _ _ hm)
    obtain ⟨h0', hlt', hy'⟩ := B.sideFun_of_mem hβ hy hwy
    rw [hx', hy', B.circleChart_eq_iff hβ hm (cusp_sideCoord_mem h h0' fun he => by
      rw [he, norm_neg, norm_one] at hlt'; linarith)] at hxy
    have hv := sideCoord_injective h (cusp_injective hxy.2)
    have hF : sideFibre α a j x = sideFibre α a j y := by
      have h1 := hxy.1
      rw [hv] at h1
      exact mul_right_cancel h1
    have hV : dir (x.2 : ℂ) ^ (-β j) * x.1 ^ (-b j) = dir (y.2 : ℂ) ^ (-β j) * y.1 ^ (-b j) := by
      rw [← dir_sideBase hβ hwx, ← dir_sideBase hβ hwy, hv]
    obtain ⟨a1, a2⟩ := zpow_rule (B.det j) (dir (x.2 : ℂ)) x.1 1 1
    obtain ⟨c1, c2⟩ := zpow_rule (B.det j) (dir (y.2 : ℂ)) y.1 1 1
    simp only [one_zpow, mul_one] at a1 a2 c1 c2
    rw [sideFibre, sideFibre] at hF
    rw [hF, hV, c1] at a1
    rw [hF, hV, c2] at a2
    have hn : ‖(x.2 : ℂ)‖ = ‖(y.2 : ℂ)‖ := by
      refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (coreIndex_ne_zero (i := j) hβ)).1 ?_
      rw [← norm_sideBase (b := b) x, ← norm_sideBase (b := b) y, hv]
    refine Prod.ext a2.symm (Subtype.ext ?_)
    rw [← Jordan.norm_mul_dir hwx, ← Jordan.norm_mul_dir hwy, hn, a1]
  have h1 := Manifold3.isOpenEmbedding_of_injective (ψ := fun p => B.sideFun i j ε (κ 0) (e p))
    ((B.continuous_sideFun hβ h).comp (continuous_subtype_val.comp e.continuous))
    (hi.comp e.injective)
  simpa [comp_def] using h1.comp e.symm.isOpenEmbedding

omit h in
include hβ in
/-- Every fibre over the closed disc off its centre and `-1` is met. -/
theorem exists_sideFun_eq (e : Circle) {v : ℂ} (h0 : v ≠ 0) (hv' : v ≠ -1) (hle : ‖v‖ ≤ 1) :
    ∃ x : SolidTorus, ‖(x.2 : ℂ)‖ = ‖v‖ ^ (β j : ℝ)⁻¹ ∧
      B.sideFun i j ε (κ 0) x = B.circleChart e (cusp i (sideCoord i ε v)) := by
  set e' : Circle := e * (Circle.exp (sideTwist α β i v))⁻¹
  set D : Circle := e' ^ b j * dir v ^ a j
  set u : Circle := e' ^ (-β j) * dir v ^ (-α j)
  obtain ⟨hE, hV⟩ := zpow_rule (α := b j) (β := β j) (a := a j) (b := α j)
    (by linarith [B.det j]) e' (dir v) 1 1
  simp only [one_zpow, mul_one] at hE hV
  set r : ℝ := ‖v‖ ^ (β j : ℝ)⁻¹
  have hk : (0 : ℝ) < β j := by exact_mod_cast hβ j
  have hr : 0 < r := Real.rpow_pos_of_pos (norm_pos_iff.2 h0) _
  have hr1 : r ≤ 1 := Real.rpow_le_one (norm_nonneg _) hle (inv_pos.2 hk).le
  have hn : ‖(r : ℂ) * (D : ℂ)‖ = r := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  let x : SolidTorus := (u, ⟨(r : ℂ) * (D : ℂ), mem_closedBall_zero_iff.2 (hn.le.trans hr1)⟩)
  have hwx : (x.2 : ℂ) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)
  have hdir : dir (x.2 : ℂ) = D := Jordan.dir_ofReal_mul hr D
  have h0' : sideBase β b j x ≠ 0 := mt (sideBase_eq_zero_iff hβ).1 hwx
  have hv : sideBase β b j x = v := by
    rw [← Jordan.norm_mul_dir h0', ← Jordan.norm_mul_dir h0, dir_sideBase hβ hwx, hdir, hV,
      norm_sideBase]
    congr 2
    rw [show ‖(x.2 : ℂ)‖ = r from hn, ← Real.rpow_natCast r, cast_coreIndex hβ,
      ← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hk.ne', Real.rpow_one]
  refine ⟨x, hn, ?_⟩
  rw [sideFun, if_neg hwx, hv, if_neg hv', sideFibre, hdir, hE, inv_mul_cancel_right]

omit h in
include hβ in
/-- The open solid torus is mapped onto the side. -/
theorem image_sideFun : B.sideFun i j ε (κ 0) '' openSolidTorus = B.sideRegion i j ε := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases hw : (x.2 : ℂ) = 0
    · exact Or.inl ⟨_, (by rw [sideFun, if_pos hw])⟩
    · obtain ⟨h0, hlt, he⟩ := B.sideFun_of_mem hβ hx hw
      exact Or.inr ⟨_, _, h0, hlt, he.symm⟩
  · rintro (⟨u, rfl⟩ | ⟨e, v, h0, hlt, rfl⟩)
    · refine ⟨(u * (dir (κ 0) ^ (-α j))⁻¹, ⟨0, by simp⟩), ?_, ?_⟩
      · show ‖(0 : ℂ)‖ < 1
        simp
      · rw [sideFun, if_pos rfl, inv_mul_cancel_right]
    obtain ⟨x, hx, he⟩ := B.exists_sideFun_eq (i := i) (j := j) (ε := ε) (κ := κ) hβ e h0
      (fun he => by rw [he, norm_neg, norm_one] at hlt; linarith) hlt.le
    refine ⟨x, ?_, he⟩
    show ‖(x.2 : ℂ)‖ < 1
    rw [hx]
    exact Real.rpow_lt_one (norm_nonneg _) hlt (inv_pos.2 (by exact_mod_cast hβ j))

include hβ in
/-- The boundary is mapped off the side. -/
theorem sideFun_notMem {x : SolidTorus} (hx : x ∉ openSolidTorus) :
    B.sideFun i j ε (κ 0) x ∉ B.sideRegion i j ε := by
  have h1 : ‖(x.2 : ℂ)‖ = 1 := le_antisymm (norm_x_le x) (not_lt.1 hx)
  have hw : (x.2 : ℂ) ≠ 0 := fun he => by rw [he, norm_zero] at h1; norm_num at h1
  have hv1 : ‖sideBase β b j x‖ = 1 := by rw [norm_sideBase, h1, one_pow]
  have hv0 : sideBase β b j x ≠ 0 := mt (sideBase_eq_zero_iff hβ).1 hw
  rw [sideFun, if_neg hw]
  split_ifs with hv
  · rintro (⟨u, hu⟩ | ⟨e, v, h0, hlt, he⟩)
    · exact h.ne ((B.torus_eq_iff _ _ _ _ _ _).1 hu).1
    · exact B.openTorus_zero_ne_circleChart hβ _ _ _ (cusp_sideCoord_mem h h0
        fun he => by rw [he, norm_neg, norm_one] at hlt; linarith) he.symm
  · rintro (⟨u, hu⟩ | ⟨e, v, h0, hlt, he⟩)
    · exact B.openTorus_zero_ne_circleChart hβ _ _ _ (cusp_sideCoord_mem h hv0 hv) hu
    · rw [B.circleChart_eq_iff hβ (cusp_sideCoord_mem h h0
        fun he => by rw [he, norm_neg, norm_one] at hlt; linarith)
        (cusp_sideCoord_mem h hv0 hv)] at he
      rw [sideCoord_injective h (cusp_injective he.2)] at hlt
      linarith

include B hβ in
/-- The lift covers the boundary. -/
theorem exists_sideLift_eq {x : SolidTorus} (hx : x ∉ openSolidTorus) :
    ∃ z ∈ strip, SeifertIsotopy.coverMap (sideLift α β a b i j ε z) = x := by
  have h1 : ‖(x.2 : ℂ)‖ = 1 := le_antisymm (norm_x_le x) (not_lt.1 hx)
  have hw : (x.2 : ℂ) ≠ 0 := fun he => by rw [he, norm_zero] at h1; norm_num at h1
  have hd : (α j : ℝ) * b j - β j * a j = 1 := by exact_mod_cast B.det j
  have hεε : (ε : ℝ) * ε = 1 := by rcases h.sign with rfl | rfl <;> simp
  set T₀ := Complex.arg (x.1 : ℂ)
  set Θ₀ := Complex.arg (x.2 : ℂ)
  set χ₀ := (β j : ℝ) * Θ₀ + b j * T₀
  set v : Circle := Circle.exp (-χ₀)
  set A := (ε : ℝ) * Complex.arg (v : ℂ) / 2
  have hAI : A ∈ Icc (-(π / 2)) (π / 2) := by
    have hεR : (ε : ℝ) = 1 ∨ (ε : ℝ) = -1 := by rcases h.sign with rfl | rfl <;> simp
    have h2 := Complex.neg_pi_lt_arg (v : ℂ)
    have h3 := Complex.arg_le_pi (v : ℂ)
    rcases hεR with he | he <;> simp only [A, he, mem_Icc] <;> constructor <;> linarith
  have hcont : ContinuousOn (fun r => profileSin (coreIndex β i) (stripReparam r))
      (Icc (-1 : ℝ) 1) :=
    (continuous_profileSin.comp contDiff_stripReparam.continuous).continuousOn
  obtain ⟨r, hr, hrA⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hcont
    (show Real.sin A ∈ Icc _ _ by
      rw [stripReparam_neg_one, stripReparam_one, profileSin_one (coreIndex_ne_zero hβ),
        profileSin_neg_one (coreIndex_ne_zero hβ)]
      exact ⟨Real.neg_one_le_sin A, Real.sin_le_one A⟩)
  have hA : loopHalfAngle β i r = A := by
    rw [loopHalfAngle, show profileSin (coreIndex β i) (stripReparam r) = Real.sin A from hrA,
      Real.arcsin_sin hAI.1 hAI.2]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
    ((Circle.exp_arg v).trans (rfl : v = Circle.exp (-χ₀)))
  have hχ : χ₀ = -(2 * ε) * A + m * (2 * π) := by
    simp only [A]
    linear_combination hm + (Complex.arg (v : ℂ)) * hεε
  set Θ := Θ₀ + a j * m * (2 * π)
  set T := T₀ - α j * m * (2 * π)
  set L := (α j : ℝ) * Θ + a j * T
  set θ := -(L - (α i : ℝ) / β i * ε * A + (α i : ℝ) / β i * (otherTurn i - π / 2)) / (2 * π)
  refine ⟨(r, θ), abs_le.2 hr, ?_⟩
  have hL : liftFibre α β i ε (r, θ) = L := by
    simp only [liftFibre, hA, bandFibre, θ]
    field_simp
    ring
  refine Prod.ext ?_ (Subtype.ext ?_)
  · show Circle.exp ((α j : ℝ) * (-(2 * ε) * loopHalfAngle β i r) -
      β j * liftFibre α β i ε (r, θ)) = x.1
    rw [hA, hL, ← Circle.exp_arg x.1, Circle.exp_eq_exp]
    refine ⟨-(α j * m), ?_⟩
    simp only [L, T, Θ]
    push_cast
    linear_combination T₀ * hd + (-(α j : ℝ)) * hχ
  · show (Circle.exp ((b j : ℝ) * liftFibre α β i ε (r, θ) -
      a j * (-(2 * ε) * loopHalfAngle β i r)) : ℂ) = x.2
    have hxe : (Circle.exp Θ₀ : ℂ) = x.2 := by
      rw [Circle.coe_exp]
      have := Complex.norm_mul_exp_arg_mul_I (x.2 : ℂ)
      rwa [h1, Complex.ofReal_one, one_mul] at this
    rw [hA, hL, ← hxe]
    refine congrArg Subtype.val (Circle.exp_eq_exp.2 ⟨a j * m, ?_⟩)
    simp only [L, T, Θ]
    push_cast
    linear_combination Θ₀ * hd + (a j : ℝ) * hχ

include hβ in
/-- **A side of the band of a core.** Its solid torus runs `β j` times round in a period, and the
right edge joins the left one moved by `-ε α i / (2 β i)` with the turn `-ε α j`. -/
theorem isStripSide_coreBand [T2Space M] :
    IsStripSide (B.coreBand i) (B.sideRegion i j ε)
      ⟨B.sideFun i j ε (κ 0), B.continuous_sideFun hβ h⟩ (sideLift α β a b i j ε)
      (-(ε : ℝ) * α i / (2 * β i)) (β j) (-ε * α j) where
  isOpenEmbedding := B.isOpenEmbedding_sideFun hβ h
  image_eq := B.image_sideFun hβ
  boundary_notMem _ hx := B.sideFun_notMem hβ h hx
  boundary z _ := by
    show ¬‖(Circle.exp _ : ℂ)‖ < 1
    rw [Circle.norm_coe]
    exact lt_irrefl _
  lift _ hz := B.sideFun_sideLift hβ h hz
  surj _ hx := B.exists_sideLift_eq hβ h hx
  period z := by
    have hL : liftFibre α β i ε (z + (0, 1)) = liftFibre α β i ε z - 2 * π := by
      simp only [liftFibre, bandFibre, Prod.fst_add, Prod.snd_add, add_zero]
      ring
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show (α j : ℝ) * _ - β j * _ = (α j : ℝ) * _ - β j * _ + (β j : ℝ) * (2 * π)
      rw [hL, Prod.fst_add, add_zero]
      ring
    · show (Circle.exp _ : ℂ) = (Circle.exp _ : ℂ)
      rw [hL, Prod.fst_add, add_zero]
      congr 1
      exact Circle.exp_eq_exp.2 ⟨-b j, by push_cast; ring⟩
  seam θ := by
    have hk : (β i : ℝ) ≠ 0 := by exact_mod_cast (hβ i).ne'
    have hA1 := loopHalfAngle_edge (i := i) hβ (x := 1) (Or.inl rfl)
    have hA2 := loopHalfAngle_edge (i := i) hβ (x := -1) (Or.inr rfl)
    have hL : liftFibre α β i ε (1, θ) =
        liftFibre α β i ε (-1, θ + -(ε : ℝ) * α i / (2 * β i)) := by
      simp only [liftFibre, bandFibre, hA1, hA2]
      field_simp
      ring
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show (α j : ℝ) * _ - β j * _ = (α j : ℝ) * _ - β j * _ + ((-ε * α j : ℤ) : ℝ) * (2 * π)
      rw [hL, hA1, hA2]
      push_cast
      ring
    · show (Circle.exp _ : ℂ) = (Circle.exp _ : ℂ)
      rw [hL, hA1, hA2]
      congr 1
      exact Circle.exp_eq_exp.2 ⟨ε * a j, by push_cast; ring⟩
  injective θ θ' he := by
    have hd : (α j : ℝ) * b j - β j * a j = 1 := by exact_mod_cast B.det j
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h1
    have hD : ∀ η : ℝ, ((SeifertIsotopy.coverMap (sideLift α β a b i j ε (-1, η))).2 : ℂ) =
        (Circle.exp ((b j : ℝ) * liftFibre α β i ε (-1, η) -
          a j * (-(2 * ε) * loopHalfAngle β i (-1))) : ℂ) := fun _ => rfl
    obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1
      (Circle.ext (((hD θ).symm.trans (congrArg Subtype.val h2)).trans (hD θ')))
    simp only [sideLift, ContinuousMap.coe_mk, liftFibre, bandFibre] at hk hl
    refine ⟨α j * l + a j * k, mul_left_cancel₀ (b := θ') Real.two_pi_pos.ne' ?_⟩
    push_cast
    linear_combination (2 * π * (θ - θ')) * hd + (a j : ℝ) * hk + (α j : ℝ) * hl

end Manifold3.SeifertBlocks

end
