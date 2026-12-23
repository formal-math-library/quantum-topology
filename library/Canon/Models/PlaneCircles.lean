import Canon.Geometry.Manifold.Bordism.Cobordism
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv

open Set Module Manifold Topology Metric
open scoped Manifold ContDiff

noncomputable section

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E1" => EuclideanSpace ℝ (Fin 1)
local notation "E0" => EuclideanSpace ℝ (Fin 0)
local notation "S0" => sphere (0 : EuclideanSpace ℝ (Fin 1)) 1

namespace PlaneCircles

def circlesSet (n : ℕ) : Set E2 :=
  ⋃ k ∈ Finset.Icc 1 n, sphere (EuclideanSpace.single 0 (3 * k : ℝ)) 1

def cx (p : E2) : ℝ := 3 * round (p 0 / 3)

def eX : E2 := EuclideanSpace.single 0 1
def eY : E2 := EuclideanSpace.single 1 1
def eT : E1 := EuclideanSpace.single 0 1

@[simp] lemma eX_zero : eX 0 = 1 := by simp [eX]
@[simp] lemma eX_one : eX 1 = 0 := by simp [eX]
@[simp] lemma eY_zero : eY 0 = 0 := by simp [eY]
@[simp] lemma eY_one : eY 1 = 1 := by simp [eY]
@[simp] lemma eT_zero : eT 0 = 1 := by simp [eT]

theorem mem_circlesSet_iff {n : ℕ} {q : E2} :
    q ∈ circlesSet n ↔ ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (q 0 - 3 * k) ^ 2 + q 1 ^ 2 = 1 := by
  simp only [circlesSet, mem_iUnion, Finset.mem_Icc, Metric.mem_sphere,
    EuclideanSpace.dist_eq, Fin.sum_univ_two, exists_prop]
  refine exists_congr fun k => ?_
  rw [and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [Real.sqrt_eq_one]
  simp [Real.dist_eq, sq_abs]

theorem cx_eq_of {q : E2} {k : ℤ} (h : (q 0 - 3 * k) ^ 2 + q 1 ^ 2 = 1) : cx q = 3 * k := by
  have h1 : |q 0 - 3 * k| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (q 1)]
  rw [abs_le] at h1
  have : round (q 0 / 3) = k := by
    rw [round_eq_iff]; constructor <;> linarith
  simp [cx, this]

theorem circle_of_mem {n : ℕ} {q : E2} (hq : q ∈ circlesSet n) :
    (q 0 - cx q) ^ 2 + q 1 ^ 2 = 1 ∧ ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ cx q = 3 * k := by
  obtain ⟨k, hk1, hkn, h⟩ := mem_circlesSet_iff.1 hq
  have hc : cx q = 3 * k := by
    have := cx_eq_of (q := q) (k := (k : ℤ)) (by push_cast; exact h)
    rw [this]; push_cast; ring
  exact ⟨by rw [hc]; exact h, k, hk1, hkn, hc⟩

theorem cx_eq_cx {n : ℕ} {p q : E2} (hp : p ∈ circlesSet n) (hq : q ∈ circlesSet n)
    (h : |q 0 - cx p| < 2) : cx q = cx p := by
  obtain ⟨hq1, kq, -, -, hkq⟩ := circle_of_mem hq
  obtain ⟨-, kp, -, -, hkp⟩ := circle_of_mem hp
  have h1 : |q 0 - cx q| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (q 1)]
  rw [abs_le] at h1
  rw [abs_lt] at h
  rw [hkq] at h1
  rw [hkp] at h
  have a1 : (kq : ℝ) < kp + 1 := by linarith
  have a2 : (kp : ℝ) < kq + 1 := by linarith
  have b1 : kq < kp + 1 := by exact_mod_cast a1
  have b2 : kp < kq + 1 := by exact_mod_cast a2
  rw [hkq, hkp, show kq = kp by omega]

def tco (p q : E2) : ℝ := -(q 0 - cx p) * p 1 + q 1 * (p 0 - cx p)

def rco (p q : E2) : ℝ := (q 0 - cx p) * (p 0 - cx p) + q 1 * p 1

def arc (p : E2) (t r : ℝ) : E2 :=
  (cx p + √(1 + r - t ^ 2) * (p 0 - cx p) - t * p 1) • eX +
    (√(1 + r - t ^ 2) * p 1 + t * (p 0 - cx p)) • eY

@[simp] lemma arc_zero (p : E2) (t r : ℝ) :
    arc p t r 0 = cx p + √(1 + r - t ^ 2) * (p 0 - cx p) - t * p 1 := by simp [arc]
@[simp] lemma arc_one (p : E2) (t r : ℝ) :
    arc p t r 1 = √(1 + r - t ^ 2) * p 1 + t * (p 0 - cx p) := by simp [arc]

lemma ext2 {v w : E2} (h0 : v 0 = w 0) (h1 : v 1 = w 1) : v = w := by
  ext i; fin_cases i <;> assumption

lemma ext1 {v w : E1} (h0 : v 0 = w 0) : v = w := by
  ext i; fin_cases i; exact h0

variable {n : ℕ}

theorem tco_arc {p : E2} (hp : p ∈ circlesSet n) (t r : ℝ) : tco p (arc p t r) = t := by
  have := (circle_of_mem hp).1
  simp only [tco, arc_zero, arc_one]
  linear_combination t * this

theorem rco_arc {p : E2} (hp : p ∈ circlesSet n) (t r : ℝ) :
    rco p (arc p t r) = √(1 + r - t ^ 2) := by
  have := (circle_of_mem hp).1
  simp only [rco, arc_zero, arc_one]
  linear_combination √(1 + r - t ^ 2) * this

theorem normSq_arc {p : E2} (hp : p ∈ circlesSet n) {t r : ℝ} (ht : t ^ 2 ≤ 1 + r) :
    (arc p t r 0 - cx p) ^ 2 + arc p t r 1 ^ 2 = 1 + r := by
  have := (circle_of_mem hp).1
  have hs := Real.sq_sqrt (show 0 ≤ 1 + r - t ^ 2 by linarith)
  simp only [arc_zero, arc_one]
  linear_combination (√(1 + r - t ^ 2) ^ 2 + t ^ 2) * this + hs

theorem arc_mem {p : E2} (hp : p ∈ circlesSet n) {t : ℝ} (ht : t ^ 2 ≤ 1) :
    arc p t 0 ∈ circlesSet n := by
  obtain ⟨-, k, hk1, hkn, hc⟩ := circle_of_mem hp
  refine mem_circlesSet_iff.2 ⟨k, hk1, hkn, ?_⟩
  have := normSq_arc hp (t := t) (r := 0) (by linarith)
  rw [hc] at this
  rw [← hc] at this ⊢
  linarith

theorem arc_tco {p q : E2} (hp : p ∈ circlesSet n) (hr : 0 < rco p q) :
    arc p (tco p q) ((q 0 - cx p) ^ 2 + q 1 ^ 2 - 1) = q := by
  have hab := (circle_of_mem hp).1
  have hs : √(1 + ((q 0 - cx p) ^ 2 + q 1 ^ 2 - 1) - tco p q ^ 2) = rco p q := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos hr]
    simp only [tco, rco]
    linear_combination ((q 0 - cx p) ^ 2 + q 1 ^ 2) * hab
  refine ext2 ?_ ?_
  · rw [arc_zero, hs]; simp only [tco, rco]; linear_combination (q 0 - cx p) * hab
  · rw [arc_one, hs]; simp only [tco, rco]; linear_combination (q 1) * hab

lemma contDiff_c2 (i : Fin 2) : ContDiff ℝ ∞ (fun q : E2 => q i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff
lemma contDiff_c1 : ContDiff ℝ ∞ (fun t : E1 => t 0) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff

abbrev Circles (n : ℕ) : Type := ↥(circlesSet n)

theorem rco_tco_sq {p q : E2} (hp : p ∈ circlesSet n) (hq : q ∈ circlesSet n)
    (h : |q 0 - cx p| < 2) : rco p q ^ 2 + tco p q ^ 2 = 1 := by
  have hq1 := (circle_of_mem hq).1
  rw [cx_eq_cx hp hq h] at hq1
  have hab := (circle_of_mem hp).1
  simp only [rco, tco]
  linear_combination ((p 0 - cx p) ^ 2 + p 1 ^ 2) * hq1 + hab

theorem abs_arc_sub_lt {p : E2} (hp : p ∈ circlesSet n) {t : ℝ} (ht : t ^ 2 < 1) :
    |arc p t 0 0 - cx p| < 2 := by
  have := normSq_arc hp (t := t) (r := 0) (by linarith)
  have h : (arc p t 0 0 - cx p) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (arc p t 0 1)]
  rw [sq_le_one_iff_abs_le_one] at h
  linarith

def chart (p : Circles n) : OpenPartialHomeomorph (Circles n) E1 where
  toFun q := tco p.1 q.1 • eT
  invFun t := if h : t 0 ^ 2 < 1 then ⟨arc p.1 (t 0) 0, arc_mem p.2 h.le⟩ else p
  source := {q | 0 < rco p.1 q.1 ∧ |q.1 0 - cx p.1| < 2}
  target := {t | t 0 ^ 2 < 1}
  map_source' q hq := by
    have := rco_tco_sq p.2 q.2 hq.2
    simp only [mem_ofPred_eq, PiLp.smul_apply, eT_zero, smul_eq_mul, mul_one]
    nlinarith [hq.1]
  map_target' t ht := by
    simp only [mem_ofPred_eq] at ht
    simp only [mem_ofPred_eq, dif_pos ht, rco_arc p.2]
    exact ⟨Real.sqrt_pos.2 (by linarith), abs_arc_sub_lt p.2 ht⟩
  left_inv' q hq := by
    have h2 := rco_tco_sq p.2 q.2 hq.2
    have ht : (tco p.1 q.1 • eT) 0 ^ 2 < 1 := by
      simp only [PiLp.smul_apply, eT_zero, smul_eq_mul, mul_one]; nlinarith [hq.1]
    simp only [dif_pos ht]
    refine Subtype.ext ?_
    have hq1 := (circle_of_mem q.2).1
    rw [cx_eq_cx p.2 q.2 hq.2] at hq1
    have key := arc_tco p.2 hq.1
    rw [show (q.1 0 - cx p.1) ^ 2 + q.1 1 ^ 2 - 1 = 0 by linarith] at key
    simpa only [PiLp.smul_apply, eT_zero, smul_eq_mul, mul_one] using key
  right_inv' t ht := by
    simp only [mem_ofPred_eq] at ht
    simp only [dif_pos ht]
    refine ext1 ?_
    simp only [PiLp.smul_apply, eT_zero, smul_eq_mul, mul_one, tco_arc p.2]
  open_source := by
    have c0 := (contDiff_c2 0).continuous
    have c1 := (contDiff_c2 1).continuous
    have h1 : Continuous fun q : Circles n => rco p.1 q.1 := by
      unfold rco; fun_prop
    have h2 : Continuous fun q : Circles n => |q.1 0 - cx p.1| := by
      fun_prop
    exact (isOpen_lt continuous_const h1).inter (isOpen_lt h2 continuous_const)
  open_target := by
    have c0 := contDiff_c1.continuous
    exact isOpen_lt (by fun_prop) continuous_const
  continuousOn_toFun := by
    have c0 := (contDiff_c2 0).continuous
    have c1 := (contDiff_c2 1).continuous
    refine Continuous.continuousOn ?_
    unfold tco
    fun_prop
  continuousOn_invFun := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr (f := fun t : E1 => arc p.1 (t 0) 0) ?_ fun t ht => ?_
    · have c0 := contDiff_c1.continuous
      refine Continuous.continuousOn ?_
      unfold arc
      fun_prop
    · simp only [mem_ofPred_eq] at ht
      simp only [Function.comp_apply, dif_pos ht]

instance (n : ℕ) : ChartedSpace E1 (Circles n) where
  atlas := range chart
  chartAt := chart
  mem_chart_source p := by
    have hab := (circle_of_mem p.2).1
    refine ⟨?_, ?_⟩
    · show 0 < rco p.1 p.1
      simp only [rco]; nlinarith
    · show |p.1 0 - cx p.1| < 2
      have h : (p.1 0 - cx p.1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p.1 1)]
      rw [sq_le_one_iff_abs_le_one] at h
      linarith
  chart_mem_atlas p := mem_range_self p

theorem chartAt_eq (p : Circles n) : chartAt E1 p = chart p := rfl

theorem contDiffOn_tco_arc (p' p : E2) :
    ContDiffOn ℝ ∞ (fun t : E1 => tco p' (arc p (t 0) 0) • eT) {t | t 0 ^ 2 < 1} := by
  have hs : ContDiffOn ℝ ∞ (fun t : E1 => √(1 + 0 - t 0 ^ 2)) {t | t 0 ^ 2 < 1} :=
    ContDiffOn.sqrt (by have := contDiff_c1; fun_prop) fun t ht => by
      simp only [mem_ofPred_eq] at ht; linarith
  have h0 := contDiff_c1
  simp only [tco, arc_zero, arc_one]
  fun_prop

instance (n : ℕ) : IsManifold (𝓡 1) ∞ (Circles n) := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨p, rfl⟩ ⟨p', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, preimage_id,
    inter_univ, Function.id_comp, Function.comp_id]
  refine ((contDiffOn_tco_arc p'.1 p.1).mono ?_).congr fun t ht => ?_
  · exact fun t ht => ht.1
  · have ht' : t 0 ^ 2 < 1 := ht.1
    have hs : (chart p).symm t = ⟨arc p.1 (t 0) 0, arc_mem p.2 ht'.le⟩ := dif_pos ht'
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hs]
    rfl

theorem rco_tco_sq' {p : E2} (hp : p ∈ circlesSet n) (q : E2) :
    rco p q ^ 2 + tco p q ^ 2 = (q 0 - cx p) ^ 2 + q 1 ^ 2 := by
  have hab := (circle_of_mem hp).1
  simp only [rco, tco]
  linear_combination ((q 0 - cx p) ^ 2 + q 1 ^ 2) * hab

def planeChart {p : E2} (hp : p ∈ circlesSet n) : OpenPartialHomeomorph E2 E2 where
  toFun q := tco p q • eX + ((q 0 - cx p) ^ 2 + q 1 ^ 2 - 1) • eY
  invFun w := arc p (w 0) (w 1)
  source := {q | 0 < rco p q}
  target := {w | w 0 ^ 2 < 1 + w 1}
  map_source' q hq := by
    have := rco_tco_sq' hp q
    simp only [mem_ofPred_eq] at hq ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, eX_zero, eY_zero, eX_one, eY_one, smul_eq_mul]
    nlinarith
  map_target' w hw := by
    simp only [mem_ofPred_eq] at hw ⊢
    rw [rco_arc hp]
    exact Real.sqrt_pos.2 (by linarith)
  left_inv' q hq := by
    simp only [PiLp.add_apply, PiLp.smul_apply, eX_zero, eY_zero, eX_one, eY_one, smul_eq_mul]
    simpa using arc_tco hp hq
  right_inv' w hw := by
    simp only [mem_ofPred_eq] at hw
    refine ext2 ?_ ?_
    · simp [tco_arc hp]
    · simp only [PiLp.add_apply, PiLp.smul_apply, eX_one, eY_one, smul_eq_mul]
      rw [normSq_arc hp hw.le]; ring
  open_source := by
    have c0 := (contDiff_c2 0).continuous
    have c1 := (contDiff_c2 1).continuous
    exact isOpen_lt continuous_const (by unfold rco; fun_prop)
  open_target := by
    have c0 := (contDiff_c2 0).continuous
    have c1 := (contDiff_c2 1).continuous
    exact isOpen_lt (by fun_prop) (by fun_prop)
  continuousOn_toFun := by
    have c0 := (contDiff_c2 0).continuous
    have c1 := (contDiff_c2 1).continuous
    refine Continuous.continuousOn ?_
    unfold tco
    fun_prop
  continuousOn_invFun := by
    have c0 := (contDiff_c2 0).continuous
    have c1 := (contDiff_c2 1).continuous
    refine Continuous.continuousOn ?_
    unfold arc
    fun_prop

theorem contDiff_planeChart {p : E2} (hp : p ∈ circlesSet n) :
    ContDiff ℝ ∞ (planeChart hp) := by
  have c0 := contDiff_c2 0
  have c1 := contDiff_c2 1
  show ContDiff ℝ ∞ fun q : E2 => tco p q • eX + ((q 0 - cx p) ^ 2 + q 1 ^ 2 - 1) • eY
  unfold tco
  fun_prop

theorem planeChart_mem_maximalAtlas {p : E2} (hp : p ∈ circlesSet n) :
    planeChart hp ∈ IsManifold.maximalAtlas 𝓘(ℝ, E2) ∞ E2 := by
  refine StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _ ?_
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  have c0 := contDiff_c2 0
  have c1 := contDiff_c2 1
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    range_id, preimage_id, inter_univ, Function.id_comp, Function.comp_id]
  refine ⟨(contDiff_planeChart hp).contDiffOn, ?_⟩
  · have hs : ContDiffOn ℝ ∞ (fun w : E2 => √(1 + w 1 - w 0 ^ 2)) {w | w 0 ^ 2 < 1 + w 1} :=
      ContDiffOn.sqrt (by fun_prop) fun w hw => by
        simp only [mem_ofPred_eq] at hw; linarith
    show ContDiffOn ℝ ∞ (fun w : E2 => arc p (w 0) (w 1)) _
    unfold arc
    fun_prop

def prodEquiv : (E1 × E1) ≃L[ℝ] E2 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => x.1 0 • eX + x.2 0 • eY
      invFun := fun w => (w 0 • eT, w 1 • eT)
      map_add' x y := by refine ext2 ?_ ?_ <;> simp
      map_smul' c x := by refine ext2 ?_ ?_ <;> simp
      left_inv x := Prod.ext (ext1 (by simp)) (ext1 (by simp))
      right_inv w := ext2 (by simp) (by simp) }

theorem rco_self (q : E2) (hq : q ∈ circlesSet n) : rco q q = 1 := by
  simpa [rco, sq] using (circle_of_mem hq).1

theorem tco_self (q : E2) : tco q q = 0 := by simp only [tco]; ring

theorem isImmersionAt_val (q : Circles n) :
    IsImmersionAtOfComplement E1 (𝓡 1) 𝓘(ℝ, E2) ∞ (Subtype.val : Circles n → E2) q := by
  refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt
    prodEquiv (chart q) (planeChart q.2) (mem_chart_source E1 q) ?_
    (IsManifold.chart_mem_maximalAtlas q) (planeChart_mem_maximalAtlas q.2) ?_
  · show 0 < rco q.1 q.1
    rw [rco_self _ q.2]; exact one_pos
  · simp only [OpenPartialHomeomorph.extend_target, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, range_id, preimage_id, inter_univ, Function.id_comp,
      Function.comp_id]
    intro t ht
    have ht' : t 0 ^ 2 < 1 := ht
    have hs : (chart q).symm t = ⟨arc q.1 (t 0) 0, arc_mem q.2 ht'.le⟩ := dif_pos ht'
    simp only [Function.comp_apply, hs]
    show tco q.1 _ • eX + _ = _
    refine ext2 ?_ ?_
    · simp [tco_arc q.2, prodEquiv]
    · simp only [PiLp.add_apply, PiLp.smul_apply, eX_one, eY_one, smul_eq_mul]
      rw [normSq_arc q.2 (by linarith)]
      simp [prodEquiv]

theorem isSmoothEmbedding_val :
    IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E2) ∞ (Subtype.val : Circles n → E2) :=
  ⟨⟨E1, inferInstance, inferInstance, isImmersionAt_val⟩, IsEmbedding.subtypeVal⟩

theorem hasFDerivAt_arc (q : E2) :
    HasFDerivAt (fun t : E1 => arc q (t 0) 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).smulRight
        ((-q 1) • eX + (q 0 - cx q) • eY)) 0 := by
  have h1 : HasFDerivAt (fun t : E1 => t 0) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt
  have hs : HasFDerivAt (fun t : E1 => √(1 + 0 - t 0 ^ 2)) (0 : E1 →L[ℝ] ℝ) 0 := by
    have h2 := ((h1.pow 2).const_sub (1 + 0)).sqrt (by simp)
    exact h2.congr_fderiv (by simp)
  have hsum := ((hs.smul_const ((q 0 - cx q) • eX + q 1 • eY)).add
    (h1.smul_const ((-q 1) • eX + (q 0 - cx q) • eY))).const_add (cx q • eX)
  refine (hsum.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  · exact ContinuousLinearMap.ext fun v => by simp
  · simp only [Pi.add_apply]
    refine ext2 ?_ ?_ <;> simp
    ring

theorem mfderiv_val (q : Circles n) (v : E1) :
    mfderiv (𝓡 1) 𝓘(ℝ, E2) (Subtype.val : Circles n → E2) q v =
      v 0 • ((-q.1 1) • eX + (q.1 0 - cx q.1) • eY) := by
  have hmd : MDifferentiableAt (𝓡 1) 𝓘(ℝ, E2) (Subtype.val : Circles n → E2) q :=
    (isSmoothEmbedding_val.contMDiff q).mdifferentiableAt (by simp)
  rw [hmd.mfderiv]
  have h0 : extChartAt (𝓡 1) q q = 0 := by
    show tco q.1 q.1 • eT = 0
    rw [tco_self, zero_smul]
  have hev : writtenInExtChartAt (𝓡 1) 𝓘(ℝ, E2) q (Subtype.val : Circles n → E2) =ᶠ[𝓝 0]
      fun t : E1 => arc q.1 (t 0) 0 := by
    have hmem : {t : E1 | t 0 ^ 2 < 1} ∈ 𝓝 (0 : E1) :=
      (chart q).open_target.mem_nhds (by show (0 : E1) 0 ^ 2 < 1; simp)
    filter_upwards [hmem] with t ht
    have hs : (chart q).symm t = ⟨arc q.1 (t 0) 0, arc_mem q.2 (le_of_lt ht)⟩ := dif_pos ht
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_apply, id_eq]
    rw [chartAt_eq, hs]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ, h0, hev.fderiv_eq,
    (hasFDerivAt_arc q.1).fderiv]
  show (ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0)
      ((-q.1 1) • eX + (q.1 0 - cx q.1) • eY) : E1 →L[ℝ] E2) v =
    (v 0 • ((-q.1 1) • eX + (q.1 0 - cx q.1) • eY) : E2)
  rw [ContinuousLinearMap.smulRight_apply]
  rfl

def stdBasis : Basis (Fin 1) ℝ E1 := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis

theorem orientation_eq_std_iff (b : Basis (Fin 1) ℝ E1) :
    b.orientation = stdBasis.orientation ↔ 0 < b 0 0 := by
  rw [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_apply, Matrix.det_unique]
  simp [stdBasis, Basis.toMatrix_apply]

def stdBasisT (x : Circles n) : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) x) := stdBasis

theorem orientation_eq_stdT_iff (x : Circles n) (b : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) x)) :
    b.orientation = (stdBasisT x).orientation ↔ 0 < WithLp.ofLp (b 0) 0 :=
  orientation_eq_std_iff b

def areaForm (q : Circles n) (v : E1) : ℝ :=
  (q.1 0 - 3 * round (q.1 0 / 3)) *
      WithLp.ofLp (mfderiv (𝓡 1) 𝓘(ℝ, E2) (Subtype.val : Circles n → E2) q v) 1 -
    q.1 1 * WithLp.ofLp (mfderiv (𝓡 1) 𝓘(ℝ, E2) (Subtype.val : Circles n → E2) q v) 0

theorem areaForm_eq (q : Circles n) (v : E1) : areaForm q v = v 0 := by
  have hab := (circle_of_mem q.2).1
  rw [areaForm, mfderiv_val]
  simp only [PiLp.smul_apply, PiLp.add_apply, eX_zero, eY_zero, eX_one, eY_one, smul_eq_mul]
  have hcx : (3 : ℝ) * round (q.1 0 / 3) = cx q.1 := rfl
  rw [hcx]
  linear_combination v 0 * hab

abbrev triv (x₀ : Circles n) :=
  trivializationAt E1 (TangentSpace (𝓡 1) : Circles n → Type) x₀

def frame (x₀ x : Circles n) : TangentBundle (𝓡 1) (Circles n) :=
  ⟨x, (triv x₀).symm x eT⟩

theorem continuousOn_frame (x₀ : Circles n) : ContinuousOn (frame x₀) (triv x₀).baseSet :=
  (triv x₀).continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
    fun _ hx => ⟨hx, mem_univ _⟩

def frameBasis (x₀ x : Circles n) (hx : x ∈ (triv x₀).baseSet) :
    Basis (Fin 1) ℝ (TangentSpace (𝓡 1) x) :=
  stdBasis.map ((triv x₀).continuousLinearEquivAt ℝ x hx).symm.toLinearEquiv

theorem frameBasis_apply (x₀ x : Circles n) (hx : x ∈ (triv x₀).baseSet) :
    frameBasis x₀ x hx 0 = (frame x₀ x).2 := by
  have he : stdBasis 0 = eT := by simp [stdBasis, eT]
  rw [frameBasis, Basis.map_apply, he]
  exact (congrFun (Bundle.Trivialization.symm_continuousLinearEquivAt_eq (R := ℝ) _ hx) _).trans
    (Bundle.Trivialization.symmL_apply (R := ℝ) _ hx _)

def frameSign (x₀ x : Circles n) : ℝ :=
  (x.1 0 - cx x₀.1) *
      WithLp.ofLp (tangentMap (𝓡 1) 𝓘(ℝ, E2) (Subtype.val : Circles n → E2) (frame x₀ x)).2 1 -
    x.1 1 *
      WithLp.ofLp (tangentMap (𝓡 1) 𝓘(ℝ, E2) (Subtype.val : Circles n → E2) (frame x₀ x)).2 0

theorem frameSign_eq (x₀ x : Circles n) (hx : x ∈ (triv x₀).baseSet)
    (hc : x ∈ (chart x₀).source) : frameSign x₀ x = WithLp.ofLp (frameBasis x₀ x hx 0) 0 := by
  rw [frameBasis_apply]
  refine Eq.trans ?_ (areaForm_eq x ((triv x₀).symm x eT))
  have hcx : (3 : ℝ) * round (x.1 0 / 3) = cx x₀.1 := by
    rw [← cx_eq_cx x₀.2 x.2 hc.2]; rfl
  unfold areaForm frameSign
  rw [hcx]
  rfl

theorem continuousOn_frameSign (x₀ : Circles n) :
    ContinuousOn (frameSign x₀) (triv x₀).baseSet := by
  have h1 : Continuous (tangentMap (𝓡 1) 𝓘(ℝ, E2) (Subtype.val : Circles n → E2)) :=
    (isSmoothEmbedding_val.contMDiff (n := ∞)).continuous_tangentMap (by simp)
  have h2 : ContinuousOn (fun x => ((tangentMap (𝓡 1) 𝓘(ℝ, E2)
      (Subtype.val : Circles n → E2) (frame x₀ x)).2 : E2)) (triv x₀).baseSet :=
    (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E2)).continuous).comp_continuousOn
      (h1.comp_continuousOn (continuousOn_frame x₀))
  have c0 := (contDiff_c2 0).continuous
  have c1 := (contDiff_c2 1).continuous
  have g0 := ((contDiff_c2 0).continuous.comp_continuousOn h2)
  have g1 := ((contDiff_c2 1).continuous.comp_continuousOn h2)
  refine ContinuousOn.sub (ContinuousOn.mul ?_ g1) (ContinuousOn.mul ?_ g0)
  · exact (by fun_prop : Continuous fun x : Circles n => x.1 0 - cx x₀.1).continuousOn
  · exact (by fun_prop : Continuous fun x : Circles n => x.1 1).continuousOn

def ccwOrientation : TangentOrientation (𝓡 1) (Circles n) 1 where
  toFun x := (stdBasisT x).orientation
  exists_frame x₀ := by
    have hx₀ : x₀ ∈ (triv x₀).baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
    have hc₀ : x₀ ∈ (chart x₀).source := mem_chart_source E1 x₀
    have hopen := (triv x₀).open_baseSet
    have hcopen := (chart x₀).open_source
    have hc : ContinuousAt (frameSign x₀) x₀ :=
      (continuousOn_frameSign x₀).continuousAt (hopen.mem_nhds hx₀)
    have hne : frameSign x₀ x₀ ≠ 0 := by
      rw [frameSign_eq x₀ x₀ hx₀ hc₀]
      intro h
      have hz : frameBasis x₀ x₀ hx₀ 0 = 0 := ext1 (by rw [h]; rfl)
      exact (frameBasis x₀ x₀ hx₀).ne_zero 0 hz
    have hU : {x | x ∈ (triv x₀).baseSet ∧ x ∈ (chart x₀).source ∧
        (0 < frameSign x₀ x ↔ 0 < frameSign x₀ x₀)} ∈ 𝓝 x₀ := by
      rcases hne.lt_or_gt with h | h
      · filter_upwards [hopen.mem_nhds hx₀, hcopen.mem_nhds hc₀,
          hc.eventually (gt_mem_nhds h)] with x hx hx' hx''
        exact ⟨hx, hx', fun h1 => absurd h1 (not_lt.2 hx''.le),
          fun h1 => absurd h1 (not_lt.2 h.le)⟩
      · filter_upwards [hopen.mem_nhds hx₀, hcopen.mem_nhds hc₀,
          hc.eventually (lt_mem_nhds h)] with x hx hx' hx''
        exact ⟨hx, hx', iff_of_true hx'' h⟩
    refine ⟨_, hU, fun _ => frame x₀, fun _ => (continuousOn_frame x₀).mono fun x hx => hx.1,
      decide (0 < frameSign x₀ x₀), fun x hx => ⟨frameBasis x₀ x hx.1,
        fun i => ⟨rfl, by rw [Subsingleton.elim i 0]; exact frameBasis_apply x₀ x hx.1⟩, ?_⟩⟩
    rw [orientation_eq_stdT_iff, ← frameSign_eq x₀ x hx.1 hx.2.1, hx.2.2, decide_eq_true_iff]

theorem isCompact_circlesSet (n : ℕ) : IsCompact (circlesSet n) :=
  (Finset.Icc 1 n).isCompact_biUnion fun _ _ => isCompact_sphere _ _

instance (n : ℕ) : CompactSpace (Circles n) :=
  isCompact_iff_compactSpace.1 (isCompact_circlesSet n)

def sigmaCircles (n : ℕ) : ClosedOrientedManifold.{0} 1 where
  carrier := Circles n
  orientation := ccwOrientation

local instance fact_finrank_one : Fact (finrank ℝ E1 = 0 + 1) := ⟨by simp⟩

local instance : Subsingleton E0 := Module.finrank_zero_iff.mp finrank_euclideanSpace_fin

theorem mfderiv_inclS (p : S0 × E1) (w : TangentSpace ((𝓡 0).prod (𝓡 1)) p) :
    mfderiv ((𝓡 0).prod (𝓡 1)) 𝓘(ℝ, E1 × E1) (fun q : S0 × E1 => ((q.1 : E1), q.2)) p w =
      ((0 : E1), (w.2 : E1)) := by
  have hc : MDifferentiableAt (𝓡 0) 𝓘(ℝ, E1) (Subtype.val : S0 → E1) p.1 :=
    (contMDiff_coe_sphere (m := ∞) p.1).mdifferentiableAt (by simp)
  have h1 := hc.hasMFDerivAt.comp p (hasMFDerivAt_fst (I := 𝓡 0) (I' := 𝓡 1) p)
  have h2 := hasMFDerivAt_snd (I := 𝓡 0) (I' := 𝓡 1) p
  have h : HasMFDerivAt ((𝓡 0).prod (𝓡 1)) 𝓘(ℝ, E1 × E1)
      (fun q : S0 × E1 => ((q.1 : E1), q.2)) p _ := ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
  rw [h.mfderiv]
  refine Prod.ext ?_ rfl
  change mfderiv (𝓡 0) 𝓘(ℝ, E1) (Subtype.val : S0 → E1) p.1 w.1 = 0
  rw [Subsingleton.elim (w.1 : E0) 0]
  exact map_zero _

theorem mfderiv_inclH (p : E1 × S0) (w : TangentSpace ((𝓡 1).prod (𝓡 0)) p) :
    mfderiv ((𝓡 1).prod (𝓡 0)) 𝓘(ℝ, E1 × E1) (fun q : E1 × S0 => (q.1, (q.2 : E1))) p w =
      ((w.1 : E1), (0 : E1)) := by
  have hc : MDifferentiableAt (𝓡 0) 𝓘(ℝ, E1) (Subtype.val : S0 → E1) p.2 :=
    (contMDiff_coe_sphere (m := ∞) p.2).mdifferentiableAt (by simp)
  have h1 := hc.hasMFDerivAt.comp p (hasMFDerivAt_snd (I := 𝓡 1) (I' := 𝓡 0) p)
  have h2 := hasMFDerivAt_fst (I := 𝓡 1) (I' := 𝓡 0) p
  have h : HasMFDerivAt ((𝓡 1).prod (𝓡 0)) 𝓘(ℝ, E1 × E1)
      (fun q : E1 × S0 => (q.1, (q.2 : E1))) p _ := ⟨h2.1.prodMk h1.1, h2.2.prodMk h1.2⟩
  rw [h.mfderiv]
  refine Prod.ext rfl ?_
  change mfderiv (𝓡 0) 𝓘(ℝ, E1) (Subtype.val : S0 → E1) p.2 w.2 = 0
  rw [Subsingleton.elim (w.2 : E0) 0]
  exact map_zero _

variable {n : ℕ} {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

theorem contMDiffAt_circles {f : X → Circles n} {x : X}
    (hf : ContMDiffAt I 𝓘(ℝ, E2) ∞ (fun y => (f y).1) x) : ContMDiffAt I (𝓡 1) ∞ f x := by
  rw [contMDiffAt_iff_target]
  refine ⟨IsInducing.subtypeVal.continuousAt_iff.2 hf.continuousAt, ?_⟩
  have c0 := contDiff_c2 0
  have c1 := contDiff_c2 1
  have hp : ContDiff ℝ ∞ (fun q : E2 => tco (f x).1 q • eT) := by unfold tco; fun_prop
  exact hp.comp_contMDiffAt hf

theorem mfderiv_circles_coord {f : X → Circles n} {x : X}
    (hf : MDifferentiableAt I (𝓡 1) f x) (w : TangentSpace I x) :
    WithLp.ofLp (mfderiv I (𝓡 1) f x w : E1) 0 =
      ((f x).1 0 - cx (f x).1) *
        WithLp.ofLp (mfderiv I 𝓘(ℝ, E2) (fun y => (f y).1) x w : E2) 1 -
      (f x).1 1 * WithLp.ofLp (mfderiv I 𝓘(ℝ, E2) (fun y => (f y).1) x w : E2) 0 := by
  have hv : MDifferentiableAt (𝓡 1) 𝓘(ℝ, E2) (Subtype.val : Circles n → E2) (f x) :=
    (isSmoothEmbedding_val.contMDiff (f x)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp_apply (I' := 𝓡 1) x hv hf w
  have key := areaForm_eq (f x) (mfderiv I (𝓡 1) f x w)
  unfold areaForm at key
  rw [← key]
  change _ = _ * WithLp.ofLp (mfderiv I 𝓘(ℝ, E2) (Subtype.val ∘ f) x w) 1 -
    _ * WithLp.ofLp (mfderiv I 𝓘(ℝ, E2) (Subtype.val ∘ f) x w) 0
  rw [hc]
  rfl

def lineBasis {V : Type*} [AddCommGroup V] [Module ℝ V] (hV : finrank ℝ V = 1) (v : V)
    (hv : v ≠ 0) : Basis (Fin 1) ℝ V :=
  haveI : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hV
  basisOfLinearIndependentOfCardEqFinrank' (fun _ => v) (linearIndependent_unique_iff.2 hv)
    (by rw [Fintype.card_fin, hV])

theorem lineBasis_apply {V : Type*} [AddCommGroup V] [Module ℝ V] (hV : finrank ℝ V = 1)
    (v : V) (hv : v ≠ 0) (j : Fin 1) : lineBasis hV v hv j = v := by
  simp [lineBasis, basisOfLinearIndependentOfCardEqFinrank', Basis.mk_apply]

theorem orientation_iff (y : Circles n) (b : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) y)) :
    (b.orientation = (sigmaCircles n).orientation.toFun y ↔ 0 < WithLp.ofLp (b 0 : E1) 0) ∧
      (b.orientation = -(sigmaCircles n).orientation.toFun y ↔
        WithLp.ofLp (b 0 : E1) 0 < 0) := by
  have h1 : b.orientation = (sigmaCircles n).orientation.toFun y ↔
      0 < WithLp.ofLp (b 0 : E1) 0 := orientation_eq_stdT_iff y b
  refine ⟨h1, ?_⟩
  have hne : WithLp.ofLp (b 0 : E1) 0 ≠ 0 := fun h => b.ne_zero 0 (ext1 (by rw [h]; rfl))
  have := Module.Finite.of_basis b
  have h2 := Orientation.eq_or_eq_neg b.orientation ((sigmaCircles n).orientation.toFun y)
    (Module.finrank_eq_card_basis b).symm
  constructor
  · intro h
    have : ¬ b.orientation = (sigmaCircles n).orientation.toFun y := fun h' =>
      Module.Ray.ne_neg_self _ (h'.symm.trans h)
    rw [h1] at this
    exact lt_of_le_of_ne (not_lt.1 this) hne
  · intro h
    refine h2.resolve_left fun h' => ?_
    exact absurd (h1.1 h') (not_lt.2 h.le)

theorem norm_eq_abs_coord (y : E1) : ‖y‖ = |y 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]

theorem sq_sphere (u : S0) : (u : E1) 0 ^ 2 = 1 := by
  have h := norm_eq_abs_coord (u : E1)
  rw [norm_eq_of_mem_sphere u] at h
  rw [← sq_abs, ← h, one_pow]

theorem fderiv_eq_of_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E2}
    {x v : E} {d : E2} (hF : DifferentiableAt ℝ F x)
    (h : HasDerivAt (fun t : ℝ => F (x + t • v)) d 0) : fderiv ℝ F x v = d := by
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  exact (hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).unique h

def sAmb (z : E1 × E1) : E2 :=
  (3 + z.1 0 * Real.cos (z.2 0 / 2)) • eX + Real.sin (z.2 0 / 2) • eY

theorem contDiff_sAmb : ContDiff ℝ ∞ sAmb := by
  have h0 := contDiff_c1
  unfold sAmb
  fun_prop

theorem sAmb_mem (p : S0 × E1) : sAmb ((p.1 : E1), p.2) ∈ circlesSet 1 := by
  refine mem_circlesSet_iff.2 ⟨1, le_rfl, le_rfl, ?_⟩
  have hu := sq_sphere p.1
  have hc := Real.cos_sq_add_sin_sq (p.2 0 / 2)
  simp only [sAmb, PiLp.add_apply, PiLp.smul_apply, eX_zero, eY_zero, eX_one, eY_one,
    smul_eq_mul]
  push_cast
  linear_combination (Real.cos (p.2 0 / 2)) ^ 2 * hu + hc

def sMap (p : S0 × E1) : Circles 1 := ⟨sAmb ((p.1 : E1), p.2), sAmb_mem p⟩

theorem contMDiff_inclS :
    ContMDiff ((𝓡 0).prod (𝓡 1)) 𝓘(ℝ, E1 × E1) ∞ (fun q : S0 × E1 => ((q.1 : E1), q.2)) :=
  (contMDiff_coe_sphere.comp contMDiff_fst).prodMk_space contMDiff_snd

theorem contMDiff_sMap : ContMDiff ((𝓡 0).prod (𝓡 1)) (𝓡 1) ∞ sMap := fun p =>
  contMDiffAt_circles ((contDiff_sAmb.comp_contMDiff contMDiff_inclS) p)

theorem sAmb_deriv (z w : E1 × E1) (hw : w.1 = 0) :
    fderiv ℝ sAmb z w = (-(z.1 0 * Real.sin (z.2 0 / 2) * (w.2 0 / 2))) • eX +
      (Real.cos (z.2 0 / 2) * (w.2 0 / 2)) • eY := by
  refine fderiv_eq_of_curve (contDiff_sAmb.differentiable (by simp) z) ?_
  have hw1 : ∀ t : ℝ, (z + t • w).1 0 = z.1 0 := fun t => by simp [hw]
  have hw2 : ∀ t : ℝ, (z + t • w).2 0 / 2 = z.2 0 / 2 + t * (w.2 0 / 2) := fun t => by
    simp; ring
  have ha : HasDerivAt (fun t : ℝ => z.2 0 / 2 + t * (w.2 0 / 2)) (w.2 0 / 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w.2 0 / 2)).const_add (z.2 0 / 2)
  have hc := ((Real.hasDerivAt_cos _).comp 0 ha).const_mul (z.1 0)
  have hs := (Real.hasDerivAt_sin _).comp 0 ha
  have := ((hc.const_add 3).smul_const eX).add (hs.smul_const eY)
  simp only [zero_mul, add_zero, Function.comp_def] at this
  have hf : (fun t : ℝ => sAmb (z + t • w)) =
      (fun y => (3 + z.1 0 * Real.cos (z.2 0 / 2 + y * (w.2 0 / 2))) • eX) + fun y =>
        Real.sin (z.2 0 / 2 + y * (w.2 0 / 2)) • eY := funext fun t => by
    simp only [sAmb, hw1, hw2, Pi.add_apply]
  rw [hf]
  refine this.congr_deriv (ext2 ?_ ?_) <;> simp; ring

theorem mfderiv_sMap_coord (p : S0 × E1) (w : TangentSpace ((𝓡 0).prod (𝓡 1)) p) :
    WithLp.ofLp (mfderiv ((𝓡 0).prod (𝓡 1)) (𝓡 1) sMap p w : E1) 0 =
      (p.1 : E1) 0 * ((w.2 : E1) 0 / 2) := by
  have hd := (contMDiff_sMap p).mdifferentiableAt (by simp)
  rw [mfderiv_circles_coord hd]
  have hi := (contMDiff_inclS p).mdifferentiableAt (n := ∞) (by simp)
  have hA := (contDiff_sAmb.differentiable (by simp) ((p.1 : E1), p.2)).mdifferentiableAt
  have hD : (mfderiv ((𝓡 0).prod (𝓡 1)) 𝓘(ℝ, E2) (fun q => (sMap q).1) p w : E2) =
      (-((p.1 : E1) 0 * Real.sin (p.2 0 / 2) * ((w.2 : E1) 0 / 2))) • eX +
        (Real.cos (p.2 0 / 2) * ((w.2 : E1) 0 / 2)) • eY := by
    have := mfderiv_comp_apply p hA hi w
    rw [mfderiv_inclS, mfderiv_eq_fderiv] at this
    exact this.trans (sAmb_deriv _ _ rfl)
  rw [hD]
  have hu := sq_sphere p.1
  have hc := Real.cos_sq_add_sin_sq (p.2 0 / 2)
  have hcx : cx (sMap p).1 = 3 := by
    refine (cx_eq_of (k := 1) ?_).trans (by norm_num)
    have := (mem_circlesSet_iff.1 (sMap p).2)
    obtain ⟨k, hk1, hk2, hk⟩ := this
    obtain rfl : k = 1 := le_antisymm hk2 hk1
    push_cast at hk ⊢
    exact hk
  rw [hcx]
  simp only [sMap, sAmb, PiLp.add_apply, PiLp.smul_apply, eX_zero, eY_zero, eX_one, eY_one,
    smul_eq_mul]
  linear_combination ((p.1 : E1) 0 * ((w.2 : E1) 0 / 2)) * hc

theorem abs_le_of_mem_closedBall {y : E1} (hy : y ∈ closedBall (0 : E1) 1) : |y 0| ≤ 1 := by
  rw [mem_closedBall_zero_iff, norm_eq_abs_coord] at hy
  exact hy

theorem half_mem_Icc {y : ℝ} (hy : |y| ≤ 1) : y / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  have := Real.two_le_pi
  rw [abs_le] at hy
  constructor <;> linarith

theorem sMap_injOn : InjOn sMap (univ ×ˢ closedBall (0 : E1) 1) := by
  intro p hp q hq h
  have h' := congrArg Subtype.val h
  have h0 := congrArg (fun v : E2 => v 0) h'
  have h1 := congrArg (fun v : E2 => v 1) h'
  simp only [sMap, sAmb, PiLp.add_apply, PiLp.smul_apply, eX_zero, eY_zero, eX_one, eY_one,
    smul_eq_mul] at h0 h1
  norm_num at h0 h1
  have hp2 := half_mem_Icc (abs_le_of_mem_closedBall hp.2)
  have hq2 := half_mem_Icc (abs_le_of_mem_closedBall hq.2)
  have hy : p.2 0 = q.2 0 := by
    have := Real.injOn_sin hp2 hq2 h1
    linarith
  have hc : 0 < Real.cos (p.2 0 / 2) := Real.cos_pos_of_mem_Ioo (by
    have := Real.two_le_pi
    have h := abs_le_of_mem_closedBall hp.2
    rw [abs_le] at h
    constructor <;> linarith)
  rw [hy] at h0 hc
  have hu : (p.1 : E1) 0 = (q.1 : E1) 0 := mul_right_cancel₀ hc.ne' h0
  exact Prod.ext (Subtype.ext (ext1 hu)) (ext1 hy)

theorem finrank_tangent (y : Circles n) : finrank ℝ (TangentSpace (𝓡 1) y) = 1 :=
  finrank_euclideanSpace_fin

theorem sMap_reverses (p : S0 × E1)
    (b : Basis (Fin 1) ℝ (TangentSpace ((𝓡 0).prod (𝓡 1)) p)) :
    ∃ b' : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) (sMap p)),
      (∀ j, b' j = mfderiv ((𝓡 0).prod (𝓡 1)) (𝓡 1) sMap p (b j)) ∧
      (0 < (mfderiv ((𝓡 0).prod (𝓡 1)) 𝓘(ℝ, E1 × E1)
          (fun q : S0 × E1 => ((q.1 : E1), q.2)) p (b 0)).1 0 * (0 : E1) 0 -
        (mfderiv ((𝓡 0).prod (𝓡 1)) 𝓘(ℝ, E1 × E1)
          (fun q : S0 × E1 => ((q.1 : E1), q.2)) p (b 0)).2 0 * (p.1 : E1) 0 ↔
        b'.orientation = -(sigmaCircles 1).orientation.toFun (sMap p)) := by
  set w := b 0 with hwdef
  have hw2 : (w.2 : E1) 0 ≠ 0 := fun h => b.ne_zero 0 (Prod.ext
    (Subsingleton.elim (w.1 : E0) 0) (ext1 (by rw [← hwdef, h]; rfl)))
  have hu : (p.1 : E1) 0 ≠ 0 := fun h => by
    have := sq_sphere p.1
    rw [h] at this
    norm_num at this
  set D := mfderiv ((𝓡 0).prod (𝓡 1)) (𝓡 1) sMap p w with hD
  have hD0 : WithLp.ofLp (D : E1) 0 = (p.1 : E1) 0 * ((w.2 : E1) 0 / 2) :=
    mfderiv_sMap_coord p w
  have hDne : D ≠ 0 := fun h => by
    rw [h] at hD0
    have : (p.1 : E1) 0 * ((w.2 : E1) 0 / 2) ≠ 0 := mul_ne_zero hu (by positivity)
    exact this (hD0.symm.trans rfl)
  refine ⟨lineBasis (finrank_tangent _) D hDne, fun j => ?_, ?_⟩
  · rw [lineBasis_apply, Subsingleton.elim j 0]
  · rw [(orientation_iff _ _).2, lineBasis_apply, hD0, mfderiv_inclS]
    simp only [PiLp.zero_apply, mul_zero, zero_sub]
    constructor <;> intro h <;> nlinarith

theorem fact_eq_zero (m : ℕ) [hm : Fact (finrank ℝ E1 = m + 1)] : m = 0 := by
  have := hm.out
  rw [finrank_euclideanSpace_fin] at this
  omega

def attS : Set (Circles 1) := range fun u : S0 => sMap (u, 0)

theorem circ1 (q : Circles 1) : (q.1 0 - 3) ^ 2 + q.1 1 ^ 2 = 1 := by
  obtain ⟨k, hk1, hk2, hk⟩ := mem_circlesSet_iff.1 q.2
  obtain rfl : k = 1 := le_antisymm hk2 hk1
  simpa using hk

theorem cx_of {p : E2} (k : ℕ) (h : (p 0 - 3 * k) ^ 2 + p 1 ^ 2 = 1) : cx p = 3 * k := by
  have := cx_eq_of (q := p) (k := (k : ℤ)) (by push_cast; exact h)
  rw [this]; push_cast; ring

def sqAmb (c : ℝ) (q : E2) : E2 :=
  (c + (q 0 - 3) ^ 2 - q 1 ^ 2) • eX + (2 * ((q 0 - 3) * q 1)) • eY

theorem contDiff_sqAmb (c : ℝ) : ContDiff ℝ ∞ (sqAmb c) := by
  have c0 := contDiff_c2 0
  have c1 := contDiff_c2 1
  unfold sqAmb
  fun_prop

theorem sqAmb_circ (q : Circles 1) (k : ℕ) :
    ((sqAmb (3 * k) q.1) 0 - 3 * k) ^ 2 + (sqAmb (3 * k) q.1) 1 ^ 2 = 1 := by
  have h := circ1 q
  simp only [sqAmb, PiLp.add_apply, PiLp.smul_apply, eX_zero, eY_zero, eX_one, eY_one,
    smul_eq_mul]
  linear_combination ((q.1 0 - 3) ^ 2 + q.1 1 ^ 2 + 1) * h

def br (k : ℕ) (hk : 1 ≤ k ∧ k ≤ 2) (q : Circles 1) : Circles 2 :=
  ⟨sqAmb (3 * k) q.1, mem_circlesSet_iff.2 ⟨k, hk.1, hk.2, sqAmb_circ q k⟩⟩

theorem contMDiff_br (k : ℕ) (hk : 1 ≤ k ∧ k ≤ 2) : ContMDiff (𝓡 1) (𝓡 1) ∞ (br k hk) :=
  fun q => contMDiffAt_circles
    (((contDiff_sqAmb _).comp_contMDiff (isSmoothEmbedding_val.contMDiff (n := ∞))) q)

theorem sqAmb_deriv (c : ℝ) (q V : E2) :
    fderiv ℝ (sqAmb c) q V = (2 * (q 0 - 3) * V 0 - 2 * q 1 * V 1) • eX +
      (2 * (V 0 * q 1 + (q 0 - 3) * V 1)) • eY := by
  refine fderiv_eq_of_curve ((contDiff_sqAmb c).differentiable (by simp) q) ?_
  have ha : HasDerivAt (fun t : ℝ => q 0 - 3 + t * V 0) (V 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (V 0)).const_add (q 0 - 3)
  have hb : HasDerivAt (fun t : ℝ => q 1 + t * V 1) (V 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (V 1)).const_add (q 1)
  have hX := ((ha.pow 2).sub (hb.pow 2)).const_add c
  have hY := (ha.mul hb).const_mul 2
  have := (hX.smul_const eX).add (hY.smul_const eY)
  have hf : (fun t : ℝ => sqAmb c (q + t • V)) =
      (fun t => (c + ((q 0 - 3 + t * V 0) ^ 2 - (q 1 + t * V 1) ^ 2)) • eX) +
        fun t => (2 * ((q 0 - 3 + t * V 0) * (q 1 + t * V 1))) • eY := funext fun t => by
    simp only [sqAmb, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Pi.add_apply]
    congr 2 <;> ring
  rw [hf]
  refine this.congr_deriv (ext2 ?_ ?_) <;> simp

theorem mfderiv_br_coord (k : ℕ) (hk : 1 ≤ k ∧ k ≤ 2) (q : Circles 1)
    (w : TangentSpace (𝓡 1) q) :
    WithLp.ofLp (mfderiv (𝓡 1) (𝓡 1) (br k hk) q w : E1) 0 = 2 * WithLp.ofLp (w : E1) 0 := by
  have hd := (contMDiff_br k hk q).mdifferentiableAt (by simp)
  rw [mfderiv_circles_coord hd]
  have hv : MDifferentiableAt (𝓡 1) 𝓘(ℝ, E2) (Subtype.val : Circles 1 → E2) q :=
    (isSmoothEmbedding_val.contMDiff (n := ∞) q).mdifferentiableAt (by simp)
  have hA := ((contDiff_sqAmb (3 * k)).differentiable (by simp) q.1).mdifferentiableAt
  have hcq : cx q.1 = 3 := by
    have := cx_of (p := q.1) 1 (by simpa using circ1 q)
    simpa using this
  have hD : (mfderiv (𝓡 1) 𝓘(ℝ, E2) (fun r => (br k hk r).1) q w : E2) =
      fderiv ℝ (sqAmb (3 * k)) q.1
        (WithLp.ofLp (w : E1) 0 • ((-q.1 1) • eX + (q.1 0 - 3) • eY)) := by
    have := mfderiv_comp_apply q hA hv w
    have h2 : (mfderiv (𝓡 1) 𝓘(ℝ, E2) (Subtype.val : Circles 1 → E2) q w : E2) =
        WithLp.ofLp (w : E1) 0 • ((-q.1 1) • eX + (q.1 0 - 3) • eY) := by
      rw [← hcq]; exact mfderiv_val q w
    rw [mfderiv_eq_fderiv, h2] at this
    exact this
  have hcb : cx (br k hk q).1 = 3 * k := cx_of k (sqAmb_circ q k)
  rw [hD, sqAmb_deriv, hcb]
  have h := circ1 q
  simp only [br, sqAmb, PiLp.add_apply, PiLp.smul_apply, eX_zero, eY_zero, eX_one, eY_one,
    smul_eq_mul]
  linear_combination (2 * WithLp.ofLp (w : E1) 0 * ((q.1 0 - 3) ^ 2 + q.1 1 ^ 2 + 1)) * h

theorem sphere_cases (u : S0) : (u : E1) 0 = 1 ∨ (u : E1) 0 = -1 := by
  have h := sq_sphere u
  have : ((u : E1) 0 - 1) * ((u : E1) 0 + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h1 | h1
  · left; linarith
  · right; linarith

def negS (u : S0) : S0 := ⟨-(u : E1), by
  rw [mem_sphere_zero_iff_norm, norm_neg, ← mem_sphere_zero_iff_norm]; exact u.2⟩

@[simp] theorem negS_coe (u : S0) : (negS u : E1) = -(u : E1) := rfl

theorem negS_negS (u : S0) : negS (negS u) = u := Subtype.ext (neg_neg _)

theorem sign_mul {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (v : S0) :
    ε * (v : E1) 0 = 1 ∨ ε * (v : E1) 0 = -1 := by
  rcases hε with rfl | rfl <;> rcases sphere_cases v with h | h <;> rw [h] <;> norm_num

def hAmb (ε : ℝ) (z : E1 × E1) : E2 :=
  (9 / 2 - 3 / 2 * (ε * z.2 0) + Real.cos (z.1 0)) • eX + (z.2 0 * Real.sin (z.1 0)) • eY

theorem contDiff_hAmb (ε : ℝ) : ContDiff ℝ ∞ (hAmb ε) := by
  have h0 := contDiff_c1
  unfold hAmb
  fun_prop

theorem hAmb_circ {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (p : E1 × S0) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ∧ 9 / 2 - 3 / 2 * (ε * (p.2 : E1) 0) = 3 * k ∧
      ((hAmb ε (p.1, p.2)) 0 - 3 * k) ^ 2 + (hAmb ε (p.1, p.2)) 1 ^ 2 = 1 := by
  have hc := Real.cos_sq_add_sin_sq (p.1 0)
  have hv := sq_sphere p.2
  rcases sign_mul hε p.2 with h | h
  · refine ⟨1, le_rfl, by norm_num, by rw [h]; norm_num, ?_⟩
    simp only [hAmb, PiLp.add_apply, PiLp.smul_apply, eX_zero, eY_zero, eX_one, eY_one,
      smul_eq_mul, h]
    push_cast
    linear_combination hc + Real.sin (p.1 0) ^ 2 * hv
  · refine ⟨2, by norm_num, le_rfl, by rw [h]; norm_num, ?_⟩
    simp only [hAmb, PiLp.add_apply, PiLp.smul_apply, eX_zero, eY_zero, eX_one, eY_one,
      smul_eq_mul, h]
    push_cast
    linear_combination hc + Real.sin (p.1 0) ^ 2 * hv

def handleMap (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (p : E1 × S0) : Circles 2 :=
  ⟨hAmb ε (p.1, p.2), by
    obtain ⟨k, hk1, hk2, -, hk⟩ := hAmb_circ hε p
    exact mem_circlesSet_iff.2 ⟨k, hk1, hk2, hk⟩⟩

abbrev hMap : E1 × S0 → Circles 2 := handleMap 1 (Or.inl rfl)

abbrev hMapRev : E1 × S0 → Circles 2 := handleMap (-1) (Or.inr rfl)

theorem hMapRev_eq (p : E1 × S0) : hMapRev p = hMap (-p.1, negS p.2) := by
  refine Subtype.ext (ext2 ?_ ?_) <;>
    simp [handleMap, hAmb, Real.cos_neg, Real.sin_neg]

theorem cx_handleMap {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (p : E1 × S0) :
    cx (handleMap ε hε p).1 = 9 / 2 - 3 / 2 * (ε * (p.2 : E1) 0) := by
  obtain ⟨k, -, -, hk', hk⟩ := hAmb_circ hε p
  rw [hk']
  exact cx_of k hk

theorem contMDiff_inclH :
    ContMDiff ((𝓡 1).prod (𝓡 0)) 𝓘(ℝ, E1 × E1) ∞ (fun q : E1 × S0 => (q.1, (q.2 : E1))) :=
  contMDiff_fst.prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd)

theorem contMDiff_handleMap {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ContMDiff ((𝓡 1).prod (𝓡 0)) (𝓡 1) ∞ (handleMap ε hε) := fun p =>
  contMDiffAt_circles (((contDiff_hAmb ε).comp_contMDiff contMDiff_inclH) p)

theorem hAmb_deriv (ε : ℝ) (z w : E1 × E1) (hw : w.2 = 0) :
    fderiv ℝ (hAmb ε) z w = (-(Real.sin (z.1 0) * w.1 0)) • eX +
      (z.2 0 * (Real.cos (z.1 0) * w.1 0)) • eY := by
  refine fderiv_eq_of_curve ((contDiff_hAmb ε).differentiable (by simp) z) ?_
  have hw1 : ∀ t : ℝ, (z + t • w).1 0 = z.1 0 + t * w.1 0 := fun t => by simp
  have hw2 : ∀ t : ℝ, (z + t • w).2 0 = z.2 0 := fun t => by simp [hw]
  have ha : HasDerivAt (fun t : ℝ => z.1 0 + t * w.1 0) (w.1 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w.1 0)).const_add (z.1 0)
  have hc := (Real.hasDerivAt_cos _).comp 0 ha
  have hs := ((Real.hasDerivAt_sin _).comp 0 ha).const_mul (z.2 0)
  have := ((hc.const_add (9 / 2 - 3 / 2 * (ε * z.2 0))).smul_const eX).add (hs.smul_const eY)
  simp only [zero_mul, add_zero, Function.comp_def] at this
  have hf : (fun t : ℝ => hAmb ε (z + t • w)) =
      (fun y => (9 / 2 - 3 / 2 * (ε * z.2 0) + Real.cos (z.1 0 + y * w.1 0)) • eX) + fun y =>
        (z.2 0 * Real.sin (z.1 0 + y * w.1 0)) • eY := funext fun t => by
    simp only [hAmb, hw1, hw2, Pi.add_apply]
  rw [hf]
  refine this.congr_deriv (ext2 ?_ ?_) <;> simp

theorem mfderiv_handleMap_coord {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (p : E1 × S0)
    (w : TangentSpace ((𝓡 1).prod (𝓡 0)) p) :
    WithLp.ofLp (mfderiv ((𝓡 1).prod (𝓡 0)) (𝓡 1) (handleMap ε hε) p w : E1) 0 =
      (p.2 : E1) 0 * WithLp.ofLp (w.1 : E1) 0 := by
  have hd := (contMDiff_handleMap hε p).mdifferentiableAt (by simp)
  rw [mfderiv_circles_coord hd]
  have hi := (contMDiff_inclH p).mdifferentiableAt (n := ∞) (by simp)
  have hA := ((contDiff_hAmb ε).differentiable (by simp) (p.1, (p.2 : E1))).mdifferentiableAt
  have hD : (mfderiv ((𝓡 1).prod (𝓡 0)) 𝓘(ℝ, E2) (fun q => (handleMap ε hε q).1) p w : E2) =
      (-(Real.sin (p.1 0) * WithLp.ofLp (w.1 : E1) 0)) • eX +
        ((p.2 : E1) 0 * (Real.cos (p.1 0) * WithLp.ofLp (w.1 : E1) 0)) • eY := by
    have := mfderiv_comp_apply p hA hi w
    rw [mfderiv_inclH, mfderiv_eq_fderiv] at this
    exact this.trans (hAmb_deriv _ _ _ rfl)
  rw [hD, cx_handleMap]
  have hu := sq_sphere p.2
  have hc := Real.cos_sq_add_sin_sq (p.1 0)
  simp only [handleMap, hAmb, PiLp.add_apply, PiLp.smul_apply, eX_zero, eY_zero, eX_one, eY_one,
    smul_eq_mul]
  linear_combination ((p.2 : E1) 0 * WithLp.ofLp (w.1 : E1) 0) * hc

theorem handleMap_preserves {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (q : E1 × S0)
    (b : Basis (Fin 1) ℝ (TangentSpace ((𝓡 1).prod (𝓡 0)) q)) :
    ∃ b' : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) (handleMap ε hε q)),
      (∀ j, b' j = mfderiv ((𝓡 1).prod (𝓡 0)) (𝓡 1) (handleMap ε hε) q (b j)) ∧
      (0 < (mfderiv ((𝓡 1).prod (𝓡 0)) 𝓘(ℝ, E1 × E1)
          (fun q : E1 × S0 => (q.1, (q.2 : E1))) q (b 0)).1 0 * (q.2 : E1) 0 -
        (mfderiv ((𝓡 1).prod (𝓡 0)) 𝓘(ℝ, E1 × E1)
          (fun q : E1 × S0 => (q.1, (q.2 : E1))) q (b 0)).2 0 * (0 : E1) 0 ↔
        b'.orientation = (sigmaCircles 2).orientation.toFun (handleMap ε hε q)) := by
  set w := b 0 with hwdef
  have hw1 : WithLp.ofLp (w.1 : E1) 0 ≠ 0 := fun h => b.ne_zero 0 (Prod.ext
    (ext1 (by rw [← hwdef, h]; rfl)) (Subsingleton.elim (w.2 : E0) 0))
  have hu : (q.2 : E1) 0 ≠ 0 := fun h => by
    have := sq_sphere q.2
    rw [h] at this
    norm_num at this
  set D := mfderiv ((𝓡 1).prod (𝓡 0)) (𝓡 1) (handleMap ε hε) q w with hD
  have hD0 : WithLp.ofLp (D : E1) 0 = (q.2 : E1) 0 * WithLp.ofLp (w.1 : E1) 0 :=
    mfderiv_handleMap_coord hε q w
  have hDne : D ≠ 0 := fun h => by
    rw [h] at hD0
    exact mul_ne_zero hu hw1 (hD0.symm.trans rfl)
  refine ⟨lineBasis (finrank_tangent _) D hDne, fun j => ?_, ?_⟩
  · rw [lineBasis_apply, Subsingleton.elim j 0]
  · rw [(orientation_iff _ _).1, lineBasis_apply, hD0, mfderiv_inclH]
    simp only [PiLp.zero_apply, mul_zero, sub_zero]
    rw [mul_comm]

theorem handleMap_injOn {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    InjOn (handleMap ε hε) (ball (0 : E1) 1 ×ˢ univ) := by
  intro p hp q hq h
  have h' := congrArg Subtype.val h
  have h0 := congrArg (fun v : E2 => v 0) h'
  have h1 := congrArg (fun v : E2 => v 1) h'
  simp only [handleMap, hAmb, PiLp.add_apply, PiLp.smul_apply, eX_zero, eY_zero, eX_one,
    eY_one, smul_eq_mul] at h0 h1
  norm_num at h0 h1
  have cp1 := Real.cos_le_one (p.1 0)
  have cp2 := Real.neg_one_le_cos (p.1 0)
  have cq1 := Real.cos_le_one (q.1 0)
  have cq2 := Real.neg_one_le_cos (q.1 0)
  have hv : (p.2 : E1) 0 = (q.2 : E1) 0 := by
    rcases hε with rfl | rfl <;> rcases sphere_cases p.2 with a | a <;>
      rcases sphere_cases q.2 with b | b <;> rw [a, b] at h0 ⊢ <;> linarith
  rw [hv] at h1
  have hne : (q.2 : E1) 0 ≠ 0 := by rcases sphere_cases q.2 with b | b <;> rw [b] <;> norm_num
  have hs : Real.sin (p.1 0) = Real.sin (q.1 0) := mul_left_cancel₀ hne h1
  have hpb : |p.1 0| ≤ 1 := by
    have := hp.1; rw [mem_ball_zero_iff, norm_eq_abs_coord] at this; exact this.le
  have hqb : |q.1 0| ≤ 1 := by
    have := hq.1; rw [mem_ball_zero_iff, norm_eq_abs_coord] at this; exact this.le
  have hmem : ∀ y : ℝ, |y| ≤ 1 → y ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := fun y hy => by
    have := Real.two_le_pi
    rw [abs_le] at hy
    constructor <;> linarith
  have hx := Real.injOn_sin (hmem _ hpb) (hmem _ hqb) hs
  exact Prod.ext (ext1 hx) (Subtype.ext (ext1 hv))

theorem image_hMapRev :
    hMapRev '' (ball (0 : E1) 1 ×ˢ univ) = hMap '' (ball (0 : E1) 1 ×ˢ univ) := by
  have hb : ∀ x : E1, x ∈ ball (0 : E1) 1 → -x ∈ ball (0 : E1) 1 := fun x hx => by
    rwa [mem_ball_zero_iff, norm_neg, ← mem_ball_zero_iff]
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(-p.1, negS p.2), ⟨hb _ hp.1, mem_univ _⟩, (hMapRev_eq p).symm⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(-p.1, negS p.2), ⟨hb _ hp.1, mem_univ _⟩, ?_⟩
    rw [hMapRev_eq]
    simp only [neg_neg, negS_negS]

def tMap (q : Circles 1) : Circles 2 :=
  if 0 < q.1 1 then br 1 ⟨le_rfl, by norm_num⟩ q else br 2 ⟨by norm_num, le_rfl⟩ q

theorem continuous_y : Continuous fun r : Circles 1 => r.1 1 :=
  (contDiff_c2 1).continuous.comp continuous_subtype_val

theorem tMap_local (q : Circles 1) (h : q.1 1 ≠ 0) :
    ∃ k, ∃ hk : 1 ≤ k ∧ k ≤ 2, tMap =ᶠ[𝓝 q] br k hk := by
  rcases h.lt_or_gt with h | h
  · refine ⟨2, ⟨by norm_num, le_rfl⟩, ?_⟩
    filter_upwards [(isOpen_lt continuous_y continuous_const).mem_nhds h] with r hr
    exact if_neg (not_lt.2 (le_of_lt hr))
  · refine ⟨1, ⟨le_rfl, by norm_num⟩, ?_⟩
    filter_upwards [(isOpen_lt continuous_const continuous_y).mem_nhds h] with r hr
    exact if_pos hr

def uPos : S0 := ⟨eT, by rw [mem_sphere_zero_iff_norm, norm_eq_abs_coord, eT_zero, abs_one]⟩

def uNeg : S0 := ⟨-eT, by
  rw [mem_sphere_zero_iff_norm, norm_eq_abs_coord, PiLp.neg_apply, eT_zero, abs_neg, abs_one]⟩

theorem uPos_zero : (uPos : E1) 0 = 1 := eT_zero

theorem uNeg_zero : (uNeg : E1) 0 = -1 := by simp [uNeg]

theorem y_ne_of_mem {q : Circles 1} (hq : q ∈ attSᶜ) : q.1 1 ≠ 0 := by
  intro h0
  apply hq
  have h := circ1 q
  rw [h0] at h
  have : (q.1 0 - 3 - 1) * (q.1 0 - 3 + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h1 | h1
  · refine ⟨uPos, Subtype.ext (ext2 ?_ ?_)⟩ <;>
      (simp [sMap, sAmb, uPos_zero, h0]; try linarith)
  · refine ⟨uNeg, Subtype.ext (ext2 ?_ ?_)⟩ <;>
      (simp [sMap, sAmb, uNeg_zero, h0]; try linarith)

theorem mem_of_y_ne {q : Circles 1} (h : q.1 1 ≠ 0) : q ∈ attSᶜ := by
  rintro ⟨x, rfl⟩
  apply h
  simp [sMap, sAmb]

theorem tMap_contMDiffOn : ContMDiffOn (𝓡 1) (𝓡 1) ∞ tMap attSᶜ := fun q hq => by
  obtain ⟨k, hk, he⟩ := tMap_local q (y_ne_of_mem hq)
  exact ((contMDiff_br k hk q).congr_of_eventuallyEq he).contMDiffWithinAt

theorem tMap_injOn : InjOn tMap attSᶜ := by
  intro p hp q hq h
  have hp0 := y_ne_of_mem hp
  have hq0 := y_ne_of_mem hq
  have cp := circ1 p
  have cq := circ1 q
  have key : ∀ (k : ℕ) (hk : 1 ≤ k ∧ k ≤ 2), br k hk p = br k hk q →
      0 < p.1 1 * q.1 1 → p = q := by
    intro k hk e hpq
    have h' := congrArg Subtype.val e
    have h0 := congrArg (fun v : E2 => v 0) h'
    have h1 := congrArg (fun v : E2 => v 1) h'
    simp only [br, sqAmb, PiLp.add_apply, PiLp.smul_apply, eX_zero, eY_zero, eX_one, eY_one,
      smul_eq_mul] at h0 h1
    norm_num at h0 h1
    have hy2 : p.1 1 ^ 2 = q.1 1 ^ 2 := by nlinarith
    have hy : p.1 1 = q.1 1 := by
      have : (p.1 1 - q.1 1) * (p.1 1 + q.1 1) = 0 := by linear_combination hy2
      rcases mul_eq_zero.1 this with e1 | e1
      · linarith
      · nlinarith
    rw [hy] at h1
    have hx : p.1 0 - 3 = q.1 0 - 3 := mul_right_cancel₀ hq0 (by linarith)
    exact Subtype.ext (ext2 (by linarith) hy)
  rcases hp0.lt_or_gt with a | a <;> rcases hq0.lt_or_gt with b | b
  · rw [tMap, tMap, if_neg (not_lt.2 a.le), if_neg (not_lt.2 b.le)] at h
    exact key 2 _ h (mul_pos_of_neg_of_neg a b)
  · rw [tMap, tMap, if_neg (not_lt.2 a.le), if_pos b] at h
    have := congrArg (fun v : Circles 2 => v.1 0) h
    simp only [br, sqAmb, PiLp.add_apply, PiLp.smul_apply, eX_zero, eY_zero,
      smul_eq_mul] at this
    norm_num at this
    nlinarith
  · rw [tMap, tMap, if_pos a, if_neg (not_lt.2 b.le)] at h
    have := congrArg (fun v : Circles 2 => v.1 0) h
    simp only [br, sqAmb, PiLp.add_apply, PiLp.smul_apply, eX_zero, eY_zero,
      smul_eq_mul] at this
    norm_num at this
    nlinarith
  · rw [tMap, tMap, if_pos a, if_pos b] at h
    exact key 1 _ h (mul_pos a b)

theorem tMap_preserves (x : Circles 1) (hx : x ∈ attSᶜ)
    (b : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) x)) :
    ∃ b' : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) (tMap x)),
      (∀ j, b' j = mfderiv (𝓡 1) (𝓡 1) tMap x (b j)) ∧
      (b.orientation = (sigmaCircles 1).orientation.toFun x ↔
        b'.orientation = (sigmaCircles 2).orientation.toFun (tMap x)) := by
  obtain ⟨k, hk, he⟩ := tMap_local x (y_ne_of_mem hx)
  set D := mfderiv (𝓡 1) (𝓡 1) tMap x (b 0) with hD
  have hD0 : WithLp.ofLp (D : E1) 0 = 2 * WithLp.ofLp (b 0 : E1) 0 := by
    rw [hD, he.mfderiv_eq]
    exact mfderiv_br_coord k hk x (b 0)
  have hb0 : WithLp.ofLp (b 0 : E1) 0 ≠ 0 := fun h => b.ne_zero 0 (ext1 (by rw [h]; rfl))
  have hDne : D ≠ 0 := fun h => by
    rw [h] at hD0
    exact mul_ne_zero two_ne_zero hb0 (hD0.symm.trans rfl)
  refine ⟨lineBasis (finrank_tangent _) D hDne, fun j => ?_, ?_⟩
  · rw [lineBasis_apply, Subsingleton.elim j 0]
  · rw [(orientation_iff _ _).1, (orientation_iff _ _).1, lineBasis_apply, hD0]
    constructor <;> intro h <;> linarith

theorem half_angle (θ : ℝ) : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 ∧
    Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
  have hc := Real.cos_two_mul (θ / 2)
  have hs := Real.sin_two_mul (θ / 2)
  have hp := Real.cos_sq_add_sin_sq (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at hc hs
  exact ⟨by linear_combination hc + hp, hs⟩

theorem sin_half_pos {θ : ℝ} (h : θ ∈ Ioo (0 : ℝ) 1) : 0 < Real.sin (θ / 2) := by
  have := Real.two_le_pi
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2])

theorem tMap_glue (u v : S0) (θ : ℝ) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    tMap (sMap (u, θ • (v : E1))) = hMap (θ • (u : E1), v) := by
  have hs := sin_half_pos hθ
  obtain ⟨hc2, hs2⟩ := half_angle θ
  have hp := Real.cos_sq_add_sin_sq (θ / 2)
  have hy : (sMap (u, θ • (v : E1))).1 1 = (v : E1) 0 * Real.sin (θ / 2) := by
    simp only [sMap, sAmb, PiLp.add_apply, PiLp.smul_apply, eX_one, eY_one, smul_eq_mul]
    rcases sphere_cases v with h | h <;> rw [h] <;> norm_num
    rw [neg_div, Real.sin_neg]
  rcases sphere_cases v with hv | hv
  · rw [tMap, if_pos (by rw [hy, hv]; linarith)]
    rcases sphere_cases u with hu | hu <;>
    · refine Subtype.ext (ext2 ?_ ?_) <;>
        simp only [br, handleMap, sqAmb, hAmb, sMap, sAmb, PiLp.add_apply, PiLp.smul_apply,
          eX_zero, eY_zero, eX_one, eY_one, smul_eq_mul, hu, hv] <;>
        norm_num [neg_div, Real.cos_neg, Real.sin_neg] <;>
        linarith [hc2, hs2]
  · rw [tMap, if_neg (by rw [hy, hv]; linarith)]
    rcases sphere_cases u with hu | hu <;>
    · refine Subtype.ext (ext2 ?_ ?_) <;>
        simp only [br, handleMap, sqAmb, hAmb, sMap, sAmb, PiLp.add_apply, PiLp.smul_apply,
          eX_zero, eY_zero, eX_one, eY_one, smul_eq_mul, hu, hv] <;>
        norm_num [neg_div, Real.cos_neg, Real.sin_neg] <;>
        linarith [hc2, hs2]

theorem sqrt_facts {a b y : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (hy : y ^ 2 = (1 - a) / 2)
    (hy0 : y ≠ 0) : (b / (2 * y)) ^ 2 + y ^ 2 = 1 ∧ (b / (2 * y)) ^ 2 - y ^ 2 = a ∧
      2 * (b / (2 * y) * y) = b := by
  have h2y : 2 * y ≠ 0 := mul_ne_zero two_ne_zero hy0
  have hx : b / (2 * y) * (2 * y) = b := div_mul_cancel₀ _ h2y
  set x := b / (2 * y)
  have ha : 0 < 1 - a := by have := pow_pos (abs_pos.2 hy0) 2; rw [sq_abs] at this; linarith
  have e1 : x ^ 2 * (2 * (1 - a)) = (1 + a) * (1 - a) := by
    have : x ^ 2 * (4 * y ^ 2) = b ^ 2 := by rw [← hx]; ring
    rw [hy] at this
    linear_combination this + hab
  have e2 : x ^ 2 * 2 = 1 + a := mul_right_cancel₀ ha.ne' (by linear_combination e1)
  refine ⟨by linarith, by linarith, by linear_combination hx⟩

theorem tMap_cover : tMap '' attSᶜ ∪ hMap '' (ball 0 1 ×ˢ univ) = univ := by
  refine eq_univ_of_forall fun p => ?_
  obtain ⟨k, hk1, hk2, hk⟩ := mem_circlesSet_iff.1 p.2
  by_cases ha : p.1 0 - 3 * k = 1
  · right
    have hb : p.1 1 = 0 := by nlinarith
    interval_cases k <;> norm_num at ha
    · refine ⟨(0, uPos), ⟨by simp, mem_univ _⟩, Subtype.ext (ext2 ?_ ?_)⟩ <;>
        (simp [handleMap, hAmb, uPos_zero, hb]; try linarith)
    · refine ⟨(0, uNeg), ⟨by simp, mem_univ _⟩, Subtype.ext (ext2 ?_ ?_)⟩ <;>
        (simp [handleMap, hAmb, uNeg_zero, hb]; try linarith)
  · left
    have hlt : p.1 0 - 3 * k < 1 := lt_of_le_of_ne (by nlinarith) ha
    have hs : 0 < √((1 - (p.1 0 - 3 * k)) / 2) := Real.sqrt_pos.2 (by linarith)
    have hsq := Real.sq_sqrt (show 0 ≤ (1 - (p.1 0 - 3 * k)) / 2 by linarith)
    have key : ∀ y : ℝ, y ^ 2 = (1 - (p.1 0 - 3 * k)) / 2 → y ≠ 0 →
        ∃ q : Circles 1, q.1 1 = y ∧ br k ⟨hk1, hk2⟩ q = p := by
      intro y hy hy0
      obtain ⟨f1, f2, f3⟩ := sqrt_facts (a := p.1 0 - 3 * k) (b := p.1 1) hk hy hy0
      refine ⟨⟨(3 + p.1 1 / (2 * y)) • eX + y • eY, mem_circlesSet_iff.2
        ⟨1, le_rfl, le_rfl, by simp; linarith⟩⟩, by simp, Subtype.ext (ext2 ?_ ?_)⟩
      · simp [br, sqAmb]; linarith
      · simp [br, sqAmb]; linarith
    interval_cases k
    · obtain ⟨q, hq1, hq⟩ := key _ hsq hs.ne'
      refine ⟨q, mem_of_y_ne (by rw [hq1]; exact hs.ne'), ?_⟩
      rw [tMap, if_pos (by rw [hq1]; exact hs)]
      exact hq
    · obtain ⟨q, hq1, hq⟩ := key (-√((1 - (p.1 0 - 3 * (2 : ℕ))) / 2)) (by rw [neg_sq, hsq])
        (neg_ne_zero.2 hs.ne')
      refine ⟨q, mem_of_y_ne (by rw [hq1]; exact neg_ne_zero.2 hs.ne'), ?_⟩
      rw [tMap, if_neg (by rw [hq1]; linarith)]
      exact hq

theorem overlap_core {X Y c σ v u : ℝ} (hv : v ^ 2 = 1) (hσ : 0 < σ)
    (hp : c ^ 2 + σ ^ 2 = 1) (hXY : X ^ 2 + Y ^ 2 = 1) (h0 : X ^ 2 - Y ^ 2 = c ^ 2 - σ ^ 2)
    (h1 : 2 * (X * Y) = v * (u * (2 * σ * c))) (hvY : 0 < v * Y) : Y = v * σ ∧ X = u * c := by
  have hY2 : Y ^ 2 = σ ^ 2 := by linarith
  have hY : Y = v * σ := by
    have e : (Y - v * σ) * (Y + v * σ) = 0 := by linear_combination hY2 - σ ^ 2 * hv
    have hne : Y + v * σ ≠ 0 := fun h => by
      have : v * (Y + v * σ) = v * Y + σ := by linear_combination σ * hv
      rw [h, mul_zero] at this
      linarith
    linear_combination (mul_eq_zero.1 e).resolve_right hne
  refine ⟨hY, ?_⟩
  rw [hY] at h1
  have e : (2 * σ) * X = (2 * σ) * (u * c) := by
    linear_combination v * h1 - 2 * σ * X * hv + 2 * σ * u * c * hv
  exact mul_left_cancel₀ (by positivity) e

theorem trig_sign (θ v : ℝ) (hv : v = 1 ∨ v = -1) :
    Real.cos (v * θ) = Real.cos θ ∧ Real.sin (v * θ) = v * Real.sin θ := by
  rcases hv with rfl | rfl <;> simp

theorem tMap_overlap (x : Circles 1) (hx : x ∈ attSᶜ) (q : E1 × S0)
    (hq : q ∈ ball (0 : E1) 1 ×ˢ univ) (h : tMap x = hMap q) :
    ∃ (u v : S0), ∃ θ ∈ Ioo (0 : ℝ) 1,
      x = sMap (u, θ • (v : E1)) ∧ q = (θ • (u : E1), v) := by
  have hY := y_ne_of_mem hx
  have hc := circ1 x
  have hsb : |q.1 0| < 1 := by
    have := hq.1; rwa [mem_ball_zero_iff, norm_eq_abs_coord] at this
  have cs1 := Real.cos_le_one (q.1 0)
  have cs2 := Real.neg_one_le_cos (q.1 0)
  have hv := sphere_cases q.2
  have hco : (x.1 0 - 3) ^ 2 - x.1 1 ^ 2 = Real.cos (q.1 0) ∧
      2 * ((x.1 0 - 3) * x.1 1) = (q.2 : E1) 0 * Real.sin (q.1 0) ∧
      0 < (q.2 : E1) 0 * x.1 1 := by
    have h' := congrArg Subtype.val h
    have h0 := congrArg (fun v : E2 => v 0) h'
    have h1 := congrArg (fun v : E2 => v 1) h'
    rcases hY.lt_or_gt with a | a
    · rw [tMap, if_neg (not_lt.2 a.le)] at h0 h1
      simp only [br, sqAmb, handleMap, hAmb, PiLp.add_apply, PiLp.smul_apply, eX_zero, eY_zero,
        eX_one, eY_one, smul_eq_mul] at h0 h1
      norm_num at h0 h1
      rcases hv with e | e <;> rw [e] at h0 h1 ⊢
      · nlinarith
      · exact ⟨by linarith, by linarith, by linarith⟩
    · rw [tMap, if_pos a] at h0 h1
      simp only [br, sqAmb, handleMap, hAmb, PiLp.add_apply, PiLp.smul_apply, eX_zero, eY_zero,
        eX_one, eY_one, smul_eq_mul] at h0 h1
      norm_num at h0 h1
      rcases hv with e | e <;> rw [e] at h0 h1 ⊢
      · exact ⟨by linarith, by linarith, by linarith⟩
      · nlinarith
  obtain ⟨h0, h1, hvY⟩ := hco
  have hs0 : q.1 0 ≠ 0 := fun e => by
    rw [e, Real.cos_zero] at h0
    have : x.1 1 ^ 2 = 0 := by linarith
    exact hY (pow_eq_zero_iff two_ne_zero |>.1 this)
  set u : S0 := if 0 < q.1 0 then uPos else uNeg with hudef
  have hu : ((u : E1) 0 = 1 ∨ (u : E1) 0 = -1) ∧ (u : E1) 0 * q.1 0 = |q.1 0| := by
    rcases hs0.lt_or_gt with a | a
    · rw [hudef, if_neg (not_lt.2 a.le), uNeg_zero, abs_of_neg a]; exact ⟨Or.inr rfl, by ring⟩
    · rw [hudef, if_pos a, uPos_zero, abs_of_pos a]; exact ⟨Or.inl rfl, by ring⟩
  set θ := |q.1 0| with hθdef
  have hθ : θ ∈ Ioo (0 : ℝ) 1 := ⟨abs_pos.2 hs0, hsb⟩
  have hu2 : (u : E1) 0 ^ 2 = 1 := by rcases hu.1 with e | e <;> rw [e] <;> norm_num
  have hv2 : (q.2 : E1) 0 ^ 2 = 1 := sq_sphere q.2
  have hsθ : q.1 0 = (u : E1) 0 * θ := by rw [← hu.2]; linear_combination (-(q.1 0)) * hu2
  obtain ⟨tc, ts⟩ := trig_sign θ _ hu.1
  obtain ⟨hc2, hs2⟩ := half_angle θ
  have hp := Real.cos_sq_add_sin_sq (θ / 2)
  rw [hsθ, tc, hc2] at h0
  rw [hsθ, ts, hs2] at h1
  obtain ⟨eY, eX⟩ := overlap_core (X := x.1 0 - 3) (Y := x.1 1) (u := (u : E1) 0) hv2
    (sin_half_pos hθ) hp (by linarith) h0
    (by linear_combination h1) hvY
  obtain ⟨hc', hs'⟩ := trig_sign (θ / 2) _ hv
  refine ⟨u, q.2, θ, hθ, Subtype.ext (ext2 ?_ ?_), Prod.ext (ext1 ?_) rfl⟩
  · simp only [sMap, sAmb, PiLp.add_apply, PiLp.smul_apply, eX_zero, eY_zero, smul_eq_mul]
    rw [show θ * (q.2 : E1) 0 / 2 = (q.2 : E1) 0 * (θ / 2) by ring, hc']
    linarith
  · simp only [sMap, sAmb, PiLp.add_apply, PiLp.smul_apply, eX_one, eY_one, smul_eq_mul]
    rw [show θ * (q.2 : E1) 0 / 2 = (q.2 : E1) 0 * (θ / 2) by ring, hs']
    linarith
  · simp only [PiLp.smul_apply, smul_eq_mul]
    linarith

theorem x_ne_of_circles2 (p : Circles 2) : p.1 0 ≠ 9 / 2 := by
  obtain ⟨k, hk1, hk2, hk⟩ := mem_circlesSet_iff.1 p.2
  intro h
  rw [h] at hk
  interval_cases k <;> norm_num at hk <;> nlinarith

theorem isClopen_first : IsClopen {p : Circles 2 | p.1 0 < 9 / 2} := by
  have hc : Continuous fun p : Circles 2 => p.1 0 :=
    (contDiff_c2 0).continuous.comp continuous_subtype_val
  refine ⟨?_, isOpen_lt hc continuous_const⟩
  have : {p : Circles 2 | p.1 0 < 9 / 2} = {p | p.1 0 ≤ 9 / 2} := by
    ext p
    exact ⟨fun h => (le_of_lt h : p.1 0 ≤ 9 / 2), fun h => lt_of_le_of_ne h (x_ne_of_circles2 p)⟩
  rw [this]
  exact isClosed_le hc continuous_const

end PlaneCircles
