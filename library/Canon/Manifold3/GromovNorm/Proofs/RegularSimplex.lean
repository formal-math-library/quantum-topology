/-
Regular straight tetrahedra of large edge have volume close to `v₃`.
-/
import Canon.Hyperbolic.IdealTetrahedron
import Canon.Hyperbolic.UpperHalfSpace
import Canon.Lemmas.Hyperbolic.TetrahedronVolume
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix

/-!
# Large regular tetrahedra

In the coordinates of the Hermitian matrices of points with respect to the null matrices of the
vertices `∞` (taken three times) and the three cube roots of unity, in which the regular ideal
tetrahedron is the positive orthant, the points with coordinates proportional to `eᵢ + s (1,1,1,1)`
are the vertices of a regular tetrahedron.  These tetrahedra increase to the open ideal one as
`s` tends to zero, and each contains a neighbouring smaller one also after its vertices are
moved a little.

## Main results

* `Manifold3.GromovThurston.exists_regular_forall_near_volume_ge`: for each `ε > 0` there are
  regular tetrahedra of arbitrarily large edge such that every straight tetrahedron with nearby
  vertices has volume at least `v₃ - ε` and the same orientation.
-/

noncomputable section

open Hyperbolic MeasureTheory Set Filter Topology Matrix
open scoped ENNReal ComplexConjugate

namespace Manifold3.GromovThurston

/-- The coordinates of the Hermitian matrix of a point with respect to three times the null
matrix of `∞` and the null matrices of the three cube roots of unity. -/
def idealCoord (p : UpperHalfSpace) : Fin 4 → ℝ :=
  ![(p.z.re ^ 2 + p.z.im ^ 2 + p.t ^ 2 - 1) / (3 * p.t), (1 + 2 * p.z.re) / (3 * p.t),
    (1 - p.z.re + √3 * p.z.im) / (3 * p.t), (1 - p.z.re - √3 * p.z.im) / (3 * p.t)]

/-- The matrix of the coordinates of four points. -/
def coordMatrix (w : Fin 4 → UpperHalfSpace) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => idealCoord (w i) j

/-- The Hermitian matrix with given coordinates. -/
def coordHerm : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  Fintype.linearCombination ℝ ![!![3, 0; 0, 0], !![1, 1; 1, 1],
    !![1, ⟨-1 / 2, √3 / 2⟩; ⟨-1 / 2, -(√3 / 2)⟩, 1],
    !![1, ⟨-1 / 2, -(√3 / 2)⟩; ⟨-1 / 2, √3 / 2⟩, 1]]

/-- The matrix with the coordinates of a point is the matrix of the point. -/
theorem coordHerm_idealCoord (p : UpperHalfSpace) :
    coordHerm (idealCoord p) = HalfSpaceAux.herm p.z p.t := by
  have ht := p.t_pos.ne'
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  obtain ⟨c, hc⟩ : ∃ c, idealCoord p = c := ⟨_, rfl⟩
  rw [hc]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [coordHerm, Fintype.linearCombination_apply, Fin.sum_univ_four,
      HalfSpaceAux.herm, Complex.div_ofReal_re, Complex.div_ofReal_im,
      Complex.normSq_apply, sq] <;>
    simp [← hc, idealCoord] <;> field_simp <;> ring_nf <;> simp [h3] <;> ring

/-- The matrix determines the coordinates. -/
theorem coordHerm_injective : Function.Injective coordHerm := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have h3 : √3 ≠ 0 := by positivity
  have h00 := congrArg Complex.re (congrFun (congrFun hc 0) 0)
  have h01r := congrArg Complex.re (congrFun (congrFun hc 0) 1)
  have h01i := congrArg Complex.im (congrFun (congrFun hc 0) 1)
  have h11 := congrArg Complex.re (congrFun (congrFun hc 1) 1)
  simp [coordHerm, Fintype.linearCombination_apply, Fin.sum_univ_four] at h00 h01r h01i h11
  have h23 : c 2 = c 3 := mul_left_cancel₀ h3 (by linarith)
  funext k
  fin_cases k <;> simp <;> linarith

/-- The Hermitian matrix of a point is a combination of those of four others exactly when its
coordinates are. -/
theorem herm_eq_sum_iff (p : UpperHalfSpace) (b : Fin 4 → ℝ) (w : Fin 4 → UpperHalfSpace) :
    HalfSpaceAux.herm p.z p.t = ∑ i, b i • HalfSpaceAux.herm (w i).z (w i).t ↔
      idealCoord p = b ᵥ* coordMatrix w := by
  have h : b ᵥ* coordMatrix w = ∑ i, b i • idealCoord (w i) := by
    funext j
    simp [Matrix.vecMul, dotProduct, coordMatrix]
  rw [h, ← coordHerm_injective.eq_iff, map_sum]
  simp only [map_smul, coordHerm_idealCoord]

/-- The coordinates of a point depend continuously on it. -/
theorem continuous_idealCoord : Continuous idealCoord := by
  have hz : Continuous fun p : UpperHalfSpace => p.z := continuous_fst.comp continuous_subtype_val
  have ht : Continuous fun p : UpperHalfSpace => p.t := continuous_snd.comp continuous_subtype_val
  have hr := Complex.continuous_re.comp hz
  have hi := Complex.continuous_im.comp hz
  refine continuous_pi fun i => ?_
  have hne : ∀ p : UpperHalfSpace, 3 * p.t ≠ 0 := fun p => by
    have := p.t_pos; positivity
  fin_cases i <;> refine Continuous.div ?_ (continuous_const.mul ht) hne <;> fun_prop

/-- The square of the norm of `eᵢ + s (1, 1, 1, 1)` for the determinant. -/
def vertexNorm (s : ℝ) : ℝ := 9 * s + 18 * s ^ 2

/-- The vertices of a regular tetrahedron with centre on the vertical axis. -/
def regularVertex {s : ℝ} (hs : 0 < s) : Fin 4 → UpperHalfSpace :=
  let d := √(vertexNorm s)
  have hd : 0 < d := Real.sqrt_pos.2 (by unfold vertexNorm; positivity)
  ![UpperHalfSpace.mk 0 (d / (3 * s)) (by positivity),
    UpperHalfSpace.mk ⟨1 / (1 + 3 * s), 0⟩ (d / (1 + 3 * s)) (by positivity),
    UpperHalfSpace.mk ⟨-(1 / (2 * (1 + 3 * s))), √3 / (2 * (1 + 3 * s))⟩ (d / (1 + 3 * s))
      (by positivity),
    UpperHalfSpace.mk ⟨-(1 / (2 * (1 + 3 * s))), -(√3 / (2 * (1 + 3 * s)))⟩ (d / (1 + 3 * s))
      (by positivity)]

/-- The coordinates of the vertices. -/
theorem coordMatrix_regularVertex {s : ℝ} (hs : 0 < s) :
    coordMatrix (regularVertex hs) =
      (√(vertexNorm s))⁻¹ • Matrix.of fun i j => (if i = j then 1 else 0) + s := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hd : 0 < vertexNorm s := by unfold vertexNorm; positivity
  have hr : 0 < √(vertexNorm s) := Real.sqrt_pos.2 hd
  have hq : √(vertexNorm s) ^ 2 = 9 * s + 18 * s ^ 2 := Real.sq_sqrt hd.le
  have h1 : 0 < 1 + 3 * s := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coordMatrix, idealCoord, regularVertex, UpperHalfSpace.mk, UpperHalfSpace.z,
      UpperHalfSpace.t] <;>
    field_simp <;> ring_nf <;> simp [h3, hq] <;> ring

/-- Any two of the vertices are at the same distance. -/
theorem dist_regularVertex {s : ℝ} (hs : 0 < s) {i j : Fin 4} (h : i ≠ j) :
    dist (regularVertex hs i) (regularVertex hs j) =
      2 * Real.arsinh (√(3 / vertexNorm s) / 2) := by
  have hd : 0 < vertexNorm s := by unfold vertexNorm; positivity
  have hr : 0 < √(vertexNorm s) := Real.sqrt_pos.2 hd
  have hq : √(vertexNorm s) ^ 2 = 9 * s + 18 * s ^ 2 := Real.sq_sqrt hd.le
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h1 : 0 < 1 + 3 * s := by positivity
  set v := regularVertex hs
  have hpos : 0 < (v i).t * (v j).t := mul_pos (v i).t_pos (v j).t_pos
  have key : Complex.normSq ((v i).z - (v j).z) + ((v i).t - (v j).t) ^ 2 =
      3 / vertexNorm s * ((v i).t * (v j).t) := by
    rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hd.ne', ← Real.sq_sqrt hd.le]
    revert h
    fin_cases i <;> fin_cases j <;>
      simp [v, regularVertex, UpperHalfSpace.mk, UpperHalfSpace.z,
        UpperHalfSpace.t, Complex.normSq_apply] <;>
      field_simp <;> ring_nf <;> simp only [h3, hq] <;> ring
  show UpperHalfSpace.hyperbolicDist (v i) (v j) = _
  rw [UpperHalfSpace.hyperbolicDist, key, Real.sqrt_mul (by positivity)]
  congr 2
  field_simp

/-- The edge tends to infinity as the parameter tends to zero. -/
theorem exists_forall_lt_edge (R₀ : ℝ) : ∃ σ > 0, ∀ s, 0 < s → s ≤ σ →
    R₀ < 2 * Real.arsinh (√(3 / vertexNorm s) / 2) := by
  have h : Tendsto (fun x : ℝ => 2 * Real.arsinh (√x / 2)) atTop atTop :=
    Tendsto.const_mul_atTop two_pos (Real.sinhOrderIso.symm.tendsto_atTop.comp
      (Real.tendsto_sqrt_atTop.atTop_div_const two_pos))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_gt_atTop R₀)
  refine ⟨min 1 (1 / (9 * max N 1)), lt_min one_pos (by positivity), fun s hs hle => hN _ ?_⟩
  have hs1 : s ≤ 1 := hle.trans (min_le_left _ _)
  have hsN := (le_div_iff₀ (by positivity)).1 (hle.trans (min_le_right _ _))
  have hN' : N ≤ max N 1 := le_max_left _ _
  have hd : 0 < vertexNorm s := by unfold vertexNorm; positivity
  rw [le_div_iff₀ hd]
  refine le_trans (mul_le_mul_of_nonneg_right hN' hd.le) ?_
  unfold vertexNorm
  nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ max N 1 by positivity) hs.le) (sub_nonneg.2 hs1)]

/-- The tetrahedron of a smaller parameter contains that of a larger one, with positive
coefficients. -/
theorem coordMatrix_regularVertex_eq_mul {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') :
    coordMatrix (regularVertex hs') =
      ((√(vertexNorm s) / √(vertexNorm s')) • Matrix.of fun i j : Fin 4 =>
        (if i = j then 1 else 0) + (s' - s) / (1 + 4 * s)) * coordMatrix (regularVertex hs) := by
  have hd : 0 < √(vertexNorm s) := by unfold vertexNorm; positivity
  have hd' : 0 < √(vertexNorm s') := by unfold vertexNorm; positivity
  have h4 : (0 : ℝ) < 1 + 4 * s := by positivity
  rw [coordMatrix_regularVertex, coordMatrix_regularVertex]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp <;> ring

/-- The vertices are independent, in the positive order. -/
theorem det_coordMatrix_regularVertex_pos {s : ℝ} (hs : 0 < s) :
    0 < (coordMatrix (regularVertex hs)).det := by
  have hd : 0 < √(vertexNorm s) := by unfold vertexNorm; positivity
  have h : (Matrix.of fun i j : Fin 4 => (if i = j then 1 else 0) + s).det = 1 + 4 * s := by
    rw [show (Matrix.of fun i j : Fin 4 => (if i = j then 1 else 0) + s) =
        1 + Matrix.replicateCol Unit (fun _ => s) * Matrix.replicateRow Unit fun _ => (1 : ℝ) by
      ext i j; simp [Matrix.one_apply, Matrix.mul_apply],
      Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct]
  rw [coordMatrix_regularVertex, Matrix.det_smul, h]
  positivity

/-- The straight tetrahedron with given vertices. -/
def hull (w : Fin 4 → UpperHalfSpace) : Set UpperHalfSpace :=
  {p | ∃ b : Fin 4 → ℝ, (∀ i, 0 ≤ b i) ∧
    HalfSpaceAux.herm p.z p.t = ∑ i, b i • HalfSpaceAux.herm (w i).z (w i).t}

/-- A tetrahedron contains another if the coordinates of the vertices of the other are
combinations of those of its own with coefficients that are not negative. -/
theorem hull_subset_of_eq_mul {v w : Fin 4 → UpperHalfSpace} {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (h : coordMatrix v = A * coordMatrix w) : hull v ⊆ hull w := by
  rintro p ⟨b, hb, hp⟩
  refine ⟨b ᵥ* A, fun j => show 0 ≤ ∑ i, b i * A i j from
    Finset.sum_nonneg fun i _ => mul_nonneg (hb i) (hA i j), ?_⟩
  rw [herm_eq_sum_iff] at hp ⊢
  rw [hp, h, vecMul_vecMul]

/-- The tetrahedra of a decreasing sequence of parameters exhaust the points with positive
coordinates. -/
theorem exists_mem_hull_regularVertex {p : UpperHalfSpace} (hp : ∀ i, 0 < idealCoord p i) :
    ∃ σ > 0, ∀ s, ∀ hs : 0 < s, s ≤ σ → p ∈ hull (regularVertex hs) := by
  set T := ∑ i, idealCoord p i with hT
  have hpi : ∀ i, 0 < idealCoord p i / T := fun i =>
    div_pos (hp i) (Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty)
  have hT0 : 0 < T := Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ (idealCoord p) Finset.univ_nonempty
  refine ⟨idealCoord p k / T, hpi k, fun s hs hle => ?_⟩
  have hle' := (le_div_iff₀ hT0).1 hle
  refine ⟨fun i => √(vertexNorm s) * (idealCoord p i - s * T / (1 + 4 * s)),
    fun i => mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.2 ?_), ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [hk i (Finset.mem_univ i), hp i, mul_pos hs (hp i)]
  · rw [herm_eq_sum_iff, coordMatrix_regularVertex]
    have hd : 0 < √(vertexNorm s) := by unfold vertexNorm; positivity
    funext j
    fin_cases j <;>
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, hT] <;>
      field_simp <;> ring

/-- A line of the boundary plane is null. -/
theorem volume_line_eq_zero {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (c : ℝ) :
    volume {z : ℂ | a * z.re + b * z.im = c} = 0 := by
  let f : ℂ →ₗ[ℝ] ℝ := a • Complex.reLm + b • Complex.imLm
  have hab' : 0 < a ^ 2 + b ^ 2 := by rcases hab with h | h <;> positivity
  have hf : LinearMap.ker f ≠ ⊤ := by
    intro h
    have : (⟨a, b⟩ : ℂ) ∈ LinearMap.ker f := h ▸ Submodule.mem_top
    simp [f] at this
    nlinarith
  let z₀ : ℂ := ⟨c * a / (a ^ 2 + b ^ 2), c * b / (a ^ 2 + b ^ 2)⟩
  have h : {z : ℂ | a * z.re + b * z.im = c} = (fun z => z + -z₀) ⁻¹' LinearMap.ker f := by
    ext z
    simp [f, z₀]
    field_simp
    constructor <;> intro h
    · linear_combination (a ^ 2 + b ^ 2) * h
    · exact mul_left_cancel₀ hab'.ne' (by linarith)
  rw [h, measure_preimage_add_right]
  exact Measure.addHaar_submodule volume _ hf

/-- The unit hemisphere is null. -/
theorem volume_hemisphere_eq_zero :
    volume {p : UpperHalfSpace | p.z.re ^ 2 + p.z.im ^ 2 + p.t ^ 2 = 1} = 0 := by
  have hms : MeasurableSet {q : ℂ × ℝ | q.1.re ^ 2 + q.1.im ^ 2 + q.2 ^ 2 = 1} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  rw [UpperHalfSpace.volume_eq_withDensity]
  refine withDensity_absolutelyContinuous _ _ (measure_mono_null
    (t := {q : ℂ × ℝ | q.1.re ^ 2 + q.1.im ^ 2 + q.2 ^ 2 = 1}) (by rintro _ ⟨p, hp, rfl⟩; exact hp)
    ?_)
  rw [Measure.volume_eq_prod, Measure.measure_prod_null hms]
  refine Eventually.of_forall fun z => ?_
  refine ((finite_singleton (-√(1 - z.re ^ 2 - z.im ^ 2))).insert
    √(1 - z.re ^ 2 - z.im ^ 2)).subset (fun t ht => ?_) |>.measure_zero _
  simp only [mem_preimage, mem_ofPred_eq] at ht
  have : √(1 - z.re ^ 2 - z.im ^ 2) = |t| := by
    rw [← Real.sqrt_sq_eq_abs]
    exact congrArg _ (by linarith)
  rcases abs_choice t with h | h <;> rw [h] at this
  · exact Or.inl this.symm
  · exact Or.inr (mem_singleton_iff.2 (by linarith))

/-- The points with positive coordinates fill the regular ideal tetrahedron up to a null set. -/
theorem ofReal_v3_le_volume_pos :
    ENNReal.ofReal v3 ≤ volume {p : UpperHalfSpace | ∀ i, 0 < idealCoord p i} := by
  have hN : ∀ a b c : ℝ, a ≠ 0 ∨ b ≠ 0 →
      volume {p : UpperHalfSpace | p.z ∈ {z : ℂ | a * z.re + b * z.im = c}} = 0 := fun a b c h =>
    UpperHalfSpace.volume_setOf_z_mem_eq_zero (volume_line_eq_zero h c)
  set P := {p : UpperHalfSpace | ∀ i, 0 < idealCoord p i}
  have hsub : v3.regularIdealTetrahedron ⊆ P ∪
      (({p : UpperHalfSpace | p.z ∈ {z : ℂ | 1 * z.re + 0 * z.im = -1 / 2}} ∪
        {p : UpperHalfSpace | p.z ∈ {z : ℂ | 1 * z.re + √3 * z.im = 1}}) ∪
      ({p : UpperHalfSpace | p.z ∈ {z : ℂ | 1 * z.re + -√3 * z.im = 1}} ∪
        {p : UpperHalfSpace | p.z.re ^ 2 + p.z.im ^ 2 + p.t ^ 2 = 1})) := by
    intro p hp
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := (TetrahedronAux.mem_tetrahedron_iff p).1 hp
    by_cases he : p.z.re = -1 / 2 ∨ p.z.re + √3 * p.z.im = 1 ∨ p.z.re - √3 * p.z.im = 1 ∨
        p.z.re ^ 2 + p.z.im ^ 2 + p.t ^ 2 = 1
    · refine Or.inr ?_
      simp only [mem_union, mem_ofPred_eq, one_mul, zero_mul, add_zero, neg_mul, ← sub_eq_add_neg]
      tauto
    · simp only [not_or, ← Ne.eq_def] at he
      obtain ⟨e1, e2, e3, e4⟩ := he
      have := p.t_pos
      refine Or.inl fun i => ?_
      fin_cases i
      · exact div_pos (sub_pos.2 (h4.lt_of_ne e4.symm)) (by positivity)
      · exact div_pos (by linarith [h1.lt_of_ne e1.symm]) (by positivity)
      · exact div_pos (by linarith [h3.lt_of_ne e3]) (by positivity)
      · exact div_pos (by linarith [h2.lt_of_ne e2]) (by positivity)
  refine ENNReal.ofReal_toReal_le.trans
    ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_))
  change volume P + volume _ ≤ volume P
  rw [measure_union_null (measure_union_null (hN _ _ _ (Or.inl one_ne_zero))
      (hN _ _ _ (Or.inl one_ne_zero)))
    (measure_union_null (hN _ _ _ (Or.inl one_ne_zero)) volume_hemisphere_eq_zero), add_zero]

/-- The volumes of the regular tetrahedra tend to at least `v₃`. -/
theorem exists_forall_le_volume_hull {ε : ℝ} (hε : 0 < ε) : ∃ σ > 0, ∀ s, ∀ hs : 0 < s,
    s ≤ σ → ENNReal.ofReal (v3 - ε) ≤ volume (hull (regularVertex hs)) := by
  rcases le_or_gt (v3 - ε) 0 with h0 | h0
  · exact ⟨1, one_pos, fun s hs _ => by simp [ENNReal.ofReal_eq_zero.2 h0]⟩
  have hu : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
  have hmono : ∀ (s s' : ℝ) (hs : 0 < s) (hs' : 0 < s'), s ≤ s' →
      hull (regularVertex hs') ⊆ hull (regularVertex hs) := fun s s' hs hs' hle => by
    refine hull_subset_of_eq_mul (fun i j => ?_) (coordMatrix_regularVertex_eq_mul hs hs')
    have h4 : 0 ≤ (s' - s) / (1 + 4 * s) := div_nonneg (by linarith) (by positivity)
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    refine mul_nonneg (by positivity) ?_
    split <;> linarith
  have hlim : Tendsto (fun n => volume (hull (regularVertex (hu n)))) atTop
      (𝓝 (volume (⋃ n, hull (regularVertex (hu n))))) :=
    tendsto_measure_iUnion_atTop fun m n hmn => hmono _ _ _ _ (by
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      gcongr)
  have hU : {p : UpperHalfSpace | ∀ i, 0 < idealCoord p i} ⊆
      ⋃ n, hull (regularVertex (hu n)) := fun p hp => by
    obtain ⟨σ, hσ, h⟩ := exists_mem_hull_regularVertex hp
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hσ
    exact mem_iUnion.2 ⟨n, h _ _ hn.le⟩
  have hlt : ENNReal.ofReal (v3 - ε) < volume (⋃ n, hull (regularVertex (hu n))) :=
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)).trans_le
      (ofReal_v3_le_volume_pos.trans (measure_mono hU))
  obtain ⟨n, hn⟩ := (hlim.eventually_const_lt hlt).exists
  exact ⟨_, hu n, fun s hs hle => hn.le.trans (measure_mono (hmono _ _ _ _ hle))⟩

/-- For each `ε > 0` there are regular tetrahedra of arbitrarily large edge such that the straight
tetrahedra with nearby vertices have volume at least `v₃ - ε` and vertices in positive order. -/
theorem exists_regular_forall_near_volume_ge {ε : ℝ} (hε : 0 < ε) (R₀ : ℝ) :
    ∃ R > R₀, ∃ v : Fin 4 → UpperHalfSpace, (∀ i j, i ≠ j → dist (v i) (v j) = R) ∧
      ∃ δ > 0, ∀ w : Fin 4 → UpperHalfSpace, (∀ i, dist (w i) (v i) ≤ δ) →
        0 < (coordMatrix w).det ∧ ENNReal.ofReal (v3 - ε) ≤ volume (hull w) := by
  obtain ⟨σ, hσ, hvol⟩ := exists_forall_le_volume_hull hε
  obtain ⟨τ, hτ, hedge⟩ := exists_forall_lt_edge R₀
  obtain ⟨s', hs', hle⟩ : ∃ s', 0 < s' ∧ s' ≤ σ := ⟨σ, hσ, le_rfl⟩
  set s := min (s' / 2) τ with hsdef
  have hs : 0 < s := lt_min (by positivity) hτ
  have hlt : s < s' := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨_, hedge s hs (min_le_right _ _), regularVertex hs,
    fun i j h => dist_regularVertex hs h, ?_⟩
  set v := regularVertex hs
  have hdet := det_coordMatrix_regularVertex_pos hs
  have hM : Continuous (fun w : Fin 4 → UpperHalfSpace => coordMatrix w) :=
    continuous_matrix fun i j =>
      (continuous_apply j).comp (continuous_idealCoord.comp (continuous_apply i))
  have h1 : ∀ᶠ w in 𝓝 v, 0 < (coordMatrix w).det :=
    continuousAt_const.eventually_lt (hM.matrix_det.continuousAt) hdet
  have hinv : ContinuousAt (fun w => coordMatrix (regularVertex hs') * (coordMatrix w)⁻¹) v := by
    have hI : ContinuousAt (fun w => (coordMatrix w)⁻¹) v := by
      refine ContinuousAt.comp (g := Inv.inv) (continuousAt_matrix_inv _ ?_) hM.continuousAt
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet.ne'
    exact (continuous_const.matrix_mul continuous_id).continuousAt.comp hI
  have hpos : ∀ i j, 0 < (coordMatrix (regularVertex hs') * (coordMatrix v)⁻¹) i j := by
    intro i j
    rw [coordMatrix_regularVertex_eq_mul hs hs',
      Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.2 hdet.ne')]
    have h4 : 0 < (s' - s) / (1 + 4 * s) := by apply div_pos <;> linarith
    have hd : 0 < √(vertexNorm s) / √(vertexNorm s') := by
      unfold vertexNorm; positivity
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    refine mul_pos hd ?_
    split <;> linarith
  have h2 : ∀ᶠ w in 𝓝 v, ∀ i j, 0 < (coordMatrix (regularVertex hs') * (coordMatrix w)⁻¹) i j :=
    eventually_all.2 fun i => eventually_all.2 fun j => continuousAt_const.eventually_lt
      ((continuous_apply j).continuousAt.comp
        ((continuous_apply i).continuousAt.comp hinv)) (hpos i j)
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  refine ⟨δ / 2, half_pos hδ, fun w hw => ?_⟩
  obtain ⟨hd, hA⟩ := hnear (((dist_pi_le_iff (half_pos hδ).le).2 hw).trans_lt (half_lt_self hδ))
  refine ⟨hd, (hvol s' hs' hle).trans (measure_mono
    (hull_subset_of_eq_mul (fun i j => (hA i j).le) ?_))⟩
  rw [Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.2 hd.ne')]

end Manifold3.GromovThurston
