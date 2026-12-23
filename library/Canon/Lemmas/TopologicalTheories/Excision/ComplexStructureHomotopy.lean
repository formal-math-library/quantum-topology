/-
The almost complex structures of the cylinder over a bifold, up to homotopy.
-/
import Canon.Lemmas.TopologicalTheories.Excision.InvariantComplexStructure

/-!
# Invariant almost complex structures up to homotopy

The signs of instanton homology use an almost complex structure `J` of the cylinder over a bifold
that is invariant under translation and induces the orientation.  It need not be orthogonal for the
product metric.  The part of `J (∂/∂t)` along the bifold vanishes nowhere, so it has a unit vector
field, and with it an orthogonal structure `O`.  As `J` and `O` have the same oriented line through
`∂/∂t`, the matrices `1 - s O J` with `0 ≤ s` are invertible, and they move `O` to `J`.

## Main results

* `FarTopology.Excision.IsInvariantComplexStructure.exists_homotopy`: every invariant almost complex
  structure is homotopic, through such structures, to that of a unit vector field.
-/

open scoped ContDiff
open Set Matrix
open InstantonWeb

noncomputable section

namespace FarTopology.Excision

section LinearAlgebra

variable {J O : Matrix (Fin 4) (Fin 4) ℝ} {u : Fin 4 → ℝ} {α β s : ℝ}

private theorem det_rows (a b c d : Fin 4 → ℝ) (p q t : ℝ) :
    (Matrix.of ![a, p • a + q • b, c, t • d]).det = q * t * (Matrix.of ![a, b, c, d]).det := by
  rw [det_succ_row_zero, det_succ_row_zero]
  simp [Fin.sum_univ_four, det_fin_three, Fin.succAbove]
  ring

/-- Two positive complex structures with the same oriented line: no `1 - s O J` is singular. -/
private theorem det_one_sub_ne_zero (hJ : J * J = -1) (hO : O * O = -1)
    (pJ : ∀ v w, 0 ≤ (Matrix.of ![v, J *ᵥ v, w, J *ᵥ w]).det)
    (pO : ∀ v w, 0 ≤ (Matrix.of ![v, O *ᵥ v, w, O *ᵥ w]).det) (hu : u ≠ 0)
    (h : J *ᵥ u = α • u + β • O *ᵥ u) (hβ : 0 < β) (hs : 0 ≤ s) : (1 - s • (O * J)).det ≠ 0 := by
  intro h0
  obtain ⟨x, hx, hx'⟩ := exists_mulVec_eq_zero_iff.2 h0
  have hJJ (y : Fin 4 → ℝ) : J *ᵥ J *ᵥ y = -y := by rw [mulVec_mulVec, hJ, neg_mulVec, one_mulVec]
  have hOO (y : Fin 4 → ℝ) : O *ᵥ O *ᵥ y = -y := by rw [mulVec_mulVec, hO, neg_mulVec, one_mulVec]
  have e : x = s • O *ᵥ J *ᵥ x := by
    rw [sub_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, sub_eq_zero] at hx'
    exact hx'
  have eO : O *ᵥ x = -(s • J *ᵥ x) := by
    conv_lhs => rw [e, mulVec_smul, hOO]
    rw [smul_neg]
  have d₁ := det_rows u (O *ᵥ u) x (J *ᵥ x) 0 1 (-s)
  have d₂ := det_rows u (O *ᵥ u) x (J *ᵥ x) α β 1
  rw [zero_smul, zero_add, one_smul, neg_smul, ← eO] at d₁
  rw [← h, one_smul] at d₂
  have hs' : 0 < s := hs.lt_of_ne fun h1 => hx (by rw [e, ← h1, zero_smul])
  have d₃ : (Matrix.of ![u, J *ᵥ u, x, J *ᵥ x]).det = 0 := by
    have p₁ := d₁ ▸ pO u x
    have p₂ := d₂ ▸ pJ u x
    rw [d₂]
    nlinarith
  obtain ⟨c, hc, hc'⟩ := exists_vecMul_eq_zero_iff.2 d₃
  have e₁ : c 0 • u + c 1 • J *ᵥ u + c 2 • x + c 3 • J *ᵥ x = 0 := by
    ext k
    simpa [vecMul, dotProduct, Fin.sum_univ_four] using congrFun hc' k
  have e₂ : c 0 • J *ᵥ u - c 1 • u + c 2 • J *ᵥ x - c 3 • x = 0 := by
    simpa [mulVec_add, mulVec_smul, hJJ, sub_eq_add_neg] using congrArg (J *ᵥ ·) e₁
  have hli : ∀ {K : Matrix (Fin 4) (Fin 4) ℝ}, K * K = -1 → ∀ {a b : ℝ},
      a • u + b • K *ᵥ u = 0 → a = 0 ∧ b = 0 := fun {K} hK {a b} h₀ => by
    have h₁ : a • K *ᵥ u - b • u = 0 := by
      simpa [mulVec_add, mulVec_smul, mulVec_mulVec, hK, neg_mulVec, sub_eq_add_neg] using
        congrArg (K *ᵥ ·) h₀
    have h₂ : (a ^ 2 + b ^ 2) • u = 0 := by
      linear_combination (norm := module) a • h₀ - b • h₁
    have h₃ := (smul_eq_zero.1 h₂).resolve_right hu
    exact ⟨by nlinarith, by nlinarith⟩
  have hN : c 2 ^ 2 + c 3 ^ 2 ≠ 0 := fun hN => by
    have h2 : c 2 = 0 := by nlinarith
    have h3 : c 3 = 0 := by nlinarith
    rw [h2, h3, zero_smul, zero_smul, add_zero, add_zero] at e₁
    obtain ⟨h0, h1⟩ := hli hJ e₁
    exact hc (by ext k; fin_cases k <;> assumption)
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, x = a • u + b • J *ᵥ u := by
    refine ⟨-(c 0 * c 2 + c 1 * c 3) / (c 2 ^ 2 + c 3 ^ 2),
      -(c 1 * c 2 - c 0 * c 3) / (c 2 ^ 2 + c 3 ^ 2), ?_⟩
    refine (smul_right_injective _ hN) ?_
    simp only [smul_add, smul_smul, mul_div_cancel₀ _ hN]
    linear_combination (norm := module) c 2 • e₁ - c 3 • e₂
  have e₃ : (s * a * α - b * β - s * b) • u + (a + b * α + s * a * β) • O *ᵥ u = 0 := by
    simp only [mulVec_add, mulVec_smul, hJJ] at eO
    simp only [h, mulVec_add, mulVec_smul, hOO] at eO
    linear_combination (norm := module) eO
  obtain ⟨h1, h2⟩ := hli hO e₃
  have h3 : b ^ 2 * (β + s) + s * a ^ 2 * (1 + s * β) = 0 := by
    linear_combination s * a * h2 - b * h1
  have ha : 0 ≤ s * a ^ 2 * (1 + s * β) := by positivity
  have hb : 0 ≤ b ^ 2 * (β + s) := by positivity
  have h4 : 1 + s * β ≠ 0 := by positivity
  have h5 : β + s ≠ 0 := by positivity
  have ha' : a = 0 := by simpa [hs'.ne', h4] using (by linarith : s * a ^ 2 * (1 + s * β) = 0)
  have hb' : b = 0 := by simpa [h5] using (by linarith : b ^ 2 * (β + s) = 0)
  exact hx (by rw [ha', hb', zero_smul, zero_smul, add_zero])

private theorem det_one_sub_pos (hJ : J * J = -1) (hO : O * O = -1)
    (pJ : ∀ v w, 0 ≤ (Matrix.of ![v, J *ᵥ v, w, J *ᵥ w]).det)
    (pO : ∀ v w, 0 ≤ (Matrix.of ![v, O *ᵥ v, w, O *ᵥ w]).det) (hu : u ≠ 0)
    (h : J *ᵥ u = α • u + β • O *ᵥ u) (hβ : 0 < β) (hs : 0 ≤ s) :
    0 < (1 - s • (O * J)).det := by
  by_contra h0
  have hc : Continuous fun t : ℝ => (1 - t • (O * J)).det :=
    Continuous.matrix_det (by fun_prop)
  obtain ⟨t, ht, h1⟩ := intermediate_value_Icc' hs hc.continuousOn ⟨not_lt.1 h0, by simp⟩
  exact det_one_sub_ne_zero hJ hO pJ pO hu h hβ ht.1 h1

/-- The complex structure `O` moved by `1 - s O J`. -/
private def moved (O J : Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 - s • (O * J))⁻¹ * O * (1 - s • (O * J))

private theorem moved_zero : moved O J 0 = O := by simp [moved]

private theorem moved_one (hJ : J * J = -1) (hO : O * O = -1) (h : (1 - O * J).det ≠ 0) :
    moved O J 1 = J := by
  have e : O * (1 - O * J) = (1 - O * J) * J := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hO, Matrix.mul_assoc O, hJ]
    simp [add_comm]
  rw [moved, one_smul, Matrix.mul_assoc, e, ← Matrix.mul_assoc,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h), Matrix.one_mul]

private theorem moved_mul_self (hO : O * O = -1) (h : (1 - s • (O * J)).det ≠ 0) :
    moved O J s * moved O J s = -1 := by
  have hB := isUnit_iff_ne_zero.2 h
  rw [moved]
  generalize 1 - s • (O * J) = B at hB
  calc B⁻¹ * O * B * (B⁻¹ * O * B) = B⁻¹ * O * (B * B⁻¹) * O * B := by simp only [Matrix.mul_assoc]
    _ = B⁻¹ * (O * O) * B := by
      rw [mul_nonsing_inv _ hB]; simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = -1 := by rw [hO]; simp [nonsing_inv_mul _ hB]

private theorem det_moved_nonneg (pO : ∀ v w, 0 ≤ (Matrix.of ![v, O *ᵥ v, w, O *ᵥ w]).det)
    (h : 0 < (1 - s • (O * J)).det) (v w : Fin 4 → ℝ) :
    0 ≤ (Matrix.of ![v, moved O J s *ᵥ v, w, moved O J s *ᵥ w]).det := by
  have hB := isUnit_iff_ne_zero.2 h.ne'
  have e (x : Fin 4 → ℝ) : (1 - s • (O * J)) *ᵥ moved O J s *ᵥ x =
      O *ᵥ (1 - s • (O * J)) *ᵥ x := by
    rw [moved, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hB, Matrix.one_mul]
  have h1 := pO ((1 - s • (O * J)) *ᵥ v) ((1 - s • (O * J)) *ᵥ w)
  rw [← e, ← e] at h1
  have h2 (B : Matrix (Fin 4) (Fin 4) ℝ) (a b c d : Fin 4 → ℝ) :
      Matrix.of ![B *ᵥ a, B *ᵥ b, B *ᵥ c, B *ᵥ d] = Matrix.of ![a, b, c, d] * Bᵀ := by
    ext i j
    fin_cases i <;> simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]
  rw [h2, det_mul, det_transpose] at h1
  exact nonneg_of_mul_nonneg_left h1 h

private theorem mul_moved {P O' J' : Matrix (Fin 4) (Fin 4) ℝ} (hO : P * O = O' * P)
    (hJ : P * J = J' * P) (h : (1 - s • (O * J)).det ≠ 0) (h' : (1 - s • (O' * J')).det ≠ 0) :
    P * moved O J s = moved O' J' s * P := by
  have hB : P * (1 - s • (O * J)) = (1 - s • (O' * J')) * P := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, ← Matrix.mul_assoc, hO, Matrix.mul_assoc, hJ, Matrix.mul_assoc]
  rw [moved, moved]
  generalize 1 - s • (O * J) = B at hB h
  generalize 1 - s • (O' * J') = B' at hB h'
  have hi : P * B⁻¹ = B'⁻¹ * P := by
    rw [← Matrix.mul_one (B'⁻¹ * P), ← mul_nonsing_inv B (isUnit_iff_ne_zero.2 h),
      ← Matrix.mul_assoc, Matrix.mul_assoc B'⁻¹, hB, ← Matrix.mul_assoc,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h'), Matrix.one_mul]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hi, Matrix.mul_assoc B'⁻¹, hO, Matrix.mul_assoc,
    Matrix.mul_assoc, hB]
  simp only [Matrix.mul_assoc]

end LinearAlgebra

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
  {M N : E → Matrix (Fin 4) (Fin 4) ℝ}

private theorem contDiffOn_mul (hM : ∀ i j, ContDiffOn ℝ ∞ (fun x => M x i j) S)
    (hN : ∀ i j, ContDiffOn ℝ ∞ (fun x => N x i j) S) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => (M x * N x) i j) S := by
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum fun k _ => (hM i k).mul (hN k j)

private theorem contDiffOn_det (hM : ∀ i j, ContDiffOn ℝ ∞ (fun x => M x i j) S) :
    ContDiffOn ℝ ∞ (fun x => (M x).det) S := by
  simp only [det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hM (σ i) i)

private theorem contDiffOn_inv (hM : ∀ i j, ContDiffOn ℝ ∞ (fun x => M x i j) S)
    (h : ∀ x ∈ S, (M x).det ≠ 0) (i j : Fin 4) : ContDiffOn ℝ ∞ (fun x => (M x)⁻¹ i j) S := by
  simp only [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  refine ((contDiffOn_det hM).inv h).mul (contDiffOn_det fun k l => ?_)
  simp only [updateRow_apply]
  split_ifs
  exacts [contDiffOn_const, hM k l]

end Smooth

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] {K : Set Y} {A : BifoldAtlas 3 I Y K}
  {J : A.Index → Coord 3 → Matrix (Fin 4) (Fin 4) ℝ}

variable (A) in
/-- The matrices `J` are, in the orbifold charts, an almost complex structure of the cylinder that
is invariant under translation and induces the orientation. -/
structure IsInvariantComplexStructure (J : A.Index → Coord 3 → Matrix (Fin 4) (Fin 4) ℝ) :
    Prop where
  contDiffOn i μ ν : ContDiffOn ℝ ∞ (fun x => J i x μ ν) (A.domain i)
  mul_self i x (hx : x ∈ A.domain i) : J i x * J i x = -1
  det_nonneg i x (hx : x ∈ A.domain i) v w :
    0 ≤ (Matrix.of ![v, J i x *ᵥ v, w, J i x *ᵥ w]).det
  lift i j U ψ (h : A.IsLift i j U ψ) r (hr : r ∈ U) :
    productGram (jacobian ψ r) * J i r = J j (ψ r) * productGram (jacobian ψ r)

namespace IsInvariantComplexStructure

/-- The part of `J (∂/∂t)` along the bifold. -/
def horizontal (J : A.Index → Coord 3 → Matrix (Fin 4) (Fin 4) ℝ) (i : A.Index) (x : Coord 3) :
    Coord 3 :=
  WithLp.toLp 2 fun k => J i x k.succ 0

private theorem mulVec_single (i : A.Index) (x : Coord 3) :
    J i x *ᵥ Pi.single 0 1 = Fin.cons (J i x 0 0) (horizontal J i x) := by
  ext k
  refine Fin.cases ?_ (fun k => ?_) k <;> simp [horizontal]

private theorem horizontal_ne_zero (hJ : IsInvariantComplexStructure A J) {i : A.Index}
    {x : Coord 3} (hx : x ∈ A.domain i) : horizontal J i x ≠ 0 := fun h => by
  have h1 := congrFun₂ (hJ.mul_self i x hx) 0 0
  have h2 (k : Fin 3) : J i x k.succ 0 = 0 := congrFun (congrArg WithLp.ofLp h) k
  rw [Matrix.mul_apply, Fin.sum_univ_succ, Finset.sum_eq_zero fun k _ => by rw [h2, mul_zero],
    add_zero, neg_apply, one_apply_eq] at h1
  nlinarith [mul_self_nonneg (J i x 0 0)]

/-- The length of the part of `J (∂/∂t)` along the bifold. -/
def speed (g : BifoldMetric A) (J : A.Index → Coord 3 → Matrix (Fin 4) (Fin 4) ℝ) (i : A.Index)
    (x : Coord 3) : ℝ :=
  √(⇑(horizontal J i x) ⬝ᵥ g.gram i x *ᵥ ⇑(horizontal J i x))

private theorem speed_arg_pos {g : BifoldMetric A} (hJ : IsInvariantComplexStructure A J)
    {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) :
    0 < ⇑(horizontal J i x) ⬝ᵥ g.gram i x *ᵥ ⇑(horizontal J i x) := by
  simpa using (g.posDef_gram i x hx).dotProduct_mulVec_pos
    (x := ⇑(horizontal J i x)) fun h => hJ.horizontal_ne_zero hx (WithLp.ofLp_injective 2 h)

/-- The changes of charts carry the parts along the bifold into each other. -/
theorem fderiv_horizontal (hJ : IsInvariantComplexStructure A J) {i j : A.Index}
    {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3} (h : A.IsLift i j U ψ) {r : Coord 3} (hr : r ∈ U) :
    fderiv ℝ ψ r (horizontal J i r) = horizontal J j (ψ r) := by
  ext k
  rw [← GaugeAnalysis.BifoldCone.jacobian_mulVec]
  have h1 := congrFun₂ (hJ.lift i j U ψ h r hr) k.succ 0
  simpa [Matrix.mul_apply, Fin.sum_univ_succ, productGram, horizontal, mulVec, dotProduct] using h1

/-- The changes of charts keep the length of the part along the bifold. -/
theorem speed_lift {g : BifoldMetric A} (hJ : IsInvariantComplexStructure A J) {i j : A.Index}
    {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3} (h : A.IsLift i j U ψ) {r : Coord 3} (hr : r ∈ U) :
    speed g J j (ψ r) = speed g J i r := by
  rw [speed, speed, ← hJ.fderiv_horizontal h hr, ← GaugeAnalysis.BifoldCone.jacobian_mulVec,
    ← g.gram_lift i j U ψ h r hr, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec _ (jacobian ψ r)ᵀ, vecMul_transpose]

/-- The unit vector field in the direction of `J (∂/∂t)`. -/
def field (g : BifoldMetric A) (hJ : IsInvariantComplexStructure A J) : OrbifoldField g where
  toFun i x := (speed g J i x)⁻¹ • horizontal J i x
  contDiffOn_toFun i := by
    have h1 : ContDiffOn ℝ ∞ (horizontal J i) (A.domain i) :=
      contDiffOn_euclidean.2 fun k => hJ.contDiffOn i k.succ 0
    have h2 (k) : ContDiffOn ℝ ∞ (fun x => horizontal J i x k) (A.domain i) :=
      hJ.contDiffOn i k.succ 0
    have h3 (k l) := g.contDiffOn_gram i k l
    refine ContDiffOn.smul (ContDiffOn.inv (ContDiffOn.sqrt ?_ fun x hx =>
      (hJ.speed_arg_pos hx).ne') fun x hx => (Real.sqrt_pos.2 (hJ.speed_arg_pos hx)).ne') h1
    simp only [mulVec, dotProduct, Fin.sum_univ_three]
    fun_prop
  unit i x hx := by
    have h := hJ.speed_arg_pos (g := g) hx
    trans (speed g J i x)⁻¹ ^ 2 * (⇑(horizontal J i x) ⬝ᵥ g.gram i x *ᵥ ⇑(horizontal J i x))
    · simp only [PiLp.smul_apply, smul_eq_mul, dotProduct, mulVec, Fin.sum_univ_three]
      ring
    · rw [speed, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']
  fderiv_lift i j U ψ hψ r hr := by
    rw [map_smul, hJ.fderiv_horizontal hψ hr, hJ.speed_lift hψ hr]

end IsInvariantComplexStructure

/-- The moved structures depend smoothly on `s` and the point. -/
private theorem contDiffOn_moved {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    {M N : E → Matrix (Fin 4) (Fin 4) ℝ} {σ : E → ℝ} (hσ : ContDiffOn ℝ ∞ σ S)
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun x => M x i j) S)
    (hN : ∀ i j, ContDiffOn ℝ ∞ (fun x => N x i j) S)
    (h : ∀ x ∈ S, (1 - σ x • (M x * N x)).det ≠ 0) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => moved (M x) (N x) (σ x) i j) S := by
  have hB (i j) : ContDiffOn ℝ ∞ (fun x => (1 - σ x • (M x * N x)) i j) S := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact contDiffOn_const.sub (hσ.mul (contDiffOn_mul hM hN i j))
  exact contDiffOn_mul (M := fun x => (1 - σ x • (M x * N x))⁻¹ * M x)
    (contDiffOn_mul (contDiffOn_inv hB h) hM) hB i j

/-- **Up to homotopy every invariant almost complex structure is that of a unit vector field.** An
almost complex structure of the cylinder over an oriented bifold that is invariant under translation
and induces the orientation is joined, through such structures, to one that is orthogonal for the
product metric; `J (∂/∂t)` is there the unit vector field in the direction in which it had its part
along the bifold. -/
theorem IsInvariantComplexStructure.exists_homotopy {g : BifoldMetric A} (hA : A.IsOriented)
    (hJ : IsInvariantComplexStructure A J) :
    ∃ F : ℝ → A.Index → Coord 3 → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ i μ ν, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => F p.1 i p.2 μ ν)
        (Icc 0 1 ×ˢ A.domain i)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, IsInvariantComplexStructure A (F s)) ∧
      ∀ i, ∀ x ∈ A.domain i, F 1 i x = J i x ∧
        (F 0 i x)ᵀ * productGram (g.gram i x) * F 0 i x = productGram (g.gram i x) ∧
        F 0 i x *ᵥ Pi.single 0 1 = Fin.cons 0 ((hJ.field g).toFun i x) := by
  obtain ⟨O, hOs, hO, hOl⟩ := (exists_orbifoldField_iff hA _).1 ⟨hJ.field g, rfl⟩
  have hu : (Pi.single 0 1 : Fin 4 → ℝ) ≠ 0 := by simp
  have hβ {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) : 0 < speed g J i x :=
    Real.sqrt_pos.2 (hJ.speed_arg_pos hx)
  have h {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) : J i x *ᵥ Pi.single 0 1 =
      J i x 0 0 • Pi.single 0 1 + speed g J i x • O i x *ᵥ Pi.single 0 1 := by
    rw [(hO i x hx).2.2.2, mulVec_single]
    ext k
    refine Fin.cases ?_ (fun k => ?_) k
    · simp
    · simp [field, (hβ hx).ne']
  have hB {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) {s : ℝ} (hs : 0 ≤ s) :
      0 < (1 - s • (O i x * J i x)).det :=
    det_one_sub_pos (hJ.mul_self i x hx) (hO i x hx).1 (hJ.det_nonneg i x hx) (hO i x hx).2.2.1 hu
      (h hx) (hβ hx) hs
  refine ⟨fun s i x => moved (O i x) (J i x) s, fun i μ ν => ?_, fun s hs => ?_, fun i x hx => ?_⟩
  · exact contDiffOn_moved contDiffOn_fst
      (fun μ ν => (hOs i μ ν).comp contDiffOn_snd fun p hp => hp.2)
      (fun μ ν => (hJ.contDiffOn i μ ν).comp contDiffOn_snd fun p hp => hp.2)
      (fun p hp => (hB hp.2 hp.1.1).ne') μ ν
  · exact ⟨fun i => contDiffOn_moved contDiffOn_const (hOs i) (hJ.contDiffOn i)
        fun x hx => (hB hx hs.1).ne',
      fun i x hx => moved_mul_self (hO i x hx).1 (hB hx hs.1).ne',
      fun i x hx => det_moved_nonneg (hO i x hx).2.2.1 (hB hx hs.1),
      fun i j U ψ hψ r hr => mul_moved (hOl i j U ψ hψ r hr) (hJ.lift i j U ψ hψ r hr)
        (hB (hψ.2.1 hr) hs.1).ne' (hB (hψ.2.2.1 hr) hs.1).ne'⟩
  · refine ⟨moved_one (hJ.mul_self i x hx) (hO i x hx).1
      (by simpa using (hB hx zero_le_one).ne'), ?_⟩
    simp only [moved_zero]
    exact ⟨(hO i x hx).2.1, (hO i x hx).2.2.2⟩

end FarTopology.Excision
