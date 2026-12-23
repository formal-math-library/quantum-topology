/-
The invariant almost complex structures of the cylinder over a bifold as its unit vector fields.
-/
import Canon.TopologicalTheories.Excision.TwistedComplex
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.GaugeAnalysis.BifoldCone
import Canon.Lemmas.InstantonFloer.SobolevSections.Riemannian

/-!
# Unit vector fields and almost complex structures of the cylinder

Over an oriented 3-dimensional bifold an almost complex structure `J` of the cylinder that is
invariant under translation, orthogonal for the product metric and positive is given by the unit
vector field `J (∂/∂t)` of the bifold: `J v` is the vector product of the field with `v` when `v` is
orthogonal to it.  Every unit vector field belongs to one such `J`.

## Main results

* `FarTopology.Excision.exists_orbifoldField_iff`: the fields are the `J (∂/∂t)`.
* `FarTopology.Excision.complexStructure_eq_of_field_eq`: the field determines `J`.
-/

open scoped ContDiff Matrix
open Set Matrix
open InstantonWeb

noncomputable section

namespace FarTopology.Excision

/-- The matrix with the number `α`, the row `b`, the column `f` and the block `C`. -/
private def block (α : ℝ) (b f : Fin 3 → ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (Fin.cons (Fin.cons α b) fun k => Fin.cons (f k) (C k))

private theorem block_mul (α α' : ℝ) (b f b' f' : Fin 3 → ℝ) (C C' : Matrix (Fin 3) (Fin 3) ℝ) :
    block α b f C * block α' b' f' C' = block (α * α' + b ⬝ᵥ f') (α • b' + b ᵥ* C')
      (α' • f + C *ᵥ f') (vecMulVec f b' + C * C') := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
  simp [block, Matrix.mul_apply, Fin.sum_univ_succ, vecMul, mulVec, dotProduct, vecMulVec_apply,
    mul_comm]

private theorem block_transpose (α : ℝ) (b f : Fin 3 → ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ) :
    (block α b f C)ᵀ = block α f b Cᵀ := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp [block]

private theorem block_mulVec_single (α : ℝ) (b f : Fin 3 → ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ) :
    block α b f C *ᵥ Pi.single 0 1 = Fin.cons α f := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [block]

private theorem neg_block (α : ℝ) (b f : Fin 3 → ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ) :
    -block α b f C = block (-α) (-b) (-f) (-C) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp [block]

private theorem one_eq_block : (1 : Matrix (Fin 4) (Fin 4) ℝ) = block 1 0 0 1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
  simp [block, Matrix.one_apply, Fin.succ_ne_zero, eq_comm]

/-- The matrix of the vector product with `f`. -/
private def crossMatrix (f : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -f 2, f 1; f 2, 0, -f 0; -f 1, f 0, 0]

private theorem crossMatrix_mulVec_self (f : Fin 3 → ℝ) : crossMatrix f *ᵥ f = 0 := by
  ext i
  fin_cases i <;> simp [crossMatrix, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

private theorem transpose_crossMatrix (f : Fin 3 → ℝ) : (crossMatrix f)ᵀ = -crossMatrix f := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossMatrix]

private theorem crossMatrix_mul (f a : Fin 3 → ℝ) :
    crossMatrix f * crossMatrix a = vecMulVec a f - (f ⬝ᵥ a) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp [crossMatrix, Matrix.mul_apply, Fin.sum_univ_succ, vecMulVec_apply, dotProduct] <;> ring

private theorem transpose_mul_crossMatrix_mul (D : Matrix (Fin 3) (Fin 3) ℝ) (f : Fin 3 → ℝ) :
    Dᵀ * crossMatrix (D *ᵥ f) * D = D.det • crossMatrix f := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp [crossMatrix, Matrix.mul_apply, Fin.sum_univ_succ, mulVec, dotProduct, Matrix.det_fin_three]
    <;> ring

private theorem block_crossMatrix (p q : Fin 3 → ℝ) : block 0 (-p) p (crossMatrix q) =
    !![0, -p 0, -p 1, -p 2; p 0, 0, -q 2, q 1; p 1, q 2, 0, -q 0; p 2, -q 1, q 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem pfaffian (p q : Fin 3 → ℝ) (v w x y : Fin 4 → ℝ) :
    (v ⬝ᵥ block 0 (-p) p (crossMatrix q) *ᵥ w) * (x ⬝ᵥ block 0 (-p) p (crossMatrix q) *ᵥ y) -
      (v ⬝ᵥ block 0 (-p) p (crossMatrix q) *ᵥ x) * (w ⬝ᵥ block 0 (-p) p (crossMatrix q) *ᵥ y) +
      (v ⬝ᵥ block 0 (-p) p (crossMatrix q) *ᵥ y) * (w ⬝ᵥ block 0 (-p) p (crossMatrix q) *ᵥ x) =
      (p ⬝ᵥ q) * (Matrix.of ![v, w, x, y]).det := by
  have h (u z : Fin 4 → ℝ) : u ⬝ᵥ block 0 (-p) p (crossMatrix q) *ᵥ z =
      z 0 * (p 0 * u 1 + p 1 * u 2 + p 2 * u 3) - u 0 * (p 0 * z 1 + p 1 * z 2 + p 2 * z 3) +
        q 0 * (u 3 * z 2 - u 2 * z 3) + q 1 * (u 1 * z 3 - u 3 * z 1) +
          q 2 * (u 2 * z 1 - u 1 * z 2) := by
    simp [block_crossMatrix, dotProduct, mulVec, Fin.sum_univ_four]
    ring
  rw [Matrix.det_succ_row_zero]
  simp only [h]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove, dotProduct, Fin.sum_univ_three]
  ring

variable {G : Matrix (Fin 3) (Fin 3) ℝ} {f : Fin 3 → ℝ} {J : Matrix (Fin 4) (Fin 4) ℝ}

private theorem productGram_mulVec (G : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    productGram G *ᵥ Fin.cons 0 v = Fin.cons 0 (G *ᵥ v) ∧
      productGram G *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  constructor <;> ext i <;> refine Fin.cases ?_ (fun i => ?_) i <;>
  simp [productGram, mulVec, dotProduct, Fin.sum_univ_succ]

private theorem posDef_productGram (hG : G.PosDef) : (productGram G).PosDef := by
  have h : productGram G = SingularInstanton.productGram G := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> rfl
  exact h ▸ SingularInstanton.posDef_productGram hG

/-- The almost complex structure `(s, v) ↦ (-⟨f, v⟩, s f + f × v)` for the metric `G`. -/
private def fieldMatrix (G : Matrix (Fin 3) (Fin 3) ℝ) (f : Fin 3 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  block 0 (-(G *ᵥ f)) f ((√G.det)⁻¹ • (crossMatrix (G *ᵥ f) * G))

private theorem productGram_mul_fieldMatrix (hG : G.PosDef) (f : Fin 3 → ℝ) :
    productGram G * fieldMatrix G f = block 0 (-(G *ᵥ f)) (G *ᵥ f) (crossMatrix (√G.det • f)) := by
  have hs : Gᵀ = G := hG.isHermitian.eq
  have h := transpose_mul_crossMatrix_mul G f
  have hd := hG.det_pos
  have e : crossMatrix (√G.det • f) = √G.det • crossMatrix f := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [crossMatrix]
  change block 1 0 0 G * _ = _
  rw [hs] at h
  rw [fieldMatrix, block_mul, Matrix.mul_smul, ← Matrix.mul_assoc, e, h, smul_smul]
  congr 1
  · simp
  · simp
  · simp
  · have : (√G.det)⁻¹ * G.det = √G.det := by
      rw [inv_mul_eq_div, Real.div_sqrt]
    rw [this]
    ext i j
    simp

private theorem fieldMatrix_mul_self (hG : G.PosDef) (hf : f ⬝ᵥ G *ᵥ f = 1) :
    fieldMatrix G f * fieldMatrix G f = -1 := by
  have hs : Gᵀ = G := hG.isHermitian.eq
  have hd := hG.det_pos
  have hd' : √G.det ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  have h := transpose_mul_crossMatrix_mul G f
  rw [hs] at h
  have hf' : G *ᵥ f ⬝ᵥ f = 1 := by rwa [dotProduct_comm]
  have h1 : (G *ᵥ f) ᵥ* crossMatrix (G *ᵥ f) = 0 := by
    rw [← mulVec_transpose, transpose_crossMatrix, neg_mulVec, crossMatrix_mulVec_self, neg_zero]
  rw [fieldMatrix, block_mul, one_eq_block, neg_block]
  congr 1
  · simp [hf']
  · rw [neg_vecMul, vecMul_smul, ← vecMul_vecMul, h1]
    simp
  · rw [smul_mulVec, ← mulVec_mulVec, crossMatrix_mulVec_self]
    simp
  · rw [smul_mul_smul_comm, Matrix.mul_assoc, ← Matrix.mul_assoc G, h, Matrix.mul_smul,
      crossMatrix_mul, smul_smul, hf', ← mul_inv, Real.mul_self_sqrt hd.le, inv_mul_cancel₀ hd.ne']
    ext i j
    simp [vecMulVec_apply]
    ring

private theorem transpose_mul_productGram (h2 : J * J = -1)
    (ho : Jᵀ * productGram G * J = productGram G) :
    Jᵀ * productGram G = -(productGram G * J) := by
  rw [← ho, Matrix.mul_assoc _ J J, h2]
  simp [ho]

/-- The number `(v, J v, u, J u)` in terms of the metric. -/
private theorem det_complexLines (h2 : J * J = -1) (ho : Jᵀ * productGram G * J = productGram G)
    (hs : Jᵀ * productGram G = -(productGram G * J)) {p q : Fin 3 → ℝ}
    (hJ : productGram G * J = block 0 (-p) p (crossMatrix q)) (v u : Fin 4 → ℝ) :
    (v ⬝ᵥ productGram G *ᵥ v) * (u ⬝ᵥ productGram G *ᵥ u) - (v ⬝ᵥ productGram G *ᵥ J *ᵥ u) ^ 2 -
      (v ⬝ᵥ productGram G *ᵥ u) ^ 2 =
        (p ⬝ᵥ q) * (Matrix.of ![v, J *ᵥ v, u, J *ᵥ u]).det := by
  have h := pfaffian p q v (J *ᵥ v) u (J *ᵥ u)
  have hm (x y : Fin 4 → ℝ) : J *ᵥ x ⬝ᵥ y = x ⬝ᵥ Jᵀ *ᵥ y := by
    rw [dotProduct_mulVec, vecMul_transpose]
  have hJJ (x : Fin 4 → ℝ) : J *ᵥ J *ᵥ x = -x := by
    rw [mulVec_mulVec, h2, neg_mulVec, one_mulVec]
  rw [← h, ← hJ]
  simp only [← mulVec_mulVec, hJJ, hm, mulVec_neg, dotProduct_neg]
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, ho]
  rw [hs, neg_mulVec, dotProduct_neg]
  ring

/-- An almost complex structure whose form `g(·, J ·)` is positive induces the orientation. -/
private theorem det_nonneg (hG : (productGram G).PosDef) (h2 : J * J = -1)
    (ho : Jᵀ * productGram G * J = productGram G) {p q : Fin 3 → ℝ}
    (hJ : productGram G * J = block 0 (-p) p (crossMatrix q)) (hpq : 0 < p ⬝ᵥ q)
    (v u : Fin 4 → ℝ) : 0 ≤ (Matrix.of ![v, J *ᵥ v, u, J *ᵥ u]).det := by
  have hs := transpose_mul_productGram h2 ho
  have h := det_complexLines h2 ho hs hJ v u
  refine nonneg_of_mul_nonneg_right (h ▸ ?_) hpq
  have hm (x y : Fin 4 → ℝ) : J *ᵥ x ⬝ᵥ y = x ⬝ᵥ Jᵀ *ᵥ y := by
    rw [dotProduct_mulVec, vecMul_transpose]
  have hsy (x y : Fin 4 → ℝ) : x ⬝ᵥ productGram G *ᵥ y = y ⬝ᵥ productGram G *ᵥ x := by
    have : (productGram G)ᵀ = productGram G := hG.isHermitian.eq
    rw [dotProduct_mulVec, ← mulVec_transpose, this, dotProduct_comm]
  obtain hv | hv := eq_or_ne v 0
  · simp [hv]
  have hN : 0 < v ⬝ᵥ productGram G *ᵥ v := by simpa using hG.dotProduct_mulVec_pos hv
  have h0 : v ⬝ᵥ productGram G *ᵥ J *ᵥ v = 0 := by
    have : v ⬝ᵥ productGram G *ᵥ J *ᵥ v = -(v ⬝ᵥ productGram G *ᵥ J *ᵥ v) := by
      conv_lhs => rw [hsy, hm, mulVec_mulVec, hs, neg_mulVec, dotProduct_neg, ← mulVec_mulVec]
    linarith
  have h1 : J *ᵥ v ⬝ᵥ productGram G *ᵥ J *ᵥ v = v ⬝ᵥ productGram G *ᵥ v := by
    rw [hm, mulVec_mulVec, mulVec_mulVec, ho]
  have h3 : u ⬝ᵥ productGram G *ᵥ J *ᵥ v = -(v ⬝ᵥ productGram G *ᵥ J *ᵥ u) := by
    rw [hsy, hm, mulVec_mulVec, hs, neg_mulVec, dotProduct_neg, ← mulVec_mulVec]
  have h4 := hG.posSemidef.dotProduct_mulVec_nonneg ((v ⬝ᵥ productGram G *ᵥ v) • u -
    (v ⬝ᵥ productGram G *ᵥ u) • v + (v ⬝ᵥ productGram G *ᵥ J *ᵥ u) • J *ᵥ v)
  simp only [star_trivial, mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_sub,
    dotProduct_smul, add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul, h0, h1, h3,
    hsy u v, hsy (J *ᵥ v) u, hsy (J *ᵥ v) v] at h4
  exact nonneg_of_mul_nonneg_right (by linarith) hN

/-- The form `g(·, J ·)` of an almost complex structure with `J (∂/∂t) = f`. -/
private theorem exists_eq_block (hG : (productGram G).PosDef) (h2 : J * J = -1)
    (ho : Jᵀ * productGram G * J = productGram G) (hf : J *ᵥ Pi.single 0 1 = Fin.cons 0 f) :
    ∃ q, productGram G * J = block 0 (-(G *ᵥ f)) (G *ᵥ f) (crossMatrix q) := by
  have hs := transpose_mul_productGram h2 ho
  have ht : (productGram G)ᵀ = productGram G := hG.isHermitian.eq
  have h : (productGram G * J)ᵀ = -(productGram G * J) := by rw [transpose_mul, ht, hs]
  have h0 (i : Fin 4) : (productGram G * J) i 0 = Fin.cons (α := fun _ => ℝ) 0 (G *ᵥ f) i := by
    have : (productGram G * J) *ᵥ Pi.single 0 1 = Fin.cons 0 (G *ᵥ f) := by
      rw [← mulVec_mulVec, hf]
      ext i
      refine Fin.cases ?_ (fun i => ?_) i <;>
      simp [productGram, mulVec, dotProduct, Fin.sum_univ_succ]
    simpa using congrFun this i
  have h' (i j : Fin 4) : (productGram G * J) j i = -(productGram G * J) i j := congrFun₂ h i j
  refine ⟨![(productGram G * J) 3 2, (productGram G * J) 1 3, (productGram G * J) 2 1], ?_⟩
  have e1 : (productGram G * J) 1 0 = (G *ᵥ f) 0 := h0 1
  have e2 : (productGram G * J) 2 0 = (G *ᵥ f) 1 := h0 2
  have e3 : (productGram G * J) 3 0 = (G *ᵥ f) 2 := h0 3
  rw [block_crossMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  all_goals
    linarith [h' 0 0, h' 1 1, h' 2 2, h' 3 3, h' 0 1, h' 0 2, h' 0 3, h' 1 2, h' 1 3, h' 2 3]

private theorem det_productGram (G : Matrix (Fin 3) (Fin 3) ℝ) : (productGram G).det = G.det := by
  have h : productGram G = !![1, 0, 0, 0; 0, G 0 0, G 0 1, G 0 2; 0, G 1 0, G 1 1, G 1 2;
      0, G 2 0, G 2 1, G 2 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h, det_succ_row_zero]
  simp [Fin.sum_univ_four, det_fin_three]

private theorem det_block_crossMatrix (p q : Fin 3 → ℝ) :
    (block 0 (-p) p (crossMatrix q)).det = (p ⬝ᵥ q) ^ 2 := by
  rw [block_crossMatrix, det_succ_row_zero]
  simp [Fin.sum_univ_four, det_fin_three, Fin.succAbove, dotProduct, Fin.sum_univ_three]
  ring

private theorem eq_fieldMatrix (hG : G.PosDef) (hP : (productGram G).PosDef) (h2 : J * J = -1)
    (ho : Jᵀ * productGram G * J = productGram G)
    (hp : ∀ v u : Fin 4 → ℝ, 0 ≤ (Matrix.of ![v, J *ᵥ v, u, J *ᵥ u]).det)
    (hf : J *ᵥ Pi.single 0 1 = Fin.cons 0 f) : J = fieldMatrix G f := by
  obtain ⟨q, hq⟩ := exists_eq_block hP h2 ho hf
  have hs := transpose_mul_productGram h2 ho
  have hd : 0 < G.det := hG.det_pos
  have hu : IsUnit (productGram G).det := by rw [det_productGram]; exact hd.ne'.isUnit
  have hc2 : (G *ᵥ f ⬝ᵥ q) ^ 2 = G.det := by
    have h1 := congrArg Matrix.det hq
    rw [det_mul, det_productGram, det_block_crossMatrix] at h1
    have h3 : J.det * J.det = 1 := by
      have := congrArg Matrix.det h2
      rw [det_mul, det_neg, det_one] at this
      norm_num at this
      exact this
    have h4 : J.det = 1 := by
      obtain h | h := mul_self_eq_one_iff.1 h3
      · exact h
      · rw [h] at h1
        nlinarith [sq_nonneg (G *ᵥ f ⬝ᵥ q)]
    rw [← h1, h4, mul_one]
  have hc : 0 < G *ᵥ f ⬝ᵥ q := by
    have h0 : G *ᵥ f ⬝ᵥ q ≠ 0 := fun h => hd.ne' (by rw [← hc2, h]; simp)
    refine lt_of_le_of_ne (not_lt.1 fun hc => ?_) h0.symm
    let L : (Fin 4 → ℝ) →ₗ[ℝ] ℝ × ℝ :=
      ((LinearMap.proj 0).comp (productGram G * J).mulVecLin).prod
        ((LinearMap.proj 0).comp (productGram G).mulVecLin)
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1
      (LinearMap.ker_ne_bot_of_finrank_lt (f := L) (by simp))
    have h1 : ((productGram G * J) *ᵥ u) 0 = 0 ∧ (productGram G *ᵥ u) 0 = 0 := by
      simpa [L] using hu
    have h3 := det_complexLines h2 ho hs hq (Pi.single 0 1) u
    have h4 : 0 < u ⬝ᵥ productGram G *ᵥ u := by simpa using hP.dotProduct_mulVec_pos hu0
    rw [mulVec_mulVec] at h3
    have h5 := hp (Pi.single 0 1) u
    have h6 : productGram G 0 0 = 1 := rfl
    simp only [h1, mulVec_single, single_dotProduct] at h3 h5
    simp at h3 h5
    nlinarith
  have hc' : G *ᵥ f ⬝ᵥ q = √G.det := by rw [← hc2, Real.sqrt_sq hc.le]
  have h1 : block 0 (-(G *ᵥ f)) (G *ᵥ f) (crossMatrix q) *ᵥ Fin.cons 0 f =
      -(productGram G *ᵥ Pi.single 0 1) := by
    rw [← hq, ← hf, mulVec_mulVec, Matrix.mul_assoc, h2, Matrix.mul_neg, Matrix.mul_one, neg_mulVec]
  have h3 : G *ᵥ f ⬝ᵥ f = 1 ∧ crossMatrix q *ᵥ f = 0 := by
    have e (s : ℝ) (b g v : Fin 3 → ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ) :
        block s b g C *ᵥ Fin.cons 0 v = Fin.cons (b ⬝ᵥ v) (C *ᵥ v) := by
      ext i
      refine Fin.cases ?_ (fun i => ?_) i <;>
      simp [block, mulVec, dotProduct, Fin.sum_univ_succ]
    rw [e] at h1
    refine ⟨?_, funext fun i => ?_⟩
    · simpa [productGram] using congrFun h1 0
    · simpa [productGram] using congrFun h1 i.succ
  have h4 : q = √G.det • f := by
    have := congrArg (· *ᵥ f) (crossMatrix_mul (G *ᵥ f) q)
    simp only [← mulVec_mulVec, h3.2, mulVec_zero, sub_mulVec, vecMulVec_mulVec, smul_mulVec,
      one_mulVec, h3.1, hc'] at this
    simpa using (sub_eq_zero.1 this.symm)
  refine (isUnit_iff_isUnit_det _ |>.2 hu).mul_left_cancel ?_
  rw [hq, productGram_mul_fieldMatrix hG, h4]

/-- **The field determines the almost complex structure**: two of them at a point, orthogonal and
positive, with the same value `J (∂/∂t)` agree. -/
theorem complexStructure_eq_of_field_eq (hG : G.PosDef) {J' : Matrix (Fin 4) (Fin 4) ℝ}
    (h : J * J = -1 ∧ Jᵀ * productGram G * J = productGram G ∧
      ∀ v u, 0 ≤ (Matrix.of ![v, J *ᵥ v, u, J *ᵥ u]).det)
    (h' : J' * J' = -1 ∧ J'ᵀ * productGram G * J' = productGram G ∧
      ∀ v u, 0 ≤ (Matrix.of ![v, J' *ᵥ v, u, J' *ᵥ u]).det)
    (he : J *ᵥ Pi.single 0 1 = J' *ᵥ Pi.single 0 1) : J = J' := by
  have hP := posDef_productGram hG
  have h0 : J *ᵥ Pi.single 0 1 = Fin.cons 0 fun k : Fin 3 => J k.succ 0 := by
    have h1 := congrFun₂ (transpose_mul_productGram h.1 h.2.1) 0 0
    have h2 : (Jᵀ * productGram G) 0 0 = J 0 0 ∧ (productGram G * J) 0 0 = J 0 0 := by
      constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, productGram]
    rw [Matrix.neg_apply, h2.1, h2.2] at h1
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using (by linarith : J 0 0 = 0)
    · simp
  rw [eq_fieldMatrix hG hP h.1 h.2.1 h.2.2 h0, eq_fieldMatrix hG hP h'.1 h'.2.1 h'.2.2 (he ▸ h0)]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] {K : Set Y} {A : BifoldAtlas 3 I Y K}

private theorem fieldMatrix_lift {D G' : Matrix (Fin 3) (Fin 3) ℝ} (hD : 0 < D.det)
    (h : Dᵀ * G' * D = G) (f : Fin 3 → ℝ) :
    productGram D * fieldMatrix G f = fieldMatrix G' (D *ᵥ f) * productGram D := by
  have h1 : G *ᵥ f = Dᵀ *ᵥ (G' *ᵥ D *ᵥ f) := by
    rw [← h, mulVec_mulVec, mulVec_mulVec]
  have h2 := transpose_mul_crossMatrix_mul Dᵀ (G' *ᵥ D *ᵥ f)
  have h3 : √G.det = D.det * √G'.det := by
    rw [← h, det_mul, det_mul, det_transpose, mul_comm (D.det * _), ← mul_assoc,
      Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hD.le]
  rw [← h1, transpose_transpose, det_transpose] at h2
  change block 1 0 0 D * _ = _ * block 1 0 0 D
  rw [fieldMatrix, fieldMatrix, block_mul, block_mul]
  congr 1
  · simp
  · rw [h1, mulVec_transpose, neg_vecMul]
    simp
  · simp
  · have h4 : D * (crossMatrix (G *ᵥ f) * G) = D.det • (crossMatrix (G' *ᵥ D *ᵥ f) * G' * D) := by
      have h5 (X : Matrix (Fin 3) (Fin 3) ℝ) : D * (X * G) = D * X * Dᵀ * G' * D := by
        rw [← h]
        simp only [Matrix.mul_assoc]
      rw [h5, h2, Matrix.smul_mul, Matrix.smul_mul]
    rw [Matrix.mul_smul, h4, h3, smul_smul, mul_inv, mul_comm (D.det)⁻¹, mul_assoc,
      inv_mul_cancel₀ hD.ne', mul_one, Matrix.smul_mul]
    simp

/-- **The fields are the invariant almost complex structures of the cylinder.** A vector field on an
oriented bifold is an `OrbifoldField` exactly when it is `J (∂/∂t)` for an almost complex structure
`J` of the cylinder that is invariant under translation, orthogonal for the product metric,
positive and smooth in the orbifold charts. -/
theorem exists_orbifoldField_iff {g : BifoldMetric A} (hA : A.IsOriented)
    (f : A.Index → Coord 3 → Coord 3) :
    (∃ ξ : OrbifoldField g, ξ.toFun = f) ↔
      ∃ J : A.Index → Coord 3 → Matrix (Fin 4) (Fin 4) ℝ,
        (∀ i μ ν, ContDiffOn ℝ ∞ (fun x => J i x μ ν) (A.domain i)) ∧
        (∀ i, ∀ x ∈ A.domain i, J i x * J i x = -1 ∧
          (J i x)ᵀ * productGram (g.gram i x) * J i x = productGram (g.gram i x) ∧
          (∀ v u, 0 ≤ (Matrix.of ![v, J i x *ᵥ v, u, J i x *ᵥ u]).det) ∧
          J i x *ᵥ Pi.single 0 1 = Fin.cons 0 (f i x)) ∧
        ∀ i j U ψ, A.IsLift i j U ψ → ∀ r ∈ U,
          productGram (jacobian ψ r) * J i r = J j (ψ r) * productGram (jacobian ψ r) := by
  have hg (i) {x : Coord 3} (v : Coord 3) : ∑ μ, ∑ ν, g.gram i x μ ν * v μ * v ν =
      ⇑v ⬝ᵥ g.gram i x *ᵥ ⇑v := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨?_, fun ⟨J, hJ, hx, hl⟩ =>
    ⟨⟨f, fun i => ?_, fun i x hxi => ?_, fun i j U ψ hψ r hr => ?_⟩, rfl⟩⟩
  · rintro ⟨ξ, rfl⟩
    refine ⟨fun i x => fieldMatrix (g.gram i x) (ξ.toFun i x), fun i μ ν => ?_, fun i x hx => ?_,
      fun i j U ψ hψ r hr => ?_⟩
    · have h1 (k) : ContDiffOn ℝ ∞ (fun x => ξ.toFun i x k) (A.domain i) :=
        contDiffOn_euclidean.1 (ξ.contDiffOn_toFun i) k
      have h2 (k l) := g.contDiffOn_gram i k l
      have h3 : ContDiffOn ℝ ∞ (fun x => √(g.gram i x).det) (A.domain i) := by
        refine ContDiffOn.sqrt ?_ fun x hx => (g.posDef_gram i x hx).det_pos.ne'
        simp only [det_fin_three]
        fun_prop
      have h4 : ContDiffOn ℝ ∞ (fun x => (√(g.gram i x).det)⁻¹) (A.domain i) :=
        h3.inv fun x hx => (Real.sqrt_pos.2 (g.posDef_gram i x hx).det_pos).ne'
      have h5 (k) : ContDiffOn ℝ ∞ (fun x => (g.gram i x *ᵥ ⇑(ξ.toFun i x)) k) (A.domain i) := by
        simp only [mulVec, dotProduct, Fin.sum_univ_three]
        fun_prop
      refine Fin.cases (Fin.cases ?_ (fun l => ?_) ν) (fun k => Fin.cases ?_ (fun l => ?_) ν) μ
      · exact contDiffOn_const
      · exact (h5 l).neg
      · exact h1 k
      · refine h4.mul ?_
        have h6 (m) : ContDiffOn ℝ ∞
            (fun x => crossMatrix (g.gram i x *ᵥ ⇑(ξ.toFun i x)) k m) (A.domain i) := by
          fin_cases k <;> fin_cases m <;> simp only [crossMatrix] <;>
          first | exact contDiffOn_const | exact h5 _ | exact (h5 _).neg
        simp only [Matrix.mul_apply, Fin.sum_univ_three]
        fun_prop
    · have hG := g.posDef_gram i x hx
      have hu := (hg i (ξ.toFun i x)).symm.trans (ξ.unit i x hx)
      have hP := posDef_productGram hG
      have h2 := fieldMatrix_mul_self hG hu
      have hH := productGram_mul_fieldMatrix hG (ξ.toFun i x)
      have hs : (fieldMatrix (g.gram i x) (ξ.toFun i x))ᵀ * productGram (g.gram i x) =
          -(productGram (g.gram i x) * fieldMatrix (g.gram i x) (ξ.toFun i x)) := by
        have ht : (productGram (g.gram i x))ᵀ = productGram (g.gram i x) := hP.isHermitian.eq
        conv_lhs => rw [← ht]
        rw [← transpose_mul, hH, block_transpose, transpose_crossMatrix, neg_block]
        simp
      have ho : (fieldMatrix (g.gram i x) (ξ.toFun i x))ᵀ * productGram (g.gram i x) *
          fieldMatrix (g.gram i x) (ξ.toFun i x) = productGram (g.gram i x) := by
        rw [hs, Matrix.neg_mul, Matrix.mul_assoc, h2]
        simp
      refine ⟨h2, ho, det_nonneg hP h2 ho hH ?_, block_mulVec_single _ _ _ _⟩
      rw [dotProduct_smul, dotProduct_comm, hu]
      simpa using Real.sqrt_pos.2 hG.det_pos
    · have h := fieldMatrix_lift (hA i j U ψ hψ r hr) (g.gram_lift i j U ψ hψ r hr) (ξ.toFun i r)
      rw [h, GaugeAnalysis.BifoldCone.jacobian_mulVec, ξ.fderiv_lift i j U ψ hψ r hr]
  · refine contDiffOn_euclidean.2 fun k => (hJ i k.succ 0).congr fun x hx' => ?_
    simpa using (congrFun (hx i x hx').2.2.2 k.succ).symm
  · obtain ⟨-, ho, -, hf⟩ := hx i x hxi
    have h := congrArg (fun M => Pi.single 0 1 ⬝ᵥ M *ᵥ Pi.single 0 1) ho
    simp only [← mulVec_mulVec, hf] at h
    rw [dotProduct_mulVec, vecMul_transpose, hf] at h
    rw [(productGram_mulVec _ _).1, (productGram_mulVec _ 0).2] at h
    rw [hg]
    simpa [dotProduct, Fin.sum_univ_succ] using h
  · have h := congrArg (· *ᵥ Pi.single 0 1) (hl i j U ψ hψ r hr)
    simp only [← mulVec_mulVec, (hx i r (hψ.2.1 hr)).2.2.2] at h
    rw [(productGram_mulVec _ _).1, (productGram_mulVec _ 0).2,
      (hx j _ (hψ.2.2.1 hr)).2.2.2, GaugeAnalysis.BifoldCone.jacobian_mulVec] at h
    ext k
    simpa using congrFun h k.succ

end FarTopology.Excision
