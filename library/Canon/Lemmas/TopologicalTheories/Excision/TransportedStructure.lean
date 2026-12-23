/-
The almost complex structure of the cylinder after an excision.
-/
import Canon.Lemmas.TopologicalTheories.Excision.ComplexStructureHomotopy
import Canon.Lemmas.TopologicalTheories.Excision.ComplexTori
import Canon.Lemmas.Gauge.KirkKlassen.FrameSign
import Canon.Lemmas.FurtherProofs.Excision.NonIntegral

/-!
# The almost complex structure after an excision

The signs of auxiliary data come from an almost complex structure of the cylinder, which the data
hold as a unit vector field.  If an invariant almost complex structure is cut and glued, then its
field is transported, whatever the metrics on the two sides are.  If the metrics agree off the tori,
the second field is the first one, cut and glued, exactly when the second orthogonal structure is
the first one, cut and glued.

## Main results

* `FarTopology.Excision.TorusExcision.isTransported_of_isCutAndGlued`: for any metrics the fields of
  structures that are cut and glued are transported.
* `FarTopology.Excision.TorusExcision.isTransported_iff_complexStructure`: the converse, if the
  identification of the complements is an isometry.
-/

open scoped Manifold ContDiff Matrix
open Set Matrix Module
open InstantonWeb

noncomputable section

namespace FarTopology.Excision

/-- The matrix of a product acts on the time and on the slice. -/
private theorem productGram_mulVec_cons (P : Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ) (v : Fin 3 → ℝ) :
    productGram P *ᵥ Fin.cons s v = Fin.cons s (P *ᵥ v) := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i <;>
  simp [productGram, mulVec, dotProduct, Fin.sum_univ_succ]

/-- The matrix of a product of matrices. -/
private theorem productGram_mul (P Q : Matrix (Fin 3) (Fin 3) ℝ) :
    productGram P * productGram Q = productGram (P * Q) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
  simp [productGram, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The transpose of the matrix of a product. -/
private theorem transpose_productGram (P : Matrix (Fin 3) (Fin 3) ℝ) :
    (productGram P)ᵀ = productGram Pᵀ := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
  simp [productGram]

/-- The determinant of the matrix of a product. -/
private theorem det_productGram (P : Matrix (Fin 3) (Fin 3) ℝ) :
    (productGram P).det = P.det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun k _ => by simp [productGram]]
  simp [productGram, submatrix]
  rfl

/-- Symmetric matrices with the same quadratic form agree. -/
private theorem eq_of_dotProduct_mulVec_self {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (h : ∀ v, v ⬝ᵥ A *ᵥ v = v ⬝ᵥ B *ᵥ v) : A = B := by
  ext i j
  have h1 := h (Pi.single i 1)
  have h2 := h (Pi.single j 1)
  have h3 := h (Pi.single i 1 + Pi.single j 1)
  simp only [mulVec_add, dotProduct_add, add_dotProduct, single_dotProduct, mulVec_single, one_mul,
    MulOpposite.op_one, one_smul, col_apply] at h1 h2 h3
  rw [hA.apply i j, hB.apply i j] at h3
  linarith

/-- An isometry of positive determinant that carries the field of one structure to that of another
one carries the structures to each other. -/
private theorem mul_eq_mul_of_mulVec_eq {G G' P : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef)
    (hP : 0 < P.det) (hPG : Pᵀ * G' * P = G) {J J' : Matrix (Fin 4) (Fin 4) ℝ}
    (h : J * J = -1 ∧ Jᵀ * productGram G * J = productGram G ∧
      ∀ v u, 0 ≤ (Matrix.of ![v, J *ᵥ v, u, J *ᵥ u]).det)
    (h' : J' * J' = -1 ∧ J'ᵀ * productGram G' * J' = productGram G' ∧
      ∀ v u, 0 ≤ (Matrix.of ![v, J' *ᵥ v, u, J' *ᵥ u]).det)
    {f : Fin 3 → ℝ} (hf : J *ᵥ Pi.single 0 1 = Fin.cons 0 f)
    (hf' : J' *ᵥ Pi.single 0 1 = Fin.cons 0 (P *ᵥ f)) :
    productGram P * J = J' * productGram P := by
  have hMd : (productGram P).det = P.det := det_productGram P
  have h3 : (productGram P)ᵀ * productGram G' * productGram P = productGram G := by
    rw [transpose_productGram, productGram_mul, productGram_mul, hPG]
  have he : productGram P *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
    have he : (Pi.single 0 1 : Fin 4 → ℝ) = Fin.cons 1 0 := by
      ext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    rw [he, productGram_mulVec_cons, mulVec_zero]
  have hfP : productGram P *ᵥ Fin.cons 0 f = Fin.cons 0 (P *ᵥ f) := productGram_mulVec_cons P 0 f
  generalize productGram P = M at *
  have hu : IsUnit M.det := (hMd ▸ hP).ne'.isUnit
  have h1 : M * M⁻¹ = 1 := mul_nonsing_inv _ hu
  have h2 : M⁻¹ * M = 1 := nonsing_inv_mul _ hu
  have key : J = M⁻¹ * J' * M := by
    refine complexStructure_eq_of_field_eq hG h ⟨?_, ?_, fun v u => ?_⟩ ?_
    · calc M⁻¹ * J' * M * (M⁻¹ * J' * M) = M⁻¹ * (J' * (M * M⁻¹) * J') * M := by
            simp only [Matrix.mul_assoc]
        _ = -1 := by
            rw [h1, Matrix.mul_one, h'.1, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, h2]
    · have h4 : M⁻¹ᵀ * Mᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
      have h5 : Mᵀ * M⁻¹ᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
      calc (M⁻¹ * J' * M)ᵀ * productGram G * (M⁻¹ * J' * M)
          = Mᵀ * (J'ᵀ * ((M⁻¹ᵀ * Mᵀ) * productGram G' * (M * M⁻¹)) * J') * M := by
            rw [← h3, transpose_mul, transpose_mul]
            simp only [Matrix.mul_assoc]
        _ = productGram G := by
            rw [h1, h4, Matrix.one_mul, Matrix.mul_one, h'.2.1, h3]
    · have h6 : Matrix.of ![v, (M⁻¹ * J' * M) *ᵥ v, u, (M⁻¹ * J' * M) *ᵥ u] * Mᵀ =
          Matrix.of ![M *ᵥ v, J' *ᵥ (M *ᵥ v), M *ᵥ u, J' *ᵥ (M *ᵥ u)] := by
        have h7 (w : Fin 4 → ℝ) : ((M⁻¹ * J' * M) *ᵥ w) ᵥ* Mᵀ = J' *ᵥ (M *ᵥ w) := by
          rw [vecMul_transpose, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc,
            ← Matrix.mul_assoc, h1, Matrix.one_mul]
        ext i j
        fin_cases i
        · exact congrFun (vecMul_transpose M v) j
        · exact congrFun (h7 v) j
        · exact congrFun (vecMul_transpose M u) j
        · exact congrFun (h7 u) j
      refine nonneg_of_mul_nonneg_left (b := Mᵀ.det) ?_ (by rw [det_transpose, hMd]; exact hP)
      rw [← det_mul, h6]
      exact h'.2.2 _ _
    · rw [hf, ← mulVec_mulVec, he, ← mulVec_mulVec, hf', ← hfP, mulVec_mulVec, h2, one_mulVec]
  rw [key, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul]

variable {X X' : TwistedLink}

/-- At a point off the tori and the link, with the coordinates `x` in the chart `i` and `x'` in the
chart `j` of the image, the identification of the complements carries the vector `v` to `v'`. -/
def TorusExcision.Carries (D : TorusExcision X X') (a : TwistedFloerData X (dualClasses D.tori))
    (a' : TwistedFloerData X' (dualClasses D.symm.tori)) (i : a.atlas.Index) (x : Coord 3)
    (j : a'.atlas.Index) (x' v v' : Coord 3) : Prop :=
  x ∈ a.atlas.domain i ∧ x' ∈ a'.atlas.domain j ∧ a.atlas.chart i x ∉ D.tori ∪ X.link ∧
    a'.atlas.chart j x' = D.cut (a.atlas.chart i x) ∧
    mfderiv (𝓡 3) (𝓡 3) D.cut (a.atlas.chart i x)
      (mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (a.atlas.chart i) x v) =
        mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (a'.atlas.chart j) x' v'

/-- The almost complex structure `J'` of the cylinder after an excision is obtained from `J` by
cutting and gluing: off the tori and the link the identification of the complements carries `J v` to
`J' v'` if it carries `v` to `v'`, the time being kept.  The structures are given by their matrices
in the orbifold charts and need not be orthogonal for any metric. -/
def TorusExcision.IsCutAndGlued (D : TorusExcision X X') (a : TwistedFloerData X (dualClasses D.tori))
    (a' : TwistedFloerData X' (dualClasses D.symm.tori))
    (J : a.atlas.Index → Coord 3 → Matrix (Fin 4) (Fin 4) ℝ)
    (J' : a'.atlas.Index → Coord 3 → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ i x j x' v v', D.Carries a a' i x j x' v v' → ∀ s : ℝ,
    ∃ (t : ℝ) (w w' : Coord 3), J i x *ᵥ Fin.cons s v = Fin.cons t w ∧
      J' j x' *ᵥ Fin.cons s v' = Fin.cons t w' ∧ D.Carries a a' i x j x' w w'

/-- The direction of time in coordinates. -/
private theorem single_zero_one : (Pi.single 0 1 : Fin 4 → ℝ) = Fin.cons 1 0 := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

/-- The values at the direction of time correspond. -/
private theorem TorusExcision.IsCutAndGlued.exists_carries {D : TorusExcision X X'}
    {a : TwistedFloerData X (dualClasses D.tori)}
    {a' : TwistedFloerData X' (dualClasses D.symm.tori)}
    {J : a.atlas.Index → Coord 3 → Matrix (Fin 4) (Fin 4) ℝ}
    {J' : a'.atlas.Index → Coord 3 → Matrix (Fin 4) (Fin 4) ℝ} (h : D.IsCutAndGlued a a' J J')
    {i : a.atlas.Index} {x : Coord 3} (hx : x ∈ a.atlas.domain i) {j : a'.atlas.Index}
    {x' : Coord 3} (hx' : x' ∈ a'.atlas.domain j) (hT : a.atlas.chart i x ∉ D.tori)
    (hK : a.atlas.chart i x ∉ X.link) (hc : a'.atlas.chart j x' = D.cut (a.atlas.chart i x)) :
    ∃ (t : ℝ) (w w' : Coord 3), J i x *ᵥ Pi.single 0 1 = Fin.cons t w ∧
      J' j x' *ᵥ Pi.single 0 1 = Fin.cons t w' ∧ D.Carries a a' i x j x' w w' := by
  rw [single_zero_one]
  exact h i x j x' 0 0 ⟨hx, hx', not_or.2 ⟨hT, hK⟩, hc,
    (congrArg _ (map_zero _)).trans ((map_zero _).trans (map_zero _).symm)⟩ 1

/-- The field of data has length one. -/
private theorem dotProduct_field {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {K : Set Y} {A : BifoldAtlas 3 (𝓡 3) Y K}
    {g : BifoldMetric A} (ξ : OrbifoldField g) {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) :
    ⇑(ξ.toFun i x) ⬝ᵥ g.gram i x *ᵥ ⇑(ξ.toFun i x) = 1 := by
  rw [← ξ.unit i x hx]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The part along the bifold of the value at the direction of time. -/
private theorem eq_horizontal {ι : Type*} {J : ι → Coord 3 → Matrix (Fin 4) (Fin 4) ℝ} {i : ι}
    {x w : Coord 3} {t : ℝ} (h : J i x *ᵥ Pi.single 0 1 = Fin.cons t w) :
    w = WithLp.toLp 2 fun k => J i x k.succ 0 := by
  ext k
  simpa using (congrFun h k.succ).symm

/-- The part of `J (∂/∂t)` along the bifold has positive length. -/
private theorem speed_pos {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    {K : Set Y} {A : BifoldAtlas 3 (𝓡 3) Y K} {g : BifoldMetric A}
    {J : A.Index → Coord 3 → Matrix (Fin 4) (Fin 4) ℝ} (hJ : IsInvariantComplexStructure A J)
    {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) :
    0 < IsInvariantComplexStructure.speed g J i x := by
  refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun h => ?_
  have h1 : (hJ.field g).toFun i x = 0 := by
    show (IsInvariantComplexStructure.speed g J i x)⁻¹ • _ = (0 : Coord 3)
    rw [← h, _root_.inv_zero, zero_smul]
  have h2 := (hJ.field g).unit i x hx
  simp [h1] at h2

/-- **Cutting and gluing an almost complex structure, for any metrics.**  Let `J` be an almost
complex structure of the cylinder over `Y` that is invariant under translation, and let `J'` be
obtained from it by cutting and gluing.  If data for `Y` and `Y'` have the unit vector fields of `J`
and `J'`, then the field of the second data is obtained from the first one by cutting and gluing.
Nothing is asked of the metrics. -/
theorem TorusExcision.isTransported_of_isCutAndGlued (D : TorusExcision X X')
    {a : TwistedFloerData X (dualClasses D.tori)}
    {a' : TwistedFloerData X' (dualClasses D.symm.tori)}
    {J : a.atlas.Index → Coord 3 → Matrix (Fin 4) (Fin 4) ℝ}
    (hJ : IsInvariantComplexStructure a.atlas J)
    {J' : a'.atlas.Index → Coord 3 → Matrix (Fin 4) (Fin 4) ℝ}
    (hJ' : IsInvariantComplexStructure a'.atlas J') (h : D.IsCutAndGlued a a' J J')
    (ha : a.field = hJ.field a.metric) (ha' : a'.field = hJ'.field a'.metric) :
    D.IsTransported a a' := by
  intro i x hx j x' hx' hT hK hc
  obtain ⟨t, w, w', h1, h2, -, -, -, -, h3⟩ := h.exists_carries hx hx' hT hK hc
  obtain rfl : w = IsInvariantComplexStructure.horizontal J i x := eq_horizontal h1
  obtain rfl : w' = IsInvariantComplexStructure.horizontal J' j x' := eq_horizontal h2
  have hr := speed_pos hJ (g := a.metric) hx
  have hr' := speed_pos hJ' (g := a'.metric) hx'
  refine ⟨_, div_pos hr' hr, ?_⟩
  have h4 : a.field.toFun i x = (IsInvariantComplexStructure.speed a.metric J i x)⁻¹ •
      IsInvariantComplexStructure.horizontal J i x := by rw [ha]; rfl
  have h5 : IsInvariantComplexStructure.horizontal J' j x' =
      IsInvariantComplexStructure.speed a'.metric J' j x' • a'.field.toFun j x' := by
    rw [ha']
    exact (smul_inv_smul₀ hr'.ne' _).symm
  let L : Coord 3 →L[ℝ] Coord 3 := mfderiv (𝓡 3) (𝓡 3) D.cut (a.atlas.chart i x)
  let P : Coord 3 →L[ℝ] Coord 3 := mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (a.atlas.chart i) x
  let Q : Coord 3 →L[ℝ] Coord 3 := mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (a'.atlas.chart j) x'
  have h6 : L (P (IsInvariantComplexStructure.horizontal J i x)) =
      Q (IsInvariantComplexStructure.horizontal J' j x') := h3
  show L (P (a.field.toFun i x)) = _ • Q (a'.field.toFun j x')
  rw [h4, map_smul, map_smul, h6, h5, map_smul, smul_smul, div_eq_inv_mul]
  rfl

/-- **The almost complex structure after an excision.**  Let `J` and `J'` be the almost complex
structures of data for `Y` and `Y'`, and let the identification of the complements of the tori be an
isometry off the link.  Then the field of the data for `Y'` is obtained by cutting and gluing
exactly when `J'` is: the identification carries `J v` to `J' v'` if it carries `v` to `v'`. -/
theorem TorusExcision.isTransported_iff_complexStructure (D : TorusExcision X X')
    {a : TwistedFloerData X (dualClasses D.tori)}
    {a' : TwistedFloerData X' (dualClasses D.symm.tori)}
    {J : a.atlas.Index → Coord 3 → Matrix (Fin 4) (Fin 4) ℝ} (hJ : a.IsComplexStructure J)
    {J' : a'.atlas.Index → Coord 3 → Matrix (Fin 4) (Fin 4) ℝ} (hJ' : a'.IsComplexStructure J')
    (hg : ∀ i x j x' v v', D.Carries a a' i x j x' v v' →
      v ⬝ᵥ a.metric.gram i x *ᵥ v = v' ⬝ᵥ a'.metric.gram j x' *ᵥ v') :
    D.IsTransported a a' ↔ D.IsCutAndGlued a a' J J' := by
  refine ⟨fun h i x j x' v v' hv s => ?_, fun h i x hx j x' hx' hT hK hc => ?_⟩
  · have hg' := hg i x j x'
    obtain ⟨hx, hx', hTK, hc, hv⟩ := hv
    have hK : a.atlas.chart i x ∉ X.link := fun h => hTK (.inr h)
    have hT : a.atlas.chart i x ∉ D.tori := fun h => hTK (.inl h)
    have hr : a.atlas.IsRegularPoint i x :=
      ⟨hx, not_not.1 fun h => hK ((a.atlas.chart_mem_iff i x hx).2 h)⟩
    have hr' : a'.atlas.IsRegularPoint j x' :=
      ⟨hx', not_not.1 fun h => hK ((D.cut_mem_link_iff hT).1
        (hc ▸ (a'.atlas.chart_mem_iff j x' hx').2 h))⟩
    obtain ⟨P, hP, hLC⟩ := exists_det_pos (o := X'.orientation.toFun (D.cut (a.atlas.chart i x)))
      (L := ((mfderiv (𝓡 3) (𝓡 3) D.cut (a.atlas.chart i x) : Coord 3 →L[ℝ] Coord 3).comp
        (mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (a.atlas.chart i) x : Coord 3 →L[ℝ] Coord 3)).toLinearMap)
      (C := (mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (a'.atlas.chart j) x' :
        Coord 3 →L[ℝ] Coord 3).toLinearMap) (by
          have h1 := Manifold.frameSign_mfderiv_of_preservesAt (D.preserves_cut _ hT) rfl
            (fun k => mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (a.atlas.chart i) x
              (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ)))
          exact h1.trans (a.bifold.isPositive i x hr)) (by
          have h1 := a'.bifold.isPositive j x' hr'
          rw [hc] at h1
          exact h1)
    have hcar (v v' : Coord 3) (h : ⇑v' = P *ᵥ ⇑v) : D.Carries a a' i x j x' v v' :=
      ⟨hx, hx', hTK, hc, (hLC v v').2 h⟩
    obtain ⟨h2, ho, hp, hf⟩ := hJ i x hx
    obtain ⟨h2', ho', hp', hf'⟩ := hJ' j x' hx'
    have hPG : Pᵀ * a'.metric.gram j x' * P = a.metric.gram i x := by
      have hG : (a.metric.gram i x)ᵀ = a.metric.gram i x :=
        (a.metric.posDef_gram i x hx).isHermitian
      have hG' : (a'.metric.gram j x')ᵀ = a'.metric.gram j x' :=
        (a'.metric.posDef_gram j x' hx').isHermitian
      refine eq_of_dotProduct_mulVec_self (by simp [Matrix.IsSymm, hG', Matrix.mul_assoc]) hG
        fun v => ?_
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      exact (hg' _ _ (hcar (WithLp.toLp 2 v) (WithLp.toLp 2 (P *ᵥ v)) rfl)).symm
    -- an isometry keeps the length, so that the factor is one
    obtain ⟨c, hc0, hcf⟩ := h i x hx j x' hx' hT hK hc
    obtain rfl : c = 1 := by
      have h3 := hg' (a.field.toFun i x) (c • a'.field.toFun j x')
        ⟨hx, hx', hTK, hc, hcf.trans (map_smul _ _ _).symm⟩
      rw [dotProduct_field _ hx, WithLp.ofLp_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
        dotProduct_field _ hx', smul_eq_mul, smul_eq_mul, mul_one] at h3
      nlinarith
    have hff : ⇑(a'.field.toFun j x') = P *ᵥ ⇑(a.field.toFun i x) :=
      (hLC _ _).1 (hcf.trans (one_smul _ _))
    have key := mul_eq_mul_of_mulVec_eq (a.metric.posDef_gram i x hx) hP hPG ⟨h2, ho, hp⟩
      ⟨h2', ho', hp'⟩ hf (hff ▸ hf')
    obtain ⟨t, w, hw⟩ : ∃ t w, J i x *ᵥ Fin.cons s ⇑v = (Fin.cons t w : Fin 4 → ℝ) :=
      ⟨_, _, (Fin.cons_self_tail _).symm⟩
    refine ⟨t, WithLp.toLp 2 w, WithLp.toLp 2 (P *ᵥ w), hw, ?_, hcar _ _ rfl⟩
    rw [(hLC v v').1 hv, ← productGram_mulVec_cons, mulVec_mulVec, ← key, ← mulVec_mulVec, hw,
      productGram_mulVec_cons]
  · obtain ⟨t, w, w', h1, h2, h3⟩ := h.exists_carries hx hx' hT hK hc
    obtain rfl : w = a.field.toFun i x :=
      WithLp.ofLp_injective 2 (Fin.cons_inj.1 (h1.symm.trans (hJ i x hx).2.2.2)).2
    obtain rfl : w' = a'.field.toFun j x' :=
      WithLp.ofLp_injective 2 (Fin.cons_inj.1 (h2.symm.trans (hJ' j x' hx').2.2.2)).2
    exact ⟨1, one_pos, h3.2.2.2.2.trans (one_smul _ _).symm⟩

end FarTopology.Excision
