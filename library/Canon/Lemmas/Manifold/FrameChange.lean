/-
Sobolev classes under a constant change of frame.
-/
import Canon.Lemmas.Manifold.FrameSobolev
import Canon.Lemmas.Manifold.ExpFrame
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Canon.Lemmas.Manifold.ChartVolumeOverlap

/-!
# Constant changes of frame

Let `e` be a frame of vector fields on a manifold and let `A` be an invertible constant matrix.
The fields `∑ j, A i j • e j` form a frame again.  Its derivatives, structure functions and
divergences are combinations with constant coefficients of those of `e`, its volume is the volume
of `e` divided by `|det A|`, and the weak derivatives along its fields are the combinations of
the weak derivatives along the fields of `e`.  So the two frames have the same Sobolev classes
`Manifold.MemFrameL2Sobolev`.

## Main results

* `Manifold.isLocalFrameOn_matrix_smul`
* `Manifold.frameDivergence_matrix_smul`
* `Manifold.frameVolume_matrix_smul`
* `Manifold.memFrameL2Sobolev_matrix_smul_iff`
-/

open scoped Manifold ContDiff ENNReal
open MeasureTheory Set Module

/-- The determinant in a basis of the family of combinations of the basis with the rows of a
matrix as coefficients is the determinant of the matrix. -/
theorem Module.Basis.det_sum_smul {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W]
    [Module ℝ W] (b : Basis ι ℝ W) (A : Matrix ι ι ℝ) :
    b.det (fun i => ∑ j, A i j • b j) = A.det := by
  rw [Basis.det_apply, ← Matrix.det_transpose]
  congr 1
  ext i j
  rw [Matrix.transpose_apply, Basis.toMatrix_apply, map_sum]
  simp [Finsupp.single_apply]

/-- Multiplication of measures by a nonzero finite constant commutes with suprema. -/
theorem MeasureTheory.Measure.smul_iSup {α κ : Type*} [MeasurableSpace α] {r : ℝ≥0∞}
    (h0 : r ≠ 0) (htop : r ≠ ⊤) (μ : κ → Measure α) : r • ⨆ k, μ k = ⨆ k, r • μ k := by
  have mono : ∀ (s : ℝ≥0∞) {μ₁ μ₂ : Measure α}, μ₁ ≤ μ₂ → s • μ₁ ≤ s • μ₂ := by
    intro s μ₁ μ₂ h
    rw [Measure.le_iff] at h ⊢
    intro t ht
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul' le_rfl (h t ht)
  apply le_antisymm
  · have key : ⨆ k, μ k ≤ r⁻¹ • ⨆ k, r • μ k := by
      refine iSup_le fun k => ?_
      have h1 : μ k = r⁻¹ • r • μ k := by
        rw [smul_smul, ENNReal.inv_mul_cancel h0 htop, one_smul]
      rw [h1]
      exact mono _ (le_iSup (fun k => r • μ k) k)
    have h2 := mono r key
    rwa [smul_smul, ENNReal.mul_inv_cancel h0 htop, one_smul] at h2
  · exact iSup_le fun k => mono r (le_iSup μ k)

noncomputable section

namespace Manifold

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The combinations of a frame with the rows of an invertible constant matrix as coefficients
form a frame. -/
theorem isLocalFrameOn_matrix_smul (he : IsLocalFrameOn I E ∞ e univ) {A : Matrix ι ι ℝ}
    (hA : IsUnit A.det) : IsLocalFrameOn I E ∞ (fun i x => ∑ j, A i j • e j x) univ where
  linearIndependent {x} hx := by
    have h := ((he.toBasisAt hx).is_basis_iff_det (v := fun i => ∑ j, A i j • e j x)).2 (by
      have h1 := Basis.det_sum_smul (he.toBasisAt hx) A
      simp only [he.toBasisAt_coe] at h1
      rw [h1]
      exact hA)
    exact h.1
  generating {x} hx := by
    have h := ((he.toBasisAt hx).is_basis_iff_det (v := fun i => ∑ j, A i j • e j x)).2 (by
      have h1 := Basis.det_sum_smul (he.toBasisAt hx) A
      simp only [he.toBasisAt_coe] at h1
      rw [h1]
      exact hA)
    exact h.2.ge
  contMDiffOn i :=
    ContMDiffOn.sum_section fun j _ => (he.contMDiffOn j).const_smul_section (a := A i j)

omit [IsManifold I ∞ M] [DecidableEq ι] in
/-- The derivative along a combination of the frame fields with constant coefficients. -/
theorem frameDeriv_matrix_smul (e : ι → (x : M) → TangentSpace I x) (A : Matrix ι ι ℝ) (i : ι)
    (f : M → V) (x : M) :
    frameDeriv (fun i x => ∑ j, A i j • e j x) i f x = ∑ j, A i j • frameDeriv e j f x := by
  simp only [frameDeriv, map_sum, map_smul]
  rfl

omit [IsManifold I ∞ M] in
/-- The fields of a frame in terms of its combinations with the rows of an invertible matrix:
the coefficients are the rows of the inverse matrix. -/
theorem sum_inv_smul_sum_smul (e : ι → (x : M) → TangentSpace I x) {A : Matrix ι ι ℝ}
    (hA : IsUnit A.det) (l : ι) (x : M) :
    ∑ k, A⁻¹ l k • ∑ j, A k j • e j x = e l x := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hA, Matrix.one_apply]
  simp

/-- The coefficients of a vector in the frame changed by an invertible constant matrix. -/
theorem coeff_matrix_smul (he : IsLocalFrameOn I E ∞ e univ) {A : Matrix ι ι ℝ}
    (hA : IsUnit A.det) (k : ι) (x : M) (v : TangentSpace I x) :
    (isLocalFrameOn_matrix_smul he hA).coeff k x v = ∑ l, he.coeff l x v * A⁻¹ l k := by
  have hx : x ∈ (univ : Set M) := mem_univ x
  have hv : v = ∑ l, he.coeff l x v • e l x := by
    have h := (he.toBasisAt hx).sum_repr v
    simp only [he.toBasisAt_coe] at h
    simp only [IsLocalFrameOn.coeff, dif_pos hx, Basis.coord_apply]
    exact h.symm
  have hl : ∀ l, (isLocalFrameOn_matrix_smul he hA).coeff k x (e l x) = A⁻¹ l k := by
    intro l
    rw [← sum_inv_smul_sum_smul e hA l x]
    exact (isLocalFrameOn_matrix_smul he hA).coeff_sum_smul hx (fun k => A⁻¹ l k) k
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, hl, smul_eq_mul]

/-- The bracket is additive in its first argument over combinations of the frame fields with
constant coefficients. -/
theorem mlieBracket_sum_smul_left [CompleteSpace E] (he : IsLocalFrameOn I E ∞ e univ)
    (a : ι → ℝ) (W : (x : M) → TangentSpace I x) (x : M) :
    VectorField.mlieBracket I (fun y => ∑ j, a j • e j y) W x =
      ∑ j, a j • VectorField.mlieBracket I (e j) W x := by
  have hd : ∀ l, MDiffAt (T% (e l)) x := fun l =>
    ((he.contMDiffOn l).contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)
  have key : ∀ s : Finset ι, VectorField.mlieBracket I (fun y => ∑ j ∈ s, a j • e j y) W x =
      ∑ j ∈ s, a j • VectorField.mlieBracket I (e j) W x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact congr_fun (VectorField.mlieBracket_zero_left (I := I) (W := W)) x
    | insert j s hj ih =>
      have h1 : (fun y => ∑ l ∈ insert j s, a l • e l y) =
          (a j • e j) + fun y => ∑ l ∈ s, a l • e l y := by
        funext y
        rw [Finset.sum_insert hj]
        rfl
      have d1 : MDiffAt (T% (a j • e j)) x := (hd j).smul_const_section
      have d2 : MDiffAt (T% (fun y => ∑ l ∈ s, a l • e l y)) x :=
        MDifferentiableAt.sum_section fun l _ => (hd l).smul_const_section
      rw [h1, VectorField.mlieBracket_add_left d1 d2, Finset.sum_insert hj, ih,
        VectorField.mlieBracket_const_smul_left (hd j)]
  exact key Finset.univ

/-- The bracket is additive in its second argument over combinations of the frame fields with
constant coefficients. -/
theorem mlieBracket_sum_smul_right [CompleteSpace E] (he : IsLocalFrameOn I E ∞ e univ)
    (a : ι → ℝ) (W : (x : M) → TangentSpace I x) (x : M) :
    VectorField.mlieBracket I W (fun y => ∑ j, a j • e j y) x =
      ∑ j, a j • VectorField.mlieBracket I W (e j) x := by
  rw [VectorField.mlieBracket_swap_apply, mlieBracket_sum_smul_left he a W x,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [VectorField.mlieBracket_swap_apply (V := W), smul_neg]

/-- The structure functions of a frame changed by an invertible constant matrix. -/
theorem structureFunction_matrix_smul [CompleteSpace E] (he : IsLocalFrameOn I E ∞ e univ)
    {A : Matrix ι ι ℝ} (hA : IsUnit A.det) (i j k : ι) (x : M) :
    structureFunction (isLocalFrameOn_matrix_smul he hA) i j k x =
      ∑ a, ∑ b, ∑ l, A i a * A j b * structureFunction he a b l x * A⁻¹ l k := by
  unfold structureFunction
  have h2 : ∀ a, VectorField.mlieBracket I (e a) (fun y => ∑ b, A j b • e b y) x =
      ∑ b, A j b • VectorField.mlieBracket I (e a) (e b) x :=
    fun a => mlieBracket_sum_smul_right he (fun b => A j b) (e a) x
  rw [coeff_matrix_smul he hA, mlieBracket_sum_smul_left he (fun a => A i a)]
  simp only [h2, map_sum, map_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The divergence of the fields of a frame changed by an invertible constant matrix. -/
theorem frameDivergence_matrix_smul [CompleteSpace E] (he : IsLocalFrameOn I E ∞ e univ)
    {A : Matrix ι ι ℝ} (hA : IsUnit A.det) (i : ι) (x : M) :
    frameDivergence (isLocalFrameOn_matrix_smul he hA) i x =
      ∑ b, A i b * frameDivergence he b x := by
  unfold frameDivergence
  have h1 : ∀ j, structureFunction (isLocalFrameOn_matrix_smul he hA) j i j x =
      ∑ b, ∑ a, ∑ l, A i b * (structureFunction he a b l x * (A⁻¹ l j * A j a)) := by
    intro j
    rw [structureFunction_matrix_smul he hA, Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun l _ => by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hA, Matrix.one_apply]
  simp

end Calculus

section Volume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] in
/-- The density of the chart volume of a frame changed by an invertible constant matrix `A`, at
the coordinates of a point of the chart: that of the frame divided by `|det A|`. -/
theorem chartDensity_matrix_smul (he : IsLocalFrameOn I E ∞ e univ) {A : Matrix ι ι ℝ}
    (hA : IsUnit A.det) (x₀ : M) {y : E} (hy : y ∈ (extChartAt I x₀).target) :
    chartDensity (fun i x => ∑ j, A i j • e j x) x₀ y =
      (ENNReal.ofReal |A.det|)⁻¹ * chartDensity e x₀ y := by
  have h0 : ENNReal.ofReal |A.det| ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact abs_pos.mpr hA.ne_zero
  unfold chartDensity
  set x := (extChartAt I x₀).symm y with hxdef
  have hx0 : x ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hy
  have hxx : x ∈ (extChartAt I x).source := mem_extChartAt_source x
  have hT1 : ∀ v : E, tangentCoordChange I x₀ x x (tangentCoordChange I x x₀ x v) = v :=
    fun v => (tangentCoordChange_comp ⟨⟨hxx, hx0⟩, hxx⟩).trans (tangentCoordChange_self hxx)
  have hT2 : ∀ v : E, tangentCoordChange I x x₀ x (tangentCoordChange I x₀ x x v) = v :=
    fun v => (tangentCoordChange_comp ⟨⟨hx0, hxx⟩, hx0⟩).trans (tangentCoordChange_self hx0)
  let Te : E ≃ₗ[ℝ] E := LinearEquiv.ofLinearMap (tangentCoordChange I x x₀ x : E →ₗ[ℝ] E)
    (tangentCoordChange I x₀ x x : E →ₗ[ℝ] E) (LinearMap.ext hT2) (LinearMap.ext hT1)
  let b : Basis ι ℝ E := (he.toBasisAt (mem_univ x)).map Te
  have hb : ∀ j, b j = tangentCoordChange I x x₀ x (e j x) := by
    intro j
    refine (Basis.map_apply _ _ _).trans ?_
    rw [he.toBasisAt_coe]
    rfl
  have hv : (fun i => tangentCoordChange I x x₀ x (∑ j, A i j • e j x)) =
      fun i => ∑ j, A i j • b j := by
    funext i
    simp only [hb]
    exact (map_sum (tangentCoordChange I x x₀ x) (fun j => (A i j • e j x : E)) Finset.univ).trans
      (Finset.sum_congr rfl fun j _ => map_smul (tangentCoordChange I x x₀ x) (A i j) (e j x))
  have hpar : (parallelepiped fun i => tangentCoordChange I x x₀ x (e i x)) =
      parallelepiped b := congr_arg _ (funext fun i => (hb i).symm)
  have h1 := addHaar_parallelepiped_eq_mul (finBasis ℝ E).addHaar b (fun i => ∑ j, A i j • b j)
  rw [Basis.det_sum_smul] at h1
  have hval : (finBasis ℝ E).addHaar
      (parallelepiped fun i => tangentCoordChange I x x₀ x (∑ j, A i j • e j x)) =
      ENNReal.ofReal |A.det| * (finBasis ℝ E).addHaar
        (parallelepiped fun i => tangentCoordChange I x x₀ x (e i x)) :=
    (congr_arg _ (congr_arg _ hv)).trans (h1.trans (congr_arg _ (congr_arg _ hpar.symm)))
  exact (congr_arg Inv.inv hval).trans
    (ENNReal.mul_inv (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top))

omit [BoundarylessManifold I M] in
/-- The volume in a chart of a frame changed by an invertible constant matrix `A` is the volume
of the frame divided by `|det A|`. -/
theorem chartVolume_matrix_smul (he : IsLocalFrameOn I E ∞ e univ) {A : Matrix ι ι ℝ}
    (hA : IsUnit A.det) (x₀ : M) :
    chartVolume (fun i x => ∑ j, A i j • e j x) x₀ =
      (ENNReal.ofReal |A.det|)⁻¹ • chartVolume e x₀ := by
  have h0 : ENNReal.ofReal |A.det| ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact abs_pos.mpr hA.ne_zero
  ext s hs
  rw [Measure.smul_apply, chartVolume_apply _ x₀ hs, chartVolume_apply _ x₀ hs, smul_eq_mul,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 h0)]
  exact setLIntegral_congr_fun (measurableSet_extChartAt_target_inter_preimage x₀ hs)
    fun y hy => chartDensity_matrix_smul he hA x₀ hy.1

omit [BoundarylessManifold I M] in
/-- The volume of a frame changed by an invertible constant matrix `A` is the volume of the
frame divided by `|det A|`. -/
theorem frameVolume_matrix_smul (he : IsLocalFrameOn I E ∞ e univ) {A : Matrix ι ι ℝ}
    (hA : IsUnit A.det) :
    frameVolume (fun i x => ∑ j, A i j • e j x) = (ENNReal.ofReal |A.det|)⁻¹ • frameVolume e := by
  have h0 : ENNReal.ofReal |A.det| ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact abs_pos.mpr hA.ne_zero
  unfold frameVolume
  rw [Measure.smul_iSup (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) (ENNReal.inv_ne_top.2 h0)]
  exact iSup_congr fun x₀ => chartVolume_matrix_smul he hA x₀

variable [CompleteSpace V]

/-- Weak derivatives along the fields of a frame changed by an invertible constant matrix: the
combinations, with the same coefficients, of the weak derivatives along the frame. -/
theorem isWeakFrameDeriv_matrix_smul (he : IsLocalFrameOn I E ∞ e univ) {A : Matrix ι ι ℝ}
    (hA : IsUnit A.det) {f : M → V} {g : ι → M → V} (hg : ∀ j, IsWeakFrameDeriv he j f (g j))
    (i : ι) :
    IsWeakFrameDeriv (isLocalFrameOn_matrix_smul he hA) i f fun x => ∑ j, A i j • g j x := by
  have h0 : (ENNReal.ofReal |A.det|)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
  have htop : (ENNReal.ofReal |A.det|)⁻¹ ≠ ⊤ := by
    rw [ne_eq, ENNReal.inv_eq_top, ENNReal.ofReal_eq_zero, not_le]
    exact abs_pos.mpr hA.ne_zero
  intro w hw hcs
  have h1 := fun j => (hg j w hw hcs).1
  have h2 := fun j => (hg j w hw hcs).2.1
  have h3 := fun j => (hg j w hw hcs).2.2
  have e1 : (fun x => w x • ∑ j, A i j • g j x) = fun x => ∑ j, A i j • (w x • g j x) := by
    funext x
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  have e2 : (fun x => (frameDeriv (fun i x => ∑ j, A i j • e j x) i w x +
      frameDivergence (isLocalFrameOn_matrix_smul he hA) i x * w x) • f x) =
      fun x => ∑ j, A i j • ((frameDeriv e j w x + frameDivergence he j x * w x) • f x) := by
    funext x
    rw [frameDeriv_matrix_smul, frameDivergence_matrix_smul he hA, Finset.sum_mul,
      ← Finset.sum_add_distrib, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, smul_eq_mul]
    congr 1
    ring
  rw [frameVolume_matrix_smul he hA, e1, e2, integrable_smul_measure h0 htop,
    integrable_smul_measure h0 htop, integral_smul_measure, integral_smul_measure]
  have i1 : ∀ j ∈ Finset.univ, Integrable (fun x => A i j • (w x • g j x)) (frameVolume e) :=
    fun j _ => (h1 j).smul (A i j)
  have i2 : ∀ j ∈ Finset.univ, Integrable
      (fun x => A i j • ((frameDeriv e j w x + frameDivergence he j x * w x) • f x))
      (frameVolume e) := fun j _ => (h2 j).smul (A i j)
  refine ⟨integrable_finsetSum _ i1, integrable_finsetSum _ i2, ?_⟩
  rw [integral_finsetSum _ i1, integral_finsetSum _ i2, ← smul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul, integral_smul, h3 j, smul_neg]

omit [DecidableEq ι] in
/-- A finite sum of functions of Sobolev class `L²_k` is of class `L²_k`. -/
theorem MemFrameL2Sobolev.sum {he : IsLocalFrameOn I E ∞ e univ} {k : ℕ} {κ : Type*}
    (s : Finset κ) {F : κ → M → V} (h : ∀ j ∈ s, MemFrameL2Sobolev he k (F j)) :
    MemFrameL2Sobolev he k fun x => ∑ j ∈ s, F j x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact memFrameL2Sobolev_zero he k
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

/-- A function of Sobolev class `L²_k` for a frame is of class `L²_k` for the frame changed by
an invertible constant matrix. -/
theorem MemFrameL2Sobolev.matrix_smul {he : IsLocalFrameOn I E ∞ e univ} {k : ℕ} {f : M → V}
    (h : MemFrameL2Sobolev he k f) {A : Matrix ι ι ℝ} (hA : IsUnit A.det) :
    MemFrameL2Sobolev (isLocalFrameOn_matrix_smul he hA) k f := by
  have htop : (ENNReal.ofReal |A.det|)⁻¹ ≠ ⊤ := by
    rw [ne_eq, ENNReal.inv_eq_top, ENNReal.ofReal_eq_zero, not_le]
    exact abs_pos.mpr hA.ne_zero
  induction k generalizing f with
  | zero =>
    change MemLp f 2 (frameVolume _)
    rw [frameVolume_matrix_smul he hA]
    exact MemLp.smul_measure h htop
  | succ k ih =>
    obtain ⟨h0, g, hg⟩ := h
    change MemLp f 2 (frameVolume _) ∧ _
    rw [frameVolume_matrix_smul he hA]
    exact ⟨h0.smul_measure htop, fun i x => ∑ j, A i j • g j x, fun i =>
      ⟨isWeakFrameDeriv_matrix_smul he hA (fun j => (hg j).1) i,
        ih (MemFrameL2Sobolev.sum Finset.univ fun j _ => (hg j).2.const_smul (A i j))⟩⟩

omit [DecidableEq ι] in
/-- The Sobolev classes only depend on the frame, not on the proof that it is one. -/
theorem memFrameL2Sobolev_congr_frame {e' : ι → (x : M) → TangentSpace I x} (h : e = e')
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ) (k : ℕ) (f : M → V) :
    MemFrameL2Sobolev he k f ↔ MemFrameL2Sobolev he' k f := by
  subst h
  rfl

/-- **The Sobolev classes do not change under a constant change of frame.**  For an invertible
constant matrix `A`, the frame with the fields `∑ j, A i j • e j` has the same functions of
class `L²_k` as the frame `e`. -/
theorem memFrameL2Sobolev_matrix_smul_iff (he : IsLocalFrameOn I E ∞ e univ) {A : Matrix ι ι ℝ}
    (hA : IsUnit A.det) (k : ℕ) (f : M → V) :
    MemFrameL2Sobolev (isLocalFrameOn_matrix_smul he hA) k f ↔ MemFrameL2Sobolev he k f := by
  refine ⟨fun h => ?_, fun h => h.matrix_smul hA⟩
  have hA' : IsUnit A⁻¹.det := (Matrix.isUnit_nonsing_inv_det_iff).2 hA
  have h2 := h.matrix_smul hA'
  have heq : (fun i x => ∑ j, A⁻¹ i j • ∑ l, A j l • e l x) = e := by
    funext i x
    exact sum_inv_smul_sum_smul e hA i x
  exact (memFrameL2Sobolev_congr_frame heq _ he k f).1 h2

end Volume

end Manifold
