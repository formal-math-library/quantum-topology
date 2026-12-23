/-
The Ricci–DeTurck equation as a quasilinear system on the torus.
-/
import Canon.Lemmas.RicciFlow.Ambient.Forms
import Canon.Lemmas.RicciFlow.DeTurck.Parametric
import Canon.Lemmas.Parabolic.Torus.Quasilinear.System

/-!
# The Ricci–DeTurck system on the torus

With ambient data `A` of a closed manifold the unknown is a periodic field `U` of `d × d`
matrices and the fields are `X c = P e_c`, `P` the derivative of `emb ∘ retr`. The principal
coefficient is the inverse of `Pᵀ S P + (1 - P)ᵀ (1 - P)`, `S` the symmetric part of `U` pushed
to the identity outside a compact set of positive definite matrices by a cut-off `θ`. The lower
order term is the DeTurck operator less the principal part, evaluated on the affine field with
the given value and derivatives along the fields: it depends on no second derivative.

* `Riemannian.Ambient.principal`, `Riemannian.Ambient.lowerTerm`,
  `Riemannian.Ambient.deTurckSystem`, `Riemannian.Ambient.isAdmissible_deTurckSystem`.
* `Riemannian.Ambient.remainder`, `remainder_transition`: the lower order term in a chart, and
  its independence of the chart.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

namespace Ambient

variable {n d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (A : Ambient n d M)
  {e e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}

/-- A tuple of `d * d` numbers as a matrix. -/
def toMat (u : Fin (d * d) → ℝ) : Fin d → Fin d → ℝ :=
  fun a b => u (finProdFinEquiv (a, b))

/-- A matrix as a tuple of `d * d` numbers. -/
def ofMat (U : Fin d → Fin d → ℝ) : Fin (d * d) → ℝ :=
  fun i => U (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

/-- The two are inverse. -/
@[simp]
theorem toMat_ofMat (U : Fin d → Fin d → ℝ) : toMat (ofMat U) = U := by
  funext a b
  simp [toMat, ofMat]

/-- A tuple as a matrix is smooth. -/
theorem contDiff_toMat : ContDiff ℝ ∞ (toMat (d := d)) := by
  unfold toMat
  fun_prop

/-- The smooth cut-offs of the space of matrices that are used: values in `[0, 1]`, support
inside the positive definite matrices. -/
structure IsWeight (θ : (Fin d → Fin d → ℝ) → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ θ
  mem_Icc : ∀ U, θ U ∈ Icc (0 : ℝ) 1
  isPosForm : ∀ U ∈ tsupport θ, IsPosForm U

/-- A compact set of positive definite matrices has a weight that is one near it. -/
theorem exists_isWeight {K : Set (Fin d → Fin d → ℝ)} (hK : IsCompact K)
    (hKp : ∀ U ∈ K, IsPosForm U) :
    ∃ θ : (Fin d → Fin d → ℝ) → ℝ, IsWeight θ ∧ ∀ᶠ U in 𝓝ˢ K, θ U = 1 := by
  obtain ⟨L, hL, hKL, hLp⟩ := exists_compact_between hK isOpen_isPosForm hKp
  obtain ⟨L', hL', hLL', hL'p⟩ := exists_compact_between hL isOpen_isPosForm hLp
  obtain ⟨θ, hθ, hθr, hθs, hθ1⟩ := exists_contMDiff_support_eq_eq_one_iff (n := ⊤)
    𝓘(ℝ, Fin d → Fin d → ℝ) isOpen_interior hL.isClosed hLL'
  refine ⟨θ, ⟨hθ.contDiff, fun U => hθr (mem_range_self U), fun U hU => hL'p ?_⟩, ?_⟩
  · rw [tsupport, hθs] at hU
    exact closure_minimal interior_subset hL'.isClosed hU
  · filter_upwards [isOpen_interior.mem_nhdsSet.2 hKL] with U hU
    exact (hθ1 U).1 (interior_subset hU)

/-! ### The principal coefficient -/

/-- The symmetric part of `U`, pushed to the identity outside the support of the weight. -/
def symWeight (θ : (Fin d → Fin d → ℝ) → ℝ) (U : Fin d → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b => θ U * ((U a b + U b a) / 2) + (1 - θ U) * (1 : Matrix (Fin d) (Fin d) ℝ) a b

/-- The weighted symmetric part is positive definite. -/
theorem posDef_symWeight {θ : (Fin d → Fin d → ℝ) → ℝ} (hθ : IsWeight θ)
    (U : Fin d → Fin d → ℝ) : (symWeight θ U).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun ξ hξ => ?_⟩
  · ext a b
    simp [symWeight, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm (a := a) (b := b),
      add_comm (U a b)]
  · set q := ∑ a, ∑ b, U a b * (ξ a * ξ b) with hq
    have hsym : ∑ a, ∑ b, U b a * (ξ a * ξ b) = q := by
      rw [Finset.sum_comm, hq]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have e : star ξ ⬝ᵥ symWeight θ U *ᵥ ξ = θ U * q + (1 - θ U) * ∑ a, ξ a * ξ a := by
      have h1 : ∑ a, ∑ b, (1 : Matrix (Fin d) (Fin d) ℝ) a b * (ξ a * ξ b) = ∑ a, ξ a * ξ a := by
        simp [Matrix.one_apply]
      rw [← h1]
      conv_rhs => rw [show q = (q + ∑ a, ∑ b, U b a * (ξ a * ξ b)) / 2 by rw [hsym]; ring]
      simp only [star_trivial, dotProduct, Matrix.mulVec, symWeight, Matrix.of_apply, hq,
        Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [e]
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hξ
    have h2 : 0 < ∑ a, ξ a * ξ a :=
      Finset.sum_pos' (fun a _ => mul_self_nonneg _) ⟨a, Finset.mem_univ a, mul_self_pos.2 ha⟩
    obtain ⟨h0, h1⟩ := hθ.mem_Icc U
    rcases h0.eq_or_lt with h | h
    · rw [← h]
      linarith
    · have h3 : 0 < q := hθ.isPosForm U (subset_tsupport θ h.ne') ξ hξ
      nlinarith [mul_pos h h3]

/-- The matrix with columns the fields. -/
def projMat (z : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun p c => A.projField c z p

/-- The matrix whose inverse is the principal coefficient. -/
def metricMat (θ : (Fin d → Fin d → ℝ) → ℝ) (z : Fin d → ℝ) (U : Fin d → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (A.projMat z)ᵀ * symWeight θ U * A.projMat z + (1 - A.projMat z)ᵀ * (1 - A.projMat z)

/-- The principal coefficient of the Ricci–DeTurck system. -/
def principal (θ : (Fin d → Fin d → ℝ) → ℝ) (z : Fin d → ℝ) (U : Fin d → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (A.metricMat θ z U)⁻¹

omit [IsManifold (𝓡 n) ∞ M] in
/-- The matrix `Pᵀ S P + (1 - P)ᵀ (1 - P)` is positive definite. -/
theorem posDef_metricMat {θ : (Fin d → Fin d → ℝ) → ℝ} (hθ : IsWeight θ) (z : Fin d → ℝ)
    (U : Fin d → Fin d → ℝ) : (A.metricMat θ z U).PosDef := by
  have hS := posDef_symWeight hθ U
  have hSt : (symWeight θ U)ᵀ = symWeight θ U := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hS.1
  refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun ξ hξ => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [metricMat, hSt, Matrix.mul_assoc]
  · have e : star ξ ⬝ᵥ A.metricMat θ z U *ᵥ ξ =
        (A.projMat z *ᵥ ξ) ⬝ᵥ symWeight θ U *ᵥ (A.projMat z *ᵥ ξ) +
          ((1 - A.projMat z) *ᵥ ξ) ⬝ᵥ ((1 - A.projMat z) *ᵥ ξ) := by
      simp only [metricMat, star_trivial, Matrix.add_mulVec, dotProduct_add,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [e]
    set a := A.projMat z *ᵥ ξ
    set b := (1 - A.projMat z) *ᵥ ξ with hb
    rcases eq_or_ne a 0 with ha | ha
    · have hbξ : b = ξ := by
        rw [hb, Matrix.sub_mulVec, Matrix.one_mulVec]
        exact (congrArg (ξ - ·) ha).trans (sub_zero ξ)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hξ
      have h1 : 0 < ξ ⬝ᵥ ξ :=
        Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩
      rw [ha, hbξ]
      simpa using h1
    · refine add_pos_of_pos_of_nonneg ?_ (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      simpa using hS.dotProduct_mulVec_pos ha

omit [IsManifold (𝓡 n) ∞ M] in
/-- The principal coefficient is smooth. -/
theorem contDiff_principal {θ : (Fin d → Fin d → ℝ) → ℝ} (hθ : IsWeight θ) (c c' : Fin d) :
    ContDiff ℝ ∞ fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) => A.principal θ q.1 q.2 c c' := by
  have hU : ∀ a b : Fin d,
      ContDiff ℝ ∞ fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) => q.2 a b := fun a b => by fun_prop
  have hP : ∀ a b : Fin d,
      ContDiff ℝ ∞ fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) => A.projMat q.1 a b :=
    fun a b => (contDiff_pi.1 (A.contDiff_projField b) a).comp contDiff_fst
  have hK : ∀ a b : Fin d,
      ContDiff ℝ ∞ fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) => (1 - A.projMat q.1) a b :=
    fun a b => contDiff_const.sub (hP a b)
  have hS : ∀ a b : Fin d,
      ContDiff ℝ ∞ fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) => symWeight θ q.2 a b :=
    fun a b => ((hθ.contDiff.comp contDiff_snd).mul (((hU a b).add (hU b a)).div_const 2)).add
      ((contDiff_const.sub (hθ.contDiff.comp contDiff_snd)).mul contDiff_const)
  have hM : ∀ a b : Fin d,
      ContDiff ℝ ∞ fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) => A.metricMat θ q.1 q.2 a b :=
    fun a b => by
      simp only [metricMat, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
      exact (ContDiff.sum fun i _ => (ContDiff.sum fun j _ => (hP j a).mul (hS j i)).mul
        (hP i b)).add (ContDiff.sum fun i _ => (hK i a).mul (hK i b))
  have hdet : ∀ N : (Fin d → ℝ) × (Fin d → Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ,
      (∀ a b, ContDiff ℝ ∞ fun q => N q a b) → ContDiff ℝ ∞ fun q => (N q).det := fun N hN => by
    simp only [Matrix.det_apply']
    exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hN _ _)
  simp only [principal, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  refine ((hdet _ hM).inv fun q => (A.posDef_metricMat hθ q.1 q.2).det_pos.ne').mul ?_
  simp only [Matrix.adjugate_apply]
  refine hdet _ fun a b => ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  exacts [contDiff_const, hM a b]

/-- **On the manifold the principal coefficient, contracted with the lifts, is the inverse
metric.** -/
theorem sum_principal_lift {θ : (Fin d → Fin d → ℝ) → ℝ} (hθ : IsWeight θ)
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hy : y ∈ e.target)
    {u : EuclideanSpace ℝ (Fin n) → Fin d → Fin d → ℝ} (h1 : θ (u y) = 1) (k l : Fin n) :
    ∑ c, ∑ c', A.principal θ (A.coord e y) (u y) c c' * (A.lift e y c k * A.lift e y c' l) =
      Coord.ginv (A.form e u) k l y := by
  set R : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun i c => A.lift e y c i with hR
  set B : Matrix (Fin d) (Fin n) ℝ :=
    Matrix.of fun p i => fderiv ℝ (A.coord e) y (Coord.vec i) p with hB
  set S := symWeight θ (u y) with hS
  set Mm := A.metricMat θ (A.coord e y) (u y) with hMm
  have hRB : R * B = 1 := by
    ext i j
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i)
      (A.sum_smul_lift he hy (Coord.vec j))
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at h
    simp only [hR, hB, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_congr rfl fun c _ => mul_comm (A.lift e y c i)
      (fderiv ℝ (A.coord e) y (Coord.vec j) c), h]
    simp [Matrix.one_apply]
  have hP : A.projMat (A.coord e y) = B * R := by
    ext p c
    have : fderiv ℝ (A.coord e) y (A.lift e y c) p =
        ∑ i, A.lift e y c i * fderiv ℝ (A.coord e) y (Coord.vec i) p := by
      conv_lhs => rw [← Coord.sum_smul_vec (A.lift e y c)]
      simp [map_sum, map_smul]
    simp only [projMat, Matrix.of_apply, A.projField_coord he hy, this, Matrix.mul_apply, hR, hB]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hG : Coord.gram (A.form e u) y = Bᵀ * S * B := by
    ext i j
    simp only [Coord.gram, Matrix.of_apply, form, formAt_apply, Matrix.mul_apply,
      Matrix.transpose_apply, hB, hS, symWeight, h1, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hker : (1 - B * R) * B = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hRB, Matrix.mul_one, sub_self]
  have hMB : Mm * B = Rᵀ * Coord.gram (A.form e u) y := by
    rw [hMm, metricMat, hP, ← hS, hG, Matrix.add_mul, Matrix.mul_assoc (1 - B * R)ᵀ, hker,
      Matrix.mul_zero, add_zero, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc, hRB, Matrix.mul_one]
  have hA : A.principal θ (A.coord e y) (u y) * (Rᵀ * Coord.gram (A.form e u) y) = B := by
    rw [principal, ← hMm, ← hMB, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.2 (A.posDef_metricMat hθ _ _).det_pos.ne'), Matrix.one_mul]
  have hinv : (Coord.gram (A.form e u) y)⁻¹ =
      R * A.principal θ (A.coord e y) (u y) * Rᵀ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hA, hRB]
  rw [Coord.ginv, hinv]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hR, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => by ring

/-! ### The lower order term -/

/-- A value and its derivatives along the fields. -/
abbrev Jet (d : ℕ) : Type := (Fin d → Fin d → ℝ) × (Fin d → Fin d → Fin d → ℝ)

/-- The affine field with value `U` at `z₀` and the given derivatives. -/
def testField (z₀ : Fin d → ℝ) (U : Fin d → Fin d → ℝ) (p : Fin d → Fin d → Fin d → ℝ)
    (z : Fin d → ℝ) : Fin d → Fin d → ℝ :=
  fun a b => U a b + ∑ c, (z c - z₀ c) * p c a b

/-- The affine field takes the given value. -/
@[simp]
theorem testField_self (z₀ : Fin d → ℝ) (U : Fin d → Fin d → ℝ)
    (p : Fin d → Fin d → Fin d → ℝ) : testField z₀ U p z₀ = U := by
  funext a b
  simp [testField]

/-- The affine field is smooth in all its arguments. -/
theorem contDiff_testField {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {z₀ z : P → Fin d → ℝ} {U : P → Fin d → Fin d → ℝ} {p : P → Fin d → Fin d → Fin d → ℝ}
    {s : Set P} (hz₀ : ContDiffOn ℝ ∞ z₀ s) (hz : ContDiffOn ℝ ∞ z s) (hU : ContDiffOn ℝ ∞ U s)
    (hp : ContDiffOn ℝ ∞ p s) : ContDiffOn ℝ ∞ (fun q => testField (z₀ q) (U q) (p q) (z q)) s :=
  contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b =>
    (contDiffOn_pi.1 (contDiffOn_pi.1 hU a) b).add (ContDiffOn.sum fun c _ =>
      ((contDiffOn_pi.1 hz c).sub (contDiffOn_pi.1 hz₀ c)).mul
        (contDiffOn_pi.1 (contDiffOn_pi.1 (contDiffOn_pi.1 hp c) a) b))

/-- The derivative of a component of the affine field. -/
theorem hasFDerivAt_testField (z₀ : Fin d → ℝ) (U : Fin d → Fin d → ℝ)
    (p : Fin d → Fin d → Fin d → ℝ) (a b : Fin d) (z : Fin d → ℝ) :
    HasFDerivAt (fun w => testField z₀ U p w a b)
      (∑ c, p c a b • (ContinuousLinearMap.proj c : (Fin d → ℝ) →L[ℝ] ℝ)) z := by
  refine (HasFDerivAt.fun_sum fun c _ => ?_).const_add (U a b)
  exact ((hasFDerivAt_apply c z).sub_const (z₀ c)).mul_const (p c a b)

/-- The principal part on the affine field, as a matrix. -/
def secondPart (θ : (Fin d → Fin d → ℝ) → ℝ) (z₀ : Fin d → ℝ) (U : Fin d → Fin d → ℝ)
    (p : Fin d → Fin d → Fin d → ℝ) : Fin d → Fin d → ℝ :=
  fun a b => ∑ c, ∑ c', A.principal θ z₀ U c c' *
    Parabolic.alongFields (A.projField c) (A.projField c') (fun z => testField z₀ U p z a b) z₀

omit [IsManifold (𝓡 n) ∞ M] in
/-- The second derivative of the affine field along two fields. -/
theorem alongFields_testField (c c' : Fin d) (z₀ : Fin d → ℝ) (U : Fin d → Fin d → ℝ)
    (p : Fin d → Fin d → Fin d → ℝ) (a b : Fin d) :
    Parabolic.alongFields (A.projField c) (A.projField c') (fun z => testField z₀ U p z a b) z₀ =
      ∑ i, p i a b * fderiv ℝ (fun z => A.projField c' z i) z₀ (A.projField c z₀) := by
  have h1 : Parabolic.alongField (A.projField c') (fun z => testField z₀ U p z a b) =
      fun z => ∑ i, p i a b * A.projField c' z i := by
    funext z
    simp [Parabolic.alongField, (hasFDerivAt_testField z₀ U p a b z).fderiv]
  have hd : ∀ i, DifferentiableAt ℝ (fun z => A.projField c' z i) z₀ := fun i =>
    ((contDiff_pi.1 (A.contDiff_projField c') i).differentiable (by simp)).differentiableAt
  simp only [Parabolic.alongFields, h1, Parabolic.alongField]
  rw [fderiv_fun_sum fun i _ => (hd i).const_mul _]
  simp only [sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [fderiv_const_mul (hd i)]; rfl

omit [IsManifold (𝓡 n) ∞ M] in
/-- The principal part on the affine field is smooth. -/
theorem contDiff_secondPart {θ : (Fin d → Fin d → ℝ) → ℝ} (hθ : IsWeight θ) :
    ContDiff ℝ ∞ fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) × (Fin d → Fin d → Fin d → ℝ) =>
      A.secondPart θ q.1 q.2.1 q.2.2 := by
  refine contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
  simp only [secondPart, alongFields_testField]
  refine ContDiff.sum fun c _ => ContDiff.sum fun c' _ =>
    ((A.contDiff_principal hθ c c').comp (contDiff_fst.prodMk contDiff_snd.fst)).mul
      (ContDiff.sum fun i _ => ?_)
  refine (by fun_prop : ContDiff ℝ ∞ fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) ×
    (Fin d → Fin d → Fin d → ℝ) => q.2.2 i a b).mul ?_
  exact (((contDiff_pi.1 (A.contDiff_projField c') i).fderiv_right (m := ∞) (by simp)).clm_apply
    (A.contDiff_projField c)).comp contDiff_fst

/-- The matrix of the background metric. -/
def unitMat : Fin d → Fin d → ℝ := fun a b => if a = b then 1 else 0

/-- The unit matrix is positive definite. -/
theorem isPosForm_unitMat : IsPosForm (unitMat (d := d)) := fun ξ hξ => by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hξ
  simp only [unitMat, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact Finset.sum_pos' (fun a _ => mul_self_nonneg _) ⟨a, Finset.mem_univ a, mul_self_pos.2 ha⟩

/-- The lower order term of the Ricci–DeTurck system in a chart: the DeTurck operator on the
affine field, less its principal part, on two lifts. -/
def remainder (θ : (Fin d → Fin d → ℝ) → ℝ) (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) (U : Fin d → Fin d → ℝ) (p : Fin d → Fin d → Fin d → ℝ)
    (c c' : Fin d) : ℝ :=
  DeTurck.operator (A.form e fun z => testField (A.coord e y) U p (A.coord e z))
      (A.form e fun _ => unitMat) y (A.lift e y c) (A.lift e y c') -
    formAt (A.secondPart θ (A.coord e y) U p) (fderiv ℝ (A.coord e) y)
      (A.lift e y c) (A.lift e y c')

/-- The affine field gives a metric near a point where its value is positive definite. -/
theorem isMetricOn_testField (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (z₀ : Fin d → ℝ)
    (U : Fin d → Fin d → ℝ) (p : Fin d → Fin d → Fin d → ℝ) :
    IsMetricOn (A.form e fun z => testField z₀ U p (A.coord e z))
      (e.target ∩ (fun z => testField z₀ U p (A.coord e z)) ⁻¹' {V | IsPosForm V}) := by
  have hc : ContDiffOn ℝ ∞ (fun z => testField z₀ U p (A.coord e z)) e.target :=
    contDiff_testField contDiffOn_const (A.contDiffOn_coord he) contDiffOn_const contDiffOn_const
  exact A.isMetricOn_form he (hc.continuousOn.isOpen_inter_preimage e.open_target isOpen_isPosForm)
    inter_subset_left (hc.mono inter_subset_left) fun z hz => hz.2

/-- **The lower order term does not depend on the chart.** -/
theorem remainder_transition (θ : (Fin d → Fin d → ℝ) → ℝ)
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (he' : e' ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    (hy : y ∈ e.target) (hy' : e.symm y ∈ e'.source) {U : Fin d → Fin d → ℝ} (hU : IsPosForm U)
    (p : Fin d → Fin d → Fin d → ℝ) (c c' : Fin d) :
    A.remainder θ e y U p c c' = A.remainder θ e' (e' (e.symm y)) U p c c' := by
  have hz : A.coord e' (e' (e.symm y)) = A.coord e y := by simp [coord, e'.left_inv hy']
  have hτ : ContDiffAt ℝ 3 (e' ∘ e.symm) y :=
    (contDiffAt_transition he he' hy hy').of_le (WithTop.coe_le_coe.2 le_top)
  have hG := A.isMetricOn_testField he (A.coord e y) U p
  have hG' := A.isMetricOn_testField he' (A.coord e y) U p
  have hB : IsMetricOn (A.form e fun _ => unitMat)
      (e.target ∩ (fun z => testField (A.coord e y) U p (A.coord e z)) ⁻¹' {V | IsPosForm V}) :=
    A.isMetricOn_form he hG.isOpen inter_subset_left contDiffOn_const fun _ _ => isPosForm_unitMat
  have hB' : IsMetricOn (A.form e' fun _ => unitMat)
      (e'.target ∩ (fun z => testField (A.coord e y) U p (A.coord e' z)) ⁻¹' {V | IsPosForm V}) :=
    A.isMetricOn_form he' hG'.isOpen inter_subset_left contDiffOn_const fun _ _ => isPosForm_unitMat
  have h := DeTurck.operator_pullback hG hG' hB hB' ⟨hy, by simpa using hU⟩
    (show (e' ∘ e.symm) y ∈ _ from
      ⟨e'.map_source hy', by simpa [hz, Function.comp_apply] using hU⟩) hτ
    (A.form_pullback he he' hy hy' ((A.coord_eventuallyEq hy hy').mono fun z hz' => by
      simp [hz']))
    (A.form_pullback he he' hy hy' (Eventually.of_forall fun _ => rfl))
    (A.lift e y c) (A.lift e y c')
  rw [A.fderiv_transition_lift he he' hy hy', A.fderiv_transition_lift he he' hy hy'] at h
  simp only [remainder, hz]
  rw [← h]
  congr 1
  simp only [formAt_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [A.fderiv_coord_transition he he' hy hy', A.fderiv_coord_transition he he' hy hy',
    A.fderiv_transition_lift he he' hy hy', A.fderiv_transition_lift he he' hy hy']

/-- The lower order term in a chart is smooth. -/
theorem contDiffOn_remainder {θ : (Fin d → Fin d → ℝ) → ℝ} (hθ : IsWeight θ)
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (c c' : Fin d) :
    ContDiffOn ℝ ∞
      (fun q : Jet d × EuclideanSpace ℝ (Fin n) =>
        A.remainder θ e q.2 q.1.1 q.1.2 c c')
      ({q : Jet d | IsPosForm q.1} ×ˢ e.target) := by
  set G : Jet d × (Fin d → ℝ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun q => A.form e fun z => testField q.2 q.1.1 q.1.2 (A.coord e z) with hGdef
  have hT : ContDiffOn ℝ ∞ (fun p : (Jet d × (Fin d → ℝ)) × EuclideanSpace ℝ (Fin n) =>
      testField p.1.2 p.1.1.1 p.1.1.2 (A.coord e p.2)) (univ ×ˢ e.target) :=
    contDiff_testField (by fun_prop)
      ((A.contDiffOn_coord he).comp contDiff_snd.contDiffOn fun p hp => hp.2) (by fun_prop)
      (by fun_prop)
  set O := (univ ×ˢ e.target) ∩ (fun p : (Jet d × (Fin d → ℝ)) × EuclideanSpace ℝ (Fin n) =>
      testField p.1.2 p.1.1.1 p.1.1.2 (A.coord e p.2)) ⁻¹' {V | IsPosForm V} with hO
  have hOo : IsOpen O :=
    hT.continuousOn.isOpen_inter_preimage (isOpen_univ.prod e.open_target) isOpen_isPosForm
  have hsnd : MapsTo (fun p : (Jet d × (Fin d → ℝ)) × EuclideanSpace ℝ (Fin n) => p.2) O e.target :=
    fun p hp => hp.1.2
  have hD : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (A.coord e) z) e.target :=
    (A.contDiffOn_coord he).fderiv_of_isOpen e.open_target (m := ∞) (by simp)
  have hGs : ContDiffOn ℝ ∞
      (fun p : (Jet d × (Fin d → ℝ)) × EuclideanSpace ℝ (Fin n) => G p.1 p.2) O :=
    (contDiff_formAt (n := n) (d := d)).comp_contDiffOn
      (f := fun p : (Jet d × (Fin d → ℝ)) × EuclideanSpace ℝ (Fin n) =>
        (testField p.1.2 p.1.1.1 p.1.1.2 (A.coord e p.2), fderiv ℝ (A.coord e) p.2))
      ((hT.mono inter_subset_left).prodMk (hD.comp contDiff_snd.contDiffOn hsnd))
  have hl : ∀ a, ContDiffOn ℝ ∞
      (fun p : (Jet d × (Fin d → ℝ)) × EuclideanSpace ℝ (Fin n) => A.lift e p.2 a) O := fun a =>
    (A.contDiffOn_lift he a).comp contDiff_snd.contDiffOn hsnd
  have hop := DeTurck.contDiffOn_operator (G := G) hOo hGs (fun q z u v => formAt_symm _ _ u v)
    (fun p hp u hu => formAt_pos hp.2 (A.injective_fderiv_coord he hp.1.2) hu)
    (A.isMetricOn_form he e.open_target subset_rfl (u := fun _ => unitMat) contDiffOn_const
      fun _ _ => isPosForm_unitMat) (fun p hp => hp.1.2) (hl c) (hl c')
  have hy : MapsTo (fun q : Jet d × EuclideanSpace ℝ (Fin n) => q.2)
      ({q : Jet d | IsPosForm q.1} ×ˢ e.target) e.target := fun q hq => hq.2
  have h1 := hop.comp (f := fun q : Jet d × EuclideanSpace ℝ (Fin n) => ((q.1, A.coord e q.2), q.2))
    ((contDiff_fst.contDiffOn.prodMk ((A.contDiffOn_coord he).comp contDiff_snd.contDiffOn
      hy)).prodMk contDiff_snd.contDiffOn)
    (show MapsTo _ ({q : Jet d | IsPosForm q.1} ×ˢ e.target) O from fun q hq =>
      ⟨⟨mem_univ _, hq.2⟩, by simpa using hq.1⟩)
  have h2 : ContDiffOn ℝ ∞ (fun q : Jet d × EuclideanSpace ℝ (Fin n) =>
      formAt (A.secondPart θ (A.coord e q.2) q.1.1 q.1.2) (fderiv ℝ (A.coord e) q.2)
        (A.lift e q.2 c) (A.lift e q.2 c')) ({q : Jet d | IsPosForm q.1} ×ˢ e.target) :=
    (((contDiff_formAt (n := n) (d := d)).comp_contDiffOn
      (((A.contDiff_secondPart hθ).comp_contDiffOn
        (((A.contDiffOn_coord he).comp contDiff_snd.contDiffOn hy).prodMk
          (contDiff_fst.fst.contDiffOn.prodMk contDiff_fst.snd.contDiffOn))).prodMk
        (hD.comp contDiff_snd.contDiffOn hy))).clm_apply
      ((A.contDiffOn_lift he c).comp contDiff_snd.contDiffOn hy)).clm_apply
      ((A.contDiffOn_lift he c').comp contDiff_snd.contDiffOn hy)
  exact h1.sub h2

/-- The lower order term of the Ricci–DeTurck system on the torus. -/
def lowerTerm (θ : (Fin d → Fin d → ℝ) → ℝ) (z : Fin d → ℝ) (U : Fin d → Fin d → ℝ)
    (p : Fin d → Fin d → Fin d → ℝ) (c c' : Fin d) : ℝ :=
  Parabolic.periodize (fun w => A.cutoff w * (θ U *
    A.remainder θ (chartAt (EuclideanSpace ℝ (Fin n)) (A.retr w))
      (chartAt (EuclideanSpace ℝ (Fin n)) (A.retr w) (A.retr w)) U p c c')) z

/-- The lower order term is smooth in the point, the value and the derivatives. -/
theorem contDiff_lowerTerm {θ : (Fin d → Fin d → ℝ) → ℝ} (hθ : IsWeight θ) (c c' : Fin d) :
    ContDiff ℝ ∞
      fun q : Jet d × (Fin d → ℝ) =>
        A.lowerTerm θ q.2 q.1.1 q.1.2 c c' := by
  set F : Jet d × (Fin d → ℝ) → ℝ := fun q => A.cutoff q.2 * (θ q.1.1 *
    A.remainder θ (chartAt (EuclideanSpace ℝ (Fin n)) (A.retr q.2))
      (chartAt (EuclideanSpace ℝ (Fin n)) (A.retr q.2) (A.retr q.2)) q.1.1 q.1.2 c c') with hF
  have hFs : ContDiff ℝ ∞ F := by
    refine contDiff_iff_contDiffAt.2 fun q => ?_
    by_cases hz : q.2 ∈ tsupport A.cutoff
    · by_cases hU : q.1.1 ∈ tsupport θ
      · set e₀ := chartAt (EuclideanSpace ℝ (Fin n)) (A.retr q.2)
        have he₀ := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) (A.retr q.2)
        set W := A.nhd ∩ A.retr ⁻¹' e₀.source
        have hqW : q.2 ∈ W := ⟨A.tsupport_cutoff hz, mem_chart_source _ _⟩
        set V : Set (Jet d × (Fin d → ℝ)) := {r : Jet d | IsPosForm r.1} ×ˢ W
        have hV : IsOpen V :=
          (isOpen_isPosForm.preimage continuous_fst).prod (A.isOpen_retrDomain e₀)
        have h1 : ContDiffOn ℝ ∞ (fun r : Jet d × (Fin d → ℝ) => A.cutoff r.2 * (θ r.1.1 *
            A.remainder θ e₀ (A.retrCoord e₀ r.2) r.1.1 r.1.2 c c')) V := by
          refine ((A.contDiff_cutoff.comp contDiff_snd).contDiffOn).mul
            (((hθ.contDiff.comp contDiff_fst.fst).contDiffOn).mul ?_)
          exact (A.contDiffOn_remainder hθ he₀ c c').comp (f := fun r : Jet d × (Fin d → ℝ) =>
              (r.1, A.retrCoord e₀ r.2))
            (contDiff_fst.contDiffOn.prodMk
              ((A.contDiffOn_retrCoord he₀).comp contDiff_snd.contDiffOn fun r hr => hr.2))
            fun r hr => ⟨hr.1, e₀.map_source hr.2.2⟩
        refine (h1.contDiffAt (hV.mem_nhds ⟨hθ.isPosForm _ hU, hqW⟩)).congr_of_eventuallyEq ?_
        filter_upwards [hV.mem_nhds ⟨hθ.isPosForm _ hU, hqW⟩] with r hr
        have hy : chartAt (EuclideanSpace ℝ (Fin n)) (A.retr r.2) (A.retr r.2) ∈
            (chartAt (EuclideanSpace ℝ (Fin n)) (A.retr r.2)).target :=
          (chartAt _ _).map_source (mem_chart_source _ _)
        have hl := (chartAt (EuclideanSpace ℝ (Fin n)) (A.retr r.2)).left_inv (mem_chart_source _ _)
        rw [hF]
        dsimp only
        rw [A.remainder_transition θ (chart_mem_atlas _ _) he₀ hy (by rw [hl]; exact hr.2.2) hr.1,
          hl]
        rfl
      · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => (0 : ℝ)) ?_
        filter_upwards [(continuous_fst.fst.continuousAt (x := q)).eventually
          (notMem_tsupport_iff_eventuallyEq.1 hU)] with r hr
        simp [hF, hr]
    · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => (0 : ℝ)) ?_
      filter_upwards [(continuous_snd.continuousAt (x := q)).eventually
        (notMem_tsupport_iff_eventuallyEq.1 hz)] with r hr
      simp [hF, hr]
  exact Parabolic.contDiff_periodize_param (F := F) (isClosed_tsupport A.cutoff)
    (A.tsupport_cutoff.trans A.nhd_subset) hFs fun r w hw => by
      simp [hF, image_eq_zero_of_notMem_tsupport hw]

/-- The Ricci–DeTurck equation as a quasilinear system on the torus. -/
def deTurckSystem (θ : (Fin d → Fin d → ℝ) → ℝ) : Parabolic.QuasilinearSystem d (d * d) d where
  X := A.projField
  A _ z u := A.principal θ z (toMat u)
  f _ z u q i := A.lowerTerm θ z (toMat u) (fun c => toMat (q c)) (finProdFinEquiv.symm i).1
    (finProdFinEquiv.symm i).2

omit [IsManifold (𝓡 n) ∞ M] in
/-- The principal coefficient is periodic. -/
theorem principal_periodic (θ : (Fin d → Fin d → ℝ) → ℝ) (z : Fin d → ℝ) (p : Fin d)
    (U : Fin d → Fin d → ℝ) : A.principal θ (z + Pi.single p 1) U = A.principal θ z U := by
  have h : A.projMat (z + Pi.single p 1) = A.projMat z := by
    ext q c
    simp [projMat, A.projField_periodic]
  rw [principal, principal, metricMat, metricMat, h]

omit [IsManifold (𝓡 n) ∞ M] in
/-- The principal coefficient is symmetric. -/
theorem principal_symm {θ : (Fin d → Fin d → ℝ) → ℝ} (hθ : IsWeight θ) (z : Fin d → ℝ)
    (U : Fin d → Fin d → ℝ) (a b : Fin d) : A.principal θ z U a b = A.principal θ z U b a := by
  have h := (A.posDef_metricMat hθ z U).inv.1.apply a b
  rw [star_trivial] at h
  exact h.symm

omit [IsManifold (𝓡 n) ∞ M] in
/-- The principal coefficient is positive definite. -/
theorem principal_pos {θ : (Fin d → Fin d → ℝ) → ℝ} (hθ : IsWeight θ) (z : Fin d → ℝ)
    (U : Fin d → Fin d → ℝ) {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) :
    0 < ∑ a, ∑ b, A.principal θ z U a b * ξ a * ξ b := by
  have h := (A.posDef_metricMat hθ z U).inv.dotProduct_mulVec_pos hξ
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum] at h
  refine h.trans_le (le_of_eq (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_))
  rw [principal]
  ring

/-- The lower order term, as a function of time, point, value and derivatives, is smooth. -/
theorem contDiff_deTurckSystem_f {θ : (Fin d → Fin d → ℝ) → ℝ} (hθ : IsWeight θ) (c c' : Fin d) :
    ContDiff ℝ ∞ fun z : ℝ × (Fin d → ℝ) × (Fin (d * d) → ℝ) × (Fin d → Fin (d * d) → ℝ) =>
      A.lowerTerm θ z.2.1 (toMat z.2.2.1) (fun c => toMat (z.2.2.2 c)) c c' := by
  have h : ContDiff ℝ ∞ fun z : ℝ × (Fin d → ℝ) × (Fin (d * d) → ℝ) ×
      (Fin d → Fin (d * d) → ℝ) =>
      (((toMat z.2.2.1, fun c => toMat (z.2.2.2 c)) : Jet d), z.2.1) := by
    unfold toMat
    fun_prop
  have h' := (A.contDiff_lowerTerm hθ c c').comp h
  exact h'

omit [IsManifold (𝓡 n) ∞ M] in
/-- The principal coefficient, as a function of time, point and value, is smooth. -/
theorem contDiff_deTurckSystem_A {θ : (Fin d → Fin d → ℝ) → ℝ} (hθ : IsWeight θ) (a b : Fin d) :
    ContDiff ℝ ∞ fun z : ℝ × (Fin d → ℝ) × (Fin (d * d) → ℝ) =>
      A.principal θ z.2.1 (toMat z.2.2) a b := by
  have h : ContDiff ℝ ∞ fun z : ℝ × (Fin d → ℝ) × (Fin (d * d) → ℝ) => (z.2.1, toMat z.2.2) := by
    unfold toMat
    fun_prop
  have h' := (A.contDiff_principal hθ a b).comp h
  exact h'

omit [IsManifold (𝓡 n) ∞ M] in
/-- The lower order term is periodic. -/
theorem lowerTerm_periodic (θ : (Fin d → Fin d → ℝ) → ℝ) (z : Fin d → ℝ) (i : Fin d)
    (U : Fin d → Fin d → ℝ) (p : Fin d → Fin d → Fin d → ℝ) (c c' : Fin d) :
    A.lowerTerm θ (z + Pi.single i 1) U p c c' = A.lowerTerm θ z U p c c' := by
  unfold lowerTerm
  exact Parabolic.isPeriodic_periodize _ z i

/-- **The Ricci–DeTurck system is admissible.** -/
theorem isAdmissible_deTurckSystem {θ : (Fin d → Fin d → ℝ) → ℝ} (hθ : IsWeight θ) :
    (A.deTurckSystem θ).IsAdmissible where
  contDiff_X := A.contDiff_projField
  periodic_X c z p := A.projField_periodic c z p
  contDiff_A a b := A.contDiff_deTurckSystem_A hθ a b
  periodic_A _ z p u := A.principal_periodic θ z p (toMat u)
  symm_A _ z u a b := A.principal_symm hθ z (toMat u) a b
  pos_A _ z u _ hξ := A.principal_pos hθ z (toMat u) hξ
  contDiff_f i := A.contDiff_deTurckSystem_f hθ (finProdFinEquiv.symm i).1
    (finProdFinEquiv.symm i).2
  periodic_f _ z p u _ := funext fun _ => A.lowerTerm_periodic θ z p (toMat u) _ _ _

end Ambient

end Riemannian
