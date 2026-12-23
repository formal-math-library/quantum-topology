/-
The composition of frame exponents on a surface, from a map of periods.
-/
import Canon.TopologicalTheories.ConformalBlocks.Frame
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Wall.Cocycle
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Wall.Image
import Canon.Lemmas.Bordism.ComponentOrthogonal
import Canon.Lemmas.Bordism.MarkedMorphismLaws
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Frame exponents on a surface

A map of periods is an additive map of the first integral cohomology into `ℂ^g`, spanning over
`ℝ`, which turns the cup product pairing into `Im (v̄ · w)` and through which the integral of every
holomorphic one-form over a dual loop factors linearly.  With one, a matrix of periods of two
Lagrangian subgroups is `Q P⁻¹` for the periods `P`, `Q` of bases, so the frame exponent of two
subgroups is unique and the exponents of three subgroups compose with Wall's index.
-/

noncomputable section

open BordismB AlgebraicTopology
open scoped TensorProduct Manifold

namespace FarTopology.ConformalBlocks.FrameCocycle

variable (S : MarkedSurface) {g : ℕ}
  (per : singularCohomologyB ℤ S.surface.carrier ℤ 1 →ₗ[ℤ] (Fin g → ℂ))

/-- `per` is a map of periods of the curve: it spans, turns the cup product pairing into
`Im (v̄ · w)`, and the integrals of holomorphic forms over dual loops factor through it. -/
structure IsPeriodMap [ChartedSpace ℂ S.surface.carrier] : Prop where
  /-- The periods span over the reals. -/
  span_eq_top : Submodule.span ℝ (Set.range per) = ⊤
  /-- The pairing of periods is the cup product pairing. -/
  imForm_eq : ∀ a b, imForm g (per a) (per b) = (S.cupForm a b : ℝ)
  /-- Integrals of holomorphic forms over dual loops are linear in the periods. -/
  exists_dotProduct : ∀ η ∈ holomorphicForms S.surface.carrier, ∃ w : Fin g → ℂ,
    ∀ a γ, IsDualLoop S.surface a γ → pathIntegral η γ = w ⬝ᵥ per a

/-- The periods, extended to real cohomology. -/
def realPeriods : ℝ ⊗[ℤ] singularCohomologyB ℤ S.surface.carrier ℤ 1 →ₗ[ℝ] (Fin g → ℂ) :=
  per.liftBaseChange ℝ

variable {S per}

/-- The periods of a real span of a subgroup span the periods of the subgroup. -/
theorem map_realPeriods_baseChange
    (A : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)) :
    (A.baseChange ℝ).map (realPeriods S per) = Submodule.span ℝ (per '' A) := by
  rw [Submodule.baseChange_eq_span, Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, by simp [realPeriods]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, by simp [realPeriods]⟩

/-- The periods of the classes of a spanning family span those of the subgroup. -/
theorem span_image_eq {k : ℕ} {a : Fin k → singularCohomologyB ℤ S.surface.carrier ℤ 1}
    {A : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (hA : Submodule.span ℤ (Set.range a) = A) :
    Submodule.span ℝ (per '' A) = Submodule.span ℝ (Set.range (per ∘ a)) := by
  refine le_antisymm (Submodule.span_le.2 ?_)
    (Submodule.span_mono (by
      rintro _ ⟨i, rfl⟩
      exact ⟨a i, hA ▸ Submodule.subset_span ⟨i, rfl⟩, rfl⟩))
  rintro _ ⟨x, hx, rfl⟩
  rw [← hA] at hx
  refine Submodule.span_induction (p := fun x _ => per x ∈ Submodule.span ℝ (Set.range (per ∘ a)))
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro u v _ _ hu hv
    rw [map_add]
    exact Submodule.add_mem _ hu hv
  · intro r u _ hu
    rw [LinearMap.map_smul, ← Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.smul_mem _ _ hu

/-- The rows of periods of a family. -/
def periodMatrix (per : singularCohomologyB ℤ S.surface.carrier ℤ 1 →ₗ[ℤ] (Fin g → ℂ)) {k : ℕ}
    (a : Fin k → singularCohomologyB ℤ S.surface.carrier ℤ 1) : Matrix (Fin k) (Fin g) ℂ :=
  Matrix.of fun i => per (a i)

/-- The span of the rows of periods. -/
theorem frameSpan_periodMatrix (a : Fin g → singularCohomologyB ℤ S.surface.carrier ℤ 1) :
    frameSpan (periodMatrix per a) = Submodule.span ℝ (Set.range (per ∘ a)) := by
  rw [frameSpan]
  have h : frameMap (periodMatrix per a) = Fintype.linearCombination ℝ (per ∘ a) := by
    refine LinearMap.ext fun x => ?_
    ext j
    simp [frameMap_apply, Matrix.vecMul, dotProduct, periodMatrix, Fintype.linearCombination_apply,
      Finset.sum_apply, Complex.real_smul]
  rw [h, Fintype.range_linearCombination]

variable {A : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}

/-- The real span of a Lagrangian subgroup is Lagrangian. -/
theorem isLagrangianB_baseChange_of_isCupLagrangian (hA : S.surface.IsCupLagrangian A) :
    S.realForm.IsLagrangianB (A.baseChange ℝ) :=
  S.isLagrangianB_realForm_baseChange (hA.apply_eq_zero S.isCupPairing_cupForm)
    fun _ hx => hA.mem_of_forall_apply_eq_zero S.isCupPairing_cupForm hx

/-- The intersection form is alternating. -/
theorem isAlt_realForm : S.realForm.IsAlt :=
  LinearMap.BilinForm.IsAlt.baseChange_real
    (ClosedOrientedManifold.IsCupPairing.isAlt S.isCupPairing_cupForm)

/-- Two bases of one subgroup have periods differing by a real matrix of determinant of
absolute value one. -/
theorem exists_periodMatrix_eq_mul {a a' : Fin g → singularCohomologyB ℤ S.surface.carrier ℤ 1}
    (ha : LinearIndependent ℤ a)
    (hs : Submodule.span ℤ (Set.range a') = Submodule.span ℤ (Set.range a)) :
    ∃ U : Matrix (Fin g) (Fin g) ℝ, |U.det| = 1 ∧
      periodMatrix per a' = toComplex U * periodMatrix per a := by
  have hmem : ∀ i, a' i ∈ Submodule.span ℤ (Set.range a) := fun i =>
    hs ▸ Submodule.subset_span ⟨i, rfl⟩
  have hmem' : ∀ i, a i ∈ Submodule.span ℤ (Set.range a') := fun i =>
    hs.symm ▸ Submodule.subset_span ⟨i, rfl⟩
  simp only [Submodule.mem_span_range_iff_exists_fun] at hmem hmem'
  choose U hU using hmem
  choose V hV using hmem'
  have hVU : (Matrix.of V) * (Matrix.of U) = 1 := by
    ext i j
    let L := Fintype.linearCombination ℤ a
    have hL : Function.Injective L := linearIndependent_iff_injective_fintypeLinearCombination.1 ha
    have hLU : ∀ m, L (U m) = a' m := fun m => hU m
    have e : ∑ m, V i m • U m = Pi.single i 1 := by
      refine hL ?_
      rw [map_sum, Fintype.linearCombination_apply_single]
      refine Eq.trans ?_ (one_smul ℤ _).symm
      refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) (hV i)
      rw [map_smul, hLU]
      exact (int_smul_eq_zsmul _ _ _).symm
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [Finset.sum_apply, Pi.single_apply, eq_comm] using congrFun e j
  have hdet : IsUnit (Matrix.of U).det := by
    refine IsUnit.of_mul_eq_one (Matrix.of V).det ?_
    rw [mul_comm, ← Matrix.det_mul, hVU, Matrix.det_one]
  refine ⟨(Int.castRingHom ℝ).mapMatrix (Matrix.of U), ?_, ?_⟩
  · rw [← RingHom.map_det]
    rcases Int.isUnit_iff.1 hdet with e | e <;> simp [e]
  · refine Matrix.ext fun i j => ?_
    rw [periodMatrix, Matrix.of_apply, ← hU i, map_sum]
    simp [Matrix.mul_apply, periodMatrix, toComplex, Finset.sum_apply]

/-- Real changes of bases of determinant of absolute value one do not change the exponent of a
ratio. -/
theorem frameExponent_change (P Q : Matrix (Fin g) (Fin g) ℂ)
    {U V : Matrix (Fin g) (Fin g) ℝ} (hU : |U.det| = 1) (hV : |V.det| = 1) :
    frameExponent ((toComplex V * Q) * (toComplex U * P)⁻¹) = frameExponent (Q * P⁻¹) := by
  have hu : U.det ≠ 0 := fun h => by simp [h] at hU
  have hv : V.det ≠ 0 := fun h => by simp [h] at hV
  have hui : (U⁻¹).det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero hu
  have hinv : (toComplex U)⁻¹ = toComplex U⁻¹ := Matrix.inv_eq_left_inv (by
    rw [toComplex, toComplex, ← map_mul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hu), map_one])
  have hn : ∀ M : Matrix (Fin g) (Fin g) ℝ, ‖(toComplex M).det‖ = |M.det| := fun M => by
    rw [toComplex, ← RingHom.map_det]
    exact Complex.norm_real _
  rw [Matrix.mul_inv_rev, hinv, show toComplex V * Q * (P⁻¹ * toComplex U⁻¹) =
    toComplex V * (Q * P⁻¹) * toComplex U⁻¹ by noncomm_ring]
  unfold frameExponent
  rw [frameArgument_toComplex_mul _ hv hui, Matrix.det_mul, Matrix.det_mul (toComplex V),
    norm_mul, norm_mul, hn, hn, hV, Matrix.det_nonsing_inv U, Ring.inverse_eq_inv, abs_inv, hU,
    inv_one, one_mul, mul_one]

variable [ChartedSpace ℂ S.surface.carrier]

/-- The extended periods preserve the forms. -/
theorem IsPeriodMap.imForm_realPeriods (h : IsPeriodMap S per)
    (x y : ℝ ⊗[ℤ] singularCohomologyB ℤ S.surface.carrier ℤ 1) :
    imForm g (realPeriods S per x) (realPeriods S per y) = S.realForm x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | tmul r a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul s b =>
      rw [realPeriods, LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul,
        MarkedSurface.realForm, LinearMap.BilinForm.baseChange_tmul]
      simp [h.imForm_eq]
      ring

/-- The extended periods are onto. -/
theorem IsPeriodMap.surjective_realPeriods (h : IsPeriodMap S per) :
    Function.Surjective (realPeriods S per) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← h.span_eq_top, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  exact ⟨(1 : ℝ) ⊗ₜ a, by simp [realPeriods]⟩

/-- The kernel of the periods lies in the real span of every Lagrangian subgroup. -/
theorem IsPeriodMap.ker_le (h : IsPeriodMap S per) (hA : S.surface.IsCupLagrangian A) :
    LinearMap.ker (realPeriods S per) ≤ A.baseChange ℝ := fun x hx =>
  (isLagrangianB_baseChange_of_isCupLagrangian hA).mem_of_forall_apply_eq_zero isAlt_realForm
    fun y _ => by rw [← h.imForm_realPeriods, LinearMap.mem_ker.1 hx, map_zero, LinearMap.zero_apply]

/-- The periods of a Lagrangian subgroup form a Lagrangian subspace. -/
theorem IsPeriodMap.isLagrangianB_span (h : IsPeriodMap S per) (hA : S.surface.IsCupLagrangian A) :
    (imForm g).IsLagrangianB (Submodule.span ℝ (per '' A)) := by
  have hL := isLagrangianB_baseChange_of_isCupLagrangian hA
  rw [← map_realPeriods_baseChange]
  refine LinearMap.BilinForm.isLagrangian_of_forall_mem_iff fun v => ⟨?_, fun hv => ?_⟩
  · rintro ⟨x, hx, rfl⟩ w ⟨y, hy, rfl⟩
    rw [h.imForm_realPeriods]
    exact hL.1 x hx y hy
  · obtain ⟨x, rfl⟩ := h.surjective_realPeriods v
    refine ⟨x, hL.mem_of_forall_apply_eq_zero isAlt_realForm fun y hy => ?_, rfl⟩
    rw [← h.imForm_realPeriods]
    exact hv _ ⟨y, hy, rfl⟩

/-- The form `Im (v̄ · w)` is nondegenerate. -/
theorem nondegenerate_imForm : (imForm g).Nondegenerate := by
  refine isAlt_imForm.isRefl.nondegenerate_iff_separatingLeft.2 fun v hv => ?_
  have h := hv (Complex.I • v)
  change (star v ⬝ᵥ (Complex.I • v)).im = 0 at h
  rw [dotProduct_smul, smul_eq_mul, Complex.I_mul_im] at h
  have h0 : ∑ k, Complex.normSq (v k) = 0 := by
    rw [← h]
    simp [dotProduct, Complex.re_sum, Complex.normSq_apply]
  funext k
  exact Complex.normSq_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg _).1 h0 k
      (Finset.mem_univ k))

/-- A matrix of periods is the ratio of the periods of two bases. -/
theorem IsPeriodMap.eq_ratio (h : IsPeriodMap S per)
    {B : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (hA : S.surface.IsCupLagrangian A) {k : ℕ} {R : Matrix (Fin k) (Fin k) ℂ}
    (hR : IsPeriodRatio S.surface A B R) :
    k = g ∧ ∃ (a b : Fin k → singularCohomologyB ℤ S.surface.carrier ℤ 1)
      (W : Matrix (Fin g) (Fin k) ℂ),
      LinearIndependent ℤ a ∧ Submodule.span ℤ (Set.range a) = A ∧
      LinearIndependent ℤ b ∧ Submodule.span ℤ (Set.range b) = B ∧
      periodMatrix per a * W = 1 ∧ R = periodMatrix per b * W := by
  obtain ⟨a, b, γ, δ, ω, ha, hsa, hb, hsb, hloop, hω, hper⟩ := hR
  choose w hw using fun j => h.exists_dotProduct (ω j) (hω j)
  let W : Matrix (Fin g) (Fin k) ℂ := Matrix.of fun l j => w j l
  have hPW : periodMatrix per a * W = 1 := by
    ext i j
    rw [Matrix.one_apply, ← (hper i j).1, hw j _ _ (hloop i).1, Matrix.mul_apply]
    simp [periodMatrix, W, dotProduct, mul_comm]
  have hle : k ≤ g := by
    have h1 := Matrix.rank_mul_le_left (periodMatrix per a) W
    rw [hPW, Matrix.rank_one, Fintype.card_fin] at h1
    exact h1.trans ((Matrix.rank_le_card_width _).trans (Fintype.card_fin g).le)
  have hge : g ≤ k := by
    have hL := (h.isLagrangianB_span hA).two_mul_finrank isAlt_imForm nondegenerate_imForm
    rw [span_image_eq hsa] at hL
    have h2 : Module.finrank ℝ (Fin g → ℂ) = 2 * g := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Complex.finrank_real_complex, smul_eq_mul, mul_comm]
    have h3 : Module.finrank ℝ ↥(Submodule.span ℝ (Set.range (per ∘ a))) ≤ k :=
      (finrank_range_le_card _).trans (Fintype.card_fin k).le
    omega
  refine ⟨le_antisymm hle hge, a, b, W, ha, hsa, hb, hsb, hPW, ?_⟩
  ext i j
  rw [(hper i j).2, hw j _ _ (hloop i).2, Matrix.mul_apply]
  simp [periodMatrix, W, dotProduct, mul_comm]

/-- The periods of a basis of a Lagrangian subgroup form an invertible matrix: a real span on
which `Im (v̄ · w)` vanishes meets its rotation by `i` only in zero. -/
theorem IsPeriodMap.det_periodMatrix_ne_zero (h : IsPeriodMap S per)
    {B : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (hB : S.surface.IsCupLagrangian B) {b : Fin g → singularCohomologyB ℤ S.surface.carrier ℤ 1}
    (hsb : Submodule.span ℤ (Set.range b) = B) : (periodMatrix per b).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  have hrank : Module.finrank ℝ ↥(Submodule.span ℝ (Set.range (per ∘ b))) = g := by
    have hL := (h.isLagrangianB_span hB).two_mul_finrank isAlt_imForm nondegenerate_imForm
    rw [span_image_eq hsb, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Complex.finrank_real_complex, smul_eq_mul] at hL
    omega
  have hli : LinearIndependent ℝ (per ∘ b) :=
    linearIndependent_iff_card_eq_finrank_span.2 (by rw [Fintype.card_fin, Set.finrank, hrank])
  obtain ⟨hre, him⟩ : (∀ i, (v i).re = 0) ∧ ∀ i, (v i).im = 0 := by
    set X := frameMap (periodMatrix per b) fun i => (v i).re
    set Y := frameMap (periodMatrix per b) fun i => (v i).im
    have hXY : X + Complex.I • Y = 0 := by
      rw [← hv]
      simp only [X, Y, frameMap_apply, ← Matrix.smul_vecMul, ← Matrix.add_vecMul]
      congr 1
      ext i
      simp [mul_comm Complex.I, Complex.re_add_im]
    have hX : X = -(Complex.I • Y) := eq_neg_of_add_eq_zero_left hXY
    have hiso := (h.isLagrangianB_span hB).1
    rw [span_image_eq hsb, ← frameSpan_periodMatrix] at hiso
    have h1 : (imForm g) X Y = 0 := hiso X ⟨_, rfl⟩ Y ⟨_, rfl⟩
    have hnorm : ∑ l, Complex.normSq (Y l) = 0 := by
      rw [← h1, hX]
      change _ = (star (-(Complex.I • Y)) ⬝ᵥ Y).im
      simp [dotProduct, Complex.im_sum, Complex.normSq_apply, add_comm]
    have hY : Y = 0 := funext fun l => Complex.normSq_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg _).1 hnorm l
        (Finset.mem_univ l))
    have hX0 : X = 0 := by rw [hX, hY, smul_zero, neg_zero]
    have key : ∀ x : Fin g → ℝ, frameMap (periodMatrix per b) x = 0 → ∀ i, x i = 0 := by
      intro x hx
      refine Fintype.linearIndependent_iff.1 hli x ?_
      rw [← hx]
      ext j
      simp [frameMap_apply, Matrix.vecMul, dotProduct, periodMatrix, Finset.sum_apply,
        Complex.real_smul]
    exact ⟨key _ hX0, key _ hY⟩
  exact hv0 (funext fun i => Complex.ext (hre i) (him i))

/-- The exponent of a matrix of periods is that of the periods of bases of the two subgroups. -/
theorem IsPeriodMap.exists_frameExponent_eq (h : IsPeriodMap S per)
    {B : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (hA : S.surface.IsCupLagrangian A) (hB : S.surface.IsCupLagrangian B) {k : ℕ}
    {R : Matrix (Fin k) (Fin k) ℂ} (hR : IsPeriodRatio S.surface A B R) :
    ∃ a b : Fin g → singularCohomologyB ℤ S.surface.carrier ℤ 1,
      LinearIndependent ℤ a ∧ Submodule.span ℤ (Set.range a) = A ∧
      LinearIndependent ℤ b ∧ Submodule.span ℤ (Set.range b) = B ∧
      (periodMatrix per a).det ≠ 0 ∧ (periodMatrix per b).det ≠ 0 ∧
      frameExponent R = frameExponent (periodMatrix per b * (periodMatrix per a)⁻¹) := by
  obtain ⟨rfl, a, b, W, ha, hsa, hb, hsb, hPW, rfl⟩ := h.eq_ratio hA hR
  have hdet := congrArg Matrix.det hPW
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  refine ⟨a, b, ha, hsa, hb, hsb, left_ne_zero_of_mul_eq_one hdet, ?_, ?_⟩
  · exact h.det_periodMatrix_ne_zero hB hsb
  · rw [Matrix.inv_eq_right_inv hPW]

/-- **All matrices of periods of two subgroups have the same exponent**, given a map of periods. -/
theorem IsPeriodMap.frameExponent_eq (h : IsPeriodMap S per)
    {B : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (hA : S.surface.IsCupLagrangian A) (hB : S.surface.IsCupLagrangian B) {k l : ℕ}
    {R : Matrix (Fin k) (Fin k) ℂ} {R' : Matrix (Fin l) (Fin l) ℂ}
    (hR : IsPeriodRatio S.surface A B R) (hR' : IsPeriodRatio S.surface A B R') :
    frameExponent R = frameExponent R' := by
  obtain ⟨a, b, ha, hsa, hb, hsb, -, -, e⟩ := h.exists_frameExponent_eq hA hB hR
  obtain ⟨a', b', -, hsa', -, hsb', -, -, e'⟩ := h.exists_frameExponent_eq hA hB hR'
  obtain ⟨U, hU, eU⟩ := exists_periodMatrix_eq_mul (per := per) ha (hsa'.trans hsa.symm)
  obtain ⟨V, hV, eV⟩ := exists_periodMatrix_eq_mul (per := per) hb (hsb'.trans hsb.symm)
  rw [e, e', eU, eV, frameExponent_change _ _ hU hV]

/-- **The composition of frame exponents on a surface**, given a map of periods. -/
theorem IsPeriodMap.frameExponent_add_sub (h : IsPeriodMap S per)
    {B D : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (hA : ∀ a ∈ A, ∀ b ∈ A, S.cupForm a b = 0) (hB : ∀ a ∈ B, ∀ b ∈ B, S.cupForm a b = 0)
    (hD : ∀ a ∈ D, ∀ b ∈ D, S.cupForm a b = 0) (hA' : S.surface.IsCupLagrangian A)
    (hB' : S.surface.IsCupLagrangian B) (hD' : S.surface.IsCupLagrangian D) {k l m : ℕ}
    {R : Matrix (Fin k) (Fin k) ℂ} {R' : Matrix (Fin l) (Fin l) ℂ} {R'' : Matrix (Fin m) (Fin m) ℂ}
    (hR : IsPeriodRatio S.surface A B R) (hR' : IsPeriodRatio S.surface B D R')
    (hR'' : IsPeriodRatio S.surface A D R'') :
    frameExponent R + frameExponent R' - frameExponent R'' =
      (Real.pi : ℂ) * Complex.I / 2 * (S.wallIndex A B D hA hB hD : ℂ) := by
  obtain ⟨a, b, ha, hsa, hb, hsb, hPa, hPb, ex⟩ := h.exists_frameExponent_eq hA' hB' hR
  obtain ⟨b', d, -, hsb', hd, hsd, -, hPd, ey⟩ := h.exists_frameExponent_eq hB' hD' hR'
  obtain ⟨a', d', -, hsa', -, hsd', -, -, ez⟩ := h.exists_frameExponent_eq hA' hD' hR''
  rw [ex, ey, ez]
  obtain ⟨U, hU, eU⟩ := exists_periodMatrix_eq_mul (per := per) hb (hsb'.trans hsb.symm)
  obtain ⟨U', hU', eU'⟩ := exists_periodMatrix_eq_mul (per := per) ha (hsa'.trans hsa.symm)
  obtain ⟨V, hV, eV⟩ := exists_periodMatrix_eq_mul (per := per) hd (hsd'.trans hsd.symm)
  have one : periodMatrix per d = toComplex 1 * periodMatrix per d := by
    rw [toComplex, map_one, Matrix.one_mul]
  rw [eU, eU', eV]
  conv_lhs => enter [1, 2]; rw [one]
  rw [frameExponent_change _ _ hU (by simp), frameExponent_change _ _ hU' hV]
  have span : ∀ {C : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)} {c : Fin g → _},
      Submodule.span ℤ (Set.range c) = C →
      (C.baseChange ℝ).map (realPeriods S per) = frameSpan (periodMatrix per c) := fun hc => by
    rw [map_realPeriods_baseChange, span_image_eq hc, ← frameSpan_periodMatrix]
  have iso : ∀ {C : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)} {c : Fin g → _},
      Submodule.span ℤ (Set.range c) = C → S.surface.IsCupLagrangian C →
      ∀ u ∈ frameSpan (periodMatrix per c), ∀ v ∈ frameSpan (periodMatrix per c),
        imForm g u v = 0 := fun hc hC => by
    rw [frameSpan_periodMatrix, ← span_image_eq hc]
    exact (h.isLagrangianB_span hC).1
  rw [FrameCocycle.frameExponent_add_sub hPa hPb hPd (iso hsa hA') (iso hsb hB') (iso hsd hD')]
  have := S.finite_singularCohomologyB_one
  rw [MarkedSurface.wallIndex, wallTripleIndex_eq_of_ker_le (realPeriods S per)
    h.imForm_realPeriods (span hsa) (span hsb) (span hsd) (h.ker_le hD') _ _ _
    (iso hsa hA') (iso hsb hB') (iso hsd hD')]


/-- **A map of periods from holomorphic representatives**: if the classes map into a Hermitian
space, spanning it over `ℝ`, so that the cup product pairing is a negative multiple of the
imaginary part of the product and the integral of each holomorphic form over a dual loop is the
product with a fixed vector, the coordinates in an orthonormal basis give a map of periods. -/
theorem exists_isPeriodMap {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (Θ : singularCohomologyB ℤ S.surface.carrier ℤ 1 →+ V)
    (hspan : Submodule.span ℝ (Set.range Θ) = ⊤) {c : ℝ} (hc : c < 0)
    (hβ : ∀ a b, (S.cupForm a b : ℝ) = c * (inner ℂ (Θ a) (Θ b)).im)
    (hint : ∀ η ∈ holomorphicForms S.surface.carrier, ∃ u : V,
      ∀ a γ, IsDualLoop S.surface a γ → pathIntegral η γ = inner ℂ (Θ a) u) :
    ∃ (m : ℕ) (per : singularCohomologyB ℤ S.surface.carrier ℤ 1 →ₗ[ℤ] (Fin m → ℂ)),
      IsPeriodMap S per := by
  set e := stdOrthonormalBasis ℂ V
  set r : ℝ := Real.sqrt (-c)
  have hr : r * r = -c := Real.mul_self_sqrt (by linarith)
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (neg_pos.2 hc)).ne'
  let T : V →ₗ[ℝ] (Fin (Module.finrank ℂ V) → ℂ) :=
    { toFun := fun v k => (r : ℂ) * starRingEnd ℂ (e.repr v k)
      map_add' := fun v w => by ext k; simp [mul_add]
      map_smul' := fun a v => by
        ext k
        simp [← Complex.coe_smul]
        ring }
  have hT : Function.Surjective T := by
    intro x
    refine ⟨e.repr.symm (WithLp.toLp 2 fun k => starRingEnd ℂ (x k / (r : ℂ))), funext fun k => ?_⟩
    simp [T, mul_div_cancel₀ _ hr0]
  refine ⟨_, (T.toAddMonoidHom.comp Θ).toIntLinearMap, ?_, ?_, ?_⟩
  · refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨v, rfl⟩ := hT x
    have h := Submodule.mem_map_of_mem (f := T)
      (hspan.ge (Submodule.mem_top : v ∈ (⊤ : Submodule ℝ V)))
    rw [Submodule.map_span, ← Set.range_comp] at h
    exact h
  · intro a b
    rw [hβ, ← e.repr.inner_map_map (Θ a) (Θ b)]
    show (star (T (Θ a)) ⬝ᵥ T (Θ b)).im = _
    simp only [PiLp.inner_apply, RCLike.inner_apply, dotProduct, Complex.im_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [T]
    linear_combination ((e.repr (Θ a) k).im * (e.repr (Θ b) k).re -
      (e.repr (Θ a) k).re * (e.repr (Θ b) k).im) * hr
  · intro η hη
    obtain ⟨u, hu⟩ := hint η hη
    refine ⟨fun k => e.repr u k / (r : ℂ), fun a γ hγ => ?_⟩
    rw [hu a γ hγ, ← e.repr.inner_map_map (Θ a) u]
    simp only [PiLp.inner_apply, RCLike.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    show _ = e.repr u k / (r : ℂ) * ((r : ℂ) * starRingEnd ℂ (e.repr (Θ a) k))
    field_simp

end FarTopology.ConformalBlocks.FrameCocycle
