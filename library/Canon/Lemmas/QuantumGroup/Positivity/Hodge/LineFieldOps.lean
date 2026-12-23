/-
Duals, products, images and pullbacks of line fields.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.LineField
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.FubiniStudy.Tensor
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Tower.StepLines
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Operations on line fields

* `HodgeRiemann.ChartAtlas.LineField.map`: the image under a linear isometry, the same curvature.
* `HodgeRiemann.ChartAtlas.LineField.dual`: the dual line, the opposite curvature.
* `HodgeRiemann.ChartAtlas.LineField.tensor`: the product, the sum of the curvatures; inner
  products multiply.
* `HodgeRiemann.ChartAtlas.LineField.piTensor`: the product of a family, the sum of the curvatures.
* `HodgeRiemann.coordinateInclusion`: the isometry along an injective map of the coordinates.
* `HodgeRiemann.ChartAtlas.LineField.pullback`: the line on a projective bundle over the atlas,
  the pulled back curvature.
-/

open Filter
open scoped ContDiff Topology InnerProductSpace ComplexConjugate

noncomputable section

namespace HodgeRiemann

/-- The inclusion of Euclidean spaces along an injective map of the coordinates. -/
def coordinateInclusion {n m : Type} [Fintype n] [Fintype m] (j : n → m)
    (hj : Function.Injective j) : EuclideanSpace ℂ n →ₗᵢ[ℂ] EuclideanSpace ℂ m where
  toFun v := WithLp.toLp 2 (Function.extend j v.ofLp 0)
  map_add' v w := by
    rw [WithLp.ofLp_add, ← WithLp.toLp_add, ← Function.extend_add, zero_add]
  map_smul' a v := by
    rw [WithLp.ofLp_smul, RingHom.id_apply, ← WithLp.toLp_smul, ← Function.extend_smul, smul_zero]
  norm_map' v := by
    classical
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine (Finset.sum_of_injOn j hj.injOn (by simp) (fun x _ hx => ?_) fun a _ => ?_).symm
    · change ‖Function.extend j v.ofLp 0 x‖ ^ 2 = 0
      rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hx ⟨a, by simp, ha⟩]
      simp
    · change _ = ‖Function.extend j v.ofLp 0 (j a)‖ ^ 2
      rw [hj.extend_apply]

namespace ChartAtlas.LineField

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d}

section Map

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G]
  [InnerProductSpace ℂ G]

/-- The image of a line field under a linear isometry. -/
def map (e : F →ₗᵢ[ℂ] G) (L : X.LineField F) : X.LineField G where
  vec σ z := e (L.vec σ z)
  contDiff_vec σ := (e.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp (L.contDiff_vec σ)
  ne_zero σ z := (map_ne_zero_iff e e.injective).2 (L.ne_zero σ z)
  exists_factor σ τ z hz := by
    obtain ⟨a, ha, he⟩ := L.exists_factor σ τ z hz
    exact ⟨a, ha, he.mono fun y hy => (congrArg e hy).trans (e.map_smul _ _)⟩

@[simp]
theorem map_vec (e : F →ₗᵢ[ℂ] G) (L : X.LineField F) (σ : ι) (z : Fin d → ℂ) :
    (L.map e).vec σ z = e (L.vec σ z) := rfl

theorem curvature_map (e : F →ₗᵢ[ℂ] G) (L : X.LineField F) :
    (L.map e).curvature = L.curvature := by
  funext σ
  refine congrArg ddForm (funext fun z => ?_)
  rw [logNormSq, logNormSq, map_vec, e.norm_map]

end Map

variable {m n : Type} [Fintype m] [Fintype n]

/-- The dual of a line in the conjugate coordinates. -/
def dual (L : X.LineField (EuclideanSpace ℂ m)) : X.LineField (EuclideanSpace ℂ m) where
  vec σ z := WithLp.toLp 2 fun i => ((‖L.vec σ z‖ ^ 2)⁻¹ : ℝ) * conj (L.vec σ z i)
  contDiff_vec σ := PiLp.contDiff_toLp.comp <| contDiff_pi.2 fun i =>
    (Complex.ofRealCLM.contDiff.comp (((L.contDiff_vec σ).norm_sq ℂ).inv
      fun z => pow_ne_zero 2 (norm_ne_zero_iff.2 (L.ne_zero σ z)))).mul
        (Complex.conjCLE.contDiff.comp ((contDiff_piLp 2).1 (L.contDiff_vec σ) i))
  ne_zero σ z h := L.ne_zero σ z <| by
    ext i
    simpa [L.ne_zero σ z] using congrArg (fun v => v i) h
  exists_factor σ τ z hz := by
    obtain ⟨a, ha, he⟩ := L.exists_factor σ τ z hz
    refine ⟨fun y => (a y)⁻¹, ha.inv (L.factor_ne_zero he), ?_⟩
    filter_upwards [he, ha.continuousAt.eventually_ne (L.factor_ne_zero he)] with y hy hy0
    simp only [Function.comp_apply] at hy ⊢
    rw [hy, norm_smul, mul_pow, ← Complex.normSq_eq_norm_sq]
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, map_mul, mul_inv, Complex.ofReal_mul,
      Complex.ofReal_inv, Complex.normSq_eq_conj_mul_self]
    have : conj (a y) ≠ 0 := by simpa using hy0
    field_simp

theorem inner_dual (L M : X.LineField (EuclideanSpace ℂ m)) (σ : ι) (z : Fin d → ℂ) :
    ⟪L.dual.vec σ z, M.dual.vec σ z⟫_ℂ =
      ((‖L.vec σ z‖ ^ 2)⁻¹ * (‖M.vec σ z‖ ^ 2)⁻¹ : ℝ) * ⟪M.vec σ z, L.vec σ z⟫_ℂ := by
  simp only [dual, PiLp.inner_apply, RCLike.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj, Complex.ofReal_mul]
  ring

theorem norm_sq_dual (L : X.LineField (EuclideanSpace ℂ m)) (σ : ι) (z : Fin d → ℂ) :
    ‖L.dual.vec σ z‖ ^ 2 = (‖L.vec σ z‖ ^ 2)⁻¹ := by
  have h := inner_dual L L σ z
  simp only [inner_self_eq_norm_sq_to_K] at h
  rw [← Complex.ofReal_inj]
  have h0 : (‖L.vec σ z‖ : ℂ) ≠ 0 := by simpa using L.ne_zero σ z
  push_cast at h ⊢
  rw [show (‖L.dual.vec σ z‖ : ℂ) ^ 2 = _ from h]
  field_simp
  rfl

theorem curvature_dual (L : X.LineField (EuclideanSpace ℂ m)) :
    L.dual.curvature = -L.curvature := by
  funext σ z
  have h : L.dual.logNormSq σ = fun y => (-1 : ℝ) * L.logNormSq σ y := funext fun y => by
    rw [logNormSq, norm_sq_dual, Real.log_inv, logNormSq, neg_one_mul]
  rw [curvature, h, ddForm_const_mul _ (L.contDiffAt_logNormSq_two σ z), neg_one_smul]
  rfl

/-- The product of two lines. -/
def tensor (L : X.LineField (EuclideanSpace ℂ m)) (M : X.LineField (EuclideanSpace ℂ n)) :
    X.LineField (EuclideanSpace ℂ (m × n)) where
  vec σ z := WithLp.toLp 2 fun p => L.vec σ z p.1 * M.vec σ z p.2
  contDiff_vec σ := PiLp.contDiff_toLp.comp <| contDiff_pi.2 fun p =>
    ((contDiff_piLp 2).1 (L.contDiff_vec σ) p.1).mul
      ((contDiff_piLp 2).1 (M.contDiff_vec σ) p.2)
  ne_zero σ z h := by
    obtain ⟨i, hi⟩ : ∃ i, L.vec σ z i ≠ 0 := by
      by_contra! h0
      exact L.ne_zero σ z (PiLp.ext h0)
    obtain ⟨j, hj⟩ : ∃ j, M.vec σ z j ≠ 0 := by
      by_contra! h0
      exact M.ne_zero σ z (PiLp.ext h0)
    exact mul_ne_zero hi hj (congrArg (fun v => v (i, j)) h)
  exists_factor σ τ z hz := by
    obtain ⟨a, ha, hea⟩ := L.exists_factor σ τ z hz
    obtain ⟨b, hb, heb⟩ := M.exists_factor σ τ z hz
    refine ⟨fun y => a y * b y, ha.mul hb, ?_⟩
    filter_upwards [hea, heb] with y hy hy'
    simp only [Function.comp_apply] at hy hy' ⊢
    ext p
    simp only [hy, hy', PiLp.smul_apply, smul_eq_mul]
    ring

theorem inner_tensor (L L' : X.LineField (EuclideanSpace ℂ m))
    (M M' : X.LineField (EuclideanSpace ℂ n)) (σ : ι) (z : Fin d → ℂ) :
    ⟪(L.tensor M).vec σ z, (L'.tensor M').vec σ z⟫_ℂ =
      ⟪L.vec σ z, L'.vec σ z⟫_ℂ * ⟪M.vec σ z, M'.vec σ z⟫_ℂ := by
  simp only [tensor, PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum, map_mul]
  refine Eq.trans ?_ Finset.sum_comm
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem curvature_tensor (L : X.LineField (EuclideanSpace ℂ m))
    (M : X.LineField (EuclideanSpace ℂ n)) :
    (L.tensor M).curvature = L.curvature + M.curvature := by
  funext σ z
  have h : (L.tensor M).logNormSq σ = fun y => L.logNormSq σ y + M.logNormSq σ y :=
    funext fun y => by
      have e : ‖(L.tensor M).vec σ y‖ ^ 2 = ‖L.vec σ y‖ ^ 2 * ‖M.vec σ y‖ ^ 2 := by
        apply Complex.ofReal_injective
        have h := inner_tensor L L M M σ y
        simp only [inner_self_eq_norm_sq_to_K] at h
        push_cast
        exact h
      rw [logNormSq, e, Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.2 (L.ne_zero σ y)))
        (pow_ne_zero 2 (norm_ne_zero_iff.2 (M.ne_zero σ y))), logNormSq, logNormSq]
  rw [curvature, h, ddForm_add (L.contDiffAt_logNormSq_two σ z) (M.contDiffAt_logNormSq_two σ z)]
  rfl

section PiTensor

variable {G : Type} [Fintype G] [DecidableEq G] {q : G → Type} [∀ g, Fintype (q g)]
  (L : ∀ g, X.LineField (EuclideanSpace ℂ (q g)))

theorem inner_piTensorVec (v w : ∀ g, EuclideanSpace ℂ (q g)) :
    ⟪WithLp.toLp 2 fun f : (∀ g, q g) => ∏ g, v g (f g),
      WithLp.toLp 2 fun f : (∀ g, q g) => ∏ g, w g (f g)⟫_ℂ = ∏ g, ⟪v g, w g⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, map_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun g i => w g i * conj (v g i)).symm

/-- The product of a family of lines. -/
def piTensor : X.LineField (EuclideanSpace ℂ (∀ g, q g)) where
  vec σ z := WithLp.toLp 2 fun f => ∏ g, (L g).vec σ z (f g)
  contDiff_vec σ := PiLp.contDiff_toLp.comp <| contDiff_pi.2 fun f =>
    contDiff_prod fun g _ => (contDiff_piLp 2).1 ((L g).contDiff_vec σ) (f g)
  ne_zero σ z h := by
    have h1 := inner_piTensorVec (fun g => (L g).vec σ z) fun g => (L g).vec σ z
    rw [h, inner_zero_left, eq_comm, Finset.prod_eq_zero_iff] at h1
    obtain ⟨g, -, hg⟩ := h1
    exact (L g).ne_zero σ z (inner_self_eq_zero.1 hg)
  exists_factor σ τ z hz := by
    choose a ha he using fun g => (L g).exists_factor σ τ z hz
    refine ⟨fun y => ∏ g, a g y, contDiffAt_prod fun g _ => ha g, ?_⟩
    filter_upwards [eventually_all.2 he] with y hy
    simp only [Function.comp_apply] at hy ⊢
    ext f
    simp only [PiLp.smul_apply, smul_eq_mul, hy, Finset.prod_mul_distrib]

theorem curvature_piTensor : (piTensor L).curvature = ∑ g, (L g).curvature := by
  funext σ z
  have h : (piTensor L).logNormSq σ = fun y => ∑ g, (1 : ℝ) * (L g).logNormSq σ y := by
    funext y
    have e : ‖(piTensor L).vec σ y‖ ^ 2 = ∏ g, ‖(L g).vec σ y‖ ^ 2 := by
      apply Complex.ofReal_injective
      have h := inner_piTensorVec (fun g => (L g).vec σ y) fun g => (L g).vec σ y
      simp only [inner_self_eq_norm_sq_to_K] at h
      push_cast
      exact h
    simp only [logNormSq, one_mul, e,
      Real.log_prod fun g _ => pow_ne_zero 2 (norm_ne_zero_iff.2 ((L g).ne_zero σ y))]
  rw [curvature, h, ddForm_sum_mul _ _ fun g _ => (L g).contDiffAt_logNormSq_two σ z,
    Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun g _ => one_smul _ _

end PiTensor

section Pullback

variable {r : ℕ} (P : ProjectiveFrame X m r) {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] (L : X.LineField F)

/-- A line field of the base on the projective bundle. -/
def pullback : P.step.LineField F where
  vec p w := L.vec p.1 (ProjectiveFrame.baseProj d r w)
  contDiff_vec p :=
    (L.contDiff_vec p.1).comp ((ProjectiveFrame.baseProj d r).restrictScalars ℝ).contDiff
  ne_zero p w := L.ne_zero p.1 _
  exists_factor p q w hw := by
    obtain ⟨a, ha, he⟩ := L.exists_factor p.1 q.1 _ hw.1
    have hb : ContDiffAt ℂ 2 (fun y => ProjectiveFrame.baseProj d r y) w :=
      (ProjectiveFrame.baseProj d r).contDiff.contDiffAt
    refine ⟨fun y => a (ProjectiveFrame.baseProj d r y), ha.comp w hb, ?_⟩
    filter_upwards [hb.continuousAt.tendsto.eventually he] with y hy
    simp only [Function.comp_apply] at hy ⊢
    rw [show ProjectiveFrame.baseProj d r (P.step.trans p q y) =
      X.trans p.1 q.1 (ProjectiveFrame.baseProj d r y) from P.baseProj_stepTrans p q y]
    exact hy

theorem curvature_pullback :
    (L.pullback P).curvature = ProjectiveFrame.pullbackBase d r L.curvature := by
  funext p w
  rw [ProjectiveFrame.pullbackBase_apply]
  refine (ddForm_comp (χ := L.logNormSq p.1) (L.contDiffAt_logNormSq_two p.1 _)
    (ProjectiveFrame.baseProj d r).contDiff.contDiffAt).trans ?_
  rw [((ProjectiveFrame.baseProj d r).restrictScalars ℝ).hasFDerivAt.fderiv
    (f := fun w => ProjectiveFrame.baseProj d r w)]
  rfl

end Pullback

end ChartAtlas.LineField

end HodgeRiemann
