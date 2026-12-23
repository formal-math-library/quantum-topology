/-
Weakly harmonic forms are limits of nearly harmonic smooth forms.
-/
import Canon.Lemmas.Analysis.DiracSystem.MollifyingCharts
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.PairingBounds
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Semidefinite
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.StandardStar
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.StarField

/-!
# Smooth approximation of weakly harmonic forms

For the star operator of a star field, the global forms of a degree are read in the charts as
fields with values in a Euclidean space, and the bump functions glue them back.  Operators of
first order are read as first order systems, so by the lemma of Friedrichs every weakly harmonic
square integrable form is a limit of smooth forms with differential and codifferential tending
to zero.

* `HodgeRiemann.HodgeStar.IsFirstOrder`: an operator of first order.
* `HodgeRiemann.StarField.charts`: the readings in the charts.
* `HodgeRiemann.StarField.hasApproximation`: the approximation.
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace HodgeRiemann

namespace HodgeStar

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} (S : HodgeStar X) {k l : ℕ}

/-- An operator on global forms of first order, with the coefficients `a` and `b` in the charts. -/
structure IsFirstOrder (D : S.Smooth k →ₗ[ℝ] S.Smooth l)
    (a : ι → Coord d → (Fin d → ℂ) → Form d →L[ℝ] Form d)
    (b : ι → (Fin d → ℂ) → Form d →L[ℝ] Form d) : Prop where
  contDiff_symbol : ∀ σ i, ContDiff ℝ ∞ (a σ i)
  contDiff_zeroOrder : ∀ σ, ContDiff ℝ ∞ (b σ)
  toForm_apply : ∀ p σ z, S.toForm l (D p) σ z =
    (∑ i, a σ i z (fderiv ℝ (S.toForm k p σ) z (Form.coordVec i))) + b σ z (S.toForm k p σ z)

/-- The reading of a form of degree `k` in a chart. -/
def read (k : ℕ) (σ : ι) :
    S.Smooth k →ₗ[ℝ] ((Fin d → ℂ) → EuclideanSpace ℝ (Finset (Coord d))) where
  toFun p z := Form.toEuclid d (S.toForm k p σ z)
  map_add' p q := by
    funext z
    simp [map_add]
  map_smul' r p := by
    funext z
    simp [map_smul]

theorem gradeForm_read (p : S.Smooth k) (σ : ι) (z : Fin d → ℂ) :
    Form.gradeForm d k (S.read k σ p z) = S.toForm k p σ z :=
  Form.gradeForm_toEuclid ((S.toForm_mem p).2 σ z)

theorem contDiff_read (p : S.Smooth k) (σ : ι) : ContDiff ℝ ∞ (S.read k σ p) :=
  (Form.toEuclid d).contDiff.comp ((S.toForm_mem p).1.1 σ)

variable (k) in
open Classical in
/-- The global form of degree `k` of a field with compact support in a chart. -/
def glue (σ : ι) (w : (Fin d → ℂ) → EuclideanSpace ℝ (Finset (Coord d))) : S.Smooth k :=
  if h : ContDiff ℝ ∞ w ∧ HasCompactSupport w then
    (⟨X.extend σ fun z => Form.gradeForm d k (w z),
      X.isGlobal_extend ((Form.gradeForm d k).contDiff.comp h.1) (h.2.comp_left (map_zero _)),
      X.extend_mem_gr fun _ => Form.gradeForm_mem_gr _⟩ : X.globalGr k)
  else 0

theorem toForm_glue {σ : ι} {w : (Fin d → ℂ) → EuclideanSpace ℝ (Finset (Coord d))}
    (hw : ContDiff ℝ ∞ w) (hs : HasCompactSupport w) :
    S.toForm k (S.glue k σ w) = X.extend σ fun z => Form.gradeForm d k (w z) :=
  (congrArg (S.toForm k) (dif_pos ⟨hw, hs⟩)).trans rfl

theorem glue_sub {σ : ι} {w w' : (Fin d → ℂ) → EuclideanSpace ℝ (Finset (Coord d))}
    (hw : ContDiff ℝ ∞ w) (hs : HasCompactSupport w) (hw' : ContDiff ℝ ∞ w')
    (hs' : HasCompactSupport w') :
    S.glue k σ (fun z => w z - w' z) = S.glue k σ w - S.glue k σ w' := by
  refine S.toForm_injective ?_
  rw [map_sub, S.toForm_glue hw hs, S.toForm_glue hw' hs',
    S.toForm_glue (w := fun z => w z - w' z) (hw.sub hw') (hs.sub hs')]
  funext τ z
  by_cases hz : z ∈ X.dom τ σ
  · simp only [Pi.sub_apply, X.extend_of_mem hz, Form.pullField, map_sub]
  · simp only [Pi.sub_apply, X.extend_of_notMem hz, sub_zero]

end HodgeStar

namespace StarField

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} (P : StarField X) {k l : ℕ}

theorem norm_incl (p : P.toHodgeStar.Smooth k) : ‖P.toHodgeStar.incl k p‖ = ‖p‖ :=
  UniformSpace.Completion.norm_coe p

/-- The norm controls the readings on compact sets. -/
theorem exists_read_le (σ : ι) (K : Set (Fin d → ℂ)) (hK : IsCompact K) :
    ∃ C, ∀ p, ∫ z in K, ‖P.toHodgeStar.read k σ p z‖ ^ 2 ≤ C * ‖P.toHodgeStar.incl k p‖ ^ 2 := by
  obtain ⟨C, hC⟩ := P.exists_setIntegral_norm_sq_le σ k hK
  set E := (Form.toEuclid d).toContinuousLinearMap
  refine ⟨‖E‖ ^ 2 * C, fun p => ?_⟩
  rw [P.norm_incl, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hC p) (sq_nonneg _))
  rw [← MeasureTheory.integral_const_mul]
  refine setIntegral_mono_on
    (((P.toHodgeStar.contDiff_read p σ).continuous.norm.pow 2).continuousOn.integrableOn_compact hK)
    (((((P.toHodgeStar.toForm_mem p).1.1 σ).continuous.norm.pow 2).const_mul
      _).continuousOn.integrableOn_compact hK) hK.measurableSet fun z _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (E.le_opNorm _) 2

/-- The square mean controls the norm of a glued field. -/
theorem exists_glue_le (σ : ι) (K : Set (Fin d → ℂ)) (hK : IsCompact K) :
    ∃ C, ∀ w : (Fin d → ℂ) → EuclideanSpace ℝ (Finset (Coord d)), ContDiff ℝ ∞ w →
      (∀ z ∉ K, w z = 0) →
        ‖P.toHodgeStar.incl k (P.toHodgeStar.glue k σ w)‖ ^ 2 ≤ C * ∫ z, ‖w z‖ ^ 2 := by
  obtain ⟨C, hC⟩ := P.exists_norm_sq_extend_le σ k hK
  refine ⟨|C| * ‖Form.gradeForm d k‖ ^ 2, fun w hw h0 => ?_⟩
  have hs : HasCompactSupport w := HasCompactSupport.intro hK h0
  rw [P.norm_incl, mul_assoc, ← MeasureTheory.integral_const_mul]
  refine (hC (fun z => Form.gradeForm d k (w z)) ((Form.gradeForm d k).contDiff.comp hw)
    (fun z hz => by simp [h0 z hz]) _ (P.toHodgeStar.toForm_glue hw hs)).trans ?_
  refine (mul_le_mul_of_nonneg_right (le_abs_self C)
    (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        (((hw.continuous.norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.intro hK fun z hz => by simp [h0 z hz])).const_mul _)
        (ae_of_all _ fun z => ?_)) (abs_nonneg C))
  simp only
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((Form.gradeForm d k).le_opNorm _) 2

/-- A field of functionals is the pairing with a global form supported in the chart. -/
theorem exists_inner_eq (σ : ι) {ψ : (Fin d → ℂ) → EuclideanSpace ℝ (Finset (Coord d))}
    (hψ : ContDiff ℝ ∞ ψ) (hψs : HasCompactSupport ψ) :
    ∃ q, ∀ p, ⟪P.toHodgeStar.incl k p, P.toHodgeStar.incl k q⟫_ℝ =
      ∫ z, ⟪P.toHodgeStar.read k σ p z, ψ z⟫_ℝ := by
  set L := (-1 : ℝ) ^ d •
    (LinearMap.toContinuousLinearMap (Form.stdStar d)).comp (Form.gradeForm d k)
  have hgr : ∀ z, P.star σ z (L (ψ z)) ∈ Form.gr d k := fun z => by
    rcases le_or_gt k (2 * d) with hk | hk
    · have hL : L (ψ z) ∈ Form.gr d (2 * d - k) :=
        Submodule.smul_mem _ _ (Form.stdStar_mem_gr (Form.gradeForm_mem_gr (n := k) (ψ z)))
      have h := P.mem_gr σ z _ _ hL
      rwa [Nat.sub_sub_self hk] at h
    · have h0 : Form.gradeForm d k (ψ z) = 0 := Form.ext fun s => by
        rw [Form.gradeForm_apply, if_neg fun h => by have := Form.card_le_two_mul s; omega]
        rfl
      simp [L, h0]
  have hu : ContDiff ℝ ∞ fun z => Form.toEuclid d (P.star σ z (L (ψ z))) :=
    (Form.toEuclid d).contDiff.comp ((P.contDiff σ).clm_apply (L.contDiff.comp hψ))
  have hus : HasCompactSupport fun z => Form.toEuclid d (P.star σ z (L (ψ z))) :=
    HasCompactSupport.intro hψs fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]
  refine ⟨P.toHodgeStar.glue k σ fun z => Form.toEuclid d (P.star σ z (L (ψ z))), fun p => ?_⟩
  rw [P.toHodgeStar.inner_incl, ← P.toHodgeStar.inner_eq,
    P.inner_extend σ (w := fun z => L (ψ z)) (hψs.comp_left (map_zero L)) p _
      ((P.toHodgeStar.toForm_glue hu hus).trans (congrArg (X.extend σ)
        (funext fun z => Form.gradeForm_toEuclid (hgr z)))),
    ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have hsq : ((-1 : ℝ) ^ d) * (-1) ^ d = 1 := by simp [← mul_pow]
  simp only [L, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', mul_smul_comm, map_smul, smul_eq_mul]
  rw [mul_assoc, ← mul_assoc ((-1 : ℝ) ^ d), hsq, one_mul,
    Form.top_mul_stdStar ((P.toHodgeStar.toForm_mem p).2 σ z), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  change _ = ψ z s * P.toHodgeStar.toForm k p σ z s
  rw [Form.gradeForm_apply]
  split_ifs with h
  · ring
  · simp [(P.toHodgeStar.toForm_mem p).2 σ z s h]

/-- The readings in the charts, glued back by the bump functions. -/
def charts (k : ℕ) :
    DiracSystem.MollifyingCharts (EuclideanSpace ℝ (Finset (Coord d))) ι
      (volume : Measure (Fin d → ℂ)) (P.toHodgeStar.incl k) where
  read := P.toHodgeStar.read k
  glue := P.toHodgeStar.glue k
  cutoff σ := X.bump σ σ
  contDiff_cutoff σ := X.bump_smooth σ σ
  hasCompactSupport_cutoff := X.bump_compact
  contDiff_read σ p := P.toHodgeStar.contDiff_read p σ
  exists_read_le := P.exists_read_le
  exists_glue_le := P.exists_glue_le
  glue_sub σ w w' hw hs hw' hs' := by rw [P.toHodgeStar.glue_sub hw hs hw' hs', map_sub]
  sum_glue p := by
    refine congrArg (P.toHodgeStar.incl k) (P.toHodgeStar.toForm_injective ?_)
    rw [map_sum]
    refine (Finset.sum_congr rfl fun σ _ => ?_).trans (X.sum_cut (P.toHodgeStar.toForm k p))
    rw [P.toHodgeStar.toForm_glue (w := fun z => X.bump σ σ z • P.toHodgeStar.read k σ p z)
      ((X.bump_smooth σ σ).smul (P.toHodgeStar.contDiff_read p σ)) (X.bump_compact σ).smul_right]
    funext τ z
    by_cases hz : z ∈ X.dom τ σ
    · rw [X.extend_of_mem hz, Form.pullField, map_smul, P.toHodgeStar.gradeForm_read, map_smul,
        (P.toHodgeStar.toForm_mem p).1.2 τ σ z hz, ChartAtlas.cut, X.bump_trans σ τ σ z hz]
    · rw [X.extend_of_notMem hz, ChartAtlas.cut,
        image_eq_zero_of_notMem_tsupport fun h => hz (X.tsupport_bump σ τ h), zero_smul]
  exists_inner_eq σ _ hψ hψs := P.exists_inner_eq σ hψ hψs

/-- An operator of first order with a formal adjoint is an operator of first order in the
readings. -/
theorem isOperator {D : P.toHodgeStar.Smooth k →ₗ[ℝ] P.toHodgeStar.Smooth l}
    {T : P.toHodgeStar.Smooth l →ₗ[ℝ] P.toHodgeStar.Smooth k}
    {a : ι → Coord d → (Fin d → ℂ) → Form d →L[ℝ] Form d}
    {b : ι → (Fin d → ℂ) → Form d →L[ℝ] Form d} (hD : P.toHodgeStar.IsFirstOrder D a b)
    (hT : ∀ p q, ⟪D p, q⟫_ℝ = ⟪p, T q⟫_ℝ) :
    (P.charts k).IsOperator (P.charts l) Form.coordVec D T
      (fun σ i z => ((Form.toEuclid d).toContinuousLinearMap.comp (a σ i z)).comp
        (Form.gradeForm d k))
      (fun σ z => ((Form.toEuclid d).toContinuousLinearMap.comp (b σ z)).comp
        (Form.gradeForm d k)) where
  cutoff_eq := rfl
  contDiff_symbol σ i := (contDiff_const.clm_comp (hD.contDiff_symbol σ i)).clm_comp contDiff_const
  contDiff_zeroOrder σ :=
    (contDiff_const.clm_comp (hD.contDiff_zeroOrder σ)).clm_comp contDiff_const
  read_apply σ p z := by
    have hd : ∀ v, Form.gradeForm d k (fderiv ℝ (P.toHodgeStar.read k σ p) z v) =
        fderiv ℝ (P.toHodgeStar.toForm k p σ) z v := fun v => by
      have h := ((Form.gradeForm d k).hasFDerivAt.comp z
        ((P.toHodgeStar.contDiff_read p σ).differentiable (by simp) z).hasFDerivAt).fderiv
      rw [show (Form.gradeForm d k ∘ P.toHodgeStar.read k σ p) = P.toHodgeStar.toForm k p σ from
        funext fun w => P.toHodgeStar.gradeForm_read p σ w] at h
      exact (DFunLike.congr_fun h v).symm
    change Form.toEuclid d (P.toHodgeStar.toForm l (D p) σ z) = _
    simp only [DiracSystem.applyOperator, DiracSystem.applySystem, charts, hD.toForm_apply,
      map_add, map_sum, ContinuousLinearMap.comp_apply, hd, P.toHodgeStar.gradeForm_read]
    rfl
  apply_glue σ w hw hs := by
    refine congrArg (P.toHodgeStar.incl l) (P.toHodgeStar.toForm_injective ?_)
    have hu : P.toHodgeStar.toForm k (P.toHodgeStar.glue k σ w) =
        X.extend σ fun z => Form.gradeForm d k (w z) :=
      P.toHodgeStar.toForm_glue hw hs
    set A := DiracSystem.applyOperator Form.coordVec
      (fun i z => ((Form.toEuclid d).toContinuousLinearMap.comp (a σ i z)).comp
        (Form.gradeForm d k))
      (fun z => ((Form.toEuclid d).toContinuousLinearMap.comp (b σ z)).comp (Form.gradeForm d k)) w
    have hA : ∀ z, Form.gradeForm d l (A z) =
        P.toHodgeStar.toForm l (D (P.toHodgeStar.glue k σ w)) σ z := fun z => by
      have hd : ∀ v, fderiv ℝ (fun y => Form.gradeForm d k (w y)) z v =
          Form.gradeForm d k (fderiv ℝ w z v) := fun v => DFunLike.congr_fun
        ((Form.gradeForm d k).hasFDerivAt.comp z
          (hw.differentiable (by simp) z).hasFDerivAt).fderiv v
      have hz := hD.toForm_apply (P.toHodgeStar.glue k σ w) σ z
      rw [hu, X.extend_self] at hz
      simp only [hd] at hz
      rw [← Form.gradeForm_toEuclid
        ((P.toHodgeStar.toForm_mem (D (P.toHodgeStar.glue k σ w))).2 σ z), hz]
      simp [A, DiracSystem.applyOperator, DiracSystem.applySystem]
    change P.toHodgeStar.toForm l (D (P.toHodgeStar.glue k σ w)) =
      P.toHodgeStar.toForm l (P.toHodgeStar.glue l σ A)
    rw [P.toHodgeStar.toForm_glue (DiracSystem.contDiff_applyOperator
        (fun i => (contDiff_const.clm_comp (hD.contDiff_symbol σ i)).clm_comp contDiff_const)
        ((contDiff_const.clm_comp (hD.contDiff_zeroOrder σ)).clm_comp contDiff_const) hw)
      (HasCompactSupport.intro hs fun _ hx => DiracSystem.applyOperator_eq_zero hx)]
    funext τ z
    by_cases hz : z ∈ X.dom τ σ
    · rw [X.extend_of_mem hz, Form.pullField, hA, (P.toHodgeStar.toForm_mem _).1.2 τ σ z hz]
    · rw [X.extend_of_notMem hz, hD.toForm_apply]
      rcases X.extend_eventuallyEq (σ := σ) (u := fun z => Form.gradeForm d k (w z))
        (hs.comp_left (map_zero _)) τ z with ⟨h, -⟩ | h
      · exact absurd h hz
      · rw [← hu] at h
        simp [h.fderiv_eq, h.eq_of_nhds]
  inner_apply p q := by
    rw [P.toHodgeStar.inner_incl, ← P.toHodgeStar.inner_eq, P.toHodgeStar.inner_incl,
      ← P.toHodgeStar.inner_eq, hT]

/-- **Weakly harmonic forms are limits of nearly harmonic smooth forms**, for the star operator
of a star field and a differential and codifferential of first order. -/
theorem hasApproximation {m n : ℕ} (K : P.toHodgeStar.MiddleCalculus m n)
    {a a' : ι → Coord d → (Fin d → ℂ) → Form d →L[ℝ] Form d}
    {b b' : ι → (Fin d → ℂ) → Form d →L[ℝ] Form d} (hd : P.toHodgeStar.IsFirstOrder K.dMid a b)
    (hδ : P.toHodgeStar.IsFirstOrder K.codiffMid a' b') : K.HasApproximation := by
  intro h h₁ h₂
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (UniformSpace.Completion.denseRange_coe h)
  choose y hy using hu
  refine (P.charts n).exists_seq_tendsto (P.isOperator hd K.adjoint_mid)
    (P.isOperator hδ fun p q => by rw [real_inner_comm, ← K.adjoint_below, real_inner_comm])
    (y := y) (hlim.congr fun j => (hy j).symm) (fun q => ?_) fun q => ?_
  · rw [real_inner_comm]
    exact h₂ _ ⟨q, rfl⟩
  · rw [real_inner_comm]
    exact h₁ _ ⟨q, rfl⟩

end StarField

end HodgeRiemann
