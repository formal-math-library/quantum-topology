/-
Analysis for Chern–Simons theory on the product of a line and a sphere, reduced to the line.
-/
import Canon.FieldTheory.BV.Models.LineLaplacian
import Canon.Lemmas.FurtherTheory.BV.LineChernSimons

/-!
# Chern–Simons theory on the line times a sphere: the analysis

The de Rham differential on the components makes an elliptic complex, and derivatives in one of
two places are exchanged under the integral over the diagonal up to sign.
-/

open scoped Manifold ContDiff Matrix
open MeasureTheory Finset BVTheory
open BVTheory.Models (Space Line trivialBundle coord linePoint componentOp)

noncomputable section

namespace FurtherTheory.LineChernSimons

theorem lineDeriv_eq (g : Line → ℝ) (x : Line) :
    lineDeriv g x = deriv (fun t => g (linePoint t)) (coord x) :=
  rfl

/-- The commutator with a function is the multiplication by its derivative. -/
theorem commutator_lineDeriv {f g : Line → ℝ} (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ g) (x : Line) :
    BVTheory.commutator f lineDeriv g x = lineDeriv f x * g x := by
  simp only [BVTheory.commutator, Pi.sub_apply, smul_eq_mul, Pi.mul_apply, lineDeriv_eq]
  rw [deriv_fun_mul ((Models.contDiff_restrict hf).differentiable (by simp) _)
    ((Models.contDiff_restrict hg).differentiable (by simp) _), Models.linePoint_coord]
  ring

/-- The derivative has order one. -/
theorem isDiffOpOfOrder_lineDeriv : IsDiffOpOfOrder (𝓡 1) 1 lineDeriv where
  contMDiff_apply _ hu := contMDiff_iff_contDiff.mpr
    ((Models.contDiff_deriv' (Models.contDiff_restrict hu)).comp Models.contDiff_coord)
  map_add u v hu hv := by
    funext x
    exact deriv_fun_add ((Models.contDiff_restrict hu).differentiable (by simp) _)
      ((Models.contDiff_restrict hv).differentiable (by simp) _)
  map_smul c u _ := by
    funext x
    simp [lineDeriv, deriv_const_mul_field]
  iteratedCommutator_eq_zero fs hl hfs u hu := by
    obtain ⟨f, g, rfl⟩ := List.length_eq_two.mp hl
    have hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ f := hfs f (by simp)
    have hg : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ g := hfs g (by simp)
    funext x
    change BVTheory.commutator g lineDeriv (f • u) x - f x * BVTheory.commutator g lineDeriv u x = 0
    rw [commutator_lineDeriv hg (show ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (f • u) from hf.mul hu),
      commutator_lineDeriv hg hu]
    simp only [Pi.smul_apply', smul_eq_mul]
    ring

theorem differential_eq :
    differential = componentOp 1 (Matrix.of fun a c => (diffMat a c : ℝ)) lineDeriv :=
  rfl

/-- The differential makes an elliptic complex. -/
theorem isEllipticComplex_differential : IsEllipticComplex differential where
  isFieldOperator := differential_eq ▸ Models.isFieldOperator_componentOp isDiffOpOfOrder_lineDeriv fun a c h =>
    deg_of_diffMat (Int.cast_ne_zero.mp h)
  apply_apply u hu := by
    rw [differential_eq, Models.componentOp_componentOp isDiffOpOfOrder_lineDeriv
      isDiffOpOfOrder_lineDeriv _ _ hu]
    funext x a
    refine Finset.sum_eq_zero fun c _ => mul_eq_zero_of_left ?_ _
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun e _ => ?_
    show (diffMat a e : ℝ) * (diffMat e c : ℝ) = 0
    exact_mod_cast diffMat_mul a e c
  exists_orders := by
    have hd : ∀ p : ℤ, FieldOp.onDegree differential p =
        componentOp 1 (Matrix.of fun a c => if deg c = p then (diffMat a c : ℝ) else 0) lineDeriv := by
      intro p
      funext u x a
      simp only [FieldOp.onDegree, differential_eq, componentOp, Matrix.of_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : deg c = p <;> simp [hc, lineDeriv]
    refine ⟨fun _ => 1, fun p => ?_, fun x f hf hdf p v _ hv h0 => ?_⟩
    · rw [hd]
      exact Models.isDiffOpOfOrder_componentOp isDiffOpOfOrder_lineDeriv _
    have hne : lineDeriv f x ≠ 0 := by
      intro h
      refine hdf ?_
      rw [mfderiv_eq_fderiv]
      ext y
      have hp : HasDerivAt linePoint (linePoint 1) (coord x) :=
        (((hasDerivAt_id (coord x)).smul_const (linePoint 1)).congr_deriv
          (one_smul ℝ _)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun a =>
            PiLp.ext fun i => by fin_cases i; simp [linePoint])
      have hF : HasFDerivAt f (fderiv ℝ f x) (linePoint (coord x)) := by
        rw [Models.linePoint_coord]
        exact ((contMDiff_iff_contDiff.mp hf).differentiable (by simp) x).hasFDerivAt
      have h1 : fderiv ℝ f x (linePoint 1) = 0 :=
        ((hF.comp_hasDerivAt (coord x) hp).deriv).symm.trans h
      show fderiv ℝ f x y = 0
      rw [show y = coord y • linePoint 1 from
        PiLp.ext fun i => by fin_cases i; simp [linePoint, coord], map_smul, h1, smul_zero]
    have hs : ∀ (p : ℤ) (w : Fin 12 → ℝ) (a : Fin 12),
        (FieldOp.onDegree differential p).symbol 1 f x w a =
          ∑ c, (if deg c = p then (diffMat a c : ℝ) else 0) * (lineDeriv f x * w c) := by
      intro p w a
      rw [hd, FieldOp.symbol]
      erw [Models.iteratedCommutator_componentOp]
      refine Finset.sum_congr rfl fun c _ => ?_
      show _ * BVTheory.commutator f lineDeriv (fun _ => w c) x = _
      rw [commutator_lineDeriv hf contMDiff_const, Matrix.of_apply]
    have hker : ∀ e, ∑ c, (diffMat e c : ℝ) * v c = 0 := by
      intro e
      have := (hs p v e).symm.trans (congrFun h0 e)
      refine (mul_eq_zero_iff_right hne).mp (Eq.trans ?_ this)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : deg c = p
      · rw [if_pos hc]
        ring
      · simp [hc, hv c hc]
    refine ⟨fun e => (∑ b, (diffMat b e : ℝ) * v b) / lineDeriv f x, funext fun a => ?_⟩
    rw [hs]
    calc ∑ c, (if deg c = p - 1 then (diffMat a c : ℝ) else 0) *
          (lineDeriv f x * ((∑ b, (diffMat b c : ℝ) * v b) / lineDeriv f x))
        = ∑ c, (diffMat a c : ℝ) * ∑ b, (diffMat b c : ℝ) * v b := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [mul_div_cancel₀ _ hne]
          by_cases hc : deg c = p - 1
          · rw [if_pos hc]
          · rw [if_neg hc, zero_mul]
            symm
            refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ => ?_)
            by_cases hb : deg b = p
            · refine mul_eq_zero_of_left (Int.cast_eq_zero.mpr ?_) _
              by_contra hne'
              have := deg_of_diffMat hne'
              omega
            · simp [hv b hb]
      _ = ∑ c, (∑ b, (diffMat a c : ℝ) * (diffMat b c : ℝ) * v b +
            ∑ b, (diffMat c a : ℝ) * (diffMat c b : ℝ) * v b) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          simp only [mul_assoc, ← Finset.mul_sum]
          rw [hker c, mul_zero, add_zero]
      _ = ∑ b, ((∑ c, (diffMat a c * diffMat b c + diffMat c a * diffMat c b) : ℤ) : ℝ) * v b := by
          simp only [← Finset.sum_add_distrib]
          rw [Finset.sum_comm]
          push_cast
          simp only [Finset.sum_mul, add_mul]
      _ = v a := by
          rw [Finset.sum_eq_single a]
          · rw [diffMat_split, if_pos rfl]
            simp
          · intro b _ hb
            rw [diffMat_split, if_neg (Ne.symm hb)]
            simp
          · simp

/-! ### Calculus on the diagonal -/

/-- A pair of points of the line. -/
def pairPoint (q : ℝ × ℝ) : Fin 2 → Line := ![linePoint q.1, linePoint q.2]

theorem contDiff_pairPoint : ContDiff ℝ ∞ pairPoint :=
  contDiff_pi.2 fun i => by
    fin_cases i
    · exact Models.contDiff_linePoint.comp contDiff_fst
    · exact Models.contDiff_linePoint.comp contDiff_snd

/-- The derivative of a function of two points in the first, on the diagonal. -/
def derivFirst (g : (Fin 2 → Line) → ℝ) (x : Line) : ℝ := lineDeriv (fun z => g ![z, x]) x

/-- The derivative of a function of two points in the second, on the diagonal. -/
def derivSecond (g : (Fin 2 → Line) → ℝ) (x : Line) : ℝ := lineDeriv (fun z => g ![x, z]) x

theorem derivs_eq_fderiv {g : (Fin 2 → Line) → ℝ} (hg : ContDiff ℝ ∞ g) (x : Line) :
    derivFirst g x = fderiv ℝ (fun q => g (pairPoint q)) (coord x, coord x) (1, 0) ∧
      derivSecond g x = fderiv ℝ (fun q => g (pairPoint q)) (coord x, coord x) (0, 1) ∧
      HasDerivAt (fun t => g fun _ => linePoint t) (derivFirst g x + derivSecond g x) (coord x) := by
  set G := fun q => g (pairPoint q)
  set a := coord x with ha
  have hG : HasFDerivAt G (fderiv ℝ G (a, a)) (a, a) :=
    ((hg.comp contDiff_pairPoint).differentiable (by simp) _).hasFDerivAt
  have e : linePoint a = x := Models.linePoint_coord x
  have d1 : derivFirst g x = fderiv ℝ G (a, a) (1, 0) := by
    show deriv (fun t => g ![linePoint t, x]) a = _
    rw [← e]
    exact (HasFDerivAt.comp_hasDerivAt (f := fun t => (t, a)) a hG
      ((hasDerivAt_id' a).prodMk (hasDerivAt_const a a))).deriv
  have d2 : derivSecond g x = fderiv ℝ G (a, a) (0, 1) := by
    show deriv (fun t => g ![x, linePoint t]) a = _
    rw [← e]
    exact (HasFDerivAt.comp_hasDerivAt (f := fun t => (a, t)) a hG
      ((hasDerivAt_const a a).prodMk (hasDerivAt_id' a))).deriv
  refine ⟨d1, d2, ?_⟩
  rw [d1, d2, ← map_add, show ((1, 0) : ℝ × ℝ) + (0, 1) = (1, 1) by simp]
  refine (HasFDerivAt.comp_hasDerivAt (f := fun t => (t, t)) a hG
    ((hasDerivAt_id' a).prodMk (hasDerivAt_id' a))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => congrArg g (funext fun i => ?_))
  fin_cases i <;> rfl

/-- Integration by parts on the diagonal. -/
theorem integral_derivFirst {g : (Fin 2 → Line) → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) : ∫ x, derivFirst g x = -∫ x, derivSecond g x := by
  set G := fun q => g (pairPoint q)
  have hG : ContDiff ℝ ∞ G := hg.comp contDiff_pairPoint
  have hcont : ∀ w : ℝ × ℝ, Continuous fun t : ℝ => fderiv ℝ G (t, t) w := fun w =>
    ((hG.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_id)).clm_apply
      continuous_const
  have hK : IsCompact ((fun y : Fin 2 → Line => coord (y 0)) '' tsupport g) :=
    hgc.image (Models.contDiff_coord.continuous.comp (continuous_apply 0))
  have hzero : ∀ t, t ∉ (fun y : Fin 2 → Line => coord (y 0)) '' tsupport g →
      G (t, t) = 0 ∧ ∀ w, fderiv ℝ G (t, t) w = 0 := by
    intro t ht
    have hno : pairPoint (t, t) ∉ tsupport g := fun h =>
      ht ⟨_, h, by simp [pairPoint, Models.coord_linePoint]⟩
    refine ⟨image_eq_zero_of_notMem_tsupport (f := g) hno, fun w => ?_⟩
    have he : G =ᶠ[nhds (t, t)] fun _ => 0 := by
      filter_upwards [contDiff_pairPoint.continuous.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport g).isOpen_compl.mem_nhds hno)] with q hq
      exact image_eq_zero_of_notMem_tsupport (f := g) hq
    rw [he.fderiv_eq]
    simp
  have hint : ∀ w, Integrable fun t : ℝ => fderiv ℝ G (t, t) w := fun w =>
    (hcont w).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun t ht => (hzero t ht).2 w)
  have hW : ∀ t, HasDerivAt (fun t => G (t, t))
      (fderiv ℝ G (t, t) (1, 0) + fderiv ℝ G (t, t) (0, 1)) t := fun t => by
    rw [← map_add, show ((1, 0) : ℝ × ℝ) + (0, 1) = (1, 1) by simp]
    exact HasFDerivAt.comp_hasDerivAt (f := fun t => (t, t)) t
      (hG.differentiable (by simp) _).hasFDerivAt
      ((hasDerivAt_id' t).prodMk (hasDerivAt_id' t))
  have hI : Integrable fun t : ℝ => G (t, t) :=
    (hG.continuous.comp (continuous_id.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun t ht => (hzero t ht).1)
  rw [Models.integral_line, Models.integral_line]
  simp only [(derivs_eq_fderiv hg _).1, (derivs_eq_fderiv hg _).2.1, Models.coord_linePoint]
  rw [eq_neg_iff_add_eq_zero, ← integral_add (hint _) (hint _)]
  exact integral_eq_zero_of_hasDerivAt_of_integrable hW ((hint _).add (hint _)) hI

end FurtherTheory.LineChernSimons
