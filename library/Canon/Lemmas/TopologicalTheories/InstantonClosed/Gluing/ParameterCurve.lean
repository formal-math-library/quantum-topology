/-
The curve of solutions near a solution of a family of equations with one parameter.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.CurveTangent
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ParameterRow

/-!
# The curve of solutions with a parameter

Let a family of equations on the cylinder move with its parameter on a bounded interval of times
only, let a path solve the equation at one parameter, and let the linearisation there in the
weighted paths and the parameter, bordered by one functional, be uniquely solvable.  As the
parameter is one more component of the paths, the small pairs of a parameter and a weighted
correction that solve the equations form a differentiable curve in any space to which they map
with a reading, and its tangent at each point is the kernel vector of the linearisation there.

* `FarTopology.InstantonClosed.exists_rowBordered`: the parameter as a component of a bordered
  equation.
* `FarTopology.InstantonClosed.exists_parameterCurve`: the curve and its tangents.
-/

open Set Filter Topology Real
open scoped RealInnerProductSpace BoundedContinuousFunction
open FarTopology.InstantonClosed.Cylinder

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

/-- The hyperbolic cosine clamped at the time `L`. -/
def clampCosh (L t : ℝ) : ℝ := min (cosh t) (cosh L)

/-- The clamped cosine is continuous. -/
theorem continuous_clampCosh (L : ℝ) : Continuous (clampCosh L) :=
  continuous_cosh.min continuous_const

/-- The clamped cosine is nonnegative and bounded. -/
theorem clampCosh_mem_Icc (L t : ℝ) : clampCosh L t ∈ Icc 0 (cosh L) :=
  ⟨le_min (cosh_pos t).le (cosh_pos L).le, min_le_right _ _⟩

/-- Before the time `L` the clamped cosine undoes the weight and the solution of the row. -/
theorem clampCosh_window (δ L t : ℝ) :
    L ≤ |t| ∨ exp (-(δ * log (cosh t))) * rowKernel (1 - δ) t * clampCosh L t = 1 := by
  refine or_iff_not_imp_left.2 fun h => ?_
  have hle : cosh t ≤ cosh L := cosh_le_cosh.2 ((not_le.1 h).le.trans (le_abs_self L))
  rw [clampCosh, min_eq_left hle]
  conv_lhs => arg 2; rw [← exp_log (cosh_pos t)]
  rw [rowKernel, ← exp_add, ← exp_add]
  convert exp_zero using 2
  ring

variable {S H X : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [TopologicalSpace X] {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H}
  {G : ℝ → ℝ × H → H} {r₀ L δ : ℝ} {p : ℝ →ᵇ H} {κ : ℝ →ᵇ ℝ}

/-- A term of order zero moves to the right hand side. -/
theorem isWeakPath_zero_iff {B : ℝ → H →L[ℝ] H} {f v : ℝ → H} :
    IsWeakPath i A B f v ↔ IsWeakPath i A 0 (fun t => f t - B t (v t)) v := by
  simp [IsWeakPath, inner_sub_left, sub_right_comm]

/-- The field with the parameter as a further component, which solves the row. -/
def rowField (G : ℝ → ℝ × H → H) (r₀ L t : ℝ) (x : WithLp 2 (H × ℝ)) : WithLp 2 (H × ℝ) :=
  rowLeft (G t (r₀ + clampCosh L t * x.snd, x.fst)) + tanh t • rowRight x.snd

/-- The derivative of the arguments of the field. -/
def rowArgument (L t : ℝ) : WithLp 2 (H × ℝ) →L[ℝ] ℝ × H :=
  (clampCosh L t • WithLp.sndL 2 ℝ H ℝ).prod (WithLp.fstL 2 ℝ H ℝ)

/-- The derivative of the field with the parameter as a component. -/
theorem hasFDerivAt_rowField (hG : ∀ t, Differentiable ℝ (G t)) (t : ℝ) (x : WithLp 2 (H × ℝ)) :
    HasFDerivAt (rowField G r₀ L t)
      (rowLeft.comp ((fderiv ℝ (G t) (r₀ + clampCosh L t * x.snd, x.fst)).comp (rowArgument L t)) +
        tanh t • rowRight.comp (WithLp.sndL 2 ℝ H ℝ)) x := by
  have hfun : rowField G r₀ L t = fun y => rowLeft (G t (((r₀, 0) : ℝ × H) + rowArgument L t y)) +
      (tanh t • rowRight.comp (WithLp.sndL 2 ℝ H ℝ)) y := funext fun y => by
    simp [rowField, rowArgument]
  have harg : ((r₀, 0) : ℝ × H) + rowArgument L t x = (r₀ + clampCosh L t * x.snd, x.fst) := by
    simp [rowArgument]
  rw [hfun, ← harg]
  have h1 := rowLeft.hasFDerivAt.comp x ((hG t _).hasFDerivAt.comp x
    ((rowArgument L t).hasFDerivAt.const_add ((r₀, 0) : ℝ × H)))
  exact h1.add (tanh t • rowRight.comp (WithLp.sndL 2 ℝ H ℝ)).hasFDerivAt

/-- The values of the derivative. -/
theorem fderiv_rowField_apply (hG : ∀ t, Differentiable ℝ (G t)) (t : ℝ)
    (x u : WithLp 2 (H × ℝ)) :
    fderiv ℝ (rowField G r₀ L t) x u =
      rowLeft (fderiv ℝ (G t) (r₀ + clampCosh L t * x.snd, x.fst) (0, u.fst) +
        (u.snd * clampCosh L t) •
          fderiv ℝ (G t) (r₀ + clampCosh L t * x.snd, x.fst) (1, 0)) +
        tanh t • rowRight u.snd := by
  rw [(hasFDerivAt_rowField hG t x).fderiv, ← map_smul (fderiv ℝ (G t) _), ← map_add]
  simp [rowArgument, mul_comm]

/-- The field and its derivative are continuous and the derivative is Lipschitz on balls. -/
theorem rowField_regular (hG : ∀ t, Differentiable ℝ (G t))
    (hGc : Continuous (Function.uncurry G))
    (hfc : Continuous (Function.uncurry fun t x => fderiv ℝ (G t) x))
    (hGK : ∀ r, ∃ K, 0 ≤ K ∧ ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖fderiv ℝ (G t) x - fderiv ℝ (G t) y‖ ≤ K * ‖x - y‖) (r₀ L r : ℝ) :
    Continuous (Function.uncurry (rowField G r₀ L)) ∧
      Continuous (Function.uncurry fun t x => fderiv ℝ (rowField G r₀ L t) x) ∧
      ∃ K, 0 ≤ K ∧ ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
        ‖fderiv ℝ (rowField G r₀ L t) x - fderiv ℝ (rowField G r₀ L t) y‖ ≤ K * ‖x - y‖ := by
  have htanh : Continuous tanh := by
    simp_rw [funext tanh_eq_sinh_div_cosh]
    exact continuous_sinh.div continuous_cosh fun t => (cosh_pos t).ne'
  have hs : Continuous fun z : ℝ × WithLp 2 (H × ℝ) => z.2.snd :=
    (WithLp.sndL 2 ℝ H ℝ).continuous.comp continuous_snd
  have harg : Continuous fun z : ℝ × WithLp 2 (H × ℝ) =>
      (z.1, ((r₀ + clampCosh L z.1 * z.2.snd, z.2.fst) : ℝ × H)) :=
    continuous_fst.prodMk ((continuous_const.add
      (((continuous_clampCosh L).comp continuous_fst).mul hs)).prodMk
        ((WithLp.fstL 2 ℝ H ℝ).continuous.comp continuous_snd))
  have hJc : Continuous (rowArgument (H := H) L) := by
    have h : rowArgument (H := H) L = fun t => clampCosh L t •
        (WithLp.sndL 2 ℝ H ℝ).prod (0 : WithLp 2 (H × ℝ) →L[ℝ] H) +
          (0 : WithLp 2 (H × ℝ) →L[ℝ] ℝ).prod (WithLp.fstL 2 ℝ H ℝ) := funext fun t => by
      ext u <;> simp [rowArgument]
    rw [h]
    exact ((continuous_clampCosh L).smul continuous_const).add continuous_const
  have hJn : ∀ t (u : WithLp 2 (H × ℝ)), ‖rowArgument L t u‖ ≤ cosh L * ‖u‖ := fun t u => by
    simp only [rowArgument, ContinuousLinearMap.prod_apply, Prod.norm_mk, FunLike.coe_smul,
      Pi.smul_apply, norm_smul, Real.norm_of_nonneg (clampCosh_mem_Icc L t).1]
    exact max_le (mul_le_mul (clampCosh_mem_Icc L t).2 (WithLp.norm_snd_le _ u) (norm_nonneg _)
      (cosh_pos L).le) ((WithLp.norm_fst_le _ u).trans
        (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_cosh L)))
  obtain ⟨K, hK, hlip⟩ := hGK (|r₀| + cosh L * r)
  refine ⟨(rowLeft.continuous.comp (hGc.comp harg)).add
      ((htanh.comp continuous_fst).smul (rowRight.continuous.comp hs)), ?_,
    K * cosh L * cosh L, mul_nonneg (mul_nonneg hK (cosh_pos L).le) (cosh_pos L).le,
    fun t x y hx hy => ?_⟩
  · simp only [fun t x => (hasFDerivAt_rowField (r₀ := r₀) (L := L) hG t x).fderiv]
    exact (continuous_const.clm_comp ((hfc.comp harg).clm_comp (hJc.comp continuous_fst))).add
      ((htanh.comp continuous_fst).smul continuous_const)
  · have hval : ∀ u : WithLp 2 (H × ℝ),
        ((r₀ + clampCosh L t * u.snd, u.fst) : ℝ × H) = (r₀, 0) + rowArgument L t u := fun u => by
      simp [rowArgument]
    have hb : ∀ u : WithLp 2 (H × ℝ), ‖u‖ ≤ r →
        ‖((r₀, 0) : ℝ × H) + rowArgument L t u‖ ≤ |r₀| + cosh L * r := fun u hu =>
      (norm_add_le _ _).trans (add_le_add (by simp) ((hJn t u).trans
        (mul_le_mul_of_nonneg_left hu (cosh_pos L).le)))
    rw [(hasFDerivAt_rowField hG t x).fderiv, (hasFDerivAt_rowField hG t y).fderiv, hval, hval,
      add_sub_add_right_eq_sub]
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg (mul_nonneg hK (cosh_pos L).le) (cosh_pos L).le) (norm_nonneg _))
      fun u => ?_
    simp only [sub_apply, ContinuousLinearMap.comp_apply]
    rw [← map_sub, norm_rowLeft, ← sub_apply]
    refine ((fderiv ℝ (G t) _ - fderiv ℝ (G t) _).le_opNorm _).trans ?_
    have hd := hlip t _ _ (hb x hx) (hb y hy)
    rw [add_sub_add_left_eq_sub, ← map_sub] at hd
    refine (mul_le_mul (hd.trans (mul_le_mul_of_nonneg_left (hJn t _) hK)) (hJn t u)
      (norm_nonneg _) (mul_nonneg hK (mul_nonneg (cosh_pos L).le (norm_nonneg _)))).trans_eq ?_
    ring

variable (hGd : ∀ t, Differentiable ℝ (G t))
  (hGL : ∀ t, L ≤ |t| → ∀ r x, G t (r, x) = G t (r₀, x))

include hGd hGL

/-- Where the field does not move with the parameter its derivative in it vanishes and the rest
does not depend on it. -/
theorem fderiv_eq_of_flat {t : ℝ} (ht : L ≤ |t|) (r r' : ℝ) (y : H) :
    fderiv ℝ (G t) (r, y) (1, 0) = 0 ∧ fderiv ℝ (G t) (r, y) = fderiv ℝ (G t) (r', y) := by
  have hcongr : G t = fun q : ℝ × H => (fun v => G t (r₀, v)) q.2 :=
    funext fun q => hGL t ht q.1 q.2
  have hd : Differentiable ℝ fun v => G t (r₀, v) :=
    (hGd t).comp ((differentiable_const r₀).prodMk differentiable_id)
  have hproj : ∀ q : ℝ × H, fderiv ℝ (G t) q =
      (fderiv ℝ (fun v => G t (r₀, v)) q.2).comp (ContinuousLinearMap.snd ℝ ℝ H) := fun q => by
    conv_lhs => rw [hcongr]
    exact ((hd q.2).hasFDerivAt.comp q hasFDerivAt_snd).fderiv
  exact ⟨by simp [hproj], by simp [hproj]⟩

/-- The clamped parameter is the parameter. -/
theorem apply_clamped (t x : ℝ) (y : H) :
    G t (r₀ + clampCosh L t * (exp (-(δ * log (cosh t))) * (x * rowKernel (1 - δ) t)), y) =
        G t (r₀ + x, y) ∧
      fderiv ℝ (G t)
          (r₀ + clampCosh L t * (exp (-(δ * log (cosh t))) * (x * rowKernel (1 - δ) t)), y) =
        fderiv ℝ (G t) (r₀ + x, y) := by
  rcases clampCosh_window δ L t with h | h
  · exact ⟨by rw [hGL t h, hGL t h (r₀ + x)], (fderiv_eq_of_flat hGd hGL h _ _ y).2⟩
  · have he : clampCosh L t * (exp (-(δ * log (cosh t))) * (x * rowKernel (1 - δ) t)) = x := by
      linear_combination x * h
    rw [he]
    exact ⟨rfl, rfl⟩

/-- The column of the row is the weighted derivative in the parameter. -/
theorem smul_column (t x r : ℝ) (y : H) :
    (x * rowKernel (1 - δ) t * clampCosh L t) • fderiv ℝ (G t) (r, y) (1, 0) =
      x • (exp (δ * log (cosh t)) • fderiv ℝ (G t) (r, y) (1, 0)) := by
  rcases clampCosh_window δ L t with h | h
  · simp [(fderiv_eq_of_flat hGd hGL h r r y).1]
  · rw [smul_smul]
    congr 1
    have he : exp (δ * log (cosh t)) * exp (-(δ * log (cosh t))) = 1 := by
      rw [← exp_add, add_neg_cancel, exp_zero]
    linear_combination x * exp (δ * log (cosh t)) * h -
      x * rowKernel (1 - δ) t * clampCosh L t * he

variable (hκ : ∀ t, κ t = rowKernel (1 - δ) t)

include hκ

/-- **The solutions with the parameter as a component** are those of a parameter and a path. -/
theorem isWeakPath_rowField_iff {g : ℝ → H} {E : ℝ → H →L[ℝ] H}
    (v : ℝ →ᵇ WithLp 2 (H × ℝ)) :
    IsWeakPath (rowTest i) (rowOperator A) 0
        (fun t => rowLeft (g t) - rowField G r₀ L t
            (rowLeft (p t) + exp (-(δ * log (cosh t))) • v t) -
          rowTerm (E t) (exp (-(δ * log (cosh t))) • v t))
        (fun t => rowLeft (p t) + exp (-(δ * log (cosh t))) • v t) ↔
      IsWeakPath i A 0
          (fun t => g t - G t (r₀ + (rowParts v).1,
              p t + exp (-(δ * log (cosh t))) • (rowParts v).2 t) -
            E t (exp (-(δ * log (cosh t))) • (rowParts v).2 t))
          (fun t => p t + exp (-(δ * log (cosh t))) • (rowParts v).2 t) ∧
        rowPath κ (rowParts v) = v := by
  have hup : ∀ t, HasDerivAt (fun s => exp (δ * log (cosh s)))
      (exp (δ * log (cosh t)) * (δ * tanh t)) t := fun t =>
    ((hasDerivAt_log_cosh t).const_mul δ).exp
  have hdown : ∀ t, HasDerivAt (fun s => exp (-(δ * log (cosh s))))
      (exp (-(δ * log (cosh t))) * -(δ * tanh t)) t := fun t =>
    ((hasDerivAt_log_cosh t).const_mul δ).neg.exp
  have hsnd : ∀ t, (rowLeft (p t) + exp (-(δ * log (cosh t))) • v t).snd =
      exp (-(δ * log (cosh t))) * (v t).snd := fun t => by
    simp
  have hrhs : ∀ t, (rowLeft (g t) -
      rowField G r₀ L t (rowLeft (p t) + exp (-(δ * log (cosh t))) • v t) -
      rowTerm (E t) (exp (-(δ * log (cosh t))) • v t) -
        (0 : ℝ → WithLp 2 (H × ℝ) →L[ℝ] WithLp 2 (H × ℝ)) t
          (rowLeft (p t) + exp (-(δ * log (cosh t))) • v t)).snd =
        -(tanh t * (exp (-(δ * log (cosh t))) * (v t).snd)) :=
    fun t => by simp [rowField]
  rw [isWeakPath_withRow_iff]
  simp only [hrhs, hsnd]
  have hfirst : rowPath κ (rowParts v) = v →
      (IsWeakPath i A 0 (fun t => (rowLeft (g t) - rowField G r₀ L t
            (rowLeft (p t) + exp (-(δ * log (cosh t))) • v t) -
            rowTerm (E t) (exp (-(δ * log (cosh t))) • v t) -
            (0 : ℝ → WithLp 2 (H × ℝ) →L[ℝ] WithLp 2 (H × ℝ)) t
              (rowLeft (p t) + exp (-(δ * log (cosh t))) • v t)).fst)
          (fun t => (rowLeft (p t) + exp (-(δ * log (cosh t))) • v t).fst) ↔
        IsWeakPath i A 0
          (fun t => g t - G t (r₀ + (rowParts v).1,
              p t + exp (-(δ * log (cosh t))) • (rowParts v).2 t) -
            E t (exp (-(δ * log (cosh t))) • (rowParts v).2 t))
          fun t => p t + exp (-(δ * log (cosh t))) • (rowParts v).2 t) := fun hv => by
    have hv2 : ∀ t, (v t).snd = (rowParts v).1 * rowKernel (1 - δ) t := fun t => by
      conv_lhs => rw [← hv]
      rw [snd_rowPath, hκ]
    refine iff_of_eq (congrArg₂ _ (funext fun t => ?_) (funext fun t => by simp))
    simp [rowField, hv2 t, (apply_clamped hGd hGL t ((v 0).snd) _).1]
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, hv⟩ => ⟨(hfirst hv).2 h1, fun t => ?_⟩⟩
  · have hv : rowPath κ (rowParts v) = v := rowPath_rowParts hκ fun t => by
      have h := (hup t).mul (h2 t)
      have he : ∀ s, exp (δ * log (cosh s)) * exp (-(δ * log (cosh s))) = 1 := fun s => by
        rw [← exp_add, add_neg_cancel, exp_zero]
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
      · simp only [Pi.mul_apply]
        linear_combination -(v s).snd * he s
      · linear_combination (δ * tanh t - tanh t) * (v t).snd * he t
    exact ⟨(hfirst hv).1 h1, hv⟩
  · rw [← hv]
    simp only [snd_rowPath, hκ]
    refine ((hdown t).mul ((hasDerivAt_rowKernel (1 - δ) t).const_mul _)).congr_deriv ?_
    ring

omit hκ in
/-- **The linearised equation with the parameter as a component.** -/
theorem isWeakPath_rowLinear_iff {E : ℝ → H →L[ℝ] H} (z : ℝ × (ℝ →ᵇ H))
    {B' : ℝ → H →L[ℝ] H}
    (hB' : ∀ t, B' t = (fderiv ℝ (G t) (r₀ + z.1,
        p t + exp (-(δ * log (cosh t))) • z.2 t)).comp
      (ContinuousLinearMap.inr ℝ ℝ H) + E t - (δ * tanh t) • ContinuousLinearMap.id ℝ H)
    {Bp : ℝ → WithLp 2 (H × ℝ) →L[ℝ] WithLp 2 (H × ℝ)} {x : ℝ → WithLp 2 (H × ℝ)}
    (hx₁ : ∀ t, (x t).fst = p t + exp (-(δ * log (cosh t))) • z.2 t)
    (hx₂ : ∀ t, (x t).snd = exp (-(δ * log (cosh t))) * (z.1 * rowKernel (1 - δ) t))
    (hBp : ∀ t, Bp t = fderiv ℝ (rowField G r₀ L t) (x t) + rowTerm (E t) -
      (δ * tanh t) • ContinuousLinearMap.id ℝ (WithLp 2 (H × ℝ)))
    (f v : ℝ → WithLp 2 (H × ℝ)) :
    IsWeakPath (rowTest i) (rowOperator A) Bp f v ↔
      IsWeakPath i A B' (fun t => (f t).fst - ((v t).snd * clampCosh L t) •
          fderiv ℝ (G t) (r₀ + z.1, p t + exp (-(δ * log (cosh t))) • z.2 t) (1, 0))
          (fun t => (v t).fst) ∧
        ∀ t, HasDerivAt (fun s => (v s).snd) ((f t).snd - (1 - δ) * tanh t * (v t).snd) t := by
  have hd : ∀ t, fderiv ℝ (G t) (r₀ + clampCosh L t * (x t).snd, (x t).fst) =
      fderiv ℝ (G t) (r₀ + z.1, p t + exp (-(δ * log (cosh t))) • z.2 t) := fun t => by
    rw [hx₁, hx₂]
    exact (apply_clamped hGd hGL t z.1 _).2
  rw [isWeakPath_withRow_iff, isWeakPath_zero_iff (B := B')]
  refine and_congr (iff_of_eq (congrArg₂ (IsWeakPath i A 0) (funext fun t => ?_) rfl))
    (forall_congr' fun t => ?_)
  · rw [hBp, hB', sub_apply, add_apply, fderiv_rowField_apply hGd, hd]
    simp
    abel
  · rw [hBp, sub_apply, add_apply, fderiv_rowField_apply hGd]
    refine iff_of_eq (congrArg (fun a => HasDerivAt (fun s => (v s).snd) a t) ?_)
    simp
    ring

variable [CompleteSpace H] {E : ℝ → H →L[ℝ] H} {Q : (ℝ →ᵇ H) →L[ℝ] ℝ} {b : ℝ}

omit [CompleteSpace H] hGd hGL hκ in
/-- The functional on the paths with the parameter as a component. -/
theorem rowBorder_apply (v : ℝ →ᵇ WithLp 2 (H × ℝ)) :
    ((Q.comp (ContinuousLinearMap.snd ℝ ℝ (ℝ →ᵇ H)) +
      b • ContinuousLinearMap.fst ℝ ℝ (ℝ →ᵇ H)).comp rowParts) v =
        Q (rowParts v).2 + b * (rowParts v).1 := by
  simp

omit [CompleteSpace H] in
/-- **The parameter as a component of a bordered equation**: uniquely solvable in the parameter
and the paths, it is uniquely solvable in the paths with one more component. -/
theorem exists_rowBordered (hδ : δ < 1)
    {B : ℝ →ᵇ (H →L[ℝ] H)}
    (hB : ∀ t, B t = (fderiv ℝ (G t) (r₀, p t)).comp (ContinuousLinearMap.inr ℝ ℝ H) + E t -
      (δ * tanh t) • ContinuousLinearMap.id ℝ H)
    {col : ℝ →ᵇ H}
    (hcol : ∀ t, col t = exp (δ * log (cosh t)) • fderiv ℝ (G t) (r₀, p t) (1, 0))
    {R : (ℝ →ᵇ H) × ℝ →L[ℝ] ℝ × (ℝ →ᵇ H)}
    (hR : ∀ f (z : ℝ × (ℝ →ᵇ H)),
      (IsWeakPath i A B (fun t => f.1 t - z.1 • col t) z.2 ∧ Q z.2 + b * z.1 = f.2) ↔ z = R f) :
    ∃ (Bp : ℝ →ᵇ (WithLp 2 (H × ℝ) →L[ℝ] WithLp 2 (H × ℝ)))
      (Rp : (ℝ →ᵇ WithLp 2 (H × ℝ)) × ℝ →L[ℝ] (ℝ →ᵇ WithLp 2 (H × ℝ))),
      (∀ t, Bp t = fderiv ℝ (rowField G r₀ L t) (rowLeft (p t)) + rowTerm (E t) -
        (δ * tanh t) • ContinuousLinearMap.id ℝ (WithLp 2 (H × ℝ))) ∧
      (∀ f (v : ℝ →ᵇ WithLp 2 (H × ℝ)), (IsWeakPath (rowTest i) (rowOperator A) Bp f.1 v ∧
        ((Q.comp (ContinuousLinearMap.snd ℝ ℝ (ℝ →ᵇ H)) +
          b • ContinuousLinearMap.fst ℝ ℝ (ℝ →ᵇ H)).comp rowParts) v = f.2) ↔ v = Rp f) ∧
      rowParts (Rp (0, 1)) = R (0, 1) := by
  have hc0 : 0 < 1 - δ := sub_pos.2 hδ
  have hκ0 : κ 0 = 1 := by rw [hκ, rowKernel_zero]
  -- the column with the clamped factor
  have hfac : Continuous fun t => clampCosh L t * exp (-(δ * log (cosh t))) :=
    (continuous_clampCosh L).mul (continuous_iff_continuousAt.2 fun t =>
      (((hasDerivAt_log_cosh t).const_mul δ).neg.exp).continuousAt)
  obtain ⟨C, hC⟩ : ∃ C, ∀ t, ‖(clampCosh L t * exp (-(δ * log (cosh t)))) • col t‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -|L|) (b := |L|)).exists_bound_of_continuousOn
      (hfac.smul col.continuous).continuousOn
    refine ⟨max C 0, fun t => ?_⟩
    by_cases ht : L ≤ |t|
    · simp [hcol, (fderiv_eq_of_flat hGd hGL ht r₀ r₀ (p t)).1]
    · exact (hC t (abs_le.1 ((not_le.1 ht).le.trans (le_abs_self L)))).trans (le_max_left _ _)
  set c₁ : ℝ →ᵇ H := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => (clampCosh L t * exp (-(δ * log (cosh t)))) • col t)
    (hfac.smul col.continuous) C hC
  have hc₁ : ∀ t, c₁ t = clampCosh L t • fderiv ℝ (G t) (r₀, p t) (1, 0) := fun t => by
    simp [c₁, hcol, smul_smul, mul_assoc, ← exp_add]
  set m := mulOp ((ContinuousLinearMap.smulRightL ℝ ℝ H
    (ContinuousLinearMap.id ℝ ℝ)).compLeftContinuousBounded ℝ c₁) with hm
  obtain ⟨P, hP⟩ := exists_tanhRow hc0
  set F₁ := (WithLp.fstL 2 ℝ H ℝ).compLeftContinuousBounded ℝ
  set F₂ := (WithLp.sndL 2 ℝ H ℝ).compLeftContinuousBounded ℝ
  set pick := ContinuousLinearMap.fst ℝ (ℝ →ᵇ WithLp 2 (H × ℝ)) ℝ
  have htanh : Continuous tanh := by
    simp_rw [funext tanh_eq_sinh_div_cosh]
    exact continuous_sinh.div continuous_cosh fun t => (cosh_pos t).ne'
  set Bp : ℝ →ᵇ (WithLp 2 (H × ℝ) →L[ℝ] WithLp 2 (H × ℝ)) :=
    ((ContinuousLinearMap.compL ℝ _ H _ rowLeft).comp
      ((ContinuousLinearMap.compL ℝ _ H H).flip (WithLp.fstL 2 ℝ H ℝ))).compLeftContinuousBounded
        ℝ B +
    ((ContinuousLinearMap.compL ℝ _ H _ rowLeft).comp (ContinuousLinearMap.smulRightL ℝ _ H
      (WithLp.sndL 2 ℝ H ℝ))).compLeftContinuousBounded ℝ c₁ +
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t => ((1 - δ) * tanh t) • rowRight.comp (WithLp.sndL 2 ℝ H ℝ))
      ((continuous_const.mul htanh).smul continuous_const)
      (‖1 - δ‖ * ‖(rowRight.comp (WithLp.sndL 2 ℝ H ℝ) : WithLp 2 (H × ℝ) →L[ℝ] _)‖)
      (fun t => by
        rw [norm_smul, norm_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _)
          (abs_tanh_lt_one t).le) (norm_nonneg _)) with hBp
  have hBpv : ∀ t, Bp t = fderiv ℝ (rowField G r₀ L t) (rowLeft (p t)) + rowTerm (E t) -
      (δ * tanh t) • ContinuousLinearMap.id ℝ (WithLp 2 (H × ℝ)) := by
    intro t
    refine ContinuousLinearMap.ext fun u => ?_
    conv_rhs => rw [sub_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      ← rowLeft_add_rowRight u, add_apply, fderiv_rowField_apply hGd]
    simp only [hBp, BoundedContinuousFunction.coe_add, Pi.add_apply, add_apply,
      ContinuousLinearMap.compLeftContinuousBounded_apply,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
      WithLp.fstL_apply, WithLp.sndL_apply, FunLike.coe_smul, Pi.smul_apply, rowTerm_apply]
    simp [hB, hc₁, smul_smul]
    module
  refine ⟨Bp,
    (rowPath κ).comp (R.comp ((F₁.comp pick - m.comp (P.comp (F₂.comp pick))).prod
        (ContinuousLinearMap.snd ℝ _ ℝ))) +
      (rowRight.compLeftContinuousBounded ℝ).comp (P.comp (F₂.comp pick)), hBpv, ?_, ?_⟩
  · intro f v
    rw [rowBorder_apply, isWeakPath_rowLinear_iff hGd hGL (δ := δ) (0 : ℝ × (ℝ →ᵇ H)) (B' := B)
      (E := E) (x := fun t => rowLeft (p t)) (p := p) (fun t => by simp [hB]) (fun t => by simp)
      (fun t => by simp) hBpv]
    set u := P (F₂ f.1) with hu
    have hu' := hP (F₂ f.1)
    have hpu : rowParts (rowRight.compLeftContinuousBounded ℝ u) = (0 : ℝ × (ℝ →ᵇ H)) :=
      Prod.ext (by simpa using hu'.1) (BoundedContinuousFunction.ext fun t => by simp)
    have hside : ∀ y : ℝ × (ℝ →ᵇ H),
        v = rowPath κ y + rowRight.compLeftContinuousBounded ℝ u →
        (fun t => (f.1 t).fst - ((v t).snd * clampCosh L t) •
          fderiv ℝ (G t) (r₀ + (0 : ℝ × (ℝ →ᵇ H)).1,
            p t + exp (-(δ * log (cosh t))) • (0 : ℝ × (ℝ →ᵇ H)).2 t) (1, 0)) =
          fun t => (F₁ f.1 - m u) t - y.1 • col t := fun y hy => by
      funext t
      rw [hcol, ← smul_column hGd hGL t y.1 r₀ (p t)]
      simp [hy, F₁, hm, hc₁, hκ, add_mul, add_smul, smul_smul, mul_comm (u t)]
      abel
    have hout : ∀ y, ((rowPath κ).comp (R.comp ((F₁.comp pick -
          m.comp (P.comp (F₂.comp pick))).prod (ContinuousLinearMap.snd ℝ _ ℝ))) +
        ((rowRight : ℝ →L[ℝ] WithLp 2 (H × ℝ)).compLeftContinuousBounded ℝ).comp
          (P.comp (F₂.comp pick))) f = y ↔
        rowPath κ (R (F₁ f.1 - m u, f.2)) + rowRight.compLeftContinuousBounded ℝ u = y :=
      fun y => Iff.rfl
    rw [eq_comm (a := v), hout]
    constructor
    · rintro ⟨⟨h1, h2⟩, hQ⟩
      have hv : v = rowPath κ (rowParts v) + rowRight.compLeftContinuousBounded ℝ u := by
        rw [← sub_eq_iff_eq_add]
        have h0 := rowPath_rowParts hκ (v := v - rowRight.compLeftContinuousBounded ℝ u)
          fun t => by
            have hd := (h2 t).sub (hu'.2 t)
            simp [← hu] at hd ⊢
            refine hd.congr_deriv ?_
            simp [F₂]
            ring
        rw [map_sub, hpu, sub_zero] at h0
        exact h0.symm
      have hz : rowParts v = R (F₁ f.1 - m u, f.2) := by
        refine (hR _ _).1 ⟨?_, hQ⟩
        rw [hside _ hv] at h1
        exact h1
      rw [← hz, ← hv]
    · intro hv
      set y := R (F₁ f.1 - m u, f.2)
      obtain ⟨hy1, hy2⟩ := (hR (F₁ f.1 - m u, f.2) y).2 rfl
      have hpv : rowParts v = y := by rw [← hv, map_add, hpu, add_zero, rowParts_rowPath hκ0]
      refine ⟨⟨?_, fun t => ?_⟩, by rw [hpv]; exact hy2⟩
      · rw [hside y hv.symm]
        rw [← hpv] at hy1 ⊢
        exact hy1
      · have hd := ((hasDerivAt_rowKernel (1 - δ) t).const_mul y.1).add (hu'.2 t)
        simp [← hv, hκ, F₂, ← hu] at hd ⊢
        exact hd.congr_deriv (by ring)
  · simp [pick, F₁, F₂, rowParts_rowPath hκ0]

omit [CompleteSpace H] in
/-- **Back to the parameter and the paths**: uniquely solvable with the parameter as a component,
the equation is uniquely solvable in both. -/
theorem exists_partsBordered (z : ℝ × (ℝ →ᵇ H))
    {Bp : ℝ →ᵇ (WithLp 2 (H × ℝ) →L[ℝ] WithLp 2 (H × ℝ))}
    {x : ℝ → WithLp 2 (H × ℝ)}
    (hx₁ : ∀ t, (x t).fst = p t + exp (-(δ * log (cosh t))) • z.2 t)
    (hx₂ : ∀ t, (x t).snd = exp (-(δ * log (cosh t))) * (z.1 * rowKernel (1 - δ) t))
    (hBp : ∀ t, Bp t = fderiv ℝ (rowField G r₀ L t) (x t) + rowTerm (E t) -
      (δ * tanh t) • ContinuousLinearMap.id ℝ (WithLp 2 (H × ℝ)))
    {Rp : (ℝ →ᵇ WithLp 2 (H × ℝ)) × ℝ →L[ℝ] (ℝ →ᵇ WithLp 2 (H × ℝ))}
    (hRp : ∀ f (v : ℝ →ᵇ WithLp 2 (H × ℝ)), (IsWeakPath (rowTest i) (rowOperator A) Bp f.1 v ∧
      ((Q.comp (ContinuousLinearMap.snd ℝ ℝ (ℝ →ᵇ H)) +
        b • ContinuousLinearMap.fst ℝ ℝ (ℝ →ᵇ H)).comp rowParts) v = f.2) ↔ v = Rp f) :
    ∃ (B' : ℝ →ᵇ (H →L[ℝ] H)) (col' : ℝ →ᵇ H) (R' : (ℝ →ᵇ H) × ℝ →L[ℝ] ℝ × (ℝ →ᵇ H)),
      (∀ t, B' t = (fderiv ℝ (G t) (r₀ + z.1,
          p t + exp (-(δ * log (cosh t))) • z.2 t)).comp
        (ContinuousLinearMap.inr ℝ ℝ H) + E t - (δ * tanh t) • ContinuousLinearMap.id ℝ H) ∧
      (∀ t, col' t = exp (δ * log (cosh t)) • fderiv ℝ (G t) (r₀ + z.1,
          p t + exp (-(δ * log (cosh t))) • z.2 t) (1, 0)) ∧
      (∀ f (y : ℝ × (ℝ →ᵇ H)), (IsWeakPath i A B' (fun t => f.1 t - y.1 • col' t) y.2 ∧
        Q y.2 + b * y.1 = f.2) ↔ y = R' f) ∧
      R' (0, 1) = rowParts (Rp (0, 1)) := by
  have hκ0 : κ 0 = 1 := by rw [hκ, rowKernel_zero]
  have hd : ∀ t, fderiv ℝ (G t) (r₀ + clampCosh L t * (x t).snd, (x t).fst) =
      fderiv ℝ (G t) (r₀ + z.1, p t + exp (-(δ * log (cosh t))) • z.2 t) := fun t => by
    rw [hx₁, hx₂]
    exact (apply_clamped hGd hGL t z.1 _).2
  set B' : ℝ →ᵇ (H →L[ℝ] H) :=
    ((ContinuousLinearMap.compL ℝ H _ H (WithLp.fstL 2 ℝ H ℝ)).comp
      ((ContinuousLinearMap.compL ℝ H _ _).flip rowLeft)).compLeftContinuousBounded ℝ Bp
    with hB'def
  set col' : ℝ →ᵇ H := (WithLp.fstL 2 ℝ H ℝ).compLeftContinuousBounded ℝ
    (mulOp Bp (rowRight.compLeftContinuousBounded ℝ κ)) with hcol'def
  have hB' : ∀ t, B' t = (fderiv ℝ (G t) (r₀ + z.1,
      p t + exp (-(δ * log (cosh t))) • z.2 t)).comp (ContinuousLinearMap.inr ℝ ℝ H) + E t -
        (δ * tanh t) • ContinuousLinearMap.id ℝ H := fun t => by
    refine ContinuousLinearMap.ext fun u => ?_
    simp [hB'def, hBp, fderiv_rowField_apply hGd, hd]
  have hcol' : ∀ t, col' t = exp (δ * log (cosh t)) • fderiv ℝ (G t) (r₀ + z.1,
      p t + exp (-(δ * log (cosh t))) • z.2 t) (1, 0) := fun t => by
    rw [← one_smul ℝ (exp (δ * log (cosh t)) • _), ← smul_column hGd hGL t 1]
    simp [hcol'def, hBp, fderiv_rowField_apply hGd, hd, hκ,
      show ((0, 0) : ℝ × H) = 0 from rfl]
  refine ⟨B', col', rowParts.comp (Rp.comp ((rowLeft.compLeftContinuousBounded ℝ).prodMap
    (ContinuousLinearMap.id ℝ ℝ))), hB', hcol', fun f y => ?_, by simp⟩
  have hiff : ∀ v : ℝ →ᵇ WithLp 2 (H × ℝ),
      IsWeakPath (rowTest i) (rowOperator A) Bp (rowLeft.compLeftContinuousBounded ℝ f.1) v ↔
      IsWeakPath i A B' (fun t => f.1 t - (rowParts v).1 • col' t) (rowParts v).2 ∧
        rowPath κ (rowParts v) = v := fun v => by
    rw [isWeakPath_rowLinear_iff hGd hGL z hB' hx₁ hx₂ hBp]
    have hside : rowPath κ (rowParts v) = v →
        (fun t => (rowLeft.compLeftContinuousBounded ℝ f.1 t).fst - ((v t).snd * clampCosh L t) •
          fderiv ℝ (G t) (r₀ + z.1, p t + exp (-(δ * log (cosh t))) • z.2 t) (1, 0)) =
          fun t => f.1 t - (rowParts v).1 • col' t := fun hv => funext fun t => by
      have hv2 : (v t).snd = (rowParts v).1 * rowKernel (1 - δ) t := by
        conv_lhs => rw [← hv]
        rw [snd_rowPath, hκ]
      rw [hcol', ← smul_column hGd hGL t, hv2]
      simp
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ⟨?_, fun t => ?_⟩⟩
    · have hv := rowPath_rowParts hκ (v := v) fun t => by
        refine (h2 t).congr_deriv ?_
        simp
      rw [hside hv] at h1
      exact ⟨h1, hv⟩
    · rw [hside h2]
      exact h1
    · rw [← h2]
      simp only [snd_rowPath, hκ]
      refine ((hasDerivAt_rowKernel (1 - δ) t).const_mul _).congr_deriv ?_
      simp
      ring
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_prodMap', Prod.map,
    ContinuousLinearMap.coe_id', id_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have h := (hRp (rowLeft.compLeftContinuousBounded ℝ f.1, f.2) (rowPath κ y)).1
      ⟨(hiff _).2 ⟨by rwa [rowParts_rowPath hκ0], by rw [rowParts_rowPath hκ0]⟩,
        by rw [rowBorder_apply, rowParts_rowPath hκ0, h2]⟩
    exact (rowParts_rowPath hκ0 y).symm.trans (congrArg rowParts h)
  · rintro rfl
    obtain ⟨h1, h2⟩ := (hRp (rowLeft.compLeftContinuousBounded ℝ f.1, f.2) _).2 rfl
    rw [rowBorder_apply] at h2
    exact ⟨((hiff _).1 h1).1, h2⟩

omit hGd hGL hκ

/-- **The curve of solutions with a parameter** near a solution with uniquely solvable bordered
linearisation, in a space to which nearby solutions map with a reading which is the functional to
first order; it is differentiable, with tangents in the kernels of the linearisations. -/
theorem exists_parameterCurve (p : ℝ →ᵇ H) {g : ℝ → H} (hE : Continuous E) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (r₀ : ℝ) (hGd : ∀ t, Differentiable ℝ (G t))
    (hGc : Continuous (Function.uncurry G))
    (hfc : Continuous (Function.uncurry fun t x => fderiv ℝ (G t) x))
    (hGK : ∀ r, ∃ K, 0 ≤ K ∧ ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖fderiv ℝ (G t) x - fderiv ℝ (G t) y‖ ≤ K * ‖x - y‖)
    (hGL : ∀ t, L ≤ |t| → ∀ r x, G t (r, x) = G t (r₀, x))
    (hwp : IsWeakPath i A 0 (fun t => g t - G t (r₀, p t)) p)
    (B : ℝ →ᵇ (H →L[ℝ] H))
    (hB : ∀ t, B t = (fderiv ℝ (G t) (r₀, p t)).comp (ContinuousLinearMap.inr ℝ ℝ H) + E t -
      (δ * tanh t) • ContinuousLinearMap.id ℝ H)
    (col : ℝ →ᵇ H)
    (hcol : ∀ t, col t = exp (δ * log (cosh t)) • fderiv ℝ (G t) (r₀, p t) (1, 0))
    (Q : (ℝ →ᵇ H) →L[ℝ] ℝ) (b : ℝ) {R : (ℝ →ᵇ H) × ℝ →L[ℝ] ℝ × (ℝ →ᵇ H)}
    (hR : ∀ f (z : ℝ × (ℝ →ᵇ H)),
      (IsWeakPath i A B (fun t => f.1 t - z.1 • col t) z.2 ∧ Q z.2 + b * z.1 = f.2) ↔ z = R f)
    {Sol : ℝ × (ℝ →ᵇ H) → Prop}
    (hSol : ∀ z, Sol z ↔ IsWeakPath i A 0
      (fun t => g t - G t (r₀ + z.1, p t + exp (-(δ * log (cosh t))) • z.2 t) -
        E t (exp (-(δ * log (cosh t))) • z.2 t))
      fun t => p t + exp (-(δ * log (cosh t))) • z.2 t)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (Θ : ℝ × (ℝ →ᵇ H) → X)
    (hΘ : ContinuousOn Θ {z | ‖z‖ ≤ ρ₀ ∧ Sol z}) (k : X → ℝ) (hk : ContinuousAt k (Θ 0))
    (hread : ∀ η > 0, ∃ ρ > 0, ∀ z z', ‖z‖ ≤ ρ → ‖z'‖ ≤ ρ → Sol z → Sol z' →
      |k (Θ z) - k (Θ z') - (Q (z.2 - z'.2) + b * (z.1 - z'.1))| ≤ η * ‖z - z'‖)
    (hiso : ∀ᶠ y in 𝓝 (Θ 0), ∀ z, ‖z‖ ≤ ρ₀ → Sol z → k y = k (Θ z) → y = Θ z) :
    ∃ (z : ℝ → ℝ × (ℝ →ᵇ H)) (σ C : ℝ), 0 < σ ∧ 0 ≤ C ∧
      ContinuousOn (fun t => Θ (z (σ * t))) (Icc (-1) 1) ∧
      InjOn (fun t => Θ (z (σ * t))) (Icc (-1) 1) ∧ z 0 = 0 ∧
      (∀ ε > 0, (fun t => Θ (z (σ * t))) '' Ioo (-ε) ε ∈ 𝓝 (Θ 0)) ∧
      HasDerivAt z (R (0, 1)) 0 ∧
      (∀ s, |s| ≤ σ → ‖z s‖ ≤ ρ₀ ∧ Sol (z s) ∧ Q (z s).2 + b * (z s).1 = s) ∧
      ∀ s, |s| < σ → ∃ (dz : ℝ × (ℝ →ᵇ H)) (B' : ℝ →ᵇ (H →L[ℝ] H)) (col' : ℝ →ᵇ H)
        (R' : (ℝ →ᵇ H) × ℝ →L[ℝ] ℝ × (ℝ →ᵇ H)),
        HasDerivAt z dz s ∧ ‖dz - R (0, 1)‖ ≤ C * |s| ∧ dz = R' (0, 1) ∧
        (∀ t, B' t = (fderiv ℝ (G t)
            (r₀ + (z s).1, p t + exp (-(δ * log (cosh t))) • (z s).2 t)).comp
              (ContinuousLinearMap.inr ℝ ℝ H) + E t - (δ * tanh t) • ContinuousLinearMap.id ℝ H) ∧
        (∀ t, col' t = exp (δ * log (cosh t)) • fderiv ℝ (G t)
            (r₀ + (z s).1, p t + exp (-(δ * log (cosh t))) • (z s).2 t) (1, 0)) ∧
        ∀ f (y : ℝ × (ℝ →ᵇ H)), (IsWeakPath i A B' (fun t => f.1 t - y.1 • col' t) y.2 ∧
          Q y.2 + b * y.1 = f.2) ↔ y = R' f := by
  have hc0 : 0 ≤ 1 - δ := sub_nonneg.2 hδ1.le
  set κb : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (rowKernel (1 - δ))
    (continuous_iff_continuousAt.2 fun t => (hasDerivAt_rowKernel (1 - δ) t).continuousAt) 1
    fun t => by
      rw [Real.norm_of_nonneg (show 0 ≤ rowKernel (1 - δ) t from (exp_pos _).le)]
      exact rowKernel_le_one hc0 t
  have hκ : ∀ t, κb t = rowKernel (1 - δ) t := fun t => rfl
  have hφd : ∀ t, HasDerivAt (fun s => δ * log (cosh s)) (δ * tanh t) t := fun t =>
    (hasDerivAt_log_cosh t).const_mul δ
  have hφ0 : ∀ t, 0 ≤ δ * log (cosh t) := fun t =>
    mul_nonneg hδ0 (log_nonneg (Real.one_le_cosh t))
  have hd : Continuous fun t => δ * tanh t := by
    simp_rw [tanh_eq_sinh_div_cosh]
    exact continuous_const.mul (continuous_sinh.div continuous_cosh fun t => (cosh_pos t).ne')
  set pp : ℝ →ᵇ WithLp 2 (H × ℝ) := rowLeft.compLeftContinuousBounded ℝ p with hpp
  obtain ⟨hFc, hFfc, K, hK, hFK⟩ := rowField_regular hGd hGc hfc hGK r₀ L (‖pp‖ + 1)
  have hFd : ∀ t, Differentiable ℝ (rowField G r₀ L t) := fun t x =>
    (hasFDerivAt_rowField hGd t x).differentiableAt
  have hEp : Continuous fun t => rowTerm (E t) :=
    continuous_const.clm_comp (hE.clm_comp continuous_const)
  have hwp' : IsWeakPath (rowTest i) (rowOperator A) 0
      (fun t => rowLeft (g t) - rowField G r₀ L t (pp t)) pp := by
    refine isWeakPath_withRow_iff.2 ⟨?_, fun t => ?_⟩
    · simpa [hpp, rowField] using hwp
    · simpa [hpp, rowField] using hasDerivAt_const t (0 : ℝ)
  obtain ⟨Bp, Rp, hBp, hRp, hR01⟩ :=
    exists_rowBordered hGd hGL hκ hδ1 hB hcol hR
  obtain ⟨w, σ, C, hσ, hC, hcont, hinj, hw0, hnhds, hw⟩ := exists_weightedCurve pp hEp hφd hφ0 hd
    hwp' hK (ρ₀ := min ρ₀ (1 / 2)) (lt_min hρ₀ (by norm_num)) hFd hFc hFfc hFK le_rfl Bp hBp _ hRp
    (Sol := fun v => IsWeakPath (rowTest i) (rowOperator A) 0
      (fun t => rowLeft (g t) - rowField G r₀ L t (pp t + exp (-(δ * log (cosh t))) • v t) -
        rowTerm (E t) (exp (-(δ * log (cosh t))) • v t))
      fun t => pp t + exp (-(δ * log (cosh t))) • v t)
    (fun v => Iff.rfl) (fun v => Θ (rowParts v))
    (hΘ.comp rowParts.continuous.continuousOn fun v hv =>
      ⟨(norm_rowParts_le v).trans (hv.1.trans (min_le_left _ _)),
        (hSol _).2 ((isWeakPath_rowField_iff hGd hGL hκ v).1 hv.2).1⟩)
    k (by simpa using hk)
    (fun η hη => by
      obtain ⟨ρ, hρ, h⟩ := hread η hη
      refine ⟨ρ, hρ, fun v v' hv hv' hs hs' => ?_⟩
      have h' := h (rowParts v) (rowParts v') ((norm_rowParts_le v).trans hv)
        ((norm_rowParts_le v').trans hv')
        ((hSol _).2 ((isWeakPath_rowField_iff hGd hGL hκ v).1 hs).1)
        ((hSol _).2 ((isWeakPath_rowField_iff hGd hGL hκ v').1 hs').1)
      rw [rowBorder_apply, map_sub (rowParts (H := H)), Prod.fst_sub, Prod.snd_sub]
      refine h'.trans (mul_le_mul_of_nonneg_left ?_ hη.le)
      rw [← map_sub]
      exact norm_rowParts_le _)
    (by
      rw [map_zero]
      exact hiso.mono fun y hy v hv hs =>
        hy (rowParts v) ((norm_rowParts_le v).trans (hv.trans (min_le_left _ _)))
          ((hSol _).2 ((isWeakPath_rowField_iff hGd hGL hκ v).1 hs).1))
  have hderiv : ∀ s, |s| < σ →
      ∀ (B' : ℝ →ᵇ (WithLp 2 (H × ℝ) →L[ℝ] WithLp 2 (H × ℝ)))
      (R' : (ℝ →ᵇ WithLp 2 (H × ℝ)) × ℝ →L[ℝ] (ℝ →ᵇ WithLp 2 (H × ℝ))),
      (∀ t, B' t = fderiv ℝ (rowField G r₀ L t) (pp t + exp (-(δ * log (cosh t))) • w s t) +
        rowTerm (E t) - (δ * tanh t) • ContinuousLinearMap.id ℝ (WithLp 2 (H × ℝ))) →
      (∀ f (u : ℝ →ᵇ WithLp 2 (H × ℝ)), (IsWeakPath (rowTest i) (rowOperator A) B' f.1 u ∧
        ((Q.comp (ContinuousLinearMap.snd ℝ ℝ (ℝ →ᵇ H)) +
          b • ContinuousLinearMap.fst ℝ ℝ (ℝ →ᵇ H)).comp rowParts) u = f.2) ↔ u = R' f) →
      HasDerivAt (fun s => rowParts (w s)) (rowParts (R' (0, 1))) s := fun s hs B' R' hB' hR' => by
    obtain ⟨hn, -, hq, -, hlip⟩ := hw s hs.le
    refine rowParts.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_weightedCurve pp hEp hφd hφ0 hd hwp'
      hK hFd hFc hFK le_rfl ((hn.trans (min_le_right _ _)).trans_lt (by norm_num)) hB' hR'
      (C := C) ?_)
    filter_upwards [isOpen_Ioo.mem_nhds (show s ∈ Ioo (-σ) σ from abs_lt.1 hs)] with s' hs'
    have hs'' : |s'| ≤ σ := (abs_lt.2 hs').le
    obtain ⟨-, hsol', hq', -, -⟩ := hw s' hs''
    exact ⟨hsol', by rw [hq', hq], (hlip s' hs'').1⟩
  have hz0 : HasDerivAt (fun s => rowParts (w s)) (R (0, 1)) 0 := by
    rw [← hR01]
    exact hderiv 0 (by simpa using hσ) Bp Rp (fun t => by simp [hw0, hBp, hpp]) hRp
  refine ⟨fun s => rowParts (w s), σ, 2 * C, hσ, by positivity, hcont, hinj, by simp [hw0],
    fun ε hε => by simpa using hnhds ε hε, hz0, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨hn, hsol, hq, -, -⟩ := hw s hs
    refine ⟨(norm_rowParts_le _).trans (hn.trans (min_le_left _ _)),
      (hSol _).2 ((isWeakPath_rowField_iff hGd hGL hκ _).1 hsol).1, ?_⟩
    simpa [rowBorder_apply] using hq
  obtain ⟨-, hsol, -, ⟨B₁, R₁, hB₁, hR₁⟩, hlip⟩ := hw s hs.le
  have hInv := ((isWeakPath_rowField_iff hGd hGL hκ (w s)).1 hsol).2
  obtain ⟨B', col', R', hB', hcol', hR', hR'01⟩ := exists_partsBordered hGd hGL hκ (p := p)
    (rowParts (w s)) (x := fun t => pp t + exp (-(δ * log (cosh t))) • w s t)
    (fun t => by simp [hpp]) (fun t => by
      conv_lhs => rw [← hInv]
      simp [hpp, hκ]) hB₁ hR₁
  have hdz : HasDerivAt (fun s => rowParts (w s)) (R' (0, 1)) s :=
    hR'01 ▸ hderiv s hs B₁ R₁ hB₁ hR₁
  refine ⟨R' (0, 1), B', col', R', hdz, ?_, rfl, hB', hcol', hR'⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hd' := hdz.sub ((hasDerivAt_id s).smul_const (R (0, 1)))
  rw [one_smul] at hd'
  refine hd'.le_of_lip' (by positivity) ?_
  filter_upwards [isOpen_Ioo.mem_nhds (show s ∈ Ioo (-σ) σ from abs_lt.1 hs),
    ((show Continuous fun r : ℝ => C * |r - s| by fun_prop).tendsto' s 0
      (by simp)).eventually (eventually_le_nhds hε)] with s' hs' he
  have h1 := (hlip s' (abs_lt.2 hs').le).2
  have e1 : (rowParts (w s') - s' • R (0, 1)) - (rowParts (w s) - s • R (0, 1)) =
      rowParts (w s' - w s - (s' - s) • Rp (0, 1)) := by
    rw [map_sub, map_sub, map_smul, hR01]
    module
  show ‖(rowParts (w s') - s' • R (0, 1)) - (rowParts (w s) - s • R (0, 1))‖ ≤ _
  rw [e1, Real.norm_eq_abs]
  refine (norm_rowParts_le _).trans (h1.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)))
  have hs2 : |s'| ≤ |s| + |s' - s| := by
    simpa using abs_add_le s (s' - s)
  nlinarith [mul_le_mul_of_nonneg_left hs2 hC]

end FarTopology.InstantonClosed

end
