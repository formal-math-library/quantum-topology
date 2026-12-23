/-
The cubic integral over the half cube swept by a path.
-/
import Canon.Lemmas.Analysis.HalfCube
import Canon.Lemmas.Ptolemy.Hexagon.CubeIntegral
import Canon.Lemmas.Ptolemy.Hexagon.Family
import Canon.Lemmas.SingularHomology.SmallChainMap

/-!
# The sweep of a chain along a path

A path `g` sweeps a one-simplex `σ` to the square `(u, r) ↦ g u σ r` and a triangle `τ` to the
half cube `(u, s, t) ↦ g u τ (s, t)`. The boundary of the half cube consists of the two translates
of the triangle and the sweep of its boundary, and its cubic integral pairs the logarithmic
derivative of the path with that of the boundary of the triangle.

## Main definitions

* `Ptolemy.sweep`: the sweep along a path.
* `Ptolemy.pathDlog`: the integral of `dσ σ⁻¹` over one-chains.

## Main results

* `Ptolemy.sbdry_halfCubeChain_mul`: the boundary of the swept triangle.
* `Ptolemy.integral_density_sweep`: its cubic integral.
-/

noncomputable section

open MeasureTheory Matrix SingularSubdivision CubeTriangulation
open scoped ContDiff Matrix.Norms.L2Operator

namespace Ptolemy

lemma projIcc_mem_stdSimplex (r : ℝ) :
    ![1 - (Set.projIcc 0 1 zero_le_one r : ℝ), (Set.projIcc 0 1 zero_le_one r : ℝ)] ∈
      stdSimplex ℝ (Fin (1 + 1)) := by
  refine ⟨fun i => ?_, by simp⟩
  have h := (Set.projIcc (0 : ℝ) 1 zero_le_one r).2
  fin_cases i
  · exact sub_nonneg.2 h.2
  · exact h.1

/-- The point of the segment at the parameter, clamped to the unit interval. -/
def clamp : C(ℝ, Splx 1) :=
  ⟨fun r => ⟨_, projIcc_mem_stdSimplex r⟩, Continuous.subtype_mk (continuous_pi fun i => by
    fin_cases i
    · exact continuous_const.sub (continuous_subtype_val.comp continuous_projIcc)
    · exact continuous_subtype_val.comp continuous_projIcc) _⟩

lemma simplexMap_clamp (r : ℝ) :
    simplexMap 1 (clamp r) = ![(Set.projIcc 0 1 zero_le_one r : ℝ)] := by
  funext i
  fin_cases i
  simp [simplexMap_apply, vertex, Equiv.Perm.one_def, Fin.sum_univ_two, clamp]
  rfl

lemma simplexMap_clamp_of_mem {r : ℝ} (h : r ∈ Set.Icc (0 : ℝ) 1) :
    simplexMap 1 (clamp r) = ![r] := by
  rw [simplexMap_clamp, Set.projIcc_of_mem _ h]

lemma simplexMap_mem_Icc {k : ℕ} (π : Equiv.Perm (Fin k)) (t : Splx k) :
    simplexMap π t ∈ Set.Icc (0 : Fin k → ℝ) 1 := by
  refine ⟨fun j => ?_, fun j => ?_⟩ <;> rw [simplexMap_apply]
  · refine Finset.sum_nonneg fun i _ => mul_nonneg (t.2.1 i) ?_
    unfold vertex; split <;> norm_num
  · refine (Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (t.2.1 i) ?_).trans t.2.2.le
    unfold vertex; split <;> norm_num

section Sweep

variable {Y : Type*} [TopologicalSpace Y]

/-- The cube chain only depends on the values on the cube. -/
lemma cubeChain_congr {k : ℕ} {F G : C(Fin k → ℝ, Y)}
    (h : ∀ x ∈ Set.Icc (0 : Fin k → ℝ) 1, F x = G x) : cubeChain F = cubeChain G := by
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [show F.comp (simplexMap π) = G.comp (simplexMap π) from
    ContinuousMap.ext fun t => h _ (simplexMap_mem_Icc π t)]

variable [Monoid Y] [ContinuousMul Y]

/-- The sweep of a chain of one-simplices along a path. -/
def sweep (g : C(Fin 1 → ℝ, Y)) : SChain Y 1 →ₗ[ℤ] SChain Y 2 :=
  Finsupp.linearCombination ℤ fun σ : C(Splx 1, Y) =>
    cubeChain ⟨fun x : Fin 2 → ℝ => g ![x 0] * σ (clamp (x 1)), by fun_prop⟩

/-- The sweep of the segment of a map. -/
theorem sweep_cubeChain (g F : C(Fin 1 → ℝ, Y)) :
    sweep g (cubeChain F) = cubeChain ⟨fun x => g ![x 0] * F ![x 1], by fun_prop⟩ := by
  rw [cubeChain_one, sweep, Finsupp.linearCombination_single, one_smul]
  refine cubeChain_congr fun x hx => ?_
  show g ![x 0] * F (simplexMap 1 (clamp (x 1))) = _
  rw [simplexMap_clamp_of_mem ⟨hx.1 1, hx.2 1⟩]
  rfl

/-- **The boundary of a swept triangle.** -/
theorem sbdry_halfCubeChain_mul (g : C(Fin 1 → ℝ, Y)) (τ : C(Fin 2 → ℝ, Y)) :
    sbdry Y 2 (halfCubeChain ⟨fun x => g ![x 0] * τ ![x 1, x 2], by fun_prop⟩) =
      push ⟨fun b => g ![1] * b, continuous_const_mul _⟩ 2 (triangleChain τ) -
        push ⟨fun b => g ![0] * b, continuous_const_mul _⟩ 2 (triangleChain τ) -
          sweep g (sbdry Y 1 (triangleChain τ)) := by
  have hend : ∀ c : ℝ, push ⟨fun b => g ![c] * b, continuous_const_mul _⟩ 2 (triangleChain τ) =
      triangleChain ((⟨fun x => g ![x 0] * τ ![x 1, x 2], by fun_prop⟩ : C(Fin 3 → ℝ, Y)).comp
        (side 0 c)) := fun c => by
    rw [triangleChain, triangleChain, push_single, ← ContinuousMap.comp_assoc]
    congr 2
    refine ContinuousMap.ext fun y => ?_
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, side_apply_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [show (![y 0, y 1] : Fin 2 → ℝ) = y by ext i; fin_cases i <;> rfl]
  have h1 : ∀ (P : C(Fin 2 → ℝ, Fin 3 → ℝ)) (Q : C(Fin 1 → ℝ, Fin 2 → ℝ)),
      (∀ y, P y 0 = y 0) → (∀ y, ![P y 1, P y 2] = Q ![y 1]) →
      sweep g (cubeChain (τ.comp Q)) = cubeChain
        ((⟨fun x => g ![x 0] * τ ![x 1, x 2], by fun_prop⟩ : C(Fin 3 → ℝ, Y)).comp P) := by
    intro P Q h0 hQ
    rw [sweep_cubeChain]
    refine congrArg cubeChain (ContinuousMap.ext fun y => ?_)
    simp [h0 y, hQ y]
  rw [sbdry_halfCubeChain, hend 1, hend 0, sbdry_triangleChain, map_add, map_sub,
    h1 (side 1 1) (side 0 1), h1 prismDiagonal CubeTriangulation.diagonal, h1 (side 2 0) (side 1 0)]
  · abel
  all_goals intro y
  all_goals first
    | (simp [side_apply_three, prismDiagonal]; done)
    | (funext i
       fin_cases i <;> simp [side_apply_three, prismDiagonal, CubeTriangulation.diagonal] <;> rfl)

end Sweep

variable {n : ℕ}

/-- The integral of `dσ σ⁻¹` over the simplices of a one-chain of matrices. -/
def pathDlog : SChain (SpecialLinearGroup (Fin n) ℂ) 1 →ₗ[ℤ] Matrix (Fin n) (Fin n) ℂ :=
  Finsupp.linearCombination ℤ fun σ : C(Splx 1, SpecialLinearGroup (Fin n) ℂ) =>
    ∫ t in (0 : ℝ)..1, deriv (fun r => (σ (clamp r) : Matrix (Fin n) (Fin n) ℂ)) t *
      (σ (clamp t) : Matrix (Fin n) (Fin n) ℂ)⁻¹

namespace Family

variable {k : ℕ}

lemma inv_eq (F : Family n k) (x : Fin k → ℝ) : F.inv x = (F.val x)⁻¹ :=
  (Matrix.inv_eq_left_inv (F.isInversePair.inv_mul x)).symm

lemma hasDerivAt_vecCons (F : Family n 1) (t : ℝ) :
    HasDerivAt (fun r => F.val ![r]) (fderiv ℝ F.val ![t] ![1]) t := by
  have h : HasDerivAt (fun r : ℝ => (![r] : Fin 1 → ℝ)) ![1] t := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    exact hasDerivAt_id t
  exact (F.isInversePair.differentiableAt _).hasFDerivAt.comp_hasDerivAt t h

end Family

/-- The integral of `dF F⁻¹` over the segment of a family. -/
theorem pathDlog_cubeChain (F : Family n 1) :
    pathDlog (cubeChain F.toMap) =
      ∫ t in (0 : ℝ)..1, deriv (fun r => F.val ![r]) t * (F.val ![t])⁻¹ := by
  rw [cubeChain_one, pathDlog, Finsupp.linearCombination_single, one_smul,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have he : ∀ r ∈ Set.Ioo (0 : ℝ) 1, (F.toMap.comp (simplexMap 1)) (clamp r) = F.toMap ![r] :=
    fun r hr => congrArg F.toMap (simplexMap_clamp_of_mem (Set.Ioo_subset_Icc_self hr))
  have hd : deriv (fun r => ((F.toMap.comp (simplexMap 1)) (clamp r) :
      Matrix (Fin n) (Fin n) ℂ)) t = deriv (fun r => F.val ![r]) t :=
    Filter.EventuallyEq.deriv_eq <| Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht)
      fun r hr => congrArg Subtype.val (he r hr)
  show _ * _ = _
  rw [hd, he t ht]
  rfl

/-- **The cubic integral of a swept triangle**: for `G (u, s, t) = g u τ (s, t)` the integral of
the cubic density over `t ≤ s` is the trace of `∫ g⁻¹ dg` times the integral of `dτ τ⁻¹` over the
boundary of the triangle. -/
theorem integral_density_sweep (g : Family n 1) (τ : Family n 2) (G : Family n 3)
    (hG : ∀ x, G.val x = g.val ![x 0] * τ.val ![x 1, x 2]) :
    ∫ u in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s,
        Cubic.density (Gauge.traceCLM n) G.val G.inv (Cubic.coordVec 0) (Cubic.coordVec 1)
          (Cubic.coordVec 2) ![u, s, t] =
      Gauge.traceCLM n ((∫ u in (0 : ℝ)..1, (g.val ![u])⁻¹ * deriv (fun r => g.val ![r]) u) *
        pathDlog (sbdry _ 1 (triangleChain τ.toMap))) := by
  set T := Gauge.traceCLM n
  have hT : ∀ a b, T (a * b) = T (b * a) := fun a b => Matrix.trace_mul_comm a b
  -- the two factors
  set p₀ : (Fin 3 → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
    ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj 0
  set p₁ : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi ![ContinuousLinearMap.proj 1, ContinuousLinearMap.proj 2]
  have hp₀ : ∀ x, p₀ x = ![x 0] := fun x => by funext i; fin_cases i; rfl
  have hp₁ : ∀ x, p₁ x = ![x 1, x 2] := fun x => by funext i; fin_cases i <;> rfl
  set gA := g.comp ⟨p₀, p₀.continuous⟩ p₀.contDiff
  set gC := τ.comp ⟨p₁, p₁.continuous⟩ p₁.contDiff
  have hGval : G.val = fun x => gA.val x * gC.val x := funext fun x => by
    show G.val x = g.val (p₀ x) * τ.val (p₁ x)
    rw [hG, hp₀, hp₁]
  have hGinv : G.inv = fun x => gC.inv x * gA.inv x := funext fun x => by
    have h := (gA.isInversePair.mul gC.isInversePair).mul_inv x
    have h' : gA.val x * gC.val x = G.val x := (congrFun hGval x).symm
    rw [h'] at h
    exact left_inv_eq_right_inv (G.isInversePair.inv_mul x) h
  set a : ℝ → Matrix (Fin n) (Fin n) ℂ := fun u => g.inv ![u] * fderiv ℝ g.val ![u] ![1]
  set b : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ := Cubic.rightD τ.val τ.inv ![1, 0]
  set c : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ := Cubic.rightD τ.val τ.inv ![0, 1]
  have hA : ∀ x v, Cubic.leftD gA.val gA.inv v x =
      g.inv ![x 0] * fderiv ℝ g.val ![x 0] (p₀ v) := fun x v => by
    show g.inv (p₀ x) * fderiv ℝ (g.val ∘ p₀) x v = _
    rw [fderiv_comp x (g.isInversePair.differentiableAt _) p₀.differentiableAt, p₀.fderiv,
      ContinuousLinearMap.comp_apply, hp₀ x]
  have hC : ∀ x v, Cubic.rightD gC.val gC.inv v x =
      Cubic.rightD τ.val τ.inv (p₁ v) ![x 1, x 2] := fun x v => by
    show fderiv ℝ (τ.val ∘ p₁) x v * τ.inv (p₁ x) = _
    rw [fderiv_comp x (τ.isInversePair.differentiableAt _) p₁.differentiableAt, p₁.fderiv,
      ContinuousLinearMap.comp_apply, hp₁ x, Cubic.rightD]
  have hA0 : Cubic.leftD gA.val gA.inv (Cubic.coordVec 0) = fun x => a (x 0) :=
    funext fun x => by
      rw [hA, hp₀]
      simp [a, Cubic.coordVec]
  have hA12 : ∀ i : Fin 3, i ≠ 0 → ∀ x, Cubic.leftD gA.val gA.inv (Cubic.coordVec i) x = 0 :=
    fun i hi x => by
      rw [hA, show p₀ (Cubic.coordVec i) = 0 by
        funext j; fin_cases j; simp [p₀, Cubic.coordVec, hi.symm], map_zero, mul_zero]
  have hC0 : ∀ x, Cubic.rightD gC.val gC.inv (Cubic.coordVec 0) x = 0 := fun x => by
    rw [hC, show p₁ (Cubic.coordVec 0) = 0 by
      funext j; fin_cases j <;> simp [p₁, Cubic.coordVec], Cubic.rightD, map_zero, zero_mul]
  have hC1 : ∀ x, Cubic.rightD gC.val gC.inv (Cubic.coordVec 1) x = b ![x 1, x 2] := fun x => by
    rw [hC, hp₁]
    simp [b, Cubic.coordVec]
  have hC2 : ∀ x, Cubic.rightD gC.val gC.inv (Cubic.coordVec 2) x = c ![x 1, x 2] := fun x => by
    rw [hC, hp₁]
    simp [c, Cubic.coordVec]
  have ht : ∀ x, fderiv ℝ gA.val x (Cubic.coordVec 2) = 0 := fun x => by
    have h := congrArg (gA.val x * ·) (hA12 2 (by decide) x)
    simpa [Cubic.leftD, ← mul_assoc, gA.isInversePair.mul_inv] using h
  -- smoothness
  have hR : ∀ v, ContDiff ℝ 1 (Cubic.rightD τ.val τ.inv v) := fun v =>
    ((τ.isInversePair.contDiff.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).mul
      (τ.isInversePair.contDiff_inv.of_le (by norm_num))
  have ha : Continuous a :=
    (g.contDiff_inv.continuous.comp (by fun_prop)).mul
      (((g.contDiff.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const)
  have hvec : ContDiff ℝ 1 fun z : ℝ × ℝ => (![z.1, z.2] : Fin 2 → ℝ) :=
    contDiff_pi.2 fun i => by
      fin_cases i
      exacts [contDiff_fst, contDiff_snd]
  set L : ℝ → Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ := fun u =>
    T.comp (ContinuousLinearMap.mul ℝ _ (a u))
  have hP : ∀ u, ContDiff ℝ 1 (Function.uncurry fun s t => L u (b ![s, t])) := fun u =>
    (L u).contDiff.comp ((hR _).comp hvec)
  have hQ : ∀ u, ContDiff ℝ 1 (Function.uncurry fun s t => L u (c ![s, t])) := fun u =>
    (L u).contDiff.comp ((hR _).comp hvec)
  -- the density is a divergence in the two parameters of the triangle
  have hside : ∀ x, DifferentiableAt ℝ (fun y : Fin 3 → ℝ => T (Cubic.rightD gC.val gC.inv
      (Cubic.coordVec 2) y * Cubic.leftD gA.val gA.inv (Cubic.coordVec 0) y)) x := fun x =>
    T.differentiableAt.comp x ((gC.isInversePair.differentiableAt_rightD _ x).mul
      (gA.isInversePair.differentiableAt_leftD _ x))
  have hend : ∀ x, DifferentiableAt ℝ (fun y : Fin 3 → ℝ => T (Cubic.leftD gA.val gA.inv
      (Cubic.coordVec 0) y * Cubic.rightD gC.val gC.inv (Cubic.coordVec 1) y)) x := fun x =>
    T.differentiableAt.comp x ((gA.isInversePair.differentiableAt_leftD _ x).mul
      (gC.isInversePair.differentiableAt_rightD _ x))
  have hdens : ∀ u s t : ℝ, Cubic.density T G.val G.inv (Cubic.coordVec 0) (Cubic.coordVec 1)
      (Cubic.coordVec 2) ![u, s, t] =
        deriv (fun r => L u (c ![r, t])) s - deriv (fun r => L u (b ![s, r])) t := by
    intro u s t
    rw [hGval, hGinv, Cubic.density_mul T gA.isInversePair gC.isInversePair hT _ _ _ ht,
      Cubic.fderiv_apply_coordVec (hside _), Cubic.fderiv_apply_coordVec (hend _)]
    simp only [hA12 1 (by decide), hC0, hC1, hC2, hA0, mul_zero, zero_mul, sub_self, map_zero,
      fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, sub_zero, add_zero]
    have e1 : ∀ r : ℝ, Function.update (![u, s, t] : Fin 3 → ℝ) 1 r = ![u, r, t] := fun r => by
      funext l; fin_cases l <;> simp
    have e2 : ∀ r : ℝ, Function.update (![u, s, t] : Fin 3 → ℝ) 2 r = ![u, s, r] := fun r => by
      funext l; fin_cases l <;> simp
    simp only [e1, e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    congr 2
    funext r
    exact hT _ _
  -- the path integrals over the boundary of the triangle
  have hlog : ∀ (P : C(Fin 1 → ℝ, Fin 2 → ℝ)) (hPd : ContDiff ℝ ∞ P) (v : Fin 2 → ℝ),
      (∀ t, HasDerivAt (fun r => P ![r]) v t) →
      pathDlog (cubeChain (τ.toMap.comp P)) =
        ∫ t in (0 : ℝ)..1, Cubic.rightD τ.val τ.inv v (P ![t]) := by
    intro P hPd v hv
    refine (pathDlog_cubeChain (τ.comp P hPd)).trans ?_
    refine intervalIntegral.integral_congr fun t _ => ?_
    show deriv (fun r => τ.val (P ![r])) t * (τ.val (P ![t]))⁻¹ = _
    rw [← Family.inv_eq, Cubic.rightD]
    exact congrArg (· * _)
      ((τ.isInversePair.differentiableAt _).hasFDerivAt.comp_hasDerivAt t (hv t)).deriv
  have hd0 : ∀ t : ℝ, HasDerivAt (fun r : ℝ => side (m := 1) 0 1 ![r]) ![0, 1] t := fun t =>
    hasDerivAt_pi.2 fun i => by
      fin_cases i
      exacts [hasDerivAt_const t 1, hasDerivAt_id t]
  have hd1 : ∀ t : ℝ, HasDerivAt (fun r : ℝ => CubeTriangulation.diagonal ![r]) ![1, 1] t :=
    fun t =>
    hasDerivAt_pi.2 fun i => by
      fin_cases i <;> exact hasDerivAt_id t
  have hd2 : ∀ t : ℝ, HasDerivAt (fun r : ℝ => side (m := 1) 1 0 ![r]) ![1, 0] t := fun t =>
    hasDerivAt_pi.2 fun i => by
      fin_cases i
      exacts [hasDerivAt_id t, hasDerivAt_const t 0]
  have hs0 : ∀ r : ℝ, side (m := 1) 0 1 ![r] = ![1, r] := fun r => by
    funext i; fin_cases i <;> rfl
  have hs2 : ∀ r : ℝ, side (m := 1) 1 0 ![r] = ![r, 0] := fun r => by
    funext i; fin_cases i <;> rfl
  have hdiag : ∀ y, Cubic.rightD τ.val τ.inv ![1, 1] y = b y + c y := fun y => by
    simp only [b, c, Cubic.rightD]
    rw [← add_mul, ← map_add, show (![1, 0] : Fin 2 → ℝ) + ![0, 1] = ![1, 1] by simp]
  have hC01 : pathDlog (sbdry _ 1 (triangleChain τ.toMap)) =
      (∫ t in (0 : ℝ)..1, c ![1, t]) - (∫ x in (0 : ℝ)..1, (b ![x, x] + c ![x, x])) +
        ∫ s in (0 : ℝ)..1, b ![s, 0] := by
    rw [sbdry_triangleChain, map_add, map_sub,
      hlog (side 0 1) (contDiff_pi.2 fun i => by
        fin_cases i
        exacts [contDiff_const, contDiff_apply ℝ ℝ 0]) _ hd0,
      hlog CubeTriangulation.diagonal (contDiff_pi.2 fun i => by
        fin_cases i <;> exact contDiff_apply ℝ ℝ 0) _ hd1,
      hlog (side 1 0) (contDiff_pi.2 fun i => by
        fin_cases i
        exacts [contDiff_apply ℝ ℝ 0, contDiff_const]) _ hd2]
    simp only [hs0, hs2, hdiag]
    rfl
  -- integrate
  have hcont : ∀ {f : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ}, Continuous f →
      ∀ {φ ψ : ℝ → ℝ}, Continuous φ → Continuous ψ →
        IntervalIntegrable (fun r => f ![φ r, ψ r]) volume 0 1 := fun hf φ ψ hφ hψ =>
    (hf.comp (hvec.continuous.comp (hφ.prodMk hψ))).intervalIntegrable _ _
  have hinner : ∀ u : ℝ, (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s, Cubic.density T G.val G.inv
      (Cubic.coordVec 0) (Cubic.coordVec 1) (Cubic.coordVec 2) ![u, s, t]) =
        T (a u * pathDlog (sbdry _ 1 (triangleChain τ.toMap))) := fun u => by
    simp only [hdens]
    rw [integral_triangle_deriv_sub (hP u) (hQ u), hC01]
    have i1 := (L u).intervalIntegral_comp_comm
      (hcont (hR _).continuous continuous_const continuous_id : IntervalIntegrable
        (fun t => c ![1, t]) volume 0 1)
    have i2 := (L u).intervalIntegral_comp_comm
      ((hcont (hR _).continuous continuous_id continuous_id : IntervalIntegrable
        (fun x => b ![x, x]) volume 0 1).add (hcont (hR _).continuous continuous_id continuous_id :
          IntervalIntegrable (fun x => c ![x, x]) volume 0 1))
    have i3 := (L u).intervalIntegral_comp_comm
      (hcont (hR _).continuous continuous_id continuous_const : IntervalIntegrable
        (fun s => b ![s, 0]) volume 0 1)
    simp only [map_add] at i2
    rw [i1, i2, i3, ← map_add, ← map_sub]
    show T (a u * _) = T (a u * _)
    congr 2
    abel
  simp only [hinner]
  have hfinal := (T.comp ((ContinuousLinearMap.mul ℝ _).flip
    (pathDlog (sbdry _ 1 (triangleChain τ.toMap))))).intervalIntegral_comp_comm
      (ha.intervalIntegrable (μ := volume) 0 1)
  refine hfinal.trans ?_
  show T ((∫ u in (0 : ℝ)..1, a u) * _) = _
  congr 2
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [(g.hasDerivAt_vecCons u).deriv, ← Family.inv_eq]

end Ptolemy
