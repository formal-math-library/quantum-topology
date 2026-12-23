/-
The equations in a window at a Nahm pole as a quadratic system on blocks.
-/
import Canon.Lemmas.Gauge.NahmPole.LocalModel.Pole
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.Window

/-!
# The equations of a window on blocks

Off the row of the gauge condition the equations are quadratic, so there they are the linearisation
at half the fields applied to the fields.  Hence the blocks `U` of the fields less the pole solve
`∂_y U + y⁻¹ A U + ∑ σ_j ∂_j U + L U + Q (U, U) + y⁻¹ L w₀ = 0` off that row, with the pole `A`, the
symbols `σ_j` and a linear term `L` smooth up to `y = 0`, a constant bilinear `Q` and the blocks
`w₀` of `∑ t_a e^a`.  Under the constraint `∑ [t_a, Φ_a] = 0` the value `A U` has no entry in the
row left out.

## Main definitions

* `KapustinWitten.StatementNotions.IsPoleModel`: coordinates on the Lie algebra with the operators
  of the triple.
* `KapustinWitten.StatementNotions.gaugeFree`: the projection killing the row of the gauge
  condition.
* `KapustinWitten.StatementNotions.quadraticMap`, `KapustinWitten.StatementNotions.windowLinear`: the
  bilinear and the linear term.
* `KapustinWitten.StatementNotions.windowBlocks`: the blocks of the fields less the pole.

## Main results

* `KapustinWitten.StatementNotions.IsPoleWindow.blockEquation`: the system.
* `KapustinWitten.StatementNotions.IsFixedWindow.gaugeFree_poleMap`: the effect of the constraint.
-/

open Set Filter Topology NahmPole
open scoped ContDiff Matrix RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten.StatementNotions

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Coordinates `inc`, `proj` on the span of the Lie algebra with the commutators `cl` with a
triple, skew for the inner product and with Casimir at least two. -/
structure IsPoleModel (G : Submonoid 𝔸) (t : Fin 3 → 𝔸) (inc : V →ₗ[ℝ] 𝔸) (proj : 𝔸 →ₗ[ℝ] V)
    (cl : Fin 3 → V →ₗ[ℝ] V) : Prop where
  proj_inc : ∀ X, proj (inc X) = X
  range_inc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G)
  commutator : ∀ X ∈ LinearMap.range inc, ∀ Y ∈ LinearMap.range inc,
    X * Y - Y * X ∈ LinearMap.range inc
  mem : ∀ a, t a ∈ LinearMap.range inc
  relations : t 0 * t 1 - t 1 * t 0 = t 2 ∧ t 1 * t 2 - t 2 * t 1 = t 0 ∧
    t 2 * t 0 - t 0 * t 2 = t 1
  inc_cl : ∀ a X, inc (cl a X) = t a * inc X - inc X * t a
  skew : ∀ a p q, ⟪cl a p, q⟫ = -⟪p, cl a q⟫
  isTriple : IsTriple cl
  casimir_le : ∀ p, 2 * ⟪p, p⟫ ≤ ⟪p, casimir cl p⟫

open scoped Matrix.Norms.Frobenius in
/-- A principal triple in the Lie algebra of a compact simple group has such coordinates, for the
inner product of the Frobenius norm. -/
theorem exists_isPoleModel {n : Type*} [Fintype n] [DecidableEq n]
    {G : Submonoid (Matrix n n ℂ)} (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    {t : Fin 3 → Matrix n n ℂ} (ht : Gauge.IsPrincipalTriple G t) :
    let _ := Gauge.frobeniusInner n
    let L := Submodule.span ℝ (Gauge.lieAlgebra G)
    ∃ (proj : Matrix n n ℂ →ₗ[ℝ] L) (cl : Fin 3 → L →ₗ[ℝ] L),
      IsPoleModel G t L.subtype proj cl := by
  let _ := Gauge.frobeniusInner n
  obtain ⟨hbr, proj, cl, hproj, hcl, hskew, hb, hC⟩ := exists_poleModel hG ht
  refine ⟨proj, cl, ⟨hproj, Submodule.range_subtype _, ?_, fun a => ?_, ht.2.1, hcl, hskew, hb, hC⟩⟩
  · rw [Submodule.range_subtype]
    exact hbr
  · rw [Submodule.range_subtype]
    exact Submodule.subset_span (ht.1 a)

/-- The blocks of `∑ t_a e^a`. -/
def poleBlock (proj : 𝔸 →ₗ[ℝ] V) (t : Fin 3 → 𝔸) : Blocks V :=
  reblock proj (0, ![t 0, t 1, t 2, 0])

/-- The blocks of the fields less the pole, in the coframe of a window. -/
def windowBlocks (t : Fin 3 → 𝔸) (e : Coord → Matrix (Fin 4) (Fin 4) ℝ) (proj : 𝔸 →ₗ[ℝ] V)
    (A Φ : Coord → Fin 4 → 𝔸) (z : Coord) : Blocks V :=
  fieldInv ((e z)⁻¹)ᵀ LinearMap.id proj (A z, fun μ => Φ z μ - poleForm t e z μ)

/-- The derivative along the `μ`-th coordinate of the transposed coframe. -/
def coframeRate (e : Coord → Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4) (z : Coord) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b => fderiv ℝ (fun w => e w b a) z (Pi.single μ 1)

/-- The coefficients of the divergence of the metric of a coframe, in the coframe. -/
def windowCoeff (Ω : Set Coord) (e : Coord → Matrix (Fin 4) (Fin 4) ℝ) (z : Coord) (l : Fin 4) :
    ℝ :=
  ∑ ν, divCoeff (fun w => (e w)ᵀ * e w) Ω z ν * (e z)ᵀ ν l

theorem formChange_id (J : Matrix (Fin 4) (Fin 4) ℝ) (p : Fin 4 → 𝔸) :
    formChange J LinearMap.id p = pullOne J p := rfl

/-- The blocks of a pair with values in the image give the pair back. -/
theorem unblock_reblock {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V} (hproj : ∀ X, proj (inc X) = X)
    {p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)}
    (hp : ∀ ν, p.1 ν ∈ LinearMap.range inc ∧ p.2 ν ∈ LinearMap.range inc) :
    unblock inc (reblock proj p) = p := by
  have hfix : ∀ X ∈ LinearMap.range inc, inc (proj X) = X := by
    rintro _ ⟨X, rfl⟩
    rw [hproj]
  show mapPair inc (blocks (blockEquiv V ((blockEquiv V).symm _)).1
    (blockEquiv V ((blockEquiv V).symm _)).2) = _
  rw [LinearEquiv.apply_symm_apply, blocks_blocks]
  exact Prod.ext (funext fun a => hfix _ (hp a).1) (funext fun a => hfix _ (hp a).2)

/-- The equations are, off the row of the gauge condition, the linearisation at half the fields
applied to the fields. -/
theorem jetEquations_eq_linearization_half (g : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → ℝ)
    (A Φ : OneJet 𝔸) :
    jetEquations g c A Φ =
      ((jetLinearization g c ((2⁻¹ : ℝ) • A.1) ((2⁻¹ : ℝ) • Φ.1) (A, Φ)).1,
        (jetLinearization g c ((2⁻¹ : ℝ) • A.1) ((2⁻¹ : ℝ) • Φ.1) (A, Φ)).2.1) := by
  refine Prod.ext (funext₂ fun μ ν => ?_) ?_
  · simp only [jetEquations, jetLinearization, Pi.smul_apply, smul_mul_assoc, mul_smul_comm]
    refine congrArg₂ (fun (x : 𝔸) (w : Fin 4 → Fin 4 → 𝔸) => x + starTwo g w μ ν) ?_
      (funext₂ fun κ l => ?_) <;> module
  · have e : ∀ μ ν, g⁻¹ μ ν • (Φ.2 μ ν + (A.1 μ * Φ.1 ν - Φ.1 ν * A.1 μ)) =
        g⁻¹ μ ν • (Φ.2 μ ν + ((2⁻¹ : ℝ) • (A.1 μ * Φ.1 ν) - (2⁻¹ : ℝ) • (Φ.1 ν * A.1 μ))) +
          g⁻¹ μ ν • ((2⁻¹ : ℝ) • (A.1 μ * Φ.1 ν) - (2⁻¹ : ℝ) • (Φ.1 ν * A.1 μ)) := fun μ ν => by
      module
    simp only [jetEquations, jetLinearization, divergence, Pi.smul_apply, smul_mul_assoc,
      mul_smul_comm, e, Finset.sum_add_distrib, ← add_assoc]

variable [FiniteDimensional ℝ V]

/-- The projection of the blocks killing the row of the gauge condition. -/
def gaugeFree : Blocks V →L[ℝ] Blocks V :=
  LinearMap.toContinuousLinearMap ((blockEquiv V).symm.toLinearMap ∘ₗ
    LinearMap.prodMap LinearMap.id (LinearMap.pi
      ![LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => V) 0, LinearMap.proj 1,
        LinearMap.proj 2, 0]) ∘ₗ
    (blockEquiv V).toLinearMap)

theorem blockEquiv_gaugeFree (x : Blocks V) :
    blockEquiv V (gaugeFree x) = ((blockEquiv V x).1,
      ![(blockEquiv V x).2 0, (blockEquiv V x).2 1, (blockEquiv V x).2 2, 0]) := by
  show blockEquiv V ((blockEquiv V).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i <;> rfl

/-- The projection is symmetric. -/
theorem inner_gaugeFree (x y : Blocks V) : ⟪gaugeFree x, y⟫ = ⟪x, gaugeFree y⟫ := by
  simp [inner_eq_modelInner, blockEquiv_gaugeFree, modelInner, blockInner, Fin.sum_univ_four]

/-- The projection fixes the blocks without entry in that row. -/
theorem gaugeFree_eq_self {x : Blocks V} (hx : (blockEquiv V x).2 3 = 0) : gaugeFree x = x := by
  refine (blockEquiv V).injective ?_
  rw [blockEquiv_gaugeFree]
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i <;> simp [hx]

/-- Off the row of the gauge condition the blocks of a value see only the equations. -/
theorem gaugeFree_valueInv_congr (K : Matrix (Fin 4) (Fin 4) ℝ) (σ : 𝔸 →ₗ[ℝ] 𝔸)
    (proj : 𝔸 →ₗ[ℝ] V) {v w : Target 𝔸} (h1 : v.1 = w.1) (h2 : v.2.1 = w.2.1) :
    gaugeFree (valueInv K σ proj v) = gaugeFree (valueInv K σ proj w) := by
  refine (blockEquiv V).injective ?_
  simp only [valueInv, LinearMap.comp_apply, LinearEquiv.coe_coe, blockEquiv_gaugeFree,
    LinearEquiv.apply_symm_apply]
  simp [valueBlock, valueChange, mapPair, pullTarget, conjTarget, h1, h2]

/-- The bilinear term. -/
def quadraticMap (inc : V →ₗ[ℝ] 𝔸) (proj : 𝔸 →ₗ[ℝ] V) :
    Blocks V →L[ℝ] Blocks V →L[ℝ] Blocks V :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (Blocks V →ₗ[ℝ] Blocks V) ≃ₗ[ℝ] _).toLinearMap ∘ₗ
      ((2⁻¹ : ℝ) • (remainderMap inc proj ∘ₗ LinearMap.inr ℝ (Fin 4 → ℝ) _ ∘ₗ unblock inc)))

theorem quadraticMap_apply (inc : V →ₗ[ℝ] 𝔸) (proj : 𝔸 →ₗ[ℝ] V) (x y : Blocks V) :
    quadraticMap inc proj x y = (2⁻¹ : ℝ) • remainderMap inc proj (0, unblock inc x) y := rfl

/-- The bilinear term is symmetric off the row of the gauge condition. -/
theorem gaugeFree_quadraticMap_comm (inc : V →ₗ[ℝ] 𝔸) (proj : 𝔸 →ₗ[ℝ] V) (x y : Blocks V) :
    gaugeFree (quadraticMap inc proj x y) = gaugeFree (quadraticMap inc proj y x) := by
  have e : ∀ x y, remainderMap inc proj (0, unblock inc x) y =
      valueInv 1 LinearMap.id proj (zeroOrderMap 1 (0, unblock inc x) (unblock inc y)) :=
    fun x y => by
      simp [remainderMap, valueInv, valueChange_one]
  simp only [quadraticMap_apply, e, map_smul]
  congr 1
  refine gaugeFree_valueInv_congr _ _ _ (funext₂ fun μ ν => ?_) ?_
  · simp only [zeroOrderMap_apply, jetLinearization, Pi.zero_apply, sub_zero, zero_add]
    refine congrArg₂ (fun (z : 𝔸) (w : Fin 4 → Fin 4 → 𝔸) => z + starTwo 1 w μ ν) ?_
      (funext₂ fun κ l => ?_) <;> abel
  · simp only [zeroOrderMap_apply, jetLinearization, divergence, Pi.zero_apply, zero_smul,
      Finset.sum_const_zero, zero_add]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← smul_add, ← smul_add, add_comm]

/-- The linear term of the system. -/
def windowLinear (Ω : Set Coord) (e : Coord → Matrix (Fin 4) (Fin 4) ℝ) (inc : V →ₗ[ℝ] 𝔸)
    (proj : 𝔸 →ₗ[ℝ] V) (z : Coord) : Blocks V →L[ℝ] Blocks V :=
  LinearMap.toContinuousLinearMap (remainderMap inc proj (windowCoeff Ω e z, 0, 0) +
    valueInv ((e z)⁻¹)ᵀ LinearMap.id proj ∘ₗ linearizationMap ((e z)ᵀ * e z) 0 0 0 ∘ₗ derivJet ∘ₗ
      LinearMap.pi fun μ => fieldMap (coframeRate e μ z) LinearMap.id inc)

variable {G : Submonoid 𝔸} {t : Fin 3 → 𝔸} {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V}
  {cl : Fin 3 → V →ₗ[ℝ] V}

/-- The pole is the bilinear term at the blocks of `∑ t_a e^a`. -/
theorem IsPoleModel.remainderMap_pole (hm : IsPoleModel G t inc proj cl) (x : Blocks V) :
    remainderMap inc proj (0, 0, ![t 0, t 1, t 2, 0]) x = poleMap cl x := by
  have hmod := valueBlock_linearization_pole inc hm.inc_cl 1
    (blocks (blockEquiv V x).1 (blockEquiv V x).2).1
    (blocks (blockEquiv V x).1 (blockEquiv V x).2).2 0 0
  have hm0 := modelSystem_eq_sum_symbolMap cl 1 0 x 0
  simp only [Matrix.zero_apply, zero_smul, Finset.sum_const_zero, Pi.zero_apply, map_zero,
    add_zero, one_smul] at hm0
  have hb0 : (fun μ => blocks ((0 : Fin 4 → Fin 4 → V) μ) ((0 : Fin 4 → Fin 4 → V) μ)) =
      fun _ => 0 := by
    funext μ
    refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;> rfl
  rw [blocks_blocks, hb0, hm0, one_smul] at hmod
  refine (blockEquiv V).injective ?_
  show blockEquiv V ((blockEquiv V).symm (mapPair proj (valueBlock
    (zeroOrderMap 1 (0, 0, ![t 0, t 1, t 2, 0]) (unblock inc x))))) = _
  rw [LinearEquiv.apply_symm_apply, zeroOrderMap_apply,
    show (0 : Fin 4 → Fin 4 → 𝔸) = fun μ ν => inc ((0 : Fin 4 → Fin 4 → V) μ ν) by
      funext μ ν; simp,
    show (unblock inc x).1 = inc ∘ (blocks (blockEquiv V x).1 (blockEquiv V x).2).1 from rfl,
    show (unblock inc x).2 = inc ∘ (blocks (blockEquiv V x).1 (blockEquiv V x).2).2 from rfl, hmod]
  refine Prod.ext ?_ ?_ <;> funext i <;> simp [mapPair, hm.proj_inc]

omit [FiniteDimensional ℝ V] in
/-- The blocks of `∑ t_a e^a` give it back. -/
theorem IsPoleModel.unblock_poleBlock (hm : IsPoleModel G t inc proj cl) :
    unblock inc (poleBlock proj t) = (0, ![t 0, t 1, t 2, 0]) :=
  unblock_reblock hm.proj_inc fun ν => ⟨zero_mem _, by fin_cases ν <;> simp [hm.mem]⟩

/-- The pole doubles the blocks of `∑ t_a e^a`. -/
theorem IsPoleModel.poleMap_poleBlock (hm : IsPoleModel G t inc proj cl) :
    poleMap cl (poleBlock proj t) = (2 : ℝ) • poleBlock proj t := by
  have hcl : ∀ a b, cl a (proj (t b)) = proj (t a * t b - t b * t a) := fun a b => by
    obtain ⟨X, hX⟩ := hm.mem b
    rw [← hX, hm.proj_inc, ← hm.inc_cl, hm.proj_inc]
  obtain ⟨h2, h0, h1⟩ := hm.relations
  have e := fun a b : Fin 3 => (neg_sub (t a * t b) (t b * t a)).symm
  refine (blockEquiv V).injective ?_
  rw [map_smul, blockEquiv_poleMap]
  show modelPole cl (blockEquiv V ((blockEquiv V).symm _)) =
    (2 : ℝ) • blockEquiv V ((blockEquiv V).symm _)
  rw [LinearEquiv.apply_symm_apply]
  refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;>
    simp [modelPole, blockPole, blocks, hcl, two_smul, h0, h1, h2, e 1 2, e 2 0, e 0 1]

/-- Off the row of the gauge condition the bilinear term at the blocks of `∑ t_a e^a` is half the
pole. -/
theorem IsPoleModel.quadraticMap_poleBlock (hm : IsPoleModel G t inc proj cl) (x : Blocks V) :
    quadraticMap inc proj (poleBlock proj t) x = (2⁻¹ : ℝ) • poleMap cl x := by
  rw [quadraticMap_apply, hm.unblock_poleBlock, hm.remainderMap_pole]

section Window

variable {ε : ℝ} {Ω : Set Coord} {e : Coord → Matrix (Fin 4) (Fin 4) ℝ}
  {A Φ : Coord → Fin 4 → 𝔸}

omit [FiniteDimensional ℝ V] in
/-- The rows and the column of the normal direction of the inverse coframe. -/
theorem IsPoleWindow.inverse_coframe (h : IsPoleWindow G t ε Ω e A Φ) {z : Coord} (hz : z ∈ Ω) :
    (e z)⁻¹ 3 = Pi.single 3 1 ∧ ∀ j : Fin 3, (e z)⁻¹ j.castSucc 3 = 0 := by
  have hu : IsUnit (e z).det := isUnit_iff_ne_zero.2 (h.det_pos z hz).ne'
  obtain ⟨h33, hoff⟩ := h.product z hz
  refine ⟨funext fun b => ?_, fun j => ?_⟩
  · have := congrFun (congrFun (Matrix.mul_nonsing_inv (e z) hu) 3) b
    simpa [Matrix.mul_apply, Fin.sum_univ_castSucc (n := 3), Matrix.one_apply,
      show (Fin.last 3 : Fin 4) = 3 from rfl, h33, hoff, Pi.single_apply,
      @eq_comm _ (3 : Fin 4)] using this
  · have := congrFun (congrFun (Matrix.nonsing_inv_mul (e z) hu) j.castSucc) 3
    simpa [Matrix.mul_apply, Fin.sum_univ_castSucc (n := 3), Matrix.one_apply,
      show (Fin.last 3 : Fin 4) = 3 from rfl, h33, hoff,
      show j.castSucc ≠ (3 : Fin 4) from (Fin.castSucc_lt_last j).ne] using this

omit [FiniteDimensional ℝ V] in
/-- The coefficients of the divergence in a window are smooth up to the boundary. -/
theorem IsPoleWindow.contDiffOn_windowCoeff (h : IsPoleWindow G t ε Ω e A Φ) :
    ContDiffOn ℝ ∞ (windowCoeff Ω e) Ω := by
  have hg : ∀ a b, ContDiffOn ℝ ∞ (fun w => ((e w)ᵀ * e w) a b) Ω := fun a b => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiffOn.sum fun c _ => (h.coframe c a).mul (h.coframe c b)
  have hd : ∀ w ∈ Ω, 0 < ((e w)ᵀ * e w).det := fun w hw => by
    rw [Matrix.det_mul, Matrix.det_transpose]
    exact mul_pos (h.det_pos w hw) (h.det_pos w hw)
  have hs : ContDiffOn ℝ ∞ (fun w => Real.sqrt ((e w)ᵀ * e w).det) Ω :=
    (contDiffOn_det hg).sqrt fun w hw => (hd w hw).ne'
  refine contDiffOn_pi.2 fun l => ContDiffOn.sum fun ν _ => ContDiffOn.mul ?_ (h.coframe l ν)
  refine (hs.inv fun w hw => (Real.sqrt_pos.2 (hd w hw)).ne').mul (ContDiffOn.sum fun μ _ => ?_)
  exact ((hs.mul (contDiffOn_inv_apply hg (fun w hw => (hd w hw).ne') μ ν)).fderivWithin
    h.isOpen.uniqueDiffOn le_rfl).clm_apply contDiffOn_const

/-- The symbols of a window are smooth up to the boundary. -/
theorem IsPoleWindow.contDiffOn_frameSymbol (h : IsPoleWindow G t ε Ω e A Φ) (μ : Fin 4) :
    ContDiffOn ℝ ∞ (frameSymbol (V := V) e μ) Ω :=
  contDiffOn_symbolMap (contDiffOn_pi.2 fun a =>
    contDiffOn_inv_apply h.coframe (fun z hz => (h.det_pos z hz).ne') μ a)

/-- The linear term is smooth up to the boundary. -/
theorem IsPoleWindow.contDiffOn_windowLinear (h : IsPoleWindow G t ε Ω e A Φ)
    [FiniteDimensional ℝ 𝔸] : ContDiffOn ℝ ∞ (windowLinear Ω e inc proj) Ω := by
  have hd : ∀ w ∈ Ω, (e w).det ≠ 0 := fun w hw => (h.det_pos w hw).ne'
  have hg : ∀ a b, ContDiffOn ℝ ∞ (fun w => ((e w)ᵀ * e w) a b) Ω := fun a b => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiffOn.sum fun c _ => (h.coframe c a).mul (h.coframe c b)
  have hdg : ∀ w ∈ Ω, ((e w)ᵀ * e w).det ≠ 0 := fun w hw => by
    simpa [Matrix.det_mul, Matrix.det_transpose] using hd w hw
  refine contDiffOn_clm_apply.2 fun x => ContDiffOn.add ?_ ?_
  · exact (LinearMap.toContinuousLinearMap
      ((remainderMap inc proj).flip x ∘ₗ LinearMap.inl ℝ (Fin 4 → ℝ)
        ((Fin 4 → 𝔸) × (Fin 4 → 𝔸)))).contDiff.comp_contDiffOn h.contDiffOn_windowCoeff
  · refine (LinearMap.toContinuousLinearMap ((blockEquiv V).symm.toLinearMap ∘ₗ
      mapPair proj ∘ₗ valueBlock)).contDiff.comp_contDiffOn ?_
    have hid : (LinearMap.id : 𝔸 →ₗ[ℝ] 𝔸) = LinearMap.mulLeftRight ℝ ((1 : 𝔸), (1 : 𝔸)) := by
      ext X
      simp
    simp only [hid]
    refine contDiffOn_valueChange (fun a b => contDiffOn_inv_apply h.coframe hd b a)
      contDiffOn_const contDiffOn_const (contDiffOn_linearization
      ((contDiffOn_det hg).sqrt hdg) (fun μ ν => contDiffOn_inv_apply hg hdg μ ν)
      (fun _ => contDiffOn_const) (fun _ => contDiffOn_const) (fun _ => contDiffOn_const) ?_)
    refine (LinearMap.toContinuousLinearMap (derivJet (𝔸 := 𝔸))).contDiff.comp_contDiffOn
      (contDiffOn_pi.2 fun μ => ?_)
    have hJ : ∀ a b, ContDiffOn ℝ ∞ (fun w => coframeRate e μ w a b) Ω := fun a b =>
      ((h.coframe b a).fderiv_of_isOpen h.isOpen le_rfl).clm_apply contDiffOn_const
    exact (contDiffOn_formChange hJ contDiffOn_const contDiffOn_const
      (p := fun _ => (unblock inc x).1) fun _ => contDiffOn_const).prodMk
      (contDiffOn_formChange hJ contDiffOn_const contDiffOn_const
        (p := fun _ => (unblock inc x).2) fun _ => contDiffOn_const)

omit [FiniteDimensional ℝ V] in
/-- The entries of the fields less the pole lie in the Lie algebra. -/
theorem IsPoleWindow.sub_poleForm_mem (h : IsPoleWindow G t ε Ω e A Φ)
    (hm : IsPoleModel G t inc proj cl) {z : Coord} (hz : z ∈ Ω ∩ upperPart) (μ : Fin 4) :
    A z μ ∈ LinearMap.range inc ∧ Φ z μ ∈ LinearMap.range inc ∧
      Φ z μ - poleForm t e z μ ∈ LinearMap.range inc := by
  obtain ⟨h1, h2⟩ := h.mem z hz μ
  rw [← hm.range_inc] at h1 h2
  exact ⟨h1, h2, sub_mem h2
    (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hm.mem a)))⟩

omit [FiniteDimensional ℝ V] in
/-- The one-forms of the blocks of the fields less the pole are the frame components. -/
theorem IsPoleWindow.unblock_windowBlocks (h : IsPoleWindow G t ε Ω e A Φ)
    (hm : IsPoleModel G t inc proj cl) {z : Coord} (hz : z ∈ Ω ∩ upperPart) :
    unblock inc (windowBlocks t e proj A Φ z) =
      (pullOne ((e z)⁻¹)ᵀ (A z), pullOne ((e z)⁻¹)ᵀ fun μ => Φ z μ - poleForm t e z μ) :=
  unblock_reblock hm.proj_inc (p := (pullOne ((e z)⁻¹)ᵀ (A z),
    pullOne ((e z)⁻¹)ᵀ fun μ => Φ z μ - poleForm t e z μ)) fun _ => by
    simp only [pullOne]
    exact ⟨Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (h.sub_poleForm_mem hm hz μ).1,
      Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (h.sub_poleForm_mem hm hz μ).2.2⟩

omit [FiniteDimensional ℝ V] in
/-- The one-forms of the blocks in the coframe are the fields less the pole. -/
theorem IsPoleWindow.fieldMap_windowBlocks (h : IsPoleWindow G t ε Ω e A Φ)
    (hm : IsPoleModel G t inc proj cl) {z : Coord} (hz : z ∈ Ω ∩ upperPart) :
    fieldMap (e z)ᵀ LinearMap.id inc (windowBlocks t e proj A Φ z) =
      (A z, fun μ => Φ z μ - poleForm t e z μ) :=
  fieldMap_fieldInv (by rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.2 (h.det_pos z hz.1).ne'), Matrix.transpose_one])
    (LinearMap.comp_id _) hm.proj_inc (fun _ hX => hX)
    fun μ => ⟨(h.sub_poleForm_mem hm hz μ).1, (h.sub_poleForm_mem hm hz μ).2.2⟩

omit [FiniteDimensional ℝ V] in
/-- The one-forms of the blocks of `∑ t_a e^a` and of the fields in the coframe. -/
theorem IsPoleWindow.fieldMap_add_poleBlock (h : IsPoleWindow G t ε Ω e A Φ)
    (hm : IsPoleModel G t inc proj cl) {z : Coord} (hz : z ∈ Ω ∩ upperPart) :
    fieldMap (e z)ᵀ LinearMap.id inc (windowBlocks t e proj A Φ z + (z 3)⁻¹ • poleBlock proj t) =
      (A z, Φ z) := by
  have h0 : fieldMap (e z)ᵀ LinearMap.id inc (poleBlock proj t) =
      ((0 : Fin 4 → 𝔸), fun μ => ∑ a : Fin 3, e z a.castSucc μ • t a) := by
    simp only [fieldMap, LinearMap.comp_apply, hm.unblock_poleBlock, LinearMap.prodMap_apply,
      map_zero, formChange_id]
    refine Prod.ext rfl (funext fun μ => ?_)
    simp [pullOne, Fin.sum_univ_four, Fin.sum_univ_three]
  rw [map_add, map_smul, h.fieldMap_windowBlocks hm hz, h0]
  refine Prod.ext (by simp) (funext fun μ => ?_)
  simp [poleForm]

omit [FiniteDimensional ℝ V] in
/-- The blocks of the fields less the pole are smooth where `y > 0`. -/
theorem IsPoleWindow.contDiffOn_windowBlocks (h : IsPoleWindow G t ε Ω e A Φ)
    [FiniteDimensional ℝ 𝔸] :
    ContDiffOn ℝ ∞ (windowBlocks t e proj A Φ) (Ω ∩ upperPart) := by
  have hK : ∀ a b, ContDiffOn ℝ ∞ (fun z => ((e z)⁻¹)ᵀ a b) (Ω ∩ upperPart) := fun a b =>
    (contDiffOn_inv_apply h.coframe (fun z hz => (h.det_pos z hz).ne') b a).mono inter_subset_left
  have hy : ContDiffOn ℝ ∞ (fun z : Coord => (z 3)⁻¹) (Ω ∩ upperPart) :=
    (contDiff_apply ℝ ℝ 3).contDiffOn.inv fun z hz => ((show 0 < z 3 from hz.2)).ne'
  refine (LinearMap.toContinuousLinearMap (reblock proj)).contDiff.comp_contDiffOn ?_
  show ContDiffOn ℝ ∞ (fun z => (pullOne ((e z)⁻¹)ᵀ (A z),
    pullOne ((e z)⁻¹)ᵀ fun μ => Φ z μ - poleForm t e z μ)) _
  simp only [poleForm]
  exact (contDiffOn_pi.2 fun a => ContDiffOn.sum fun μ _ => (hK a μ).smul (h.connection μ)).prodMk
    (contDiffOn_pi.2 fun a => ContDiffOn.sum fun μ _ => (hK a μ).smul ((h.higgs μ).sub
      (hy.smul (ContDiffOn.sum (s := Finset.univ) fun (c : Fin 3) _ =>
        ((h.coframe c.castSucc μ).mono inter_subset_left).smul contDiffOn_const))))

omit [FiniteDimensional ℝ V] in
/-- The derivative of the one-form of moving values in the coframe. -/
theorem IsPoleWindow.fderiv_pullOne (h : IsPoleWindow G t ε Ω e A Φ) {z : Coord} (hz : z ∈ Ω)
    {f : Coord → Fin 4 → 𝔸} (hf : ∀ a, DifferentiableAt ℝ (fun w => f w a) z) (μ ν : Fin 4) :
    fderiv ℝ (fun w => pullOne (e w)ᵀ (f w) ν) z (Pi.single μ 1) =
      pullOne (e z)ᵀ (fun a => fderiv ℝ (fun w => f w a) z (Pi.single μ 1)) ν +
        pullOne (coframeRate e μ z) (f z) ν := by
  have he : ∀ a b, DifferentiableAt ℝ (fun w => e w a b) z := fun a b =>
    ((h.coframe a b).contDiffAt (h.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hd : HasFDerivAt (fun w => ∑ a, e w a ν • f w a)
      (∑ a, (e z a ν • fderiv ℝ (fun w => f w a) z +
        (fderiv ℝ (fun w => e w a ν) z).smulRight (f z a))) z :=
    HasFDerivAt.fun_sum fun a _ => (he a ν).hasFDerivAt.smul (hf a).hasFDerivAt
  simp only [pullOne, Matrix.transpose_apply, hd.fderiv]
  simp [coframeRate, Finset.sum_add_distrib]

/-- **The system on blocks**, off the row of the gauge condition. -/
theorem IsPoleWindow.blockEquation (h : IsPoleWindow G t ε Ω e A Φ)
    (hm : IsPoleModel G t inc proj cl) [FiniteDimensional ℝ 𝔸] {z : Coord}
    (hz : z ∈ Ω ∩ upperPart) :
    gaugeFree (fderiv ℝ (windowBlocks t e proj A Φ) z (Pi.single 3 1) +
        (z 3)⁻¹ • poleMap cl (windowBlocks t e proj A Φ z) +
        ∑ j : Fin 3, frameSymbol e j.castSucc z
          (fderiv ℝ (windowBlocks t e proj A Φ) z (Pi.single j.castSucc 1)) +
        windowLinear Ω e inc proj z (windowBlocks t e proj A Φ z) +
        quadraticMap inc proj (windowBlocks t e proj A Φ z) (windowBlocks t e proj A Φ z) +
        (z 3)⁻¹ • windowLinear Ω e inc proj z (poleBlock proj t)) = 0 := by
  have hO : IsOpen (Ω ∩ upperPart) :=
    h.isOpen.inter (isOpen_lt continuous_const (continuous_apply 3))
  have hzn : Ω ∩ upperPart ∈ 𝓝 z := hO.mem_nhds hz
  have hpos : 0 < z 3 := hz.2
  set w₀ := poleBlock proj t with hw₀
  set U := windowBlocks t e proj A Φ with hU
  set r := (z 3)⁻¹ with hr
  set W : Coord → Blocks V := fun w => U w + (w 3)⁻¹ • w₀ with hW
  set M : Blocks V →ₗ[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸) := fieldMap (e z)ᵀ LinearMap.id inc
  set g := (e z)ᵀ * e z
  set c := divCoeff (fun w => (e w)ᵀ * e w) Ω z
  have hUd : DifferentiableAt ℝ U z :=
    (h.contDiffOn_windowBlocks.contDiffAt hzn).differentiableAt (by simp)
  have hy : HasFDerivAt (fun w : Coord => (w 3)⁻¹)
      ((-((z 3) ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) z :=
    (hasDerivAt_inv hpos.ne').comp_hasFDerivAt z
      (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) (3 : Fin 4) z)
  have hWd : HasFDerivAt W (fderiv ℝ U z + ((-((z 3) ^ 2)⁻¹) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).smulRight w₀) z :=
    hUd.hasFDerivAt.add (hy.smul_const w₀)
  set dW : Fin 4 → Blocks V := fun μ => fderiv ℝ W z (Pi.single μ 1) with hdW
  set dM : Fin 4 → (Blocks V →ₗ[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) :=
    fun μ => fieldMap (coframeRate e μ z) LinearMap.id inc with hdMdef
  have hjet : (jet A z, jet Φ z) =
      valueJet (M (W z)) + derivJet fun μ => M (dW μ) + dM μ (W z) := by
    have hP : ∀ π : ((Fin 4 → 𝔸) × (Fin 4 → 𝔸)) →L[ℝ] Fin 4 → 𝔸, ∀ a,
        HasFDerivAt (fun w => π (unblock inc (W w)) a)
          (((ContinuousLinearMap.proj a).comp
            (π.comp (LinearMap.toContinuousLinearMap (unblock inc)))).comp (fderiv ℝ W z)) z :=
      fun π a => ((ContinuousLinearMap.proj a).comp
        (π.comp (LinearMap.toContinuousLinearMap (unblock inc)))).hasFDerivAt.comp z
          hWd.differentiableAt.hasFDerivAt
    have hev : ∀ ν, ((fun w => A w ν) =ᶠ[𝓝 z] fun w => pullOne (e w)ᵀ (unblock inc (W w)).1 ν) ∧
        ((fun w => Φ w ν) =ᶠ[𝓝 z] fun w => pullOne (e w)ᵀ (unblock inc (W w)).2 ν) := fun ν => by
      constructor <;> filter_upwards [hzn] with w hw
      · exact (congrFun (congrArg Prod.fst (h.fieldMap_add_poleBlock hm hw)) ν).symm
      · exact (congrFun (congrArg Prod.snd (h.fieldMap_add_poleBlock hm hw)) ν).symm
    have hval : M (W z) = (A z, Φ z) := h.fieldMap_add_poleBlock hm hz
    refine Prod.ext (Prod.ext ?_ (funext₂ fun μ ν => ?_)) (Prod.ext ?_ (funext₂ fun μ ν => ?_))
    · simp [valueJet, derivJet, hval, jet]
    · simp only [jet, (hev ν).1.fderiv_eq,
        h.fderiv_pullOne hz.1 (f := fun w => (unblock inc (W w)).1)
          (fun a => (hP (ContinuousLinearMap.fst ℝ _ _) a).differentiableAt) μ ν]
      have hf : ∀ a, fderiv ℝ (fun w => (unblock inc (W w)).1 a) z (Pi.single μ 1) =
          (unblock inc (dW μ)).1 a := fun a =>
        congrArg (fun L : Coord →L[ℝ] 𝔸 => L (Pi.single μ 1))
          (hP (ContinuousLinearMap.fst ℝ _ _) a).fderiv
      simp only [hf]
      simp [valueJet, derivJet, M, hdMdef, fieldMap, formChange_id]
    · simp [valueJet, derivJet, hval, jet]
    · simp only [jet, (hev ν).2.fderiv_eq,
        h.fderiv_pullOne hz.1 (f := fun w => (unblock inc (W w)).2)
          (fun a => (hP (ContinuousLinearMap.snd ℝ _ _) a).differentiableAt) μ ν]
      have hf : ∀ a, fderiv ℝ (fun w => (unblock inc (W w)).2 a) z (Pi.single μ 1) =
          (unblock inc (dW μ)).2 a := fun a =>
        congrArg (fun L : Coord →L[ℝ] 𝔸 => L (Pi.single μ 1))
          (hP (ContinuousLinearMap.snd ℝ _ _) a).fderiv
      simp only [hf]
      simp [valueJet, derivJet, M, hdMdef, fieldMap, formChange_id]
  have hu : IsUnit (e z).det := isUnit_iff_ne_zero.2 (h.det_pos z hz.1).ne'
  have hJK : (e z)ᵀ * ((e z)⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hu, Matrix.transpose_one]
  have hJ : 0 < ((e z)ᵀ).det := by rw [Matrix.det_transpose]; exact h.det_pos z hz.1
  have hg : g = (e z)ᵀ * (e z)ᵀᵀ := by rw [Matrix.transpose_transpose]
  have hσ : (LinearMap.id : 𝔸 →ₗ[ℝ] 𝔸) ∘ₗ LinearMap.id = LinearMap.id := LinearMap.comp_id _
  have hmem := h.sub_poleForm_mem hm hz
  have key := linearization_fieldMap (σ := LinearMap.id) (σ' := LinearMap.id) hJ hg hJK
    (fun _ _ => rfl) hσ hm.proj_inc (fun _ hX => hX) (fun _ hX => hX) hm.commutator c
    (A := (2⁻¹ : ℝ) • A z) (φ := (2⁻¹ : ℝ) • Φ z)
    (fun μ => Submodule.smul_mem _ _ (hmem μ).1) (fun μ => Submodule.smul_mem _ _ (hmem μ).2.1)
    (dM := dM) (fun μ x ν => fieldMap_mem (fun _ hX => hX) x ν) (W z) dW
  rw [← hjet] at key
  have heq := (jetEquations_eq_linearization_half g c (jet A z) (jet Φ z)).symm.trans
    (h.equations z hz)
  have hzero : gaugeFree (∑ μ, symbolMap ((e z)⁻¹ μ) (dW μ) +
      zeroOrder g c ((2⁻¹ : ℝ) • A z) ((2⁻¹ : ℝ) • Φ z) M dM
        (valueInv ((e z)⁻¹)ᵀ LinearMap.id proj) (W z)) = 0 := by
    rw [← valueInv_valueMap (σ := LinearMap.id) (σ' := LinearMap.id)
      (mul_eq_one_comm.1 hJK) hσ hm.proj_inc (inc := inc) (∑ μ, symbolMap ((e z)⁻¹ μ) (dW μ) + _)]
    simp only [Matrix.transpose_transpose] at key
    rw [← key, gaugeFree_valueInv_congr _ _ _
      (v := jetLinearization g c ((2⁻¹ : ℝ) • A z) ((2⁻¹ : ℝ) • Φ z) (jet A z, jet Φ z)) (w := 0)
      (congrArg Prod.fst heq :) (congrArg Prod.snd heq :), map_zero, map_zero]
  rw [zeroOrder_eq hJ hg hJK (fun _ _ => rfl) hσ hσ hm.proj_inc hm.inc_cl (r / 2)] at hzero
  have hpole : pullOne ((e z)⁻¹)ᵀ (poleForm t e z) = r • ![t 0, t 1, t 2, 0] := by
    have e1 : poleForm t e z = r • pullOne (e z)ᵀ ![t 0, t 1, t 2, 0] := by
      funext μ
      simp [poleForm, pullOne, hr, Fin.sum_univ_four, Fin.sum_univ_three]
    rw [e1, ← formChange_id, map_smul, formChange_id, pullOne_pullOne, mul_eq_one_comm.1 hJK,
      pullOne_one]
  have hcoef : ((fun l => ∑ ν, c ν * (e z)ᵀ ν l,
      formChange ((e z)⁻¹)ᵀ LinearMap.id ((2⁻¹ : ℝ) • A z),
      formChange ((e z)⁻¹)ᵀ LinearMap.id ((2⁻¹ : ℝ) • Φ z) - (r / 2) • ![t 0, t 1, t 2, 0]) :
        (Fin 4 → ℝ) × (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) =
      (windowCoeff Ω e z, 0, 0) + (2⁻¹ : ℝ) • (0, unblock inc (U z)) := by
    rw [hU, h.unblock_windowBlocks hm hz,
      show (fun μ => Φ z μ - poleForm t e z μ) = Φ z - poleForm t e z from rfl, ← formChange_id,
      ← formChange_id, map_sub, formChange_id ((e z)⁻¹)ᵀ (poleForm t e z), hpole, map_smul,
      map_smul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext l
      simp [windowCoeff, c]
    · simp
    · simp only [Prod.smul_mk, Prod.mk_add_mk, zero_add, smul_sub, smul_smul, div_eq_inv_mul]
  have hrem : remainderMap inc proj
      ((windowCoeff Ω e z, 0, 0) + (2⁻¹ : ℝ) • (0, unblock inc (U z))) (W z) =
      remainderMap inc proj (windowCoeff Ω e z, 0, 0) (W z) +
        (2⁻¹ : ℝ) • remainderMap inc proj (0, unblock inc (U z)) (W z) := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  rw [hcoef, hrem] at hzero
  have hlin : remainderMap inc proj (windowCoeff Ω e z, 0, 0) (W z) +
      valueInv ((e z)⁻¹)ᵀ LinearMap.id proj
        (jetLinearization g 0 0 0 (derivJet fun μ => dM μ (W z))) =
      windowLinear Ω e inc proj z (U z) + r • windowLinear Ω e inc proj z w₀ := by
    rw [← map_smul, ← map_add]
    rfl
  have hdWμ : ∀ μ, dW μ = fderiv ℝ U z (Pi.single μ 1) +
      (-((z 3) ^ 2)⁻¹ * (Pi.single μ 1 : Coord) 3) • w₀ := fun μ => by
    rw [hdW]
    simp only [hWd.fderiv]
    simp
  obtain ⟨hrow, -⟩ := h.inverse_coframe hz.1
  have hsum : ∑ μ, symbolMap ((e z)⁻¹ μ) (dW μ) =
      fderiv ℝ U z (Pi.single 3 1) - (r * r) • w₀ + ∑ j : Fin 3,
        frameSymbol e j.castSucc z (fderiv ℝ U z (Pi.single j.castSucc 1)) := by
    rw [Fin.sum_univ_castSucc, show (Fin.last 3 : Fin 4) = 3 from rfl, hrow, symbolMap_normal,
      add_comm]
    congr 1
    · rw [ContinuousLinearMap.id_apply, hdWμ, hr]
      simp [sub_eq_add_neg, pow_two]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [hdWμ,
        Pi.single_eq_of_ne (show (3 : Fin 4) ≠ j.castSucc from (Fin.castSucc_lt_last j).ne')]
      simp [frameSymbol]
  have hquad : (2⁻¹ : ℝ) • gaugeFree (remainderMap inc proj (0, unblock inc (U z)) (W z)) =
      gaugeFree (quadraticMap inc proj (U z) (U z)) + (r / 2) • gaugeFree (poleMap cl (U z)) := by
    rw [show W z = U z + r • w₀ from rfl, ← map_smul gaugeFree, ← quadraticMap_apply, map_add,
      map_add, map_smul, map_smul, gaugeFree_quadraticMap_comm _ _ (U z) w₀,
      hm.quadraticMap_poleBlock, map_smul, smul_smul, div_eq_mul_inv]
  have hp : (r / 2) • gaugeFree (poleMap cl (W z)) =
      (r / 2) • gaugeFree (poleMap cl (U z)) + (r * r) • gaugeFree w₀ := by
    rw [show W z = U z + r • w₀ from rfl, map_add, map_smul, hm.poleMap_poleBlock, map_add,
      map_smul, map_smul, smul_add, smul_smul, smul_smul, hw₀]
    congr 2
    ring
  have hL := congrArg (gaugeFree (V := V)) hlin
  simp only [map_add, map_smul] at hL
  rw [hsum] at hzero
  simp only [map_add, map_sub, map_smul] at hzero ⊢
  linear_combination (norm := module) hzero - hquad - hp - hL

/-- **The constraint**: the pole of the blocks of the fields has no entry in the row of the gauge
condition. -/
theorem IsFixedWindow.gaugeFree_poleMap (h : IsFixedWindow G t ε Ω e A Φ)
    (hm : IsPoleModel G t inc proj cl) {z : Coord} (hz : z ∈ Ω ∩ upperPart) :
    gaugeFree (poleMap cl (windowBlocks t e proj A Φ z)) =
      poleMap cl (windowBlocks t e proj A Φ z) := by
  refine gaugeFree_eq_self ?_
  have hp : ∀ a : Fin 3, (blockEquiv V (windowBlocks t e proj A Φ z)).2 a.castSucc =
      proj (frameComp e Φ z a.castSucc - (z 3)⁻¹ • t a) := by
    intro a
    have hu : IsUnit (e z).det := isUnit_iff_ne_zero.2 (h.window.det_pos z hz.1).ne'
    have e1 : pullOne ((e z)⁻¹)ᵀ (fun μ => Φ z μ - poleForm t e z μ) a.castSucc =
        frameComp e Φ z a.castSucc - (z 3)⁻¹ • t a := by
      have e2 : pullOne ((e z)⁻¹)ᵀ (pullOne (e z)ᵀ ![t 0, t 1, t 2, 0]) a.castSucc =
          (![t 0, t 1, t 2, 0] : Fin 4 → 𝔸) a.castSucc := by
        rw [pullOne_pullOne, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hu,
          Matrix.transpose_one, pullOne_one]
      have e3 : (![t 0, t 1, t 2, 0] : Fin 4 → 𝔸) a.castSucc = t a := by fin_cases a <;> rfl
      rw [← e3, ← e2]
      simp [pullOne, frameComp, poleForm, smul_sub, smul_smul, mul_comm,
        Fin.sum_univ_four, Fin.sum_univ_three, Finset.sum_sub_distrib]
      module
    show (blockEquiv V ((blockEquiv V).symm _)).2 a.castSucc = _
    rw [LinearEquiv.apply_symm_apply, ← e1]
    fin_cases a <;> rfl
  have hcl : ∀ (a : Fin 3) {X : 𝔸}, X ∈ LinearMap.range inc →
      cl a (proj X) = proj (t a * X - X * t a) := by
    rintro a _ ⟨X, rfl⟩
    rw [hm.proj_inc, ← hm.inc_cl, hm.proj_inc]
  rw [blockEquiv_poleMap]
  show cl 0 ((blockEquiv V _).2 0) + cl 1 ((blockEquiv V _).2 1) +
    cl 2 ((blockEquiv V _).2 2) = 0
  have hmemF : ∀ a : Fin 3, frameComp e Φ z a.castSucc - (z 3)⁻¹ • t a ∈ LinearMap.range inc :=
    fun a => sub_mem (Submodule.sum_mem _ fun μ _ =>
      Submodule.smul_mem _ _ (h.window.sub_poleForm_mem hm hz μ).2.1)
      (Submodule.smul_mem _ _ (hm.mem a))
  have h012 : ∀ a : Fin 3, cl a ((blockEquiv V (windowBlocks t e proj A Φ z)).2 a.castSucc) =
      proj (t a * frameComp e Φ z a.castSucc - frameComp e Φ z a.castSucc * t a) := fun a => by
    rw [hp a, hcl a (hmemF a)]
    congr 1
    simp [mul_sub, sub_mul]
  have hc := congrArg proj (h.constraint z hz)
  rw [map_sum, map_zero, Fin.sum_univ_three] at hc
  rw [← hc, ← h012 0, ← h012 1, ← h012 2]
  rfl

end Window

end KapustinWitten.StatementNotions

end
