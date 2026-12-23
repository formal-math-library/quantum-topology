/-
The complex linear part of the deformation operator of an almost complex bifold.
-/
import Canon.Lemmas.GaugeAnalysis.WebElliptic.Covariance
import Canon.Lemmas.InstantonFloer.Webs.DolbeaultRules

/-!
# The complex linear part of `-d_B* + 2 d_B⁺`

On an almost complex bifold of dimension four the operator `D = -d_B* + 2 d_B⁺` differs from
`∂̄_B + ∂̄_B*` by a term of order zero, made of the first derivatives of the metric and of the
almost complex structure.  The operator `∂̄_B + ∂̄_B*` is complex linear, so the complex linear part
`(D - I D I) / 2` is `∂̄_B + ∂̄_B*` up to a complex linear term of order zero.

## Main definitions

* `FarTopology.Excision.ComplexField.dolbeault`: the operator `∂̄_B + ∂̄_B*` on real forms.
* `FarTopology.Excision.ComplexField.complexPart`: the complex linear part of an operator.
* `FarTopology.Excision.ComplexField.orderZero`: the difference of the two operators.

## Main results

* `FarTopology.Excision.ComplexField.dolbeault_eq`: the operators differ by a term of order zero.
* `FarTopology.Excision.ComplexField.dolbeault_oneFormI`: `∂̄_B + ∂̄_B*` is complex linear.
* `FarTopology.Excision.ComplexField.complexPart_deformation`: the complex linear part.
* `FarTopology.Excision.ComplexField.dolbeault_eq_complexPart_add`: the operator `∂̄_B + ∂̄_B*` as
  an expression in `-d_B* + 2 d_B⁺`.
-/

open Filter InstantonWeb Matrix Topology
open scoped ContDiff Manifold

noncomputable section

namespace FarTopology.Excision.ComplexField

open GaugeAnalysis GaugeAnalysis.FourComplex GaugeAnalysis.ComplexField InstantonWeb.Dolbeault

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S : Set W}
  {A : BifoldAtlas 4 (𝓡 4) W S} {g : BifoldMetric A} (J : ComplexField g)

/-- The coefficients of the difference of `∂̄_B + ∂̄_B*` and `-d_B* + 2 d_B⁺`: they are made of the
first derivatives of the almost complex structure and of the metric. -/
def torsion (i : A.Index) (ρ : Fin 4) (z : Coord 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let R : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ ν =>
    pderiv μ (fun y => J.toFun i y ρ ν) z - pderiv ν (fun y => J.toFun i y ρ μ) z
  ((√(g.gram i z).det)⁻¹ * ∑ μ, pderiv μ (kaehlerDensity (g.gram i) (J.toFun i) μ ρ) z) •
      ((J.toFun i z)ᵀ * g.gram i z) -
    (2 : ℝ)⁻¹ • ((J.toFun i z)ᵀ * R + R * J.toFun i z)

/-- The 2-form part of `∂̄_B + ∂̄_B*` is that of `-d_B* + 2 d_B⁺` and a term of order zero. -/
theorem realOperator_eq (B u : FrameOneForm A) {i : A.Index} {z : Coord 4} (hz : z ∈ A.domain i)
    (hu : ∀ μ, DifferentiableAt ℝ (fun y => u i y μ) z) (μ ν : Fin 4) :
    (realOperator (g.gram i) (J.toFun i) (B i) (u i)).2 z μ ν =
      (2 : ℝ) • selfDual g (covCurl B u) i z μ ν + ∑ ρ, J.torsion i ρ z μ ν • u i z ρ := by
  obtain ⟨P, hP⟩ := exists_adapted_at J hz
  have hn : A.domain i ∈ 𝓝 z := (A.isOpen_domain i).mem_nhds hz
  have hJ : ∀ μ ν, DifferentiableAt ℝ (fun y => J.toFun i y μ ν) z := fun μ ν =>
    ((J.contDiffOn_toFun i μ ν).contDiffAt hn).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (fun y => √(g.gram i y).det) z :=
    ((contDiffOn_sqrt_det g i).contDiffAt hn).differentiableAt (by simp)
  have hG : ∀ μ ν, DifferentiableAt ℝ (fun y => (g.gram i y)⁻¹ μ ν) z := fun μ ν =>
    ((contDiffOn_inv_gram g i μ ν).contDiffAt hn).differentiableAt (by simp)
  have hdet : 0 < (g.gram i z).det := Matrix.PosDef.det_pos (g.posDef_gram i z hz)
  have hsymm : ((g.gram i z)⁻¹)ᵀ = (g.gram i z)⁻¹ := by
    rw [hP.inv_gram, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hsq := J.square i z hz
  refine end3_ext fun c => ?_
  have hDJ := map_derivAdjoint_rotate (B := B i) hJ hd hG hu hdet hsymm hP.mul_inv_gram c
  set N : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun μ ν => c (derivZero (B i) (fun y => u i y ν) z μ) with hN
  have hD : matrixOf c (derivOne (B i) (u i) z) = N - Nᵀ := by
    ext μ ν
    simp [matrixOf, hN, derivOne_eq]
  set r : Matrix (Fin 4) (Fin 4) ℝ := ∑ ρ, c (u i z ρ) • Matrix.of fun μ ν =>
    pderiv μ (fun y => J.toFun i y ρ ν) z - pderiv ν (fun y => J.toFun i y ρ μ) z with hr
  have hD' : matrixOf c (derivOne (B i) (rotate (J.toFun i) (u i)) z) =
      N * J.toFun i z - (N * J.toFun i z)ᵀ + r := by
    ext μ ν
    simp only [matrixOf, derivOne_rotate hJ hu, hr, hN, Matrix.of_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.transpose_apply, Matrix.mul_apply, Matrix.sum_apply,
      Matrix.smul_apply, map_add, map_sub, map_sum, map_smul, smul_eq_mul]
    simp only [mul_comm]
  have hself : matrixOf c (fun μ ν => (2 : ℝ) • selfDual g (covCurl B u) i z μ ν) =
      matrixOf c (derivOne (B i) (u i) z) +
        hodge (g.gram i z) (matrixOf c (derivOne (B i) (u i) z)) := by
    have h := component_selfDual (g := g) (i := i) (z := z) c (covCurl B u)
    ext μ ν
    have h' := congrFun (congrFun h μ) ν
    simp only [component, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at h'
    simp only [matrixOf, Matrix.of_apply, map_smul, smul_eq_mul, h', Matrix.add_apply]
    rw [← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
    rfl
  have hanti : (matrixOf c (derivOne (B i) (u i) z))ᵀ = -matrixOf c (derivOne (B i) (u i) z) := by
    rw [hD]; simp
  rw [hP.add_hodge hanti] at hself
  have hT : (Matrix.of fun μ ν => c (∑ ρ, J.torsion i ρ z μ ν • u i z ρ)) =
      ((√(g.gram i z).det)⁻¹ * ∑ μ, ∑ ρ,
        pderiv μ (kaehlerDensity (g.gram i) (J.toFun i) μ ρ) z * c (u i z ρ)) •
          ((J.toFun i z)ᵀ * g.gram i z) - (2 : ℝ)⁻¹ • ((J.toFun i z)ᵀ * r + r * J.toFun i z) := by
    have h1 : (Matrix.of fun μ ν => c (∑ ρ, J.torsion i ρ z μ ν • u i z ρ)) =
        ∑ ρ, c (u i z ρ) • J.torsion i ρ z := by
      ext μ ν
      simp [Matrix.sum_apply, mul_comm]
    rw [h1, Finset.sum_comm]
    simp only [torsion, smul_sub, Finset.sum_sub_distrib, hr, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul, ← Finset.sum_add_distrib, Finset.smul_sum, ← smul_add,
      smul_smul, ← Finset.sum_smul, ← Finset.sum_mul, Finset.mul_sum]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun ρ _ => by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        ring
    · exact Finset.sum_congr rfl fun ρ _ => by rw [mul_comm]
  have key : matrixOf c ((realOperator (g.gram i) (J.toFun i) (B i) (u i)).2 z) =
      matrixOf c (fun μ ν => (2 : ℝ) • selfDual g (covCurl B u) i z μ ν) +
        Matrix.of fun μ ν => c (∑ ρ, J.torsion i ρ z μ ν • u i z ρ) := by
    have hDJ' : c (derivAdjoint (g.gram i) (B i) (rotate (J.toFun i) (u i)) z) =
      2 * valueFst (g.gram i z) (J.toFun i z) (matrixOf c (derivOne (B i) (u i) z)) - _ := hDJ
    rw [matrixOf_realOperator, hself, hT, hDJ', hD', hD]
    have h := antiTwo_sub_transpose hsq N
    simp only [Matrix.mul_add, Matrix.add_mul]
    linear_combination (norm := module) (2 : ℝ)⁻¹ • h
  simpa [matrixOf] using congrFun (congrFun key μ) ν

/-- The operator `∂̄_B + ∂̄_B*` on the real forms of an almost complex bifold. -/
def dolbeault (B u : FrameOneForm A) : FrameZeroForm A × FrameTwoForm A :=
  (fun i => (realOperator (g.gram i) (J.toFun i) (B i) (u i)).1,
    fun i => (realOperator (g.gram i) (J.toFun i) (B i) (u i)).2)

/-- The operator `∂̄_B + ∂̄_B*` is complex linear. -/
theorem dolbeault_oneFormI (B u : FrameOneForm A) {i : A.Index} {z : Coord 4}
    (hz : z ∈ A.domain i) :
    (J.dolbeault B (J.oneFormI u)).1 i z = (J.valueI (J.dolbeault B u)).1 i z ∧
      (J.dolbeault B (J.oneFormI u)).2 i z = (J.valueI (J.dolbeault B u)).2 i z := by
  obtain ⟨P, hP⟩ := exists_adapted_at J hz
  have hI : J.oneFormI u i = -rotate (J.toFun i) (u i) := rfl
  have hII : rotate (J.toFun i) (J.oneFormI u i) =ᶠ[𝓝 z] u i := by
    filter_upwards [(A.isOpen_domain i).mem_nhds hz] with y hy
    funext μ
    have h : J.oneFormI (J.oneFormI u) i y μ = -u i y μ := oneFormI_oneFormI J hy u μ
    have h' : J.oneFormI (J.oneFormI u) i y μ = -rotate (J.toFun i) (J.oneFormI u i) y μ := rfl
    exact neg_injective (h'.symm.trans h)
  refine ⟨end3_ext fun c => ?_, ?_⟩
  · have h1 : (J.dolbeault B (J.oneFormI u)).1 i z =
        derivAdjoint (g.gram i) (B i) (rotate (J.toFun i) (u i)) z := by
      change -derivAdjoint (g.gram i) (B i) (J.oneFormI u i) z = _
      rw [hI, derivAdjoint_neg]
      simp
    have h2 : component c (J.dolbeault B u).2 i z =
      matrixOf c ((realOperator (g.gram i) (J.toFun i) (B i) (u i)).2 z) := rfl
    have h3 : ∀ (k : ℝ) (X Y : Matrix (Fin 4) (Fin 4) ℝ),
        valueFst (g.gram i z) (J.toFun i z) ((2 : ℝ)⁻¹ • X - k • Y) =
          2⁻¹ * valueFst (g.gram i z) (J.toFun i z) X -
            k * valueFst (g.gram i z) (J.toFun i z) Y := fun k X Y => by
      simp only [valueFst, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
      ring
    rw [h1, map_valueI_fst, h2, matrixOf_realOperator, h3, hP.valueFst_kaehler,
      valueFst_antiTwo hP.mul_inv_gram (J.square i z hz)]
    ring
  · have h1 : ∀ c : End3 →ₗ[ℝ] ℝ, matrixOf c ((J.dolbeault B (J.oneFormI u)).2 i z) =
        matrixOf c ((J.valueI (J.dolbeault B u)).2 i z) := fun c => by
      have h2 : matrixOf c ((J.valueI (J.dolbeault B u)).2 i z) =
          valueSnd (g.gram i z) (J.toFun i z)
            (c (-derivAdjoint (g.gram i) (B i) (u i) z))
            (matrixOf c ((realOperator (g.gram i) (J.toFun i) (B i) (u i)).2 z)) :=
        component_valueI_snd J c (J.dolbeault B u)
      have h3 : matrixOf c ((J.dolbeault B (J.oneFormI u)).2 i z) =
        matrixOf c ((realOperator (g.gram i) (J.toFun i) (B i) (J.oneFormI u i)).2 z) := rfl
      have h4 : ∀ β : Fin 4 → Fin 4 → End3, matrixOf c (-β) = -matrixOf c β := fun β => by
        ext μ ν
        simp [matrixOf]
      rw [h2, h3, matrixOf_realOperator, matrixOf_realOperator,
        valueSnd_antiTwo (J.orthogonal i z hz) (J.square i z hz), derivOne_congr hII,
        derivAdjoint_congr hII, hI, derivOne_neg, Pi.neg_apply, h4, map_neg, neg_smul]
      simp only [Matrix.mul_neg, Matrix.neg_mul]
      module
    funext μ ν
    exact end3_ext fun c => congrFun (congrFun (h1 c) μ) ν

/-- The operator `-d_B* + 2 d_B⁺` on the real forms of a bifold. -/
def deformation (g : BifoldMetric A) (B u : FrameOneForm A) : FrameZeroForm A × FrameTwoForm A :=
  (-covAdjoint g B u, (2 : ℝ) • selfDual g (covCurl B u))

/-- The difference of `∂̄_B + ∂̄_B*` and `-d_B* + 2 d_B⁺`. -/
def orderZero (u : FrameOneForm A) : FrameZeroForm A × FrameTwoForm A :=
  (0, fun i z μ ν => ∑ ρ, J.torsion i ρ z μ ν • u i z ρ)

/-- The complex linear part `(D - I D I) / 2` of an operator `D`. -/
def complexPart (D : FrameOneForm A → FrameZeroForm A × FrameTwoForm A) (u : FrameOneForm A) :
    FrameZeroForm A × FrameTwoForm A :=
  (2 : ℝ)⁻¹ • (D u - J.valueI (D (J.oneFormI u)))

/-- The complex structure acts at each point. -/
theorem valueI_congr {v v' : FrameZeroForm A × FrameTwoForm A} {i : A.Index} {z : Coord 4}
    (h1 : v.1 i z = v'.1 i z) (h2 : v.2 i z = v'.2 i z) :
    (J.valueI v).1 i z = (J.valueI v').1 i z ∧ (J.valueI v).2 i z = (J.valueI v').2 i z := by
  simp only [ComplexField.valueI, h1, h2, and_self]

/-- A 2-form is self-dual at a point if it is read by each functional as a self-dual matrix. -/
theorem selfDual_eq_iff {β : FrameTwoForm A} {i : A.Index} {z : Coord 4} :
    (∀ μ ν, selfDual g β i z μ ν = β i z μ ν) ↔
      ∀ c : End3 →ₗ[ℝ] ℝ, hodge (g.gram i z) (component c β i z) = component c β i z := by
  have h2 : ∀ X Y : Matrix (Fin 4) (Fin 4) ℝ, (2 : ℝ)⁻¹ • (X + Y) = X ↔ Y = X := fun X Y => by
    rw [inv_smul_eq_iff₀ two_ne_zero, two_smul, add_right_inj]
  have h : ∀ c : End3 →ₗ[ℝ] ℝ, component c (selfDual g β) i z =
      component c β i z ↔ hodge (g.gram i z) (component c β i z) = component c β i z := fun c => by
    rw [component_selfDual, h2]
  simp only [← h]
  exact ⟨fun h c => Matrix.ext fun μ ν => congrArg c (h μ ν), fun h μ ν => end3_ext fun c =>
    congrFun (congrFun (h c) μ) ν⟩

/-- The difference of the two operators is read by a functional as a combination of the matrices of
the torsion. -/
theorem component_orderZero (c : End3 →ₗ[ℝ] ℝ) (u : FrameOneForm A) (i : A.Index) (z : Coord 4) :
    component c (J.orderZero u).2 i z = ∑ ρ, c (u i z ρ) • J.torsion i ρ z := by
  ext μ ν
  simp [component, orderZero, Matrix.sum_apply, mul_comm]

/-- The difference of the two operators is linear. -/
theorem isLinearMap_orderZero : IsLinearMap ℝ J.orderZero where
  map_add u v := Prod.ext (add_zero _).symm (funext fun i => funext fun z => funext fun μ =>
    funext fun ν => end3_ext fun c => by
      simp [orderZero, Finset.sum_add_distrib])
  map_smul r u := Prod.ext
    (funext fun i => funext fun z => end3_ext fun c => by simp [orderZero])
    (funext fun i => funext fun z => funext fun μ => funext fun ν => end3_ext fun c => by
      simp [orderZero, Finset.mul_sum, mul_left_comm])

/-- The difference of the two operators has values in the self-dual 2-forms. -/
theorem orderZero_selfDual (u : FrameOneForm A) {i : A.Index} {z : Coord 4} (hz : z ∈ A.domain i) :
    (∀ μ ν, (J.orderZero u).2 i z ν μ = -(J.orderZero u).2 i z μ ν) ∧
      ∀ μ ν, selfDual g (J.orderZero u).2 i z μ ν = (J.orderZero u).2 i z μ ν := by
  obtain ⟨P, hP⟩ := exists_adapted_at J hz
  have hG : (g.gram i z)ᵀ = g.gram i z := (g.posDef_gram i z hz).isHermitian
  have ht := fun ρ => hP.hodge_eq_self hG (J.orthogonal i z hz) (J.square i z hz)
    (R := Matrix.of fun μ ν =>
      pderiv μ (fun y => J.toFun i y ρ ν) z - pderiv ν (fun y => J.toFun i y ρ μ) z)
    (by ext; simp) ((√(g.gram i z).det)⁻¹ * ∑ μ, pderiv μ
      (kaehlerDensity (g.gram i) (J.toFun i) μ ρ) z) (2 : ℝ)⁻¹
  have h1 : ∀ c : End3 →ₗ[ℝ] ℝ,
      (component c (J.orderZero u).2 i z)ᵀ = -component c (J.orderZero u).2 i z := fun c => by
    rw [component_orderZero, Matrix.transpose_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ρ _ => by
      rw [Matrix.transpose_smul, ← smul_neg]
      exact congrArg _ (ht ρ).1
  have h2 : ∀ c : End3 →ₗ[ℝ] ℝ,
      hodge (g.gram i z) (component c (J.orderZero u).2 i z) =
        component c (J.orderZero u).2 i z := fun c => by
    have hs : ∀ T : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ, hodge (g.gram i z) (∑ ρ, T ρ) =
      ∑ ρ, hodge (g.gram i z) (T ρ) := fun T =>
        map_sum ((isLinearMap_hodge (g.gram i z)).mk' _) T _
    rw [component_orderZero, hs]
    exact Finset.sum_congr rfl fun ρ _ => by
      rw [(isLinearMap_hodge _).map_smul]
      exact congrArg _ (ht ρ).2
  refine ⟨fun μ ν => end3_ext fun c => ?_, selfDual_eq_iff.2 h2⟩
  rw [map_neg]
  exact congrFun (congrFun (h1 c) μ) ν

/-- The two operators differ by a term of order zero. -/
theorem dolbeault_eq (B u : FrameOneForm A) {i : A.Index} {z : Coord 4} (hz : z ∈ A.domain i)
    (hu : ∀ μ, DifferentiableAt ℝ (fun y => u i y μ) z) :
    (J.dolbeault B u).1 i z = (deformation g B u + J.orderZero u).1 i z ∧
      (J.dolbeault B u).2 i z = (deformation g B u + J.orderZero u).2 i z :=
  ⟨(add_zero (deformation g B u).1 ▸ rfl), funext fun μ => funext fun ν =>
    realOperator_eq J B u hz hu μ ν⟩

/-- The structure squares to `-1` on the values of `∂̄_B + ∂̄_B*`. -/
theorem valueI_valueI_dolbeault (B u : FrameOneForm A) {i : A.Index} {z : Coord 4}
    (hz : z ∈ A.domain i) (hu : ∀ μ, DifferentiableAt ℝ (fun y => u i y μ) z) :
    (J.valueI (J.valueI (J.dolbeault B u))).1 i z = -(J.dolbeault B u).1 i z ∧
      ∀ μ ν, (J.valueI (J.valueI (J.dolbeault B u))).2 i z μ ν = -(J.dolbeault B u).2 i z μ ν := by
  have hcurl : ∀ μ ν, covCurl B u i z ν μ = -covCurl B u i z μ ν := fun μ ν => by
    simp only [covCurl_apply, derivOne_eq, neg_sub]
  have h := fun μ ν => congrFun (congrFun (dolbeault_eq J B u hz hu).2 μ) ν
  have h0 := orderZero_selfDual J u hz
  refine valueI_valueI J hz (fun μ ν => ?_) (selfDual_eq_iff.2 fun c => ?_)
  · have h1 := selfDual_antisymm (g := g) (i := i) (z := z) hcurl μ ν
    rw [h, h]
    change (2 : ℝ) • selfDual g (covCurl B u) i z ν μ + _ =
      -((2 : ℝ) • selfDual g (covCurl B u) i z μ ν + _)
    rw [h1, h0.1]
    exact end3_ext fun c => by simp; ring
  · have h1 : component c (J.dolbeault B u).2 i z =
        (2 : ℝ) • component c (selfDual g (covCurl B u)) i z +
          component c (J.orderZero u).2 i z :=
      Matrix.ext fun μ ν => by
        change c ((J.dolbeault B u).2 i z μ ν) = _
        rw [h]
        exact (map_add c _ _).trans (congrArg (· + _) (map_smul c _ _))
    rw [h1, (isLinearMap_hodge _).map_add, (isLinearMap_hodge _).map_smul,
      selfDual_eq_iff.1 (selfDual_selfDual J hz hcurl) c, selfDual_eq_iff.1 h0.2 c]

/-- The complex structure is compatible with differences. -/
theorem valueI_sub (v v' : FrameZeroForm A × FrameTwoForm A) :
    J.valueI (v - v') = J.valueI v - J.valueI v' :=
  map_sub (IsLinearMap.mk' J.valueI ⟨valueI_add J, valueI_smul J⟩) v v'

/-- The complex structure at zero. -/
theorem valueI_zero : J.valueI 0 = 0 :=
  map_zero (IsLinearMap.mk' J.valueI ⟨valueI_add J, valueI_smul J⟩)

/-- The complex linear part at a point depends on the values at that point. -/
theorem complexPart_congr {D D' : FrameOneForm A → FrameZeroForm A × FrameTwoForm A}
    {u : FrameOneForm A} {i : A.Index} {z : Coord 4}
    (h : ∀ v, v = u ∨ v = J.oneFormI u → (D v).1 i z = (D' v).1 i z ∧ (D v).2 i z = (D' v).2 i z) :
    (J.complexPart D u).1 i z = (J.complexPart D' u).1 i z ∧
      (J.complexPart D u).2 i z = (J.complexPart D' u).2 i z := by
  have h1 := h u (.inl rfl)
  have h2 := h _ (.inr rfl)
  have h3 := valueI_congr J h2.1 h2.2
  exact ⟨congrArg ((2 : ℝ)⁻¹ • ·) (congrArg₂ (· - ·) h1.1 h3.1),
    congrArg ((2 : ℝ)⁻¹ • ·) (congrArg₂ (· - ·) h1.2 h3.2)⟩

/-- The complex linear part of a sum. -/
theorem complexPart_add (D D' : FrameOneForm A → FrameZeroForm A × FrameTwoForm A)
    (u : FrameOneForm A) :
    J.complexPart (fun v => D v + D' v) u = J.complexPart D u + J.complexPart D' u := by
  simp only [complexPart, valueI_add, add_sub_add_comm]
  exact smul_add (2 : ℝ)⁻¹ (D u - J.valueI (D (J.oneFormI u)))
    (D' u - J.valueI (D' (J.oneFormI u)))

/-- **The complex linear part of `-d_B* + 2 d_B⁺`.**  It is `∂̄_B + ∂̄_B*` up to a complex linear
term of order zero. -/
theorem complexPart_deformation (B u : FrameOneForm A) {i : A.Index} {z : Coord 4}
    (hz : z ∈ A.domain i) (hu : ∀ μ, DifferentiableAt ℝ (fun y => u i y μ) z) :
    (J.complexPart (deformation g B) u).1 i z =
        (J.dolbeault B u - J.complexPart J.orderZero u).1 i z ∧
      (J.complexPart (deformation g B) u).2 i z =
        (J.dolbeault B u - J.complexPart J.orderZero u).2 i z := by
  have hu' : ∀ μ, DifferentiableAt ℝ (fun y => J.oneFormI u i y μ) z := fun μ =>
    (DifferentiableAt.fun_sum fun ν _ => (((J.contDiffOn_toFun i ν μ).contDiffAt
      ((A.isOpen_domain i).mem_nhds hz)).differentiableAt (by simp)).fun_smul (hu ν)).fun_neg
  have h1 := dolbeault_eq J B u hz hu
  have h2 := dolbeault_eq J B (J.oneFormI u) hz hu'
  have h3 := dolbeault_oneFormI J B u hz
  have h4 := valueI_congr J (v := deformation g B (J.oneFormI u))
    (v' := J.valueI (J.dolbeault B u) - J.orderZero (J.oneFormI u)) (i := i) (z := z)
    (by
      change _ = (J.valueI (J.dolbeault B u)).1 i z - (J.orderZero (J.oneFormI u)).1 i z
      rw [← h3.1, h2.1]
      exact (add_sub_cancel_right _ _).symm)
    (by
      change _ = (J.valueI (J.dolbeault B u)).2 i z - (J.orderZero (J.oneFormI u)).2 i z
      rw [← h3.2, h2.2]
      exact (add_sub_cancel_right _ _).symm)
  have h5 := valueI_valueI_dolbeault J B u hz hu
  rw [valueI_sub] at h4
  refine ⟨?_, ?_⟩
  · change (2 : ℝ)⁻¹ • ((deformation g B u).1 i z -
        (J.valueI (deformation g B (J.oneFormI u))).1 i z) =
      (J.dolbeault B u).1 i z - (2 : ℝ)⁻¹ • ((J.orderZero u).1 i z -
        (J.valueI (J.orderZero (J.oneFormI u))).1 i z)
    have e1 : (J.dolbeault B u).1 i z = (deformation g B u).1 i z + (J.orderZero u).1 i z := h1.1
    have e4 : (J.valueI (deformation g B (J.oneFormI u))).1 i z =
      (J.valueI (J.valueI (J.dolbeault B u))).1 i z -
        (J.valueI (J.orderZero (J.oneFormI u))).1 i z := h4.1
    rw [e4, h5.1, e1]
    module
  · change (2 : ℝ)⁻¹ • ((deformation g B u).2 i z -
        (J.valueI (deformation g B (J.oneFormI u))).2 i z) =
      (J.dolbeault B u).2 i z - (2 : ℝ)⁻¹ • ((J.orderZero u).2 i z -
        (J.valueI (J.orderZero (J.oneFormI u))).2 i z)
    have e1 : (J.dolbeault B u).2 i z = (deformation g B u).2 i z + (J.orderZero u).2 i z := h1.2
    have e4 : (J.valueI (deformation g B (J.oneFormI u))).2 i z =
      (J.valueI (J.valueI (J.dolbeault B u))).2 i z -
        (J.valueI (J.orderZero (J.oneFormI u))).2 i z := h4.2
    have e5 : (J.valueI (J.valueI (J.dolbeault B u))).2 i z = -(J.dolbeault B u).2 i z :=
      funext fun μ => funext fun ν => h5.2 μ ν
    rw [e4, e5, e1]
    module

/-- The part `(h, -⟨b, Ω⟩ Ω)` of a pair `(h, b)`, where `Ω` is the Kähler form. -/
def kaehlerPart (v : FrameZeroForm A × FrameTwoForm A) : FrameZeroForm A × FrameTwoForm A :=
  (v.1, 0) + J.valueI ((J.valueI v).1, 0)

/-- This part at a point depends on the value at that point. -/
theorem kaehlerPart_congr {v v' : FrameZeroForm A × FrameTwoForm A} {i : A.Index} {z : Coord 4}
    (h1 : v.1 i z = v'.1 i z) (h2 : v.2 i z = v'.2 i z) :
    (J.kaehlerPart v).1 i z = (J.kaehlerPart v').1 i z ∧
      (J.kaehlerPart v).2 i z = (J.kaehlerPart v').2 i z := by
  have h := J.valueI_congr (v := ((J.valueI v).1, 0)) (v' := ((J.valueI v').1, 0))
    (J.valueI_congr h1 h2).1 rfl
  exact ⟨congrArg₂ (· + ·) h1 h.1, congrArg (0 + ·) h.2⟩

/-- **The operator `∂̄_B + ∂̄_B*` as an expression in `D = -d_B* + 2 d_B⁺`.**  It differs from the
complex linear part of `D` by the part along functions and the Kähler form of the rest of `D`. -/
theorem dolbeault_eq_complexPart_add (B u : FrameOneForm A) {i : A.Index} {z : Coord 4}
    (hz : z ∈ A.domain i) :
    let C := J.complexPart (deformation g B) u
    (J.dolbeault B u).1 i z = (C + J.kaehlerPart (deformation g B u - C)).1 i z ∧
      (J.dolbeault B u).2 i z = (C + J.kaehlerPart (deformation g B u - C)).2 i z := by
  intro C
  obtain ⟨P, hP⟩ := exists_adapted_at J hz
  have hI : J.oneFormI u i = -rotate (J.toFun i) (u i) := rfl
  constructor
  · have h1 : (J.valueI ((J.valueI (deformation g B u - C)).1, 0)).1 i z = 0 :=
      end3_ext fun c => by simp [ComplexField.valueI]
    change (deformation g B u).1 i z = C.1 i z + ((deformation g B u).1 i z - C.1 i z + _)
    rw [h1]
    module
  · have key : ∀ c : End3 →ₗ[ℝ] ℝ, component c (J.dolbeault B u).2 i z =
        component c (C + J.kaehlerPart (deformation g B u - C)).2 i z := fun c => by
      have hadd : ∀ v v' : FrameTwoForm A,
          component c (v + v') i z = component c v i z + component c v' i z := fun v v' => by
        ext μ ν
        simp [component]
      have hsub : ∀ v v' : FrameTwoForm A,
          component c (v - v') i z = component c v i z - component c v' i z := fun v v' => by
        ext μ ν
        simp [component]
      have hsmul : ∀ (r : ℝ) (v : FrameTwoForm A),
          component c (r • v) i z = r • component c v i z := fun r v => by
        ext μ ν
        simp [component]
      have hD : ∀ w : FrameOneForm A, component c (deformation g B w).2 i z =
          matrixOf c (derivOne (B i) (w i) z) -
            (J.toFun i z)ᵀ * matrixOf c (derivOne (B i) (w i) z) * J.toFun i z -
              (2 * valueFst (g.gram i z) (J.toFun i z) (matrixOf c (derivOne (B i) (w i) z))) •
                ((J.toFun i z)ᵀ * g.gram i z) := fun w => by
        have h1 : (matrixOf c (derivOne (B i) (w i) z))ᵀ =
            -matrixOf c (derivOne (B i) (w i) z) := by
          ext μ ν
          simp [matrixOf, derivOne_eq]
        rw [← hP.add_hodge h1]
        change component c ((2 : ℝ) • selfDual g (covCurl B w)) i z = _
        rw [hsmul, component_selfDual, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
        rfl
      have hneg : matrixOf c (derivOne (B i) (J.oneFormI u i) z) =
          -matrixOf c (derivOne (B i) (rotate (J.toFun i) (u i)) z) := by
        rw [hI, derivOne_neg]
        ext μ ν
        simp [matrixOf]
      have hv : c ((deformation g B (J.oneFormI u)).1 i z) =
          c (derivAdjoint (g.gram i) (B i) (rotate (J.toFun i) (u i)) z) := by
        change c (-derivAdjoint (g.gram i) (B i) (J.oneFormI u i) z) = _
        rw [hI, derivAdjoint_neg, Pi.neg_apply, neg_neg]
      have hC : component c C.2 i z = (2 : ℝ)⁻¹ • (component c (deformation g B u).2 i z -
          valueSnd (g.gram i z) (J.toFun i z) (c ((deformation g B (J.oneFormI u)).1 i z))
            (component c (deformation g B (J.oneFormI u)).2 i z)) := by
        rw [← component_valueI_snd, ← hsub, ← hsmul]
        rfl
      have hK : ∀ v, component c (J.kaehlerPart v).2 i z =
          valueFst (g.gram i z) (J.toFun i z) (component c v.2 i z) •
            ((J.toFun i z)ᵀ * g.gram i z) := fun v => by
        have h0 : component c (0 : FrameTwoForm A) i z = 0 := by
          ext μ ν
          simp [component]
        change component c (0 + (J.valueI ((J.valueI v).1, 0)).2) i z = _
        rw [hadd, component_valueI_snd, map_valueI_fst, h0]
        simp [valueSnd]
      have h := hP.kaehler_identity (J.orthogonal i z hz) (J.square i z hz)
        (D' := matrixOf c (derivOne (B i) (rotate (J.toFun i) (u i)) z)) (hD u) (by
          rw [hD, hneg, (isLinearMap_valueFst _ _).map_neg]
          simp only [Matrix.mul_neg, Matrix.neg_mul]
          module) hC
      rw [hv] at h
      refine (matrixOf_realOperator c _ _ _ _ z).trans (h.trans ?_)
      rw [← hsub]
      exact ((hadd C.2 _).trans (congrArg (fun X => component c C.2 i z + X)
        (hK (deformation g B u - C)))).symm
    funext μ ν
    exact end3_ext fun c => congrFun (congrFun (key c) μ) ν

/-- The complex linear part of an operator with values in the self-dual 2-forms is complex
linear. -/
theorem complexPart_oneFormI {D : FrameOneForm A → FrameZeroForm A × FrameTwoForm A}
    {u : FrameOneForm A} {i : A.Index} {z : Coord 4} (hz : z ∈ A.domain i)
    (hneg : (D (J.oneFormI (J.oneFormI u))).1 i z = -(D u).1 i z ∧
      (D (J.oneFormI (J.oneFormI u))).2 i z = -(D u).2 i z)
    (hanti : ∀ μ ν, (D (J.oneFormI u)).2 i z ν μ = -(D (J.oneFormI u)).2 i z μ ν)
    (hsd : ∀ μ ν, selfDual g (D (J.oneFormI u)).2 i z μ ν = (D (J.oneFormI u)).2 i z μ ν) :
    (J.complexPart D (J.oneFormI u)).1 i z = (J.valueI (J.complexPart D u)).1 i z ∧
      (J.complexPart D (J.oneFormI u)).2 i z = (J.valueI (J.complexPart D u)).2 i z := by
  have h1 := valueI_valueI J hz hanti hsd
  have h2 := valueI_congr J (v := D (J.oneFormI (J.oneFormI u))) (v' := -D u) (i := i) (z := z)
    hneg.1 hneg.2
  have h3 : J.valueI (-D u) = -J.valueI (D u) :=
    map_neg (IsLinearMap.mk' J.valueI ⟨valueI_add J, valueI_smul J⟩) _
  have h4 : J.valueI (J.complexPart D u) =
      (2 : ℝ)⁻¹ • (J.valueI (D u) - J.valueI (J.valueI (D (J.oneFormI u)))) := by
    rw [complexPart, valueI_smul, valueI_sub]
  rw [h3] at h2
  rw [h4]
  constructor
  · change (2 : ℝ)⁻¹ • ((D (J.oneFormI u)).1 i z -
      (J.valueI (D (J.oneFormI (J.oneFormI u)))).1 i z) = (2 : ℝ)⁻¹ • ((J.valueI (D u)).1 i z -
        (J.valueI (J.valueI (D (J.oneFormI u)))).1 i z)
    rw [h2.1, h1.1]
    change (2 : ℝ)⁻¹ • (_ - -(J.valueI (D u)).1 i z) = _
    module
  · have h5 : (J.valueI (J.valueI (D (J.oneFormI u)))).2 i z = -(D (J.oneFormI u)).2 i z :=
      funext fun μ => funext fun ν => h1.2 μ ν
    change (2 : ℝ)⁻¹ • ((D (J.oneFormI u)).2 i z -
      (J.valueI (D (J.oneFormI (J.oneFormI u)))).2 i z) = (2 : ℝ)⁻¹ • ((J.valueI (D u)).2 i z -
        (J.valueI (J.valueI (D (J.oneFormI u)))).2 i z)
    rw [h2.2, h5]
    change (2 : ℝ)⁻¹ • (_ - -(J.valueI (D u)).2 i z) = _
    module

/-- The term of order zero in the complex linear part is complex linear. -/
theorem complexPart_orderZero_oneFormI (u : FrameOneForm A) {i : A.Index} {z : Coord 4}
    (hz : z ∈ A.domain i) :
    (J.complexPart J.orderZero (J.oneFormI u)).1 i z =
        (J.valueI (J.complexPart J.orderZero u)).1 i z ∧
      (J.complexPart J.orderZero (J.oneFormI u)).2 i z =
        (J.valueI (J.complexPart J.orderZero u)).2 i z := by
  have h := orderZero_selfDual J (J.oneFormI u) hz
  refine J.complexPart_oneFormI hz ⟨by simp [orderZero], ?_⟩ h.1 h.2
  funext μ ν
  simp only [orderZero, oneFormI_oneFormI J hz]
  exact end3_ext fun c => by simp

/-- The coefficients of the term of order zero are smooth. -/
theorem contDiffOn_torsion (i : A.Index) (ρ μ ν : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => J.torsion i ρ z μ ν) (A.domain i) := by
  have hp : ∀ {f : Coord 4 → ℝ} (μ : Fin 4), ContDiffOn ℝ ∞ f (A.domain i) →
      ContDiffOn ℝ ∞ (pderiv μ f) (A.domain i) := fun μ hf =>
    (hf.fderiv_of_isOpen (A.isOpen_domain i) (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hJ := J.contDiffOn_toFun i
  have hs := contDiffOn_sqrt_det g i
  have hk : ∀ μ ρ, ContDiffOn ℝ ∞ (kaehlerDensity (g.gram i) (J.toFun i) μ ρ) (A.domain i) :=
    fun μ ρ => by
      change ContDiffOn ℝ ∞ (fun y => √(g.gram i y).det * ((g.gram i y)⁻¹ * (J.toFun i y)ᵀ) μ ρ) _
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact hs.mul (ContDiffOn.sum fun ν _ => (contDiffOn_inv_gram g i μ ν).mul (hJ ρ ν))
  simp only [torsion, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
  refine ((hs.inv fun z hz => (sqrt_det_pos g hz).ne').mul (ContDiffOn.sum fun μ _ =>
    hp μ (hk μ ρ))).mul (ContDiffOn.sum fun α _ => (hJ α μ).mul (g.contDiffOn_gram i α ν)) |>.sub
      (contDiffOn_const.mul ((ContDiffOn.sum fun α _ => (hJ α μ).mul
        ((hp α (hJ ρ ν)).sub (hp ν (hJ ρ α)))).add (ContDiffOn.sum fun α _ =>
          ((hp μ (hJ ρ α)).sub (hp α (hJ ρ μ))).mul (hJ α ν))))

end FarTopology.Excision.ComplexField

end
