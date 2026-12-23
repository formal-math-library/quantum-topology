/-
Existence and uniqueness of the spin connection at every point.
-/
import Canon.Lemmas.LinearAlgebra.CliffordFrameFour
import Canon.Manifold.SpincFour.Connection
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# The spin connection exists and is unique

In the chart at `x` Clifford multiplication becomes a family `Γ(z)` of linear maps on the model
space, and the condition on the matrices `ω⁺, ω⁻` of the spin connection in the direction `v`
becomes `ω⁻ γ(u) - γ(u) ω⁺ = γ(Γˡᶜ(v, u)) - D_v Γ(u)` for all vectors `u`, with `Γˡᶜ` the
Christoffel symbols.  The right hand side respects the Clifford relations because the Christoffel
symbols are compatible with the metric, so there is exactly one solution with the prescribed
trace (`Manifold.SpincStructureFour.DeterminantConnection.existsUnique_isSpinConnectionAt`).
-/

open Bundle Matrix Module Set Filter
open scoped Manifold ContDiff Matrix Topology

noncomputable section

namespace Manifold.SpincStructureFour

set_option synthInstance.maxHeartbeats 80000

/-- Four-space, the model of the manifolds here. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} (S : SpincStructureFour g o)

/-- The field whose components in the chart at `x` are the constant vector `u`. -/
def chartExtend (x : M) (u : E4) (y : M) : TangentSpace (𝓡 4) y :=
  (tangentCoordChange (𝓡 4) x y y u : E4)

/-- Clifford multiplication of the field with constant components `u` in the chart at `x`, read in
that chart. -/
def cliffordInChart (i : S.Index) (x : M) (z : E4) (u : E4) : Matrix (Fin 2) (Fin 2) ℂ :=
  S.clifford i ((extChartAt (𝓡 4) x).symm z)
    (chartExtend x u ((extChartAt (𝓡 4) x).symm z))

/-- The field with constant components has its given value at the centre of the chart. -/
theorem chartExtend_self (x : M) (u : E4) : chartExtend x u x = u :=
  tangentCoordChange_self (I := 𝓡 4) (v := u) (mem_extChartAt_source x)

/-- The field with constant components is smooth on the domain of its chart. -/
theorem contMDiffOn_chartExtend (x : M) (u : E4) :
    ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨y, chartExtend x u y⟩ : TangentBundle (𝓡 4) M)) (chartAt E4 x).source := by
  refine ((trivializationAt E4 (TangentSpace (𝓡 4)) x).contMDiffOn_section_baseSet_iff).2 ?_
  refine (contMDiffOn_const (c := u)).congr fun y hy => ?_
  have hs : y ∈ (extChartAt (𝓡 4) x).source := by rw [extChartAt_source]; exact hy
  exact (tangentCoordChange_comp ⟨⟨hs, mem_extChartAt_source y⟩, hs⟩).trans
    (tangentCoordChange_self hs)

/-- The field with constant components is smooth at the centre of its chart. -/
theorem contMDiffAt_chartExtend (x : M) (u : E4) :
    ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨y, chartExtend x u y⟩ : TangentBundle (𝓡 4) M)) x :=
  (contMDiffOn_chartExtend x u).contMDiffAt
    ((chartAt E4 x).open_source.mem_nhds (mem_chart_source E4 x))

omit [IsManifold (𝓡 4) ∞ M] in
/-- A function that is smooth at `x` is differentiable in the chart at `x`, and its derivative at
`x` is the derivative in the chart. -/
theorem mfderiv_eq_fderiv_inChart {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M → V} {x : M} (hf : ContMDiffAt (𝓡 4) 𝓘(ℝ, V) ∞ f x) (v : E4) :
    DifferentiableAt ℝ (f ∘ (extChartAt (𝓡 4) x).symm) (extChartAt (𝓡 4) x x) ∧
      (show V from mfderiv (𝓡 4) 𝓘(ℝ, V) f x v) =
        fderiv ℝ (f ∘ (extChartAt (𝓡 4) x).symm) (extChartAt (𝓡 4) x x) v := by
  have h := hf.mdifferentiableAt (by simp)
  have hw : writtenInExtChartAt (𝓡 4) 𝓘(ℝ, V) x f = f ∘ (extChartAt (𝓡 4) x).symm := by
    funext z; simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.comp_apply, id_eq]
  have hd := h.differentiableWithinAt_writtenInExtChartAt
  rw [hw, ModelWithCorners.range_eq_univ, differentiableWithinAt_univ] at hd
  refine ⟨hd, ?_⟩
  rw [h.mfderiv, hw, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  rfl

/-- Clifford multiplication of a smooth field is smooth. -/
theorem contMDiffAt_clifford_apply {i : S.Index} {x : M} (hx : x ∈ S.baseSet i)
    {Y : (y : M) → TangentSpace (𝓡 4) y}
    (hY : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 4) M)) x)
    (a b : Fin 2) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun y => S.clifford i y (Y y) a b) x :=
  ((S.contMDiffOn_clifford i a b).contMDiffAt
    (((S.isOpen_baseSet i).preimage (FiberBundle.continuous_proj E4 _)).mem_nhds hx)).comp x hY

/-- Clifford multiplication in the chart is differentiable at the centre. -/
theorem differentiableAt_cliffordInChart {i : S.Index} {x : M} (hx : x ∈ S.baseSet i) (u : E4)
    (a b : Fin 2) :
    DifferentiableAt ℝ (fun z => S.cliffordInChart i x z u a b) (extChartAt (𝓡 4) x x) :=
  (mfderiv_eq_fderiv_inChart (S.contMDiffAt_clifford_apply hx (contMDiffAt_chartExtend x u) a b)
    0).1

/-- At the centre of the chart Clifford multiplication in the chart is Clifford multiplication. -/
theorem cliffordInChart_self (i : S.Index) (x : M) (u : E4) :
    S.cliffordInChart i x (extChartAt (𝓡 4) x x) u = S.clifford i x u := by
  rw [cliffordInChart, extChartAt_to_inv]
  rw [chartExtend_self]

/-- Clifford multiplication in the chart is linear in the vector. -/
theorem cliffordInChart_sum (i : S.Index) (x : M) (z : E4) (u : Fin 4 → E4) (c : Fin 4 → ℝ) :
    S.cliffordInChart i x z (∑ k, c k • u k) = ∑ k, c k • S.cliffordInChart i x z (u k) := by
  show (S.clifford i _) ((tangentCoordChange (𝓡 4) x _ _) (∑ k, c k • u k) : E4) = _
  rw [map_sum]
  refine (map_sum (S.clifford i _) (fun k => (tangentCoordChange (𝓡 4) x _ _) (c k • u k)) _).trans
    (Finset.sum_congr rfl fun k _ => ?_)
  refine (congrArg (S.clifford i _) (ContinuousLinearMap.map_smul _ (c k) (u k))).trans ?_
  exact LinearMap.map_smul (S.clifford i _) (c k) _

/-- The derivative in the chart of Clifford multiplication by the constant vector `u`. -/
def cliffordDeriv (i : S.Index) (x : M) (v u : E4) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b =>
    fderiv ℝ (fun z => S.cliffordInChart i x z u a b) (extChartAt (𝓡 4) x x) v

/-- The derivative of Clifford multiplication by the field `Y` splits into the derivative of the
components of `Y` and the derivative of Clifford multiplication in the chart. -/
theorem mfderiv_clifford_apply {i : S.Index} {x : M} (hx : x ∈ S.baseSet i)
    {Y : (y : M) → TangentSpace (𝓡 4) y}
    (hY : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 4) M)) x)
    (v : E4) (a b : Fin 2) :
    (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun y => S.clifford i y (Y y) a b) x v) =
      S.cliffordDeriv i x v (Y x) a b +
        S.clifford i x (fderiv ℝ (leviCivita.chartField Y x) (extChartAt (𝓡 4) x x) v :) a b := by
  set z₀ := extChartAt (𝓡 4) x x with hz₀
  set φ := (extChartAt (𝓡 4) x).symm
  set C := leviCivita.chartField Y x with hC
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  obtain ⟨-, h⟩ := mfderiv_eq_fderiv_inChart (S.contMDiffAt_clifford_apply hx hY a b) v
  rw [h]
  have hCd : DifferentiableAt ℝ C z₀ := by
    have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ, E4) ∞ (fun y => tangentCoordChange (𝓡 4) y x y (Y y)) x :=
      (contMDiffAt_section (s := Y) (x₀ := x) (F := E4) (IB := 𝓡 4) (E := (TangentSpace (𝓡 4) : M → Type))).1 hY
    exact (mfderiv_eq_fderiv_inChart hc 0).1
  have hev : (fun y => S.clifford i y (Y y) a b) ∘ φ =ᶠ[𝓝 z₀]
      fun z => ∑ k, C z k • S.cliffordInChart i x z (e k) a b := by
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)] with z hz
    have hs := (extChartAt (𝓡 4) x).map_target hz
    have hY' : Y (φ z) = chartExtend x (C z) (φ z) :=
      ((tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hs⟩, mem_extChartAt_source _⟩).trans
        (tangentCoordChange_self (mem_extChartAt_source _))).symm
    show S.clifford i (φ z) (Y (φ z)) a b = _
    rw [hY']
    show S.cliffordInChart i x z (C z) a b = _
    conv_lhs => rw [← e.sum_repr (C z)]
    rw [cliffordInChart_sum]
    simp [Matrix.sum_apply, e]
  rw [hev.fderiv_eq]
  have hk : ∀ k, HasFDerivAt (fun z => C z k • S.cliffordInChart i x z (e k) a b)
      (C z₀ k • fderiv ℝ (fun z => S.cliffordInChart i x z (e k) a b) z₀ +
        ((EuclideanSpace.proj k).comp (fderiv ℝ C z₀)).smulRight
          (S.cliffordInChart i x z₀ (e k) a b)) z₀ := fun k =>
    ((EuclideanSpace.proj k).hasFDerivAt.comp z₀ hCd.hasFDerivAt).smul
      (S.differentiableAt_cliffordInChart hx (e k) a b).hasFDerivAt
  rw [(HasFDerivAt.fun_sum fun k _ => hk k).fderiv]
  have hC0 : C z₀ = Y x := by
    show (fun q => (tangentCoordChange (𝓡 4) q x q (Y q) : E4))
      ((extChartAt (𝓡 4) x).symm (extChartAt (𝓡 4) x x)) = Y x
    rw [extChartAt_to_inv]
    exact tangentCoordChange_self (I := 𝓡 4) (v := (Y x : E4)) (mem_extChartAt_source x)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : E4, y₀ = Y x := ⟨_, rfl⟩
  rw [← hy₀] at hC0
  simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    Finset.sum_add_distrib, cliffordDeriv, Matrix.of_apply, hC0]
  rw [← hy₀]
  congr 1
  · have hu : (fun z => S.cliffordInChart i x z y₀ a b) =
        fun z => ∑ k, y₀ k • S.cliffordInChart i x z (e k) a b := by
      funext z
      conv_lhs => rw [← e.sum_repr y₀]
      rw [cliffordInChart_sum]
      simp [Matrix.sum_apply, e]
    have hu' := (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      ((S.differentiableAt_cliffordInChart hx (e k) a b).hasFDerivAt.const_smul (y₀ k))).fderiv
    simp only [Pi.smul_apply] at hu'
    rw [hu]
    refine (Eq.trans ?_ (DFunLike.congr_fun hu' v).symm)
    simp [z₀]
  · erw [← cliffordInChart_self]
    conv_rhs => rw [← e.sum_repr (fderiv ℝ C z₀ v), cliffordInChart_sum]
    simp [Matrix.sum_apply, e, z₀]

/-- The metric of two constant vectors in the chart at `x` is differentiable at the centre, and
so is the metric in the chart. -/
theorem differentiableAt_chartMetric (g : ContMDiffRiemannianMetric (𝓡 4) ∞ E4
    (fun x : M => TangentSpace (𝓡 4) x)) (x : M) :
    DifferentiableAt ℝ (leviCivita.chartMetric g x) (extChartAt (𝓡 4) x x) := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  have h : ContDiffOn ℝ ∞ (leviCivita.chartMetric g x) (extChartAt (𝓡 4) x).target := by
    refine contDiffOn_clm_apply.2 fun u => contDiffOn_clm_apply.2 fun w => ?_
    have hm : MapsTo (extChartAt (𝓡 4) x).symm (extChartAt (𝓡 4) x).target
        (chartAt E4 x).source := fun z hz => by
      rw [← extChartAt_source (I := 𝓡 4)]; exact (extChartAt (𝓡 4) x).map_target hz
    exact (((contMDiffOn_chartExtend x u).inner_bundle (contMDiffOn_chartExtend x w)).comp
      (contMDiffOn_extChartAt_symm x) hm).contDiffOn
  exact (h.differentiableOn (by simp)).differentiableAt
    ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))

/-- The metric in the chart at the centre is the metric. -/
theorem chartMetric_self (g : ContMDiffRiemannianMetric (𝓡 4) ∞ E4
    (fun x : M => TangentSpace (𝓡 4) x)) (x : M) (u w : E4) :
    leviCivita.chartMetric g x (extChartAt (𝓡 4) x x) u w = g.inner x u w := by
  show g.inner _ (tangentCoordChange (𝓡 4) x _ _ u) (tangentCoordChange (𝓡 4) x _ _ w) = _
  rw [extChartAt_to_inv, tangentCoordChange_self (mem_extChartAt_source x),
    tangentCoordChange_self (mem_extChartAt_source x)]

/-- The Christoffel symbols are compatible with the metric. -/
theorem inner_christoffel_add (g : ContMDiffRiemannianMetric (𝓡 4) ∞ E4
    (fun x : M => TangentSpace (𝓡 4) x)) (x : M) (v a b : E4) :
    g.inner x (Riemannian.christoffel (leviCivita.chartMetric g x) (extChartAt (𝓡 4) x x) v a :) b +
        g.inner x (Riemannian.christoffel (leviCivita.chartMetric g x) (extChartAt (𝓡 4) x x) v b :)
          a =
      fderiv ℝ (leviCivita.chartMetric g x) (extChartAt (𝓡 4) x x) v a b := by
  set G := leviCivita.chartMetric g x
  set z₀ := extChartAt (𝓡 4) x x
  have hinj : Function.Injective (G z₀) := (injective_iff_map_eq_zero _).2 fun u hu => by
    by_contra hne
    have hp := g.pos x u hne
    have hz : G z₀ u u = 0 := by rw [hu]; rfl
    rw [chartMetric_self] at hz
    exact hp.ne' hz
  have hfr : finrank ℝ E4 = finrank ℝ (E4 →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E4) (F' := ℝ)).finrank_eq,
      Subspace.dual_finrank_eq]
  let A : E4 ≃L[ℝ] (E4 →L[ℝ] ℝ) := ((G z₀).toLinearMap.linearEquivOfInjective hinj
    hfr).toContinuousLinearEquiv
  have hA : (A : E4 →L[ℝ] (E4 →L[ℝ] ℝ)) = G z₀ := by ext u w; rfl
  have hinv : ∀ l, G z₀ (ContinuousLinearMap.inverse (G z₀) l) = l := fun l => by
    rw [← hA, ContinuousLinearMap.inverse_equiv]
    exact A.apply_symm_apply l
  have hsym : ∀ p q r : E4, fderiv ℝ G z₀ p q r = fderiv ℝ G z₀ p r q := fun p q r => by
    have hd := (differentiableAt_chartMetric g x).hasFDerivAt
    have h1 := ((hd.clm_apply (hasFDerivAt_const q z₀)).clm_apply (hasFDerivAt_const r z₀)).fderiv
    have h2 := ((hd.clm_apply (hasFDerivAt_const r z₀)).clm_apply (hasFDerivAt_const q z₀)).fderiv
    have he : (fun z => G z q r) = fun z => G z r q := funext fun z => g.symm _ _ _
    rw [he, h2] at h1
    simpa [G, z₀] using (DFunLike.congr_fun h1 p).symm
  rw [← chartMetric_self g x, ← chartMetric_self g x]
  simp only [Riemannian.christoffel]
  rw [hinv, hinv]
  simp only [Riemannian.christoffelLower, _root_.smul_apply, _root_.sub_apply, _root_.add_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]
  rw [hsym v b a, hsym a v b, hsym b v a]
  ring

/-- Polarisation of the Clifford relation. -/
theorem conjTranspose_clifford_mul_add {i : S.Index} {x : M} (hx : x ∈ S.baseSet i)
    (u w : TangentSpace (𝓡 4) x) :
    (S.clifford i x u)ᴴ * S.clifford i x w + (S.clifford i x w)ᴴ * S.clifford i x u =
      ((2 * g.inner x u w : ℝ) : ℂ) • 1 := by
  have h := S.conjTranspose_clifford_mul i x hx (u + w)
  have hadd : g.inner x (u + w) (u + w) =
      g.inner x u u + g.inner x w u + (g.inner x u w + g.inner x w w) := by
    rw [map_add, map_add (g.inner x)]; rfl
  rw [map_add, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    S.conjTranspose_clifford_mul i x hx, S.conjTranspose_clifford_mul i x hx, hadd,
    g.symm x w u] at h
  push_cast at h ⊢
  linear_combination (norm := module) h

/-- The value in the direction `v` on the vector `u` of the right hand side of the equation of
the spin connection. -/
def spinConnectionRHS (i : S.Index) (x : M) (v u : E4) : Matrix (Fin 2) (Fin 2) ℂ :=
  S.clifford i x
      (Riemannian.christoffel (leviCivita.chartMetric g x) (extChartAt (𝓡 4) x x) v u :) -
    S.cliffordDeriv i x v u

/-- The right hand side respects the derivative of the Clifford relations. -/
theorem spinConnectionRHS_rel {i : S.Index} {x : M} (hx : x ∈ S.baseSet i) (v a b : E4) :
    (S.spinConnectionRHS i x v a)ᴴ * S.clifford i x b +
        (S.clifford i x a)ᴴ * S.spinConnectionRHS i x v b +
      ((S.spinConnectionRHS i x v b)ᴴ * S.clifford i x a +
        (S.clifford i x b)ᴴ * S.spinConnectionRHS i x v a) = 0 := by
  set z₀ := extChartAt (𝓡 4) x x
  have hprod : ∀ u w : E4, ∀ r s : Fin 2, HasFDerivAt
      (fun z => ((S.cliffordInChart i x z u)ᴴ * S.cliffordInChart i x z w) r s)
      (∑ t, (starRingEnd ℂ (S.clifford i x u t r) •
          fderiv ℝ (fun z => S.cliffordInChart i x z w t s) z₀ +
        S.clifford i x w t s • (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
          (fderiv ℝ (fun z => S.cliffordInChart i x z u t r) z₀))) z₀ := fun u w r s => by
    simp only [Matrix.mul_apply, conjTranspose_apply]
    refine HasFDerivAt.fun_sum fun t _ => ?_
    have h1 := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z₀
      (S.differentiableAt_cliffordInChart hx u t r).hasFDerivAt
    have h2 := h1.mul (S.differentiableAt_cliffordInChart hx w t s).hasFDerivAt
    simp only [Function.comp_apply, z₀, cliffordInChart_self] at h2
    exact h2
  have hG : HasFDerivAt (fun z => leviCivita.chartMetric g x z a b)
      ((((fderiv ℝ (leviCivita.chartMetric g x) z₀).flip a).flip b)) z₀ := by
    have hd := ((differentiableAt_chartMetric g x).hasFDerivAt.clm_apply
      (hasFDerivAt_const a z₀)).clm_apply (hasFDerivAt_const b z₀)
    refine hd.congr_fderiv ?_
    ext p
    simp [z₀]
  have hD : (S.cliffordDeriv i x v a)ᴴ * S.clifford i x b +
      (S.clifford i x a)ᴴ * S.cliffordDeriv i x v b +
      ((S.cliffordDeriv i x v b)ᴴ * S.clifford i x a +
        (S.clifford i x b)ᴴ * S.cliffordDeriv i x v a) =
      ((2 * fderiv ℝ (leviCivita.chartMetric g x) z₀ v a b : ℝ) : ℂ) • 1 := by
    ext r s
    have hl := (hprod a b r s).add (hprod b a r s)
    have hr := (Complex.ofRealCLM.hasFDerivAt.comp z₀ (hG.const_mul 2)).smul_const
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) r s)
    have hev : (fun z => ((S.cliffordInChart i x z a)ᴴ * S.cliffordInChart i x z b) r s +
        ((S.cliffordInChart i x z b)ᴴ * S.cliffordInChart i x z a) r s) =ᶠ[𝓝 z₀]
        fun z => (Complex.ofRealCLM ∘ fun z => 2 * leviCivita.chartMetric g x z a b) z •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) r s := by
      have hc : ContinuousAt (extChartAt (𝓡 4) x).symm z₀ := continuousAt_extChartAt_symm x
      filter_upwards [hc.eventually ((S.isOpen_baseSet i).mem_nhds
        (by rw [extChartAt_to_inv]; exact hx))] with z hz
      rw [← Matrix.add_apply]
      exact congrFun (congrFun (S.conjTranspose_clifford_mul_add hz _ _) r) s
    have := DFunLike.congr_fun (hl.unique (hr.congr_of_eventuallyEq hev)) v
    simp only [_root_.add_apply, _root_.sum_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.flip_apply, Complex.ofRealCLM_apply, smul_eq_mul,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at this
    simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply,
      cliffordDeriv, Matrix.of_apply, Fin.sum_univ_two, smul_eq_mul, Complex.star_def, z₀] at this ⊢
    linear_combination this
  have hc := inner_christoffel_add g x v a b
  set Γa : TangentSpace (𝓡 4) x :=
    (Riemannian.christoffel (E := E4) (leviCivita.chartMetric g x) z₀ v a :)
  set Γb : TangentSpace (𝓡 4) x :=
    (Riemannian.christoffel (E := E4) (leviCivita.chartMetric g x) z₀ v b :)
  have h1 := S.conjTranspose_clifford_mul_add hx Γa b
  have h2 := S.conjTranspose_clifford_mul_add hx Γb a
  simp only [spinConnectionRHS, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
  rw [← hc] at hD
  push_cast at hD h1 h2
  linear_combination (norm := module) h1 + h2 - hD

/-- The right hand side is linear in the vector. -/
theorem spinConnectionRHS_sum {i : S.Index} {x : M} (hx : x ∈ S.baseSet i) (v : E4)
    (u : Fin 4 → E4) (c : Fin 4 → ℝ) :
    S.spinConnectionRHS i x v (∑ k, c k • u k) = ∑ k, c k • S.spinConnectionRHS i x v (u k) := by
  have hΓ : Riemannian.christoffel (leviCivita.chartMetric g x) (extChartAt (𝓡 4) x x) v
      (∑ k, c k • u k) = ∑ k, c k •
        Riemannian.christoffel (leviCivita.chartMetric g x) (extChartAt (𝓡 4) x x) v (u k) := by
    simp only [Riemannian.christoffel, ← map_smul, ← map_sum]
    congr 1
    ext w
    simp only [Riemannian.christoffelLower, map_sum, map_smul, _root_.smul_apply,
      _root_.sum_apply, _root_.add_apply, _root_.sub_apply, ContinuousLinearMap.flip_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hD : S.cliffordDeriv i x v (∑ k, c k • u k) = ∑ k, c k • S.cliffordDeriv i x v (u k) := by
    ext a b
    simp only [cliffordDeriv, cliffordInChart_sum, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.of_apply]
    have hu' := (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      ((S.differentiableAt_cliffordInChart hx (u k) a b).hasFDerivAt.const_smul (c k))).fderiv
    simp only [Pi.smul_apply] at hu'
    refine (DFunLike.congr_fun hu' v).trans ?_
    simp
  simp only [spinConnectionRHS, hD, smul_sub, Finset.sum_sub_distrib]
  congr 1
  erw [hΓ]
  exact (map_sum (S.clifford i x) _ _).trans
    (Finset.sum_congr rfl fun k _ => LinearMap.map_smul _ _ _)

/-- The right hand side is linear in the direction. -/
theorem spinConnectionRHS_add_smul {i : S.Index} (x : M) (v v' : E4) (c : ℝ) (u : E4) :
    S.spinConnectionRHS i x (c • v + v') u =
      c • S.spinConnectionRHS i x v u + S.spinConnectionRHS i x v' u := by
  have hΓ : Riemannian.christoffel (leviCivita.chartMetric g x) (extChartAt (𝓡 4) x x)
      (c • v + v') u = c •
        Riemannian.christoffel (leviCivita.chartMetric g x) (extChartAt (𝓡 4) x x) v u +
      Riemannian.christoffel (leviCivita.chartMetric g x) (extChartAt (𝓡 4) x x) v' u := by
    simp only [Riemannian.christoffel, ← map_smul, ← map_add]
    congr 1
    ext w
    simp only [Riemannian.christoffelLower, map_add, map_smul, _root_.smul_apply,
      _root_.add_apply, _root_.sub_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
    ring
  have hD : S.cliffordDeriv i x (c • v + v') u =
      c • S.cliffordDeriv i x v u + S.cliffordDeriv i x v' u := by
    ext a b
    simp [cliffordDeriv]
  simp only [spinConnectionRHS, hD]
  erw [hΓ, map_add, map_smul]
  module

namespace DeterminantConnection

variable {S} (A : DeterminantConnection S)

/-- Two matrices solve the equations of the spin connection of `A` in the direction `v`. -/
def SolvesAt (i : S.Index) (x : M) (v : E4) (p : Matrix (Fin 2) (Fin 2) ℂ ×
    Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  p.1ᴴ = -p.1 ∧ p.2ᴴ = -p.2 ∧ p.1.trace = Complex.I * (A.form i x ![v] : ℂ) ∧
    ∀ u : E4, p.2 * S.clifford i x u - S.clifford i x u * p.1 = S.spinConnectionRHS i x v u

/-- In each direction the equations have exactly one solution. -/
theorem existsUnique_solvesAt {i : S.Index} {x : M} (hx : x ∈ S.baseSet i) (v : E4) :
    ∃! p, A.SolvesAt i x v p := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x) := ⟨g.toRiemannianMetric⟩
  have h4 : finrank ℝ (TangentSpace (𝓡 4) x) = 4 := finrank_euclideanSpace_fin
  let ox : _root_.Orientation ℝ (TangentSpace (𝓡 4) x) (Fin 4) :=
    _root_.Orientation.reindex ℝ _ (finCongr finrank_euclideanSpace_fin) (o.toFun x)
  let e := ox.finOrthonormalBasis (by norm_num) h4
  have hon : ∀ k l, g.inner x (e k) (e l) = if k = l then 1 else 0 := fun k l =>
    orthonormal_iff_ite.1 e.orthonormal k l
  have hpos : (e.toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      o.toFun x := by
    rw [Basis.orientation_reindex, Orientation.finOrthonormalBasis_orientation]
    exact (_root_.Orientation.reindex ℝ _
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)))).symm_apply_apply (o.toFun x)
  have hP : Matrix.IsCliffordFrameFour fun k => S.clifford i x (e k) := by
    refine ⟨fun k l => ?_, ?_⟩
    · rw [S.conjTranspose_clifford_mul_add hx, hon]
      split_ifs <;> simp [two_smul, one_add_one_eq_two]
    · simpa using S.clifford_orientation i x hx e.toBasis (by simpa using hon) hpos
  obtain ⟨p, hp, hu⟩ := Matrix.existsUnique_cliffordFrame hP
    (fun k => S.spinConnectionRHS i x v (e k)) (fun a b => S.spinConnectionRHS_rel hx v _ _)
    (Complex.I * (A.form i x ![v] : ℂ)) (by simp)
  refine ⟨p, ⟨hp.1, hp.2.1, hp.2.2.1, fun u => ?_⟩,
    fun q hq => hu q ⟨hq.1, hq.2.1, hq.2.2.1, fun k => hq.2.2.2 _⟩⟩
  obtain ⟨c, f, hf, hsum⟩ : ∃ (c : Fin 4 → ℝ) (f : Fin 4 → E4), (∀ k, f k = e k) ∧
      u = ∑ k, c k • f k :=
    ⟨fun k => e.repr (show TangentSpace (𝓡 4) x from u) k, fun k => e k, fun _ => rfl,
      (e.sum_repr (show TangentSpace (𝓡 4) x from u)).symm⟩
  rw [hsum, S.spinConnectionRHS_sum hx]
  erw [map_sum]
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  erw [map_smul]
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, hf k]
  exact congrArg _ (hp.2.2.2 k)

/-- The spin connection at a point is the solution of the equations in each direction. -/
theorem isSpinConnectionAt_iff {i : S.Index} {x : M} (hx : x ∈ S.baseSet i)
    (ωp ωm : TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) :
    A.IsSpinConnectionAt i x ωp ωm ↔ ∀ v, A.SolvesAt i x v (ωp v, ωm v) := by
  refine ⟨fun h v => ⟨(h.1 v).1, (h.1 v).2.1, (h.1 v).2.2, fun u => ?_⟩, fun h => ?_⟩
  · ext a b
    have h' := h.2 (chartExtend x u) (contMDiffAt_chartExtend x u) v a b
    have hC : fderiv ℝ (leviCivita.chartField (chartExtend x u) x) (extChartAt (𝓡 4) x x) v = 0 := by
      have hev : leviCivita.chartField (chartExtend x u) x =ᶠ[𝓝 (extChartAt (𝓡 4) x x)]
          fun _ => u := by
        filter_upwards [(isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)] with z hz
        have hs := (extChartAt (𝓡 4) x).map_target hz
        exact (tangentCoordChange_comp ⟨⟨hs, mem_extChartAt_source _⟩, hs⟩).trans
          (tangentCoordChange_self hs)
      rw [hev.fderiv_eq]
      simp
    rw [S.mfderiv_clifford_apply hx (contMDiffAt_chartExtend x u) v a b] at h'
    simp only [leviCivita, chartExtend_self] at h'
    erw [hC, zero_add, map_zero] at h'
    simp only [spinConnectionRHS, Matrix.sub_apply, Matrix.zero_apply] at h' ⊢
    linear_combination h'
  · refine ⟨fun v => ⟨(h v).1, (h v).2.1, (h v).2.2.1⟩, fun Y hY v a b => ?_⟩
    rw [S.mfderiv_clifford_apply hx hY v a b]
    have he := congrFun (congrFun ((h v).2.2.2 (Y x)) a) b
    simp only [spinConnectionRHS, Matrix.sub_apply] at he
    simp only [leviCivita]
    erw [map_add]
    rw [Matrix.add_apply, Matrix.sub_apply]
    linear_combination he

/-- **The spin connection exists and is unique**: at every point of a frame exactly one pair of
families of matrices is the spin connection of `A` there. -/
theorem existsUnique_isSpinConnectionAt {i : S.Index} {x : M} (hx : x ∈ S.baseSet i) :
    ∃! p : (TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ×
        (TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ),
      A.IsSpinConnectionAt i x p.1 p.2 := by
  choose p hp hu using fun v : E4 => A.existsUnique_solvesAt hx v
  have hlin : ∀ (c : ℝ) (v v' : E4), p (c • v + v') = c • p v + p v' := fun c v v' => by
    refine (hu _ _ ⟨?_, ?_, ?_, fun u => ?_⟩).symm
    · simp only [Prod.fst_add, Prod.smul_fst, conjTranspose_add, conjTranspose_smul,
        (hp v).1, (hp v').1, star_trivial]
      module
    · simp only [Prod.snd_add, Prod.smul_snd, conjTranspose_add, conjTranspose_smul,
        (hp v).2.1, (hp v').2.1, star_trivial]
      module
    · simp only [Prod.fst_add, Prod.smul_fst, trace_add, trace_smul, (hp v).2.2.1, (hp v').2.2.1]
      have hf : ∀ w w' : TangentSpace (𝓡 4) x,
          A.form i x ![c • w + w'] = c * A.form i x ![w] + A.form i x ![w'] := fun w w' => by
        have hu' : ∀ u : TangentSpace (𝓡 4) x,
            (![u] : Fin 1 → TangentSpace (𝓡 4) x) = Function.update ![w] 0 u := fun u =>
          funext fun k => by rw [Subsingleton.elim k 0]; simp
        rw [hu' (c • w + w'), ContinuousAlternatingMap.map_update_add,
          ContinuousAlternatingMap.map_update_smul, ← hu', ← hu']
        rfl
      erw [hf]
      simp only [Complex.real_smul]
      push_cast
      ring
    · rw [S.spinConnectionRHS_add_smul, ← (hp v).2.2.2 u, ← (hp v').2.2.2 u]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Matrix.add_mul,
        Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
      module
  let L₀ : E4 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun v => p v
      map_add' := fun v v' => by
        have h := hlin 1 v v'
        rw [one_smul, one_smul] at h
        exact h
      map_smul' := fun c v => by
        have h0 : p (0 : E4) = 0 := by simpa using hlin 1 0 0
        have h := hlin c v 0
        rw [add_zero, h0, add_zero] at h
        exact h }
  let L : TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ := L₀
  refine ⟨(LinearMap.fst ℝ _ _ ∘ₗ L, LinearMap.snd ℝ _ _ ∘ₗ L),
    (A.isSpinConnectionAt_iff hx _ _).2 fun v => hp v, fun q hq => ?_⟩
  have h := fun v => hu v _ ((A.isSpinConnectionAt_iff hx _ _).1 hq v)
  exact Prod.ext (LinearMap.ext fun v => congrArg Prod.fst (h v))
    (LinearMap.ext fun v => congrArg Prod.snd (h v))

end DeterminantConnection

end Manifold.SpincStructureFour
