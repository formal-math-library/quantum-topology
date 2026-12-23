/-
The curvature of the connection on a Hermitian line bundle.
-/
import Canon.Lemmas.Manifold.AlgebraConnection.Curvature
import Canon.Lemmas.Manifold.ChernWeil.LineConnection

/-!
# The curvature of the connection on a Hermitian line bundle

* `Manifold.HermitianLineConnection.apply_of_isCurvature`: the curvature tensor is `-2πi w`, where
  `w` is the curvature form of `Manifold.HermitianLineConnection.HasCurvature`.
-/

open Bundle Module Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.HermitianLineConnection

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {B : HermitianLineConnection I M} {w : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

omit [T2Space M] in
/-- The matrix of the connection in a frame consists of the connection form. -/
theorem connectionMatrix_apply (i : B.Index) (x₀ : M) {y : E}
    (hy : y ∈ ChernWeil.frameDomain (B.core.localTriv i) x₀ I) (v : E) :
    ChernWeil.connectionMatrix B.connection.toCovariantDerivative (B.core.localTriv i)
      (Basis.singleton Unit ℂ) x₀ () () y v =
        Complex.I * (formInChartB I x₀ (B.form i) y ![v] : ℝ) := by
  let t := B.core.localTriv i
  let b := Basis.singleton Unit ℂ
  let q := (extChartAt I x₀).symm y
  let s := ChernWeil.frameSection t b ()
  have hq : q ∈ t.baseSet := hy.2
  have hs : MDifferentiableAt I (I.prod 𝓘(ℝ, ℂ)) (fun y => TotalSpace.mk' ℂ y (s y)) q :=
    ((ChernWeil.contMDiffOn_frameSection t b ()).contMDiffAt
      (t.open_baseSet.mem_nhds hq)).mdifferentiableAt (by simp)
  have h1 : ∀ z ∈ t.baseSet, coordinate i s z = 1 := fun z hz =>
    (congrArg Prod.snd (t.apply_mk_symm hz (b ()))).trans (Basis.singleton_apply Unit ℂ ())
  have h2 : mvfderiv I (coordinate i s) q = 0 := by
    have h3 : coordinate i s =ᶠ[𝓝 q] fun _ => 1 := by
      filter_upwards [t.open_baseSet.mem_nhds hq] with z hz using h1 z hz
    exact h3.mfderiv_eq.trans mfderiv_const
  refine (ChernWeil.connectionForm_apply _ t b x₀ () () hq v).trans ?_
  refine (ChernWeil.frameBasis_repr t b hq _ ()).trans ?_
  refine (Basis.singleton_repr Unit ℂ _ ()).trans ?_
  refine ((localDeriv_eq hs (B.core.mem_baseSet_at q) hq _).symm).trans ?_
  rw [localDeriv_apply, h1 q hq, h2, linearForm_apply, one_mul]
  refine (zero_add _).trans (congrArg (fun r : ℝ => Complex.I * (r : ℂ)) ?_)
  exact congrArg (B.form i q) (funext fun k => by fin_cases k; rfl)

/-- The derivative of the matrix of the connection in a frame. -/
theorem fderiv_connectionMatrix {i : B.Index} {x : M} (hx : x ∈ B.domain i) (u v : E) :
    fderiv ℝ (ChernWeil.connectionMatrix B.connection.toCovariantDerivative (B.core.localTriv i)
      (Basis.singleton Unit ℂ) x () ()) (extChartAt I x x) u v =
        Complex.I * (fderiv ℝ (formInChartB I x (B.form i)) (extChartAt I x x) u ![v] : ℝ) := by
  let t := B.core.localTriv i
  let θ := ChernWeil.connectionMatrix B.connection.toCovariantDerivative t
    (Basis.singleton Unit ℂ) x () ()
  have hD := ChernWeil.isOpen_frameDomain t x (I := I)
  have hy : extChartAt I x x ∈ ChernWeil.frameDomain t x I :=
    ⟨mem_extChartAt_target x, by rw [mem_preimage, extChartAt_to_inv]; exact hx⟩
  have hθ : DifferentiableAt ℝ θ (extChartAt I x x) :=
    ((ChernWeil.contDiffOn_connectionMatrix _ t (Basis.singleton Unit ℂ) x B.connection.contMDiff ()
      ()).contDiffAt (hD.mem_nhds hy)).differentiableAt (by simp)
  have hf : DifferentiableAt ℝ (formInChartB I x (B.form i)) (extChartAt I x x) :=
    ((B.contDiffOn_form i x).contDiffAt (hD.mem_nhds hy)).differentiableAt (by simp)
  have h1 : fderiv ℝ θ (extChartAt I x x) u v =
      fderiv ℝ (fun y => θ y v) (extChartAt I x x) u := by
    rw [fderiv_clm_apply hθ (differentiableAt_const v)]
    simp
  have h2 : (fun y => θ y v) =ᶠ[𝓝 (extChartAt I x x)]
      fun y => Complex.I * (formInChartB I x (B.form i) y ![v] : ℝ) := by
    filter_upwards [hD.mem_nhds hy] with y hy using connectionMatrix_apply i x hy v
  rw [h1, h2.fderiv_eq]
  let L : (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp
    (Complex.ofRealCLM.comp (ContinuousAlternatingMap.apply ℝ E ℝ ![v]))
  exact congrArg (fun L => L u) (L.hasFDerivAt.comp _ hf.hasFDerivAt).fderiv

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The derivative of a connection form. -/
theorem extDeriv_form_apply {i : B.Index} {x : M} (hx : x ∈ B.domain i) (u v : E) :
    extDeriv I (B.form i) x ![u, v] =
      fderiv ℝ (formInChartB I x (B.form i)) (extChartAt I x x) u ![v] -
        fderiv ℝ (formInChartB I x (B.form i)) (extChartAt I x x) v ![u] := by
  have hf : DifferentiableWithinAt ℝ (formInChartB I x (B.form i)) (range I) (extChartAt I x x) :=
    (B.contDiffWithinAt_form hx).differentiableWithinAt (by simp)
  have huniq : UniqueDiffWithinAt ℝ (range I) (extChartAt I x x) := by
    rw [extChartAt_coe]
    exact ModelWithCorners.uniqueDiffWithinAt_image I
  refine (extDerivWithin_apply_two hf huniq u v).trans ?_
  rw [I.range_eq_univ, fderivWithin_univ]

/-- **The curvature** of the connection. -/
theorem apply_of_isCurvature (hw : B.HasCurvature w)
    {K : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (B.core.Fiber x →L[ℂ] B.core.Fiber x)}
    (hK : ChernWeil.IsCurvature B.connection.toCovariantDerivative K) (x : M) (u v : E)
    (z : B.core.Fiber x) :
    K x ![u, v] z = (-(2 * Real.pi) * Complex.I * (w x ![u, v] : ℝ) : ℂ) • z := by
  have hx := B.core.mem_baseSet_at x
  set i := B.core.indexAt x
  let t := B.core.localTriv i
  let b := Basis.singleton Unit ℂ
  let e := ChernWeil.frameBasis t b (q := x) hx
  have hc : ∀ u : E, tangentCoordChange I x x x u = u := fun u =>
    tangentCoordChange_self (I := I) (mem_extChartAt_source x)
  have h := ChernWeil.repr_apply_frameSection B.connection.hasLeibniz B.connection.contMDiff hK t b
    (x₀ := x) (mem_extChartAt_source x) hx () () u v
  have hd : ChernWeil.curvatureEntry (ChernWeil.connectionMatrix B.connection.toCovariantDerivative
        t b x) ((), ()) (extChartAt I x x) u v - ChernWeil.curvatureEntry
          (ChernWeil.connectionMatrix B.connection.toCovariantDerivative t b x) ((), ())
            (extChartAt I x x) v u = -(2 * Real.pi) * Complex.I * (w x ![u, v] : ℝ) := by
    simp only [ChernWeil.curvatureEntry, Fintype.sum_unique]
    rw [fderiv_connectionMatrix hx, fderiv_connectionMatrix hx]
    have h2 : fderiv ℝ (formInChartB I x (B.form i)) (extChartAt I x x) u ![v] -
        fderiv ℝ (formInChartB I x (B.form i)) (extChartAt I x x) v ![u] =
          -((2 * Real.pi) * w x ![u, v]) :=
      (extDeriv_form_apply hx u v).symm.trans (congrArg (fun a => a ![u, v]) (hw i x hx))
    have h3 := congrArg Complex.ofReal h2
    push_cast at h3
    linear_combination Complex.I * h3
  have he : K x ![u, v] (e ()) = (-(2 * Real.pi) * Complex.I * (w x ![u, v] : ℝ) : ℂ) • e () := by
    have h4 := e.sum_repr (K x ![u, v] (e ()))
    rw [Fintype.sum_unique] at h4
    rw [← h4]
    refine congrArg (· • e ()) (Eq.trans ?_ (h.trans hd))
    change _ = e.repr (K x ![tangentCoordChange I x x x u, tangentCoordChange I x x x v] (e ())) ()
    rw [hc, hc]
  have hz := e.sum_repr z
  rw [Fintype.sum_unique] at hz
  rw [← hz, map_smul]
  refine (congrArg (e.repr z () • ·) he).trans ?_
  rw [smul_comm]

end Manifold.HermitianLineConnection
