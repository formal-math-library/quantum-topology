/-
Frames with connection forms and line bundles with unitary connection are the same.
-/
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Criterion
import Canon.Lemmas.Manifold.HermitianLineConnection.OfVectorBundle
import Canon.Lemmas.Manifold.HermitianLineConnection.VectorBundle

/-!
# Hermitian line bundles with unitary connection

A `Manifold.HermitianLineConnection` lists lines, unit frames `e_i` and real one-forms `θ_i`.  It
describes a complex line bundle with a Hermitian metric and a unitary connection `∇` on these lines
if the frames are smooth and `∇ e_i = √-1 θ_i ⊗ e_i`.

* `Manifold.HermitianLineConnection.Describes`: the frames and forms are those of a bundle.
* `Manifold.HermitianLineConnection.exists_describes`: they always are those of some bundle.
* `Manifold.PrequantumConnection.exists_describes`: every bundle has such frames and forms.
-/

open Bundle Set
open scoped Manifold ContDiff Topology InnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E H M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The frames `e_i` and the forms `θ_i` are those of the line bundle `V` with its metric and the
unitary connection `∇ = D`: under the isometries `e` of the lines the frames are smooth sections,
and `∇ e_i = √-1 θ_i ⊗ e_i`. -/
def HermitianLineConnection.Describes {V : M → Type} [TopologicalSpace (TotalSpace ℂ V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)] [FiberBundle ℂ V]
    [VectorBundle ℝ ℂ V] [ContMDiffVectorBundle ∞ ℂ V I]
    {Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (B : HermitianLineConnection I M) (D : PrequantumConnection I V Ω)
    (e : ∀ x, B.Line x ≃ₗᵢ[ℂ] V x) : Prop :=
  ∀ i, ∀ x ∈ B.domain i,
    ContMDiffAt I (I.prod 𝓘(ℝ, ℂ)) ∞ (fun y => TotalSpace.mk' ℂ y (e y (B.frame i y))) x ∧
    ∀ v, D.cov (fun y => e y (B.frame i y)) x v =
      (Complex.I * (B.form i x ![v] : ℝ)) • e x (B.frame i x)

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

/-- **Every line bundle with unitary connection has frames and connection forms.** -/
theorem PrequantumConnection.exists_describes {V : M → Type} [TopologicalSpace (TotalSpace ℂ V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)] [FiberBundle ℂ V]
    [VectorBundle ℝ ℂ V] [ContMDiffVectorBundle ∞ ℂ V I]
    {Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (D : PrequantumConnection I V Ω) :
    ∃ (B : HermitianLineConnection I M) (e : ∀ x, B.Line x ≃ₗᵢ[ℂ] V x), B.Describes D e :=
  ⟨D.lineConnection, fun x => .refl ℂ (V x), fun σ x hx =>
    ⟨σ.2 x, fun v => cov_eq_smul σ.2 (mem_interior_iff_mem_nhds.1 hx) v⟩⟩

namespace HermitianLineConnection

variable (B : HermitianLineConnection I M)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- The lines are the fibres of the vector bundle, a frame going to its coordinate. -/
theorem exists_isometry (x : M) : ∃ e : B.Line x ≃ₗᵢ[ℂ] B.HermitianFiber x,
    ∀ i, e (B.frame i x) = B.transition i (B.core.indexAt x) x := by
  have hx := B.core.mem_baseSet_at x
  let f := LinearIsometry.toSpanSingleton ℂ (B.Line x) (B.norm_frame _ x hx)
  let e : ℂ ≃ₗᵢ[ℂ] B.Line x := .ofSurjective f fun u =>
    ⟨_, inner_smul_eq_of_finrank_eq_one (B.finrank_line x) (B.norm_frame _ x hx) u⟩
  refine ⟨e.symm, fun i => e.symm_apply_eq.2 (frame_eq_transition_smul hx)⟩

/-- **The frames and forms always are those of a line bundle with unitary connection.** -/
theorem exists_describes :
    ∃ (V : M → Type) (_ : TopologicalSpace (TotalSpace ℂ V)) (_ : ∀ x, NormedAddCommGroup (V x))
      (_ : ∀ x, InnerProductSpace ℂ (V x)) (_ : FiberBundle ℂ V) (_ : VectorBundle ℝ ℂ V)
      (_ : ContMDiffVectorBundle ∞ ℂ V I)
      (Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      (D : PrequantumConnection I V Ω) (e : ∀ x, B.Line x ≃ₗᵢ[ℂ] V x), B.Describes D e := by
  obtain ⟨w, hw⟩ := B.exists_hasCurvature
  choose e he using B.exists_isometry
  have h0 (s : E [⋀^Fin 2]→L[ℝ] ℝ) :
      ∃ β : E →L[ℝ] E →L[ℝ] ℝ, ∀ u v, s ![u, v] = β u v / (2 * Real.pi) :=
    ⟨LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
      ((2 * Real.pi) • s.toBilin)), fun u v => by
        rw [eq_div_iff (by positivity), mul_comm]
        rfl⟩
  choose Ω hΩ using fun x => h0 (w x)
  refine ⟨_, _, _, _, _, _, _, Ω, prequantumConnection hw hΩ, e, fun i x hx => ?_⟩
  let σ (y : M) : B.HermitianFiber y := e y (B.frame i y)
  have h1 : coordinate (B := B) i σ =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [(B.isOpen_domain i).mem_nhds hx] with y hy
    change B.transition (B.core.indexAt y) i y * (show ℂ from e y (B.frame i y)) = 1
    rw [he, transition_mul (B.core.mem_baseSet_at y), transition_self hy]
  have hσ : ContMDiffAt I (I.prod 𝓘(ℝ, ℂ)) ∞ (fun y => TotalSpace.mk' ℂ y (σ y)) x :=
    ((B.core.localTriv i).contMDiffAt_section_iff hx).2
      (contMDiffAt_const.congr_of_eventuallyEq h1)
  refine ⟨hσ, fun v => ?_⟩
  have h2 : mvfderiv I (coordinate (B := B) i σ) x v = 0 :=
    congrArg (fun T : E →L[ℝ] ℂ => T v) (h1.mfderiv_eq.trans mfderiv_const)
  have h3 : localDeriv (B := B) i σ x v = Complex.I * (B.form i x ![v] : ℝ) :=
    (localDeriv_apply v).trans ((congrArg₂ (· + · * linearForm i x v) h2 h1.self_of_nhds).trans
      (by simp [linearForm_apply]))
  exact (localDeriv_eq (hσ.mdifferentiableAt (by simp)) hx (B.core.mem_baseSet_at x) v).trans
    ((congrArg (B.transition i _ x * ·) h3).trans
      ((mul_comm _ _).trans (congrArg (fun z : ℂ => _ * z) (he x i).symm)))

end HermitianLineConnection

end Manifold
