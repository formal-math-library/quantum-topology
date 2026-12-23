/-
Maps of a chain of tori given on each piece by an affine map of the turns.
-/
import Canon.Lemmas.Topology.TorusChain.PieceCover
import Canon.Lemmas.Topology.TorusChain.TorusOne

/-!
# Maps of a chain of tori with affine lifts

A map of `StandardSurface.ChainSpace g` which on each piece is a map of the flat torus with the
lift `u ↦ M u + m`, followed by a piece, is smooth; it preserves the orientation when
`0 < det M`.
-/

open Set Real Topology Filter Manifold StandardSurface LagrangianTorusModel
open StandardSurface.TorusChain.Atlas StandardSurface.TorusChain.Smooth
open StandardSurface.TorusChain.Orient
open scoped Manifold ContDiff

noncomputable section

namespace StandardSurface.TorusChain.PieceLift

attribute [local instance] LagrangianTorusModel.fact_period_pos
  LagrangianTorusModel.translationCharts LagrangianTorusModel.isManifold_translationCharts

/-- Every point of the flat torus has turns. -/
theorem exists_proj_eq (y : Y2) : ∃ u, proj u = y := by
  refine ⟨turn (Complex.arg ((toY2.symm y).1 : ℂ), Complex.arg ((toY2.symm y).2 : ℂ)), ?_⟩
  rw [← toY2_exp, Circle.exp_arg, Circle.exp_arg, Prod.mk.eta, Homeomorph.apply_symm_apply]

variable {g : ℕ} {f : ChainSpace g → ChainSpace g} (σ : Idx g → Idx g) (φ : Y2 → Y2)
  (M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (m : EuclideanSpace ℝ (Fin 2))
  (hφ : ∀ u, φ (proj u) = proj (M u + m))
  (hf : ∀ (k : Idx g) (x : ChainSpace g), x ∈ (P k).source →
    φ (P k x) ∈ (P (σ k)).target ∧ f x = (P (σ k)).symm (φ (P k x)))

include hφ hf in
/-- A map with affine lifts on the pieces is smooth. -/
theorem contMDiff_of_lift : ContMDiff (𝓡 2) (𝓡 2) ∞ f := by
  have hs : ContMDiff (𝓡 2) (𝓡 2) ∞ φ := by
    intro y
    obtain ⟨u, rfl⟩ := exists_proj_eq y
    refine ((contMDiffOn_of_lift isOpen_univ (L := fun v => M v + m)
      (M.contDiff.add contDiff_const).contDiffOn fun v _ => hφ v).contMDiffAt ?_)
    refine mem_of_superset univ_mem fun z _ => ?_
    obtain ⟨v, rfl⟩ := exists_proj_eq z
    exact mem_image_of_mem _ (mem_univ v)
  intro x
  set k := pieceIdx x
  have hx : x ∈ (P k).source := mem_piece_source pieceEmb' x
  have h1 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (P k) x :=
    (One.contMDiffOn_piece k).contMDiffAt ((P k).open_source.mem_nhds hx)
  have h2 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (P (σ k)).symm (φ (P k x)) :=
    (One.contMDiffOn_piece_symm (σ k)).contMDiffAt
      ((P (σ k)).open_target.mem_nhds (hf k x hx).1)
  refine ((h2.comp x ((hs _).comp x h1))).congr_of_eventuallyEq ?_
  filter_upwards [(P k).open_source.mem_nhds hx] with z hz
  exact (hf k z hz).2

include hφ hf in
/-- A map with affine lifts of positive determinant on the pieces has positive Jacobian. -/
theorem preservesAt_of_lift
    (hM : 0 < LinearMap.det (M : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))
    (x : ChainSpace g) : (chartOrientation g).PreservesAt (chartOrientation g) f x := by
  set k := pieceIdx x
  have hx : x ∈ (P k).source := mem_piece_source pieceEmb' x
  have hcov : ∀ v ∈ PieceCover.coverDom k, M v + m ∈ PieceCover.coverDom (σ k) ∧
      f (PieceCover.cover k v) = PieceCover.cover (σ k) (M v + m) := fun v hv => by
    have h := hf k _ ((P k).map_target hv)
    rw [(P k).right_inv hv, hφ] at h
    exact h
  obtain ⟨u, hu0⟩ := exists_proj_eq (P k x)
  have hu : u ∈ PieceCover.coverDom k := by
    change proj u ∈ (P k).target
    rw [hu0]
    exact (P k).map_source hx
  have hxu : PieceCover.cover k u = x := by
    change (P k).symm (proj u) = x
    rw [hu0, (P k).left_inv hx]
  obtain ⟨D₁, hD₁, hdet₁⟩ := PieceCover.hasMFDerivAt_cover k hu
  obtain ⟨D₂, hD₂, hdet₂⟩ := PieceCover.hasMFDerivAt_cover (σ k) (hcov u hu).1
  have hT : HasMFDerivAt (𝓡 2) (𝓡 2) (fun v : EuclideanSpace ℝ (Fin 2) => M v + m) u M :=
    (M.hasFDerivAt.add_const m).hasMFDerivAt
  have hopen : IsOpen (PieceCover.coverDom k) :=
    (P k).open_target.preimage (contMDiff_proj).continuous
  have hcomp : f ∘ PieceCover.cover k =ᶠ[𝓝 u]
      PieceCover.cover (σ k) ∘ fun v => M v + m := by
    filter_upwards [hopen.mem_nhds hu] with v hv
    exact (hcov v hv).2
  have hmd : HasMFDerivAt (𝓡 2) (𝓡 2) f (PieceCover.cover k u)
      (mfderiv (𝓡 2) (𝓡 2) f (PieceCover.cover k u)) :=
    ((contMDiff_of_lift σ φ M m hφ hf _).mdifferentiableAt (by simp)).hasMFDerivAt
  have heq := hasMFDerivAt_unique ((hmd.comp u hD₁).congr_of_eventuallyEq hcomp.symm)
    (hD₂.comp u hT)
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡 2) f (PieceCover.cover k u)
  have hlin : (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ₗ
      (D₁ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      (D₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ₗ
        (M : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    LinearMap.ext fun v => DFunLike.congr_fun heq v
  have hpos : 0 < LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    have h := congrArg LinearMap.det hlin
    rw [LinearMap.det_comp, LinearMap.det_comp] at h
    exact (pos_iff_pos_of_mul_pos (h.symm ▸ mul_pos hdet₂ hM)).2 hdet₁
  rw [← hxu]
  refine Manifold.Orientation.preservesAt_of_basis_det_pos finrank_euclideanSpace_fin
    finrank_euclideanSpace_fin std2 std2 rfl rfl ?_
  have h := std2.det_comp (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) std2
  rw [std2.det_self, mul_one] at h
  exact lt_of_lt_of_eq hpos h.symm

end StandardSurface.TorusChain.PieceLift
