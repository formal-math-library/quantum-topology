/-
The torus as a surface over the half-plane.
-/
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.TopologicalFour.Tower.CoreGrope
import Canon.Manifold.ModelChangeEuclidean
import Canon.Surface.Torus

/-!
# The torus as the surface of a sheet

Sheets are surfaces over the half-plane.  `TopologicalFour.TorusSurface` is `Circle × Circle`
charted in this way, and a tube over `Circle × Circle` gives a sheet on it.

## Main definitions

* `TopologicalFour.TorusSurface`, `TopologicalFour.torusCoord`: the surface and its coordinates.
* `TopologicalFour.Sheet.torus`: the sheet of a tube over the torus.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace TopologicalFour

/-- A pair of points of the line as a point of the plane. -/
def pairPlane : ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) ≃ₜ
    EuclideanSpace ℝ (Fin 2) where
  toFun p := !₂[p.1 0, p.2 0]
  invFun a := (!₂[a 0], !₂[a 1])
  left_inv p := Prod.ext (by ext i; simp [Subsingleton.elim i 0])
    (by ext i; simp [Subsingleton.elim i 0])
  right_inv a := by ext i; fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem contMDiffOn_pairPlane :
    ContMDiffOn ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ pairPlane.toOpenPartialHomeomorph
      pairPlane.toOpenPartialHomeomorph.source := by
  refine Manifold.contMDiffOn_of_model_eq (U := univ)
    (Φ := fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) => !₂[p.1 0, p.2 0])
    pairPlane.continuous.continuousOn ?_ (subset_univ _) fun x _ => rfl
  refine ContDiff.contDiffOn (contDiff_piLp' 2 fun i => ?_)
  fin_cases i
  · exact (contDiff_piLp_apply 2 (i := (0 : Fin 1))).comp contDiff_fst
  · exact (contDiff_piLp_apply 2 (i := (0 : Fin 1))).comp contDiff_snd

theorem contMDiffOn_pairPlane_symm :
    ContMDiffOn (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ pairPlane.toOpenPartialHomeomorph.symm
      pairPlane.toOpenPartialHomeomorph.target := by
  refine Manifold.contMDiffOn_of_model_eq (U := univ)
    (Φ := fun a : EuclideanSpace ℝ (Fin 2) =>
      ((!₂[a 0] : EuclideanSpace ℝ (Fin 1)), (!₂[a 1] : EuclideanSpace ℝ (Fin 1))))
    pairPlane.symm.continuous.continuousOn ?_ (subset_univ _) fun x _ => rfl
  refine ContDiff.contDiffOn (ContDiff.prodMk ?_ ?_) <;> refine contDiff_piLp' 2 fun i => ?_
  · fin_cases i
    exact contDiff_piLp_apply (𝕜 := ℝ) 2 (i := (0 : Fin 2))
  · fin_cases i
    exact contDiff_piLp_apply (𝕜 := ℝ) 2 (i := (1 : Fin 2))

theorem chartAt_mem_source_pairPlane (x : Circle × Circle) :
    chartAt (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) x x ∈
      pairPlane.toOpenPartialHomeomorph.source :=
  mem_univ _

/-- The torus charted over the plane. -/
abbrev PlanarTorus : Type :=
  Manifold.ModelChange pairPlane.toOpenPartialHomeomorph (Circle × Circle)
    chartAt_mem_source_pairPlane

instance : IsManifold (𝓡 2) ∞ PlanarTorus :=
  Manifold.ModelChange.isManifold ((𝓡 1).prod (𝓡 1)) (𝓡 2) contMDiffOn_pairPlane
    contMDiffOn_pairPlane_symm _ _

/-- The torus charted over the half-plane. -/
abbrev TorusSurface : Type := Manifold.OverHalfSpace 2 PlanarTorus

/-- The coordinates of the torus. -/
def torusCoord : (Circle × Circle) ≃ₘ⟮(𝓡 1).prod (𝓡 1), 𝓡∂ 2⟯ TorusSurface :=
  (Manifold.ModelChange.diffeomorph ((𝓡 1).prod (𝓡 1)) (𝓡 2) contMDiffOn_pairPlane
    contMDiffOn_pairPlane_symm (Circle × Circle) chartAt_mem_source_pairPlane).trans
      (Manifold.OverHalfSpace.diffeomorph 2 PlanarTorus ∞)

/-- It is a torus. -/
theorem nonempty_compactOriented_torusSurface :
    Nonempty (Surface.CompactOriented TorusSurface 1 0) := by
  obtain ⟨o, -, -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph (by simp)
    Surface.torusOrientation torusCoord
  exact ⟨⟨o, Surface.isOfType_torus.of_homeomorph torusCoord.toHomeomorph⟩⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M]

/-- The sheet of a tube over the torus. -/
def Sheet.torus (t : (Circle × Circle) × EuclideanSpace ℝ (Fin 2) → M)
    (ht : ContMDiff (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) (𝓡∂ 4) ∞ t)
    (ht' : ∀ p, Function.Injective (mfderiv (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) (𝓡∂ 4) t p)) :
    Sheet M where
  carrier := TorusSurface
  tube p := t (torusCoord.symm p.1, p.2)
  contMDiff_tube := ht.comp (torusCoord.symm.contMDiff.prodMap contMDiff_id)
  injective_mfderiv_tube p := by
    let Φ := torusCoord.symm.prodCongr (Diffeomorph.refl (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ∞)
    change Function.Injective (mfderiv _ _ (t ∘ Φ) p)
    rw [mfderiv_comp p (ht.mdifferentiableAt (by simp)) (Φ.mdifferentiable (by simp) p)]
    exact (ht' _).comp (Φ.mfderivToContinuousLinearEquiv (by simp) p).injective

theorem Sheet.torus_core (t : (Circle × Circle) × EuclideanSpace ℝ (Fin 2) → M) (ht) (ht')
    (x : Circle × Circle) : (Sheet.torus t ht ht').core (torusCoord x) = t (x, 0) :=
  congrArg (fun y => t (y, 0)) (torusCoord.symm_apply_apply x)

end TopologicalFour
