/-
The end of an open handlebody in a chart of its boundary surface.
-/
import Canon.Lemmas.Manifold3.RayField

/-!
# The end of a handlebody in a chart of the surface

Near a point of its boundary surface the end of an open handlebody is read in a chart of the
surface.

## Main definitions

* `Manifold3.planeEnd k p`: the end `k` in the chart at `p`, with `p` at the origin.
* `Manifold3.planeDomain p`: the coordinates for which this makes sense.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {V : Type} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V]

/-- The coordinates of the chart of the surface at `p`, with `p` at the origin. -/
def planeDomain (p : S) : Set ℂ := {z | chartAt ℂ p p + z ∈ (chartAt ℂ p).target}

/-- The coordinates are an open set. -/
theorem isOpen_planeDomain (p : S) : IsOpen (planeDomain p) :=
  (chartAt ℂ p).open_target.preimage (continuous_const.add continuous_id)

/-- They contain the origin. -/
theorem zero_mem_planeDomain (p : S) : (0 : ℂ) ∈ planeDomain p := by
  simp [planeDomain]

/-- The point of the surface with the coordinate `z`. -/
def surfacePoint (p : S) (z : ℂ) : S := (chartAt ℂ p).symm (chartAt ℂ p p + z)

/-- The end `k` in the chart of the surface at `p`, with `p` at the origin. -/
def planeEnd (k : S × ℝ → V) (p : S) (q : ℂ × ℝ) : V := k (surfacePoint p q.1, q.2)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V] in
/-- If the end is an open embedding, then so is the end in the chart. -/
theorem exists_eq_planeEnd {k : S × ℝ → V} (hk : IsOpenEmbedding k) (p : S) :
    ∃ P : OpenPartialHomeomorph (ℂ × ℝ) V, P.source = planeDomain p ×ˢ univ ∧
      ∀ q, P q = planeEnd k p q := by
  have : Nonempty (S × ℝ) := ⟨(p, 0)⟩
  refine ⟨(((Homeomorph.addLeft (chartAt ℂ p p)).toOpenPartialHomeomorph.trans
    (chartAt ℂ p).symm).prod (OpenPartialHomeomorph.refl ℝ)).trans
      (hk.toOpenPartialHomeomorph k), ?_, fun q => rfl⟩
  ext q
  simp [planeDomain]

variable [IsManifold 𝓘(ℝ, ℂ) ∞ S] {k : S × ℝ → V} {p : S} {z : ℂ} {t : ℝ}
  {e : OpenPartialHomeomorph V (EuclideanSpace ℝ (Fin 3))}

/-- The points depend smoothly on their coordinates. -/
theorem contMDiffAt_surfacePoint (hz : z ∈ planeDomain p) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (surfacePoint p) z :=
  ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := p) (n := ∞)).contMDiffAt
    ((chartAt ℂ p).open_target.mem_nhds hz)).comp z
      (contDiff_const.add contDiff_id).contMDiff.contMDiffAt

/-- The end in the chart is smooth. -/
theorem contMDiffAt_planeEnd (hk : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ k)
    (hz : z ∈ planeDomain p) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (planeEnd k p) (z, t) :=
  (hk.contMDiff (surfacePoint p z, t)).comp (z, t)
    ((contMDiffAt_surfacePoint hz).prodMap contMDiffAt_id)

/-- The derivative of the end in the chart. -/
theorem mfderiv_planeEnd (hk : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ k)
    (hz : z ∈ planeDomain p) (Z : ℂ) (α : ℝ) :
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (planeEnd k p) (z, t) (Z, α) =
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) k (surfacePoint p z, t)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (surfacePoint p) z Z, α) := by
  have hp := (contMDiffAt_surfacePoint hz).mdifferentiableAt (by simp)
  have hkd := (hk (surfacePoint p z, t)).mdifferentiableAt (by simp)
  have e : planeEnd k p = k ∘ Prod.map (surfacePoint p) id := rfl
  rw [e, mfderiv_comp (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (z, t) hkd (hp.prodMap mdifferentiableAt_id),
    mfderiv_prodMap hp mdifferentiableAt_id, mfderiv_id]
  rfl

/-- In a chart of the handlebody the end is smooth. -/
theorem contDiffAt_comp_planeEnd (hk : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ k)
    (hz : z ∈ planeDomain p) (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ V)
    (ht : planeEnd k p (z, t) ∈ e.source) : ContDiffAt ℝ ∞ (e ∘ planeEnd k p) (z, t) := by
  have h := ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds ht)).comp
    (z, t) (contMDiffAt_planeEnd hk hz)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h.contDiffAt

/-- The derivative of the end in a chart of the handlebody. -/
theorem fderiv_comp_planeEnd (hk : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ k)
    (hz : z ∈ planeDomain p) (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ V)
    (ht : planeEnd k p (z, t) ∈ e.source) (v : ℂ × ℝ) :
    fderiv ℝ (e ∘ planeEnd k p) (z, t) v = mfderiv (𝓡 3) (𝓡 3) e (planeEnd k p (z, t))
      (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (planeEnd k p) (z, t) v) := by
  have h := (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds
    ht)).mdifferentiableAt (by simp)).hasMFDerivAt.comp (z, t)
      ((contMDiffAt_planeEnd hk hz).mdifferentiableAt (by simp)).hasMFDerivAt
  have h' := h.2
  simp only [mfld_simps, chartAt_self_eq, Prod.map_id, range_id, PartialEquiv.refl_prod_refl,
    OpenPartialHomeomorph.refl_partialEquiv] at h'
  let L : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (mfderiv (𝓡 3) (𝓡 3) e (planeEnd k p (z, t))).comp
      (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (planeEnd k p) (z, t))
  have hL : HasFDerivWithinAt (e ∘ planeEnd k p) L univ (z, t) := h'
  exact congrArg (fun f : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => f v) hL.hasFDerivAt_of_univ.fderiv

end Manifold3

end
