import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.CollarChart
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SaddleExtension
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local

/-!
# The foot of a point on the middle surface

Off both graphs a point of the manifold is the translate of one point of the middle surface, its
foot. The foot is smooth and constant on orbits, and read in a linear chart at a zero the kernel
of its differential is spanned by the linear field.

## Main definitions and results

* `HeegaardFlow.MiddleSurface.coords`, `HeegaardFlow.MiddleSurface.foot`: the inverse of the
  collar and its first component;
* `HeegaardFlow.MiddleSurface.foot_eq_iff`: points have one foot if they lie on one orbit;
* `HeegaardFlow.MiddleSurface.exists_smul_of_differential_chartFoot_eq_zero`: the kernel.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.HeegaardFlow.MiddleSurface

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)

/-- The inverse of the collar on its range. -/
def coords (x : M.carrier) : m.surface.carrier × ℝ :=
  haveI := m.connectedSpace
  invFun m.collar x

/-- The point of the middle surface on the orbit of a point off both graphs. -/
def foot (x : M.carrier) : m.surface.carrier := (m.coords x).1

/-- The coordinates undo the collar. -/
@[simp]
theorem coords_collar (z : m.surface.carrier × ℝ) : m.coords (m.collar z) = z :=
  haveI := m.connectedSpace
  leftInverse_invFun m.injective z

/-- The collar undoes the coordinates off both graphs. -/
theorem collar_coords {x : M.carrier} (hx : x ∈ range m.collar) :
    m.collar (m.coords x) = x :=
  haveI := m.connectedSpace
  invFun_eq hx

/-- The range of the collar is the complement of both graphs. -/
theorem mem_range_iff {x : M.carrier} :
    x ∈ range m.collar ↔ x ∉ H.lowGraph ∧ x ∉ H.highGraph := by
  rw [m.range_eq, mem_compl_iff, mem_union, not_or]

/-- The coordinates are smooth off both graphs. -/
theorem contMDiffAt_coords {x : M.carrier} (hx : x ∈ range m.collar) :
    ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) ∞ m.coords x := by
  have := m.connectedSpace
  exact (m.isLocalDiffeomorph.toPartialDiffeomorphOfInjective m.injective).contMDiffOn_invFun
    |>.contMDiffAt (m.isLocalDiffeomorph.isOpen_range.mem_nhds hx)

/-- The flow translates the second coordinate. -/
theorem coords_flow {x : M.carrier} (hx : x ∈ range m.collar) (t : ℝ) :
    m.coords (H.flow t x) = (m.foot x, t + (m.coords x).2) := by
  conv_lhs => rw [← m.collar_coords hx]
  rw [m.flow_collar, coords_collar]
  rfl

/-- The complement of both graphs is invariant. -/
theorem flow_mem_range {x : M.carrier} (hx : x ∈ range m.collar) (t : ℝ) :
    H.flow t x ∈ range m.collar := by
  obtain ⟨z, rfl⟩ := hx
  exact ⟨_, (m.flow_collar z.1 z.2 t).symm⟩

/-- The foot is constant on orbits. -/
theorem foot_flow {x : M.carrier} (hx : x ∈ range m.collar) (t : ℝ) :
    m.foot (H.flow t x) = m.foot x := by
  rw [foot, m.coords_flow hx]

/-- Two points off the graphs have one foot exactly when they lie on one orbit. -/
theorem foot_eq_iff {x y : M.carrier} (hx : x ∈ range m.collar) (hy : y ∈ range m.collar) :
    m.foot x = m.foot y ↔ ∃ t, H.flow t x = y := by
  refine ⟨fun h => ⟨(m.coords y).2 - (m.coords x).2, ?_⟩, fun ⟨t, e⟩ => e ▸ (m.foot_flow hx t).symm⟩
  rw [(congrArg (H.flow _) (m.collar_coords hx)).symm, m.flow_collar, sub_add_cancel,
    show (m.coords x).1 = (m.coords y).1 from h, Prod.mk.eta, m.collar_coords hy]

/-- The point of the collar over a foot at time zero is on the orbit. -/
theorem flow_eq_collar_foot {x : M.carrier} (hx : x ∈ range m.collar) :
    H.flow (-(m.coords x).2) x = m.collar (m.foot x, 0) := by
  rw [(congrArg (H.flow _) (m.collar_coords hx)).symm, m.flow_collar, neg_add_cancel]
  rfl

variable {q : M.carrier} {i : ℕ} {φ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))}

/-- The points of a chart off both graphs, in coordinates. -/
def chartDomain (φ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  φ.target ∩ φ.symm ⁻¹' range m.collar

/-- The points of a chart off both graphs form an open set. -/
theorem isOpen_chartDomain : IsOpen (m.chartDomain φ) :=
  φ.isOpen_inter_preimage_symm m.isLocalDiffeomorph.isOpen_range

/-- The foot read in a chart. -/
def chartFoot (φ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3)))
    (y : EuclideanSpace ℝ (Fin 3)) : m.surface.carrier :=
  m.foot (φ.symm y)

/-- The foot read in a smooth chart is smooth. -/
theorem contMDiffAt_chartFoot (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ m.chartDomain φ) :
    ContMDiffAt (𝓡 3) (𝓡 2) ∞ (m.chartFoot φ) y :=
  contMDiffAt_fst.comp y ((m.contMDiffAt_coords hy.2).comp y
    ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_target.mem_nhds hy.1)))

/-- In a linear chart the kernel of the differential of the foot is spanned by the linear
field. -/
theorem exists_smul_of_differential_chartFoot_eq_zero (hc : IsLinearChart H.field q i φ)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ m.chartDomain φ) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : differential (𝓡 3) (𝓡 2) (m.chartFoot φ) y v = 0) : ∃ c : ℝ, v = c • rateMap i y := by
  set g := m.coords ∘ φ.symm
  set x := φ.symm y
  set z := m.coords x
  have hz : m.collar z = x := m.collar_coords hy.2
  have hg : MDifferentiableAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) g y :=
    (((m.contMDiffAt_coords hy.2).comp y ((contMDiffOn_symm_of_mem_maximalAtlas
      hc.mem_atlas).contMDiffAt (φ.open_target.mem_nhds hy.1)))).mdifferentiableAt (by simp)
  have hxs : x ∈ φ.source := φ.map_target hy.1
  have hΦ : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (φ ∘ m.collar) z :=
    (hc.mdifferentiable.mdifferentiableAt (hz.symm ▸ hxs)).comp z
      (m.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp) z)
  -- The collar read in the chart undoes the coordinates.
  have hid : (φ ∘ m.collar) ∘ g =ᶠ[𝓝 y] id := by
    filter_upwards [m.isOpen_chartDomain.mem_nhds hy] with w hw
    change φ (m.collar (m.coords (φ.symm w))) = w
    rw [m.collar_coords hw.2, φ.right_inv hw.1]
  have hcomp : differential (𝓡 3) (𝓡 3) ((φ ∘ m.collar) ∘ g) y v = v := by
    change mfderiv (𝓡 3) (𝓡 3) ((φ ∘ m.collar) ∘ g) y v = v
    rw [hid.mfderiv_eq, mfderiv_id]
    rfl
  rw [differential_comp (f := g) (x := y) hΦ hg] at hcomp
  -- Along the line the collar moves with the field.
  have hline : differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (φ ∘ m.collar) z
      ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) = rateMap i y := by
    have h1 := HasMFDerivAt.comp (0 : ℝ)
      ((show (z.1, (0 : ℝ) + z.2) = z from Prod.ext rfl (zero_add z.2)).symm ▸ hΦ).hasMFDerivAt
      ((hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := 𝓡 2) z.1 (0 : ℝ)).prodMk
        (hasMFDerivAt_iff_hasFDerivAt.2 ((hasDerivAt_id (0 : ℝ)).add_const z.2).hasFDerivAt))
    have h2 := ((hc.mdifferentiable.mdifferentiableAt
      (show H.flow 0 x ∈ φ.source by rwa [H.isFlow.map_zero])).hasMFDerivAt).comp (0 : ℝ)
      (H.isFlow.isIntegralCurve x 0)
    have e : (fun t => φ (H.flow t x)) = fun t : ℝ => (φ ∘ m.collar) (z.1, t + z.2) := by
      funext t
      change φ (H.flow t x) = φ (m.collar (z.1, t + z.2))
      rw [← m.flow_collar z.1 z.2 t, Prod.mk.eta, hz]
    simp only [comp_def] at h1 h2
    rw [e] at h2
    rw [show (z.1, (0 : ℝ) + z.2) = z from Prod.ext rfl (zero_add z.2)] at h1
    have h3 := DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) (1 : ℝ)
    change differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (φ ∘ m.collar) z
      ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ) • (1 : ℝ)) =
      differential (𝓡 3) (𝓡 3) φ (H.flow 0 x) ((1 : ℝ) • H.field (H.flow 0 x)) at h3
    rw [one_smul, one_smul, H.isFlow.map_zero] at h3
    rw [h3]
    ext l
    rw [hc.differential_apply x hxs l, φ.right_inv hy.1]
    rfl
  -- So a vector in the kernel goes to a multiple of the vertical one.
  have hfst : (differential (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) g y v).1 = 0 := by
    have h := DFunLike.congr_fun (differential_comp (f := g) (g := Prod.fst)
      (mdifferentiableAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ))) hg) v
    change differential (𝓡 3) (𝓡 2) (m.chartFoot φ) y v =
      mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 2) Prod.fst (g y)
        (differential (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) g y v) at h
    rw [hv, mfderiv_fst] at h
    exact h.symm
  set c := (differential (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) g y v).2
  refine ⟨c, ?_⟩
  have hsplit : differential (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) g y v =
      c • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) :=
    Prod.ext (by rw [hfst]; simp) (by simp [c])
  rw [← hline, ← map_smul, ← hsplit]
  exact hcomp.symm

end Canon.HeegaardFlow.MiddleSurface
