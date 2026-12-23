/-
On an oriented surface the next side of a face is clockwise of the side before it.
-/
import Canon.Surface.IdealTriangulation.Smooth
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Orientation

/-!
# The corners of a triangulation that is compatible with the orientation

At the corner of a face between the sides `k` and `k + 1`, the distance `s` from the vertex and the
turn `t` about it, from the side `k + 1` at `t = 0` to the side `k` at `t = 1`, are polar
coordinates.  When the triangulation is compatible with the orientation of the surface they are
positively oriented, like the polar coordinates of the oriented plane.  So the turn from the side
`k + 1` to the side `k` is counterclockwise, and the side `k + 1` lies clockwise of the side `k`.

## Main results

* `RefinedNotions.exists_basis_corner`
-/

open Module Set Topology Surface
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions

/-- The vertices of the plane triangle. -/
private def planeVertex : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]

/-- The point of the plane triangle with polar coordinates `r` at the vertex `k + 1`. -/
private def cornerPoint (k : Fin 3) (r : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planeVertex (k + 1) + ((r.1 * r.2) • (planeVertex k - planeVertex (k + 1)) +
    (r.1 * (1 - r.2)) • (planeVertex (k + 2) - planeVertex (k + 1)))

private theorem planeToTriangle_cornerPoint (k : Fin 3) (r : ℝ × ℝ) :
    planeToTriangle (cornerPoint k r) k = r.1 * r.2 ∧
      planeToTriangle (cornerPoint k r) (k + 1) = 1 - r.1 ∧
      planeToTriangle (cornerPoint k r) (k + 2) = r.1 * (1 - r.2) := by
  fin_cases k <;> simp [planeToTriangle, cornerPoint, planeVertex] <;> (ring_nf; try simp)

private theorem planeToTriangle_cornerPoint_pos (k : Fin 3) {r : ℝ × ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) (i : Fin 3) :
    0 < planeToTriangle (cornerPoint k r) i := by
  obtain ⟨h0, h1, h2⟩ := planeToTriangle_cornerPoint k r
  obtain ⟨⟨hs, hs'⟩, ht, ht'⟩ := hr
  have hi : ∀ k i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by decide
  obtain rfl | rfl | rfl := hi k i
  · rw [h0]; positivity
  · rw [h1]; linarith
  · rw [h2]; exact mul_pos hs (by linarith)

/-- The derivative of the polar coordinates. -/
private def cornerDeriv (k : Fin 3) (r : ℝ × ℝ) : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (r.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + r.2 • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (planeVertex k - planeVertex (k + 1)) +
    (r.1 • -ContinuousLinearMap.snd ℝ ℝ ℝ + (1 - r.2) • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (planeVertex (k + 2) - planeVertex (k + 1))

private theorem hasFDerivAt_cornerPoint (k : Fin 3) (r : ℝ × ℝ) :
    HasFDerivAt (cornerPoint k) (cornerDeriv k r) r :=
  (((hasFDerivAt_fst.mul hasFDerivAt_snd).smul_const _).add
    ((hasFDerivAt_fst.mul (hasFDerivAt_snd.const_sub 1)).smul_const _)).const_add _

/-- A linear map of the plane carries the directions of the polar coordinates to a basis with the
orientation that it gives to the standard basis. -/
private theorem exists_basis_comp_cornerDeriv {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (b : Basis (Fin 2) ℝ V) {D : EuclideanSpace ℝ (Fin 2) →L[ℝ] V}
    (hb : ∀ i, b i = D (EuclideanSpace.single i 1)) (k : Fin 3) {r : ℝ × ℝ} (hr : 0 < r.1) :
    ∃ b' : Basis (Fin 2) ℝ V, b' 0 = D.comp (cornerDeriv k r) (1, 0) ∧
      b' 1 = D.comp (cornerDeriv k r) (0, 1) ∧ b'.orientation = b.orientation := by
  have hrepr (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : b.repr (D v) i = v i := by
    have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
      ext j
      fin_cases j <;> simp
    conv_lhs => rw [hv, map_add, map_smul, map_smul, ← hb, ← hb]
    fin_cases i <;> simp
  have hdet : 0 < b.det ![D.comp (cornerDeriv k r) (1, 0), D.comp (cornerDeriv k r) (0, 1)] := by
    rw [b.det_apply, Matrix.det_fin_two]
    simp only [Basis.toMatrix_apply, hrepr, Matrix.cons_val_zero, Matrix.cons_val_one,
      ContinuousLinearMap.comp_apply]
    fin_cases k <;> simp [cornerDeriv, planeVertex] <;> nlinarith
  obtain ⟨h1, h2⟩ := b.is_basis_iff_det.2 (isUnit_iff_ne_zero.2 hdet.ne')
  refine ⟨Basis.mk h1 h2.ge, by simp, by simp, ?_⟩
  rwa [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.coe_mk]

variable {F E : Type*} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {T : IdealTriangulation S F E}

/-- **On the oriented surface the side `k + 1` of a face is clockwise of the side `k`** at their
common vertex.  Let `P (s, t)` be the point of the face `f` with the barycentric coordinates
`s t`, `1 - s`, `s (1 - t)` at the vertices `k`, `k + 1`, `k + 2`: then `s` is the distance from
the vertex `k + 1` and `t` the turn about it, `0` on the side `k + 1` and `1` on the side `k`.  If
the triangulation is compatible with the orientation `o`, the directions in which `s` and `t` grow
form a positively oriented basis, so the turn from the side `k + 1` to the side `k` is
counterclockwise. -/
theorem exists_basis_corner (h : T.IsSmooth I o) (f : F) (k : Fin 3) {P : ℝ × ℝ → S}
    (hP : ∀ (r : ℝ × ℝ) (x : idealTriangle), (x : Fin 3 → ℝ) k = r.1 * r.2 →
      (x : Fin 3 → ℝ) (k + 1) = 1 - r.1 → (x : Fin 3 → ℝ) (k + 2) = r.1 * (1 - r.2) →
      P r = T.faceMap f x)
    {r : ℝ × ℝ} (hr : r ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    ∃ b : Basis (Fin 2) ℝ (TangentSpace I (P r)),
      b 0 = mfderiv 𝓘(ℝ, ℝ × ℝ) I P r (1, 0) ∧ b 1 = mfderiv 𝓘(ℝ, ℝ × ℝ) I P r (0, 1) ∧
      (b.reindex (finCongr h.1.symm)).orientation = o.toFun (P r) := by
  obtain ⟨hd, hg⟩ := h
  obtain ⟨g, hgf, hgs, hgo⟩ := hg f
  have hmem : ∀ᶠ r' in 𝓝 r, P r' = g (cornerPoint k r') := by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hr] with r' hr'
    obtain ⟨h0, h1, h2⟩ := planeToTriangle_cornerPoint k r'
    rw [hgf _ (planeToTriangle_mem_of_pos (planeToTriangle_cornerPoint_pos k hr'))]
    exact hP r' _ h0 h1 h2
  have hn : planeToTriangle ⁻¹' idealTriangle ∈ 𝓝 (cornerPoint k r) :=
    Filter.mem_of_superset
      (isOpen_planeToTriangle_pos.mem_nhds (planeToTriangle_cornerPoint_pos k hr))
      fun p hp => planeToTriangle_mem_of_pos hp
  obtain ⟨b, hb, hbo⟩ := hgo _ (mem_of_mem_nhds hn)
  rw [mfderivWithin_of_mem_nhds hn] at hb
  have hgd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g (cornerPoint k r) :=
    (hgs.contMDiffAt hn).mdifferentiableAt (by simp)
  have hc := (hasFDerivAt_cornerPoint k r).hasMFDerivAt
  have hPd := (hgd.hasMFDerivAt.comp r hc).congr_of_eventuallyEq hmem
  have key : ∀ x, x = g (cornerPoint k r) → ∃ b' : Basis (Fin 2) ℝ (TangentSpace I x),
      b' 0 = (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g (cornerPoint k r)).comp
        (cornerDeriv k r) (1, 0) ∧
      b' 1 = (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g (cornerPoint k r)).comp
        (cornerDeriv k r) (0, 1) ∧
      (b'.reindex (finCongr hd.symm)).orientation = o.toFun x := by
    rintro _ rfl
    obtain ⟨b', h0, h1, h2⟩ := exists_basis_comp_cornerDeriv b hb k hr.1.1
    refine ⟨b', h0, h1, ?_⟩
    rw [← hbo, Basis.orientation_reindex, Basis.orientation_reindex, h2]
  obtain ⟨b', h0, h1, h2⟩ := key _ hmem.self_of_nhds
  exact ⟨b', by rw [hPd.mfderiv]; exact h0, by rw [hPd.mfderiv]; exact h1, h2⟩

end RefinedNotions
