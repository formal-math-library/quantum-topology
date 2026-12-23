/-
Links in a surface and smooth simple closed curves.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Surface.SmoothCurveTopology
import Canon.Lemmas.Skein.CurveLink

/-!
# Links in a surface and smooth simple closed curves

A link in a surface (`Knot.Link`) is a family of smooth closed curves of period `2π`; a smooth
simple closed curve (`Surface.IsSmoothSimpleClosedCurve`) is the image of one such curve of
period `1` in the interior.  This file passes from one to the other.

## Main results

* `Knot.Link.isSmoothSimpleClosedCurve_range`: a curve of a link that lies in the interior of
  the surface is a smooth simple closed curve.
* `Surface.exists_link_range_eq`: every finite family of pairwise disjoint smooth simple closed
  curves is the family of the curves of a link.
-/

open scoped Manifold ContDiff

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- A curve of a link that lies in the interior of the surface is a smooth simple closed
curve. -/
theorem Knot.Link.isSmoothSimpleClosedCurve_range {n : ℕ} (K : Knot.Link (𝓡∂ 2) F n) (i : Fin n)
    (hint : ∀ t, (𝓡∂ 2).IsInteriorPoint (K i t)) :
    Surface.IsSmoothSimpleClosedCurve (Set.range (K i)) := by
  refine ⟨Skein.unitCurve K i, Skein.contMDiff_unitCurve K i, Skein.periodic_unitCurve K i,
    fun t => ?_, fun t t' h => (Skein.unitCurve_eq_imp K h).2, fun t => hint _,
    Skein.range_unitCurve K i⟩
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (Skein.unitCurve K i) t
  have hL : L ≠ 0 := Skein.mfderiv_unitCurve_ne_zero K i t
  exact Manifold.injective_of_ne_zero_of_finrank_eq_one (A := L) (by simp) hL

/-- Every finite family of pairwise disjoint smooth simple closed curves of a surface is the
family of the curves of a link. -/
theorem Surface.exists_link_range_eq {n : ℕ} {c : Fin n → Set F}
    (hc : ∀ i, Surface.IsSmoothSimpleClosedCurve (c i))
    (hdis : Pairwise (Function.onFun Disjoint c)) :
    ∃ K : Knot.Link (𝓡∂ 2) F n, ∀ i, Set.range (K i) = c i := by
  choose γ hγ hper himm hinj hint hrange using hc
  have hmem : ∀ i t, γ i t ∈ c i := fun i t => hrange i ▸ Set.mem_range_self t
  refine ⟨⟨fun i t => γ i (t / (2 * Real.pi)),
    fun i => (hγ i).comp (contDiff_id.div_const _).contMDiff,
    fun i => Surface.periodic_comp_div_two_pi (hper i),
    fun i t => Surface.mfderiv_comp_div_two_pi_ne_zero (hγ i) (himm i) t,
    fun i j s t h => ?_⟩, fun i => (Surface.range_comp_div_two_pi (γ i)).trans (hrange i)⟩
  have hij : i = j := by
    by_contra hij
    exact Set.disjoint_left.1 (hdis hij) (hmem i _) (h ▸ hmem j _)
  subst hij
  exact ⟨rfl, Surface.exists_sub_eq_of_comp_div_two_pi (hinj i) h⟩
