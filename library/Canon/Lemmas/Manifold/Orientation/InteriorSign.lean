/-
Orientations of manifolds with corners from their interior.
-/
import Canon.Lemmas.Manifold.InteriorNearBoundary
import Canon.Lemmas.ShortProofs.TuraevViro.Invariance.InteriorOrientation

/-!
# Orientations and the interior

The interior of a manifold with corners is connected near every point of the boundary.  So an
orientation of the interior extends to the manifold.

## Main results

* `Manifold.Orientation.exists_of_interior_sign`: signs on the interior that are locally constant
  in charts are those of an orientation of the manifold.
* `Manifold.Orientation.eq_of_interior`: there is only one.
-/

open scoped Manifold Topology
open Filter Module Set
open ShortProofs.TVInvariance (det_tangentCoordChange_comp)

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

omit [FiniteDimensional ℝ E] in
/-- Orientations that agree in the interior are equal. -/
theorem Orientation.eq_of_interior {o o' : Orientation I M}
    (h : ∀ x ∈ I.interior M, o.toFun x = o'.toFun x) : o = o' := by
  have key : o.toFun = o'.toFun := funext fun x₀ => by
    obtain ⟨x, hx, ⟨A, hA, h1⟩, A', hA', h2⟩ := (I.dense_interior (M := M)).inter_nhds_nonempty
      ((o.locally_const x₀).and (o'.locally_const x₀))
    obtain rfl : A = A' := LinearEquiv.ext fun v => (hA v).trans (hA' v).symm
    rw [← h1, ← h2, h x hx]
  cases o
  cases o'
  cases key
  rfl

/-- **Orientations extend from the interior**: signs `ε` on a manifold with corners that are locally
constant in charts at the interior points are there those of an orientation of the manifold. -/
theorem Orientation.exists_of_interior_sign (ω : _root_.Orientation ℝ E (Fin (finrank ℝ E)))
    (ε : M → ℝ) (h : ∀ x₀ ∈ I.interior M,
      ∀ᶠ x in 𝓝 x₀, 0 < ε x * ε x₀ * (tangentCoordChange I x x₀ x).det) :
    ∃ o : Orientation I M, ∀ x ∈ I.interior M, o.toFun x = if 0 < ε x then ω else -ω := by
  classical
  have hsrc {x x₀ : M} (hx : x ∈ (chartAt H x₀).source) :
      ∀ᶠ y in 𝓝 x, y ∈ (chartAt H x₀).source := (chartAt H x₀).open_source.mem_nhds hx
  -- the sign at `x` read in the chart at `x₀`
  set f : M → M → ℝ := fun x₀ x => ε x * (tangentCoordChange I x x₀ x).det with hf
  have hloc (x₀ : M) : ∀ x ∈ I.interior M ∩ (chartAt H x₀).source,
      ∀ᶠ y in 𝓝 x, 0 < f x₀ x * f x₀ y := by
    rintro x ⟨hx, hxs⟩
    filter_upwards [h x hx, eventually_det_tangentCoordChange_mul_pos (I := I)
      (mem_chart_source H x) hxs, hsrc (mem_chart_source H x), hsrc hxs] with y h1 h2 hy hys
    have h3 := det_tangentCoordChange_comp (I := I) (mem_chart_source H y) hy hys
    have h4 := mul_pos h1 h2
    simp only [hf]
    rw [← h3]
    linarith
  have hconst (x₀ : M) : ∃ σ : ℝ, ∀ᶠ x in 𝓝 x₀, x ∈ I.interior M → 0 < f x₀ x * σ := by
    obtain ⟨W, hW, s, hs, hsO, hWs⟩ := exists_nhds_isPreconnected_interior (I := I)
      ((chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀))
    rw [← I.compl_interior, compl_compl] at hsO hWs
    obtain ⟨y, hyi, hyW⟩ := (I.dense_interior (M := M)).inter_nhds_nonempty hW
    refine ⟨f x₀ y, mem_of_superset hW fun x hxW hx => ?_⟩
    refine hs.induction₂ (fun x y => 0 < f x₀ x * f x₀ y)
      (fun x hx => (hloc x₀ x (hsO hx).symm).filter_mono nhdsWithin_le_nhds) ?_ ?_
      (hWs ⟨hx, hxW⟩) (hWs ⟨hyi, hyW⟩)
    · intro x y z _ _ _ h1 h2
      have h3 := mul_pos h1 h2
      exact pos_of_mul_pos_left (b := f x₀ y * f x₀ y) (by linarith) (mul_self_nonneg _)
    · intro x y _ _ h
      rwa [mul_comm]
  choose σ hσ using hconst
  obtain ⟨o, ho⟩ := Orientation.exists_of_sign (I := I) ω σ fun x₀ => by
    filter_upwards [eventually_eventually_nhds.2 (hσ x₀), hsrc (mem_chart_source H x₀)]
      with x hx hxs
    obtain ⟨y, hyi, h1, h2, h3, hyx, hys⟩ := (I.dense_interior (M := M)).inter_nhds_nonempty
      (hx.and ((hσ x).and ((eventually_det_tangentCoordChange_mul_pos (I := I)
        (mem_chart_source H x) hxs).and ((hsrc (mem_chart_source H x)).and (hsrc hxs)))))
    have h4 := mul_pos (mul_pos (h1 hyi) (h2 hyi)) h3
    simp only [hf] at h4
    rw [← det_tangentCoordChange_comp (I := I) (mem_chart_source H y) hyx hys] at h4
    refine pos_of_mul_pos_left (b := (ε y * (tangentCoordChange I y x y).det *
      (tangentCoordChange I x x₀ y).det) ^ 2) ?_ (sq_nonneg _)
    linarith
  refine ⟨o, fun x hx => (ho x).trans (if_congr ?_ rfl rfl)⟩
  have h1 := (hσ x).self_of_nhds hx
  have h2 := det_tangentCoordChange_mul_det (I := I) (mem_chart_source H x) (mem_chart_source H x)
  rw [det_tangentCoordChange_comp (mem_chart_source H x) (mem_chart_source H x)
    (mem_chart_source H x)] at h2
  simp only [hf, h2, mul_one] at h1
  exact ⟨fun h => pos_of_mul_pos_left h1 h.le, fun h => pos_of_mul_pos_right h1 h.le⟩

end Manifold
