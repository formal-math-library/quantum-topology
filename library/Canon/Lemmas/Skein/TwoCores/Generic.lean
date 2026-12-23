/-
General position with respect to the parallel circles of a tube.
-/
import Canon.Lemmas.Skein.TwoCores.TubePush
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# General position with respect to parallel circles

The circles parallel to the core of a tube `π : ℝ³ → M` are the level sets of the normal
coordinates `Skein.tubeNormal π`, which take values in the plane.  A smooth curve of `M` meets
only a one-dimensional family of them, so arbitrarily small normal coordinates `w` exist whose
circle misses countably many given curves.  For two tubes, the pairs `(w₁, w₂)` such that at one
time `u` a surface `(u, s) ↦ g (u, s)` meets the first circle and a surface `(u, s') ↦ g' (u, s')`
meets the second form the image of a three-dimensional set in a four-dimensional space; so there
are arbitrarily small pairs for which this happens at no time.

Both are instances of the fact that a countable union of images of open sets of a vector space
under continuously differentiable maps into a space of larger dimension has dense complement.

## Main results

* `Skein.dense_compl_iUnion_image_of_contDiffOn`: the dimension count.
* `Skein.contDiffOn_tubeNormal_comp`: the normal coordinates of a smooth map, where it takes
  values in the tube.
* `Skein.exists_normal_forall_notMem`: small normal coordinates whose circle misses countably many
  curves.
* `Skein.exists_normal_pair_forall_not`: small normal coordinates for two tubes whose circles are
  not met at the same time by countably many pairs of surfaces.
-/

open Set Function Metric
open scoped Manifold ContDiff Topology

namespace Skein

/-- A countable union of images of open subsets of a finite-dimensional space under continuously
differentiable maps into a space of larger dimension has dense complement. -/
theorem dense_compl_iUnion_image_of_contDiffOn {P F : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {ι : Type*} [Countable ι] {f : ι → P → F} {D : ι → Set P}
    (hD : ∀ k, IsOpen (D k)) (hf : ∀ k, ContDiffOn ℝ 1 (f k) (D k))
    (hdim : Module.finrank ℝ P < Module.finrank ℝ F) : Dense (⋃ k, f k '' D k)ᶜ := by
  refine dense_compl_of_dimH_lt_finrank ?_
  rw [dimH_iUnion]
  refine lt_of_le_of_lt (b := ((Module.finrank ℝ P : ℕ) : ENNReal)) (iSup_le fun k => ?_)
    (by exact_mod_cast hdim)
  refine (dimH_image_le_of_locally_lipschitzOn fun q hq => ?_).trans ?_
  · have hat : ContDiffAt ℝ 1 (f k) q := (hf k q hq).contDiffAt ((hD k).mem_nhds hq)
    obtain ⟨C, t, ht, hlip⟩ := hat.exists_lipschitzOnWith
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hlip⟩
  · calc dimH (D k) ≤ dimH (univ : Set P) := dimH_mono (subset_univ _)
      _ = Module.finrank ℝ P := Real.dimH_univ_eq_finrank _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {π : EuclideanSpace ℝ (Fin 3) → M}

/-- The normal coordinates of a tube along a smooth map `g` into the manifold are smooth on the
open set of the parameters which `g` sends into the tube. -/
theorem contDiffOn_tubeNormal_comp
    (hfib : ∀ x y, π x = π y ↔
      x - y ∈ AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))
    (hloc : ∀ z, IsLocalDiffeomorphAt (𝓡 3) I ∞ π z) {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {g : P → M} (hg : ContMDiff 𝓘(ℝ, P) I ∞ g) :
    IsOpen (g ⁻¹' range π) ∧ ContDiffOn ℝ ∞ (fun q => tubeNormal π (g q)) (g ⁻¹' range π) := by
  have hopen : IsOpen (range π) := IsLocalDiffeomorph.isOpen_range fun z => hloc z
  refine ⟨hopen.preimage hg.continuous, fun q hq => ?_⟩
  obtain ⟨z, hz⟩ := hq
  have h1 : ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) ∞ (tubeNormal π) (g q) := by
    rw [← hz]
    exact contMDiffAt_tubeNormal hfib hloc z
  have h2 : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q => tubeNormal π (g q)) q :=
    h1.comp q (hg q)
  exact (contMDiffAt_iff_contDiffAt.1 h2).contDiffWithinAt

/-- **Circles missing countably many curves.**  For a tube `π` and countably many smooth curves
of `M` there are arbitrarily small normal coordinates `w` such that no point of the curves lies
on the parallel circle with normal coordinates `w`. -/
theorem exists_normal_forall_notMem
    (hfib : ∀ x y, π x = π y ↔
      x - y ∈ AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))
    (hloc : ∀ z, IsLocalDiffeomorphAt (𝓡 3) I ∞ π z) {ι : Type*} [Countable ι] {γ : ι → ℝ → M}
    (hγ : ∀ k, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ k)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : ℝ × ℝ, ‖w‖ < δ ∧ ∀ k t, ¬(γ k t ∈ range π ∧ tubeNormal π (γ k t) = w) := by
  have hdense := dense_compl_iUnion_image_of_contDiffOn
    (f := fun k t => tubeNormal π (γ k t)) (D := fun k => γ k ⁻¹' range π)
    (fun k => (contDiffOn_tubeNormal_comp hfib hloc (hγ k)).1)
    (fun k => (contDiffOn_tubeNormal_comp hfib hloc (hγ k)).2.of_le (by simp))
    (by simp [Module.finrank_prod])
  obtain ⟨w, hw, hwδ⟩ := hdense.exists_mem_open isOpen_ball
    (⟨0, mem_ball_self hδ⟩ : (ball (0 : ℝ × ℝ) δ).Nonempty)
  refine ⟨w, by simpa using hwδ, fun k t h => hw (mem_iUnion.2 ⟨k, t, h.1, h.2⟩)⟩

variable {π' : EuclideanSpace ℝ (Fin 3) → M}

/-- **Two circles not met at the same time.**  For two tubes `π`, `π'` and countably many pairs
of smooth maps `g k`, `g' k` of the plane into `M`, whose first variable is a time, there are
arbitrarily small normal coordinates `w`, `w'` such that at no time `u` a point `g k (u, s)` lies
on the circle of `π` with normal coordinates `w` while a point `g' k (u, s')` lies on the circle
of `π'` with normal coordinates `w'`. -/
theorem exists_normal_pair_forall_not
    (hfib : ∀ x y, π x = π y ↔
      x - y ∈ AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))
    (hloc : ∀ z, IsLocalDiffeomorphAt (𝓡 3) I ∞ π z)
    (hfib' : ∀ x y, π' x = π' y ↔
      x - y ∈ AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))
    (hloc' : ∀ z, IsLocalDiffeomorphAt (𝓡 3) I ∞ π' z) {ι : Type*} [Countable ι]
    {g g' : ι → ℝ × ℝ → M} (hg : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g k))
    (hg' : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g' k)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w w' : ℝ × ℝ, ‖w‖ < δ ∧ ‖w'‖ < δ ∧ ∀ k u s s',
      ¬((g k (u, s) ∈ range π ∧ tubeNormal π (g k (u, s)) = w) ∧
        g' k (u, s') ∈ range π' ∧ tubeNormal π' (g' k (u, s')) = w') := by
  have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : ℝ × ℝ × ℝ => (q.1, q.2.1) :=
    contMDiff_iff_contDiff.2 (by fun_prop)
  have hc' : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : ℝ × ℝ × ℝ => (q.1, q.2.2) :=
    contMDiff_iff_contDiff.2 (by fun_prop)
  have h1 := fun k => contDiffOn_tubeNormal_comp hfib hloc ((hg k).comp hc)
  have h2 := fun k => contDiffOn_tubeNormal_comp hfib' hloc' ((hg' k).comp hc')
  have hdense := dense_compl_iUnion_image_of_contDiffOn
    (f := fun k (q : ℝ × ℝ × ℝ) =>
      (tubeNormal π (g k (q.1, q.2.1)), tubeNormal π' (g' k (q.1, q.2.2))))
    (D := fun k => (fun q : ℝ × ℝ × ℝ => g k (q.1, q.2.1)) ⁻¹' range π ∩
      (fun q : ℝ × ℝ × ℝ => g' k (q.1, q.2.2)) ⁻¹' range π')
    (fun k => (h1 k).1.inter (h2 k).1)
    (fun k => (((h1 k).2.mono inter_subset_left).prodMk
      ((h2 k).2.mono inter_subset_right)).of_le (by simp))
    (by simp [Module.finrank_prod])
  obtain ⟨p, hp, hpδ⟩ := hdense.exists_mem_open isOpen_ball
    (⟨0, mem_ball_self hδ⟩ : (ball (0 : (ℝ × ℝ) × ℝ × ℝ) δ).Nonempty)
  rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hpδ
  refine ⟨p.1, p.2, hpδ.1, hpδ.2, fun k u s s' h => hp (mem_iUnion.2 ⟨k, (u, s, s'), ?_, ?_⟩)⟩
  · exact ⟨h.1.1, h.2.1⟩
  · exact Prod.ext h.1.2 h.2.2

end Skein
