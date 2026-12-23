import Canon.Lemmas.Surface.IdealTriangulation
import Canon.MarkedSurface.SnakeGraph.Crossing

/-!
# Curves that pass through triangles are transversal

A curve that passes through the triangles of a path meets the arcs of the triangulation only at the
times of its crossings, and there it is on the side through which the path goes.
-/

open Set Surface Filter Topology
open scoped Manifold

namespace MarkedSurface.CrossingPath

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
  {T : ι → Arc (𝓡∂ 2) M} {R : Realisation o T} {d : ℕ} {c : CrossingPath R.triangulation.side d}
  {g : ℝ → S} {t : Fin (d + 2) → ℝ} {h : Fin (d + 1) → ℝ → Fin 3 → ℝ}

/-- Between two crossings the curve meets no side of a triangle. -/
theorem PassesThrough.faceMap_ne (hc : c.PassesThrough g t h) {j : Fin (d + 1)} {s : ℝ}
    (hs : s ∈ Ioo (t j.castSucc) (t j.succ)) (f : Fin R.faceCount) {x : idealTriangle} {i : Fin 3}
    (hx : x.1 i = 0) : (R.triangulation.faceMap f x).1 ≠ g s := by
  obtain ⟨_, hpos, e⟩ := hc.2.2.2.2.2.1 j s hs
  intro e'
  obtain ⟨-, rfl⟩ | ⟨k, l, -, -, -, h, -⟩ :=
    R.triangulation.faceMap_eq_faceMap_iff.1 (Subtype.ext (e'.trans e.symm))
  · exact (hpos i).ne' hx
  · exact (hpos _).ne' h

/-- The curve is the image of its lifts, also at the times of the crossings. -/
theorem PassesThrough.faceMap_eq [T2Space S] (hc : c.PassesThrough g t h) {j : Fin (d + 1)}
    {s : ℝ} (hs : s ∈ Icc (t j.castSucc) (t j.succ)) (hx : h j s ∈ idealTriangle) :
    (R.triangulation.faceMap (c.face j) ⟨h j s, hx⟩).1 = g s := by
  classical
  obtain ⟨hg, ht, ht0, ht1, hh, hf, -⟩ := hc
  have hlt := ht (Fin.castSucc_lt_succ (i := j))
  have hsub : Icc (t j.castSucc) (t j.succ) ⊆ Icc 0 1 :=
    Icc_subset_Icc (ht0 ▸ ht.monotone (Fin.zero_le _)) (ht1 ▸ ht.monotone (Fin.le_last _))
  have : (𝓝[Ioo (t j.castSucc) (t j.succ)] s).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (by rwa [closure_Ioo hlt.ne])
  let F : (Fin 3 → ℝ) → S := fun x =>
    if hx : x ∈ idealTriangle then (R.triangulation.faceMap (c.face j) ⟨x, hx⟩).1 else g s
  have hF : ContinuousOn F idealTriangle := continuousOn_iff_continuous_domRestrict.2 <| by
    convert continuous_subtype_val.comp (R.triangulation.continuous_faceMap (c.face j)) using 1
    exact funext fun x => dif_pos x.2
  have hl : Tendsto (h j) (𝓝[Ioo (t j.castSucc) (t j.succ)] s) (𝓝[idealTriangle] (h j s)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hh j s hs).mono Ioo_subset_Icc_self,
      eventually_mem_nhdsWithin.mono fun r hr => (hf j r hr).1⟩
  have := tendsto_nhds_unique (((hF _ hx).tendsto.comp hl).congr' <|
    eventually_mem_nhdsWithin.mono fun r hr => by
      obtain ⟨hr, -, e⟩ := hf j r hr
      exact (dif_pos hr).trans e) ((hg s (hsub hs)).mono (Ioo_subset_Icc_self.trans hsub))
  exact (dif_pos hx).symm.trans this

/-- Where a lift is on an open side, it is in the triangle without its corners. -/
theorem PassesThrough.mem_idealTriangle (hc : c.PassesThrough g t h) {j : Fin (d + 1)} {s : ℝ}
    (hs : s ∈ Icc (t j.castSucc) (t j.succ)) {k : Fin 3} (hk : OnSide k (h j s)) :
    h j s ∈ idealTriangle := by
  obtain ⟨-, ht, -, -, hh, hf, -⟩ := hc
  have hlt := ht (Fin.castSucc_lt_succ (i := j))
  have hmem : h j s ∈ stdSimplex ℝ (Fin 3) := by
    refine (isClosed_stdSimplex ℝ (Fin 3)).closure_subset_iff.2 (?_ : h j '' Ioo _ _ ⊆ _)
      ((hh j).mono (closure_Ioo hlt.ne).subset |>.image_closure ⟨s, ?_, rfl⟩)
    · rintro _ ⟨r, hr, rfl⟩
      exact (hf j r hr).1.1
    · rwa [closure_Ioo hlt.ne]
  obtain ⟨h0, h1, h2⟩ := hk
  have hsum := hmem.2
  rw [Fin.sum_univ_three] at hsum
  refine ⟨hmem, fun i hi => ?_⟩
  fin_cases k <;> fin_cases i <;> simp at h0 h1 h2 hi <;> linarith

/-- A curve that passes from one triangle into the next meets the side between them. -/
theorem PassesThrough.exists_faceMap_eq [T2Space S] (hc : c.PassesThrough g t h) (j : Fin d) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ x y : idealTriangle, x.1 (c.exit j + 2) = 0 ∧ y.1 (c.entry j + 2) = 0 ∧
      (R.triangulation.faceMap (c.face j.castSucc) x).1 = g s ∧
      (R.triangulation.faceMap (c.face j.succ) y).1 = g s := by
  have ht := hc.2.1
  obtain ⟨h1, h2⟩ := hc.2.2.2.2.2.2 j
  have m1 := right_mem_Icc.2 (ht (Fin.castSucc_lt_succ (i := j.castSucc))).le
  have m2 := left_mem_Icc.2 (ht (Fin.castSucc_lt_succ (i := j.succ))).le
  refine ⟨t j.castSucc.succ, ⟨hc.2.2.1 ▸ ht (Fin.succ_pos _), hc.2.2.2.1 ▸ ht ?_⟩,
    ⟨_, hc.mem_idealTriangle m1 h1⟩, ⟨_, hc.mem_idealTriangle m2 h2⟩, h1.1, h2.1,
    hc.faceMap_eq m1 _, hc.faceMap_eq m2 _⟩
  exact Fin.succ_castSucc j ▸ Fin.castSucc_lt_last _

end MarkedSurface.CrossingPath
