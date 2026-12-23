/-
The triangles on the other diagonal are positive along the old rim.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.GluedTriangulation
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.StepSurface.Charts
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.StepSurface.Regular
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.Proofs.SurfaceOrderings

/-!
# The orientation of the triangles on the other diagonal

When a planar triangulated surface is given by the complex with the diagonal exchanged, through
the move of the common weight followed by a motion of the two new triangles which is regular
inside them, the new triangles are positive along the rim of the old ones.

## Main results

* `isPositiveOrdering_flip`: they are positive.
-/

open Set Function AbstractSimplicialComplex TriangulationB Manifold
open scoped Topology Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) 1 X] {o : Manifold.Orientation (𝓡∂ 2) X} {j : X → E2} {n : ℕ}
  {a b c d : Fin n}

/-- Three different entries make an injective tuple. -/
theorem injective_vecThree {α : Type*} {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Injective ![x, y, z] := fun i k h => by
  fin_cases i <;> fin_cases k <;> simp_all [hxy.symm, hxz.symm, hyz.symm]

/-- The place of the point with coordinates `t` in a triangle of the square. -/
theorem squarePoint_map (hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) (t : openSimplex 2) :
    squarePoint a b c d (stdSimplex.map ![a, d, c] (barycentric t) : Fin n → ℝ) = cornerChart t ∧
      squarePoint a b c d (stdSimplex.map ![b, c, d] (barycentric t) : Fin n → ℝ) =
        -cornerChart t ∧
      upperChart (squarePoint a b c d (stdSimplex.map ![a, b, c] (barycentric t) : Fin n → ℝ)) =
        t.1 ∧
      upperChart (-squarePoint a b c d (stdSimplex.map ![b, a, d] (barycentric t) : Fin n → ℝ)) =
        t.1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hne
  have hval : ∀ (x y z : Fin n), Injective ![x, y, z] →
      (stdSimplex.map ![x, y, z] (barycentric t) : Fin n → ℝ) x = 1 - t.1 0 - t.1 1 ∧
      (stdSimplex.map ![x, y, z] (barycentric t) : Fin n → ℝ) y = t.1 0 ∧
      (stdSimplex.map ![x, y, z] (barycentric t) : Fin n → ℝ) z = t.1 1 := fun x y z hv => by
    refine ⟨(map_apply_injective hv _ 0).trans ?_, (map_apply_injective hv _ (Fin.succ 0)).trans ?_,
      (map_apply_injective hv _ (Fin.succ 1)).trans ?_⟩
    · show 1 - ∑ i, t.1 i = _
      rw [Fin.sum_univ_two]
      ring
    · rfl
    · rfl
  have hzero : ∀ (v : Fin 3 → Fin n) (i : Fin n), (∀ k, v k ≠ i) →
      (stdSimplex.map v (barycentric t) : Fin n → ℝ) i = 0 := fun v i hi => by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_eq_zero fun k hk => absurd (Finset.mem_filter.1 hk).2 (hi k)
  obtain ⟨c0, c1⟩ := cornerChart_apply t.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hv := injective_vecThree h3 h2 h6.symm
    obtain ⟨ea, ed, ec⟩ := hval _ _ _ hv
    have eb := hzero ![a, d, c] b (fun k => by fin_cases k <;> simp [h1, h4.symm, h5.symm])
    refine PiLp.ext fun i => ?_
    fin_cases i <;>
      simp [squarePoint, ea, ed, ec, eb, c0, c1]
    all_goals ring
  · have hv := injective_vecThree h4 h5 h6
    obtain ⟨eb, ec, ed⟩ := hval _ _ _ hv
    have ea := hzero ![b, c, d] a (fun k => by fin_cases k <;> simp [h1.symm, h2.symm, h3.symm])
    refine PiLp.ext fun i => ?_
    fin_cases i <;>
      simp [squarePoint, ea, ed, ec, eb, c0, c1]
    all_goals ring
  · have hv := injective_vecThree h1 h2 h4
    obtain ⟨ea, eb, ec⟩ := hval _ _ _ hv
    have ed := hzero ![a, b, c] d (fun k => by fin_cases k <;> simp [h3, h5, h6])
    obtain ⟨u0, u1⟩ := upperChart_apply
      (squarePoint a b c d (stdSimplex.map ![a, b, c] (barycentric t) : Fin n → ℝ))
    refine PiLp.ext fun i => ?_
    fin_cases i
    · refine u0.trans ?_
      simp [squarePoint, ea, ed, ec, eb]
      ring
    · refine u1.trans ?_
      simp [squarePoint, ed, ec]
  · have hv := injective_vecThree h1.symm h5 h3
    obtain ⟨eb, ea, ed⟩ := hval _ _ _ hv
    have ec := hzero ![b, a, d] c (fun k => by fin_cases k <;> simp [h2, h4, h6.symm])
    obtain ⟨u0, u1⟩ := upperChart_apply
      (-squarePoint a b c d (stdSimplex.map ![b, a, d] (barycentric t) : Fin n → ℝ))
    refine PiLp.ext fun i => ?_
    fin_cases i
    · refine u0.trans ?_
      simp [squarePoint, ea, ed, ec, eb]
      ring
    · refine u1.trans ?_
      simp [squarePoint, ed, ec]

/-- **The new triangles are positive.**  Let `T` and `U` be planar triangulations by complexes
with the diagonal exchanged, `U` by the move of the common weight after a motion `e` of its
complex, and `U` be regular on the two new triangles.  Then these are positive along the rim of
the old ones. -/
theorem isPositiveOrdering_flip (hj : ContMDiff (𝓡∂ 2) (𝓡 2) 1 j) (hji : Injective j)
    (hpres : o.Preserves (Orientation.euclidean 2) j)
    {K K' : AbstractSimplicialComplex (Fin n)} (h : K.stdRealization ≃ₜ X)
    (Ψ : K'.stdRealization ≃ₜ K.stdRealization)
    (hΨ : ∀ x, (Ψ x : Fin n → ℝ) = diagonalShift a b c d x)
    (e : K'.stdRealization ≃ₜ K'.stdRealization)
    (hkeep : ∀ s ∈ K'.faces, ∀ y : K'.stdRealization,
      (y : Fin n → ℝ) ∈ closedFace s → (e y : Fin n → ℝ) ∈ closedFace s)
    (hrest : ∀ y : K'.stdRealization,
      ((y : Fin n → ℝ) c = 0 ∨ (y : Fin n → ℝ) d = 0) → e y = y)
    (hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (hA : {a, c, d} ∈ K'.faces) (hB : {b, c, d} ∈ K'.faces)
    (habc : (TriangulationB.ofHomeomorph K h).IsPositiveOrdering o ![a, b, c])
    (hbad : (TriangulationB.ofHomeomorph K h).IsPositiveOrdering o ![b, a, d])
    (hreg : ∀ w ∈ [![a, d, c], ![b, c, d]], ∃ G : E2 → E2,
      (∀ (t : openSimplex 2) (y : K'.stdRealization),
        (y : Fin n → ℝ) = stdSimplex.map w (barycentric t) → G t = j (h (Ψ (e y)))) ∧
      ∀ t ∈ openSimplex 2, ∃ L : E2 →L[ℝ] E2, HasFDerivAt G L t ∧
        LinearMap.det L.toLinearMap ≠ 0) :
    ∀ w ∈ [![a, d, c], ![b, c, d]],
      (TriangulationB.ofHomeomorph K' (e.trans (Ψ.trans h))).IsPositiveOrdering o w := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := id hne
  obtain ⟨m, hmc, hmi, hout, hin, hme, hoff⟩ := exists_square_motion hne hA hB e hkeep hrest
  intro w hw
  obtain ⟨G, hG, hGd⟩ := hreg w hw
  have hwc : w = ![a, d, c] ∨ w = ![b, c, d] := by simpa using hw
  -- the sign of the chart of `w`
  obtain ⟨δ, hδ, hwi, hwK, hwsub, hchart⟩ : ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧ Injective w ∧
      Finset.univ.image w ∈ K'.faces ∧
      (∀ k, w k ∈ ({a, b, c, d} : Finset (Fin n))) ∧ ∀ t : openSimplex 2,
        squarePoint a b c d (stdSimplex.map w (barycentric t) : Fin n → ℝ) =
          δ • cornerChart t := by
    rcases hwc with rfl | rfl
    · refine ⟨1, Or.inl rfl, injective_vecThree h3 h2 h6.symm, ?_,
        fun k => by fin_cases k <;> simp,
        fun t => by rw [one_smul]; exact (squarePoint_map hne t).1⟩
      rw [image_vecThree, show ({a, d, c} : Finset (Fin n)) = {a, c, d} by rw [Finset.pair_comm]]
      exact hA
    · refine ⟨-1, Or.inr rfl, injective_vecThree h4 h5 h6,
        by rw [image_vecThree]; exact hB, fun k => by fin_cases k <;> simp,
        fun t => by rw [neg_one_smul]; exact (squarePoint_map hne t).2.1⟩
  obtain ⟨ε, hε, M, hM, hMc, hMi, ⟨z, B, hMz, hB'⟩, q, hq, hMq⟩ :=
    exists_chart_motion hmc hmi hout hin hoff hδ
  -- the old triangle of the chart
  obtain ⟨v, hv, hvsub, hv0, hvchart⟩ : ∃ v : Fin 3 → Fin n,
      (TriangulationB.ofHomeomorph K h).IsPositiveOrdering o v ∧
      (∀ k, v k ∈ ({c, d, a, b} : Finset (Fin n))) ∧
      (∀ x : stdSimplex ℝ (Fin 3), (stdSimplex.map v x : Fin n → ℝ) c = 0 ∨
        (stdSimplex.map v x : Fin n → ℝ) d = 0) ∧
      ∀ t : openSimplex 2,
        upperChart (ε • squarePoint a b c d (stdSimplex.map v (barycentric t) : Fin n → ℝ)) =
          t.1 := by
    rcases hε with rfl | rfl
    · refine ⟨![a, b, c], habc, fun k => by fin_cases k <;> simp, fun x => Or.inr ?_,
        fun t => by rw [one_smul]; exact (squarePoint_map hne t).2.2.1⟩
      exact (map_mem_closedFace _ (s := {a, b, c}) (fun k => by fin_cases k <;> simp) x).2 d
        (by simp [h3.symm, h5.symm, h6.symm])
    · refine ⟨![b, a, d], hbad, fun k => by fin_cases k <;> simp, fun x => Or.inl ?_,
        fun t => by rw [neg_one_smul]; exact (squarePoint_map hne t).2.2.2⟩
      exact (map_mem_closedFace _ (s := {b, a, d}) (fun k => by fin_cases k <;> simp) x).2 c
        (by simp [h4.symm, h2.symm, h6])
  refine isPositiveOrdering_of_motion hj hji hpres hv (U := TriangulationB.ofHomeomorph K'
    (e.trans (Ψ.trans h))) hwi hwK (G := G) hG hGd hMc hMi hMz hB' hq hMq ?_
  intro t hMt y y' hy hy'
  have hcdab : c ≠ d ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ a ≠ b :=
    ⟨h6, h2.symm, h4.symm, h3.symm, h5.symm, h1⟩
  -- the place of `y`
  have hz : squareNorm (δ • cornerChart t) ≤ 1 := by
    rw [show squareNorm (δ • cornerChart t.1) = squareNorm (cornerChart t.1) by
      rcases hδ with rfl | rfl <;> simp [squareNorm]]
    exact (squareNorm_cornerChart t.2).le
  have hy4 : (y : Fin n → ℝ) ∈ closedFace {a, b, c, d} :=
    hy ▸ map_mem_closedFace w hwsub _
  have hyab : (y : Fin n → ℝ) a = 0 ∨ (y : Fin n → ℝ) b = 0 := by
    rcases hwc with rfl | rfl
    · exact Or.inr ((hy ▸ map_mem_closedFace _ (s := {a, d, c})
        (fun k => by fin_cases k <;> simp) _ : (y : Fin n → ℝ) ∈ closedFace _).2 b
        (by simp [h1.symm, h4, h5]))
    · exact Or.inl ((hy ▸ map_mem_closedFace _ (s := {b, c, d})
        (fun k => by fin_cases k <;> simp) _ : (y : Fin n → ℝ) ∈ closedFace _).2 a
        (by simp [h1, h2, h3]))
  have hylift : (y : Fin n → ℝ) = squareLift a b c d (δ • cornerChart t) := by
    rw [← hchart t, ← hy, squareLift_squarePoint hne hy4 hyab]
  have hey := hme _ hz y hylift
  -- the two places agree
  have hey4 : (e y : Fin n → ℝ) ∈ closedFace {a, b, c, d} ∧
      min ((e y : Fin n → ℝ) a) ((e y : Fin n → ℝ) b) = 0 := by
    have hs : ∀ s ∈ K'.faces, (y : Fin n → ℝ) ∈ closedFace s → (e y : Fin n → ℝ) ∈ closedFace s :=
      fun s hs => hkeep s hs y
    have hnn := realization_subset_stdSimplex K' (e y).2
    rcases (squareLift_mem hne hz).2 with hl | hl
    · have := hs _ hA (hylift ▸ hl)
      exact ⟨closedFace_mono (by simp [Finset.subset_iff]) this,
        by rw [this.2 b (by simp [h1.symm, h4, h5])]; exact min_eq_right (hnn.1 a)⟩
    · have := hs _ hB (hylift ▸ hl)
      exact ⟨closedFace_mono (Finset.subset_insert _ _) this,
        by rw [this.2 a (by simp [h1, h2, h3])]; exact min_eq_left (hnn.1 b)⟩
  have hy'4 : (y' : Fin n → ℝ) ∈ closedFace {c, d, a, b} ∧
      min ((y' : Fin n → ℝ) c) ((y' : Fin n → ℝ) d) = 0 := by
    refine ⟨hy' ▸ map_mem_closedFace v hvsub _, ?_⟩
    have hnn := realization_subset_stdSimplex K y'.2
    rcases hv0 (barycentric ⟨M t.1, hMt⟩) with h0 | h0
    · rw [show (y' : Fin n → ℝ) c = 0 by rw [hy']; exact h0]; exact min_eq_left (hnn.1 d)
    · rw [show (y' : Fin n → ℝ) d = 0 by rw [hy']; exact h0]; exact min_eq_right (hnn.1 c)
  have hplace : squarePoint a b c d (y' : Fin n → ℝ) = squarePoint a b c d (e y : Fin n → ℝ) := by
    rw [← hey]
    have h' := hvchart ⟨M t.1, hMt⟩
    rw [← hy', show (⟨M t.1, hMt⟩ : openSimplex 2).1 = M t.1 from rfl, hM] at h'
    have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    exact smul_right_injective _ hε0 ((add_right_injective _).comp
      (LinearMap.equivOfDetNeZero upperMap.toLinearMap
        (by rw [det_upperMap]; norm_num)).injective h')
  have hback : diagonalShift c d a b (y' : Fin n → ℝ) = (e y : Fin n → ℝ) := by
    have hy'ab : diagonalShift c d a b (y' : Fin n → ℝ) ∈ closedFace {a, b, c, d} ∧
        (diagonalShift c d a b (y' : Fin n → ℝ) a = 0 ∨
          diagonalShift c d a b (y' : Fin n → ℝ) b = 0) := by
      rcases diagonalShift_mem hcdab hy'4.1 with hm | hm
      · exact ⟨closedFace_mono (by simp [Finset.subset_iff]) hm,
          Or.inr (hm.2 b (by simp [h1.symm, h4, h5]))⟩
      · exact ⟨closedFace_mono (by simp [Finset.subset_iff]) hm,
          Or.inl (hm.2 a (by simp [h1, h2, h3]))⟩
    rw [← squareLift_squarePoint hne hy'ab.1 hy'ab.2, ← squareLift_squarePoint hne hey4.1
      ((min_eq_iff.1 hey4.2).imp (·.1) (·.1)), ← hplace]
    congr 1
    have := squarePoint_diagonalShift hne (diagonalShift c d a b (y' : Fin n → ℝ))
    rw [diagonalShift_diagonalShift hcdab hy'4.2] at this
    exact this.symm
  show h (Ψ (e y)) = h y'
  refine congrArg h (Subtype.ext ?_)
  rw [hΨ, ← hback]
  exact diagonalShift_diagonalShift hcdab hy'4.2

end ShortProofs.TuraevViroExtended
