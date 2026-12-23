/-
The orientation of the triangle of a merge.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.StepSurface.FlipOrientation
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.StepSurface.MergeHomeomorph
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.StepSurface.TriangleMotion

/-!
# The orientation of the merged triangle

After the vertex `x` of the triangles `abx`, `bcx`, `cax` is removed, the triangle `abc` made
regular by a motion is positive in this order when `abx` was.

## Main definitions

* `mergeChart`: the coordinates of `abx` at a place of `abc`.

## Main results

* `isPositiveOrdering_merge`: the new triangle is positive.
-/

open Set Filter Function AbstractSimplicialComplex TriangulationB Manifold
open scoped Topology Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The coordinates in the triangle `abx` of a place in the part of `abc` at the side `ab`. -/
def mergeChart : E2 →L[ℝ] E2 :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) !![(1 : ℝ), -1; 0, 3]

theorem mergeChart_apply (u : E2) :
    mergeChart u 0 = u 0 - u 1 ∧ mergeChart u 1 = 3 * u 1 := by
  constructor <;> simp [mergeChart, Matrix.mulVec, dotProduct]
  ring

theorem det_mergeChart : LinearMap.det mergeChart.toLinearMap = 3 := by
  refine (Matrix.det_toEuclideanCLM _).trans ?_
  norm_num [Matrix.det_fin_two]

variable {n n' : ℕ} {φ : Fin n' → Fin n}

/-- The weights pushed forward along an injective map. -/
theorem linearMap_apply_injective (hφ : Injective φ) (y : Fin n' → ℝ) (i : Fin n') :
    FunOnFinite.linearMap ℝ ℝ φ y (φ i) = y i := by
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single i
    (fun l hl hne => absurd (hφ (Finset.mem_filter.1 hl).2) hne) (by simp)]

/-- Weights pushed forward vanish outside the range. -/
theorem linearMap_apply_notMem (y : Fin n' → ℝ) {k : Fin n} (hk : k ∉ range φ) :
    FunOnFinite.linearMap ℝ ℝ φ y k = 0 := by
  rw [FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun l hl => absurd ⟨l, (Finset.mem_filter.1 hl).2⟩ hk

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) 1 X] {o : Manifold.Orientation (𝓡∂ 2) X} {j : X → E2}
  {a b c x : Fin n}

/-- **The merged triangle is positive.** -/
theorem isPositiveOrdering_merge (hj : ContMDiff (𝓡∂ 2) (𝓡 2) 1 j) (hji : Injective j)
    (hpres : o.Preserves (Orientation.euclidean 2) j)
    {K : AbstractSimplicialComplex (Fin n)} {K' : AbstractSimplicialComplex (Fin n')}
    (h : K.stdRealization ≃ₜ X) (Ψ : K'.stdRealization ≃ₜ K.stdRealization)
    (hΨ : ∀ y, (Ψ y : Fin n → ℝ) = coneShift a b c x (FunOnFinite.linearMap ℝ ℝ φ y))
    (e : K'.stdRealization ≃ₜ K'.stdRealization)
    (hcard : ∀ s ∈ K'.faces, s.card ≤ 3)
    (hkeep : ∀ s ∈ K'.faces, ∀ y : K'.stdRealization,
      (y : Fin n' → ℝ) ∈ closedFace s → (e y : Fin n' → ℝ) ∈ closedFace s)
    {w : Fin 3 → Fin n'} (hw : Injective w) (hwK : Finset.univ.image w ∈ K'.faces)
    (hrest : ∀ y : K'.stdRealization, (∃ k, (y : Fin n' → ℝ) (w k) = 0) → e y = y)
    (hφ : Injective φ) (hrange : ∀ i, i ∈ range φ ↔ i ≠ x)
    (hne : a ≠ b ∧ a ≠ c ∧ a ≠ x ∧ b ≠ c ∧ b ≠ x ∧ c ≠ x)
    (hwφ : φ (w 0) = a ∧ φ (w 1) = b ∧ φ (w 2) = c)
    (habx : (TriangulationB.ofHomeomorph K h).IsPositiveOrdering o ![a, b, x])
    {G : E2 → E2}
    (hG : ∀ (t : openSimplex 2) (y : K'.stdRealization),
      (y : Fin n' → ℝ) = stdSimplex.map w (barycentric t) → G t = j (h (Ψ (e y))))
    (hGd : ∀ t ∈ openSimplex 2, ∃ L : E2 →L[ℝ] E2, HasFDerivAt G L t ∧
      LinearMap.det L.toLinearMap ≠ 0) :
    (TriangulationB.ofHomeomorph K' (e.trans (Ψ.trans h))).IsPositiveOrdering o w := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := id hne
  obtain ⟨m, hmc, hmi, hout, honto, hm⟩ := exists_triangle_motion hw hwK hcard e hkeep hrest
  have hSi : Injective mergeChart := (LinearMap.equivOfDetNeZero mergeChart.toLinearMap
    (by rw [det_mergeChart]; norm_num)).injective
  -- a place whose image is inside `abx`
  have hu : (WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 8] : E2) ∈ openSimplex 2 :=
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  obtain ⟨q, hq, hqu⟩ := honto _ hu
  have hMq : mergeChart (m q) ∈ openSimplex 2 := by
    obtain ⟨e0, e1⟩ := mergeChart_apply (WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 8])
    rw [hqu]
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · show (0 : ℝ) < mergeChart (WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 8]) 0
        rw [e0]; norm_num
      · show (0 : ℝ) < mergeChart (WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 8]) 1
        rw [e1]; norm_num
    · show ∑ i, mergeChart (WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 8]) i < 1
      rw [Fin.sum_univ_two, e0, e1]; norm_num
  -- far out the motion rests
  have hfar : HasFDerivAt (fun t => mergeChart (m t)) mergeChart (WithLp.toLp 2 ![(2 : ℝ), 0]) := by
    refine mergeChart.hasFDerivAt.congr_of_eventuallyEq ?_
    have hopen : IsOpen {t : E2 | 1 < t 0} :=
      isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
    filter_upwards [hopen.mem_nhds (show (1 : ℝ) < 2 by norm_num)] with t ht
    rw [hout t fun hin => ?_]
    have := hin.2
    rw [Fin.sum_univ_two] at this
    linarith [hin.1 1, show (1 : ℝ) < t 0 from ht]
  refine isPositiveOrdering_of_motion hj hji hpres habx
    (U := TriangulationB.ofHomeomorph K' (e.trans (Ψ.trans h))) hw hwK (G := G) hG hGd
    (mergeChart.continuous.comp hmc) (hSi.comp hmi) hfar (by rw [det_mergeChart]; norm_num)
    hq hMq fun t hMt y y' hy hy' => ?_
  show h (Ψ (e y)) = h y'
  refine congrArg h (Subtype.ext ?_)
  rw [hΨ, hy']
  set z : Fin n' → ℝ := (e y : Fin n' → ℝ)
  have hz : z ∈ closedFace (Finset.univ.image w) := hkeep _ hwK y (hy ▸
    map_mem_closedFace w (fun k => Finset.mem_image_of_mem w (Finset.mem_univ k)) _)
  have hmt : m t.1 = triangleCoordinates w z := hm t y hy
  obtain ⟨e0, e1⟩ := mergeChart_apply (m t.1)
  rw [hmt] at e0 e1
  have hc0 : triangleCoordinates w z 0 = z (w 1) := rfl
  have hc1 : triangleCoordinates w z 1 = z (w 2) := rfl
  have hpos := hMt.1
  have hsum := hMt.2
  have hp0 : 0 < mergeChart (m t.1) 0 := hpos 0
  have hp1 : 0 < mergeChart (m t.1) 1 := hpos 1
  have hs01 : mergeChart (m t.1) 0 + mergeChart (m t.1) 1 < 1 := by
    simpa [Fin.sum_univ_two] using hsum
  rw [hmt, e0, e1, hc0, hc1] at hs01
  rw [hmt, e0, hc0, hc1] at hp0
  rw [hmt, e1, hc1] at hp1
  have hz1 : z (w 0) + z (w 1) + z (w 2) = 1 := by
    have := (Fintype.sum_of_injective w hw (fun l => z (w l)) z
      (fun i hi => hz.2 i (by simpa using hi)) fun _ => rfl).trans hz.1.2
    rwa [Fin.sum_univ_three] at this
  have hEa := linearMap_apply_injective hφ z (w 0)
  have hEb := linearMap_apply_injective hφ z (w 1)
  have hEc := linearMap_apply_injective hφ z (w 2)
  rw [hwφ.1] at hEa
  rw [hwφ.2.1] at hEb
  rw [hwφ.2.2] at hEc
  have hEx := linearMap_apply_notMem (φ := φ) z (k := x) fun hx => (hrange x).1 hx rfl
  obtain ⟨ha, hb, hc, hx, ho⟩ := coneShift_apply hne (FunOnFinite.linearMap ℝ ℝ φ z)
  have hmin : min (FunOnFinite.linearMap ℝ ℝ φ z a)
      (min (FunOnFinite.linearMap ℝ ℝ φ z b) (FunOnFinite.linearMap ℝ ℝ φ z c)) = z (w 2) := by
    rw [hEa, hEb, hEc, min_eq_right (show z (w 2) ≤ z (w 1) by linarith),
      min_eq_right (show z (w 2) ≤ z (w 0) by linarith)]
  rw [hmin] at ha hb hc hx
  have hv := injective_vecThree h1 h3 h5
  funext k
  by_cases hk : k = a ∨ k = b ∨ k = x
  · have hco : ∀ l, (stdSimplex.map ![a, b, x] (barycentric ⟨mergeChart (m t.1), hMt⟩) :
        Fin n → ℝ) (![a, b, x] l) = barycentric ⟨mergeChart (m t.1), hMt⟩ l :=
      fun l => map_apply_injective hv _ l
    rcases hk with rfl | rfl | rfl
    · refine ha.trans (Eq.trans ?_ (hco 0).symm)
      show _ = 1 - ∑ i, mergeChart (m t.1) i
      rw [Fin.sum_univ_two, hmt, e0, e1, hc0, hc1, hEa]
      linarith
    · refine hb.trans (Eq.trans ?_ (hco 1).symm)
      show _ = mergeChart (m t.1) 0
      rw [hmt, e0, hc0, hc1, hEb]
    · refine hx.trans (Eq.trans ?_ (hco 2).symm)
      show _ = mergeChart (m t.1) 1
      rw [hmt, e1, hc1, hEx]
      ring
  · push Not at hk
    have h0 : (stdSimplex.map ![a, b, x] (barycentric ⟨mergeChart (m t.1), hMt⟩) :
        Fin n → ℝ) k = 0 :=
      (map_mem_closedFace _ (s := {a, b, x}) (fun l => by fin_cases l <;> simp) _).2 k
        (by simp [hk.1, hk.2.1, hk.2.2])
    refine Eq.trans ?_ h0.symm
    by_cases hkc : k = c
    · rw [hkc, hc, hEc, sub_self]
    rw [ho k hk.1 hk.2.1 hkc hk.2.2]
    obtain ⟨i, rfl⟩ := (hrange k).2 hk.2.2
    rw [linearMap_apply_injective hφ]
    refine hz.2 i fun hi => ?_
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hi
    fin_cases l
    · exact hk.1 hwφ.1
    · exact hk.2.1 hwφ.2.1
    · exact hkc hwφ.2.2

end ShortProofs.TuraevViroExtended
