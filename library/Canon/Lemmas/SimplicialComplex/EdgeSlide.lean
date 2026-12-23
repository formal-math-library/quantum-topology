/-
A piecewise linear homeomorphism of the boundary of the tetrahedron in `ℕ → ℝ` that maps every
simplex onto itself and is not affine on an edge.
-/
import Canon.Lemmas.SimplicialComplex.OctahedralSubdivision
import Canon.Lemmas.SimplicialComplex.PLComposition

/-!
# Sliding a point along an edge of the tetrahedron

The map `edgeSlide : x ↦ x + (min(x₀, x₁) / 3) (e₁ - e₀)` of `ℕ → ℝ` takes the boundary of the
tetrahedron with vertices `e₀, e₁, e₂, e₃` onto itself, and each of its simplices onto itself.
It fixes the vertices and moves the midpoint of the edge `{e₀, e₁}` to the point
`(e₀ + 2 e₁) / 3`, so it is not affine on this edge. It is piecewise linear in both directions:
on the polyhedron of the octahedron, which subdivides the edges `{e₀, e₁}` and `{e₂, e₃}`, it is
the change between two linear subdivision maps, `foldOctaSeq` and `foldOctaThirdSeq`.

* `foldOctaThird`, `bijOn_foldOctaThird`, `foldOctaThirdSeq`: the subdivision map that sends the
  new vertex `4` to `(e₀ + 2 e₁) / 3`.
* `edgeSlide`, `foldOctaThirdSeq_eq_edgeSlide`: the slide and its relation to the two subdivision
  maps.
* `slidHomeo`, `isPLMap_slidHomeo`, `isPLMap_slidHomeo_symm`, `coarseHomeo_symm_slidHomeo`: the
  homeomorphism from the boundary of the tetrahedron to the sphere in `ℝ⁴` that slides the edge;
  it is piecewise linear in both directions, with transition `edgeSlide` to `coarseHomeo`.
* `edgeSlide_mem_convexHull`: the slide takes each simplex into itself.
* `not_exists_affineMap_edgeSlide`: the slide is not affine on the edge `{e₀, e₁}`.
-/

open Set

namespace Geometry.SimplicialComplex.StellarTetra

/-! ### A second subdivision map of the octahedron -/

/-- The linear map `(Fin 6 →₀ ℝ) → (Fin 4 →₀ ℝ)` that fixes the vertices `0, 1, 2, 3` and sends
the new vertex `4` to the point `(e₀ + 2 e₁) / 3` of the edge `{0, 1}` and the new vertex `5` to
the midpoint of the edge `{2, 3}`. -/
noncomputable def foldOctaThird : (Fin 6 →₀ ℝ) →ₗ[ℝ] (Fin 4 →₀ ℝ) :=
  Finsupp.linearCombination ℝ
    ![Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 2 1, Finsupp.single 3 1,
      Finsupp.single 0 (1 / 3) + Finsupp.single 1 (2 / 3),
      Finsupp.single 2 (1 / 2) + Finsupp.single 3 (1 / 2)]

theorem foldOctaThird_apply_zero (x : Fin 6 →₀ ℝ) : foldOctaThird x 0 = x 0 + x 4 / 3 := by
  simp [foldOctaThird, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_six]
  ring

theorem foldOctaThird_apply_one (x : Fin 6 →₀ ℝ) : foldOctaThird x 1 = x 1 + 2 * x 4 / 3 := by
  simp [foldOctaThird, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_six]
  ring

theorem foldOctaThird_apply_two (x : Fin 6 →₀ ℝ) : foldOctaThird x 2 = x 2 + x 5 / 2 := by
  simp [foldOctaThird, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_six]
  ring

theorem foldOctaThird_apply_three (x : Fin 6 →₀ ℝ) : foldOctaThird x 3 = x 3 + x 5 / 2 := by
  simp [foldOctaThird, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_six]
  ring

/-- The second subdivision map also restricts to a bijection from the polyhedron of the octahedron
onto the boundary of the standard tetrahedron. -/
theorem bijOn_foldOctaThird :
    BijOn foldOctaThird (onFinsupp (𝕜 := ℝ) octa).space (stdSimplexBoundary 3).space := by
  refine ⟨fun x hx => ?_, fun x hx x' hx' hxx' => ?_, fun y hy => ?_⟩
  · obtain ⟨h0, h1, h01, h23, h45⟩ := (mem_space_onFinsupp_octa x).1 hx
    have a0 := h0 0
    have a1 := h0 1
    have a2 := h0 2
    have a3 := h0 3
    have a4 := h0 4
    have a5 := h0 5
    refine (mem_space_stdSimplexBoundary 3 _).2 ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i
      · show 0 ≤ foldOctaThird x 0
        rw [foldOctaThird_apply_zero]
        linarith
      · show 0 ≤ foldOctaThird x 1
        rw [foldOctaThird_apply_one]
        linarith
      · show 0 ≤ foldOctaThird x 2
        rw [foldOctaThird_apply_two]
        linarith
      · show 0 ≤ foldOctaThird x 3
        rw [foldOctaThird_apply_three]
        linarith
    · rw [Fin.sum_univ_four, foldOctaThird_apply_zero, foldOctaThird_apply_one,
        foldOctaThird_apply_two, foldOctaThird_apply_three]
      linarith
    · rcases h45 with h | h
      · rcases h01 with h' | h'
        · exact ⟨0, by rw [foldOctaThird_apply_zero, h, h']; norm_num⟩
        · exact ⟨1, by rw [foldOctaThird_apply_one, h, h']; norm_num⟩
      · rcases h23 with h' | h'
        · exact ⟨2, by rw [foldOctaThird_apply_two, h, h']; norm_num⟩
        · exact ⟨3, by rw [foldOctaThird_apply_three, h, h']; norm_num⟩
  · obtain ⟨h0, -, h01, h23, -⟩ := (mem_space_onFinsupp_octa x).1 hx
    obtain ⟨h0', -, h01', h23', -⟩ := (mem_space_onFinsupp_octa x').1 hx'
    have e0 := congrArg (fun z : Fin 4 →₀ ℝ => z 0) hxx'
    have e1 := congrArg (fun z : Fin 4 →₀ ℝ => z 1) hxx'
    have e2 := congrArg (fun z : Fin 4 →₀ ℝ => z 2) hxx'
    have e3 := congrArg (fun z : Fin 4 →₀ ℝ => z 3) hxx'
    simp only [foldOctaThird_apply_zero, foldOctaThird_apply_one, foldOctaThird_apply_two,
      foldOctaThird_apply_three] at e0 e1 e2 e3
    have a0 := h0 0
    have a1 := h0 1
    have a2 := h0 2
    have a3 := h0 3
    have b0 := h0' 0
    have b1 := h0' 1
    have b2 := h0' 2
    have b3 := h0' 3
    ext i
    fin_cases i
    · show x 0 = x' 0
      rcases h01 with h | h <;> rcases h01' with h' | h' <;> linarith
    · show x 1 = x' 1
      rcases h01 with h | h <;> rcases h01' with h' | h' <;> linarith
    · show x 2 = x' 2
      rcases h23 with h | h <;> rcases h23' with h' | h' <;> linarith
    · show x 3 = x' 3
      rcases h23 with h | h <;> rcases h23' with h' | h' <;> linarith
    · show x 4 = x' 4
      rcases h01 with h | h <;> rcases h01' with h' | h' <;> linarith
    · show x 5 = x' 5
      rcases h23 with h | h <;> rcases h23' with h' | h' <;> linarith
  · obtain ⟨h0, h1, hz⟩ := (mem_space_stdSimplexBoundary 3 y).1 hy
    rw [Fin.sum_univ_four] at h1
    have a0 := h0 0
    have a1 := h0 1
    have a2 := h0 2
    have a3 := h0 3
    obtain ⟨m, hm⟩ : ∃ m, m = min (3 * y 0) (3 * y 1 / 2) := ⟨_, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n, n = min (y 2) (y 3) := ⟨_, rfl⟩
    have hm0 : m ≤ 3 * y 0 := hm ▸ min_le_left _ _
    have hm1 : m ≤ 3 * y 1 / 2 := hm ▸ min_le_right _ _
    have hn2 : n ≤ y 2 := hn ▸ min_le_left _ _
    have hn3 : n ≤ y 3 := hn ▸ min_le_right _ _
    have hm' : 0 ≤ m := hm ▸ le_min (by linarith) (by linarith)
    have hn' : 0 ≤ n := hn ▸ le_min a2 a3
    have hmin : m = 3 * y 0 ∨ m = 3 * y 1 / 2 :=
      (min_choice (3 * y 0) (3 * y 1 / 2)).imp hm.trans hm.trans
    have hnin : n = y 2 ∨ n = y 3 := (min_choice (y 2) (y 3)).imp hn.trans hn.trans
    have hzero : m = 0 ∨ n = 0 := by
      obtain ⟨i, hi⟩ := hz
      fin_cases i
      · exact Or.inl (le_antisymm (by
          have hi' : y 0 = 0 := hi
          linarith) hm')
      · exact Or.inl (le_antisymm (by
          have hi' : y 1 = 0 := hi
          linarith) hm')
      · exact Or.inr (le_antisymm (hi ▸ hn2) hn')
      · exact Or.inr (le_antisymm (hi ▸ hn3) hn')
    refine ⟨Finsupp.single 0 (y 0 - m / 3) + Finsupp.single 1 (y 1 - 2 * m / 3) +
      Finsupp.single 2 (y 2 - n) + Finsupp.single 3 (y 3 - n) + Finsupp.single 4 m +
      Finsupp.single 5 (2 * n), ?_, ?_⟩
    · refine (mem_space_onFinsupp_octa _).2 ⟨fun i => ?_, ?_, ?_, ?_, ?_⟩
      · fin_cases i <;> simp <;> linarith
      · simp
        linarith
      · rcases hmin with h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr (by simp [h]; ring)
      · rcases hnin with h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr (by simp [h])
      · rcases hzero with h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr (by simp [h])
    · ext i
      fin_cases i
      · simp [foldOctaThird_apply_zero]
      · simp [foldOctaThird_apply_one]
      · simp [foldOctaThird_apply_two]
      · simp [foldOctaThird_apply_three]

/-- On the polyhedron of the octahedron the two subdivision maps differ by a shear along the
edge `{0, 1}`. -/
theorem foldOctaThird_eq {w : Fin 6 →₀ ℝ} (hw : w ∈ (onFinsupp (𝕜 := ℝ) octa).space) :
    foldOctaThird w = foldOcta w + (min (foldOcta w 0) (foldOcta w 1) / 3) •
      (Finsupp.single 1 1 - Finsupp.single 0 1) := by
  obtain ⟨h0, -, h01, -, -⟩ := (mem_space_onFinsupp_octa w).1 hw
  have a0 := h0 0
  have a1 := h0 1
  have hmin : min (foldOcta w 0) (foldOcta w 1) = w 4 / 2 := by
    rw [foldOcta_apply_zero, foldOcta_apply_one]
    rcases h01 with h | h
    · rw [h, zero_add]
      exact min_eq_left (by linarith)
    · rw [h, zero_add]
      exact min_eq_right (by linarith)
  rw [hmin]
  ext i
  fin_cases i
  · simp [foldOctaThird_apply_zero, foldOcta_apply_zero]
    ring
  · simp [foldOctaThird_apply_one, foldOcta_apply_one]
    ring
  · simp [foldOctaThird_apply_two, foldOcta_apply_two]
  · simp [foldOctaThird_apply_three, foldOcta_apply_three]

/-! ### Sequences -/

/-- The second subdivision map of the octahedron on sequences. It fixes `e₀, …, e₃` and sends
`e₄` to `(e₀ + 2 e₁) / 3` and `e₅` to `(e₂ + e₃) / 2`. -/
noncomputable def foldOctaThirdSeq : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
  (toSeq 4 ∘ₗ foldOctaThird ∘ₗ
    (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 6)).symm.toLinearMap) ∘ₗ
    LinearMap.pi fun i : Fin 6 => LinearMap.proj (i : ℕ)

theorem foldOctaThirdSeq_eq (x : ℕ → ℝ) :
    foldOctaThirdSeq x = toSeq 4 (foldOctaThird (ofSeq 6 x)) :=
  rfl

theorem foldOctaThirdSeq_toSeq (x : Fin 6 →₀ ℝ) :
    foldOctaThirdSeq (toSeq 6 x) = toSeq 4 (foldOctaThird x) := by
  rw [foldOctaThirdSeq_eq, ofSeq_toSeq]

theorem continuous_foldOctaThirdSeq : Continuous foldOctaThirdSeq :=
  (LinearMap.continuous_of_finiteDimensional (toSeq 4 ∘ₗ foldOctaThird ∘ₗ
    (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 6)).symm.toLinearMap)).comp
    (continuous_pi fun i : Fin 6 => continuous_apply (i : ℕ))

/-- The slide of the edge `{e₀, e₁}`: the piecewise linear map
`x ↦ x + (min(x₀, x₁) / 3) (e₁ - e₀)` of `ℕ → ℝ`. -/
noncomputable def edgeSlide (x : ℕ → ℝ) : ℕ → ℝ :=
  x + (min (x 0) (x 1) / 3) • (vertex 1 - vertex 0)

theorem edgeSlide_toSeq (y : Fin 4 →₀ ℝ) :
    edgeSlide (toSeq 4 y) = toSeq 4 (y + (min (y 0) (y 1) / 3) •
      (Finsupp.single 1 1 - Finsupp.single 0 1)) := by
  have h0 : toSeq 4 y 0 = y 0 := toSeq_apply 4 y 0
  have h1 : toSeq 4 y 1 = y 1 := toSeq_apply 4 y 1
  have hv0 : vertex 0 = toSeq 4 (Finsupp.single 0 1) := vertex_eq_toSeq 4 0
  have hv1 : vertex 1 = toSeq 4 (Finsupp.single 1 1) := vertex_eq_toSeq 4 1
  rw [edgeSlide, h0, h1, hv0, hv1, map_add, map_smul, map_sub]

section Complexes

open scoped Classical

/-- On the polyhedron of the octahedron, the second subdivision map is the first one followed by
the slide. -/
theorem foldOctaThirdSeq_eq_edgeSlide {z : ℕ → ℝ} (hz : z ∈ octahedron.space) :
    foldOctaThirdSeq z = edgeSlide (foldOctaSeq z) := by
  rw [space_octahedron] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  rw [foldOctaThirdSeq_toSeq, foldOctaSeq_toSeq, edgeSlide_toSeq, foldOctaThird_eq hw]

theorem bijOn_foldOctaThirdSeq : BijOn foldOctaThirdSeq octahedron.space coarse.space := by
  rw [space_octahedron, space_coarse]
  exact bijOn_image_image bijOn_foldOctaThird (toSeq_injective 4) foldOctaThirdSeq_toSeq

/-- The homeomorphism from the octahedron to the boundary of the tetrahedron in `ℕ → ℝ`: the
subdivision map. -/
noncomputable def octahedronToCoarse : octahedron.space ≃ₜ coarse.space :=
  homeomorphOfLinearBijOn isCombinatorialManifold_octahedron.1 foldOctaSeq continuous_foldOctaSeq
    bijOn_foldOctaSeq

/-- The homeomorphism from the octahedron to the sphere in `ℝ⁴`: the second subdivision map
followed by the first four coordinates. -/
noncomputable def octahedronThirdHomeo : octahedron.space ≃ₜ tetraR4.space :=
  homeomorphOfLinearBijOn isCombinatorialManifold_octahedron.1 (seqToR4 ∘ₗ foldOctaThirdSeq)
    (continuous_seqToR4.comp continuous_foldOctaThirdSeq)
    (bijOn_seqToR4.comp bijOn_foldOctaThirdSeq)

/-- The homeomorphism from the boundary of the tetrahedron in `ℕ → ℝ` to the sphere in `ℝ⁴` that
slides the edge `{e₀, e₁}`: the slide followed by the first four coordinates. -/
noncomputable def slidHomeo : coarse.space ≃ₜ tetraR4.space :=
  octahedronToCoarse.symm.trans octahedronThirdHomeo

theorem foldOctaSeq_octahedronToCoarse_symm (x : coarse.space) :
    foldOctaSeq (octahedronToCoarse.symm x : ℕ → ℝ) = x :=
  apply_homeomorphOfLinearBijOn_symm _ _ _ _ x

theorem slidHomeo_apply (x : coarse.space) :
    (slidHomeo x : EuclideanSpace ℝ (Fin 4)) = seqToR4 (edgeSlide x) := by
  show seqToR4 (foldOctaThirdSeq (octahedronToCoarse.symm x : ℕ → ℝ)) = _
  rw [foldOctaThirdSeq_eq_edgeSlide (octahedronToCoarse.symm x).2,
    foldOctaSeq_octahedronToCoarse_symm]

/-- The slide takes the boundary of the tetrahedron into itself. -/
theorem edgeSlide_mem_space_coarse (x : coarse.space) : edgeSlide x ∈ coarse.space := by
  rw [← foldOctaSeq_octahedronToCoarse_symm x,
    ← foldOctaThirdSeq_eq_edgeSlide (octahedronToCoarse.symm x).2]
  exact bijOn_foldOctaThirdSeq.mapsTo (octahedronToCoarse.symm x).2

theorem isPLMap_slidHomeo :
    coarse.IsPLMap fun x => (slidHomeo x : EuclideanSpace ℝ (Fin 4)) :=
  have hf : coarse.IsPLMap fun x => (octahedronToCoarse.symm x : ℕ → ℝ) :=
    isPLMap_homeomorphOfLinearBijOn_symm _ isCombinatorialManifold_coarse.1 _ _ _
  have hg : octahedron.IsPLMap fun z => (octahedronThirdHomeo z : EuclideanSpace ℝ (Fin 4)) :=
    isPLMap_homeomorphOfLinearBijOn _ _ _ _
  ⟨hf.1, exists_subdivision_comp (fun x => octahedronToCoarse.symm x)
    (fun z => (octahedronThirdHomeo z : EuclideanSpace ℝ (Fin 4))) hf.2 hg.2⟩

theorem isPLMap_slidHomeo_symm : tetraR4.IsPLMap fun y => (slidHomeo.symm y : ℕ → ℝ) :=
  have hf : tetraR4.IsPLMap fun y => (octahedronThirdHomeo.symm y : ℕ → ℝ) :=
    isPLMap_homeomorphOfLinearBijOn_symm _ isCombinatorialManifold_tetraR4.1 _ _ _
  have hg : octahedron.IsPLMap fun z => (octahedronToCoarse z : ℕ → ℝ) :=
    isPLMap_homeomorphOfLinearBijOn _ _ _ _
  ⟨hf.1, exists_subdivision_comp (fun y => octahedronThirdHomeo.symm y)
    (fun z => (octahedronToCoarse z : ℕ → ℝ)) hf.2 hg.2⟩

/-- The transition from the slid triangulation to the coarse one is the slide. -/
theorem coarseHomeo_symm_slidHomeo (x : coarse.space) :
    (coarseHomeo.symm (slidHomeo x) : ℕ → ℝ) = edgeSlide x :=
  congrArg Subtype.val ((coarseHomeo.symm_apply_eq
    (x := ⟨edgeSlide x, edgeSlide_mem_space_coarse x⟩)).2 (Subtype.ext (slidHomeo_apply x)))

/-! ### The slide preserves the simplices and is not affine -/

/-- The slide takes each simplex of the boundary of the tetrahedron into itself. -/
theorem edgeSlide_mem_convexHull {s : Finset (ℕ → ℝ)} (hs : s ∈ coarse.faces) {x : ℕ → ℝ}
    (hx : x ∈ convexHull ℝ (s : Set (ℕ → ℝ))) : edgeSlide x ∈ convexHull ℝ (s : Set (ℕ → ℝ)) := by
  obtain ⟨_, ⟨u, -, rfl⟩, rfl⟩ := hs
  beta_reduce at hx ⊢
  rw [Finset.coe_image, ← (toSeq 4).image_convexHull] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  rw [edgeSlide_toSeq]
  refine ⟨_, ?_, rfl⟩
  rw [mem_convexHull_image_single] at hy ⊢
  obtain ⟨h0, h1, hz⟩ := hy
  have a0 := h0 0
  have a1 := h0 1
  obtain ⟨m, hm⟩ : ∃ m, m = min (y 0) (y 1) := ⟨_, rfl⟩
  rw [← hm]
  have hm0 : m ≤ y 0 := hm ▸ min_le_left _ _
  have hm1 : m ≤ y 1 := hm ▸ min_le_right _ _
  have hm' : 0 ≤ m := hm ▸ le_min a0 a1
  have c0 : (y + (m / 3) • (Finsupp.single 1 1 - Finsupp.single 0 1) : Fin 4 →₀ ℝ) 0 =
      y 0 - m / 3 := by
    simp
    ring
  have c1 : (y + (m / 3) • (Finsupp.single 1 1 - Finsupp.single 0 1) : Fin 4 →₀ ℝ) 1 =
      y 1 + m / 3 := by
    simp
  have c2 : (y + (m / 3) • (Finsupp.single 1 1 - Finsupp.single 0 1) : Fin 4 →₀ ℝ) 2 =
      y 2 := by
    simp
  have c3 : (y + (m / 3) • (Finsupp.single 1 1 - Finsupp.single 0 1) : Fin 4 →₀ ℝ) 3 =
      y 3 := by
    simp
  have hzero : ∀ i, i ∉ u →
      (y + (m / 3) • (Finsupp.single 1 1 - Finsupp.single 0 1) : Fin 4 →₀ ℝ) i = 0 := by
    intro i hi
    have hyi := hz i hi
    fin_cases i
    · have hy0 : y 0 = 0 := hyi
      exact c0.trans (by linarith)
    · have hy1 : y 1 = 0 := hyi
      exact c1.trans (by linarith)
    · exact c2.trans hyi
    · exact c3.trans hyi
  have hsum : ∑ i, y i = 1 := by
    rw [← h1]
    exact (Finset.sum_subset (Finset.subset_univ u) fun i _ hi => hz i hi).symm
  refine ⟨fun i => ?_, ?_, hzero⟩
  · fin_cases i
    · show 0 ≤ (y + (m / 3) • (Finsupp.single 1 1 - Finsupp.single 0 1) : Fin 4 →₀ ℝ) 0
      rw [c0]
      linarith
    · show 0 ≤ (y + (m / 3) • (Finsupp.single 1 1 - Finsupp.single 0 1) : Fin 4 →₀ ℝ) 1
      rw [c1]
      linarith
    · show 0 ≤ (y + (m / 3) • (Finsupp.single 1 1 - Finsupp.single 0 1) : Fin 4 →₀ ℝ) 2
      rw [c2]
      exact h0 2
    · show 0 ≤ (y + (m / 3) • (Finsupp.single 1 1 - Finsupp.single 0 1) : Fin 4 →₀ ℝ) 3
      rw [c3]
      exact h0 3
  · rw [Finset.sum_subset (Finset.subset_univ u) fun i _ hi => hzero i hi, Fin.sum_univ_four,
      c0, c1, c2, c3]
    rw [Fin.sum_univ_four] at hsum
    linarith

theorem edgeSlide_vertex_zero : edgeSlide (vertex 0) = vertex 0 := by
  simp [edgeSlide, vertex_apply]

theorem edgeSlide_vertex_one : edgeSlide (vertex 1) = vertex 1 := by
  simp [edgeSlide, vertex_apply]

/-- The slide is not affine on the edge `{e₀, e₁}`: it fixes the two vertices and moves the
midpoint. -/
theorem not_exists_affineMap_edgeSlide :
    ¬ ∃ g : (ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ), ∀ x ∈ convexHull ℝ (edge : Set (ℕ → ℝ)),
      edgeSlide x = g x := by
  rintro ⟨g, hg⟩
  have h0 := hg _ (subset_convexHull ℝ _ (Finset.mem_coe.2 vertex_zero_mem_edge))
  have h1 := hg _ (subset_convexHull ℝ _ (Finset.mem_coe.2 vertex_one_mem_edge))
  have hm := hg _ edgeMidpoint_mem_convexHull
  rw [edgeSlide_vertex_zero] at h0
  rw [edgeSlide_vertex_one] at h1
  have hgm : g edgeMidpoint = edgeMidpoint := by
    unfold edgeMidpoint
    rw [Convex.combo_affine_apply (by norm_num), ← h0, ← h1]
  rw [hgm] at hm
  have h := congrFun hm 1
  simp [edgeSlide, edgeMidpoint, vertex_apply] at h

end Complexes

end Geometry.SimplicialComplex.StellarTetra
