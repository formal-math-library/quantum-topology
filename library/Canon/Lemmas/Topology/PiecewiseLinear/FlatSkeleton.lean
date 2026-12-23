/-
The 2-skeleton of the 4-simplex laid flat in a box of four-space.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.CubeEmbedding
import Canon.Lemmas.Topology.PiecewiseLinear.SkeletonModel

/-!
# The 2-skeleton of the 4-simplex as a shadow

The first four of five barycentric weights place the 2-skeleton of the 4-simplex in `ℝ⁴`.  Near
a vertex, an edge or a triangle the weights on the other labels, taken up to their minimum,
straighten it to the cone on the edges of a tetrahedron, the triple line or the disc, and the
minimum is the coordinate across it.

* `SimplexSkeleton.flatSkeleton`, `SimplexSkeleton.flatBox`: the skeleton and a box around it.
* `SimplexSkeleton.exists_chart_vertex`, `SimplexSkeleton.exists_chart_edge`,
  `SimplexSkeleton.exists_chart_triangle`: the charts.
* `SimplexSkeleton.isPreconnected_flatSkeleton`: it is connected.
-/

noncomputable section

namespace SimplexSkeleton

open Set Topology Geometry Geometry.SimplicialComplex SpineModel

/-- The first four of five weights. -/
def project : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  LinearMap.pi fun m => LinearMap.proj m.castSucc

/-- Five weights of total one with the given first four. -/
def restore (y : Fin 4 → ℝ) : Fin 5 → ℝ :=
  Fin.snoc y (1 - ∑ m, y m)

/-- The 2-skeleton of the 4-simplex in four-space. -/
def flatSkeleton : Set (Fin 4 → ℝ) :=
  project '' skeleton

/-- A box around it. -/
def flatBox : Set (Fin 4 → ℝ) :=
  Icc (fun _ => -2) fun _ => 2

/-- Five weights of total one are restored from the first four. -/
theorem restore_project {z : Fin 5 → ℝ} (hz : ∑ m, z m = 1) : restore (project z) = z := by
  funext m
  refine Fin.lastCases ?_ (fun l => ?_) m
  · rw [Fin.sum_univ_castSucc] at hz
    simp only [restore, project, Fin.snoc_last, LinearMap.pi_apply, LinearMap.proj_apply]
    linarith
  · simp [restore, project]

/-- The first four weights determine weights of total one. -/
theorem eq_of_project_eq {z w : Fin 5 → ℝ} (hz : ∑ m, z m = 1) (hw : ∑ m, w m = 1)
    (h : project z = project w) : z = w := by
  rw [← restore_project hz, h, restore_project hw]

/-- Membership in the flat skeleton, through weights of total one. -/
theorem project_mem_iff {z : Fin 5 → ℝ} (hz : ∑ m, z m = 1) :
    project z ∈ flatSkeleton ↔ z ∈ skeleton := by
  refine ⟨?_, mem_image_of_mem _⟩
  rintro ⟨w, hw, e⟩
  exact eq_of_project_eq hw.2.1 hz e ▸ hw

/-- The flat skeleton is a compact polyhedron. -/
theorem isCompactPolyhedron_flatSkeleton : IsCompactPolyhedron flatSkeleton := by
  classical
  obtain ⟨T, hT, hTs⟩ := isCompactPolyhedron_skeleton
  have hi : InjOn project T.space := fun z hz w hw e => by
    rw [hTs] at hz hw
    exact eq_of_project_eq hz.2.1 hw.2.1 e
  exact ⟨T.imageOfInjOn project hi, finite_faces_imageOfInjOn _ _ _ hT,
    (space_imageOfInjOn _ _ _).trans (by rw [hTs]; rfl)⟩

/-- A point of the skeleton keeps its kind in four-space. -/
theorem kind_flatSkeleton {z : Fin 5 → ℝ} {m : Set (Fin 3 → ℝ)} (h0 : (0 : Fin 3 → ℝ) ∈ m)
    (h : IsPLPointOfKind skeleton m z) : IsPLPointOfKind flatSkeleton m (project z) := by
  obtain ⟨T, hT, hTs⟩ := isCompactPolyhedron_skeleton
  exact h.affine h0 project.toAffineMap
    (fun a ha b hb e => eq_of_project_eq ha.2.1 hb.2.1 e)
    project.continuous_of_finiteDimensional Subset.rfl
    (hTs ▸ isCompact_space_of_finite_faces hT) self_mem_nhdsWithin

/-- Five functions of total one on the cube that straighten the skeleton give a chart of the flat
skeleton in the box. -/
theorem exists_chart_of_weights {z : Fin 5 → ℝ} {m : Set (Fin 3 → ℝ)}
    (G : (Fin 4 → ℝ) → Fin 5 → ℝ) (hsum : ∀ p, ∑ l, G p l = 1)
    (hinj : InjOn G (Icc (-1) 1)) (h0 : G 0 = z)
    (hbd : ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, ∀ l, |G p l| ≤ 2)
    (hcells : ∃ T : SimplicialComplex ℝ (Fin 4 → ℝ), T.faces.Finite ∧ T.space = Icc (-1) 1 ∧
      ∀ σ ∈ T.faces, ∃ g : (Fin 4 → ℝ) →ᵃ[ℝ] (Fin 5 → ℝ),
        EqOn G g (convexHull ℝ (σ : Set (Fin 4 → ℝ))))
    (hiff : ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, G p ∈ skeleton ↔ ![p 0, p 1, p 2] ∈ m ∧ p 3 = 0) :
    ∃ g : (Fin 4 → ℝ) → Fin 4 → ℝ, IsPLEmbeddingOn (Icc (-1) 1) g ∧ g 0 = project z ∧
      g '' Icc (-1) 1 ⊆ flatBox ∧ g '' Icc (-1) 1 ∈ 𝓝[flatBox] project z ∧
        ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, g p ∈ flatSkeleton ↔ ![p 0, p 1, p 2] ∈ m ∧ p 3 = 0 := by
  obtain ⟨T, hT, hTs, hG⟩ := hcells
  have hPL : IsPLEmbeddingOn (Icc (-1) 1) fun p => project (G p) := by
    refine isPLEmbeddingOn_of_cells T hT hTs
      (fun p hp q hq e => hinj hp hq (eq_of_project_eq (hsum p) (hsum q) e)) fun σ hσ => ?_
    obtain ⟨g, hg⟩ := hG σ hσ
    exact ⟨project.toAffineMap.comp g, fun p hp => congrArg project (hg hp)⟩
  refine ⟨_, hPL, congrArg project h0, ?_, ?_, fun p hp => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨fun l => (abs_le.1 (hbd p hp l.castSucc)).1, fun l => (abs_le.1 (hbd p hp l.castSucc)).2⟩
  · refine mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 ?_)
    rw [← h0]
    exact mem_interior_image_cube (Module.finrank_fin_fun ℝ) hPL
  · rw [project_mem_iff (hsum p)]
    exact hiff p hp

/-- A coordinate of the cube of four-space. -/
abbrev coord (k : Fin 4) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj k

/-! ### Triangles -/

/-- At an inner point of a triangle the skeleton is a plane in a hyperplane. -/
theorem exists_chart_triangle {z : Fin 5 → ℝ} {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hi : 0 < z i) (hj : 0 < z j) (hk : 0 < z k) (hz : z i + z j + z k = 1)
    (hrest : ∀ n, n ≠ i → n ≠ j → n ≠ k → z n = 0) :
    ∃ g : (Fin 4 → ℝ) → Fin 4 → ℝ, IsPLEmbeddingOn (Icc (-1) 1) g ∧ g 0 = project z ∧
      g '' Icc (-1) 1 ⊆ flatBox ∧ g '' Icc (-1) 1 ∈ 𝓝[flatBox] project z ∧
        ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, g p ∈ flatSkeleton ↔ ![p 0, p 1, p 2] ∈ disc ∧ p 3 = 0 := by
  classical
  obtain ⟨l, r, hlr, hli, hlj, hlk, hri, hrj, hrk, hall⟩ : ∃ l r : Fin 5, l ≠ r ∧ l ≠ i ∧ l ≠ j ∧
      l ≠ k ∧ r ≠ i ∧ r ≠ j ∧ r ≠ k ∧ ∀ n, n = i ∨ n = j ∨ n = k ∨ n = l ∨ n = r :=
    (by decide : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → ∃ l r : Fin 5, l ≠ r ∧ l ≠ i ∧ l ≠ j ∧
      l ≠ k ∧ r ≠ i ∧ r ≠ j ∧ r ≠ k ∧ ∀ n, n = i ∨ n = j ∨ n = k ∨ n = l ∨ n = r) i j k hij hik hjk
  set ε := min (z i) (min (z j) (z k)) / 5 with hε
  have hε0 : 0 < ε := by positivity
  have hεi : 5 * ε ≤ z i := by rw [hε]; linarith [min_le_left (z i) (min (z j) (z k))]
  have hεj : 5 * ε ≤ z j := by
    rw [hε]; linarith [min_le_right (z i) (min (z j) (z k)), min_le_left (z j) (z k)]
  have hεk : 5 * ε ≤ z k := by
    rw [hε]; linarith [min_le_right (z i) (min (z j) (z k)), min_le_right (z j) (z k)]
  let L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) := LinearMap.pi fun n =>
    if n = i then ε • coord 0 else if n = j then ε • coord 1 else if n = l then ε • coord 2
      else if n = r then ε • coord 3 else -(ε • (coord 0 + coord 1 + coord 2 + coord 3))
  let A : (Fin 4 → ℝ) →ᵃ[ℝ] (Fin 5 → ℝ) := L.toAffineMap + AffineMap.const ℝ _ z
  have ai : ∀ p, A p i = z i + ε * p 0 := fun p => by simp [A, L, coord]; ring
  have aj : ∀ p, A p j = z j + ε * p 1 := fun p => by simp [A, L, coord, hij.symm]; ring
  have al : ∀ p, A p l = ε * p 2 := fun p => by
    simp [A, L, coord, hli, hlj, hrest l hli hlj hlk]
  have ar : ∀ p, A p r = ε * p 3 := fun p => by
    simp [A, L, coord, hri, hrj, hlr.symm, hrest r hri hrj hrk]
  have ak : ∀ p, A p k = z k - ε * (p 0 + p 1 + p 2 + p 3) := fun p => by
    simp [A, L, coord, hik.symm, hjk.symm, hlk.symm, hrk.symm]; ring
  have hu : ({i, j, k, l, r} : Finset (Fin 5)) = Finset.univ := by
    ext n; simpa using hall n
  have hs : ∀ w : Fin 5 → ℝ, ∑ n, w n = w i + w j + w k + w l + w r := fun w => by
    rw [← hu, Finset.sum_insert (by simp [hij, hik, hli.symm, hri.symm]),
      Finset.sum_insert (by simp [hjk, hlj.symm, hrj.symm]),
      Finset.sum_insert (by simp [hlk.symm, hrk.symm]), Finset.sum_pair hlr]
    ring
  have habs : ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, ∀ n, -ε ≤ ε * p n ∧ ε * p n ≤ ε := fun p hp n =>
    ⟨by have : -1 ≤ p n := hp.1 n
        nlinarith, by have : p n ≤ 1 := hp.2 n
                      nlinarith⟩
  refine exists_chart_of_weights A (fun p => ?_) ?_ ?_ (fun p hp => ?_) ?_ fun p hp => ?_
  · rw [hs, ai, aj, ak, al, ar]; linarith
  · intro p _ q _ e
    have e0 := congrFun e i; rw [ai, ai] at e0
    have e1 := congrFun e j; rw [aj, aj] at e1
    have e2 := congrFun e l; rw [al, al] at e2
    have e3 := congrFun e r; rw [ar, ar] at e3
    funext n
    fin_cases n
    · exact mul_left_cancel₀ hε0.ne' (by linarith : ε * p 0 = ε * q 0)
    · exact mul_left_cancel₀ hε0.ne' (by linarith : ε * p 1 = ε * q 1)
    · exact mul_left_cancel₀ hε0.ne' e2
    · exact mul_left_cancel₀ hε0.ne' e3
  · simp [A, L]
  · obtain ⟨a0, b0⟩ := habs p hp 0
    obtain ⟨a1, b1⟩ := habs p hp 1
    obtain ⟨a2, b2⟩ := habs p hp 2
    obtain ⟨a3, b3⟩ := habs p hp 3
    intro n
    rcases hall n with rfl | rfl | rfl | rfl | rfl <;>
      simp only [ai, aj, ak, al, ar, abs_le] <;> constructor <;> nlinarith
  · obtain ⟨T, hT, hTs, -⟩ := exists_space_eq_Icc (-1 : Fin 4 → ℝ) 1 (L := ∅) finite_empty
    exact ⟨T, hT, hTs, fun σ _ => ⟨A, fun _ _ => rfl⟩⟩
  · obtain ⟨a0, b0⟩ := habs p hp 0
    obtain ⟨a1, b1⟩ := habs p hp 1
    obtain ⟨a2, b2⟩ := habs p hp 2
    obtain ⟨a3, b3⟩ := habs p hp 3
    have pi' : 0 < A p i := by rw [ai]; linarith
    have pj : 0 < A p j := by rw [aj]; linarith
    have pk : 0 < A p k := by rw [ak]; linarith
    constructor
    · rintro ⟨-, -, a, b, c, habc⟩
      have hz' : A p l = 0 ∧ A p r = 0 := by
        have hsub : ({i, j, k} : Finset (Fin 5)) ⊆ {a, b, c} := by
          intro n hn
          by_contra h
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
          have h0 := habc n h.1 h.2.1 h.2.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hn
          rcases hn with rfl | rfl | rfl <;> linarith
        have heq := Finset.eq_of_subset_of_card_le hsub (Finset.card_le_three.trans
          (by rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk]))
        have out : ∀ n, n ≠ i → n ≠ j → n ≠ k → A p n = 0 := by
          intro n h1 h2 h3
          refine habc n (fun h => ?_) (fun h => ?_) fun h => ?_
          all_goals
            have hm : n ∈ ({i, j, k} : Finset (Fin 5)) := heq ▸ by simp [h]
            simp [h1, h2, h3] at hm
        exact ⟨out l hli hlj hlk, out r hri hrj hrk⟩
      rw [al, ar, mul_eq_zero, mul_eq_zero] at hz'
      refine ⟨⟨?_, ?_, ?_⟩, hz'.2.resolve_left hε0.ne'⟩
      · simpa using hz'.1.resolve_left hε0.ne'
      · simpa [abs_le] using ⟨(hp.1 0 : -1 ≤ p 0), (hp.2 0 : p 0 ≤ 1)⟩
      · simpa [abs_le] using ⟨(hp.1 1 : -1 ≤ p 1), (hp.2 1 : p 1 ≤ 1)⟩
    · rintro ⟨⟨h2, -, -⟩, h3⟩
      simp only [Matrix.cons_val] at h2
      refine ⟨fun n => ?_, ?_, i, j, k, fun n h1 h2' h3' => ?_⟩
      · rcases hall n with rfl | rfl | rfl | rfl | rfl
        exacts [pi'.le, pj.le, pk.le, by simp [al, h2], by simp [ar, h3]]
      · rw [hs, ai, aj, ak, al, ar]; linarith
      · rcases hall n with rfl | rfl | rfl | rfl | rfl
        exacts [absurd rfl h1, absurd rfl h2', absurd rfl h3', by simp [al, h2], by simp [ar, h3]]

/-! ### Edges -/

/-- The weights on three labels of a point of the slab over an edge are weights of two triangles
exactly on the triple line. -/
theorem edgeWeights_iff {t y z h μ : ℝ} (ht : -1 ≤ t ∧ t ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1)
    (hz : -1 ≤ z ∧ z ≤ 1) (hm : μ ≤ y ∧ μ ≤ z ∧ μ ≤ 0 ∧ (μ = y ∨ μ = z ∨ μ = 0)) :
    ((0 ≤ y - μ + h ∧ 0 ≤ z - μ + h ∧ 0 ≤ -μ + h) ∧
      ((y - μ + h = 0 ∧ z - μ + h = 0) ∨ (y - μ + h = 0 ∧ -μ + h = 0) ∨
        (z - μ + h = 0 ∧ -μ + h = 0))) ↔
      ![t, y, z] ∈ tripleLine ∧ h = 0 := by
  simp only [mem_tripleLine_iff, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
    abs_le]
  obtain ⟨m1, m2, m0, hm⟩ := hm
  constructor
  · rintro ⟨⟨n0, n1, n2⟩, hzero⟩
    rcases hzero with ⟨z0, z1⟩ | ⟨z0, z1⟩ | ⟨z0, z1⟩ <;> rcases hm with e | e | e
    all_goals
      have h3 : h = 0 := by linarith
      refine ⟨⟨ht, ?_⟩, h3⟩
      first
        | exact .inl ⟨by linarith, by linarith, by linarith⟩
        | exact .inr (.inl ⟨by linarith, by linarith, by linarith⟩)
        | exact .inr (.inr ⟨by linarith, by linarith, by linarith⟩)
  · rintro ⟨⟨-, hw⟩, rfl⟩
    grind

/-- At an inner point of an edge the skeleton is a triple line in a hyperplane. -/
theorem exists_chart_edge {z : Fin 5 → ℝ} {i j : Fin 5} (hij : i ≠ j) (hi : 0 < z i)
    (hj : 0 < z j) (hz : z i + z j = 1) (hrest : ∀ n, n ≠ i → n ≠ j → z n = 0) :
    ∃ g : (Fin 4 → ℝ) → Fin 4 → ℝ, IsPLEmbeddingOn (Icc (-1) 1) g ∧ g 0 = project z ∧
      g '' Icc (-1) 1 ⊆ flatBox ∧ g '' Icc (-1) 1 ∈ 𝓝[flatBox] project z ∧
        ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1,
          g p ∈ flatSkeleton ↔ ![p 0, p 1, p 2] ∈ tripleLine ∧ p 3 = 0 := by
  classical
  obtain ⟨k₀, k₁, k₂, h01, h02, h12, k0i, k0j, k1i, k1j, k2i, k2j, hall⟩ :
      ∃ a b c : Fin 5, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j ∧ c ≠ i ∧ c ≠ j ∧
        ∀ n, n = i ∨ n = j ∨ n = a ∨ n = b ∨ n = c :=
    (by decide : ∀ i j : Fin 5, i ≠ j → ∃ a b c : Fin 5, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ i ∧ a ≠ j ∧
      b ≠ i ∧ b ≠ j ∧ c ≠ i ∧ c ≠ j ∧ ∀ n, n = i ∨ n = j ∨ n = a ∨ n = b ∨ n = c) i j hij
  set ε := min (z i) (z j) / 20 with hε
  have hε0 : 0 < ε := by positivity
  have hεi : 20 * ε ≤ z i := by rw [hε]; linarith [min_le_left (z i) (z j)]
  have hεj : 20 * ε ≤ z j := by rw [hε]; linarith [min_le_right (z i) (z j)]
  -- the three weights, up to their minimum
  let μ : (Fin 4 → ℝ) → ℝ := fun p => min (min (p 1) (p 2)) 0
  let u : (Fin 4 → ℝ) → Fin 5 → ℝ := fun p n =>
    if n = k₀ then p 1 - μ p + p 3 else if n = k₁ then p 2 - μ p + p 3 else -μ p + p 3
  let S : (Fin 4 → ℝ) → ℝ := fun p => p 1 + p 2 - 3 * μ p + 3 * p 3
  let G : (Fin 4 → ℝ) → Fin 5 → ℝ := fun p n =>
    if n = i then z i + ε * (p 0 - S p / 2) else if n = j then z j + ε * (-p 0 - S p / 2)
      else ε * u p n
  have gi : ∀ p, G p i = z i + ε * (p 0 - S p / 2) := fun p => by simp [G]
  have gj : ∀ p, G p j = z j + ε * (-p 0 - S p / 2) := fun p => by simp [G, hij.symm]
  have g0 : ∀ p, G p k₀ = ε * (p 1 - μ p + p 3) := fun p => by simp [G, u, k0i, k0j]
  have g1 : ∀ p, G p k₁ = ε * (p 2 - μ p + p 3) := fun p => by simp [G, u, k1i, k1j, h01.symm]
  have g2 : ∀ p, G p k₂ = ε * (-μ p + p 3) := fun p => by
    simp [G, u, k2i, k2j, h02.symm, h12.symm]
  have hu : ({i, j, k₀, k₁, k₂} : Finset (Fin 5)) = Finset.univ := by
    ext n; simpa using hall n
  have hs : ∀ w : Fin 5 → ℝ, ∑ n, w n = w i + w j + w k₀ + w k₁ + w k₂ := fun w => by
    rw [← hu, Finset.sum_insert (by simp [hij, k0i.symm, k1i.symm, k2i.symm]),
      Finset.sum_insert (by simp [k0j.symm, k1j.symm, k2j.symm]),
      Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]
    ring
  have hμ : ∀ p, μ p ≤ p 1 ∧ μ p ≤ p 2 ∧ μ p ≤ 0 ∧ (μ p = p 1 ∨ μ p = p 2 ∨ μ p = 0) := by
    intro p
    simp only [μ]
    grind
  have hbox : ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, ∀ n, -1 ≤ p n ∧ p n ≤ 1 := fun p hp n =>
    ⟨hp.1 n, hp.2 n⟩
  have hb : ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, 0 < G p i ∧ 0 < G p j ∧ ∀ n, |G p n| ≤ 2 := by
    intro p hp
    have b0 := hbox p hp 0
    have b1 := hbox p hp 1
    have b2 := hbox p hp 2
    have b3 := hbox p hp 3
    obtain ⟨m1, m2, m0, hm⟩ := hμ p
    have m' : -1 ≤ μ p := by rcases hm with h | h | h <;> linarith
    have hS : -5 ≤ S p ∧ S p ≤ 8 := by
      simp only [S]
      constructor <;> linarith
    refine ⟨by rw [gi]; nlinarith, by rw [gj]; nlinarith, fun n => ?_⟩
    rcases hall n with rfl | rfl | rfl | rfl | rfl <;>
      simp only [gi, gj, g0, g1, g2, abs_le] <;> constructor <;> nlinarith
  refine exists_chart_of_weights G (fun p => ?_) ?_ ?_ (fun p hp => (hb p hp).2.2) ?_
    fun p hp => ?_
  · rw [hs, gi, gj, g0, g1, g2]
    simp only [S]
    linear_combination hz
  · intro p _ q _ e
    have ei := congrFun e i; rw [gi, gi] at ei
    have e0 := congrFun e k₀; rw [g0, g0] at e0
    have e1 := congrFun e k₁; rw [g1, g1] at e1
    have e2 := congrFun e k₂; rw [g2, g2] at e2
    have d0 := mul_left_cancel₀ hε0.ne' e0
    have d1 := mul_left_cancel₀ hε0.ne' e1
    have d2 := mul_left_cancel₀ hε0.ne' e2
    obtain ⟨m1, m2, m0, hm⟩ := hμ p
    obtain ⟨n1, n2, n0, hn⟩ := hμ q
    have hp3 : p 3 = q 3 := by
      rcases hm with h | h | h <;> rcases hn with h' | h' | h' <;> linarith
    have hp0 : p 0 = q 0 := by
      have := mul_left_cancel₀ hε0.ne' (show ε * (p 0 - S p / 2) = ε * (q 0 - S q / 2) by linarith)
      simp only [S] at this
      linarith
    funext n
    fin_cases n
    exacts [hp0, (by linarith : p 1 = q 1), (by linarith : p 2 = q 2), hp3]
  · funext n
    rcases hall n with rfl | rfl | rfl | rfl | rfl <;>
      simp [gi, gj, g0, g1, g2, μ, S, hrest _ k0i k0j, hrest _ k1i k1j, hrest _ k2i k2j]
  · obtain ⟨T, hT, hTs, hsign⟩ := exists_space_eq_Icc (-1 : Fin 4 → ℝ) 1
      (L := {(coord 1).toAffineMap, (coord 2).toAffineMap, (coord 1 - coord 2).toAffineMap})
      (toFinite _)
    refine ⟨T, hT, hTs, fun σ hσ => ?_⟩
    obtain ⟨M, hM⟩ : ∃ M : (Fin 4 → ℝ) →ₗ[ℝ] ℝ,
        ∀ p ∈ convexHull ℝ (σ : Set (Fin 4 → ℝ)), μ p = M p := by
      have s12 := hsign σ hσ (coord 1 - coord 2).toAffineMap (by simp)
      have s1 := hsign σ hσ (coord 1).toAffineMap (by simp)
      have s2 := hsign σ hσ (coord 2).toAffineMap (by simp)
      simp [coord] at s12 s1 s2
      rcases s12 with h | h
      · rcases s2 with h' | h'
        · exact ⟨0, fun p hp => by simp [μ, h p hp, h' p hp]⟩
        · exact ⟨coord 2, fun p hp => by simp [μ, coord, h p hp, h' p hp]⟩
      · rcases s1 with h' | h'
        · exact ⟨0, fun p hp => by simp [μ, h p hp, h' p hp]⟩
        · exact ⟨coord 1, fun p hp => by simp [μ, coord, h p hp, h' p hp]⟩
    let S' : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
      coord 1 + coord 2 - (3 : ℝ) • M + (3 : ℝ) • coord 3
    let L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) := LinearMap.pi fun n =>
      if n = i then ε • (coord 0 - (1 / 2 : ℝ) • S') else if n = j then
        ε • (-coord 0 - (1 / 2 : ℝ) • S') else if n = k₀ then ε • (coord 1 - M + coord 3)
        else if n = k₁ then ε • (coord 2 - M + coord 3) else ε • (-M + coord 3)
    refine ⟨L.toAffineMap + AffineMap.const ℝ _ z, fun p hp => funext fun n => ?_⟩
    rcases hall n with rfl | rfl | rfl | rfl | rfl <;>
      simp [gi, gj, g0, g1, g2, S, S', L, coord, hM p hp, hij.symm, k0i, k0j, k1i, k1j, k2i,
        k2j, h01.symm, h02.symm, h12.symm, hrest _ k0i k0j, hrest _ k1i k1j, hrest _ k2i k2j] <;>
      ring
  · obtain ⟨pi', pj, -⟩ := hb p hp
    rw [← edgeWeights_iff (hbox p hp 0) (hbox p hp 1) (hbox p hp 2) (hμ p)]
    have e0 : G p k₀ = 0 ↔ p 1 - μ p + p 3 = 0 := by rw [g0, mul_eq_zero, or_iff_right hε0.ne']
    have e1 : G p k₁ = 0 ↔ p 2 - μ p + p 3 = 0 := by rw [g1, mul_eq_zero, or_iff_right hε0.ne']
    have e2 : G p k₂ = 0 ↔ -μ p + p 3 = 0 := by rw [g2, mul_eq_zero, or_iff_right hε0.ne']
    have n0 : 0 ≤ G p k₀ ↔ 0 ≤ p 1 - μ p + p 3 := by rw [g0, mul_nonneg_iff_of_pos_left hε0]
    have n1 : 0 ≤ G p k₁ ↔ 0 ≤ p 2 - μ p + p 3 := by rw [g1, mul_nonneg_iff_of_pos_left hε0]
    have n2 : 0 ≤ G p k₂ ↔ 0 ≤ -μ p + p 3 := by rw [g2, mul_nonneg_iff_of_pos_left hε0]
    rw [← e0, ← e1, ← e2, ← n0, ← n1, ← n2]
    constructor
    · rintro ⟨hn, -, a, b, c, habc⟩
      have pair : ∀ x y : Fin 5, x ≠ y → x ≠ i → x ≠ j → y ≠ i → y ≠ j →
          G p x = 0 ∨ G p y = 0 := by
        intro x y hxy hxi hxj hyi hyj
        by_contra! hne
        have hsub : ({i, j, x, y} : Finset (Fin 5)) ⊆ {a, b, c} := by
          intro n hn
          by_contra h
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
          have h0 := habc n h.1 h.2.1 h.2.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hn
          rcases hn with rfl | rfl | rfl | rfl
          exacts [pi'.ne' h0, pj.ne' h0, hne.1 h0, hne.2 h0]
        have h4 : ({i, j, x, y} : Finset (Fin 5)).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hij, hxi.symm, hyi.symm]),
            Finset.card_insert_of_notMem (by simp [hxj.symm, hyj.symm]), Finset.card_pair hxy]
        have := (Finset.card_le_card hsub).trans Finset.card_le_three
        omega
      have hzero : (G p k₀ = 0 ∧ G p k₁ = 0) ∨ (G p k₀ = 0 ∧ G p k₂ = 0) ∨
          (G p k₁ = 0 ∧ G p k₂ = 0) := by
        rcases pair _ _ h01 k0i k0j k1i k1j with h | h
        · rcases pair _ _ h12 k1i k1j k2i k2j with h' | h'
          exacts [.inl ⟨h, h'⟩, .inr (.inl ⟨h, h'⟩)]
        · rcases pair _ _ h02 k0i k0j k2i k2j with h' | h'
          exacts [.inl ⟨h', h⟩, .inr (.inr ⟨h, h'⟩)]
      exact ⟨⟨hn _, hn _, hn _⟩, hzero⟩
    · rintro ⟨⟨a0, a1, a2⟩, hzero⟩
      refine ⟨fun n => ?_, ?_, ?_⟩
      · rcases hall n with rfl | rfl | rfl | rfl | rfl
        exacts [pi'.le, pj.le, a0, a1, a2]
      · rw [hs, gi, gj, g0, g1, g2]
        simp only [S]
        linear_combination hz
      · rcases hzero with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
        · refine ⟨i, j, k₂, fun n h1 h2 h3' => ?_⟩
          rcases hall n with rfl | rfl | rfl | rfl | rfl
          exacts [absurd rfl h1, absurd rfl h2, a, b, absurd rfl h3']
        · refine ⟨i, j, k₁, fun n h1 h2 h3' => ?_⟩
          rcases hall n with rfl | rfl | rfl | rfl | rfl
          exacts [absurd rfl h1, absurd rfl h2, a, absurd rfl h3', b]
        · refine ⟨i, j, k₀, fun n h1 h2 h3' => ?_⟩
          rcases hall n with rfl | rfl | rfl | rfl | rfl
          exacts [absurd rfl h1, absurd rfl h2, absurd rfl h3', a, b]

/-! ### Vertices -/

/-- A quarter of the products with the corners: linear weights of the points of space. -/
def cornerWeight (l : Fin 4) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  (tetrahedronCorner l 0 / 4) • coord 0 + (tetrahedronCorner l 1 / 4) • coord 1 +
    (tetrahedronCorner l 2 / 4) • coord 2

/-- Their minimum. -/
def leastWeight (p : Fin 4 → ℝ) : ℝ :=
  min (min (cornerWeight 0 p) (cornerWeight 1 p)) (min (cornerWeight 2 p) (cornerWeight 3 p))

/-- The minimum is a lower bound and is attained. -/
theorem leastWeight_spec (p : Fin 4 → ℝ) :
    (∀ l, leastWeight p ≤ cornerWeight l p) ∧ ∃ l, leastWeight p = cornerWeight l p := by
  constructor
  · intro l
    fin_cases l <;> simp [leastWeight]
  · simp only [leastWeight]
    rcases min_choice (min (cornerWeight 0 p) (cornerWeight 1 p))
      (min (cornerWeight 2 p) (cornerWeight 3 p)) with h | h <;> rw [h]
    · rcases min_choice (cornerWeight 0 p) (cornerWeight 1 p) with h' | h'
      exacts [⟨0, h'⟩, ⟨1, h'⟩]
    · rcases min_choice (cornerWeight 2 p) (cornerWeight 3 p) with h' | h'
      exacts [⟨2, h'⟩, ⟨3, h'⟩]

/-- The weights of a point, moved by any amount, are coefficients of it over the corners. -/
theorem sum_smul_cornerWeight (p : Fin 4 → ℝ) (t : ℝ) :
    ∑ l : Fin 4, (cornerWeight l p + t) • tetrahedronCorner l = ![p 0, p 1, p 2] := by
  ext m
  fin_cases m <;> simp [Fin.sum_univ_four, cornerWeight, coord, tetrahedronCorner] <;> ring

/-- The weights of a point with given coefficients over the corners. -/
theorem cornerWeight_of_sum (p : Fin 4 → ℝ) (y : Fin 4 → ℝ)
    (h : ∑ l : Fin 4, y l • tetrahedronCorner l = ![p 0, p 1, p 2]) (l : Fin 4) :
    cornerWeight l p = y l - (∑ n, y n) / 4 := by
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  simp [Fin.sum_univ_four, tetrahedronCorner] at e0 e1 e2
  fin_cases l <;> simp [Fin.sum_univ_four, cornerWeight, coord, tetrahedronCorner] <;> linarith

/-- Weights bounded on the cube. -/
theorem abs_cornerWeight_le {p : Fin 4 → ℝ} (hp : p ∈ Icc (-1) 1) (l : Fin 4) :
    |cornerWeight l p| ≤ 3 / 4 := by
  have b : ∀ n, -1 ≤ p n ∧ p n ≤ 1 := fun n => ⟨hp.1 n, hp.2 n⟩
  have := b 0; have := b 1; have := b 2
  fin_cases l <;> simp [cornerWeight, coord, tetrahedronCorner, abs_le] <;> constructor <;>
    linarith

/-- At a vertex the skeleton is the cone on the edges of a tetrahedron in a hyperplane. -/
theorem exists_chart_vertex (i : Fin 5) :
    ∃ g : (Fin 4 → ℝ) → Fin 4 → ℝ, IsPLEmbeddingOn (Icc (-1) 1) g ∧
      g 0 = project (Pi.single i 1) ∧
      g '' Icc (-1) 1 ⊆ flatBox ∧ g '' Icc (-1) 1 ∈ 𝓝[flatBox] project (Pi.single i 1) ∧
        ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1,
          g p ∈ flatSkeleton ↔ ![p 0, p 1, p 2] ∈ vertexCone ∧ p 3 = 0 := by
  classical
  obtain ⟨Λ, hΛ, hinv, -, -⟩ := exists_weights
  let u : (Fin 4 → ℝ) → Fin 4 → ℝ := fun p l => cornerWeight l p - leastWeight p + p 3
  let G : (Fin 4 → ℝ) → Fin 5 → ℝ := fun p =>
    Fin.insertNth i (1 - 1 / 20 * ∑ l, u p l) fun l => 1 / 20 * u p l
  have gi : ∀ p, G p i = 1 - 1 / 20 * ∑ l, u p l := fun p =>
    Fin.insertNth_apply_same (α := fun _ => ℝ) i _ _
  have gl : ∀ p l, G p (i.succAbove l) = 1 / 20 * u p l := fun p l =>
    Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i _ _ l
  have hub : ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, ∀ l, |u p l| ≤ 5 / 2 := by
    intro p hp l
    obtain ⟨hle, n, hn⟩ := leastWeight_spec p
    have h3 : -1 ≤ p 3 ∧ p 3 ≤ 1 := ⟨hp.1 3, hp.2 3⟩
    have a := abs_le.1 (abs_cornerWeight_le hp l)
    have b := abs_le.1 (abs_cornerWeight_le hp n)
    simp only [u, hn, abs_le]
    constructor <;> linarith
  have hsumb : ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, 0 < G p i ∧ |G p i| ≤ 2 := by
    intro p hp
    have := fun l => abs_le.1 (hub p hp l)
    rw [gi, Fin.sum_univ_four, abs_le]
    refine ⟨?_, ?_, ?_⟩ <;> linarith [this 0, this 1, this 2, this 3]
  refine exists_chart_of_weights G (fun p => ?_) ?_ ?_ ?_ ?_ fun p hp => ?_
  · rw [Fin.sum_univ_succAbove _ i, gi]
    simp only [gl, ← Finset.mul_sum]
    ring
  · intro p _ q _ e
    have d : ∀ l, u p l = u q l := fun l => by
      have := congrFun e (i.succAbove l)
      rw [gl, gl] at this
      linarith
    obtain ⟨hle, n, hn⟩ := leastWeight_spec p
    obtain ⟨hle', n', hn'⟩ := leastWeight_spec q
    have h3 : p 3 = q 3 := by
      have a := d n
      have b := d n'
      simp only [u] at a b
      linarith [hle n', hle' n]
    have hv := sum_smul_cornerWeight p (-leastWeight p)
    have hv' := sum_smul_cornerWeight q (-leastWeight q)
    have hc : ∀ l, cornerWeight l p + -leastWeight p = cornerWeight l q + -leastWeight q :=
      fun l => by
        have := d l
        simp only [u] at this
        linarith
    simp only [hc] at hv
    rw [hv'] at hv
    funext m
    fin_cases m
    · simpa using (congrFun hv 0).symm
    · simpa using (congrFun hv 1).symm
    · simpa using (congrFun hv 2).symm
    · exact h3
  · funext m
    induction m using Fin.succAboveCases i with
    | x => simp [gi, u, leastWeight, cornerWeight, coord]
    | p l => simp [gl, u, leastWeight, cornerWeight, coord, Fin.succAbove_ne i l]
  · intro p hp m
    induction m using Fin.succAboveCases i with
    | x => exact (hsumb p hp).2
    | p l =>
      rw [gl, abs_mul]
      norm_num
      linarith [hub p hp l]
  · obtain ⟨T, hT, hTs, hsign⟩ := exists_space_eq_Icc (-1 : Fin 4 → ℝ) 1
      (finite_range fun ln : Fin 4 × Fin 4 => (cornerWeight ln.1 - cornerWeight ln.2).toAffineMap)
    refine ⟨T, hT, hTs, fun σ hσ => ?_⟩
    set C := convexHull ℝ (σ : Set (Fin 4 → ℝ)) with hC
    have hcmp : ∀ l n, (∀ p ∈ C, cornerWeight n p ≤ cornerWeight l p) ∨
        ∀ p ∈ C, cornerWeight l p ≤ cornerWeight n p := fun l n =>
      (hsign σ hσ _ ⟨(l, n), rfl⟩).imp (fun h p hp => by simpa using h p hp)
        fun h p hp => by simpa using h p hp
    have hmin : ∀ f₁ f₂ : (Fin 4 → ℝ) → ℝ, ∀ l₁ l₂ : Fin 4,
        (∀ p ∈ C, f₁ p = cornerWeight l₁ p) → (∀ p ∈ C, f₂ p = cornerWeight l₂ p) →
        ∃ l, ∀ p ∈ C, min (f₁ p) (f₂ p) = cornerWeight l p := by
      intro f₁ f₂ l₁ l₂ h₁ h₂
      rcases hcmp l₁ l₂ with h | h
      · exact ⟨l₂, fun p hp => by rw [h₁ p hp, h₂ p hp, min_eq_right (h p hp)]⟩
      · exact ⟨l₁, fun p hp => by rw [h₁ p hp, h₂ p hp, min_eq_left (h p hp)]⟩
    obtain ⟨a, ha⟩ := hmin _ _ 0 1 (fun _ _ => rfl) fun _ _ => rfl
    obtain ⟨b, hb⟩ := hmin _ _ 2 3 (fun _ _ => rfl) fun _ _ => rfl
    obtain ⟨n, hn⟩ := hmin _ _ a b ha hb
    let U : Fin 4 → (Fin 4 → ℝ) →ₗ[ℝ] ℝ := fun l => cornerWeight l - cornerWeight n + coord 3
    let L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) := LinearMap.pi
      (Fin.insertNth (α := fun _ => (Fin 4 → ℝ) →ₗ[ℝ] ℝ) i ((-(1 / 20) : ℝ) • ∑ l, U l)
        fun l => (1 / 20 : ℝ) • U l)
    refine ⟨L.toAffineMap + AffineMap.const ℝ _ (Pi.single i (1 : ℝ) : Fin 5 → ℝ),
      fun p hp => funext fun m => ?_⟩
    have hu : ∀ l, u p l = U l p := fun l => by
      simp only [u, U, leastWeight, hn p hp]
      simp [coord]
    induction m using Fin.succAboveCases i with
    | x => simp [gi, L, hu]; ring
    | p l => simp [gl, L, hu, Fin.succAbove_ne i l]
  · obtain ⟨hle, n, hn⟩ := leastWeight_spec p
    have hv := sum_smul_cornerWeight p (-leastWeight p)
    constructor
    · rintro ⟨hn0, -, a, b, c, habc⟩
      obtain ⟨x, y, hxy, hxa, hya⟩ := (by decide : ∀ i a b c : Fin 5, (i = a ∨ i = b ∨ i = c) →
          ∃ x y : Fin 4, x ≠ y ∧ (i.succAbove x ≠ a ∧ i.succAbove x ≠ b ∧ i.succAbove x ≠ c) ∧
            i.succAbove y ≠ a ∧ i.succAbove y ≠ b ∧ i.succAbove y ≠ c) i a b c
        (by by_contra! h; linarith [habc i h.1 h.2.1 h.2.2, (hsumb p hp).1])
      have zx := habc _ hxa.1 hxa.2.1 hxa.2.2
      have zy := habc _ hya.1 hya.2.1 hya.2.2
      have nn := hn0 (i.succAbove n)
      rw [gl] at zx zy nn
      simp only [u] at zx zy nn
      have h3 : p 3 = 0 := by linarith [hle x]
      set c' : Fin 4 → ℝ := fun l => cornerWeight l p + -leastWeight p with hc'
      have hc0 : ∀ l, 0 ≤ c' l := fun l => by simp only [hc']; linarith [hle l]
      have hcx : c' x = 0 ∧ c' y = 0 := by simp only [hc']; constructor <;> linarith
      obtain ⟨s, t, hst⟩ := (by decide : ∀ x y : Fin 4, x ≠ y →
        ∃ s t : Fin 4, ∀ k, k ≠ s → k ≠ t → k = x ∨ k = y) x y hxy
      have hle1 : ∑ l, c' l ≤ 1 := by
        have hv0 := congrFun hv 0
        have hv1 := congrFun hv 1
        have hv2 := congrFun hv 2
        simp [Fin.sum_univ_four, tetrahedronCorner, ← sub_eq_add_neg] at hv0 hv1 hv2
        have : -1 ≤ p 0 ∧ p 0 ≤ 1 := ⟨hp.1 0, hp.2 0⟩
        have : -1 ≤ p 1 ∧ p 1 ≤ 1 := ⟨hp.1 1, hp.2 1⟩
        have : -1 ≤ p 2 ∧ p 2 ≤ 1 := ⟨hp.1 2, hp.2 2⟩
        obtain ⟨zx', zy'⟩ := hcx
        simp only [hc', Fin.sum_univ_four] at zx' zy' ⊢
        fin_cases x <;> fin_cases y <;> simp at hxy zx' zy' <;> linarith
      refine ⟨?_, h3⟩
      have := (hinv (fun o => o.elim (1 - ∑ l, c' l) c')
        (fun o => by cases o with
          | none => simp only [Option.elim]; linarith
          | some l => exact hc0 l)
        (by simp [Fintype.sum_option]) ⟨s, t, fun k h1 h2 => by
          rcases hst k h1 h2 with rfl | rfl
          exacts [hcx.1, hcx.2]⟩).1
      simpa only [Option.elim, hc', hv] using this
    · rintro ⟨hq, h3⟩
      obtain ⟨h0, h1, hqv, s, t, hst⟩ := hΛ _ hq
      have hw := cornerWeight_of_sum p _ hqv
      have hm : leastWeight p = -(∑ l, Λ ![p 0, p 1, p 2] (some l)) / 4 := by
        refine le_antisymm ?_ ?_
        · obtain ⟨k, hk1, hk2⟩ := (by decide : ∀ s t : Fin 4, ∃ k, k ≠ s ∧ k ≠ t) s t
          have := hle k
          rw [hw k, hst k hk1 hk2] at this
          linarith
        · rw [hn, hw n]
          linarith [h0 (some n)]
      have hu : ∀ l, u p l = Λ ![p 0, p 1, p 2] (some l) := fun l => by
        simp only [u, hw l, hm, h3]; ring
      refine ⟨fun m => ?_, ?_, i, i.succAbove s, i.succAbove t, fun m => ?_⟩
      · induction m using Fin.succAboveCases i with
        | x => exact (hsumb p hp).1.le
        | p l => rw [gl, hu]; linarith [h0 (some l)]
      · rw [Fin.sum_univ_succAbove _ i, gi]
        simp only [gl, ← Finset.mul_sum]
        ring
      · induction m using Fin.succAboveCases i with
        | x => exact fun h => absurd rfl h
        | p l =>
          intro _ hs' ht'
          rw [gl, hu, hst l (fun h => hs' (h ▸ rfl)) fun h => ht' (h ▸ rfl), mul_zero]

/-! ### Connectedness -/

/-- The weights on three given labels. -/
def triangleWeights (a b c : Fin 5) : Set (Fin 5 → ℝ) :=
  {z | (∀ m, 0 ≤ z m) ∧ ∑ m, z m = 1 ∧ ∀ m, m ≠ a → m ≠ b → m ≠ c → z m = 0}

/-- A triangle is convex. -/
theorem convex_triangleWeights (a b c : Fin 5) : Convex ℝ (triangleWeights a b c) := by
  intro x hx y hy s t hs ht hst
  refine ⟨fun m => ?_, ?_, fun m h1 h2 h3 => ?_⟩
  · exact add_nonneg (mul_nonneg hs (hx.1 m)) (mul_nonneg ht (hy.1 m))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2.1, hy.2.1, mul_one, hst]
  · simp [hx.2.2 m h1 h2 h3, hy.2.2 m h1 h2 h3]

/-- The flat skeleton is connected. -/
theorem isPreconnected_flatSkeleton : IsPreconnected flatSkeleton := by
  classical
  refine IsPreconnected.image ?_ _ project.continuous_of_finiteDimensional.continuousOn
  have hv : ∀ a b c : Fin 5, (Pi.single a 1 : Fin 5 → ℝ) ∈ triangleWeights a b c := fun a b c =>
    ⟨fun m => by rcases eq_or_ne m a with rfl | h <;> simp [*], by simp,
      fun m h _ _ => by simp [h]⟩
  have hsub : ∀ a b c : Fin 5, triangleWeights a b c ⊆ skeleton := fun a b c z hz =>
    ⟨hz.1, hz.2.1, a, b, c, hz.2.2⟩
  refine isPreconnected_of_forall (Pi.single 0 1) fun y hy => ?_
  obtain ⟨h0, h1, a, b, c, habc⟩ := hy
  refine ⟨triangleWeights a b c ∪ triangleWeights 0 a a, union_subset (hsub _ _ _) (hsub _ _ _),
    .inr (hv 0 a a), .inl ⟨h0, h1, habc⟩, ?_⟩
  refine IsPreconnected.union (Pi.single a 1) (hv a b c) ?_
    (convex_triangleWeights a b c).isPreconnected (convex_triangleWeights 0 a a).isPreconnected
  exact ⟨fun m => by rcases eq_or_ne m a with rfl | h <;> simp [*], by simp,
    fun m _ h _ => by simp [h]⟩

end SimplexSkeleton
