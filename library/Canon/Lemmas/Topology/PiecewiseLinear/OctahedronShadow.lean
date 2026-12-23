/-
The octahedron in a hyperplane of four-space, with charts adapted to it.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.CubeEmbedding
import Canon.Lemmas.Topology.PiecewiseLinear.SquareKinds
import Canon.Topology.PiecewiseLinear.SimplePolyhedron
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The octahedron as a subset of four-space

The octahedron `|x 0| + |x 1| + |x 2| = 1`, `x 3 = 0` is a sphere in a hyperplane of `ℝ⁴`.
Near a point with a nonzero coordinate `k` the other two coordinates, the height over it and the
fourth coordinate are a piecewise affine chart in which it is the plane of the first two.

* `Geometry.SimplicialComplex.OctahedronShadow.exists_chart`: these charts.
* `Geometry.SimplicialComplex.OctahedronShadow.kind_image`,
  `Geometry.SimplicialComplex.OctahedronShadow.isClosedPLSimplePolyhedron_image`: every affine
  copy of the octahedron is a closed surface.
* `Geometry.SimplicialComplex.OctahedronShadow.exists_chart_image`: and is flat in the copy of a
  box around it.
-/

noncomputable section

namespace Geometry.SimplicialComplex

open Set Topology SpineModel

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- An injective continuous map of a compact set carries neighbourhoods in it to neighbourhoods
in its image. -/
theorem image_mem_nhdsWithin_image {B : Set E} (hB : IsCompact B) {A : E → F}
    (hc : ContinuousOn A B) (hi : InjOn A B) {U : Set E} {x : E} (hx : x ∈ B)
    (hU : U ∈ 𝓝[B] x) : A '' U ∈ 𝓝[A '' B] A x := by
  obtain ⟨V, hVo, hxV, hV⟩ := mem_nhdsWithin.1 hU
  have hcl : IsClosed (A '' (B \ V)) :=
    ((hB.diff hVo).image_of_continuousOn (hc.mono sdiff_subset)).isClosed
  have hxn : A x ∉ A '' (B \ V) := by
    rintro ⟨z, hz, hzx⟩
    exact hz.2 (hi hz.1 hx hzx ▸ hxV)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hcl.isOpen_compl.mem_nhds hxn)] with y hy hy'
  obtain ⟨z, hz, rfl⟩ := hy
  exact mem_image_of_mem A (hV ⟨by_contra fun h => hy' ⟨z, ⟨hz, h⟩, rfl⟩, hz⟩)

namespace OctahedronShadow

/-- The octahedron in the hyperplane `x 3 = 0`. -/
def sphere : Set (Fin 4 → ℝ) :=
  {x | x 3 = 0 ∧ |x 0| + |x 1| + |x 2| = 1}

/-- A box around it. -/
def box : Set (Fin 4 → ℝ) :=
  Icc (fun _ => -2) fun _ => 2

theorem mem_box {x : Fin 4 → ℝ} : x ∈ box ↔ ∀ l, |x l| ≤ 2 := by
  simp [box, Pi.le_def, abs_le, forall_and]

theorem sphere_subset_box : sphere ⊆ box := fun x hx => mem_box.2 fun l => by
  have := abs_nonneg (x 0); have := abs_nonneg (x 1); have := abs_nonneg (x 2)
  fin_cases l <;> simp [hx.1] <;> linarith [hx.2]

theorem isPreconnected_sphere : IsPreconnected sphere := by
  let n : (Fin 3 → ℝ) → ℝ := fun x => |x 0| + |x 1| + |x 2|
  have hn : ∀ x ≠ 0, 0 < n x := fun x hx => by
    by_contra h
    have := abs_nonneg (x 0); have := abs_nonneg (x 1); have := abs_nonneg (x 2)
    refine hx (funext fun l => abs_eq_zero.1 ?_)
    fin_cases l <;> simp [n] at h ⊢ <;> exact abs_eq_zero.1 (by linarith)
  let r : (Fin 3 → ℝ) → Fin 4 → ℝ := fun x => ![x 0 / n x, x 1 / n x, x 2 / n x, 0]
  have hr : sphere = r '' {0}ᶜ := by
    ext y
    constructor
    · rintro ⟨h3, hs⟩
      refine ⟨![y 0, y 1, y 2], fun h => ?_, ?_⟩
      · have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
        simp at h0 h1 h2
        simp [h0, h1, h2] at hs
      · ext l; fin_cases l <;> simp [r, n, hs, h3]
    · rintro ⟨x, hx, rfl⟩
      have := hn x hx
      refine ⟨by simp [r], ?_⟩
      simp only [r, Matrix.cons_val, abs_div, abs_of_pos this]
      field_simp
      rfl
  rw [hr]
  refine ((isConnected_compl_singleton_of_one_lt_rank ?_ 0).isPreconnected).image r ?_
  · rw [← Module.finrank_eq_rank, Module.finrank_fin_fun]
    norm_num
  · refine continuousOn_pi.2 fun l => ?_
    fin_cases l <;> simp [r, n] <;>
      first
      | exact continuousOn_const
      | exact ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => (hn x hx).ne'

/-- A chart at a point of the octahedron, affine on the cells of two signs, with the octahedron as
the plane of the first two coordinates. -/
theorem exists_chart {x : Fin 4 → ℝ} (hx : x ∈ sphere) :
    ∃ (g : (Fin 4 → ℝ) → Fin 4 → ℝ) (l₀ l₁ : (Fin 4 → ℝ) →ᵃ[ℝ] ℝ),
      g 0 = x ∧ InjOn g (Icc (-1) 1) ∧ MapsTo g (Icc (-1) 1) box ∧
      (∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, g p ∈ sphere ↔ p 2 = 0 ∧ p 3 = 0) ∧
      ∀ a b : ℝ, ∃ L : (Fin 4 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ), ∀ p,
        |l₀ p| = a * l₀ p → |l₁ p| = b * l₁ p → g p = L p := by
  obtain ⟨i, j, k, hij, hik, hjk, hi, hj, hk3, hk⟩ : ∃ i j k : Fin 4, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      i ≠ 3 ∧ j ≠ 3 ∧ k ≠ 3 ∧ x k ≠ 0 := by
    by_contra! h
    have := h 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have := h 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have := h 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp_all [sphere]
  have h4 : ∀ l : Fin 4, l = i ∨ l = j ∨ l = k ∨ l = 3 := by
    intro l; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all
  have hperm : ∀ z : Fin 4 → ℝ, |z i| + |z j| + |z k| = |z 0| + |z 1| + |z 2| := by
    intro z
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring
  set ε := |x k| / 4 with hεdef
  have hε : 0 < ε := by positivity
  set s : ℝ := if 0 ≤ x k then 1 else -1 with hsdef
  have hs2 : s * s = 1 := by rw [hsdef]; split_ifs <;> norm_num
  have hsa : |s| = 1 := by rw [hsdef]; split_ifs <;> simp
  let l₀ : (Fin 4 → ℝ) →ᵃ[ℝ] ℝ :=
    (ε • LinearMap.proj 0 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ).toAffineMap + AffineMap.const ℝ _ (x i)
  let l₁ : (Fin 4 → ℝ) →ᵃ[ℝ] ℝ :=
    (ε • LinearMap.proj 1 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ).toAffineMap + AffineMap.const ℝ _ (x j)
  have hl₀ : ∀ p, l₀ p = x i + ε * p 0 := fun p => by simp [l₀]; ring
  have hl₁ : ∀ p, l₁ p = x j + ε * p 1 := fun p => by simp [l₁]; ring
  let g : (Fin 4 → ℝ) → Fin 4 → ℝ := fun p l =>
    if l = i then l₀ p else if l = j then l₁ p
      else if l = k then s * (1 - |l₀ p| - |l₁ p|) + ε * p 2 else ε * p 3
  have gi : ∀ p, g p i = l₀ p := fun p => if_pos rfl
  have gj : ∀ p, g p j = l₁ p := fun p => by simp [g, hij.symm]
  have gk : ∀ p, g p k = s * (1 - |l₀ p| - |l₁ p|) + ε * p 2 := fun p => by
    simp [g, hik.symm, hjk.symm]
  have g3 : ∀ p, g p 3 = ε * p 3 := fun p => by simp [g, hi.symm, hj.symm, hk3.symm]
  have hxs : |x i| + |x j| + |x k| = 1 := by rw [hperm]; exact hx.2
  have hxk : x k = s * |x k| := by
    rw [hsdef]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h), neg_neg]
  have habs : ∀ (p : Fin 4 → ℝ), p ∈ Icc (-1) 1 → ∀ l, |p l| ≤ 1 := fun p hp l =>
    abs_le.2 ⟨hp.1 l, hp.2 l⟩
  have hbd : ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1,
      |l₀ p| ≤ |x i| + ε ∧ |x i| ≤ |l₀ p| + ε ∧ |l₁ p| ≤ |x j| + ε ∧ |x j| ≤ |l₁ p| + ε ∧
        |ε * p 2| ≤ ε ∧ |ε * p 3| ≤ ε := by
    intro p hp
    have e : ∀ l, |ε * p l| ≤ ε := fun l => by
      rw [abs_mul, abs_of_pos hε]; nlinarith [habs p hp l]
    have := abs_add_le (x i) (ε * p 0)
    have := abs_sub_abs_le_abs_sub (x i) (x i + ε * p 0)
    have := abs_add_le (x j) (ε * p 1)
    have := abs_sub_abs_le_abs_sub (x j) (x j + ε * p 1)
    simp only [sub_add_cancel_left, abs_neg] at *
    rw [hl₀, hl₁]
    refine ⟨?_, ?_, ?_, ?_, e 2, e 3⟩ <;> linarith [e 0, e 1]
  have hgk : ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1,
      |g p k| = 1 - |l₀ p| - |l₁ p| + s * (ε * p 2) := by
    intro p hp
    obtain ⟨a, a', b, b', c, -⟩ := hbd p hp
    have hc : |s * (ε * p 2)| ≤ ε := by rw [abs_mul, hsa, one_mul]; exact c
    rw [gk, show s * (1 - |l₀ p| - |l₁ p|) + ε * p 2 =
      s * (1 - |l₀ p| - |l₁ p| + s * (ε * p 2)) by linear_combination (-(ε * p 2)) * hs2,
      abs_mul, hsa, one_mul, abs_of_nonneg]
    linarith [(abs_le.1 hc).1]
  refine ⟨g, l₀, l₁, ?_, ?_, ?_, ?_, ?_⟩
  · ext l
    rcases h4 l with rfl | rfl | rfl | rfl
    · simp [gi, hl₀]
    · simp [gj, hl₁]
    · rw [gk, hl₀, hl₁]
      simp only [Pi.zero_apply, mul_zero, add_zero]
      rw [show (1 : ℝ) - |x i| - |x j| = |x l| by linarith, ← hxk]
    · simp [g3, hx.1]
  · intro p _ q _ h
    have e0 : p 0 = q 0 := by
      have := congrFun h i; rw [gi, gi, hl₀, hl₀] at this
      exact mul_left_cancel₀ hε.ne' (by linarith)
    have e1 : p 1 = q 1 := by
      have := congrFun h j; rw [gj, gj, hl₁, hl₁] at this
      exact mul_left_cancel₀ hε.ne' (by linarith)
    have e2 : p 2 = q 2 := by
      have := congrFun h k; rw [gk, gk, hl₀, hl₀, hl₁, hl₁, e0, e1] at this
      exact mul_left_cancel₀ hε.ne' (by linarith)
    have e3 : p 3 = q 3 := by
      have := congrFun h 3; rw [g3, g3] at this
      exact mul_left_cancel₀ hε.ne' this
    ext l; fin_cases l <;> assumption
  · intro p hp
    obtain ⟨a, a', b, b', c, d⟩ := hbd p hp
    have hc : |s * (ε * p 2)| ≤ ε := by rw [abs_mul, hsa, one_mul]; exact c
    have := abs_nonneg (x i); have := abs_nonneg (x j); have := abs_nonneg (x k)
    refine mem_box.2 fun l => ?_
    rcases h4 l with rfl | rfl | rfl | rfl
    · rw [gi]; linarith
    · rw [gj]; linarith
    · rw [hgk p hp]; linarith [(abs_le.1 hc).2]
    · rw [g3]; linarith
  · intro p hp
    have h := hperm (g p)
    rw [gi, gj, hgk p hp] at h
    have hs0 : s ≠ 0 := fun h0 => by simp [h0] at hs2
    simp only [sphere, mem_ofPred_eq, g3, ← h, mul_eq_zero, hε.ne', false_or]
    constructor
    · rintro ⟨h3, hs⟩
      have : s * (ε * p 2) = 0 := by linarith
      simpa [hs0, hε.ne', h3] using this
    · rintro ⟨h2, h3⟩
      exact ⟨h3, by rw [h2]; ring⟩
  · intro a b
    refine ⟨AffineMap.pi fun l => if l = i then l₀ else if l = j then l₁ else if l = k then
      s • (AffineMap.const ℝ _ 1 - a • l₀ - b • l₁) +
        (ε • LinearMap.proj 2 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ).toAffineMap
      else (ε • LinearMap.proj 3 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ).toAffineMap, fun p ha hb => ?_⟩
    ext l
    rcases h4 l with rfl | rfl | rfl | rfl
    · simp [gi]
    · simp [gj, hij.symm]
    · simp [gk, hik.symm, hjk.symm, ha, hb]
    · simp [g3, hi.symm, hj.symm, hk3.symm]

/-- The composite of a chart with an affine map of a space into the cube is a PL embedding. -/
theorem isPLEmbeddingOn_chart {n : ℕ} {a c : Fin n → ℝ} {g : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {l₀ l₁ : (Fin 4 → ℝ) →ᵃ[ℝ] ℝ}
    (hg : ∀ u v : ℝ, ∃ L : (Fin 4 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ), ∀ p,
        |l₀ p| = u * l₀ p → |l₁ p| = v * l₁ p → g p = L p)
    (ι : (Fin n → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ)) (A : (Fin 4 → ℝ) →ᵃ[ℝ] F)
    (hi : InjOn (fun y => A (g (ι y))) (Icc a c)) :
    IsPLEmbeddingOn (Icc a c) fun y => A (g (ι y)) := by
  classical
  obtain ⟨T, hT, hsp, hsign⟩ := exists_space_eq_Icc a c
    (toFinite ({l₀.comp ι, l₁.comp ι} : Set _))
  refine isPLEmbeddingOn_of_cells T hT hsp hi fun σ hσ => ?_
  have h : ∀ l : (Fin 4 → ℝ) →ᵃ[ℝ] ℝ, l.comp ι ∈ ({l₀.comp ι, l₁.comp ι} : Set _) →
      ∃ u : ℝ, ∀ y ∈ convexHull ℝ (σ : Set (Fin n → ℝ)), |l (ι y)| = u * l (ι y) := fun l hl =>
    (hsign σ hσ _ hl).elim
      (fun h => ⟨1, fun y hy => by rw [one_mul]; exact abs_of_nonneg (h y hy)⟩)
      fun h => ⟨-1, fun y hy => by rw [neg_one_mul]; exact abs_of_nonpos (h y hy)⟩
  obtain ⟨u, hu⟩ := h l₀ (Or.inl rfl)
  obtain ⟨v, hv⟩ := h l₁ (Or.inr rfl)
  obtain ⟨L, hL⟩ := hg u v
  exact ⟨A.comp (L.comp ι), fun y hy => congrArg A (hL _ (hu y hy) (hv y hy))⟩

variable {A : (Fin 4 → ℝ) →ᵃ[ℝ] F}

/-- An affine copy of the octahedron has charts of the copy of the box in which it is the plane
of the first two coordinates. -/
theorem exists_chart_image (hA : Function.Injective A) {x : Fin 4 → ℝ} (hx : x ∈ sphere) :
    ∃ g : (Fin 4 → ℝ) → F, IsPLEmbeddingOn (Icc (-1) 1) g ∧ g 0 = A x ∧
      g '' Icc (-1) 1 ⊆ A '' box ∧ g '' Icc (-1) 1 ∈ 𝓝[A '' box] A x ∧
        ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, g p ∈ A '' sphere ↔ p 2 = 0 ∧ p 3 = 0 := by
  obtain ⟨g, l₀, l₁, h0, hinj, hmap, hiff, hg⟩ := exists_chart hx
  refine ⟨fun p => A (g p),
    isPLEmbeddingOn_chart hg (AffineMap.id ℝ _) A (fun p hp q hq h => hinj hp hq (hA h)),
    by simp [h0], ?_, ?_, fun p hp => ?_⟩
  · rw [← image_image]; exact image_mono hmap.image_subset
  · rw [← image_image A g]
    have hPL : IsPLEmbeddingOn (Icc (-1) 1) g :=
      isPLEmbeddingOn_chart hg (AffineMap.id ℝ _) (AffineMap.id ℝ _) hinj
    refine image_mem_nhdsWithin_image isCompact_Icc A.continuous_of_finiteDimensional.continuousOn
      hA.injOn (sphere_subset_box hx) (mem_nhdsWithin_of_mem_nhds ?_)
    rw [← mem_interior_iff_mem_nhds, ← h0]
    exact mem_interior_image_cube (Module.finrank_fin_fun ℝ) hPL
  · rw [hA.mem_set_image]; exact hiff p hp

/-- Every point of an affine copy of the octahedron has a disc neighbourhood. -/
theorem kind_image (hA : Function.Injective A) {x : Fin 4 → ℝ} (hx : x ∈ sphere) :
    IsPLPointOfKind (A '' sphere) disc (A x) := by
  obtain ⟨g, l₀, l₁, h0, hinj, hmap, hiff, hg⟩ := exists_chart hx
  let ι : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ) := (LinearMap.pi ![LinearMap.proj 0, LinearMap.proj 1,
    (0 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ), 0]).toAffineMap
  have hι : ∀ y, ι y = ![y 0, y 1, 0, 0] := fun y => by ext l; fin_cases l <;> simp [ι]
  have hmem : ∀ y ∈ disc, ι y ∈ Icc (-1 : Fin 4 → ℝ) 1 := fun y hy => by
    obtain ⟨-, h1, h2⟩ := hy
    rw [abs_le] at h1 h2
    rw [hι]
    constructor <;> intro l <;> fin_cases l <;> simp <;> linarith
  have hi : InjOn (fun y => A (g (ι y))) disc := fun y hy z hz h => by
    have h' := hinj (hmem y hy) (hmem z hz) (hA h)
    rw [hι, hι] at h'
    ext l
    fin_cases l
    · simpa using congrFun h' 0
    · simpa using congrFun h' 1
    · exact hy.1.trans hz.1.symm
  refine ⟨fun y => A (g (ι y)), ?_, ?_, ?_, ?_⟩
  · rw [disc_eq_Icc] at hi ⊢
    exact isPLEmbeddingOn_chart hg ι A hi
  · simp [ι, h0]
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, (hiff _ (hmem y hy)).2 ⟨by simp [hι], by simp [hι]⟩, rfl⟩
  · have hPL : IsPLEmbeddingOn (Icc (-1) 1) g :=
      isPLEmbeddingOn_chart hg (AffineMap.id ℝ _) (AffineMap.id ℝ _) hinj
    have hn : A '' (g '' Icc (-1) 1) ∈ 𝓝[A '' box] A x := by
      refine image_mem_nhdsWithin_image isCompact_Icc A.continuous_of_finiteDimensional.continuousOn
        hA.injOn (sphere_subset_box hx) (mem_nhdsWithin_of_mem_nhds ?_)
      rw [← mem_interior_iff_mem_nhds, ← h0]
      exact mem_interior_image_cube (Module.finrank_fin_fun ℝ) hPL
    filter_upwards [nhdsWithin_mono _ (image_mono sphere_subset_box) hn, self_mem_nhdsWithin]
      with z hz hz'
    obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hz
    obtain ⟨h2, h3⟩ := (hiff p hp).1 (hA.mem_set_image.1 hz')
    refine ⟨![p 0, p 1, 0], ⟨by simp, by simpa using abs_le.2 ⟨hp.1 0, hp.2 0⟩,
      by simpa using abs_le.2 ⟨hp.1 1, hp.2 1⟩⟩, congrArg A (congrArg g ?_)⟩
    ext l
    fin_cases l <;> simp [hι, h2, h3]

/-- A box cut by the equation of the octahedron in three of the coordinates is a compact
polyhedron. -/
theorem isCompactPolyhedron_inter {n : ℕ} (a b : Fin n → ℝ) (c : Fin 3 → Fin n) :
    IsCompactPolyhedron (Icc a b ∩ {x | |x (c 0)| + |x (c 1)| + |x (c 2)| - 1 = 0}) := by
  classical
  let l : Fin 3 → (Fin n → ℝ) →ₗ[ℝ] ℝ := fun i => LinearMap.proj (c i)
  obtain ⟨T, hT, hsp, hsign⟩ := exists_space_eq_Icc a b
    (finite_range fun i => (l i).toAffineMap)
  obtain ⟨Z, hZ, hZs, -⟩ := exists_space_eq_zeroSet T hT
    (fun x => |x (c 0)| + |x (c 1)| + |x (c 2)| - 1) fun σ hσ => by
      have h : ∀ i, ∃ u : ℝ, ∀ x ∈ convexHull ℝ (σ : Set (Fin n → ℝ)),
          |x (c i)| = u * x (c i) := fun i =>
        (hsign σ hσ _ ⟨i, rfl⟩).elim (fun h => ⟨1, fun x hx => by
          rw [one_mul]; exact abs_of_nonneg (h x hx)⟩) fun h => ⟨-1, fun x hx => by
          rw [neg_one_mul]; exact abs_of_nonpos (h x hx)⟩
      choose u hu using h
      exact ⟨(u 0 • l 0 + u 1 • l 1 + u 2 • l 2).toAffineMap - AffineMap.const ℝ _ 1,
        fun x hx => by simp [l, hu 0 x hx, hu 1 x hx, hu 2 x hx]⟩
  exact ⟨Z, hZ, hZs.trans (by rw [hsp])⟩

theorem isCompactPolyhedron_sphere : IsCompactPolyhedron sphere := by
  convert isCompactPolyhedron_inter (![-1, -1, -1, 0] : Fin 4 → ℝ) ![1, 1, 1, 0] ![0, 1, 2]
    using 1
  ext x
  simp only [sphere, mem_ofPred_eq, mem_inter_iff, mem_Icc, Pi.le_def, Fin.forall_fin_succ,
    Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  have := abs_nonneg (x 0); have := abs_nonneg (x 1); have := abs_nonneg (x 2)
  have := le_abs_self (x 0); have := neg_abs_le (x 0)
  have := le_abs_self (x 1); have := neg_abs_le (x 1)
  have := le_abs_self (x 2); have := neg_abs_le (x 2)
  simp
  grind

/-- An affine copy of the octahedron that is a compact polyhedron is a closed simple polyhedron. -/
theorem isClosedPLSimplePolyhedron_image (hA : Function.Injective A)
    (hP : IsCompactPolyhedron (A '' sphere)) : IsClosedPLSimplePolyhedron (A '' sphere) :=
  ⟨⟨A ![1, 0, 0, 0], ![1, 0, 0, 0], by simp [sphere], rfl⟩, hP, fun _ ⟨_, hx, h⟩ =>
    .inl (h ▸ kind_image hA hx)⟩

end OctahedronShadow

end Geometry.SimplicialComplex
