import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.LayoutGerms
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.SourceRoutes
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.StripNodes

/-!
# A strip along the link of a layout

A surface agrees near the link of a layout with one strip, whose spokes point to one side of the
level or the other, and next to the crossings follow the arms. Moved a little, it keeps off the
cells at the nodes where the spokes keep their side and between the nodes, and it leaves a node
where they change it in one ray in the level.

## Main definitions

* `Canon.UnorientedDiagram.Layout.IsValid.StripAlong`

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.StripAlong.eventually_node`
* `Canon.UnorientedDiagram.Layout.IsValid.StripAlong.eventually_change`
-/

noncomputable section

namespace Canon.UnorientedDiagram.Layout.IsValid

open Finset Canon Canon.Flyping TriangleSurface PLDisc Filter Function
open scoped Topology

private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {D : UnorientedDiagram} {P : D.Layout} (hP : P.IsValid) (h : D.IsAlternating)
  (hsph : (Frame.ofDiagram h).IsSpherical) (hred : (Frame.ofDiagram h).IsReduced)
  {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N]

/-- A surface which along the link of a layout is the strip `c` of a straight complex of strips,
with spokes whose heights never vanish, change sign across single nodes only, and follow the arms
next to the crossings. -/
structure StripAlong (Z : Finset (ι × Fin N)) (p : ι → ℤ → Space) (S : Bool → ι → ℤ → Space)
    (c : Bool) (T : Finset (Finset Space)) : Prop where
  even : Even N
  periodic : ∀ i, Periodic (p i) (N : ℤ) ∧ ∀ b, Periodic (S b i) (N : ℤ)
  shared : ∀ x ∈ Z, S false x.1 (x.2 : ℕ) = S true x.1 (x.2 : ℕ)
  straight : IsStraightComplex (stripTriangles Z) (stripVertices Z p S)
  embedded : IsEmbedded T id
  full_vertices : ∀ t ∈ T, ∀ r ⊆ t, (r : Set Space) ⊆ (hP.layoutCells h hsph hred).linkSet →
    convexHull ℝ (r : Set Space) ⊆ (hP.layoutCells h hsph hred).linkSet
  near : ∀ x ∈ (hP.layoutCells h hsph hred).linkSet, ∀ᶠ y in 𝓝 x,
    (∃ t ∈ T, y ∈ convexHull ℝ (t : Set Space)) ↔ y ∈ stripSpace Z p S c
  core : ∀ y, y ∈ (hP.layoutCells h hsph hred).linkSet ↔
    ∃ i, ∃ k : ℤ, y ∈ segment ℝ (p i k) (p i (k + 1))
  mem_vertices : ∀ i k, p i k ∈ vertices T
  boundary_space :
    (⋃ e ∈ boundary T, convexHull ℝ (e : Set Space)) = (hP.layoutCells h hsph hred).linkSet
  step : ∀ i k, ∃ x, ∃ a < P.routeLength x, segment ℝ (p i k) (p i (k + 1)) ⊆
    segment ℝ (P.spotPoint (P.routeSpot x a)) (P.spotPoint (P.routeSpot x (a + 1)))
  height_ne : ∀ i k, S c i k 2 ≠ 0
  middle : ∀ i k, Even k → 0 < S c i (k - 1) 2 * S c i (k + 1) 2 →
    0 < S c i (k - 1) 2 * S c i k 2
  arm : ∀ i k x, p i k ∈ segment ℝ (P.spotPoint (P.routeSpot x 0))
      (P.spotPoint (P.routeSpot x 1)) → ∀ j ∈ Set.Icc (k - 1) (k + 1),
    0 < upperSign x * S c i j 2 ∧ 0 < (P.armForm x).contLinear (S c i j)

variable {hP h hsph hred} {Z : Finset (ι × Fin N)} {p : ι → ℤ → Space}
  {S : Bool → ι → ℤ → Space} {c : Bool} {T : Finset (Finset Space)}

namespace StripAlong

variable (hS : hP.StripAlong h hsph hred Z p S c T)
include hS

/-- A simplex with an inner point on the link lies in it, the link being the boundary. -/
theorem full {t : Finset Space} (ht : t ∈ T) {r : Finset Space} (hr : r ⊆ t)
    (hne : (openFace r ∩ (hP.layoutCells h hsph hred).linkSet).Nonempty) :
    convexHull ℝ (r : Set Space) ⊆ (hP.layoutCells h hsph hred).linkSet := by
  obtain ⟨x, hxr, hxP⟩ := hne
  rw [← hS.boundary_space] at hxP ⊢
  obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.1 hxP
  obtain ⟨g, hge, hg, hxg⟩ := Canon.exists_mem_openFace hxe
  obtain ⟨-, s, hs, hes⟩ := mem_edges.1 (mem_boundary.1 he).1
  have hK : ∀ u, u ∈ hS.embedded.complex.faces ↔ _ := fun _ => IsEmbedded.mem_complex
  have hr0 : r.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    subst h0
    obtain ⟨w, -, hw, -⟩ := hxr
    simp at hw
  have := face_eq_of_mem_openFace ((hK r).2 ⟨hr0, t, ht, hr⟩)
    ((hK g).2 ⟨hg, s, hs, hge.trans hes⟩) hxr hxg
  subst this
  exact (convexHull_mono (Finset.coe_subset.2 hge)).trans
    (Set.subset_biUnion_of_mem (u := fun e : Finset Space => convexHull ℝ (e : Set Space)) he)

/-- A node is a vertex of the strip, with the tips next to it. -/
theorem exists_isStripVertex (i : ι) (k : ℤ) :
    ∃ j₀ j₁, IsStripVertex hS.embedded.complex (hP.layoutCells h hsph hred).linkSet (p i k)
        (p i (k - 1)) (p i (k + 1)) (p i j₀ + S c i j₀) (p i k + S c i k) (p i j₁ + S c i j₁) ∧
      j₀ = (if Even k then k - 1 else k) ∧ j₁ = (if Even k then k + 1 else k) := by
  have hKf : ∀ s, s ∈ hS.embedded.complex.faces ↔ _ := fun _ => IsEmbedded.mem_complex
  have hfull : ∀ r ∈ hS.embedded.complex.faces,
      (openFace r ∩ (hP.layoutCells h hsph hred).linkSet).Nonempty →
        convexHull ℝ (r : Set Space) ⊆ (hP.layoutCells h hsph hred).linkSet :=
    fun r hr => have ⟨_, t, ht, hrt⟩ := (hKf r).1 hr; hS.full ht hrt
  have hfullv : ∀ r ∈ hS.embedded.complex.faces,
      (r : Set Space) ⊆ (hP.layoutCells h hsph hred).linkSet →
        convexHull ℝ (r : Set Space) ⊆ (hP.layoutCells h hsph hred).linkSet :=
    fun r hr => have ⟨_, t, ht, hrt⟩ := (hKf r).1 hr; hS.full_vertices t ht r hrt
  refine ⟨_, _, ?_, rfl, rfl⟩
  by_cases hk : Even k
  · simp only [if_pos hk]
    exact isStripVertex_of_even hS.even hS.periodic hS.shared hS.straight c hS.near hS.core
      hS.embedded hS.embedded.finite_complex hKf hfull hfullv i k hk (hS.mem_vertices i k)
  · simp only [if_neg hk]
    exact isStripVertex_of_odd hS.even hS.periodic hS.shared hS.straight c hS.near hS.core
      hS.embedded hS.embedded.finite_complex hKf hfull hfullv i k hk (hS.mem_vertices i k)

/-- The neighbours of a node lie in the directions of two segments of the link at it. -/
theorem exists_directions (i : ι) (k : ℤ) {u w : Space}
    (hu : segment ℝ (p i k) u ⊆ (hP.layoutCells h hsph hred).linkSet)
    (hw : segment ℝ (p i k) w ⊆ (hP.layoutCells h hsph hred).linkSet) (hu0 : u ≠ p i k)
    (hw0 : w ≠ p i k) (huw : ∀ r : ℝ, 0 < r → w - p i k ≠ r • (u - p i k)) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧
      (p i (k - 1) - p i k = s • (u - p i k) ∧ p i (k + 1) - p i k = t • (w - p i k) ∨
        p i (k - 1) - p i k = s • (w - p i k) ∧ p i (k + 1) - p i k = t • (u - p i k)) := by
  obtain ⟨_, _, hv, -⟩ := hS.exists_isStripVertex i k
  exact exists_pos_smul_eq_sub hv.near_core hu hw hu0 hw0 huw

omit hS in
/-- An affine function zero at a point is as nonnegative along a ray as at one point of it. -/
private theorem form_nonneg {l : Space →ᴬ[ℝ] ℝ} {x a u : Space} {s : ℝ} (hx : l x = 0)
    (hu : 0 ≤ l u) (hs : 0 < s) (ha : a - x = s • (u - x)) : 0 ≤ l a := by
  have := congrArg l.contLinear ha
  rw [map_smul, affine_contLinear_sub, affine_contLinear_sub, hx, sub_zero, sub_zero,
    smul_eq_mul] at this
  rw [this]
  positivity

omit hS in
/-- The value of an affine function at the end of a vector. -/
private theorem form_add (l : Space →ᴬ[ℝ] ℝ) (x w : Space) :
    l (x + w) = l x + l.contLinear w := by
  simpa using affine_apply_add_smul l x w 1

/-- At a node with spokes on one side of a form the surface keeps off the other side. -/
theorem eventually_separated (i : ι) (k : ℤ) {u w : Space}
    (hu : segment ℝ (p i k) u ⊆ (hP.layoutCells h hsph hred).linkSet)
    (hw : segment ℝ (p i k) w ⊆ (hP.layoutCells h hsph hred).linkSet) (hu0 : u ≠ p i k)
    (hw0 : w ≠ p i k) (huw : ∀ r : ℝ, 0 < r → w - p i k ≠ r • (u - p i k))
    {l : Space →ᴬ[ℝ] ℝ} (hl : l (p i k) = 0) (hlu : 0 ≤ l u) (hlw : 0 ≤ l w)
    (hpos : ∀ j ∈ Set.Icc (k - 1) (k + 1), (j = k ∨ Even k) → 0 < l.contLinear (S c i j)) :
    ∀ᶠ q : Space → Space in 𝓝 id, (∀ v ∈ (hP.layoutCells h hsph hred).linkSet, q v = v) →
      Set.InjOn q (vertices T : Set Space) → IsEmbedded (T.image (Finset.image q)) id →
      MeetsOnlyIn (⋃ t ∈ T.image (Finset.image q), convexHull ℝ (t : Set Space)) {y | l y ≤ 0}
        (hP.layoutCells h hsph hred).linkSet (p i k) := by
  obtain ⟨j₀, j₁, hv, e₀, e₁⟩ := hS.exists_isStripVertex i k
  obtain ⟨hm, hp⟩ : 0 ≤ l (p i (k - 1)) ∧ 0 ≤ l (p i (k + 1)) := by
    obtain ⟨s, t, hs, ht, g | g⟩ := hS.exists_directions i k hu hw hu0 hw0 huw
    exacts [⟨form_nonneg hl hlu hs g.1, form_nonneg hl hlw ht g.2⟩,
      ⟨form_nonneg hl hlw hs g.1, form_nonneg hl hlu ht g.2⟩]
  have htip : ∀ j ∈ Set.Icc (k - 1) (k + 1), (j = k ∨ Even k) → 0 < l (p i j + S c i j) :=
    fun j hj hj' => by
      rw [form_add]
      have := hpos j hj hj'
      obtain rfl | rfl | rfl : j = k - 1 ∨ j = k ∨ j = k + 1 := by
        obtain ⟨g, g'⟩ := hj; omega
      all_goals linarith
  refine hv.eventually_meetsOnlyIn (fun _ => IsEmbedded.mem_complex) hl hm hp ?_
    (htip k ⟨by omega, by omega⟩ (.inl rfl)) ?_
  · rw [e₀]; split_ifs with hk
    exacts [htip _ ⟨le_rfl, by omega⟩ (.inr hk), htip k ⟨by omega, by omega⟩ (.inl rfl)]
  · rw [e₁]; split_ifs with hk
    exacts [htip _ ⟨by omega, le_rfl⟩ (.inr hk), htip k ⟨by omega, by omega⟩ (.inl rfl)]

/-- Away from a change the heights at a node have one sign. -/
theorem exists_sign (i : ι) (k : ℤ) (hnc : Even k → ¬S c i (k - 1) 2 * S c i (k + 1) 2 < 0) :
    ∃ σ : ℝ, ∀ j ∈ Set.Icc (k - 1) (k + 1), (j = k ∨ Even k) → 0 < σ * S c i j 2 := by
  refine ⟨S c i k 2, fun j hj hj' => ?_⟩
  rcases eq_or_ne j k with rfl | hjk
  · exact mul_self_pos.2 (hS.height_ne i j)
  have hk := hj'.resolve_left hjk
  have h₀ := (not_lt.1 (hnc hk)).lt_of_ne'
    (mul_ne_zero (hS.height_ne i (k - 1)) (hS.height_ne i (k + 1)))
  have h₁ := hS.middle i k hk h₀
  obtain rfl | rfl : j = k - 1 ∨ j = k + 1 := by obtain ⟨g, g'⟩ := hj; omega
  · linarith
  · rcases mul_pos_iff.1 h₀ with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases mul_pos_iff.1 h₁ with g | g <;>
      first | exact absurd g.1 a.not_gt | exact mul_pos g.2 b | exact mul_pos_of_neg_of_neg g.2 b

/-- A segment of the strip lies in an arm or in a level step. -/
theorem exists_step (i : ι) (k : ℤ) :
    (∃ y, segment ℝ (p i k) (p i (k + 1)) ⊆
        segment ℝ (P.spotPoint (P.routeSpot y 0)) (P.spotPoint (P.routeSpot y 1))) ∨
      ∃ y a, 0 < a ∧ a + 1 < P.routeLength y ∧ segment ℝ (p i k) (p i (k + 1)) ⊆
        segment ℝ (P.spotPoint (P.routeSpot y a)) (P.spotPoint (P.routeSpot y (a + 1))) := by
  obtain ⟨x, a, ha, hsub⟩ := hS.step i k
  rcases (show a = 0 ∨ a + 1 = P.routeLength x ∨ (0 < a ∧ a + 1 < P.routeLength x) by omega)
    with rfl | hlast | hb
  · exact .inl ⟨x, hsub⟩
  · refine .inl ⟨D.edge x, ?_⟩
    rwa [segment_symm ℝ (P.spotPoint (P.routeSpot x a)), ← hP.routeSpot_edge ha.le,
      ← hP.routeSpot_edge hlast.le, show P.routeLength x - a = 1 by omega,
      show P.routeLength x - (a + 1) = 0 by omega] at hsub
  · exact .inr ⟨x, a, hb.1, hb.2, hsub⟩

/-- The node at a visit of a crossing keeps off the two forms of the arms there. -/
theorem eventually_visit (i : ι) (k : ℤ) (y : Fin D.numCrossings × Fin 4)
    (hy : p i k = P.spotPoint (endSpot y)) :
    ∀ᶠ q : Space → Space in 𝓝 id, (∀ v ∈ (hP.layoutCells h hsph hred).linkSet, q v = v) →
      Set.InjOn q (vertices T : Set Space) → IsEmbedded (T.image (Finset.image q)) id →
      MeetsOnlyIn (⋃ t ∈ T.image (Finset.image q), convexHull ℝ (t : Set Space))
        {X | P.armForm y X ≤ 0 ∧ P.armForm (D.opposite y) X ≤ 0}
        (hP.layoutCells h hsph hred).linkSet (p i k) := by
  have hopp : D.opposite (D.opposite y) = y := by
    obtain ⟨c', s⟩ := y
    fin_cases s <;> simp [UnorientedDiagram.opposite]
  have e0 : ∀ z, P.routeSpot z 0 = endSpot z := fun z => if_pos rfl
  have main : ∀ z, p i k = P.spotPoint (endSpot z) → ∀ s t : ℝ, 0 < s → 0 < t →
      D.opposite (D.opposite z) = z →
      p i (k - 1) - p i k = s • (P.spotPoint (P.routeSpot z 1) - p i k) →
      p i (k + 1) - p i k = t • (P.spotPoint (P.routeSpot (D.opposite z) 1) - p i k) →
      ∀ᶠ q : Space → Space in 𝓝 id, (∀ v ∈ (hP.layoutCells h hsph hred).linkSet, q v = v) →
        Set.InjOn q (vertices T : Set Space) → IsEmbedded (T.image (Finset.image q)) id →
        MeetsOnlyIn (⋃ t ∈ T.image (Finset.image q), convexHull ℝ (t : Set Space))
          {X | P.armForm z X ≤ 0 ∧ P.armForm (D.opposite z) X ≤ 0}
          (hP.layoutCells h hsph hred).linkSet (p i k) := by
    intro z hz s t hs ht hzz g g'
    obtain ⟨j₀, j₁, hv, e₀, e₁⟩ := hS.exists_isStripVertex i k
    obtain ⟨a0, a1, a2, -⟩ := hP.armForm_ends z
    obtain ⟨b0, b1, b2, -⟩ := hP.armForm_ends (D.opposite z)
    rw [hzz] at b2
    rw [e0, endSpot_opposite, ← hz] at b0
    rw [e0, ← hz] at a0
    have val : ∀ (l : Space →ᴬ[ℝ] ℝ) (a u : Space) (r : ℝ), l (p i k) = 0 →
        a - p i k = r • (u - p i k) → l a = r * l u := fun l a u r hl e => by
      have := congrArg l.contLinear e
      rwa [map_smul, affine_contLinear_sub, affine_contLinear_sub, hl, sub_zero, sub_zero] at this
    have m0 : P.armForm z (p i (k - 1)) = 0 := by rw [val _ _ _ _ a0 g, a1, mul_zero]
    have p1 : P.armForm (D.opposite z) (p i (k + 1)) = 0 := by
      rw [val _ _ _ _ b0 g', b1, mul_zero]
    have hmem : ∀ z', p i k = P.spotPoint (endSpot z') → ∀ j ∈ Set.Icc (k - 1) (k + 1),
        0 < (P.armForm z').contLinear (S c i j) := fun z' hz' j hj =>
      (hS.arm i k z' (by rw [hz', e0]; exact left_mem_segment ℝ _ _) j hj).2
    have hz' : p i k = P.spotPoint (endSpot (D.opposite z)) := by rwa [endSpot_opposite]
    refine hv.eventually_meetsOnlyIn_bend (fun _ => IsEmbedded.mem_complex) a0 m0
      (by rw [val _ _ _ _ b0 g, a2]; linarith) ?_ ?_ b0 p1
      (by rw [val _ _ _ _ a0 g', b2]; linarith) ?_ ?_
    · rw [e₀, form_add]; split_ifs
      · rw [m0, zero_add]; exact hmem z hz _ ⟨le_rfl, by omega⟩
      · rw [a0, zero_add]; exact hmem z hz _ ⟨by omega, by omega⟩
    · rw [form_add, a0, zero_add]; exact hmem z hz _ ⟨by omega, by omega⟩
    · rw [form_add, b0, zero_add]; exact hmem _ hz' _ ⟨by omega, by omega⟩
    · rw [e₁, form_add]; split_ifs
      · rw [p1, zero_add]; exact hmem _ hz' _ ⟨by omega, le_rfl⟩
      · rw [b0, zero_add]; exact hmem _ hz' _ ⟨by omega, by omega⟩
  have hL := fun z => hP.two_lt_routeLength z
  have hsub : ∀ z, p i k = P.spotPoint (endSpot z) →
      segment ℝ (p i k) (P.spotPoint (P.routeSpot z 1)) ⊆
        (hP.layoutCells h hsph hred).linkSet := fun z hz => by
    rw [hz, ← e0]
    exact hP.segment_subset_linkSet h hsph hred (a := 0) (by have := hL z; omega)
  have hne : ∀ z, p i k = P.spotPoint (endSpot z) →
      P.spotPoint (P.routeSpot z 1) ≠ p i k := fun z hz => by
    rw [hz, ← e0]
    exact hP.spotPoint_succ_ne (a := 0) (by have := hL z; omega)
  have hy' : p i k = P.spotPoint (endSpot (D.opposite y)) := by rwa [endSpot_opposite]
  obtain ⟨s, t, hs, ht, g | g⟩ := hS.exists_directions i k (hsub y hy) (hsub _ hy') (hne y hy)
    (hne _ hy') fun r _ => by rw [hy]; exact hP.arm_sub_ne_smul y r
  · exact main y hy s t hs ht hopp g.1 g.2
  · refine (main _ hy' s t hs ht (by rw [hopp]) g.1 (by rw [hopp]; exact g.2)).mono
      fun q hq a b d => (hq a b d).mono (.of_forall fun X hX => ?_)
    simpa [hopp, and_comm] using hX

/-- At the foot of an arm the surface keeps off the cells. -/
private theorem eventually_foot (i : ι) (k : ℤ) (y : Fin D.numCrossings × Fin 4)
    (hy : p i k = P.spotPoint (P.routeSpot y 1)) :
    ∀ᶠ q : Space → Space in 𝓝 id, (∀ v ∈ (hP.layoutCells h hsph hred).linkSet, q v = v) →
      Set.InjOn q (vertices T : Set Space) → IsEmbedded (T.image (Finset.image q)) id →
      MeetsOnlyIn (⋃ t ∈ T.image (Finset.image q), convexHull ℝ (t : Set Space))
        (hP.layoutCells h hsph hred).space (hP.layoutCells h hsph hred).linkSet (p i k) := by
  have hL := hP.two_lt_routeLength y
  obtain ⟨a0, a1, -, a2⟩ := hP.armForm_ends y
  obtain ⟨-, -, e2⟩ := coord_endSpot (P := P) y
  obtain ⟨c0, c1, c2⟩ := coord_routeSpot (P := P) (x := y) two_pos hL
  have hh0 : heightForm (upperSign y) (P.spotPoint (P.routeSpot y 0)) = 1 := by
    rw [heightForm_apply, show P.routeSpot y 0 = endSpot y from if_pos rfl, e2,
      upperSign_mul_self]
  have hp2 : P.routePoint y 2 = P.crossingPoint y.1 + axisVector (P.armDirection y) +
      axisVector (P.armDirection y) := by
    rw [routePoint_succ (i := 1) (by omega), routePoint_succ (i := 0) (by omega),
      IsValid.routePoint_zero, hP.routeStep_one, hP.routeStep_zero]
  have hh2 : P.armForm y (P.spotPoint (P.routeSpot y 2)) = 1 := by
    rw [armForm_apply, c2, crossCoord, c0, c1, hp2]
    generalize P.armDirection y = d
    fin_cases d <;> simp [axisVector] <;> ring
  have hu := hP.segment_subset_linkSet h hsph hred (x := y) (a := 0) (by omega)
  have hw := hP.segment_subset_linkSet h hsph hred (x := y) (a := 1) (by omega)
  have hne0 := (hP.spotPoint_succ_ne (x := y) (a := 0) (by omega)).symm
  have hne2 := hP.spotPoint_succ_ne (x := y) (a := 1) (by omega)
  have hdir := fun r hr => hP.step_sub_ne_smul (x := y) one_pos (by omega) (r := r) hr
  have harm := hS.arm i k y (by rw [hy]; exact right_mem_segment ℝ _ _)
  rw [segment_symm] at hu
  have hev := hP.eventually_armForm h hsph hred y (r := 1) ⟨one_pos, le_rfl⟩
  rw [sub_self, zero_smul, zero_add, one_smul] at hev
  rw [zero_add, ← hy] at hu hne0
  rw [← hy] at hw hne2 hdir a1 a2 hev
  have h₀ := hS.eventually_separated i k hu hw hne0 hne2 hdir
    (l := heightForm (upperSign y)) (by simp [a2]) (by rw [hh0]; exact zero_le_one)
    (by simp [c2]) fun j hj _ => by rw [contLinear_heightForm]; exact (harm j hj).1
  have h₁ := hS.eventually_separated i k hu hw hne0 hne2 hdir (l := P.armForm y) a1 a0.ge
    (by rw [hh2]; exact zero_le_one) fun j hj _ => (harm j hj).2
  filter_upwards [h₀, h₁] with q g₀ g₁ u v w
  exact ((g₀ u v w).union (g₁ u v w)).mono
    (hev.mono fun X hX hXS => (hX hXS).imp (fun g => by simpa using g.2) id)

/-- At a level lattice point the surface keeps off the cells. -/
private theorem eventually_inner (i : ι) (k : ℤ) {σ : ℝ}
    (hσ : ∀ j ∈ Set.Icc (k - 1) (k + 1), (j = k ∨ Even k) → 0 < σ * S c i j 2)
    (y : Fin D.numCrossings × Fin 4) {b : ℕ} (h1 : 1 < b) (h2 : b + 1 < P.routeLength y)
    (hy : p i k = P.spotPoint (P.routeSpot y b)) :
    ∀ᶠ q : Space → Space in 𝓝 id, (∀ v ∈ (hP.layoutCells h hsph hred).linkSet, q v = v) →
      Set.InjOn q (vertices T : Set Space) → IsEmbedded (T.image (Finset.image q)) id →
      MeetsOnlyIn (⋃ t ∈ T.image (Finset.image q), convexHull ℝ (t : Set Space))
        (hP.layoutCells h hsph hred).space (hP.layoutCells h hsph hred).linkSet (p i k) := by
  obtain ⟨b, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
  obtain ⟨l₀, l₁, hl, hW⟩ := hP.exists_nodeForms h hsph hred y b.succ_pos
    (show b + 1 < P.routeLength y by omega) (σ := σ) (by omega) (by omega)
  have hu := hP.segment_subset_linkSet h hsph hred (x := y) (a := b) (by omega)
  have hw := hP.segment_subset_linkSet h hsph hred (x := y) (a := b + 1) (by omega)
  have hne0 := (hP.spotPoint_succ_ne (x := y) (a := b) (by omega)).symm
  have hne2 := hP.spotPoint_succ_ne (x := y) (a := b + 1) (by omega)
  have hdir := fun r hr => hP.step_sub_ne_smul (x := y) (a := b + 1) b.succ_pos (by omega)
    (r := r) hr
  rw [segment_symm] at hu
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hdir hl
  rw [← hy] at hu hw hne0 hne2 hdir hW
  have one : ∀ l ∈ [l₀, l₁], ∀ᶠ q : Space → Space in 𝓝 id,
      (∀ v ∈ (hP.layoutCells h hsph hred).linkSet, q v = v) →
      Set.InjOn q (vertices T : Set Space) → IsEmbedded (T.image (Finset.image q)) id →
      MeetsOnlyIn (⋃ t ∈ T.image (Finset.image q), convexHull ℝ (t : Set Space))
        {X | l X ≤ 0} (hP.layoutCells h hsph hred).linkSet (p i k) := fun l hll => by
    obtain ⟨z0, z1, z2, z3⟩ := hl l hll
    rw [← hy] at z0
    refine hS.eventually_separated i k hu hw hne0 hne2 hdir z0 z1 z2 fun j hj hj' => ?_
    rw [z3 _ (by omega)]
    exact hσ j hj hj'
  filter_upwards [one l₀ (by simp), one l₁ (by simp)] with q g₀ g₁ u v w
  exact ((g₀ u v w).union (g₁ u v w)).mono hW

/-- Inside a step with a form for the cells there the surface keeps off them. -/
private theorem eventually_between (i : ι) (k : ℤ) {u w : Space} {l : Space →ᴬ[ℝ] ℝ}
    (hy : p i k ∈ openSegment ℝ u w) (hne : w ≠ u)
    (hsub : segment ℝ u w ⊆ (hP.layoutCells h hsph hred).linkSet) (hlu : l u = 0) (hlw : l w = 0)
    (hpos : ∀ j ∈ Set.Icc (k - 1) (k + 1), (j = k ∨ Even k) → 0 < l.contLinear (S c i j))
    (hW : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ X in 𝓝 ((1 - r) • u + r • w),
      X ∈ (hP.layoutCells h hsph hred).space → l X ≤ 0) :
    ∀ᶠ q : Space → Space in 𝓝 id, (∀ v ∈ (hP.layoutCells h hsph hred).linkSet, q v = v) →
      Set.InjOn q (vertices T : Set Space) → IsEmbedded (T.image (Finset.image q)) id →
      MeetsOnlyIn (⋃ t ∈ T.image (Finset.image q), convexHull ℝ (t : Set Space))
        (hP.layoutCells h hsph hred).space (hP.layoutCells h hsph hred).linkSet (p i k) := by
  have hk := openSegment_subset_segment ℝ _ _ hy
  have hev : ∀ᶠ X in 𝓝 (p i k), X ∈ (hP.layoutCells h hsph hred).space → l X ≤ 0 := by
    obtain ⟨α, β, hα, hβ, hab, e⟩ := hy
    obtain rfl : α = 1 - β := by linarith
    rw [← e]
    exact hW β ⟨hβ, by linarith⟩
  refine (hS.eventually_separated i k
    (((convex_segment _ _).segment_subset hk (left_mem_segment ℝ _ _)).trans hsub)
    (((convex_segment _ _).segment_subset hk (right_mem_segment ℝ _ _)).trans hsub)
    (fun e => hne (left_mem_openSegment_iff.1 (by rw [← e] at hy; exact hy)).symm)
    (fun e => hne (right_mem_openSegment_iff.1 (by rw [← e] at hy; exact hy)).symm)
    (fun r hr => sub_ne_smul_of_mem_openSegment hne hy hr) (eq_zero_of_mem_segment hlu hlw hk)
    hlu.ge hlw.ge hpos).mono fun q hq a b d => (hq a b d).mono hev

/-- **At a node that is no change** the surface keeps off the cells. -/
theorem eventually_node (i : ι) (k : ℤ)
    (hnc : Even k → ¬S c i (k - 1) 2 * S c i (k + 1) 2 < 0) :
    ∀ᶠ q : Space → Space in 𝓝 id, (∀ v ∈ (hP.layoutCells h hsph hred).linkSet, q v = v) →
      Set.InjOn q (vertices T : Set Space) → IsEmbedded (T.image (Finset.image q)) id →
      MeetsOnlyIn (⋃ t ∈ T.image (Finset.image q), convexHull ℝ (t : Set Space))
        (hP.layoutCells h hsph hred).space (hP.layoutCells h hsph hred).linkSet (p i k) := by
  obtain ⟨σ, hσ⟩ := hS.exists_sign i k hnc
  obtain ⟨x, a, ha, hsub⟩ := hS.step i k
  rcases hP.spot_cases ha (hsub (left_mem_segment ℝ _ _)) with
    ⟨y, hy⟩ | ⟨y, hy⟩ | ⟨y, b, hb1, hb2, hy⟩ | ⟨y, hy⟩ | ⟨y, b, hb1, hb2, hy⟩
  · refine (hS.eventually_visit i k y hy).mono fun q hq u v w => (hq u v w).mono ?_
    rw [hy]
    exact hP.eventually_visitForms h hsph hred y
  · exact hS.eventually_foot i k y hy
  · exact hS.eventually_inner i k hσ y hb1 hb2 hy
  · have hL := hP.two_lt_routeLength y
    obtain ⟨a0, a1, -⟩ := hP.armForm_ends y
    exact hS.eventually_between i k hy (hP.spotPoint_succ_ne (x := y) (a := 0) (by omega))
      (hP.segment_subset_linkSet h hsph hred (x := y) (a := 0) (by omega)) a0 a1
      (fun j hj _ => (hS.arm i k y (openSegment_subset_segment ℝ _ _ hy) j hj).2)
      fun r hr => (hP.eventually_armForm h hsph hred y ⟨hr.1, hr.2.le⟩).mono fun X hX hXS =>
        (hX hXS).resolve_left fun g => hr.2.ne g.1
  · obtain ⟨l, l0, l1, l2, hW⟩ := hP.exists_stepForm h hsph hred y
      (show b < P.routeLength y by omega) (σ := σ) (by omega) (by omega)
    exact hS.eventually_between i k hy (hP.spotPoint_succ_ne (by omega))
      (hP.segment_subset_linkSet h hsph hred (by omega)) l0 l1
      (fun j hj hj' => by rw [l2 _ (by omega)]; exact hσ j hj hj') hW

/-- A point of the link off the nodes is in a piece with a form that holds the cells there. -/
theorem exists_piece {x : Space} (hx : x ∈ (hP.layoutCells h hsph hred).linkSet)
    (hxn : ∀ i k, p i k ≠ x) :
    ∃ p₀ p₁ a, IsStripPiece T (hP.layoutCells h hsph hred).linkSet p₀ p₁ a ∧
      x ∈ openSegment ℝ p₀ p₁ ∧ ∃ l : Space →ᴬ[ℝ] ℝ, l p₀ = 0 ∧ l p₁ = 0 ∧ 0 < l a ∧
        ∀ m ∈ openSegment ℝ p₀ p₁, ∀ᶠ y in 𝓝 m,
          y ∈ (hP.layoutCells h hsph hred).space → l y ≤ 0 := by
  obtain ⟨i, k, hk⟩ := (hS.core x).1 hx
  have hxo := mem_openSegment_of_ne_left_right (hxn i k) (hxn i (k + 1)) hk
  have hne : p i k ≠ p i (k + 1) := fun e => by
    rw [← e, openSegment_same] at hxo
    exact hxn i k hxo.symm
  set o := oddNode k with ho
  obtain ⟨hseg, hend, hoI⟩ : (openSegment ℝ (p i o) (p i (evenNode k)) =
      openSegment ℝ (p i k) (p i (k + 1))) ∧
      p i o ∈ segment ℝ (p i k) (p i (k + 1)) ∧
        p i (evenNode k) ∈ segment ℝ (p i k) (p i (k + 1)) := by
    rcases oddNode_evenNode k with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [ho, e, e']
    exacts [⟨openSegment_symm ℝ _ _, right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩,
      ⟨rfl, left_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩]
  refine ⟨_, _, _, isStripPiece_of_stripSpace hS.even hS.periodic hS.shared hS.straight c hS.near
    hS.core i k (hS.mem_vertices i k) (hS.mem_vertices i (k + 1)), hseg ▸ hxo, ?_⟩
  rw [← ho, hseg]
  rcases hS.exists_step i k with ⟨y, hsub⟩ | ⟨y, b, hb1, hb2, hsub⟩
  · obtain ⟨a0, a1, -⟩ := hP.armForm_ends y
    refine ⟨P.armForm y, eq_zero_of_mem_segment a0 a1 (hsub hend),
      eq_zero_of_mem_segment a0 a1 (hsub hoI), ?_, fun m hm => ?_⟩
    · rw [form_add, eq_zero_of_mem_segment a0 a1 (hsub hend), zero_add]
      exact (hS.arm i o y (hsub hend) o ⟨by omega, by omega⟩).2
    · obtain ⟨α, β, hα, hβ, hab, e⟩ := mem_openSegment_of_segment_subset hsub hne hm
      obtain rfl : α = 1 - β := by linarith
      rw [← e]
      exact (hP.eventually_armForm h hsph hred y ⟨hβ, by linarith⟩).mono fun X hX hXS =>
        (hX hXS).resolve_left fun g => by linarith [g.1]
  · obtain ⟨l, l0, l1, l2, hW⟩ := hP.exists_stepForm h hsph hred y
      (show b < P.routeLength y by omega) (σ := S c i o 2) (by omega) (by omega)
    refine ⟨l, eq_zero_of_mem_segment l0 l1 (hsub hend),
      eq_zero_of_mem_segment l0 l1 (hsub hoI), ?_, fun m hm => ?_⟩
    · rw [form_add, eq_zero_of_mem_segment l0 l1 (hsub hend), zero_add, l2 _ (by omega)]
      exact mul_self_pos.2 (hS.height_ne i o)
    · obtain ⟨α, β, hα, hβ, hab, e⟩ := mem_openSegment_of_segment_subset hsub hne hm
      obtain rfl : α = 1 - β := by linarith
      rw [← e]
      exact hW β ⟨hβ, by linarith⟩

/-- **At a change** the surface meets the level in one ray, on the side to which it leans. -/
theorem eventually_change (i : ι) {k : ℤ} (hk : Even k)
    (hch : S c i (k - 1) 2 * S c i (k + 1) 2 < 0) {l : Space →ᴬ[ℝ] ℝ} {u w : Space}
    (hk' : p i k ∈ openSegment ℝ u w) (huw : w ≠ u)
    (hsub : segment ℝ u w ⊆ (hP.layoutCells h hsph hred).linkSet) (hu : u 2 = 0) (hw : w 2 = 0)
    (hlu : l u = 0) (hlw : l w = 0)
    (hpos : ∀ j ∈ Set.Icc (k - 1) (k + 1), 0 < l.contLinear (S c i j)) :
    ∀ᶠ q : Space → Space in 𝓝 id, (∀ v ∈ (hP.layoutCells h hsph hred).linkSet, q v = v) →
      Set.InjOn q (vertices T : Set Space) → IsEmbedded (T.image (Finset.image q)) id →
      (∀ v ∈ vertices T, v ∉ (hP.layoutCells h hsph hred).linkSet → q v 2 ≠ 0) →
      MeetsInRay (⋃ t ∈ T.image (Finset.image q), convexHull ℝ (t : Set Space))
        {X | X 2 = 0} {X | X 2 = 0 ∧ 0 < l X} (hP.layoutCells h hsph hred).linkSet (p i k) := by
  obtain ⟨j₀, j₁, hv, rfl, rfl⟩ := hS.exists_isStripVertex i k
  simp only [if_pos hk] at hv
  have hks := openSegment_subset_segment ℝ u w hk'
  obtain ⟨s, t, hs, ht, g⟩ := hS.exists_directions i k
    (((convex_segment _ _).segment_subset hks (left_mem_segment ℝ _ _)).trans hsub)
    (((convex_segment _ _).segment_subset hks (right_mem_segment ℝ _ _)).trans hsub)
    (fun e => huw (left_mem_openSegment_iff.1 (by rw [← e] at hk'; exact hk')).symm)
    (fun e => huw (right_mem_openSegment_iff.1 (by rw [← e] at hk'; exact hk')).symm)
    fun r hr => sub_ne_smul_of_mem_openSegment huw hk' hr
  have zero : ∀ f : Space →ᴬ[ℝ] ℝ, f u = 0 → f w = 0 →
      f (p i k) = 0 ∧ f (p i (k - 1)) = 0 ∧ f (p i (k + 1)) = 0 := by
    intro f fu fw
    have fk := eq_zero_of_mem_segment fu fw hks
    have val : ∀ (a v : Space) (r : ℝ), f v = 0 → a - p i k = r • (v - p i k) → f a = 0 :=
      fun a v r fv e => by
        have := congrArg f.contLinear e
        rwa [map_smul, affine_contLinear_sub, affine_contLinear_sub, fk, fv, sub_zero, sub_zero,
          smul_zero] at this
    rcases g with ⟨g₀, g₁⟩ | ⟨g₀, g₁⟩
    exacts [⟨fk, val _ _ _ fu g₀, val _ _ _ fw g₁⟩, ⟨fk, val _ _ _ fw g₀, val _ _ _ fu g₁⟩]
  obtain ⟨l0, lm, lp⟩ := zero l hlu hlw
  have ha : 0 < l (p i (k - 1) + S c i (k - 1)) := by
    rw [form_add, lm, zero_add]; exact hpos _ ⟨le_rfl, by omega⟩
  have hb : 0 < l (p i k + S c i k) := by
    rw [form_add, l0, zero_add]; exact hpos _ ⟨by omega, by omega⟩
  have hb' : 0 < l (p i (k + 1) + S c i (k + 1)) := by
    rw [form_add, lp, zero_add]; exact hpos _ ⟨by omega, le_rfl⟩
  have core : ∀ (σ : ℝ) {a b b' p₀ p₁ : Space}, σ ≠ 0 →
      IsStripVertex hS.embedded.complex (hP.layoutCells h hsph hred).linkSet (p i k) p₀ p₁ a b b' →
      heightForm σ p₀ = 0 → heightForm σ p₁ = 0 → l p₀ = 0 → l p₁ = 0 →
      σ * a 2 < 0 → 0 < σ * b 2 → 0 < σ * b' 2 → 0 < l a → 0 < l b →
      ∀ᶠ q : Space → Space in 𝓝 id, (∀ v ∈ (hP.layoutCells h hsph hred).linkSet, q v = v) →
        Set.InjOn q (vertices T : Set Space) → IsEmbedded (T.image (Finset.image q)) id →
        (∀ v ∈ vertices T, v ∉ (hP.layoutCells h hsph hred).linkSet → q v 2 ≠ 0) →
        MeetsInRay (⋃ t ∈ T.image (Finset.image q), convexHull ℝ (t : Set Space))
          {X | X 2 = 0} {X | X 2 = 0 ∧ 0 < l X} (hP.layoutCells h hsph hred).linkSet (p i k) := by
    intro σ a b b' p₀ p₁ hσ hv' z0 z1 y0 y1 za zb zb' la lb
    refine (hv'.eventually_meetsInRay (fun _ => IsEmbedded.mem_complex) (z := heightForm σ)
      (y := l) (zero _ (by simp [hu]) (by simp [hw])).1 z0 z1 l0 y0 y1 (by simpa using za)
      (by simpa using zb) (by simpa using zb') ?_).mono fun q hq x y z hav => ?_
    · simp only [heightForm_apply]
      nlinarith [mul_pos zb la, mul_pos (neg_pos.2 za) lb]
    · simpa [hσ] using hq x y z fun v hv hvP => by simpa [hσ] using hav v hv hvP
  obtain ⟨z0, zm, zp⟩ := zero (heightForm 1) (by simp [hu]) (by simp [hw])
  simp only [heightForm_apply, one_mul] at z0 zm zp
  have hσz : ∀ σ : ℝ, heightForm σ (p i (k - 1)) = 0 ∧ heightForm σ (p i (k + 1)) = 0 :=
    fun σ => by simp [zm, zp]
  have ea : ∀ (σ : ℝ) (v e : Space), v 2 = 0 → σ * (v + e) 2 = σ * e 2 :=
    fun σ v e hv0 => by simp [hv0]
  rcases mul_neg_iff.1 hch with ⟨g₀, g₁⟩ | ⟨g₀, g₁⟩ <;>
    rcases (hS.height_ne i k).lt_or_gt with g₂ | g₂
  · exact core (-1) (by norm_num) hv (hσz _).1 (hσz _).2 lm lp
      (by rw [ea _ _ _ zm]; linarith) (by rw [ea _ _ _ z0]; linarith)
      (by rw [ea _ _ _ zp]; linarith) ha hb
  · exact core 1 one_ne_zero hv.reverse (hσz _).2 (hσz _).1 lp lm
      (by rw [ea _ _ _ zp]; linarith) (by rw [ea _ _ _ z0]; linarith)
      (by rw [ea _ _ _ zm]; linarith) hb' hb
  · exact core (-1) (by norm_num) hv.reverse (hσz _).2 (hσz _).1 lp lm
      (by rw [ea _ _ _ zp]; linarith) (by rw [ea _ _ _ z0]; linarith)
      (by rw [ea _ _ _ zm]; linarith) hb' hb
  · exact core 1 one_ne_zero hv (hσz _).1 (hσz _).2 lm lp
      (by rw [ea _ _ _ zm]; linarith) (by rw [ea _ _ _ z0]; linarith)
      (by rw [ea _ _ _ zp]; linarith) ha hb

end StripAlong

end Canon.UnorientedDiagram.Layout.IsValid
