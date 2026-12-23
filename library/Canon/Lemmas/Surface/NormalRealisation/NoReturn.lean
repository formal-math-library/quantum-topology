/-
From arcs in the faces to a normal multicurve.
-/
import Canon.Lemmas.Surface.NormalCurvePieces.Sides
import Canon.Lemmas.Surface.NormalCurve.SideRank

/-!
# A curve system made of arcs in the faces is normal

The last step of the construction of a normal multicurve with given numbers of points on the
edges of an ideal triangulation.  The construction produces a curve system which crosses
the edges transversally and whose trace in every face is covered by finitely many pairwise
disjoint closed subsets of the triangle, the arcs, each of which has at most one point on each
side.  Such a curve system has no returning piece: a piece of a curve which runs in an open
face between two points of the edges is connected, so it lies in one arc, and an arc has only
one point on the side where the piece starts.  So the curve system is normal, and its numbers of
points on the edges are the numbers of end points of the arcs on the sides.

## Main statements

* `Surface.IdealTriangulation.hasNoReturn_of_arcs`: the curves have no returning piece.
* `Surface.IdealTriangulation.ncard_sideParams_of_eq_image`: a side whose points are at the
  parameters `(m + 1) / (N + 1)`, `m < N`, carries `N` points.
* `Surface.IdealTriangulation.isNormalCurve_of_arcs`: the trace of the curve system is in normal
  position, with the numbers of points on the sides as edge numbers.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : IdealTriangulation S F E}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- **A curve system made of arcs has no returning piece.**  Let `γ` be a curve system of a
surface with an ideal triangulation, each curve of which crosses the edges transversally.
Suppose that for every face `f` there are finitely many pairwise disjoint closed subsets `c f a`
of the triangle, each with at most one point on each side, which contain all the points of the
triangle that the face map sends into the curves.  Then no curve of the system has a returning
piece: a returning piece would lie in one of these subsets, so its two ends would be the same
point and it would be a whole number of periods of its curve; but a closed curve which lies in
an open face for a whole period, except at its ends, does not cross the edge there. -/
theorem hasNoReturn_of_arcs {n : ℕ} {γ : Fin n → ℝ → S} (hγ : IsCurveSystem γ)
    (ht : ∀ i, lam.IsEdgeTransverse (γ i))
    {ι : F → Type*} [∀ f, Finite (ι f)] {c : ∀ f, ι f → Set (Fin 3 → ℝ)}
    (hclosed : ∀ f a, IsClosed (c f a))
    (hdisj : ∀ f a a', a ≠ a' → Disjoint (c f a) (c f a'))
    (hside : ∀ f a (j : Fin 3) (y y' : Fin 3 → ℝ), y ∈ c f a → y' ∈ c f a → y (j + 2) = 0 →
      y' (j + 2) = 0 → y = y')
    (hcover : ∀ (f : F) (y : idealTriangle), lam.faceMap f y ∈ ⋃ i, range (γ i) →
      ∃ a, (y : Fin 3 → ℝ) ∈ c f a)
    (i : Fin n) : lam.HasNoReturn (γ i) := by
  intro f k Y t₁ t₂ h12 hYc hYl hYp hk hk2
  have hl := left_mem_Icc.2 h12.le
  have hr := right_mem_Icc.2 h12.le
  -- every point of the piece lies in an arc
  have hmem : ∀ s ∈ Icc t₁ t₂, ∃ a', Y s ∈ c f a' := fun s hs => by
    obtain ⟨h1, h2⟩ := hYl s hs
    exact hcover f ⟨Y s, h1⟩ (h2 ▸ mem_iUnion.2 ⟨i, mem_range_self s⟩)
  -- the piece is connected, so it lies in one arc
  obtain ⟨a₀, ha₀⟩ := hmem _ hl
  have hconn : IsPreconnected (Y '' Icc t₁ t₂) := isPreconnected_Icc.image _ hYc
  have hsub : Y '' Icc t₁ t₂ ⊆ c f a₀ := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨a', ha'⟩ := hmem s hs
    by_contra hnot
    have hne : a' ≠ a₀ := fun h' => hnot (h' ▸ ha')
    have hB : IsClosed (⋃ a'' ∈ {a'' | a'' ≠ a₀}, c f a'') :=
      (toFinite {a'' : ι f | a'' ≠ a₀}).isClosed_biUnion fun a'' _ => hclosed f a''
    obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_closed_iff.1 hconn _ _ (hclosed f a₀) hB
      (by
        rintro _ ⟨s', hs', rfl⟩
        obtain ⟨a'', ha''⟩ := hmem s' hs'
        by_cases h'' : a'' = a₀
        · exact Or.inl (h'' ▸ ha'')
        · exact Or.inr (mem_biUnion (show a'' ∈ {a'' | a'' ≠ a₀} from h'') ha''))
      ⟨_, mem_image_of_mem _ hl, ha₀⟩
      ⟨_, mem_image_of_mem _ hs, mem_biUnion (show a' ∈ {a'' | a'' ≠ a₀} from hne) ha'⟩
    obtain ⟨a'', ha''ne, hz3⟩ := mem_iUnion₂.1 hz2
    exact disjoint_left.1 (hdisj f a₀ a'' (Ne.symm ha''ne)) hz1 hz3
  -- its two ends lie on the same side, so they coincide
  have hends : Y t₁ = Y t₂ :=
    hside f a₀ k _ _ (hsub (mem_image_of_mem _ hl)) (hsub (mem_image_of_mem _ hr)) hk hk2
  obtain ⟨h1, h2⟩ := hYl _ hl
  have hγeq : γ i t₁ = γ i t₂ := by
    obtain ⟨h3, h4⟩ := hYl _ hr
    rw [← h2, ← h4]
    congr 1
    exact Subtype.ext hends
  -- so the piece is a whole number of periods of the curve
  obtain ⟨-, q, hq⟩ := hγ.eq_imp i i _ _ hγeq
  have hq1 : 1 ≤ q := by
    have h5 : (0 : ℝ) < q := by linarith
    have h6 : (0 : ℤ) < q := by exact_mod_cast h5
    omega
  by_cases hq2 : 2 ≤ q
  · -- more than one period: after one period the curve is on an edge, inside the open triangle
    have hq2' : (2 : ℝ) ≤ q := by exact_mod_cast hq2
    have hmem1 : t₁ + 1 ∈ Ioo t₁ t₂ := ⟨by linarith, by linarith⟩
    obtain ⟨h3, h4⟩ := hYl _ (Ioo_subset_Icc_self hmem1)
    refine lam.faceMap_notMem_edgeSet_of_pos (f := f) (x := ⟨Y (t₁ + 1), h3⟩) (hYp _ hmem1)
      (lam.side f k) ?_
    rw [h4, hγ.periodic i t₁, ← h2]
    exact lam.faceMap_mem_edgeSet (x := ⟨Y t₁, h1⟩) hk
  · -- one period: the curve arrives on the side of the face from which it leaves
    have hq' : q = 1 := by omega
    have ht2 : t₂ = t₁ + 1 := by
      rw [hq, hq']
      push_cast
      rfl
    refine ((ht i).side_eq_and_ne (u := t₁ - 1) (τ := t₁) (v := t₂) (by linarith) h12
      (f := f) (g := f) (y := fun s => Y (s + 1)) (z := Y) (k := k) (l := k) ?_ ?_ ?_ hYc hYl
      hYp ?_ hk).2 rfl
    · exact hYc.comp (continuous_id.add continuous_const).continuousOn fun s hs =>
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · intro s hs
      obtain ⟨h3, h4⟩ := hYl (s + 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact ⟨h3, h4.trans (hγ.periodic i s)⟩
    · intro s hs
      exact hYp (s + 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · show Y (t₁ + 1) (k + 2) = 0
      rw [← ht2]
      exact hk2

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- A side of a face on which the points of the subset `C` are at the parameters
`(m + 1) / (N + 1)`, `m < N`, carries `N` points of `C`. -/
theorem ncard_sideParams_of_eq_image {C : Set S} {f : F} {j : Fin 3} {N : ℕ}
    (hC : lam.sideParams C f j = (fun m : ℕ => ((m : ℝ) + 1) / ((N : ℝ) + 1)) '' Iio N) :
    (lam.sideParams C f j).ncard = N := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hinj : Function.Injective fun m : ℕ => ((m : ℝ) + 1) / ((N : ℝ) + 1) := fun m m' hmm => by
    have h1 : ((m : ℝ) + 1) = (m' : ℝ) + 1 := by
      have := congrArg (fun z : ℝ => z * ((N : ℝ) + 1)) hmm
      simpa [div_mul_cancel₀ _ hN.ne'] using this
    exact_mod_cast add_right_cancel h1
  rw [hC, ncard_image_of_injective _ hinj, ← Finset.coe_Iio, ncard_coe_finset, Nat.card_Iio]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- **A curve system made of arcs is normal.**  Let `γ` be a curve system of a surface with an
ideal triangulation, each curve of which crosses the edges transversally and meets an
edge, and suppose that for every face `f` there are finitely many pairwise disjoint closed
subsets `c f a` of the triangle, each with at most one point on each side, which contain all
the points of the triangle that the face map sends into the curves.  Then the union of the
curves is in normal position, and its edge numbers are the numbers of its points on the sides of
the faces. -/
theorem isNormalCurve_of_arcs {n : ℕ} {γ : Fin n → ℝ → S} (hγ : IsCurveSystem γ)
    (ht : ∀ i, lam.IsEdgeTransverse (γ i)) (hm : ∀ i, ∃ s e, γ i s ∈ lam.edgeSet e)
    {ι : F → Type*} [∀ f, Finite (ι f)] {c : ∀ f, ι f → Set (Fin 3 → ℝ)}
    (hclosed : ∀ f a, IsClosed (c f a))
    (hdisj : ∀ f a a', a ≠ a' → Disjoint (c f a) (c f a'))
    (hside : ∀ f a (j : Fin 3) (y y' : Fin 3 → ℝ), y ∈ c f a → y' ∈ c f a → y (j + 2) = 0 →
      y' (j + 2) = 0 → y = y')
    (hcover : ∀ (f : F) (y : idealTriangle), lam.faceMap f y ∈ ⋃ i, range (γ i) →
      ∃ a, (y : Fin 3 → ℝ) ∈ c f a)
    {k : E → ℤ}
    (hk : ∀ f j, k (lam.side f j) = ((lam.sideParams (⋃ i, range (γ i)) f j).ncard : ℤ)) :
    lam.IsNormalCurve (⋃ i, range (γ i)) k := by
  refine ⟨n, γ, ⟨hγ, hm, ht, hasNoReturn_of_arcs hγ ht hclosed hdisj hside hcover⟩, rfl,
    fun e => ?_⟩
  obtain ⟨f, j, rfl⟩ := lam.side_surjective e
  rw [hk, ncard_sideParams]

end IdealTriangulation

end Surface
