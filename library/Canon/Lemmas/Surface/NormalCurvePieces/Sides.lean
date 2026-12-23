/-
Consecutive pieces of an edge-transverse curve lie on the two sides of their edge.
-/
import Canon.Lemmas.Surface.NormalCurve
import Canon.Lemmas.Skein.Cut.Segments
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation

/-!
# The two sides of a crossing

Let a curve of a triangulated surface cross an edge transversally at the time `τ`, and let the
pieces of the curve just before and just after `τ` be lifted to the triangles of two faces.
Then the two lifts arrive at and leave the crossing on two *different* sides of the triangles,
which lie on the crossed edge: otherwise the two lifts would end at the same point of the same
triangle, near which the open triangle is connected and misses the edge, so a local equation
of the edge would keep its sign along the curve, whereas it changes sign at a transversal
crossing.

## Main statement

* `Surface.IdealTriangulation.IsEdgeTransverse.side_eq_and_ne`
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}

/-- Near a point of a triangle, a continuous function on a neighbourhood of its image in the
surface which vanishes only on the edges takes no two values of opposite signs at points of the
open triangle: these points form a convex set. -/
private theorem not_neg_and_pos_of_forall_pos {f : F} {x : idealTriangle} {U : Set S}
    (hU : U ∈ 𝓝 (lam.faceMap f x)) {φ : S → ℝ} (hφ : ContinuousOn φ U)
    (h0 : ∀ s ∈ U, φ s = 0 → ∃ e, s ∈ lam.edgeSet e) :
    ∃ ε > 0, ∀ w₁ w₂ : idealTriangle, dist w₁ x < ε → dist w₂ x < ε →
      (∀ i, 0 < (w₁ : Fin 3 → ℝ) i) → (∀ i, 0 < (w₂ : Fin 3 → ℝ) i) →
      ¬ (φ (lam.faceMap f w₁) < 0 ∧ 0 < φ (lam.faceMap f w₂)) := by
  classical
  -- the characteristic map, extended to the plane of the triangle
  set Ψ : (Fin 3 → ℝ) → S :=
    fun w => if h : w ∈ idealTriangle then lam.faceMap f ⟨w, h⟩ else lam.faceMap f x with hΨ
  have hΨmem : ∀ w : idealTriangle, Ψ w = lam.faceMap f w := fun w => by
    rw [hΨ]
    simp only [dif_pos w.2]
  have hΨc : ContinuousOn Ψ idealTriangle := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : idealTriangle.domRestrict Ψ = lam.faceMap f := funext fun w => hΨmem w
    rw [h]
    exact lam.continuous_faceMap f
  have hx : Ψ x ∈ interior U := by
    rw [hΨmem]
    exact mem_interior_iff_mem_nhds.2 hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hΨc x x.2).preimage_mem_nhdsWithin (isOpen_interior.mem_nhds hx))
  refine ⟨ε, hε, fun w₁ w₂ hw₁ hw₂ hp₁ hp₂ hsign => ?_⟩
  -- the points of the open triangle near the point form a convex set
  set C : Set (Fin 3 → ℝ) :=
    (idealTriangle ∩ Metric.ball (x : Fin 3 → ℝ) ε) ∩ Set.univ.pi fun _ : Fin 3 => Ioi (0 : ℝ)
    with hC
  have hCconv : Convex ℝ C :=
    (convex_idealTriangle.inter (convex_ball _ _)).inter (convex_pi fun _ _ => convex_Ioi 0)
  have hCU : MapsTo Ψ C U := fun w hw => interior_subset (hball ⟨hw.1.2, hw.1.1⟩)
  have hcont : ContinuousOn (φ ∘ Ψ) C :=
    hφ.comp (hΨc.mono fun w hw => hw.1.1) hCU
  have hm₁ : (w₁ : Fin 3 → ℝ) ∈ C := ⟨⟨w₁.2, hw₁⟩, fun i _ => hp₁ i⟩
  have hm₂ : (w₂ : Fin 3 → ℝ) ∈ C := ⟨⟨w₂.2, hw₂⟩, fun i _ => hp₂ i⟩
  have hzero : (0 : ℝ) ∈ (φ ∘ Ψ) '' C := by
    refine hCconv.isPreconnected.intermediate_value hm₁ hm₂ hcont ⟨?_, ?_⟩
    · simp only [Function.comp_apply, hΨmem]
      exact hsign.1.le
    · simp only [Function.comp_apply, hΨmem]
      exact hsign.2.le
  obtain ⟨w, hw, hw0⟩ := hzero
  obtain ⟨e, he⟩ := h0 (Ψ w) (hCU hw) hw0
  have hw' : Ψ w = lam.faceMap f ⟨w, hw.1.1⟩ := hΨmem ⟨w, hw.1.1⟩
  rw [hw'] at he
  exact lam.faceMap_notMem_edgeSet_of_pos (x := ⟨w, hw.1.1⟩) (fun i => hw.2 i (mem_univ i)) e he

variable [ChartedSpace (EuclideanHalfSpace 2) S]

/-- **The two sides of a crossing.**  Let the curve `γ` cross the edges of an ideal
triangulation transversally, and let its pieces on `[u, τ]` and on `[τ, v]` be the images of
continuous paths `y` and `z` of the triangles of the faces `f` and `g`, which run in the open
triangles before and after `τ`.  If `y` arrives on the side `k` and `z` starts on the side `l`,
then these two sides lie on the same edge, and they are two different sides of the faces:
`(f, k) ≠ (g, l)`. -/
theorem IsEdgeTransverse.side_eq_and_ne {γ : ℝ → S} (ht : lam.IsEdgeTransverse γ)
    {u τ v : ℝ} (hu : u < τ) (hv : τ < v) {f g : F} {y z : ℝ → Fin 3 → ℝ} {k l : Fin 3}
    (hy : ContinuousOn y (Icc u τ))
    (hyl : ∀ s ∈ Icc u τ, ∃ h : y s ∈ idealTriangle, lam.faceMap f ⟨y s, h⟩ = γ s)
    (hypos : ∀ s ∈ Ioo u τ, ∀ i, 0 < y s i)
    (hz : ContinuousOn z (Icc τ v))
    (hzl : ∀ s ∈ Icc τ v, ∃ h : z s ∈ idealTriangle, lam.faceMap g ⟨z s, h⟩ = γ s)
    (hzpos : ∀ s ∈ Ioo τ v, ∀ i, 0 < z s i)
    (hk : y τ (k + 2) = 0) (hl : z τ (l + 2) = 0) :
    lam.side f k = lam.side g l ∧ (f, k) ≠ (g, l) := by
  obtain ⟨hyτ, hyγ⟩ := hyl τ (right_mem_Icc.2 hu.le)
  obtain ⟨hzτ, hzγ⟩ := hzl τ (left_mem_Icc.2 hv.le)
  rcases lam.faceMap_eq_faceMap_iff.1 (hyγ.trans hzγ.symm) with
    ⟨rfl, hxx⟩ | ⟨k', l', hne, hs, hk', hl', -⟩
  · -- the two lifts end at the same point of the same triangle: no sign change
    exfalso
    have hyz : y τ = z τ := congrArg Subtype.val hxx
    obtain ⟨U, hU, φ, hφ, hcU, d, hd, hder⟩ :=
      ht τ (lam.side f k) (hyγ ▸ lam.faceMap_mem_edgeSet (x := ⟨y τ, hyτ⟩) hk)
    have hφ0 : (φ ∘ γ) τ = 0 := by
      have h : γ τ ∈ lam.edgeSet (lam.side f k) ∩ U :=
        ⟨hyγ ▸ lam.faceMap_mem_edgeSet (x := ⟨y τ, hyτ⟩) hk, mem_of_mem_nhds hU⟩
      rw [hcU] at h
      exact h.2
    obtain ⟨ε, hε, hno⟩ := not_neg_and_pos_of_forall_pos (lam := lam) (f := f)
      (x := ⟨y τ, hyτ⟩) (hyγ.symm ▸ hU) hφ.continuousOn fun s hs hs0 => by
        have h : s ∈ lam.edgeSet (lam.side f k) ∩ U := by
          rw [hcU]
          exact ⟨hs, hs0⟩
        exact ⟨_, h.1⟩
    -- just before `τ` the lift `y` is near its end, in the open triangle
    have hbefore : ∀ᶠ s in 𝓝[<] τ, ∃ w : idealTriangle, dist w (⟨y τ, hyτ⟩ : idealTriangle) < ε ∧
        (∀ i, 0 < (w : Fin 3 → ℝ) i) ∧ lam.faceMap f w = γ s := by
      have h1 : ∀ᶠ s in 𝓝[<] τ, y s ∈ Metric.ball (y τ) ε := by
        rw [← nhdsWithin_Ioo_eq_nhdsLT hu]
        exact nhdsWithin_mono _ Ioo_subset_Icc_self
          ((hy τ (right_mem_Icc.2 hu.le)).eventually (Metric.ball_mem_nhds _ hε))
      filter_upwards [h1, Ioo_mem_nhdsLT hu] with s hs1 hs2
      obtain ⟨hys, hysγ⟩ := hyl s (Ioo_subset_Icc_self hs2)
      exact ⟨⟨y s, hys⟩, hs1, hypos s hs2, hysγ⟩
    -- just after `τ` the lift `z` is near the same point, in the open triangle
    have hafter : ∀ᶠ s in 𝓝[>] τ, ∃ w : idealTriangle, dist w (⟨y τ, hyτ⟩ : idealTriangle) < ε ∧
        (∀ i, 0 < (w : Fin 3 → ℝ) i) ∧ lam.faceMap f w = γ s := by
      have h1 : ∀ᶠ s in 𝓝[>] τ, z s ∈ Metric.ball (z τ) ε := by
        rw [← nhdsWithin_Ioo_eq_nhdsGT hv]
        exact nhdsWithin_mono _ Ioo_subset_Icc_self
          ((hz τ (left_mem_Icc.2 hv.le)).eventually (Metric.ball_mem_nhds _ hε))
      filter_upwards [h1, Ioo_mem_nhdsGT hv] with s hs1 hs2
      obtain ⟨hzs, hzsγ⟩ := hzl s (Ioo_subset_Icc_self hs2)
      refine ⟨⟨z s, hzs⟩, ?_, hzpos s hs2, hzsγ⟩
      rw [← hyz] at hs1
      exact hs1
    rcases Skein.eventually_pos_and_neg_or_of_hasDerivAt hder hd hφ0 with ⟨hp, hn⟩ | ⟨hn, hp⟩
    · obtain ⟨s₁, ⟨w₁, hw₁, hp₁, hγ₁⟩, hs₁⟩ := (hbefore.and hn).exists
      obtain ⟨s₂, ⟨w₂, hw₂, hp₂, hγ₂⟩, hs₂⟩ := (hafter.and hp).exists
      exact hno w₁ w₂ hw₁ hw₂ hp₁ hp₂ ⟨by rw [hγ₁]; exact hs₁, by rw [hγ₂]; exact hs₂⟩
    · obtain ⟨s₁, ⟨w₁, hw₁, hp₁, hγ₁⟩, hs₁⟩ := (hbefore.and hp).exists
      obtain ⟨s₂, ⟨w₂, hw₂, hp₂, hγ₂⟩, hs₂⟩ := (hafter.and hn).exists
      exact hno w₂ w₁ hw₂ hw₁ hp₂ hp₁ ⟨by rw [hγ₂]; exact hs₂, by rw [hγ₁]; exact hs₁⟩
  · -- the two ends are glued along two different sides
    obtain rfl : k = k' := side_unique hyτ hk hk'
    obtain rfl : l = l' := side_unique hzτ hl hl'
    exact ⟨hs, hne⟩

end IdealTriangulation

end Surface
