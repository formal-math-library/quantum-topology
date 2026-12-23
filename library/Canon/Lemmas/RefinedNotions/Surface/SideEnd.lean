/-
The ends of an arc and the corners of the triangles at its edge.
-/
import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents
import Canon.Lemmas.Surface.IdealRealization.ClosedFaces
import Canon.Skein.Muller.QuantumBracelet

/-!
# Arcs run along the sides of triangles

An arc which passes once through every point of an edge of an ideal triangulation runs along each
side on that edge, in one of the two directions.  So each of its two ends lies at a corner of the
triangle.

## Main results

* `RefinedNotions.RunsAlong`: a curve runs along a side of a face, in a given direction;
* `RefinedNotions.exists_runsAlong`: an arc runs along every side of its edge;
* `RefinedNotions.RunsAlong.opposite`, `RefinedNotions.RunsAlong.unique`: the direction is unique, and
  opposite on the two sides of an edge.
-/

open Set Filter Topology

namespace RefinedNotions

open Surface Skein.MullerSkein.IsQuantumBracelet

variable {S : Type*} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {F E : Type*}
  (T : IdealTriangulation U F E)

/-- The curve `g` on `(0, 1)` *runs along the side* `k` of the face `f`: from the vertex `k` to the
vertex `k + 1` for the value `false` of `b`, and from the vertex `k + 1` to the vertex `k` for the
value `true`. -/
def RunsAlong (f : F) (k : Fin 3) (b : Bool) (g : ℝ → S) : Prop :=
  ∃ τ : ℝ → ℝ, StrictMonoOn τ (Ioo 0 1) ∧ SurjOn τ (Ioo 0 1) (Ioo 0 1) ∧
    ∀ s ∈ Ioo (0 : ℝ) 1, ∃ y : U, (y : S) = g s ∧
      T.IsSidePoint f k (if b then 1 - τ s else τ s) y

variable {T}

/-- **An arc runs along every side of its edge,** in one of the two directions. -/
theorem exists_runsAlong {f : F} {k : Fin 3} {γ : ℝ → S} (hc : ContinuousOn γ (Ioo 0 1))
    (hinj : InjOn γ (Ioo 0 1)) (he : γ '' Ioo 0 1 = Subtype.val '' T.edgeSet (T.side f k)) :
    ∃ b₀, ∀ b, RunsAlong T f k (xor b₀ b) (endGerm γ b) := by
  have h1 : ∀ s : ℝ, ∃ t : ℝ, s ∈ Ioo (0 : ℝ) 1 →
      ∃ y : U, (y : S) = γ s ∧ T.IsSidePoint f k t y := by
    intro s
    by_cases hs : s ∈ Ioo (0 : ℝ) 1
    · obtain ⟨y, hy, e⟩ := he.subset (mem_image_of_mem γ hs)
      rw [T.edgeSet_side] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨_, fun _ => ⟨_, e, x, hx, rfl, rfl⟩⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose τ hτ using h1
  have hmaps : MapsTo τ (Ioo 0 1) (Ioo 0 1) := fun s hs => by
    obtain ⟨y, -, hy⟩ := hτ s hs
    exact hy.pos_lt_one
  have hτi : InjOn τ (Ioo 0 1) := fun s hs s' hs' e => by
    obtain ⟨y, h1, hy⟩ := hτ s hs
    obtain ⟨y', h2, hy'⟩ := hτ s' hs'
    exact hinj hs hs' (by rw [← h1, ← h2, hy.eq (e ▸ hy')])
  have hτs : SurjOn τ (Ioo 0 1) (Ioo 0 1) := fun t ht => by
    have hy := T.isSidePoint_faceMap_sideAt f k ht.1 ht.2
    obtain ⟨s, hs, e⟩ := he.superset (mem_image_of_mem Subtype.val
      (T.mem_edgeSet_iff_isSidePoint.2 ⟨f, k, t, rfl, hy⟩))
    obtain ⟨y', h2, hy'⟩ := hτ s hs
    exact ⟨s, hs, hy'.param_eq (Subtype.ext (h2.trans e) ▸ hy)⟩
  have hτc : ContinuousOn τ (Ioo 0 1) := by
    refine continuousOn_iff_isClosed.2 fun C hC => ?_
    have hcoord (i : Fin 3) : Continuous fun x : idealTriangle => (x : Fin 3 → ℝ) i :=
      (continuous_apply i).comp continuous_subtype_val
    have hK : IsClosed {x : idealTriangle |
        (x : Fin 3 → ℝ) (k + 2) = 0 ∧ (x : Fin 3 → ℝ) (k + 1) ∈ C} :=
      (isClosed_eq (hcoord _) continuous_const).inter (hC.preimage (hcoord _))
    obtain ⟨D, hD, hDK⟩ := isClosed_induced_iff.1 (T.isClosedMap_faceMap f _ hK)
    obtain ⟨u, hu, e⟩ := continuousOn_iff_isClosed.1 hc D hD
    refine ⟨u, hu, e ▸ ?_⟩
    ext s
    refine and_congr_left fun hs => ?_
    obtain ⟨y, h1, hy⟩ := hτ s hs
    have h2 : γ s ∈ D ↔ y ∈ Subtype.val ⁻¹' D := by rw [← h1]; rfl
    rw [mem_preimage, mem_preimage, h2, hDK]
    constructor
    · intro h
      obtain ⟨x, hx, hx1, rfl⟩ := hy
      exact ⟨x, ⟨hx, hx1 ▸ h⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hx1⟩, rfl⟩
      rwa [hy.param_eq ⟨x, hx, rfl, rfl⟩]
  have e1 : ∀ s ∈ Ioo (0 : ℝ) 1, 1 - s ∈ Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rcases hτc.strictMonoOn_of_injOn_Ioo zero_lt_one hτi with hm | hm
  · refine ⟨false, fun b => ?_⟩
    cases b
    · exact ⟨τ, hm, hτs, hτ⟩
    · refine ⟨fun s => 1 - τ (1 - s), fun s hs s' hs' h => ?_, fun t ht => ?_, fun s hs => ?_⟩
      · exact sub_lt_sub_left (hm (e1 _ hs') (e1 _ hs) (by linarith)) 1
      · obtain ⟨s, hs, h⟩ := hτs (e1 t ht)
        exact ⟨1 - s, e1 s hs, by simp [h]⟩
      · simpa [endGerm] using hτ (1 - s) (e1 s hs)
  · refine ⟨true, fun b => ?_⟩
    cases b
    · refine ⟨fun s => 1 - τ s, fun s hs s' hs' h => sub_lt_sub_left (hm hs hs' h) 1,
        fun t ht => ?_, fun s hs => by simpa [endGerm] using hτ s hs⟩
      obtain ⟨s, hs, h⟩ := hτs (e1 t ht)
      exact ⟨s, hs, by simp [h]⟩
    · refine ⟨fun s => τ (1 - s), fun s hs s' hs' h => hm (e1 _ hs') (e1 _ hs) (by linarith),
        fun t ht => ?_, fun s hs => by simpa [endGerm] using hτ (1 - s) (e1 s hs)⟩
      obtain ⟨s, hs, h⟩ := hτs ht
      exact ⟨1 - s, e1 s hs, by simp [h]⟩

/-- Along the other side of the same edge an arc runs in the opposite direction. -/
theorem RunsAlong.opposite {f f' : F} {k l : Fin 3} {b : Bool} {g : ℝ → S}
    (h : RunsAlong T f k b g) (hne : (f, k) ≠ (f', l)) (hs : T.side f k = T.side f' l) :
    RunsAlong T f' l (!b) g := by
  obtain ⟨τ, hm, hτ, h⟩ := h
  refine ⟨τ, hm, hτ, fun s hs' => ?_⟩
  obtain ⟨y, hy, h1⟩ := h s hs'
  refine ⟨y, hy, ?_⟩
  have h2 := h1.opposite hne hs
  cases b <;> simpa using h2

/-- The direction in which an arc runs along a side is unique. -/
theorem RunsAlong.unique {f : F} {k : Fin 3} {b b' : Bool} {g : ℝ → S}
    (h : RunsAlong T f k b g) (h' : RunsAlong T f k b' g) : b = b' := by
  by_contra hne
  obtain ⟨τ, hm, -, h⟩ := h
  obtain ⟨τ', hm', -, h'⟩ := h'
  have key : ∀ s ∈ Ioo (0 : ℝ) 1, τ s + τ' s = 1 := fun s hs => by
    obtain ⟨y, hy, h1⟩ := h s hs
    obtain ⟨y', hy', h2⟩ := h' s hs
    obtain rfl : y = y' := Subtype.ext (hy.trans hy'.symm)
    have h3 := h1.param_eq h2
    cases b <;> cases b' <;> simp at hne h3 <;> linarith
  have h1 : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have := hm h1 h2 (by norm_num)
  have := hm' h1 h2 (by norm_num)
  linarith [key _ h1, key _ h2]

/-- Near its start an arc lies near the corner of the triangle at which it starts. -/
theorem RunsAlong.eventually_exists {f : F} {k : Fin 3} {b : Bool} {g : ℝ → S}
    (h : RunsAlong T f k b g) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ x : idealTriangle, (x : Fin 3 → ℝ) (k + 2) = 0 ∧
      1 - η < (x : Fin 3 → ℝ) (if b then k + 1 else k) ∧ (T.faceMap f x : S) = g s := by
  obtain ⟨τ, hm, hτ, h⟩ := h
  obtain ⟨s₀, hs₀, e⟩ := hτ (show min η (1 / 2) ∈ Ioo (0 : ℝ) 1 from
    ⟨lt_min hη (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩)
  filter_upwards [Ioo_mem_nhdsGT hs₀.1] with s hs
  have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hs₀.2⟩
  have h1 : τ s < η := (hm hs1 hs₀ hs.2).trans_le (e ▸ min_le_left _ _)
  obtain ⟨_, hy, x, hx, hx1, rfl⟩ := h s hs1
  refine ⟨x, hx, ?_, hy⟩
  have hsum := idealTriangle_sum x.2 k
  cases b <;> simp at hx1 ⊢ <;> linarith

/-- Near the corner at which an arc starts, the points of the side are points of the arc near its
start. -/
theorem RunsAlong.exists_eq {f : F} {k : Fin 3} {b : Bool} {g : ℝ → S}
    (h : RunsAlong T f k b g) {w : ℝ} (hw : 0 < w) :
    ∃ η > 0, ∀ x : idealTriangle, (x : Fin 3 → ℝ) (k + 2) = 0 →
      1 - η < (x : Fin 3 → ℝ) (if b then k + 1 else k) →
        ∃ s ∈ Ioo 0 w, (T.faceMap f x : S) = g s := by
  obtain ⟨τ, hm, hτ, h⟩ := h
  have hs₀ : min (w / 2) (1 / 2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by linarith) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hpos : 0 < τ (min (w / 2) (1 / 2)) := by
    obtain ⟨y, -, hy⟩ := h _ hs₀
    have := hy.pos_lt_one
    cases b <;> simp at this <;> linarith [this.1, this.2]
  refine ⟨_, hpos, fun x hx hx1 => ?_⟩
  have hsum := idealTriangle_sum x.2 k
  have hx2 := idealTriangle_pos_of_side x.2 hx
  have hx3 := idealTriangle_lt_one x.2 (k + 1)
  obtain ⟨s, hs, e⟩ := hτ (show (if b then (x : Fin 3 → ℝ) k else (x : Fin 3 → ℝ) (k + 1)) ∈
    Ioo (0 : ℝ) 1 by
      cases b
      · exact ⟨hx2.2, hx3⟩
      · exact ⟨hx2.1, idealTriangle_lt_one x.2 k⟩)
  have hlt : s < min (w / 2) (1 / 2) := (hm.lt_iff_lt hs hs₀).1 <| by
    rw [e]
    cases b <;> simp at hx1 ⊢ <;> linarith
  refine ⟨s, ⟨hs.1, hlt.trans_le ((min_le_left _ _).trans (by linarith))⟩, ?_⟩
  obtain ⟨y, hy, h1⟩ := h s hs
  rw [← hy, h1.eq ⟨x, hx, ?_, rfl⟩]
  rw [e]
  cases b
  · rfl
  · show (x : Fin 3 → ℝ) (k + 1) = 1 - (x : Fin 3 → ℝ) k
    linarith

end RefinedNotions
