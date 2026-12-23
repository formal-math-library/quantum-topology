/-
Topology of the bands of a boundary tangle, and what the clauses of a skein triple force on the
standard pictures.
-/
import Canon.Skein.BoundaryTangle
import Canon.Skein.Relative
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.Pictures

/-!
# Bands of boundary tangles and strips of standard pictures

The set of points of the bands of a boundary tangle is compact.  When a strip of a standard
picture is, through a coordinate ball, a piece of a band of a system of bands, its points lie on
the system; so if the system meets the ball in the image of a picture `P`, the points of the
strip are points of `P`.

The statements are written for arbitrary pictures and arbitrary strips, with the ribbons of the
standard crossing written out as maps, so that they can be used beneath the files naming the
standard pictures.

A band does not stop at the end of such a strip: the image of the end point of the strip is a
limit of points of the bands outside the ball.  So a closed set which coincides with the system
outside the ball, for instance a smoothing of a crossing, contains the image of the end point.

## Main results

* `Skein.IsBandSystem.isCompact`, `Skein.StatedTangle.isCompact`, `Skein.StatedTangle.isClosed`.
* `Skein.mem_picture_of_crossStrip`: a strip which is a piece of a band lies on the picture.
* `Skein.top_mem_picture_of_crossStrip`, `Skein.bottom_mem_picture_of_crossStrip`: the top of the
  hill of the upper ribbon and the bottom of the dip of the lower ribbon.
* `Skein.endPoint_mem_closure`, `Skein.endPoint_mem_of_diff_eq`: the end of a strip is a limit of
  points of the bands outside the ball.
* `Skein.end_mem_picture_of_crossStrip`: the end point `(3, 0, 0)` of the upper ribbon of the
  standard crossing lies on the picture of every closed set which coincides with the bands
  outside the ball.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-! ### Compactness -/

section Compact

variable {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n m : ℕ} {c : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M}

/-- The maps of the bands with ends are continuous on the rectangle. -/
theorem IsBandSystem.continuousOn_arc (h : IsBandSystem J c a) (j : Fin m) :
    ContinuousOn (a j) bandRect :=
  (h.2.1 j).continuousOn

/-- The set of points of a system of bands is compact. -/
theorem IsBandSystem.isCompact (h : IsBandSystem J c a) : IsCompact (bandSystemSet c a) := by
  refine IsCompact.union ?_ ?_
  · rw [bandSet_eq_iUnion]
    exact isCompact_iUnion fun i => h.1.isCompact_band i
  · exact isCompact_iUnion fun j => (show IsCompact bandRect from
      isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (h.continuousOn_arc j)

end Compact

section TangleB

variable {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

/-- The set of points of the bands of a stated boundary tangle is compact. -/
theorem StatedTangle.isCompact (T : StatedTangle I X L) : IsCompact T.1.1 := by
  obtain ⟨n, m, c, a, σ, h, hB, -⟩ := T.2
  rw [hB]
  exact h.1.isCompact

/-- In the thickening of a Hausdorff surface, the set of points of the bands of a stated boundary
tangle is closed. -/
theorem StatedTangle.isClosed [T2Space S] (T : StatedTangle I X L) : IsClosed T.1.1 :=
  T.isCompact.isClosed

end TangleB

/-! ### Strips of a standard picture -/

section Strip

variable {M : Type*} {n m : ℕ} {c : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M}
  {φ : EuclideanSpace ℝ (Fin 3) → M} {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The points of a strip of a standard picture which is a piece of a closed band lie on the
bands. -/
theorem IsCrossStrip.apply_mem (h : IsCrossStrip c φ σ) {t s : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3)
    (hs : s ∈ Icc (-1 : ℝ) 1) : φ (σ (t, s)) ∈ bandSet c := by
  obtain ⟨i, t₀, v, e, -, he, h⟩ := h
  refine ⟨i, t₀ + v * t, e * s, ?_, h t ht s hs⟩
  rw [abs_mul, he, one_mul]
  exact abs_le.2 hs

/-- The points of a strip of a standard picture which is a piece of a band with ends lie on the
bands with ends. -/
theorem IsArcCrossStrip.apply_mem (h : IsArcCrossStrip a φ σ) {t s : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3)
    (hs : s ∈ Icc (-1 : ℝ) 1) : φ (σ (t, s)) ∈ arcBandSet a := by
  obtain ⟨j, t₀, v, e, -, he, h⟩ := h
  obtain ⟨h0, h1, h2⟩ := h t ht s hs
  refine mem_iUnion.2 ⟨j, (t₀ + v * t, e * s), ⟨⟨h0, h1⟩, ?_⟩, h2⟩
  have : |e * s| ≤ 1 := by
    rw [abs_mul, he, one_mul]
    exact abs_le.2 hs
  exact abs_le.1 this

/-- The points of a strip of a standard picture which is a piece of a band of a system of bands
lie on the bands of the system. -/
theorem apply_mem_bandSystemSet_of_crossStrip (h : IsCrossStrip c φ σ ∨ IsArcCrossStrip a φ σ)
    {t s : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    φ (σ (t, s)) ∈ bandSystemSet c a :=
  h.elim (fun h => Or.inl (h.apply_mem ht hs)) fun h => Or.inr (h.apply_mem ht hs)

/-- **The strip lies on the picture.**  Let the set `B` of points of a system of bands meet a
coordinate ball in the image of a picture `P`, and let the strip `σ` be, through the ball, a
piece of one of the bands.  Then every point of the strip which lies in the standard ball is a
point of the picture. -/
theorem mem_picture_of_crossStrip (h : IsCrossStrip c φ σ ∨ IsArcCrossStrip a φ σ) {B : Set M}
    (hB : B = bandSystemSet c a) (hφ : InjOn φ standardBall)
    {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : B ∩ φ '' standardBall = φ '' (P ∩ standardBall)) {t s : ℝ}
    (ht : t ∈ Icc (-3 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 1) (hσ : σ (t, s) ∈ standardBall) :
    σ (t, s) ∈ P := by
  have h1 : φ (σ (t, s)) ∈ B ∩ φ '' standardBall :=
    ⟨hB ▸ apply_mem_bandSystemSet_of_crossStrip h ht hs, mem_image_of_mem φ hσ⟩
  rw [hP] at h1
  obtain ⟨q, hq, hqe⟩ := h1
  rw [← hφ hq.2 hσ hqe]
  exact hq.1

/-- If the upper ribbon of the standard crossing is, through a coordinate ball, a piece of a band
of a system of bands which meets the ball in the image of a picture `P`, then the point `(0, 0, 1)`
at the top of the hill is a point of `P`. -/
theorem top_mem_picture_of_crossStrip
    (h : IsCrossStrip c φ (fun p : ℝ × ℝ =>
        (!₂[p.1, 0, hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))) ∨
      IsArcCrossStrip a φ (fun p : ℝ × ℝ =>
        (!₂[p.1, 0, hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))))
    {B : Set M} (hB : B = bandSystemSet c a) (hφ : InjOn φ standardBall)
    {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : B ∩ φ '' standardBall = φ '' (P ∩ standardBall)) :
    (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∈ P := by
  have hb : (!₂[(0 : ℝ), 0, hill 0 + 0 / 4] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := by
    rw [hill_zero]
    intro k
    fin_cases k <;> norm_num
  have := mem_picture_of_crossStrip h hB hφ hP (t := 0) (s := 0) (by norm_num) (by norm_num) hb
  simpa [hill_zero] using this

/-- If the lower ribbon of the standard crossing is, through a coordinate ball, a piece of a band
of a system of bands which meets the ball in the image of a picture `P`, then the point
`(0, 0, -1)` at the bottom of the dip is a point of `P`. -/
theorem bottom_mem_picture_of_crossStrip
    (h : IsCrossStrip c φ (fun p : ℝ × ℝ =>
        (!₂[0, p.1, -hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))) ∨
      IsArcCrossStrip a φ (fun p : ℝ × ℝ =>
        (!₂[0, p.1, -hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))))
    {B : Set M} (hB : B = bandSystemSet c a) (hφ : InjOn φ standardBall)
    {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : B ∩ φ '' standardBall = φ '' (P ∩ standardBall)) :
    (!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)) ∈ P := by
  have hb : (!₂[(0 : ℝ), 0, -hill 0 + 0 / 4] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := by
    rw [hill_zero]
    intro k
    fin_cases k <;> norm_num
  have := mem_picture_of_crossStrip h hB hφ hP (t := 0) (s := 0) (by norm_num) (by norm_num) hb
  simpa [hill_zero] using this

end Strip

/-! ### The end of a strip -/

section EndPoint

variable {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n m : ℕ} {c : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M}
  {φ : EuclideanSpace ℝ (Fin 3) → M} {σ σ₁ σ₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The image of a lengthwise piece of a strip of a standard picture which is a piece of a band of
a system of bands is compact. -/
theorem isCompact_image_of_crossStrip (hca : IsBandSystem J c a)
    (h : IsCrossStrip c φ σ ∨ IsArcCrossStrip a φ σ) {u w : ℝ} (hu : -3 ≤ u) (hw : w ≤ 3) :
    IsCompact ((fun p => φ (σ p)) '' (Icc u w ×ˢ Icc (-1 : ℝ) 1)) := by
  have hK : IsCompact (Icc u w ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hsub : ∀ p ∈ Icc u w ×ˢ Icc (-1 : ℝ) 1, p.1 ∈ Icc (-3 : ℝ) 3 ∧ p.2 ∈ Icc (-1 : ℝ) 1 :=
    fun p hp => ⟨⟨hu.trans hp.1.1, hp.1.2.trans hw⟩, hp.2⟩
  rcases h with ⟨i, t₀, v, e, -, -, h⟩ | ⟨j, t₀, v, e, -, he, h⟩
  · have heq : (fun p => φ (σ p)) '' (Icc u w ×ˢ Icc (-1 : ℝ) 1) =
        (fun p : ℝ × ℝ => c i (t₀ + v * p.1, e * p.2)) '' (Icc u w ×ˢ Icc (-1 : ℝ) 1) :=
      image_congr fun p hp => (h p.1 (hsub p hp).1 p.2 (hsub p hp).2).symm
    rw [heq]
    exact hK.image ((hca.1.continuous i).comp (by fun_prop))
  · have heq : (fun p => φ (σ p)) '' (Icc u w ×ˢ Icc (-1 : ℝ) 1) =
        (fun p : ℝ × ℝ => a j (t₀ + v * p.1, e * p.2)) '' (Icc u w ×ˢ Icc (-1 : ℝ) 1) :=
      image_congr fun p hp => (h p.1 (hsub p hp).1 p.2 (hsub p hp).2).2.2.symm
    rw [heq]
    refine hK.image_of_continuousOn ((hca.continuousOn_arc j).comp (by fun_prop) ?_)
    intro p hp
    obtain ⟨h0, h1, -⟩ := h p.1 (hsub p hp).1 p.2 (hsub p hp).2
    have : |e * p.2| ≤ 1 := by
      rw [abs_mul, he, one_mul]
      exact abs_le.2 (hsub p hp).2
    exact ⟨⟨h0, h1⟩, abs_le.1 this⟩

variable [T2Space M]

/-- The common part of the proof of `Skein.endPoint_mem_closure`: a curve on the bands which
tends to the end point of the strip and eventually avoids the points of the strip near its end
eventually leaves the coordinate ball. -/
theorem endPoint_mem_closure_of_tendsto (hca : IsBandSystem J c a) (hφ : InjOn φ standardBall)
    (h₁ : IsCrossStrip c φ σ₁ ∨ IsArcCrossStrip a φ σ₁)
    (h₂ : IsCrossStrip c φ σ₂ ∨ IsArcCrossStrip a φ σ₂)
    (hσ₁ : InjOn σ₁ (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))
    (hb₁ : MapsTo σ₁ (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) standardBall)
    (hb₂ : MapsTo σ₂ (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) standardBall)
    (hne : σ₁ (3, 0) ∉ σ₂ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))
    (hP : bandSystemSet c a ∩ φ '' standardBall ⊆
      φ '' (σ₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪ σ₂ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))
    {p : ℝ → M} (hp : Tendsto p (𝓝[>] 0) (𝓝 (φ (σ₁ (3, 0)))))
    (hpB : ∀ᶠ δ in 𝓝[>] 0, p δ ∈ bandSystemSet c a) {η : ℝ} (hη : 0 < η)
    (hnear : ∀ᶠ δ in 𝓝[>] 0, ∀ q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, 3 - η < q.1 →
      p δ ≠ φ (σ₁ q)) :
    φ (σ₁ (3, 0)) ∈ closure (bandSystemSet c a \ φ '' standardBall) := by
  have h3 : ((3 : ℝ), (0 : ℝ)) ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 := by
    constructor <;> constructor <;> norm_num
  -- the image of the second strip is closed and misses the end point
  have hK₂ : IsClosed ((fun q => φ (σ₂ q)) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) :=
    (isCompact_image_of_crossStrip hca h₂ le_rfl le_rfl).isClosed
  have hx₂ : φ (σ₁ (3, 0)) ∉ (fun q => φ (σ₂ q)) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
    rintro ⟨q, hq, hqe⟩
    exact hne ⟨q, hq, hφ (hb₂ hq) (hb₁ h3) hqe⟩
  -- the image of the first strip without its end is closed and misses the end point
  have hK₁ : IsClosed ((fun q => φ (σ₁ q)) '' (Icc (-3 : ℝ) (3 - η) ×ˢ Icc (-1 : ℝ) 1)) :=
    (isCompact_image_of_crossStrip hca h₁ le_rfl (by linarith)).isClosed
  have hx₁ : φ (σ₁ (3, 0)) ∉ (fun q => φ (σ₁ q)) '' (Icc (-3 : ℝ) (3 - η) ×ˢ Icc (-1 : ℝ) 1) := by
    rintro ⟨q, hq, hqe⟩
    have hq' : q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨hq.1.1, by linarith [hq.1.2]⟩, hq.2⟩
    have := hσ₁ hq' h3 (hφ (hb₁ hq') (hb₁ h3) hqe)
    have h4 : q.1 = 3 := congrArg Prod.fst this
    linarith [hq.1.2]
  refine mem_closure_of_tendsto hp ?_
  filter_upwards [hpB, hnear, hp.eventually (hK₂.isOpen_compl.mem_nhds hx₂),
    hp.eventually (hK₁.isOpen_compl.mem_nhds hx₁)] with δ hδB hδn hδ₂ hδ₁
  refine ⟨hδB, fun hball => ?_⟩
  obtain ⟨x, (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩), hx⟩ := hP ⟨hδB, hball⟩
  · by_cases hq1 : q.1 ≤ 3 - η
    · exact hδ₁ ⟨q, ⟨⟨hq.1.1, hq1⟩, hq.2⟩, hx⟩
    · exact hδn q hq (not_le.1 hq1) hx.symm
  · exact hδ₂ ⟨q, hq, hx⟩

/-- **The end of a strip is a limit of points of the bands outside the ball.**  Let `c`, `a` be a
system of bands, `φ` a map injective on the standard ball whose value at the end point
`σ₁ (3, 0)` of the strip `σ₁` is an interior point, and let the strips `σ₁` and `σ₂` of a
picture be, through `φ`, lengthwise pieces of bands of the system.  If the system meets the
image of the ball only in the images of the two strips, then the band of which `σ₁` is a piece
goes on beyond the end of the strip outside the ball: the image of the end point `σ₁ (3, 0)` is
in the closure of the part of the bands outside the image of the ball. -/
theorem endPoint_mem_closure (hca : IsBandSystem J c a) (hφ : InjOn φ standardBall)
    (hint : J.IsInteriorPoint (φ (σ₁ (3, 0))))
    (h₁ : IsCrossStrip c φ σ₁ ∨ IsArcCrossStrip a φ σ₁)
    (h₂ : IsCrossStrip c φ σ₂ ∨ IsArcCrossStrip a φ σ₂)
    (hσ₁ : InjOn σ₁ (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))
    (hb₁ : MapsTo σ₁ (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) standardBall)
    (hb₂ : MapsTo σ₂ (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) standardBall)
    (hne : σ₁ (3, 0) ∉ σ₂ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))
    (hP : bandSystemSet c a ∩ φ '' standardBall ⊆
      φ '' (σ₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪ σ₂ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))) :
    φ (σ₁ (3, 0)) ∈ closure (bandSystemSet c a \ φ '' standardBall) := by
  have h3 : (3 : ℝ) ∈ Icc (-3 : ℝ) 3 := by constructor <;> norm_num
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  rcases h₁ with ⟨i, t₀, v, e, hv, he, h⟩ | ⟨j, t₀, v, e, hv, he, h⟩
  · -- a piece of a closed band: go on along the band
    have h₁' : IsCrossStrip c φ σ₁ ∨ IsArcCrossStrip a φ σ₁ := Or.inl ⟨i, t₀, v, e, hv, he, h⟩
    have hval : c i (t₀ + v * 3, 0) = φ (σ₁ (3, 0)) := by
      have := h 3 h3 0 h0
      rwa [mul_zero] at this
    have hv' : 0 < |v| := abs_pos.2 hv
    refine endPoint_mem_closure_of_tendsto hca hφ h₁' h₂ hσ₁ hb₁ hb₂ hne hP
      (p := fun δ => c i (t₀ + v * (3 + δ), 0)) ?_ ?_ (η := 1 / (2 * |v|)) (by positivity) ?_
    · rw [← hval]
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have hc : Continuous fun δ : ℝ => c i (t₀ + v * (3 + δ), 0) :=
        (hca.1.continuous i).comp (by fun_prop)
      have := hc.tendsto 0
      simpa using this
    · exact Eventually.of_forall fun δ => Or.inl ⟨i, _, 0, by simp, rfl⟩
    · have hmem : Ioo (0 : ℝ) (1 / (2 * |v|)) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by positivity)
      filter_upwards [hmem] with δ hδ q hq hqη heq
      rw [← h q.1 hq.1 q.2 hq.2] at heq
      obtain ⟨-, -, k, hk⟩ := hca.1.2.2.2.1 i i _ _ _ _ (by simp)
        (by rw [abs_mul, he, one_mul]; exact abs_le.2 hq.2) heq
      have hk' : (k : ℝ) = v * (q.1 - 3 - δ) := by linarith
      have hhalf : 1 / (2 * |v|) + 1 / (2 * |v|) = 1 / |v| := by
        field_simp
        ring
      have hlt : |(k : ℝ)| < 1 := by
        rw [hk', abs_mul]
        have h5 : |q.1 - 3 - δ| < 1 / |v| := by
          rw [abs_lt]
          constructor
          · linarith [hδ.2]
          · have : 0 < 1 / |v| := by positivity
            linarith [hq.1.2, hδ.1]
        calc |v| * |q.1 - 3 - δ| < |v| * (1 / |v|) := mul_lt_mul_of_pos_left h5 hv'
          _ = 1 := by field_simp
      have hk0 : k = 0 := by
        have : |k| < 1 := by exact_mod_cast hlt
        exact Int.abs_lt_one_iff.1 this
      rw [hk0, Int.cast_zero] at hk'
      rcases mul_eq_zero.1 hk'.symm with h6 | h6
      · exact hv h6
      · linarith [hq.1.2, hδ.1]
  · -- a piece of a band with ends: the end of the strip is not an end of the band
    have h₁' : IsCrossStrip c φ σ₁ ∨ IsArcCrossStrip a φ σ₁ := Or.inr ⟨j, t₀, v, e, hv, he, h⟩
    obtain ⟨hu0, hu1, hval⟩ := h 3 h3 0 h0
    rw [mul_zero] at hval
    have hrect : (t₀ + v * 3, (0 : ℝ)) ∈ bandRect := ⟨⟨hu0, hu1⟩, by norm_num, by norm_num⟩
    have hnb : ¬(t₀ + v * 3 = 0 ∨ t₀ + v * 3 = 1) := by
      intro hb
      have hbd : a j (t₀ + v * 3, 0) ∈ J.boundary M := (hca.2.2.2.2.1 j _ hrect).2 hb
      rw [hval] at hbd
      exact (J.isInteriorPoint_iff_not_isBoundaryPoint _).1 hint hbd
    have hu0' : 0 < t₀ + v * 3 := lt_of_le_of_ne hu0 fun h => hnb (Or.inl h.symm)
    have hu1' : t₀ + v * 3 < 1 := lt_of_le_of_ne hu1 fun h => hnb (Or.inr h)
    have hv' : 0 < |v| := abs_pos.2 hv
    have hmin : 0 < min (t₀ + v * 3) (1 - (t₀ + v * 3)) := lt_min hu0' (by linarith)
    have hmem : Ioo (0 : ℝ) (min (t₀ + v * 3) (1 - (t₀ + v * 3)) / |v|) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (div_pos hmin hv')
    have hin : ∀ δ ∈ Ioo (0 : ℝ) (min (t₀ + v * 3) (1 - (t₀ + v * 3)) / |v|),
        (t₀ + v * (3 + δ), (0 : ℝ)) ∈ bandRect := by
      intro δ hδ
      have h7 : |v * δ| < min (t₀ + v * 3) (1 - (t₀ + v * 3)) := by
        rw [abs_mul, abs_of_pos hδ.1]
        calc |v| * δ < |v| * (min (t₀ + v * 3) (1 - (t₀ + v * 3)) / |v|) :=
              mul_lt_mul_of_pos_left hδ.2 hv'
          _ = min (t₀ + v * 3) (1 - (t₀ + v * 3)) := by field_simp
      have h8 := abs_lt.1 h7
      have h9 := lt_min_iff.1 h8.2
      have h10 := min_le_left (t₀ + v * 3) (1 - (t₀ + v * 3))
      refine ⟨⟨by linarith [h8.1], by linarith [h9.2]⟩, by norm_num, by norm_num⟩
    refine endPoint_mem_closure_of_tendsto hca hφ h₁' h₂ hσ₁ hb₁ hb₂ hne hP
      (p := fun δ => a j (t₀ + v * (3 + δ), 0)) ?_ ?_ (η := 1) one_pos ?_
    · rw [← hval]
      have hcw : ContinuousWithinAt (a j) bandRect (t₀ + v * 3, 0) :=
        hca.continuousOn_arc j _ hrect
      refine hcw.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
        have hc : Continuous fun δ : ℝ => (t₀ + v * (3 + δ), (0 : ℝ)) := by fun_prop
        have := hc.tendsto 0
        simpa using this
      · filter_upwards [hmem] with δ hδ using hin δ hδ
    · filter_upwards [hmem] with δ hδ
      exact Or.inr (mem_iUnion.2 ⟨j, _, hin δ hδ, rfl⟩)
    · filter_upwards [hmem] with δ hδ q hq _ heq
      obtain ⟨hq0, hq1, hqe⟩ := h q.1 hq.1 q.2 hq.2
      rw [← hqe] at heq
      have hq' : (t₀ + v * q.1, e * q.2) ∈ bandRect :=
        ⟨⟨hq0, hq1⟩, abs_le.1 (by rw [abs_mul, he, one_mul]; exact abs_le.2 hq.2)⟩
      have h11 : t₀ + v * (3 + δ) = t₀ + v * q.1 :=
        congrArg Prod.fst (hca.2.2.2.1 j j _ (hin δ hδ) _ hq' heq).2
      have h12 : v * (3 + δ - q.1) = 0 := by linarith
      rcases mul_eq_zero.1 h12 with h6 | h6
      · exact hv h6
      · linarith [hq.1.2, hδ.1]

/-- A closed set which coincides outside the ball with a system of bands as in
`Skein.endPoint_mem_closure` contains the image of the end point of the strip. -/
theorem endPoint_mem_of_diff_eq (hca : IsBandSystem J c a) (hφ : InjOn φ standardBall)
    (hint : J.IsInteriorPoint (φ (σ₁ (3, 0))))
    (h₁ : IsCrossStrip c φ σ₁ ∨ IsArcCrossStrip a φ σ₁)
    (h₂ : IsCrossStrip c φ σ₂ ∨ IsArcCrossStrip a φ σ₂)
    (hσ₁ : InjOn σ₁ (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))
    (hb₁ : MapsTo σ₁ (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) standardBall)
    (hb₂ : MapsTo σ₂ (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) standardBall)
    (hne : σ₁ (3, 0) ∉ σ₂ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))
    (hP : bandSystemSet c a ∩ φ '' standardBall ⊆
      φ '' (σ₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪ σ₂ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))
    {B₀ : Set M} (hB₀ : IsClosed B₀)
    (hdiff : bandSystemSet c a \ φ '' standardBall = B₀ \ φ '' standardBall) :
    φ (σ₁ (3, 0)) ∈ B₀ :=
  (closure_minimal (hdiff ▸ sdiff_subset) hB₀)
    (endPoint_mem_closure hca hφ hint h₁ h₂ hσ₁ hb₁ hb₂ hne hP)

end EndPoint

/-! ### The standard crossing of two vertical ribbons -/

section Crossing

/-- The point `(x, y, z)` of `ℝ³` has coordinates `x`, `y`, `z`. -/
theorem vec3_mem_standardBall {x y z : ℝ} (hx : |x| ≤ 3) (hy : |y| ≤ 3) (hz : |z| ≤ 3) :
    (!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := by
  intro k
  fin_cases k <;> simpa

/-- Inside the standard ball, the standard crossing of two vertical ribbons consists of the two
ribbons `(t, s) ↦ (t, 0, hill t + s / 4)` and `(t, s) ↦ (0, t, -hill t + s / 4)` over the
rectangle `[-3, 3] × [-1, 1]`. -/
theorem ribbons_inter_standardBall_subset :
    ({p : EuclideanSpace ℝ (Fin 3) |
          p 1 = 0 ∧ |p 2 - Real.smoothTransition (1 - p 0 * p 0)| ≤ 1 / 4} ∪
        {p | p 0 = 0 ∧ |p 2 + Real.smoothTransition (1 - p 1 * p 1)| ≤ 1 / 4}) ∩ standardBall ⊆
      (fun p : ℝ × ℝ => (!₂[p.1, 0, hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))) ''
          (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        (fun p : ℝ × ℝ => (!₂[0, p.1, -hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))) ''
          (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
  rintro p ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hb⟩
  · refine Or.inl ⟨(p 0, 4 * (p 2 - hill (p 0))), ⟨abs_le.1 (hb 0), abs_le.1 ?_⟩, ?_⟩
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      unfold hill
      linarith
    · ext k
      fin_cases k
      · simp
      · simp [h1]
      · simp
  · refine Or.inr ⟨(p 1, 4 * (p 2 + hill (p 1))), ⟨abs_le.1 (hb 1), abs_le.1 ?_⟩, ?_⟩
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      unfold hill
      linarith
    · ext k
      fin_cases k
      · simp [h1]
      · simp
      · simp

variable {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] [T2Space M] {n m : ℕ} {c : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M}
  {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- **The end of the upper ribbon lies on every smoothing.**  Let the set `B` of points of a
system of bands meet an oriented coordinate ball in the image of the standard crossing of two
vertical ribbons, the two ribbons being lengthwise pieces of bands of the system.  Let `B₀` be a
closed set which coincides with `B` outside the ball and meets the ball in the image of a
picture `Z`.  Then the end point `(3, 0, 0)` of the upper ribbon is a point of `Z`: the bands
leave the ball through the ends of the ribbons. -/
theorem end_mem_picture_of_crossStrip {o : Manifold.Orientation J M} (hca : IsBandSystem J c a)
    (hφ : IsOrientedBall o φ)
    (ho : IsCrossStrip c φ (fun p : ℝ × ℝ =>
        (!₂[p.1, 0, hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))) ∨
      IsArcCrossStrip a φ (fun p : ℝ × ℝ =>
        (!₂[p.1, 0, hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))))
    (hu : IsCrossStrip c φ (fun p : ℝ × ℝ =>
        (!₂[0, p.1, -hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))) ∨
      IsArcCrossStrip a φ (fun p : ℝ × ℝ =>
        (!₂[0, p.1, -hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))))
    {B : Set M} (hB : B = bandSystemSet c a)
    (hp : B ∩ φ '' standardBall =
      φ '' (({p | p 1 = 0 ∧ |p 2 - Real.smoothTransition (1 - p 0 * p 0)| ≤ 1 / 4} ∪
        {p | p 0 = 0 ∧ |p 2 + Real.smoothTransition (1 - p 1 * p 1)| ≤ 1 / 4}) ∩ standardBall))
    {B₀ : Set M} (hB₀ : IsClosed B₀)
    (hdiff : B \ φ '' standardBall = B₀ \ φ '' standardBall)
    {Z : Set (EuclideanSpace ℝ (Fin 3))}
    (hZ : B₀ ∩ φ '' standardBall = φ '' (Z ∩ standardBall)) :
    (!₂[3, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ Z := by
  subst hB
  have hh : ∀ t : ℝ, |hill t| ≤ 1 := fun t =>
    abs_le.2 ⟨by linarith [hill_nonneg t], hill_le_one t⟩
  have hb₁ : MapsTo (fun p : ℝ × ℝ => (!₂[p.1, 0, hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3)))
      (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) standardBall := by
    intro q hq
    refine vec3_mem_standardBall (abs_le.2 hq.1) (by norm_num) ?_
    have h1 := abs_le.1 (hh q.1)
    rw [abs_le]
    constructor <;> linarith [hq.2.1, hq.2.2]
  have hb₂ : MapsTo (fun p : ℝ × ℝ => (!₂[0, p.1, -hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3)))
      (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) standardBall := by
    intro q hq
    refine vec3_mem_standardBall (by norm_num) (abs_le.2 hq.1) ?_
    have h1 := abs_le.1 (hh q.1)
    rw [abs_le]
    constructor <;> linarith [hq.2.1, hq.2.2]
  have hinj : InjOn (fun p : ℝ × ℝ => (!₂[p.1, 0, hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3)))
      (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
    intro q _ q' _ h
    have h0 : q.1 = q'.1 := by simpa using congrFun (congrArg WithLp.ofLp h) 0
    have h2 : hill q.1 + q.2 / 4 = hill q'.1 + q'.2 / 4 := by
      simpa using congrFun (congrArg WithLp.ofLp h) 2
    rw [h0] at h2
    exact Prod.ext h0 (by linarith)
  have hne : (fun p : ℝ × ℝ => (!₂[p.1, 0, hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))) (3, 0) ∉
      (fun p : ℝ × ℝ => (!₂[0, p.1, -hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))) ''
        (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
    rintro ⟨q, -, h⟩
    have h0 : (0 : ℝ) = 3 := by simpa using congrFun (congrArg WithLp.ofLp h) 0
    norm_num at h0
  have h3 : ((3 : ℝ), (0 : ℝ)) ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 := by
    constructor <;> constructor <;> norm_num
  have hint : J.IsInteriorPoint
      (φ ((fun p : ℝ × ℝ => (!₂[p.1, 0, hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))) (3, 0))) :=
    isInteriorPoint_of_preserves hφ.1 hφ.2.1 BoundarylessManifold.isInteriorPoint
  have he : (fun p : ℝ × ℝ => (!₂[p.1, 0, hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))) (3, 0) =
      !₂[3, 0, 0] := by
    have : hill 3 = 0 := hill_eq_zero (by norm_num)
    simp [this]
  have hmem : φ !₂[3, 0, 0] ∈ B₀ := by
    rw [← he]
    exact endPoint_mem_of_diff_eq hca hφ.2.2 hint ho hu hinj hb₁ hb₂ hne
      (hp.subset.trans (image_mono ribbons_inter_standardBall_subset)) hB₀ hdiff
  have hball : (!₂[3, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall :=
    vec3_mem_standardBall (by norm_num) (by norm_num) (by norm_num)
  have h4 : φ !₂[3, 0, 0] ∈ B₀ ∩ φ '' standardBall := ⟨hmem, mem_image_of_mem φ hball⟩
  rw [hZ] at h4
  obtain ⟨q, hq, hqe⟩ := h4
  rw [← hφ.2.2 hq.2 hball hqe]
  exact hq.1

end Crossing

end Skein
