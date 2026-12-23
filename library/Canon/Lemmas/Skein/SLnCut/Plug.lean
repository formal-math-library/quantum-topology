/-
Plugging a tangle into the windows of a web at a wall.
-/
import Canon.Lemmas.Skein.SLnCut.Tangle
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Plugging a tangle into a web at a wall

Let a web have `k` windows at the ends of its edges in which it leaves the image of the half-box
under a chart `ψ × f` along straight level lines, and let it avoid that image otherwise.  A
tangle with `k` legs can then be plugged in: the windows are replaced by the legs and the arcs
are added as new edges.

## Main definitions

* `Skein.WallTangle.IsBase`: a web with windows.
* `Skein.WallTangle.plugEdge`, `Skein.WallTangle.plugState`: the plugged edges and their states.

## Main results

* `Skein.WallTangle.IsBase.isFramedCurve_windowEdge`: an edge with its windows replaced.
* `Skein.WallTangle.IsBase.curveVelocity_windowEdge_of_le`, `curveVelocity_windowEdge_of_outer`:
  its velocities.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein

section Congr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Curves that agree on a set of times have the same velocity there, within any larger sets. -/
theorem curveVelocity_eq_of_eqOn {F G : ℝ → TangentBundle J M} {s s' K : Set ℝ} {t : ℝ}
    (hF : MDifferentiableWithinAt 𝓘(ℝ, ℝ) J (fun t => (F t).proj) s t)
    (hG : MDifferentiableWithinAt 𝓘(ℝ, ℝ) J (fun t => (G t).proj) s' t) (hs : K ⊆ s)
    (hs' : K ⊆ s') (h : EqOn F G K) (ht : t ∈ K) (hK : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) K t) :
    (curveVelocity F s t : E) = curveVelocity G s' t := by
  have h1 := mfderivWithin_subset hs hK hF
  have h2 := mfderivWithin_subset hs' hK hG
  have h3 := mfderivWithin_congr (I := 𝓘(ℝ, ℝ)) (I' := J) (s := K) (x := t)
    (f₁ := fun t => (F t).proj) (f := fun t => (G t).proj)
    (fun u hu => congrArg Bundle.TotalSpace.proj (h hu))
    (congrArg Bundle.TotalSpace.proj (h ht))
  show mfderivWithin 𝓘(ℝ, ℝ) J (fun t => (F t).proj) s t (1 : ℝ) =
    (mfderivWithin 𝓘(ℝ, ℝ) J (fun t => (G t).proj) s' t (1 : ℝ) : E)
  rw [← h1, ← h2, h3]
  rfl

end Congr

namespace WallTangle

open WebPicture

/-- The dangling part of a leg on the line `y`, at the depth `r`. -/
def legGerm (y r : ℝ) : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ) :=
  ⟨modelPoint (!₂[4 * r, y], 0), ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))⟩

/-- The time of a piece at the time `t` of the window of length `δ` at the end `b` of an edge. -/
def windowTime (b : Bool) (δ t : ℝ) : ℝ :=
  bif b then (t - (1 - δ)) / δ else t / δ

/-- The window of length `δ` at the end `b` of an edge. -/
def windowSet (b : Bool) (δ : ℝ) : Set ℝ :=
  bif b then Icc (1 - δ) 1 else Icc 0 δ

/-- For `δ ≤ 1` the window consists of the edge times of depth at most `δ` from its end. -/
theorem mem_windowSet {b : Bool} {δ t : ℝ} (hδ : δ ≤ 1) :
    t ∈ windowSet b δ ↔ t ∈ Icc (0 : ℝ) 1 ∧ depth b t ≤ δ := by
  cases b <;> simp only [windowSet, depth, cond_true, cond_false, mem_Icc] <;>
    exact ⟨fun h => ⟨⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩, by linarith [h.1, h.2]⟩,
      fun h => ⟨by linarith [h.1.1, h.1.2, h.2], by linarith [h.1.1, h.1.2, h.2]⟩⟩

/-- The passage to piece time divides depths by the length of the window. -/
theorem depth_windowTime {b : Bool} {δ t : ℝ} (hδ : 0 < δ) :
    depth b (windowTime b δ t) = depth b t / δ := by
  cases b <;> simp [windowTime, depth]
  field_simp
  ring

/-- The end of the edge has piece time equal to that end. -/
theorem windowTime_endTime {b : Bool} {δ : ℝ} (hδ : 0 < δ) :
    windowTime b δ (endTime b) = endTime b := by
  cases b <;> simp [windowTime, endTime, hδ.ne']

/-- A time in the window has piece time in the unit interval. -/
theorem windowTime_mem {b : Bool} {δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ windowSet b δ) :
    windowTime b δ t ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp only [windowSet, windowTime, cond_true, cond_false, mem_Icc] at ht ⊢ <;>
    rw [le_div_iff₀ hδ, div_le_iff₀ hδ] <;> constructor <;> linarith

/-- The time of the edge at the time `τ` of a piece in the window of length `δ` at the end `b`. -/
def edgeTime (b : Bool) (δ τ : ℝ) : ℝ :=
  bif b then 1 - δ + δ * τ else δ * τ

/-- Edge time followed by piece time is the identity. -/
theorem windowTime_edgeTime {b : Bool} {δ τ : ℝ} (hδ : 0 < δ) :
    windowTime b δ (edgeTime b δ τ) = τ := by
  cases b <;> simp [windowTime, edgeTime, hδ.ne']

/-- Piece time followed by edge time is the identity. -/
theorem edgeTime_windowTime {b : Bool} {δ t : ℝ} (hδ : 0 < δ) :
    edgeTime b δ (windowTime b δ t) = t := by
  cases b <;> simp only [windowTime, edgeTime, cond_true, cond_false] <;> field_simp
  ring

/-- The edge time of a piece time in the unit interval lies in the window. -/
theorem edgeTime_mem {b : Bool} {δ τ : ℝ} (hδ : 0 < δ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    edgeTime b δ τ ∈ windowSet b δ := by
  cases b <;> simp only [windowSet, edgeTime, cond_true, cond_false, mem_Icc] <;> constructor <;>
    nlinarith [hτ.1, hτ.2]

/-- Piece time has constant derivative `δ⁻¹` in the edge time. -/
theorem hasDerivWithinAt_windowTime (b : Bool) (δ t : ℝ) (s : Set ℝ) :
    HasDerivWithinAt (windowTime b δ) δ⁻¹ s t := by
  cases b
  · simpa [funext fun t => (show windowTime false δ t = t / δ from rfl)] using
      (hasDerivWithinAt_id t s).div_const δ
  · simpa [funext fun t => (show windowTime true δ t = (t - (1 - δ)) / δ from rfl)] using
      ((hasDerivWithinAt_id t s).sub_const (1 - δ)).div_const δ

/-- A non-degenerate closed interval has unique manifold derivatives. -/
theorem uniqueMDiffOn_Icc {a b : ℝ} (h : a < b) : UniqueMDiffOn 𝓘(ℝ, ℝ) (Icc a b) :=
  uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc h)

/-- A window of positive length has unique manifold derivatives. -/
theorem uniqueMDiffOn_windowSet {b : Bool} {δ : ℝ} (hδ : 0 < δ) :
    UniqueMDiffOn 𝓘(ℝ, ℝ) (windowSet b δ) := by
  cases b <;> exact uniqueMDiffOn_Icc (by linarith)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n k m nC nE : ℕ}

/-- The image of a piece of a tangle under the chart `ψ × f`. -/
def pieceCurve (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) (T : Data n k m) (a : Fin k ⊕ Fin m) :
    ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
  fun t => tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map ψ f) (T.curve a t)

open scoped Classical in
/-- An old edge with its windows replaced by legs. -/
def windowEdge (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ)
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (loc : Fin k → Fin nE × Bool) (δ : Fin k → ℝ) (T : Data n k m) (j : Fin nE) (t : ℝ) :
    TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
  if h : ∃ i b, loc i = (j, b) ∧ depth b t ≤ δ i then
    pieceCurve ψ f T (.inl h.choose) (windowTime h.choose_spec.choose (δ h.choose) t)
  else e j t

/-- The edges of the plugged drawing. -/
def plugEdge (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ)
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (loc : Fin k → Fin nE × Bool) (δ : Fin k → ℝ) (T : Data n k m) :
    Fin (nE + m) → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
  Fin.append (windowEdge ψ f e loc δ T) fun a => pieceCurve ψ f T (.inr a)

open scoped Classical in
/-- The states of the plugged drawing. -/
def plugState (s : Fin nE → Bool → Fin n) (loc : Fin k → Fin nE × Bool) (T : Data n k m) :
    Fin (nE + m) → Bool → Fin n :=
  Fin.append
    (fun j b => if h : ∃ i, loc i = (j, b) then T.state (.inl h.choose) b else s j b)
    fun a => T.state (.inr a)

/-- The time `t` of the edge `j` is outside the inner parts of all windows. -/
def IsOuterTime (loc : Fin k → Fin nE × Bool) (δ : Fin k → ℝ) (j : Fin nE) (t : ℝ) : Prop :=
  ∀ i b, loc i = (j, b) → 3 * δ i / 4 ≤ depth b t

/-- The circles `c`, the edges `e` and their states `s` form a web with `k` windows of lengths
`δ i` at the ends `loc i`, in which it leaves the image of the half-box along the straight lines
`x₁ = line i`; apart from the inner parts of the windows it avoids this image, and its other ends
on the wall component of the box have heights off the heights of the box. -/
structure IsBase (o : Manifold.Orientation I S) (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ)
    (n : ℕ) (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (loc : Fin k → Fin nE × Bool) (δ : Fin k → ℝ) (line : Fin k → ℝ) : Prop where
  /-- The drawing is a web. -/
  param : IsWebParam n c e
  /-- The chart is a half-disc. -/
  halfDisc : IsOrientedHalfDisc o ψ
  /-- The change of heights is increasing. -/
  height : IsHeightChange f
  /-- Different legs have different windows. -/
  loc_injective : Function.Injective loc
  /-- The windows have positive length. -/
  pos : ∀ i, 0 < δ i
  /-- Two windows on one edge are apart. -/
  lt_half : ∀ i, δ i < 1 / 2
  /-- The outer parts of the windows are straight. -/
  germ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 3 * δ i / 4 ≤ depth (loc i).2 t → depth (loc i).2 t ≤ δ i →
    e (loc i).1 t = tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map ψ f)
      (legGerm (line i) (depth (loc i).2 t / δ i))
  /-- The edges meet the box in the windows only. -/
  edge_mem_box : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ box,
    (e j t).proj = Prod.map ψ f (modelPoint x) →
      ∃ i b, loc i = (j, b) ∧ depth b t ≤ 3 * δ i / 4
  /-- The ends replaced by the plugging are in the box. -/
  window_mem_box : ∀ i, ∃ x ∈ box, (endFrame e (loc i)).proj = Prod.map ψ f (modelPoint x)
  /-- The circles avoid the box. -/
  circle_notMem_box : ∀ i t, ∀ x ∈ box, (c i t).proj ≠ Prod.map ψ f (modelPoint x)
  /-- The other ends on the wall of the box are outside its heights. -/
  height_notMem : ∀ x, (∀ i, loc i ≠ x) → (endFrame e x).proj.1 ∈ I.boundary S →
    connectedComponentIn (I.boundary S) (endFrame e x).proj.1 =
      connectedComponentIn (I.boundary S) (ψ 0) →
    (endFrame e x).proj.2 ∉ f '' Icc (-3) 3

namespace IsBase

variable {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {loc : Fin k → Fin nE × Bool} {δ : Fin k → ℝ} {line : Fin k → ℝ} {T : Data n k m}

omit [FiniteDimensional ℝ E] in
/-- A time of an edge lies in at most one of its windows. -/
theorem unique_window (hB : IsBase o ψ f n c e loc δ line) {j : Fin nE} {t : ℝ} {i i' : Fin k}
    {b b' : Bool} (h : loc i = (j, b)) (h' : loc i' = (j, b')) (ht : depth b t ≤ δ i)
    (ht' : depth b' t ≤ δ i') : i = i' ∧ b = b' := by
  have hb : b = b' := by
    cases b <;> cases b' <;> simp only [depth, cond_true, cond_false] at ht ht' <;>
      first | rfl | (have := hB.lt_half i; have := hB.lt_half i'; linarith)
  subst hb
  exact ⟨hB.loc_injective (h.trans h'.symm), rfl⟩

/-- Inside a window the new edge runs along the leg of the tangle in piece time. -/
theorem windowEdge_of_le (hB : IsBase o ψ f n c e loc δ line) {i : Fin k} {t : ℝ}
    (h : depth (loc i).2 t ≤ δ i) :
    windowEdge ψ f e loc δ T (loc i).1 t =
      pieceCurve ψ f T (.inl i) (windowTime (loc i).2 (δ i) t) := by
  have hex : ∃ i' b, loc i' = ((loc i).1, b) ∧ depth b t ≤ δ i' := ⟨i, _, rfl, h⟩
  rw [windowEdge, dif_pos hex]
  have key : ∀ i' b, loc i' = ((loc i).1, b) → depth b t ≤ δ i' →
      pieceCurve (I := I) ψ f T (.inl i') (windowTime b (δ i') t) =
        pieceCurve ψ f T (.inl i) (windowTime (loc i).2 (δ i) t) := by
    intro i' b hl hb
    obtain ⟨rfl, rfl⟩ := hB.unique_window hl rfl hb h
    rfl
  exact key _ _ hex.choose_spec.choose_spec.1 hex.choose_spec.choose_spec.2

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- At depth at least `3 / 4` a leg is the image of the straight germ on its level line. -/
theorem pieceCurve_germ (hT : IsTangle (fun i => (loc i).2) line T) {i : Fin k} {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (h : 3 / 4 ≤ depth (loc i).2 τ) :
    pieceCurve (I := I) ψ f T (.inl i) τ = tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
      (Prod.map ψ f) (legGerm (line i) (depth (loc i).2 τ)) := by
  obtain ⟨h1, h2⟩ := hT.germ i τ hτ h
  unfold pieceCurve Data.curve legGerm modelCurve
  rw [h1, h2]

/-- Outside the inner parts of the windows the new edge agrees with the old one. -/
theorem windowEdge_of_outer (hB : IsBase o ψ f n c e loc δ line)
    (hT : IsTangle (fun i => (loc i).2) line T) {j : Fin nE} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ho : IsOuterTime loc δ j t) : windowEdge ψ f e loc δ T j t = e j t := by
  by_cases h : ∃ i b, loc i = (j, b) ∧ depth b t ≤ δ i
  · obtain ⟨i, b, hl, hd⟩ := h
    obtain ⟨rfl, rfl⟩ : j = (loc i).1 ∧ b = (loc i).2 := by simp [hl]
    have h3 := ho i _ rfl
    rw [hB.windowEdge_of_le hd, hB.germ i t ht h3 hd]
    have hw := windowTime_mem (hB.pos i) ((mem_windowSet (by linarith [hB.lt_half i])).2 ⟨ht, hd⟩)
    rw [pieceCurve_germ hT hw, depth_windowTime (hB.pos i)]
    rw [depth_windowTime (hB.pos i), le_div_iff₀ (hB.pos i)]
    linarith
  · rw [windowEdge, dif_neg h]

/-- Every time of an edge is outside the inner parts of all windows, or in the inner part of one.
-/
theorem outerTime_or (loc : Fin k → Fin nE × Bool) (δ : Fin k → ℝ) (j : Fin nE) (t : ℝ) :
    IsOuterTime loc δ j t ∨
      ∃ i, (loc i).1 = j ∧ depth (loc i).2 t < 3 * δ i / 4 := by
  rcases em (IsOuterTime loc δ j t) with h | h
  · exact .inl h
  · refine .inr ?_
    simp only [IsOuterTime, not_forall, not_le] at h
    obtain ⟨i, b, hl, hb⟩ := h
    exact ⟨i, by rw [hl], by rw [hl]; exact hb⟩

/-- The depth from an end of an edge is continuous in the time. -/
theorem continuous_depth (b : Bool) : Continuous (depth b) := by
  cases b
  · exact continuous_id
  · exact continuous_const.sub continuous_id

omit [FiniteDimensional ℝ E] in
/-- Each leg or arc of a tangle maps to a framed curve under the chart. -/
theorem isFramedCurve_piece (hB : IsBase o ψ f n c e loc δ line)
    (hT : IsTangle (fun i => (loc i).2) line T) (a : Fin k ⊕ Fin m) :
    IsFramedCurve (pieceCurve (I := I) ψ f T a) (Icc 0 1) :=
  (hT.isFramedCurve a).mapCurve (contMDiff_wallChart hB.halfDisc hB.height)
    (fun _ _ => injective_mfderiv_wallChart hB.halfDisc hB.height _) (uniqueMDiffOn_Icc one_pos)

/-- A new edge is smooth in its position and continuous with its framing. -/
theorem contMDiffWithinAt_windowEdge (hB : IsBase o ψ f n c e loc δ line)
    (hT : IsTangle (fun i => (loc i).2) line T) {j : Fin nE} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun t => (windowEdge ψ f e loc δ T j t).proj) (Icc 0 1) t ∧
      ContinuousWithinAt (windowEdge ψ f e loc δ T j) (Icc 0 1) t := by
  by_cases h : ∃ i, (loc i).1 = j ∧ depth (loc i).2 t < δ i
  · obtain ⟨i, rfl, hd⟩ := h
    set b := (loc i).2
    have hw : t ∈ windowSet b (δ i) := (mem_windowSet (by linarith [hB.lt_half i])).2 ⟨ht, hd.le⟩
    have hn : windowSet b (δ i) ∈ 𝓝[Icc 0 1] t := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((continuous_depth b).continuousAt.preimage_mem_nhds (Iio_mem_nhds hd))] with u hu hu'
      exact (mem_windowSet (by linarith [hB.lt_half i])).2 ⟨hu, hu'.le⟩
    have heq : EqOn (windowEdge ψ f e loc δ T (loc i).1)
        (fun u => pieceCurve ψ f T (.inl i) (windowTime b (δ i) u)) (windowSet b (δ i)) :=
      fun u hu =>
      hB.windowEdge_of_le ((mem_windowSet (by linarith [hB.lt_half i])).1 hu).2
    obtain ⟨hs, hc, -⟩ := hB.isFramedCurve_piece hT (.inl i)
    have hτ : MapsTo (windowTime b (δ i)) (windowSet b (δ i)) (Icc 0 1) :=
      fun u hu => windowTime_mem (hB.pos i) hu
    have hτs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (windowTime b (δ i)) := by
      refine ContDiff.contMDiff ?_
      cases b <;> unfold windowTime <;>
        simp only [cond_true, cond_false] <;> fun_prop
    refine ⟨ContMDiffWithinAt.mono_of_mem_nhdsWithin ?_ hn,
      ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hn⟩
    · exact ((hs.comp hτs.contMDiffOn hτ) t hw).congr
        (fun u hu => congrArg Bundle.TotalSpace.proj (heq hu))
        (congrArg Bundle.TotalSpace.proj (heq hw))
    · exact ((hc.comp hτs.continuous.continuousOn hτ) t hw).congr heq (heq hw)
  · simp only [not_exists, not_and, not_lt] at h
    obtain ⟨⟨hs, hc, -⟩, -⟩ := hB.param.2.1 j
    have hev : ∀ᶠ u in 𝓝[Icc 0 1] t, windowEdge ψ f e loc δ T j u = e j u := by
      have h2 : ∀ᶠ u in 𝓝 t, ∀ i : Fin k, (loc i).1 = j → 3 * δ i / 4 < depth (loc i).2 u := by
        refine eventually_all.2 fun i => ?_
        by_cases hi : (loc i).1 = j
        · refine ((continuous_depth (loc i).2).continuousAt.eventually_const_lt ?_).mono
            fun u hu _ => hu
          linarith [h i hi, (hB.pos i)]
        · exact Eventually.of_forall fun u h => absurd h hi
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h2] with u hu hu'
      refine hB.windowEdge_of_outer hT hu fun i b hl => ?_
      have := hu' i (by rw [hl])
      rw [hl] at this
      exact this.le
    have ht' : windowEdge ψ f e loc δ T j t = e j t := hev.self_of_nhdsWithin ht
    exact ⟨(hs t ht).congr_of_eventuallyEq
      (hev.mono fun u hu => congrArg Bundle.TotalSpace.proj hu)
      (congrArg Bundle.TotalSpace.proj ht'), (hc t ht).congr_of_eventuallyEq hev ht'⟩

/-- The position along a new edge is differentiable within the unit interval. -/
theorem mdifferentiableWithinAt_windowEdge (hB : IsBase o ψ f n c e loc δ line)
    (hT : IsTangle (fun i => (loc i).2) line T) {j : Fin nE} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ))
      (fun t => (windowEdge ψ f e loc δ T j t).proj) (Icc 0 1) t :=
  (hB.contMDiffWithinAt_windowEdge hT ht).1.mdifferentiableWithinAt (by simp)

/-- In a window the velocity is that of the leg, scaled. -/
theorem curveVelocity_windowEdge_of_le (hB : IsBase o ψ f n c e loc δ line)
    (hT : IsTangle (fun i => (loc i).2) line T) {i : Fin k} {t : ℝ}
    (hw : t ∈ windowSet (loc i).2 (δ i)) :
    (curveVelocity (windowEdge ψ f e loc δ T (loc i).1) (Icc 0 1) t : E × ℝ) =
      (δ i)⁻¹ • (curveVelocity (pieceCurve (I := I) ψ f T (.inl i)) (Icc 0 1)
        (windowTime (loc i).2 (δ i) t) : E × ℝ) := by
  have h1 : δ i ≤ 1 := by linarith [hB.lt_half i]
  have hτ : MapsTo (windowTime (loc i).2 (δ i)) (windowSet (loc i).2 (δ i)) (Icc 0 1) :=
    fun u hu => windowTime_mem (hB.pos i) hu
  have hp : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ))
      (fun t => (pieceCurve (I := I) ψ f T (.inl i) t).proj) (Icc 0 1)
      (windowTime (loc i).2 (δ i) t) :=
    ((hB.isFramedCurve_piece hT (.inl i)).1 _ (hτ hw)).mdifferentiableWithinAt (by simp)
  have hd := hasDerivWithinAt_windowTime (loc i).2 (δ i) t (windowSet (loc i).2 (δ i))
  rw [curveVelocity_eq_of_eqOn
    (G := fun u => pieceCurve ψ f T (.inl i) (windowTime (loc i).2 (δ i) u))
    (s' := windowSet (loc i).2 (δ i)) (K := windowSet (loc i).2 (δ i))
    (hB.mdifferentiableWithinAt_windowEdge hT ((mem_windowSet h1).1 hw).1)
    (hp.comp t hd.differentiableWithinAt.mdifferentiableWithinAt hτ)
    (fun u hu => ((mem_windowSet h1).1 hu).1) subset_rfl
    (fun u hu => hB.windowEdge_of_le ((mem_windowSet h1).1 hu).2) hw
    (uniqueMDiffOn_windowSet (hB.pos i) t hw)]
  exact curveVelocity_reparam hp hd hτ (uniqueMDiffOn_windowSet (hB.pos i) t hw)

/-- Outside the windows the velocity is that of the old edge. -/
theorem curveVelocity_windowEdge_of_outer (hB : IsBase o ψ f n c e loc δ line)
    (hT : IsTangle (fun i => (loc i).2) line T) {j : Fin nE} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ho : IsOuterTime loc δ j t) :
    (curveVelocity (windowEdge ψ f e loc δ T j) (Icc 0 1) t : E × ℝ) =
      curveVelocity (e j) (Icc 0 1) t := by
  classical
  let lo : ℝ := if h : ∃ i, loc i = (j, false) then 3 * δ h.choose / 4 else 0
  let hi : ℝ := if h : ∃ i, loc i = (j, true) then 1 - 3 * δ h.choose / 4 else 1
  have hlo : 0 ≤ lo ∧ lo < 1 / 2 ∧ lo ≤ t := by
    simp only [lo]
    split_ifs with h
    · have h1 := ho h.choose false h.choose_spec
      simp only [depth, cond_false] at h1
      have := hB.pos h.choose
      have := hB.lt_half h.choose
      exact ⟨by linarith, by linarith, h1⟩
    · exact ⟨le_rfl, by norm_num, ht.1⟩
  have hhi : hi ≤ 1 ∧ 1 / 2 < hi ∧ t ≤ hi := by
    simp only [hi]
    split_ifs with h
    · have h1 := ho h.choose true h.choose_spec
      simp only [depth, cond_true] at h1
      have := hB.pos h.choose
      have := hB.lt_half h.choose
      exact ⟨by linarith, by linarith, by linarith⟩
    · exact ⟨le_rfl, by norm_num, ht.2⟩
  have hK : Icc lo hi ⊆ Icc 0 1 := Icc_subset_Icc hlo.1 hhi.1
  have hout : ∀ u ∈ Icc lo hi, IsOuterTime loc δ j u := by
    intro u hu i b hl
    cases b <;> simp only [depth, cond_true, cond_false]
    · have hex : ∃ i, loc i = (j, false) := ⟨i, hl⟩
      have : lo = 3 * δ i / 4 := (dif_pos hex).trans
        (by rw [hB.loc_injective (hex.choose_spec.trans hl.symm)])
      linarith [hu.1]
    · have hex : ∃ i, loc i = (j, true) := ⟨i, hl⟩
      have : hi = 1 - 3 * δ i / 4 := (dif_pos hex).trans
        (by rw [hB.loc_injective (hex.choose_spec.trans hl.symm)])
      linarith [hu.2]
  exact curveVelocity_eq_of_eqOn (hB.mdifferentiableWithinAt_windowEdge hT ht)
    (((hB.param.2.1 j).1.1 t ht).mdifferentiableWithinAt (by simp)) hK hK
    (fun u hu => hB.windowEdge_of_outer hT (hK hu) (hout u hu)) ⟨hlo.2.2, hhi.2.2⟩
    (uniqueMDiffOn_Icc (by linarith) t ⟨hlo.2.2, hhi.2.2⟩)

/-- An edge with its windows replaced is a framed curve in the interior except at its ends. -/
theorem isFramedCurve_windowEdge (hB : IsBase o ψ f n c e loc δ line)
    (hT : IsTangle (fun i => (loc i).2) line T) (j : Fin nE) :
    IsFramedCurve (windowEdge ψ f e loc δ T j) (Icc 0 1) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, (windowEdge ψ f e loc δ T j t).proj.1 ∈ I.interior S := by
  have hint : ∀ {y : S}, y ∉ I.boundary S → y ∈ I.interior S := fun {y} hy =>
    (I.isInteriorPoint_or_isBoundaryPoint y).resolve_right hy
  refine ⟨⟨fun t ht => (hB.contMDiffWithinAt_windowEdge hT ht).1,
    fun t ht => (hB.contMDiffWithinAt_windowEdge hT ht).2, fun t ht => ?_⟩, fun t ht => ?_⟩
  · have key : ∀ (r : ℝ) (v w v' w' : E × ℝ), r ≠ 0 → v = r • v' → w = w' →
        LinearIndependent ℝ ![v', w'] → LinearIndependent ℝ ![v, w] := by
      rintro r v w v' w' hr rfl rfl hli
      refine LinearIndependent.pair_iff.2 fun a b hab => ?_
      rw [smul_smul] at hab
      obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.1 hli _ b hab
      exact ⟨(mul_eq_zero.1 ha).resolve_right hr, hb⟩
    rcases outerTime_or loc δ j t with h | ⟨i, rfl, hd⟩
    · have h1 := hB.windowEdge_of_outer hT ht h
      exact key 1 _ _ _ _ one_ne_zero
        ((hB.curveVelocity_windowEdge_of_outer hT ht h).trans (one_smul ℝ _).symm)
        (congrArg (fun p => (p.2 : E × ℝ)) h1) ((hB.param.2.1 j).1.2.2 t ht)
    · have hw : t ∈ windowSet (loc i).2 (δ i) :=
        (mem_windowSet (by linarith [hB.lt_half i])).2 ⟨ht, by linarith [hB.pos i]⟩
      have h1 := hB.windowEdge_of_le (T := T) (i := i) (t := t) (by linarith [hB.pos i])
      exact key (δ i)⁻¹ _ _ _ _ (inv_ne_zero (hB.pos i).ne')
        (hB.curveVelocity_windowEdge_of_le hT hw)
        (congrArg (fun p => (p.2 : E × ℝ)) h1)
        ((hB.isFramedCurve_piece hT (.inl i)).2.2 _ (windowTime_mem (hB.pos i) hw))
  · rcases outerTime_or loc δ j t with h | ⟨i, rfl, hd⟩
    · rw [hB.windowEdge_of_outer hT (Ioo_subset_Icc_self ht) h]
      exact (hB.param.2.1 j).2 t ht
    · rw [hB.windowEdge_of_le (by linarith [hB.pos i])]
      have hw : t ∈ windowSet (loc i).2 (δ i) :=
        (mem_windowSet (by linarith [hB.lt_half i])).2
          ⟨Ioo_subset_Icc_self ht, by linarith [hB.pos i]⟩
      have hm := windowTime_mem (hB.pos i) hw
      have hne : windowTime (loc i).2 (δ i) t ∈ Ioo (0 : ℝ) 1 := by
        have h0 : depth (loc i).2 (windowTime (loc i).2 (δ i) t) < 1 := by
          rw [depth_windowTime (hB.pos i), div_lt_one (hB.pos i)]
          linarith [hB.pos i]
        have h1 : 0 < depth (loc i).2 (windowTime (loc i).2 (δ i) t) := by
          rw [depth_windowTime (hB.pos i)]
          refine div_pos ?_ (hB.pos i)
          cases (loc i).2 <;> simp [depth, ht.1, ht.2]
        cases hb : (loc i).2 <;> rw [hb] at h0 h1 <;>
          simp only [depth, cond_true, cond_false] at h0 h1 <;>
          exact ⟨by linarith, by linarith⟩
      exact hint fun hbd => (hT.interior (.inl i) _ hne).ne'
        ((wallChart_mem_boundary_iff hB.halfDisc (hT.zero_le _ hm)).1 hbd)

end IsBase

end WallTangle

end Skein
