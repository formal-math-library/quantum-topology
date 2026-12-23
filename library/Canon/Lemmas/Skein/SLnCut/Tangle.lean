/-
Tangles in a half-box at a wall, in coordinates, and the charts that carry them to a surface.
-/
import Canon.Lemmas.Skein.SLnCut.ModelCurve

/-!
# Tangles in a half-box at a wall

A tangle in the standard half-box is a finite family of framed curves of the thickened
half-plane.  Some of them, the legs, have one end dangling: it leaves the box along a straight
level line.  The others lie in the box.  The remaining ends are on the wall or at vertices.

## Main definitions

* `Skein.WallTangle.Data`, `Skein.WallTangle.IsTangle`: tangles.
* `Skein.WallTangle.frames`, `vertices`, `states`: what a tangle records.

## Main results

* `Skein.wallChart_injOn` and companions: the properties of a chart `ψ × f` at a wall.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

open WebPicture

namespace WallTangle

/-- The time measured from the end `b` of an edge parametrised by `[0, 1]`. -/
def depth (b : Bool) (t : ℝ) : ℝ :=
  bif b then 1 - t else t

/-- Positions, framings and states of the pieces of a tangle with `k` legs and `m` arcs. -/
structure Data (n k m : ℕ) where
  /-- The position of a piece at a time in `[0, 1]`. -/
  pos : Fin k ⊕ Fin m → ℝ → ModelVec
  /-- The framing of a piece. -/
  framing : Fin k ⊕ Fin m → ℝ → ModelVec
  /-- The states of the ends of the pieces. -/
  state : Fin k ⊕ Fin m → Bool → Fin n

variable {n k m : ℕ}

/-- The framed curve of a piece. -/
def Data.curve (T : Data n k m) (a : Fin k ⊕ Fin m) :
    ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ) :=
  modelCurve (T.pos a) (T.framing a)

/-- The ends of the pieces in the box: both ends of an arc and, of a leg `i`, the end `side i`. -/
def InnerEnd (side : Fin k → Bool) : (Fin k ⊕ Fin m) × Bool → Prop
  | (Sum.inl i, b) => b = side i
  | (Sum.inr _, _) => True

/-- The position of an end of a piece. -/
def Data.endPos (T : Data n k m) (x : (Fin k ⊕ Fin m) × Bool) : ModelVec :=
  T.pos x.1 (endTime x.2)

/-- The framing at an end of a piece. -/
def Data.endFraming (T : Data n k m) (x : (Fin k ⊕ Fin m) × Bool) : ModelVec :=
  T.framing x.1 (endTime x.2)

/-- The velocity at an end of a piece. -/
def Data.endVelocity (T : Data n k m) (x : (Fin k ⊕ Fin m) × Bool) : ModelVec :=
  derivWithin (T.pos x.1) (Icc 0 1) (endTime x.2)

/-- The standard half-box in coordinates. -/
def box : Set ModelVec :=
  {x | 0 ≤ x.1 0 ∧ (∀ l, |x.1 l| ≤ 3) ∧ |x.2| ≤ 3}

/-- The pieces form a tangle in the half-box whose legs leave it along the lines `x₁ = line i` at
height `0` with upward framing, the end `side i` of the leg `i` staying in the box. -/
structure IsTangle (side : Fin k → Bool) (line : Fin k → ℝ) (T : Data n k m) : Prop where
  /-- The positions are smooth. -/
  smooth : ∀ a, ContDiffOn ℝ ∞ (T.pos a) (Icc 0 1)
  /-- The framings are continuous. -/
  continuous : ∀ a, ContinuousOn (T.framing a) (Icc 0 1)
  /-- The framing is transversal to the pieces. -/
  indep : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![derivWithin (T.pos a) (Icc 0 1) t, T.framing a t]
  /-- Only ends lie on the wall. -/
  interior : ∀ a, ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (T.pos a t).1 0
  /-- The legs leave along the straight lines. -/
  germ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 3 / 4 ≤ depth (side i) t →
    T.pos (.inl i) t = (!₂[4 * depth (side i) t, line i], 0) ∧
      T.framing (.inl i) t = (0, 1)
  /-- Apart from the dangling parts of the legs the pieces lie in the box. -/
  mem_box_inl : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, depth (side i) t ≤ 3 / 4 → T.pos (.inl i) t ∈ box
  /-- The arcs lie in the box. -/
  mem_box_inr : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, T.pos (.inr a) t ∈ box
  /-- The pieces are embedded and disjoint, except that ends may meet at vertices. -/
  injective : ∀ a a', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, T.pos a t = T.pos a' t' →
    (a = a' ∧ t = t') ∨ ((t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1) ∧ 0 < (T.pos a t).1 0)
  /-- At the wall the framing is upward. -/
  wall_framing : ∀ x, InnerEnd side x → (T.endPos x).1 0 = 0 →
    ∃ r : ℝ, 0 < r ∧ T.endFraming x = (0, r)
  /-- The ends on the wall have different heights. -/
  wall_height : ∀ x y, InnerEnd side x → InnerEnd side y → (T.endPos x).1 0 = 0 →
    (T.endPos y).1 0 = 0 → (T.endPos x).2 = (T.endPos y).2 → x = y
  /-- An end off the wall is an `n`-valent vertex. -/
  vertex : ∀ x, InnerEnd side x → 0 < (T.endPos x).1 0 →
    {y | InnerEnd side y ∧ T.endPos y = T.endPos x}.ncard = n ∧
    ∀ y, InnerEnd side y → T.endPos y = T.endPos x →
      y.2 = x.2 ∧ T.endFraming y = T.endFraming x ∧
        (y = x ∨ ∀ a r : ℝ, 0 < a → T.endVelocity y ≠ a • T.endVelocity x + r • T.endFraming x)

/-- The oriented framed points of a tangle. -/
def frames (T : Data n k m) :
    Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) :=
  ⋃ a, framedPoints (T.curve a) (Icc 0 1)

/-- The vertices of a tangle. -/
def vertices (side : Fin k → Bool) (T : Data n k m) : Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | ∃ x, InnerEnd side x ∧ 0 < (T.endPos x).1 0 ∧ modelPoint (T.endPos x) = p}

/-- The end points on the wall with the state `l`. -/
def states (side : Fin k → Bool) (T : Data n k m) (l : Fin n) :
    Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | ∃ x, InnerEnd side x ∧ (T.endPos x).1 0 = 0 ∧ modelPoint (T.endPos x) = p ∧
    T.state x.1 x.2 = l}

/-- An end has depth zero at its own time. -/
theorem depth_endTime (b : Bool) : depth b (endTime b) = 0 := by
  cases b <;> simp [depth, endTime]

/-- The time of an end lies in the unit interval. -/
theorem endTime_mem (b : Bool) : endTime b ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp [endTime]

namespace IsTangle

variable {side : Fin k → Bool} {line : Fin k → ℝ} {T : Data n k m}

/-- A curve of a tangle stays in the half-plane. -/
theorem zero_le (hT : IsTangle side line T) (a : Fin k ⊕ Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ (T.pos a t).1 0 := by
  rcases a with i | a
  · rcases le_total (depth (side i) t) (3 / 4) with h | h
    · exact (hT.mem_box_inl i t ht h).1
    · rw [(hT.germ i t ht h).1]
      simp
      linarith
  · exact (hT.mem_box_inr a t ht).1

/-- Every curve of a tangle is framed. -/
theorem isFramedCurve (hT : IsTangle side line T) (a : Fin k ⊕ Fin m) :
    IsFramedCurve (T.curve a) (Icc 0 1) := by
  refine ⟨contMDiffOn_modelPoint_comp (hT.smooth a) fun t ht => hT.zero_le a ht,
    continuousOn_modelCurve (hT.smooth a).continuousOn (hT.continuous a), fun t ht => ?_⟩
  have h : curveVelocity (T.curve a) (Icc 0 1) t = derivWithin (T.pos a) (Icc 0 1) t :=
    curveVelocity_modelCurve ((hT.smooth a).differentiableOn (by simp) t ht)
      (fun t' ht' => hT.zero_le a ht') ht
  rw [h]
  exact hT.indep a t ht

/-- The velocity of a curve at an end is the end velocity. -/
theorem curveVelocity_endTime (hT : IsTangle side line T) (x : (Fin k ⊕ Fin m) × Bool) :
    curveVelocity (T.curve x.1) (Icc 0 1) (endTime x.2) = T.endVelocity x :=
  curveVelocity_modelCurve
    ((hT.smooth x.1).differentiableOn (by simp) _ (endTime_mem x.2))
    (fun _ ht => hT.zero_le x.1 ht) (endTime_mem x.2)

end IsTangle

end WallTangle

/-! ### Charts at a wall -/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}

omit [FiniteDimensional ℝ E] in
/-- A wall chart is smooth. -/
theorem contMDiff_wallChart (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map ψ f) :=
  hψ.1.prodMap hf.1.contMDiff

omit [FiniteDimensional ℝ E] in
/-- The differential of a wall chart is injective. -/
theorem injective_mfderiv_wallChart (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f)
    (p : EuclideanHalfSpace 2 × ℝ) :
    Function.Injective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map ψ f) p) := by
  obtain ⟨x, h⟩ := p
  obtain ⟨A, hA, -⟩ := hψ.2.1 x
  rw [mfderiv_prodMap (hψ.1.mdifferentiableAt (by simp))
    (hf.1.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  rintro ⟨u, a⟩ ⟨u', a'⟩ he
  refine Prod.ext (A.injective ?_) ?_
  · exact (hA u).trans ((congrArg Prod.fst he).trans (hA u').symm)
  · have h2 : a • deriv f h = a' • deriv f h := by
      rw [← fderiv_eq_smul_deriv, ← fderiv_eq_smul_deriv]
      exact congrArg Prod.snd he
    exact smul_left_injective ℝ (hf.2 h).ne' h2

omit [FiniteDimensional ℝ E] in
/-- A wall chart is injective on the box. -/
theorem wallChart_injOn (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f) :
    InjOn (fun x => Prod.map ψ f (WebPicture.modelPoint x)) WallTangle.box := by
  rintro x ⟨hx0, hxd, -⟩ y ⟨hy0, hyd, -⟩ he
  have hm : StrictMono f := strictMono_of_deriv_pos hf.2
  have h1 : (WebPicture.modelPoint x).1 = (WebPicture.modelPoint y).1 := by
    refine hψ.2.2.1 ?_ ?_ (congrArg Prod.fst he)
    · intro l
      show |(WebPicture.modelPoint x).1.1 l| ≤ 3
      rw [show (WebPicture.modelPoint x).1.1 = x.1 from
        congrArg Prod.fst (WebPicture.coe_modelPoint hx0)]
      exact hxd l
    · intro l
      show |(WebPicture.modelPoint y).1.1 l| ≤ 3
      rw [show (WebPicture.modelPoint y).1.1 = y.1 from
        congrArg Prod.fst (WebPicture.coe_modelPoint hy0)]
      exact hyd l
  exact WebPicture.modelPoint_injOn hx0 hy0 (Prod.ext h1 (hm.injective (congrArg Prod.snd he)))

omit [FiniteDimensional ℝ E] in
/-- A wall chart sends exactly the wall into the boundary. -/
theorem wallChart_mem_boundary_iff (hψ : IsOrientedHalfDisc o ψ) {x : WebPicture.ModelVec}
    (hx : 0 ≤ x.1 0) :
    (Prod.map ψ f (WebPicture.modelPoint x)).1 ∈ I.boundary S ↔ x.1 0 = 0 := by
  have h := hψ.2.2.2 (WebPicture.modelPoint x).1
  rwa [show (WebPicture.modelPoint x).1.1 = x.1 from
    congrArg Prod.fst (WebPicture.coe_modelPoint hx)] at h

omit [FiniteDimensional ℝ E] in
/-- The wall points of a chart lie in one component of the boundary. -/
theorem connectedComponentIn_wallChart (hψ : IsOrientedHalfDisc o ψ) {x : WebPicture.ModelVec}
    (hx : x.1 0 = 0) :
    connectedComponentIn (I.boundary S) (ψ (WebPicture.modelPoint x).1) =
      connectedComponentIn (I.boundary S) (ψ 0) := by
  let γ : ℝ → EuclideanHalfSpace 2 := fun r =>
    (𝓡∂ 2).symm (r • x.1)
  have hγ : Continuous γ := (𝓡∂ 2).continuous_symm.comp (continuous_id.smul continuous_const)
  have hmem : ∀ r, ψ (γ r) ∈ I.boundary S := fun r => by
    rw [hψ.2.2.2, show (γ r).1 = r • x.1 from
      (𝓡∂ 2).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; simp [hx])]
    simp [hx]
  have hc : IsPreconnected (range fun r => ψ (γ r)) :=
    isPreconnected_range (hψ.1.continuous.comp hγ)
  have hsub : range (fun r => ψ (γ r)) ⊆ I.boundary S := by
    rintro _ ⟨r, rfl⟩
    exact hmem r
  have h0 : ψ (γ 0) = ψ 0 := by
    congr 1
    exact Subtype.ext (by
      rw [show (γ 0).1 = (0 : ℝ) • x.1 from
        (𝓡∂ 2).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; simp), zero_smul]
      rfl)
  have h1 : ψ (γ 1) = ψ (WebPicture.modelPoint x).1 := by simp [γ, WebPicture.modelPoint]
  rw [← h1, ← h0]
  exact (connectedComponentIn_eq
    (hc.subset_connectedComponentIn ⟨0, rfl⟩ hsub ⟨1, rfl⟩)).symm

end Chart

end Skein
