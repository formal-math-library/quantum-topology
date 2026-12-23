/-
Thin bands in a column at the edge, moved by a change of heights.
-/
import Canon.Lemmas.Links5.Proofs.StatedBoundary.Converse.Flattening
import Canon.Lemmas.Links5.Proofs.StatedTangle.Kauffman.ThinPicture
import Canon.Lemmas.Links5.Proofs.StatedTangle.Stack
import Canon.Lemmas.Skein.BigonWallMove
import Canon.Lemmas.Skein.DiagramClass.HeightChange
import Canon.Lemmas.Skein.EndWeightBoundary
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.EndSlide

/-!
# Flattened bands in a column at the edge

Thin upright bands of a tangle of framed curves, in whose column at the edge lies a model in the
plane `z = -y`, stay bands of a tangle when the column is flattened, and are moved by an isotopy.

## Main definitions

* `Links5.IsFlatModel`: models in the inclined plane.
* `Links5.IsThin`: thin upright bands.

## Main results

* `Links5.IsThin.isTangleParam`: flattened bands are bands of a tangle.
* `Links5.IsThin.exists_flattened`: they belong to the class of the tangle of framed curves.
-/

open Set Filter Function Skein
open Canon.Skein (FramedPoint IsPositiveHalfPlaneChart thickeningModel AgreesInColumn IsColumn
  IsHeightGap SameBoundaryEdge column columnPiece halfBox halfPlanePoint endTime)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5

/-- The set `S` lies in the plane `z = -y` over the strip `|y| ≤ 1 / 4`, and touches the edge at the
sides of this strip only. -/
structure IsFlatModel (S : Set (EuclideanSpace ℝ (Fin 3))) : Prop where
  abs_le : ∀ p ∈ S, |p 1| ≤ 1 / 4
  plane : ∀ p ∈ S, p 2 = -(p 1)
  edge : ∀ p ∈ S, p 0 = 0 → p 1 = -(1 / 4) ∨ p 1 = 1 / 4

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The framed point over a point of the column. -/
def colFrame (ψ : EuclideanHalfSpace 2 → F) (c r : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    FramedPoint F :=
  ⟨column (ψ ∘ halfPlanePoint) c r p, ((0 : EuclideanSpace ℝ (Fin 2)), r)⟩

variable [IsManifold (𝓡∂ 2) ∞ F] {o : Canon.ManifoldOrientation (𝓡∂ 2) F}
  {ψ : EuclideanHalfSpace 2 → F} {c r w : ℝ} {K : Set (FramedPoint F)}
  {E : Set ((F × ℝ) × ℤˣ)} {S : Set (EuclideanSpace ℝ (Fin 3))}
  {e : Set (EuclideanSpace ℝ (Fin 3) × ℤˣ)} {γ : Canon.Skein.StatedTangle F}
  {R : FramedPoint F → ℝ → F × ℝ} {f : ℝ → F × ℝ → ℝ}

/-- The curves across the framed points `x` are `R x`, upright where the framing is upright, and
their parts of half length `w` form thin bands along the tangle `γ`, whose ends are short in
comparison with `r`. -/
structure IsThin (R : FramedPoint F → ℝ → F × ℝ) (r w : ℝ) (γ : Canon.Skein.StatedTangle F) :
    Prop where
  upright : ∀ x : FramedPoint F, x.vector.1 = 0 → ∀ s, R x s = (x.proj.1, x.proj.2 + s * x.vector.2)
  pos : 0 < w
  le : w ≤ 1 / 32
  ends : ∀ a : γ.End, w * (γ.endPoint a).vector.2 ≤ r / 32
  param : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (pointBands R w γ.loop) (pointBands R w γ.arc)
  along : IsAlong γ.loop γ.arc (pointBands R w γ.loop) (pointBands R w γ.arc)

theorem mem_support_cases (h : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E S e γ)
    {x : FramedPoint F} (hx : x ∈ γ.support) : x ∈ K ∨ ∃ p ∈ S ∩ halfBox, x = colFrame ψ c r p := by
  rcases h.1.subset hx with h | ⟨p, hp, rfl⟩
  exacts [.inl h, .inr ⟨p, hp, rfl⟩]

theorem colFrame_mem_support (h : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E S e γ)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ S ∩ halfBox) : colFrame ψ c r p ∈ γ.support :=
  h.1.superset (.inr ⟨p, hp, rfl⟩)

/-- The points of the bands in the column. -/
theorem IsThin.apply_colFrame (ht : IsThin R r w γ) (hS : IsFlatModel S)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ S) (s : ℝ) :
    R (colFrame ψ c r p) (w * s) = (ψ (halfPlanePoint p), c + r * (-(p 1) + w * s)) := by
  rw [ht.upright _ rfl]
  refine Prod.ext rfl ?_
  show c + r * p 2 + w * s * r = c + r * (-(p 1) + w * s)
  rw [hS.plane p hp]
  ring

theorem IsThin.abs_mul_le (ht : IsThin R r w γ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    |w * s| ≤ 1 / 32 := by
  rw [abs_mul, abs_of_pos ht.pos]
  have := abs_le.2 hs
  nlinarith [abs_nonneg s, ht.pos, ht.le]

/-- The heights of the flattened bands in the column. -/
theorem IsThin.flattened_colFrame (ht : IsThin R r w γ) (hf : IsFlattening ψ c r w f)
    (hS : IsFlatModel S) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ S ∩ halfBox) (u : ℝ) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) : f u (R (colFrame ψ c r p) (w * s)) =
      c + r * (-(p 1) + w * s - u * flatDrop w (p 0) (p 1)) := by
  have hy := hS.abs_le p hp.1
  rw [ht.apply_colFrame hS hp.1, hf.near u (halfPlanePoint p) (-(p 1) + w * s) hy
    ((abs_add_le _ _).trans (by rw [abs_neg]; linarith [ht.abs_mul_le hs]))]
  show c + r * (_ - u * flatDrop w (max (p 0) 0) (p 1)) = _
  rw [max_eq_left hp.2.1]

/-! ### The ends -/

/-- A boundary point of thin bands in the column lies over or under an end of the model; the others
over the edge of the column are above or below the middle heights. -/
theorem IsThin.boundary_cases (ht : IsThin R r w γ) (hψ : IsPositiveHalfPlaneChart o ψ) (hr : 0 < r)
    (hg : IsHeightGap (ψ (halfPlanePoint 0)) c r K)
    (h : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E S e γ) {q : F × ℝ}
    (hq : q ∈ bandSystemSet (pointBands R w γ.loop) (pointBands R w γ.arc))
    (hb : q.1 ∈ (𝓡∂ 2).boundary F) :
    (∃ p ∈ S ∩ halfBox, p 0 = 0 ∧ ∃ s ∈ Icc (-1 : ℝ) 1, R (colFrame ψ c r p) (w * s) = q) ∨
      (SameBoundaryEdge (ψ (halfPlanePoint 0)) q.1 → 31 / 32 ≤ |(q.2 - c) / r|) := by
  obtain ⟨j, t, hjt, s, hs, rfl⟩ := ht.param.exists_end_of_mem_boundary hq
    (KRel.mem_boundary_prod_line_iff.2 hb)
  obtain ⟨b, rfl⟩ : ∃ b, endTime b = t := by
    rcases hjt with rfl | rfl
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  obtain ⟨v, hv, e⟩ := γ.isTangleBand.vertical j b
  have hv' : (γ.endPoint (j, b)).vector = (0, v) := e
  have hR : pointBands R w γ.arc j (endTime b, s) =
      ((γ.endPoint (j, b)).proj.1, (γ.endPoint (j, b)).proj.2 + w * s * v) := by
    refine (ht.upright (γ.endPoint (j, b)) (by rw [hv']) _).trans ?_
    rw [hv']
  have hwv : |w * s * v| ≤ r / 32 := by
    have h1 := ht.ends (j, b)
    rw [hv'] at h1
    have h2 := abs_le.2 hs
    rw [mul_right_comm, abs_mul, abs_of_pos (mul_pos ht.pos hv)]
    nlinarith [mul_pos ht.pos hv]
  rcases mem_support_cases h (γ.endPoint_mem_support (j, b)) with hK | ⟨p, hpS, e'⟩
  · refine .inr fun hedge => ?_
    rw [hR] at hedge ⊢
    have h1 : (γ.endPoint (j, b)).proj.2 ∉ Ioo (c - r) (c + r) := hg _ hK hedge
    rw [abs_div, abs_of_pos hr, le_div_iff₀ hr]
    have h2 : r ≤ |(γ.endPoint (j, b)).proj.2 - c| := by
      by_contra hn
      obtain ⟨h3, h4⟩ := abs_lt.1 (not_le.1 hn)
      exact h1 ⟨by linarith, by linarith⟩
    have h5 := abs_sub_abs_le_abs_sub ((γ.endPoint (j, b)).proj.2 - c) (-(w * s * v))
    rw [abs_neg, show (γ.endPoint (j, b)).proj.2 - c - -(w * s * v) =
      (γ.endPoint (j, b)).proj.2 + w * s * v - c by ring] at h5
    show 31 / 32 * r ≤ |(γ.endPoint (j, b)).proj.2 + w * s * v - c|
    linarith
  · refine .inl ⟨p, hpS, ?_, s, hs, congrArg (fun x => R x (w * s)) e'.symm⟩
    have hb' : (𝓡∂ 2).IsBoundaryPoint (ψ (halfPlanePoint p)) := by
      have := γ.isTangleBand.end_boundary j b
      rwa [show (γ.arc j (endTime b)).proj.1 = ψ (halfPlanePoint p) from
        congrArg (fun x : FramedPoint F => x.proj.1) e'] at this
    have h0 : max (p 0) 0 = 0 := hψ.zero_of_isBoundaryPoint hb'
    rwa [max_eq_left hpS.2.1] at h0

/-- The heights of the flattened bands at the ends in the column. -/
theorem IsThin.flattened_end (ht : IsThin R r w γ) (hf : IsFlattening ψ c r w f)
    (hS : IsFlatModel S) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ S ∩ halfBox) (h0 : p 0 = 0)
    (u : ℝ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : f u (R (colFrame ψ c r p) (w * s)) =
      c + r * (-(p 1) + w * s - u * (5 / 16 - p 1 - 4 * w * (1 / 2 - 2 * p 1))) := by
  rw [ht.flattened_colFrame hf hS hp u hs, flatDrop, h0,
    Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.one_of_one_le (by norm_num)]
  ring

/-- Flattening does not move the other boundary points. -/
theorem IsFlattening.eq_of_boundary (hf : IsFlattening ψ c r w f)
    (hψ : IsPositiveHalfPlaneChart o ψ) (hr : 0 < r) {q : F × ℝ} (hb : q.1 ∈ (𝓡∂ 2).boundary F)
    (h : SameBoundaryEdge (ψ (halfPlanePoint 0)) q.1 → 31 / 32 ≤ |(q.2 - c) / r|) (u : ℝ) :
    f u q = q.2 := by
  by_cases hq : q.1 ∈ range ψ
  · obtain ⟨p, hp⟩ := hq
    have h1 := hf.far u q.1 _ (h (hp ▸ hψ.sameBoundaryEdge (max_self 0)
      (hψ.zero_of_isBoundaryPoint (hp ▸ hb))))
    rwa [mul_div_cancel₀ _ hr.ne', add_sub_cancel] at h1
  · exact hf.off u q hq

/-- Different ends in the column stay at different heights. -/
theorem IsThin.eq_of_flattened_eq (ht : IsThin R r w γ) (hf : IsFlattening ψ c r w f) (hr : 0 < r)
    (hS : IsFlatModel S) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {p q : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ S ∩ halfBox) (hp0 : p 0 = 0) (hq : q ∈ S ∩ halfBox) (hq0 : q 0 = 0) {s t : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) (ht' : t ∈ Icc (-1 : ℝ) 1)
    (e : f u (R (colFrame ψ c r p) (w * s)) = f u (R (colFrame ψ c r q) (w * t))) :
    R (colFrame ψ c r p) (w * s) = R (colFrame ψ c r q) (w * t) := by
  rw [ht.flattened_end hf hS hp hp0 u hs, ht.flattened_end hf hS hq hq0 u ht'] at e
  replace e := mul_left_cancel₀ hr.ne' (add_left_cancel e)
  have hw := ht.pos
  have hw' := ht.le
  have hpos : 0 < (1 - u) * (1 / 2 - 2 * w) + 2 * (u * w) := by
    rcases hu.2.eq_or_lt with rfl | h
    · linarith
    · nlinarith [mul_nonneg hu.1 hw.le, mul_pos (sub_pos.2 h) (show 0 < 1 / 2 - 2 * w by linarith)]
  have h1 : ∀ {a}, a ∈ Icc (-1 : ℝ) 1 → -w ≤ w * a ∧ w * a ≤ w := fun ha =>
    ⟨by nlinarith [ha.1], by nlinarith [ha.2]⟩
  have h2 := h1 hs
  have h3 := h1 ht'
  have key : p 1 = q 1 := by
    rcases hS.edge p hp.1 hp0 with h | h <;> rcases hS.edge q hq.1 hq0 with h' | h' <;>
      rw [h, h'] at e ⊢ <;> exfalso <;> nlinarith
  rw [key] at e
  rw [ht.apply_colFrame hS hp.1, ht.apply_colFrame hS hq.1, show w * s = w * t by linarith, key,
    show halfPlanePoint p = halfPlanePoint q from halfPlane_ext
      (congrArg (max · 0) (hp0.trans hq0.symm)) key]

/-- **Flattened bands** are the bands of a tangle. -/
theorem IsThin.isTangleParam (ht : IsThin R r w γ) (hψ : IsPositiveHalfPlaneChart o ψ) (hr : 0 < r)
    (hg : IsHeightGap (ψ (halfPlanePoint 0)) c r K)
    (h : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E S e γ) (hS : IsFlatModel S)
    (hf : IsFlattening ψ c r w f) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F)
      (fun i x => ((pointBands R w γ.loop i x).1, f u (pointBands R w γ.loop i x)))
      fun j x => ((pointBands R w γ.arc j x).1, f u (pointBands R w γ.arc j x)) := by
  refine ht.param.comp_heightChange (hf.smooth.comp (contMDiff_const.prodMk contMDiff_id))
    (hf.deriv_pos u hu) fun p hp q hq hpb hqb hpq e => ?_
  -- an end in the column and one of the others
  have hne : ∀ p₁ ∈ S ∩ halfBox, p₁ 0 = 0 → ∀ s ∈ Icc (-1 : ℝ) 1, ∀ q : F × ℝ,
      q.1 ∈ (𝓡∂ 2).boundary F → connectedComponentIn ((𝓡∂ 2).boundary F)
        (R (colFrame ψ c r p₁) (w * s)).1 = connectedComponentIn ((𝓡∂ 2).boundary F) q.1 →
      (SameBoundaryEdge (ψ (halfPlanePoint 0)) q.1 → 31 / 32 ≤ |(q.2 - c) / r|) →
      f u (R (colFrame ψ c r p₁) (w * s)) ≠ f u q := by
    intro p₁ hp₁ h0 s hs q hqb hpq hq e
    have hedge : SameBoundaryEdge (ψ (halfPlanePoint 0)) q.1 := by
      have h1 := hψ.sameBoundaryEdge (p := halfPlanePoint 0) (q := halfPlanePoint p₁) (max_self 0)
        ((congrArg (max · 0) h0).trans (max_self 0))
      rw [ht.apply_colFrame hS hp₁.1, ← connectedComponentIn_eq h1] at hpq
      exact hpq.superset (mem_connectedComponentIn hqb)
    rw [hf.eq_of_boundary hψ hr hqb hq, ht.flattened_end hf hS hp₁ h0 u hs] at e
    have h2 := hq hedge
    rw [← e, add_sub_cancel_left, mul_div_cancel_left₀ _ hr.ne'] at h2
    refine h2.not_gt (abs_lt.2 ?_)
    have hws := abs_le.1 (ht.abs_mul_le hs)
    have huw := mul_nonneg hu.1 ht.pos.le
    rcases hS.edge p₁ hp₁.1 h0 with h | h <;> rw [h] <;> constructor <;>
      nlinarith [hu.1, hu.2, ht.le]
  rcases ht.boundary_cases hψ hr hg h hp hpb with ⟨p₁, hp₁, h0, s, hs, rfl⟩ | hp' <;>
    rcases ht.boundary_cases hψ hr hg h hq hqb with ⟨q₁, hq₁, k0, t, ht', rfl⟩ | hq'
  · exact ht.eq_of_flattened_eq hf hr hS hu hp₁ h0 hq₁ k0 hs ht' e
  · exact absurd e (hne p₁ hp₁ h0 s hs q hqb hpq hq')
  · exact absurd e.symm (hne q₁ hq₁ k0 t ht' p hpb hpq.symm hp')
  · rw [hf.eq_of_boundary hψ hr hpb hp', hf.eq_of_boundary hψ hr hqb hq'] at e
    exact ht.param.2.2.2 p hp q hq (KRel.mem_boundary_prod_line_iff.2 hpb)
      (KRel.mem_boundary_prod_line_iff.2 hqb) hpq e

/-- The flattened curve across the framed point `x`. -/
def flatLine (R : FramedPoint F → ℝ → F × ℝ) (f : ℝ → F × ℝ → ℝ) (w : ℝ) (x : FramedPoint F)
    (s : ℝ) : F × ℝ := ((R x (w * s)).1, f 1 (R x (w * s)))

/-- **The flattened tangle** is in the class of the curves. -/
theorem IsThin.exists_flattened [T2Space F] {o : Manifold.Orientation (𝓡∂ 2) F}
    (ht : IsThin R r w γ) (hψ : IsPositiveHalfPlaneChart o.toOther ψ) (hr : 0 < r)
    (hg : IsHeightGap (ψ (halfPlanePoint 0)) c r K)
    (h : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E S e γ) (hS : IsFlatModel S)
    (hf : IsFlattening ψ c r w f) : ∃ T : StatedSurfaceTangle (𝓡∂ 2) F,
      tangleClassEquiv o (Quot.mk _ T) = Canon.Skein.TangleClass.mk γ ∧
      T.1.1 = {y | ∃ x ∈ γ.support, ∃ s ∈ Icc (-1 : ℝ) 1, flatLine R f w x s = y} ∧
      ∀ ε, T.1.2 ε = {y | ∃ x ∈ γ.support, (x.proj, ε) ∈ γ.statedEnds ∧
        ∃ s ∈ Icc (-1 : ℝ) 1, flatLine R f w x s = y} := by
  have hT := fun u hu => ht.isTangleParam hψ hr hg h hS hf (u := u) hu
  refine ⟨StatedTangle.ofParam (hT 1 (right_mem_Icc.2 zero_le_one)) fun j b => γ.state (j, b),
    ?_, (TangleStack.bandSystemSet_comp (fun q : F × ℝ => (q.1, f 1 q)) _ _).trans ?_, fun ε =>
    (TangleStack.bandEnds_comp (fun q : F × ℝ => (q.1, f 1 q)) (pointBands R w γ.arc)
      (fun j b => γ.state (j, b)) ε).trans ?_⟩
  · rw [← tangleClassEquiv_mk o (T := StatedTangle.ofParam ht.param fun j b => γ.state (j, b))
      ⟨_, _, ht.param, ht.along, rfl⟩]
    exact congrArg _ (Quot.sound (ht.param.isotopicB_comp (Φ := fun u q => (q.1, f u q))
      ((contMDiff_fst.comp contMDiff_snd).prodMk hf.smooth)
      (funext fun q => Prod.ext rfl (hf.zero q)) hT _)).symm
  · rw [bandSystemSet_pointBands]
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, s, hs, rfl⟩, rfl⟩
      exact ⟨x, hx, s, hs, rfl⟩
    · rintro ⟨x, hx, s, hs, rfl⟩
      exact ⟨_, ⟨x, hx, s, hs, rfl⟩, rfl⟩
  · rw [bandEnds_pointBands]
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, he, s, hs, rfl⟩, rfl⟩
      exact ⟨x, hx, he, s, hs, rfl⟩
    · rintro ⟨x, hx, he, s, hs, rfl⟩
      exact ⟨_, ⟨x, hx, he, s, hs, rfl⟩, rfl⟩

end Links5
