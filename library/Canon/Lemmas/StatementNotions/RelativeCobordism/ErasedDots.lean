/-
The framed tangle of a Kirby tangle without its dots.
-/
import Canon.Lemmas.Tangle.FramedProductIsotopy
import Canon.Lemmas.Tangle.Ribbon.BlackboardClasses
import Canon.StatementNotions.ErasedDots

/-!
# Kirby tangles without their dots

Erasing the dots takes stacked and juxtaposed Kirby tangles to stacked and juxtaposed framed
tangles, and smooth families of Kirby tangles to smooth families of framed tangles.

## Main results

* `StatementNotions.KirbyTangle.isProduct_eraseDots`, `StatementNotions.KirbyTangle.isTensor_eraseDots`.
* `StatementNotions.KirbyTangle.isSmoothFamily_eraseDots`.
-/

open Metric Set TangleB
open scoped Real ContDiff

noncomputable section

namespace StatementNotions

variable {a c m a₁ c₁ m₁ a₂ c₂ m₂ : ℕ} {Δ : Fin m → ℂ → ℝ × ℝ × ℝ}

/-- The boundary circle of the disk `f`, with the positive multiples of its velocity. -/
def boundaryRays (f : ℂ → ℝ × ℝ × ℝ) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {q | ∃ t k : ℝ, 0 < k ∧ q = (f (circleMap 0 1 (2 * π * t)),
    k • deriv (fun t : ℝ => f (circleMap 0 1 (2 * π * t))) t)}

/-- The boundary circle of the disk `f`, with the framing along the disk. -/
def boundaryFrames (f : ℂ → ℝ × ℝ × ℝ) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {q | ∃ t : ℝ, q = (f (circleMap 0 1 (2 * π * t)),
    fderiv ℝ f (circleMap 0 1 (2 * π * t)) (circleMap 0 1 (2 * π * t)))}

theorem boundaryRays_add (f : ℂ → ℝ × ℝ × ℝ) (p : ℝ × ℝ × ℝ) :
    boundaryRays (fun w => f w + p) = (fun q => (q.1 + p, q.2)) '' boundaryRays f := by
  ext q
  constructor
  · rintro ⟨t, k, hk, rfl⟩
    exact ⟨_, ⟨t, k, hk, rfl⟩, by simp only [deriv_add_const]⟩
  · rintro ⟨_, ⟨t, k, hk, rfl⟩, rfl⟩
    exact ⟨t, k, hk, by simp only [deriv_add_const]⟩

theorem boundaryFrames_add (f : ℂ → ℝ × ℝ × ℝ) (p : ℝ × ℝ × ℝ) :
    boundaryFrames (fun w => f w + p) = (fun q => (q.1 + p, q.2)) '' boundaryFrames f := by
  ext q
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨t, rfl⟩, by simp only [fderiv_add_const]⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, by simp only [fderiv_add_const]⟩

theorem orientedCarrier_withBoundaries (T : FramedTangleB a c)
    (h : AreSpanningDisks T.toTangleB Δ) :
    (withBoundaries T h).orientedCarrier = T.orientedCarrier ∪ ⋃ f ∈ range Δ, boundaryRays f := by
  ext q
  simp only [biUnion_range, mem_union, mem_iUnion]
  constructor
  · rintro (hq | ⟨j, t, k, hk, rfl⟩)
    · exact Or.inl (Or.inl hq)
    · induction j using Fin.addCases with
      | left j => exact Or.inl (Or.inr ⟨j, t, k, hk, by simp [withBoundaries]⟩)
      | right j => exact Or.inr ⟨j, t, k, hk, by simp [withBoundaries]⟩
  · rintro ((hq | ⟨j, t, k, hk, rfl⟩) | ⟨j, t, k, hk, rfl⟩)
    · exact Or.inl hq
    · exact Or.inr ⟨Fin.castAdd m j, t, k, hk, by simp [withBoundaries]⟩
    · exact Or.inr ⟨Fin.natAdd c j, t, k, hk, by simp [withBoundaries]⟩

theorem framing_withBoundaries (T : FramedTangleB a c) (h : AreSpanningDisks T.toTangleB Δ) :
    (withBoundaries T h).framing = T.framing ∪ ⋃ f ∈ range Δ, boundaryFrames f := by
  ext q
  simp only [biUnion_range, mem_union, mem_iUnion]
  constructor
  · rintro (hq | ⟨j, t, rfl⟩)
    · exact Or.inl (Or.inl hq)
    · induction j using Fin.addCases with
      | left j => exact Or.inl (Or.inr ⟨j, t, by simp [withBoundaries]⟩)
      | right j => exact Or.inr ⟨j, t, by simp [withBoundaries]⟩
  · rintro ((hq | ⟨j, t, rfl⟩) | ⟨j, t, rfl⟩)
    · exact Or.inl hq
    · exact Or.inr ⟨Fin.castAdd m j, t, by simp [withBoundaries]⟩
    · exact Or.inr ⟨Fin.natAdd c j, t, by simp [withBoundaries]⟩

/-- The derivative of a disk in a rescaled box. -/
theorem fderiv_rescaled {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    {D : ℂ → ℝ × ℝ × ℝ} (hD : Differentiable ℝ D) (w u : ℂ) :
    fderiv ℝ (fun w => (f (D w).1, (D w).2.1, g (D w).2.2)) w u =
      (deriv f (D w).1 * (fderiv ℝ D w u).1, (fderiv ℝ D w u).2.1,
        deriv g (D w).2.2 * (fderiv ℝ D w u).2.2) := by
  have h := (hD w).hasFDerivAt
  have h1 := (hf (D w).1).hasDerivAt.comp_hasFDerivAt w h.fst
  have h2 := (hg (D w).2.2).hasDerivAt.comp_hasFDerivAt w h.snd.snd
  exact DFunLike.congr_fun (h1.prodMk (h.snd.fst.prodMk h2)).fderiv u

/-- The boundary circle of a spanning disk lies strictly between the bottom and the top. -/
theorem AreSpanningDisks.height_mem {T : TangleB a c} (h : AreSpanningDisks T Δ)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ ⋃ f ∈ range Δ, boundaryRays f) :
    0 < q.1.2.2 ∧ q.1.2.2 < T.height := by
  simp only [biUnion_range, mem_iUnion] at hq
  obtain ⟨i, t, k, -, rfl⟩ := hq
  exact (h.2.2.1 i _ (circleMap_mem_closedBall_one t)).2.2.2.2.2

namespace KirbyTangle

variable {K₁ : KirbyTangle a₁ c₁ m₁} {K₂ : KirbyTangle a₂ c₂ m₂} {K : KirbyTangle a c m}

/-- Stacked Kirby tangles are stacked without their dots. -/
theorem isProduct_eraseDots (h : K₂.toTangleB.IsProduct K₁.toTangleB K.toTangleB)
    (hd : range K.disk = range K₁.disk ∪
      (fun Δ w => Δ w + (0, 0, K₁.height)) '' range K₂.disk) :
    K₂.eraseDots.IsProduct K₁.eraseDots K.eraseDots := by
  have hf := ((FramedTangleB.isProduct_iff_of_isBlackboard K₂.isBlackboard K₁.isBlackboard
    K.isBlackboard).2 h).2
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨⟨h1, h2, h3, fun x v => ?_, ?_⟩, ?_⟩
  · simp only [eraseDots, orientedCarrier_withBoundaries, mem_union]
    refine or_congr (h4 x v) (iff_of_false (fun e => ?_) fun e => ?_)
    · exact lt_irrefl _ (K₂.areSpanningDisks.height_mem e).1
    · exact lt_irrefl _ (K₁.areSpanningDisks.height_mem e).2
  · simp only [eraseDots, orientedCarrier_withBoundaries, hd, h5, biUnion_union, biUnion_image,
      boundaryRays_add, image_union, image_iUnion₂]
    exact union_union_union_comm _ _ _ _
  · simp only [eraseDots, framing_withBoundaries, hd, hf, biUnion_union, biUnion_image,
      boundaryFrames_add, image_union, image_iUnion₂]
    exact union_union_union_comm _ _ _ _

/-- Kirby tangles side by side are side by side without their dots. -/
theorem isTensor_eraseDots (h : K₁.toTangleB.IsTensor K₂.toTangleB K.toTangleB)
    (hd : range K.disk = range K₁.disk ∪
      (fun Δ w => Δ w + (K₁.width, 0, 0)) '' range K₂.disk) :
    K₁.eraseDots.IsTensor K₂.eraseDots K.eraseDots := by
  have hf := ((FramedTangleB.isTensor_iff_of_isBlackboard K₁.isBlackboard K₂.isBlackboard
    K.isBlackboard).2 h).2
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨⟨h1, h2, h3, ?_⟩, ?_⟩
  · simp only [eraseDots, orientedCarrier_withBoundaries, hd, h4, biUnion_union, biUnion_image,
      boundaryRays_add, image_union, image_iUnion₂]
    exact union_union_union_comm _ _ _ _
  · simp only [eraseDots, framing_withBoundaries, hd, hf, biUnion_union, biUnion_image,
      boundaryFrames_add, image_union, image_iUnion₂]
    exact union_union_union_comm _ _ _ _

/-- A Kirby tangle without dotted unknots is itself without its dots. -/
theorem isReparam_eraseDots (K : KirbyTangle a c 0) :
    K.toFramedTangleB.IsReparam K.eraseDots :=
  FramedTangleB.isReparam_of_orientedCarrier_eq_of_framing_eq rfl rfl
    (by simp [eraseDots, orientedCarrier_withBoundaries])
    (by simp [eraseDots, framing_withBoundaries])

variable {K' : KirbyTangle a c m}

/-- Kirby tangles which differ by the numbering and the parametrisation of their components do so
without their dots. -/
theorem isReparam_eraseDots_of_isReparam (h : K.toFramedTangleB.IsReparam K'.toFramedTangleB)
    (hd : range K.disk = range K'.disk) : K.eraseDots.IsReparam K'.eraseDots :=
  FramedTangleB.isReparam_of_orientedCarrier_eq_of_framing_eq h.toTangleB.width_eq
    h.toTangleB.height_eq
    (by simp only [eraseDots, orientedCarrier_withBoundaries, hd, h.toTangleB.orientedCarrier_eq])
    (by simp only [eraseDots, framing_withBoundaries, hd, h.framing_eq])

/-- A smooth family of Kirby tangles is a smooth family without the dots. -/
theorem isSmoothFamily_eraseDots {T : ℝ → KirbyTangle a c m}
    (hT : FramedTangleB.IsSmoothFamily fun s => (T s).toFramedTangleB)
    (hd : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℂ => (T p.1).disk i p.2) :
    FramedTangleB.IsSmoothFamily fun s => (T s).eraseDots := by
  have hr : ContDiff ℝ ∞ fun p : ℝ × ℝ => circleMap 0 1 (2 * π * p.2) :=
    contDiff_circleMap_two_pi.comp contDiff_snd
  refine ⟨⟨hT.1.1, hT.1.2.1, hT.1.2.2.1, fun j => ?_⟩, hT.2.1, fun j => ?_⟩
  · induction j using Fin.addCases with
    | left j => simpa [eraseDots, withBoundaries] using hT.1.2.2.2 j
    | right j =>
      simp only [eraseDots, withBoundaries, Fin.append_right]
      exact (hd j).comp (contDiff_fst.prodMk hr)
  · induction j using Fin.addCases with
    | left j => simpa [eraseDots, withBoundaries] using hT.2.2 j
    | right j =>
      simp only [eraseDots, withBoundaries, Fin.append_right]
      refine ContDiff.clm_apply ?_ hr
      exact ContDiff.fderiv (f := fun p : ℝ × ℝ => (T p.1).disk j) (n := ∞) (m := ∞)
        ((hd j).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) hr (by simp)

end KirbyTangle

end StatementNotions

end
