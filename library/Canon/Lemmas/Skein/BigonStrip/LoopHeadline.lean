/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonStrip.Move
import Canon.Lemmas.Skein.BigonStrip.AffineChart
import Canon.Lemmas.Skein.BigonStrip.AffineCores
import Canon.Lemmas.Skein.BigonStrip.BoxModelsLoop
import Canon.Lemmas.Skein.BigonStrip.LoopParam
import Canon.Lemmas.Skein.BigonStrip.StdCores
import Canon.Lemmas.Skein.BigonPictureScaleRing
import Canon.Lemmas.Skein.BigonBoxValue

/-!
# The pictures of a trivial loop beside a tangle of the strip

A stated tangle `T` of the thickened strip and its union `T'` with a trivial loop have pictures
in the box, with the values of a bracket: a framed tangle `B` with a chart whose column is free,
and for every scale `u` a framed tangle which is `B` off the column over the square of half side
`2 u` and the circle of radius `u` inside the column.

The loop is the standing cylinder of its ball (`Skein.Bigon.exists_param_loop_standing`); one
interior diffeotopy makes the ball affine with a column free of the cores of `T`
(`Skein.Bigon.exists_diffeotopy_affine_cores`); the box models of the moved tangles
(`Skein.Bigon.exists_boxModels_loop`) are exact pictures in the chart of the affine ball
(`Skein.Bigon.isExactPictureOn_of_affine`), and the circle is scaled in the chart
(`Skein.Bigon.exists_ring_scale`).

## Main statements

* `Skein.Bigon.exists_loopPicture`: the pictures of a union with a trivial loop.
-/

open scoped Manifold ContDiff
open Set Skein.KRel

noncomputable section

namespace Skein

namespace Bigon

/-- Composing an appended family of bands with a map. -/
private theorem comp_append {M N : Type*} (F : M → N) {n k : ℕ} (c : Fin n → ℝ × ℝ → M)
    (d : Fin k → ℝ × ℝ → M) :
    (fun i => F ∘ Fin.append c d i) = Fin.append (fun i => F ∘ c i) fun i => F ∘ d i := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left, Fin.append_left]
  · rw [Fin.append_right, Fin.append_right]

/-- The core of the standard flat annulus lies over the square of half side `5/2` of the
coordinates of the chart. -/
private theorem abs_le_of_mem_loopCore {x : ℝ × ℝ × ℝ} (hx : x ∈ FramedTangleB.loopCore) :
    |x.2.1 - x.1| ≤ 5 / 2 ∧ |x.1 + x.2.1| ≤ 5 / 2 := by
  have h2 : x.1 * x.1 + x.2.1 * x.2.1 = 9 / 4 := hx.2
  constructor
  · exact abs_le.2 ⟨by nlinarith [sq_nonneg (x.2.1 + x.1), sq_nonneg (x.2.1 - x.1 + 5 / 2)],
      by nlinarith [sq_nonneg (x.2.1 + x.1), sq_nonneg (x.2.1 - x.1 - 5 / 2)]⟩
  · exact abs_le.2 ⟨by nlinarith [sq_nonneg (x.2.1 - x.1), sq_nonneg (x.1 + x.2.1 + 5 / 2)],
      by nlinarith [sq_nonneg (x.2.1 - x.1), sq_nonneg (x.1 + x.2.1 - 5 / 2)]⟩

/-- The chart of an affine ball leaves room above it in the box of height `1`. -/
private theorem IsAffineBall.room {x₀ y₀ h₀ ρ : ℝ}
    {φ : EuclideanSpace ℝ (Fin 3) → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (haff : IsAffineBall x₀ y₀ h₀ ρ φ) : (x₀ + 1) / 3 + 7 / 2 * (ρ / 3) < 1 := by
  have hq : ∀ k, |(!₂[(3 : ℝ), 3, 0] : EuclideanSpace ℝ (Fin 3)) k| ≤ 3 := by
    intro k
    fin_cases k <;> simp
  have h1 := (haff.2 _ hq).1
  have h2 : ((φ !₂[(3 : ℝ), 3, 0]).1.1 : ℝ) ≤ 1 := (φ _).1.1.2.2
  have h3 : (!₂[(3 : ℝ), 3, 0] : EuclideanSpace ℝ (Fin 3)) 0 = 3 := rfl
  have h4 : (!₂[(3 : ℝ), 3, 0] : EuclideanSpace ℝ (Fin 3)) 1 = 3 := rfl
  rw [h1, h3, h4] at h2
  linarith [haff.1]

variable {R : Type*} [CommRing R] {w : Rˣ} {b : Bool}
  {kb : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) → R}

/-- **The pictures of a trivial loop.**  A stated tangle `T` of the thickened strip and its union
`T'` with a trivial loop have pictures in the box with the values of a bracket, for one pair of
words: a framed tangle `B` and a picture chart, with room above it, whose column over the square
of half side `5/2` is free of `B`; and for every scale `u ∈ (0, 1]` a framed tangle which is the
circle of radius `u` over that square and is `B` off the column over the square of half side
`2 u`. -/
theorem exists_loopPicture (hkb : IsBracket w b kb)
    {T T' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    (h : StatedTangle.IsTrivialLoopUnion orientation T T') :
    ∃ (s t : List ℤˣ) (f g : ℝ → ℝ) (Z₀ κ : ℝ) (a c : ℕ) (B : FramedTangleB a c),
      IsPictureChart B.width B.height f g Z₀ κ ∧ Z₀ + 7 / 2 * κ < B.height ∧
      kb T = boxValue w b B s t ∧
      (∀ x ∈ B.framing, x.1 ∉ pictureColumn f Z₀ κ (5 / 2)) ∧
      ∀ u ∈ Ioc (0 : ℝ) 1, ∃ (a' c' : ℕ) (B' : FramedTangleB a' c'),
        kb T' = boxValue w b B' s t ∧ IsPictureOn f g Z₀ κ (5 / 2) (ringCore u) B' ∧
          EqOff B B' (pictureColumn f Z₀ κ (2 * u)) := by
  obtain ⟨φ₀, hφ₀, hdisjT, hT'₀, he₀⟩ := h
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- a parametrisation of the tangle, and the loop as a standing cylinder
  obtain ⟨n, m, c₀, a₀, σ, hc₀, hc₀', eT, hiso₀⟩ :=
    exists_param_loop_standing hφ₀ hdisjT hT'₀ he₀
  have hdisj₀ : Disjoint (φ₀ '' standardBall) (bandSystemSet c₀ a₀) := by
    rw [eT] at hdisjT
    exact hdisjT
  -- the ball of the loop is made affine, with a column free of the cores of the tangle
  have hcoremem : ∀ (x : Fin n ⊕ Fin m), ∀ s ∈ coreDom (n := n) (m := m) x,
      core c₀ a₀ x s ∈ bandSystemSet c₀ a₀ := by
    rintro (i | j) s hs
    · exact core_mem_bandSystemSet c₀ a₀ (Sum.inl i) hs
    · exact core_mem_bandSystemSet c₀ a₀ (Sum.inr j) hs
  obtain ⟨Θ, x₀, y₀, h₀, ρ, hΘ, hφ, haff, hfree₀⟩ :=
    exists_diffeotopy_affine_cores (ι := Unit) (n := fun _ => n) (m := fun _ => m)
      (c := fun _ => c₀) (a := fun _ => a₀) (fun _ => hc₀) hφ₀
      (fun _ x s hs q hq hcq => absurd (hcoremem x s hs)
        (disjoint_left.1 hdisj₀ (hcq ▸ mem_image_of_mem φ₀ hq)))
  have hinj : Function.Injective (Θ 1) := hΘ.injective 1 h11
  -- the parametrisations after the diffeotopy
  have hc := hc₀.comp_diffeotopy hΘ h11
  have hc₁ := hc₀'.comp_diffeotopy hΘ h11
  have happ : (fun i => Θ 1 ∘ Fin.append c₀ (fun _ : Fin 1 => φ₀ ∘ tiltedBand (Real.pi / 2)) i) =
      Fin.append (fun i => Θ 1 ∘ c₀ i) fun _ : Fin 1 => (Θ 1 ∘ φ₀) ∘ tiltedBand (Real.pi / 2) :=
    comp_append (Θ 1) c₀ _
  have hc' := happ ▸ hc₁
  have hdisj : Disjoint ((Θ 1 ∘ φ₀) '' standardBall)
      (bandSystemSet (fun i => Θ 1 ∘ c₀ i) (fun j => Θ 1 ∘ a₀ j)) := by
    rw [TangleStack.bandSystemSet_comp, image_comp]
    exact (disjoint_image_iff hinj).2 hdisj₀
  obtain ⟨s, t, ξ, B, B', -, hball, hBw, hBh, hB'w, hB'h, hv, hv', hBfree, hpic', hout, hmid,
    hmid'⟩ := exists_boxModels_loop hkb hφ hc hc' hdisj (σ := σ)
  -- the values of the bracket
  have hkbT : kb T = boxValue w b B s t := by
    rw [eT, hkb.1 _ _ (isotopicB_ofParam_comp_diffeotopy hΘ hc₀ σ), hv]
  have hkbT' : kb T' = boxValue w b B' s t := by
    rw [hkb.1 _ _ hiso₀, hkb.1 _ _ (isotopicB_ofParam_comp_diffeotopy hΘ hc₀' σ), ← hv']
    congr 1
    exact Subtype.ext (by rw [StatedTangle.ofParam_val, StatedTangle.ofParam_val, happ])
  -- the cores of the tangle after the diffeotopy, and their free column
  have hcore : ∀ (x : Fin n ⊕ Fin m) (s : ℝ),
      core (fun i => Θ 1 ∘ c₀ i) (fun j => Θ 1 ∘ a₀ j) x s = Θ 1 (core c₀ a₀ x s) := by
    intro x s
    cases x <;> rfl
  have hfree : ∀ p ∈ {p | ∃ x, ∃ s ∈ coreDom (n := n) (m := m) x,
        p = core (fun i => Θ 1 ∘ c₀ i) (fun j => Θ 1 ∘ a₀ j) x s},
      |(p.1.1 : ℝ) - x₀| ≤ 5 / 2 * ρ → |p.1.2 - y₀| ≤ 5 / 2 * ρ →
      p ∈ (Θ 1 ∘ φ₀) '' standardBall := by
    rintro p ⟨x, s, hs, rfl⟩ hx hy
    rw [hcore] at hx hy ⊢
    obtain ⟨q, hq, hq'⟩ := hfree₀ () x s hs hx hy
    exact ⟨q, hq, by rw [← hq']; rfl⟩
  have hfree' : ∀ p ∈ {p | ∃ x, ∃ s ∈ coreDom (n := n) (m := m) x,
        p = core (fun i => Θ 1 ∘ c₀ i) (fun j => Θ 1 ∘ a₀ j) x s} ∪
        {p | ∃ x : EuclideanSpace ℝ (Fin 3), (∀ i, |x i| ≤ 2) ∧ p = (Θ 1 ∘ φ₀) x},
      |(p.1.1 : ℝ) - x₀| ≤ 5 / 2 * ρ → |p.1.2 - y₀| ≤ 5 / 2 * ρ →
      p ∈ (Θ 1 ∘ φ₀) '' standardBall := by
    rintro p (hp | ⟨x, hx, rfl⟩) hx' hy'
    · exact hfree p hp hx' hy'
    · exact ⟨x, fun i => (hx i).trans (by norm_num), rfl⟩
  have hmidT : ∀ q ∈ B.framing, 1 / 3 + ξ / 3 ≤ q.1.2.2 → q.1.2.2 ≤ 2 / 3 - ξ / 3 →
      ∃ p ∈ {p | ∃ x, ∃ s ∈ coreDom (n := n) (m := m) x,
        p = core (fun i => Θ 1 ∘ c₀ i) (fun j => Θ 1 ∘ a₀ j) x s},
        q.1 = boxMap (collarPt p) := by
    intro q hq h1 h2
    obtain ⟨x, s, hs, hqx⟩ := hmid q hq h1 h2
    exact ⟨_, ⟨x, s, hs, rfl⟩, hqx⟩
  have hmidT' : ∀ q ∈ B'.framing, 1 / 3 + ξ / 3 ≤ q.1.2.2 → q.1.2.2 ≤ 2 / 3 - ξ / 3 →
      ∃ p ∈ {p | ∃ x, ∃ s ∈ coreDom (n := n) (m := m) x,
        p = core (fun i => Θ 1 ∘ c₀ i) (fun j => Θ 1 ∘ a₀ j) x s} ∪
        {p | ∃ x : EuclideanSpace ℝ (Fin 3), (∀ i, |x i| ≤ 2) ∧ p = (Θ 1 ∘ φ₀) x},
        q.1 = boxMap (collarPt p) := by
    intro q hq h1 h2
    rcases hmid' q hq h1 h2 with ⟨x, s, hs, hqx⟩ | ⟨x, hx, hqx⟩
    · exact ⟨_, Or.inl ⟨x, s, hs, rfl⟩, hqx⟩
    · exact ⟨_, Or.inr ⟨x, hx, rfl⟩, hqx⟩
  -- the exact pictures in the chart of the affine ball
  have hpic : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
      q.1 ∈ boxChart (Θ 1 ∘ φ₀) '' FramedTangleB.pictureCube →
      (q ∈ B.framing ↔ ∃ x ∈ (∅ : Set (ℝ × ℝ × ℝ)) ∩ FramedTangleB.pictureCube,
        q = (boxChart (Θ 1 ∘ φ₀) x,
          (1 / 2 : ℝ) • fderiv ℝ (boxChart (Θ 1 ∘ φ₀)) x (0, 0, 1))) := fun q hq =>
    ⟨fun hqB => absurd hq (hBfree q hqB), fun ⟨x, hx, _⟩ => absurd hx.1 (notMem_empty x)⟩
  have hex : IsExactPictureOn (affF y₀ ρ) (affG h₀ ρ) ((x₀ + 1) / 3) (ρ / 3) (1 / 2)
      (boxRot '' (∅ : Set (ℝ × ℝ × ℝ))) B :=
    isExactPictureOn_of_affine hφ haff hball (fun x hx => absurd hx (notMem_empty x)) hpic
      hmidT hfree
  have hex' : IsExactPictureOn (affF y₀ ρ) (affG h₀ ρ) ((x₀ + 1) / 3) (ρ / 3) (1 / 2)
      (boxRot '' FramedTangleB.loopCore) B' :=
    isExactPictureOn_of_affine hφ haff hball
      (fun x hx => by rw [show x.2.2 = 0 from hx.1]; norm_num) hpic' hmidT' hfree'
  have hcol : ∀ x ∈ B.framing,
      x.1 ∉ pictureColumn (affF y₀ ρ) ((x₀ + 1) / 3) (ρ / 3) (5 / 2) := by
    intro x hx hxc
    obtain ⟨y, hy, -⟩ := (hex x hxc).1 hx
    rw [image_empty] at hy
    exact hy
  have hoff : EqOff B B' (pictureColumn (affF y₀ ρ) ((x₀ + 1) / 3) (ρ / 3) (5 / 2)) :=
    eqOff_of_affine haff (by rw [hBw, hB'w]) (by rw [hBh, hB'h]) hpic hpic' hout fun x _ hx =>
      ⟨fun hx' => absurd hx' (notMem_empty x), fun hx' => absurd (abs_le_of_mem_loopCore hx') hx⟩
  have hcB : IsPictureChart B.width B.height (affF y₀ ρ) (affG h₀ ρ) ((x₀ + 1) / 3)
      (ρ / 3) := by
    rw [hBw, hBh]
    exact isPictureChart_affine haff
  rw [boxRot_image_stdCore.2.2.2] at hex'
  refine ⟨s, t, affF y₀ ρ, affG h₀ ρ, (x₀ + 1) / 3, ρ / 3, _, _, B, hcB, hBh ▸ haff.room, hkbT,
    hcol, fun u hu => ?_⟩
  obtain ⟨B'', hiso₃, hring, hoff'⟩ :=
    exists_ring_scale hcB (by norm_num : (0 : ℝ) < 1 / 2) hcol hex' hoff hu
  refine ⟨_, _, B'', ?_, hring, hoff'⟩
  rw [hkbT']
  exact boxValue_eq_of_freeEndIsotopic w b hiso₃.isotopic.freeEndIsotopic s t

end Bigon

end Skein
