/-
Straight strands of a graph in a square, cut by horizontal lines.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.Defs

/-!
# Straight strands and slabs

A graph in the square that consists of straight strands is cut by horizontal lines into slabs. The
slab between two heights, stretched to the lower half of the square, consists of the pieces of the
strands between these heights.

## Main definitions

* `Links5.StringNet.IsStrand`: a piece of a half-edge is straight in the square.
* `Links5.StringNet.strip`: the slab between two heights as the lower half of the square.
* `Links5.StringNet.IsCut`: the piece of a segment in a slab.

## Main results

* `Links5.StringNet.IsStrand.cut`: a piece of a strand is a strand.
* `Links5.StringNet.isSlab_of_strands`: a slab of a graph that consists of straight strands.
-/

open CategoryTheory MonoidalCategory Set Function Topology

noncomputable section

namespace Links5.StringNet

open Canon (TangleEnd)
open Canon.StringNet (SlicedNet unitSquare BoundaryValue)
open Canon.StringNet.SlicedNet (endSegment Segment PictureVertex squeeze)

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-! ### Straight strands -/

section Strands

variable {B : BoundaryValue S C}

/-- In the square `g` a piece of the half-edge `a` runs straight from `p` to `q`, by the change of
parameter `ψ`. -/
structure IsStrand (G : Canon.StringNet.GraphData B) (g : ℂ → S) (a : TangleEnd (Fin G.numEdges))
    (p q : ℂ) (ψ : ℝ → ℝ) : Prop where
  /-- The parameter increases. -/
  strictMonoOn : StrictMonoOn ψ (Icc 0 1)
  /-- It changes continuously. -/
  continuousOn : ContinuousOn ψ (Icc 0 1)
  /-- It is one of the half-edge. -/
  mapsTo : MapsTo ψ (Icc 0 1) (Icc 0 1)
  /-- The points of the half-edge are those of the segment. -/
  germ_eq : ∀ t ∈ Icc (0 : ℝ) 1, G.germ a (ψ t) = g ((1 - t : ℝ) * p + (t : ℝ) * q)

variable {G : Canon.StringNet.GraphData B} {g : ℂ → S} {a : TangleEnd (Fin G.numEdges)} {p q : ℂ}
  {ψ : ℝ → ℝ}

theorem one_sub_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 1 - t ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [ht.2], by linarith [ht.1]⟩

namespace IsStrand

/-- The strand of the half-edge from the other end. -/
theorem symm (h : IsStrand G g a p q ψ) : IsStrand G g a.flip q p fun t => 1 - ψ (1 - t) where
  strictMonoOn t ht t' ht' htt' := by
    have := h.strictMonoOn (one_sub_mem_Icc ht') (one_sub_mem_Icc ht) (by linarith)
    linarith
  continuousOn := continuousOn_const.sub
    (h.continuousOn.comp (by fun_prop) fun _ => one_sub_mem_Icc)
  mapsTo _ ht := one_sub_mem_Icc (h.mapsTo (one_sub_mem_Icc ht))
  germ_eq t ht := by
    have h1 := h.germ_eq (1 - t) (one_sub_mem_Icc ht)
    obtain ⟨e, _ | _⟩ := a <;>
    simpa [Canon.StringNet.GraphData.germ, TangleEnd.flip, add_comm] using h1

/-- A strand of a graph runs along the segment of a picture. -/
theorem exists_runsAlong (h : IsStrand G g a p q ψ) :
    ∃ φ, G.RunsAlong g (endSegment p q (G.colour a.1, a.2)) a.1 φ ∧
      (ψ 0 = 0 → cond a.2 (φ 0 = 0) (φ 1 = 1)) := by
  obtain ⟨e, _ | _⟩ := a
  · have h' := h.symm
    refine ⟨_, ⟨rfl, h'.strictMonoOn, h'.continuousOn, h'.mapsTo, fun t ht => ?_⟩,
      fun h0 => by simp [h0]⟩
    exact h'.germ_eq t ht
  · exact ⟨ψ, ⟨rfl, h.strictMonoOn, h.continuousOn, h.mapsTo, h.germ_eq⟩, id⟩

end IsStrand

end Strands

/-! ### Slabs -/

/-- The slab above the height `α` of the thickness `β / 2`, as the lower half of the square. -/
def strip (α β : ℝ) (z : ℂ) : ℂ :=
  ⟨z.re, α + β * z.im⟩

theorem strip_zero_one : strip 0 1 = id := by
  funext z
  apply Complex.ext <;> simp [strip]

theorem strip_half : strip (1 / 2) (1 / 2) = squeeze := by
  funext z
  apply Complex.ext
  · rfl
  · simp only [strip, squeeze]
    ring

theorem strip_quarter : strip (3 / 4) (1 / 4) = squeeze ∘ squeeze := by
  funext z
  apply Complex.ext
  · rfl
  · simp only [strip, squeeze, Function.comp_apply]
    ring

theorem strip_mix (α β t : ℝ) (p q : ℂ) : strip α β ((1 - t : ℝ) * p + (t : ℝ) * q) =
    (1 - t : ℝ) * strip α β p + (t : ℝ) * strip α β q := by
  apply Complex.ext
  · simp [strip]
  · simp [strip]
    ring

theorem strip_injective {α β : ℝ} (hβ : 0 < β) : Injective (strip α β) := fun z w h => by
  obtain ⟨h1, h2⟩ := Complex.ext_iff.1 h
  exact Complex.ext h1 (mul_left_cancel₀ hβ.ne' (add_left_cancel h2))

/-- The piece in a slab of the segment from `p` down to `q` is the segment from `p'` to `q'` of the
lower half of the square; it is the piece between the times `t` and `t'`. -/
structure IsCut (α β : ℝ) (p q p' q' : ℂ) (t t' : ℝ) : Prop where
  /-- The slab has a thickness. -/
  pos : 0 < β
  /-- The segment goes down. -/
  im_lt : q.im < p.im
  /-- The piece begins after the segment. -/
  nonneg : 0 ≤ t
  /-- It has a length. -/
  lt : t < t'
  /-- It ends before the segment. -/
  le_one : t' ≤ 1
  /-- The place of its upper end. -/
  upper : strip α β p' = (1 - t : ℝ) * p + (t : ℝ) * q
  /-- The place of its lower end. -/
  lower : strip α β q' = (1 - t' : ℝ) * p + (t' : ℝ) * q
  /-- Its upper end is on the upper line or the upper end of the segment. -/
  upper_or : p'.im = 1 / 2 ∨ t = 0
  /-- Its lower end is on the lower line or the lower end of the segment. -/
  lower_or : q'.im = 0 ∨ t' = 1

namespace IsCut

variable {α β t t' : ℝ} {p q p' q' : ℂ}

theorem strip_eq (c : IsCut α β p q p' q' t t') (x : ℝ) :
    strip α β ((1 - x : ℝ) * p' + (x : ℝ) * q') =
      (1 - (t + x * (t' - t)) : ℝ) * p + (t + x * (t' - t) : ℝ) * q := by
  rw [strip_mix, c.upper, c.lower]
  push_cast
  ring

/-- The points of the segment in the slab are in the piece. -/
theorem mem_segment (c : IsCut α β p q p' q' t t') {w : ℂ} (hw : strip α β w ∈ segment ℝ p q)
    (h0 : 0 ≤ w.im) (h1 : w.im ≤ 1 / 2) : w ∈ segment ℝ p' q' := by
  obtain ⟨x, hx, e⟩ := BordismPresentation.StringNets.mem_segment_iff_exists.1 hw
  have him := congrArg Complex.im e
  have hu := congrArg Complex.im c.upper
  have hl := congrArg Complex.im c.lower
  simp only [strip, Complex.add_im, Complex.im_ofReal_mul] at him hu hl
  have hpq := c.im_lt
  have hβ := c.pos
  have htx : t ≤ x := by
    rcases c.upper_or with h | h
    · rw [h] at hu
      by_contra! hlt
      nlinarith [mul_le_mul_of_nonneg_left h1 hβ.le]
    · exact h ▸ hx.1
  have hxt : x ≤ t' := by
    rcases c.lower_or with h | h
    · rw [h] at hl
      by_contra! hlt
      nlinarith [mul_nonneg hβ.le h0]
    · exact h ▸ hx.2
  have hd := sub_pos.2 c.lt
  refine BordismPresentation.StringNets.mem_segment_iff_exists.2 ⟨(x - t) / (t' - t),
    ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩,
    strip_injective (α := α) hβ ?_⟩
  rw [c.strip_eq, div_mul_cancel₀ _ hd.ne', add_sub_cancel, e]

end IsCut

section Slabs

variable {B : BoundaryValue S C} {G : Canon.StringNet.GraphData B} {g : ℂ → S}
  {a : TangleEnd (Fin G.numEdges)} {p q p' q' : ℂ} {ψ : ℝ → ℝ} {α β t t' : ℝ}

/-- A piece of a strand is a strand. -/
theorem IsStrand.cut (h : IsStrand G g a p q ψ) (c : IsCut α β p q p' q' t t') :
    IsStrand G (g ∘ strip α β) a p' q' fun x => ψ (t + x * (t' - t)) := by
  have hd := sub_pos.2 c.lt
  have hm : MapsTo (fun x => t + x * (t' - t)) (Icc 0 1) (Icc 0 1) := fun x hx =>
    ⟨add_nonneg c.nonneg (mul_nonneg hx.1 hd.le), by nlinarith [hx.2, c.le_one]⟩
  exact ⟨fun x hx y hy hxy => h.strictMonoOn (hm hx) (hm hy) (by nlinarith),
    h.continuousOn.comp (by fun_prop) hm, fun x hx => h.mapsTo (hm hx), fun x hx => by
      rw [h.germ_eq _ (hm hx), Function.comp_apply, c.strip_eq]⟩

/-- **Slabs of straight strands.** The points `X` of the square are those of the graph. -/
theorem isSlab_of_strands [TopologicalSpace S]
    {G : Canon.StringNet.GraphData (∅ : BoundaryValue S C)} (hg : InjOn g unitSquare) {X : Set ℂ}
    (hX : X ⊆ unitSquare) (hGX : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, G.edge e t ∈ g '' unitSquare →
      G.edge e t ∈ g '' X) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β ≤ 1) {segs : List (Segment C)}
    {verts : List (PictureVertex C)}
    (hs : ∀ s ∈ segs, ∃ e φ, G.RunsAlong (g ∘ strip α β) s e φ)
    (hXs : ∀ w, 0 ≤ w.im → w.im ≤ 1 / 2 → strip α β w ∈ X →
      ∃ s ∈ segs, w ∈ segment ℝ s.start s.finish)
    (hv : ∀ w ∈ verts, ∃ v, G.IsPictureVertex (g ∘ strip α β) v w)
    (hvs : ∀ v w, 0 ≤ w.im → w.im ≤ 1 / 2 → strip α β w ∈ unitSquare →
      G.vertex v = g (strip α β w) → ∃ w' ∈ verts, w = w'.point) :
    IsSlab G (g ∘ strip α β) segs verts := by
  have hm : ∀ w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) (1 / 2), strip α β w ∈ unitSquare := fun w hw =>
    ⟨hw.1, add_nonneg hα (mul_nonneg hβ hw.2.1), (by nlinarith [hw.2.2] : α + β * w.im ≤ 1)⟩
  refine ⟨hs, ?_, hv, ?_⟩
  · rintro e t ht ⟨w, hw, hwe⟩
    obtain ⟨x, hx, hxe⟩ := hGX e t ht ⟨_, hm w hw, hwe⟩
    obtain ⟨s, hs, hws⟩ := hXs w hw.2.1 hw.2.2 (hg (hX hx) (hm w hw) (hxe.trans hwe.symm) ▸ hx)
    obtain ⟨u, hu, rfl⟩ := BordismPresentation.StringNets.mem_segment_iff_exists.1 hws
    exact ⟨s, hs, u, hu, hwe.symm⟩
  · rintro v ⟨w, hw, hwv⟩
    obtain ⟨w', hw', rfl⟩ := hvs v w hw.2.1 hw.2.2 (hm w hw) hwv.symm
    exact ⟨w', hw', hwv.symm⟩

end Slabs

end Links5.StringNet

end
