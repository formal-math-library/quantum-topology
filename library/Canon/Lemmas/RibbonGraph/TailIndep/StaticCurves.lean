/-
The static curves of a system of tails.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.RuledSeparated

/-!
# The static curves of a system of tails

The static set of the coupon `c` of a system of tails at the height `z₁` of the band consists
of the ribbons of the diagram, the continuations of the legs of the other coupons and the parts
of the continuations of the legs of `c` from the height `z₁`. It is a finite union of smooth
arcs: the ribbons, run over `[0, 1]`, and the continuations of the legs in space, run at unit
speed in the charts until they reach the lower edge of the band or, for the legs of `c`, the
height `z₁`. In a separated system these arcs are injective and pairwise disjoint away from
their ends.

## Main definitions

* `RibbonGraphB.Diagram.TailSystem.staticCurve`: the ribbons and the continuations of the legs
  as one family of curves of space.
* `RibbonGraphB.Diagram.TailSystem.staticEnd`: the ends of the parameter intervals of these
  curves in the static set.

## Main results

* `RibbonGraphB.Diagram.TailSystem.staticSet_eq_iUnion`: the static set is the union of the
  arcs.
* `RibbonGraphB.Diagram.TailSystem.IsSeparated.staticCurve_inj`: in a separated system the arcs
  are injective and pairwise disjoint on the open parameter intervals.
* `RibbonGraphB.Diagram.TailSystem.staticCurve_ne_of_notMem_staticSet`: a curve of the plane
  whose graph over an interval of heights misses the static set is not met by the arcs at these
  heights.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

/-- The ribbons of the diagram and the continuations of the legs of a system of tails as one
family of curves of space: a ribbon is run by its parameter, and the continuation of a leg at
unit speed in the chart of its coupon, from the point where the leg is attached. -/
def staticCurve (τ : D.TailSystem) : Fin D.graph.ribbons ⊕ D.graph.Leg → ℝ → ℝ × ℝ × ℝ
  | .inl r => D.strand r
  | .inr ℓ => fun s => (τ ℓ.coupon).chart (τ.legCurve ℓ s)

/-- The ends of the parameter intervals `[0, staticEnd i]` on which the curves of
`RibbonGraphB.Diagram.TailSystem.staticCurve` run through the static set of the coupon `c` at
the height `z₁` of the band: the whole ribbons, the whole continuations of the legs of the
other coupons, and the continuations of the legs of `c` until they come down to the height
`z₁`. -/
def staticEnd (τ : D.TailSystem) (c : Fin D.graph.coupons) (z₁ : ℝ) :
    Fin D.graph.ribbons ⊕ D.graph.Leg → ℝ
  | .inl _ => 1
  | .inr ℓ => if ℓ.coupon = c then τ.legTime ℓ - z₁ else τ.legTime ℓ

variable (τ : D.TailSystem) {c : Fin D.graph.coupons} {z₁ : ℝ}

/-- The curve of the family that belongs to a ribbon is the strand of the ribbon. -/
@[simp]
theorem staticCurve_inl (r : Fin D.graph.ribbons) : τ.staticCurve (.inl r) = D.strand r :=
  rfl

/-- The curve of the family that belongs to a leg is the continuation of the leg, carried into space
by the chart of its coupon. -/
theorem staticCurve_inr (ℓ : D.graph.Leg) (s : ℝ) :
    τ.staticCurve (.inr ℓ) s = (τ ℓ.coupon).chart (τ.legCurve ℓ s) :=
  rfl

/-- The parameter interval of a ribbon ends at `1`. -/
@[simp]
theorem staticEnd_inl (c : Fin D.graph.coupons) (z₁ : ℝ) (r : Fin D.graph.ribbons) :
    τ.staticEnd c z₁ (.inl r) = 1 :=
  rfl

/-- The parameter interval of a leg of the coupon `c` ends at `τ.legTime ℓ - z₁`, where its
continuation comes down to the height `z₁`. -/
theorem staticEnd_inr_of_eq {ℓ : D.graph.Leg} (h : ℓ.coupon = c) (z₁ : ℝ) :
    τ.staticEnd c z₁ (.inr ℓ) = τ.legTime ℓ - z₁ :=
  if_pos h

/-- The parameter interval of a leg of a coupon other than `c` ends at `τ.legTime ℓ`, the end of its
continuation. -/
theorem staticEnd_inr_of_ne {ℓ : D.graph.Leg} (h : ℓ.coupon ≠ c) (z₁ : ℝ) :
    τ.staticEnd c z₁ (.inr ℓ) = τ.legTime ℓ :=
  if_neg h

/-- The curves of the family are smooth. -/
theorem contDiff_staticCurve (i : Fin D.graph.ribbons ⊕ D.graph.Leg) :
    ContDiff ℝ ∞ (τ.staticCurve i) := by
  rcases i with r | ℓ
  · exact D.strand_contDiff r
  · exact (τ ℓ.coupon).chart_contDiff.comp (τ.contDiff_legCurve ℓ)

/-- The parameter interval of the continuation of a leg in the static set is a part of the
interval on which the continuation runs. -/
theorem staticEnd_inr_le (c : Fin D.graph.coupons) (h0 : 0 ≤ z₁) (ℓ : D.graph.Leg) :
    τ.staticEnd c z₁ (.inr ℓ) ≤ τ.legTime ℓ := by
  by_cases h : ℓ.coupon = c
  · rw [τ.staticEnd_inr_of_eq h]
    linarith
  · rw [τ.staticEnd_inr_of_ne h]

/-- The plane curve of the continuation of a leg lies at or above the height `z₁` of the band
exactly until the time `legTime - z₁`. -/
theorem le_legCurve_snd_add_depth_iff (ℓ : D.graph.Leg) (hz₁ : z₁ ≤ (τ ℓ.coupon).depth)
    {s : ℝ} (hs : 0 ≤ s) :
    z₁ ≤ (τ.legCurve ℓ s).2 + (τ ℓ.coupon).depth ↔ s ≤ τ.legTime ℓ - z₁ := by
  rcases le_or_gt s (τ.legTime ℓ - (τ ℓ.coupon).depth) with h | h
  · have := (τ.legCurve_mem_unitSquare ℓ hs h).2.1
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  · rw [τ.legCurve_of_ge ℓ h.le]
    exact ⟨fun h' => by simp only at h'; linarith, fun h' => by simp only; linarith⟩

/-- **The static set is the union of the arcs of the static curves.** -/
theorem staticSet_eq_iUnion (h0 : 0 ≤ z₁) (hz₁ : z₁ ≤ (τ c).depth) :
    τ.staticSet c z₁ = ⋃ i, τ.staticCurve i '' Icc 0 (τ.staticEnd c z₁ i) := by
  ext x
  simp only [staticSet, core, mem_union, mem_iUnion, mem_image, mem_ofPred_eq]
  constructor
  · rintro ((⟨r, s, hs, rfl⟩ | ⟨c', hc', q, ⟨ℓ, hℓ, s, hs, rfl⟩, rfl⟩) |
      ⟨q, ⟨⟨ℓ, hℓ, s, hs, rfl⟩, hq⟩, rfl⟩)
    · exact ⟨.inl r, s, hs, rfl⟩
    · subst hℓ
      exact ⟨.inr ℓ, s, by rwa [τ.staticEnd_inr_of_ne hc'], rfl⟩
    · subst hℓ
      refine ⟨.inr ℓ, s, ?_, rfl⟩
      rw [τ.staticEnd_inr_of_eq rfl]
      exact ⟨hs.1, (τ.le_legCurve_snd_add_depth_iff ℓ hz₁ hs.1).1 hq⟩
  · rintro ⟨r | ℓ, s, hs, rfl⟩
    · exact Or.inl (Or.inl ⟨r, s, hs, rfl⟩)
    · by_cases h : ℓ.coupon = c
      · subst h
        rw [τ.staticEnd_inr_of_eq rfl] at hs
        exact Or.inr ⟨τ.legCurve ℓ s, ⟨⟨ℓ, rfl, s, ⟨hs.1, by linarith [hs.2]⟩, rfl⟩,
          (τ.le_legCurve_snd_add_depth_iff ℓ hz₁ hs.1).2 hs.2⟩, rfl⟩
      · rw [τ.staticEnd_inr_of_ne h] at hs
        exact Or.inl (Or.inr ⟨ℓ.coupon, h, τ.legCurve ℓ s, ⟨ℓ, rfl, s, hs, rfl⟩, rfl⟩)

/-- A point of space lies in the static set if and only if it is a point of an arc of the
static curves. -/
theorem mem_staticSet_iff (h0 : 0 ≤ z₁) (hz₁ : z₁ ≤ (τ c).depth) {x : ℝ × ℝ × ℝ} :
    x ∈ τ.staticSet c z₁ ↔ ∃ i, ∃ s ∈ Icc 0 (τ.staticEnd c z₁ i), τ.staticCurve i s = x := by
  rw [τ.staticSet_eq_iUnion h0 hz₁]
  simp only [mem_iUnion, mem_image]

/-- The points of the arcs of the static curves lie in the static set. -/
theorem staticCurve_mem_staticSet (h0 : 0 ≤ z₁) (hz₁ : z₁ ≤ (τ c).depth)
    (i : Fin D.graph.ribbons ⊕ D.graph.Leg) {s : ℝ} (hs : s ∈ Icc 0 (τ.staticEnd c z₁ i)) :
    τ.staticCurve i s ∈ τ.staticSet c z₁ :=
  (τ.mem_staticSet_iff h0 hz₁).2 ⟨i, s, hs, rfl⟩

/-- **The arcs of the static curves miss a graph that misses the static set.** If the graph
of a curve `K` of the plane over an interval of heights misses the static set, then no point of
an arc of the static curves at these heights lies over the point of `K` of its height. -/
theorem staticCurve_ne_of_notMem_staticSet (h0 : 0 ≤ z₁) (hz₁ : z₁ ≤ (τ c).depth)
    {K : ℝ → ℝ × ℝ} {Z : Set ℝ} (hK : ∀ z ∈ Z, atHeight (K z) z ∉ τ.staticSet c z₁)
    (i : Fin D.graph.ribbons ⊕ D.graph.Leg) {s : ℝ} (hs : s ∈ Icc 0 (τ.staticEnd c z₁ i))
    (hZ : (τ.staticCurve i s).2.2 ∈ Z) :
    ((τ.staticCurve i s).1, (τ.staticCurve i s).2.1) ≠ K (τ.staticCurve i s).2.2 := by
  intro e
  refine hK _ hZ ?_
  rw [← e]
  exact τ.staticCurve_mem_staticSet h0 hz₁ i hs

variable {τ}

/-- **In a separated system of tails the arcs of the static curves are injective and pairwise
disjoint away from their ends.** -/
theorem IsSeparated.staticCurve_inj (hτ : τ.IsSeparated) (c : Fin D.graph.coupons) (h0 : 0 ≤ z₁)
    {i j : Fin D.graph.ribbons ⊕ D.graph.Leg} {s s' : ℝ} (hs : s ∈ Ioo 0 (τ.staticEnd c z₁ i))
    (hs' : s' ∈ Ioo 0 (τ.staticEnd c z₁ j)) (h : τ.staticCurve i s = τ.staticCurve j s') :
    i = j ∧ s = s' := by
  -- a ribbon does not meet the continuation of a leg away from the ends of the ribbon
  have key : ∀ (r : Fin D.graph.ribbons) (ℓ : D.graph.Leg) (s s' : ℝ), s ∈ Ioo (0 : ℝ) 1 →
      s' ∈ Ioo 0 (τ.staticEnd c z₁ (.inr ℓ)) →
      D.strand r s ≠ (τ ℓ.coupon).chart (τ.legCurve ℓ s') := by
    intro r ℓ s s' hs hs' e
    have hq : τ.legCurve ℓ s' ∈ τ.core ℓ.coupon := by
      simp only [core, mem_iUnion]
      exact ⟨ℓ, rfl, s', ⟨hs'.1.le, hs'.2.le.trans (τ.staticEnd_inr_le c h0 ℓ)⟩, rfl⟩
    have hsq := hτ.strand ℓ.coupon r s ⟨hs.1.le, hs.2.le⟩ _ hq e
    rw [(τ ℓ.coupon).chart_eq _ (by linarith [hsq.2.1, (τ ℓ.coupon).margin_pos])] at e
    obtain ⟨b, _, _, hb, _⟩ := D.strand_plaque r ℓ.coupon s _ ⟨hs.1.le, hs.2.le⟩ hsq e
    cases b
    · exact hs.1.ne' (by simpa [level] using hb)
    · exact hs.2.ne (by simpa [level] using hb)
  rcases i with r | ℓ <;> rcases j with r' | ℓ'
  · obtain ⟨rfl, h' | ⟨-, h'⟩⟩ := D.strand_injective r r' s s' ⟨hs.1.le, hs.2.le⟩
      ⟨hs'.1.le, hs'.2.le⟩ h
    · exact ⟨rfl, h'⟩
    · exfalso
      rw [staticEnd_inl] at hs hs'
      have : |s - s'| < 1 := abs_lt.2 ⟨by linarith [hs.1, hs'.2], by linarith [hs.2, hs'.1]⟩
      linarith
  · exact absurd h (key r ℓ' s s' hs hs')
  · exact absurd h.symm (key r' ℓ s' s hs' hs)
  · have hq : τ.legCurve ℓ s ∈ τ.core ℓ.coupon := by
      simp only [core, mem_iUnion]
      exact ⟨ℓ, rfl, s, ⟨hs.1.le, hs.2.le.trans (τ.staticEnd_inr_le c h0 ℓ)⟩, rfl⟩
    have hq' : τ.legCurve ℓ' s' ∈ τ.core ℓ'.coupon := by
      simp only [core, mem_iUnion]
      exact ⟨ℓ', rfl, s', ⟨hs'.1.le, hs'.2.le.trans (τ.staticEnd_inr_le c h0 ℓ')⟩, rfl⟩
    by_cases hc : ℓ.coupon = ℓ'.coupon
    · have e : τ.legCurve ℓ s = τ.legCurve ℓ' s' := by
        refine hτ.injOn ℓ.coupon hq (hc ▸ hq') ?_
        rw [staticCurve_inr, staticCurve_inr] at h
        rw [h]
        clear h hq hq' hs hs' key
        obtain ⟨d, top, k⟩ := ℓ
        obtain ⟨d', top', k'⟩ := ℓ'
        obtain rfl : d = d' := hc
        rfl
      obtain ⟨rfl, rfl⟩ := τ.legCurve_inj hc e
      exact ⟨rfl, rfl⟩
    · exact absurd ⟨τ.legCurve ℓ' s', hq', h.symm⟩
        (disjoint_left.1 (hτ.disjoint ℓ.coupon ℓ'.coupon hc) ⟨τ.legCurve ℓ s, hq, rfl⟩)

end TailSystem

end Diagram

end RibbonGraphB

end
