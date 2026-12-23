/-
Stacking a stated boundary tangle above another one that already lies below it.
-/
import Canon.Skein.TangleMonoid
import Canon.Lemmas.Skein.TangleStack
import Canon.Lemmas.Skein.Height

/-!
# The stack of a tangle that lies above another

If a stated boundary tangle `T₁` lies above a stated boundary tangle `T₂`, wherever a point of
the first stands over the same point of the surface as a point of the second, and at the
boundary points over one connected component of the end locus, then the union of the two is a
stated boundary tangle isotopic to the stack of `T₁` above `T₂`: the heights of `T₁` are moved
from `exp t` back to `t` and those of `T₂` from `-exp (-t)` back to `t`, and the order over each
point of the surface is kept all along.

## Main results

* `Skein.TangleStack.isTangleParam_append_of_ends`: two disjoint boundary tangles, such that
  boundary points of the two over one connected component of the end locus have different
  heights, form a boundary tangle.
* `Skein.StatedTangle.stack_isotopic_union`: the stack of `T₁` above `T₂` is isotopic to their
  union, when `T₁` lies above `T₂`.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

namespace TangleStack

/-- Two disjoint boundary tangles with end locus `X`, such that a boundary point of the first
and a boundary point of the second over one connected component of `X` have different heights,
form, put side by side, a boundary tangle with end locus `X`. -/
theorem isTangleParam_append_of_ends {X : Set S} {n m n' m' : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {c' : Fin n' → ℝ × ℝ → S × ℝ}
    {a' : Fin m' → ℝ × ℝ → S × ℝ} (hc : IsTangleParam I X c a) (hc' : IsTangleParam I X c' a')
    (hdisj : Disjoint (bandSystemSet c a) (bandSystemSet c' a'))
    (hends : ∀ p ∈ bandSystemSet c a, ∀ q ∈ bandSystemSet c' a',
      p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) → q ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) →
      connectedComponentIn X p.1 = connectedComponentIn X q.1 → p.2 ≠ q.2) :
    IsTangleParam I X (Fin.append c c') (Fin.append a a') := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  obtain ⟨h1', h2', h3', h4'⟩ := hc'
  refine ⟨isBandSystem_append h1 h1' hdisj, fun j => ?_, fun j => ?_, ?_⟩
  · induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact h2 j
    | right j => rw [Fin.append_right]; exact h2' j
  · induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact h3 j
    | right j => rw [Fin.append_right]; exact h3' j
  · rw [bandSystemSet_append]
    rintro p (hp | hp) q (hq | hq) hpb hqb hpq hheight
    · exact h4 p hp q hq hpb hqb hpq hheight
    · exact absurd hheight (hends p hp q hq hpb hqb hpq)
    · exact absurd hheight.symm (hends q hq p hp hqb hpb hpq.symm)
    · exact h4' p hp q hq hpb hqb hpq hheight

end TangleStack

/-- Along the families of height changes from `exp` and from `t ↦ -exp (-t)` to the identity, a
height stays above a smaller height. -/
theorem Height.unitDown_lt_unitUp_of_lt (u : ℝ) {x y : ℝ} (h : y < x) :
    Height.unitDown u y < Height.unitUp u x := by
  have h1 : 0 < Height.up x - Height.down y := by
    linarith [Height.up_pos x, Height.down_neg y]
  have h2 := Height.mix_weights_pos h1 (sub_pos.2 h) u
  simp only [Height.unitDown, Height.unitUp, Height.mix, id]
  linarith

open TangleStack in
/-- **The stack of a tangle that lies above another is their union.**  Let `T₁` and `T₂` be
stated boundary tangles such that a point of `T₁` is higher than every point of `T₂` over the
same point of the surface, and a boundary point of `T₁` is higher than every boundary point of
`T₂` over the same connected component of the end locus.  If `U` is a stated boundary tangle
whose bands and ends are the unions of those of `T₁` and `T₂`, then the stack of `T₁` above `T₂`
is isotopic to `U`. -/
theorem StatedTangle.stack_isotopic_union {X : Set S} {L : Type*} {T₁ T₂ U : StatedTangle I X L}
    (habove : ∀ p ∈ T₁.1.1, ∀ q ∈ T₂.1.1, p.1 = q.1 → q.2 < p.2)
    (hends : ∀ p ∈ T₁.1.1, ∀ q ∈ T₂.1.1, p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) →
      q ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) →
      connectedComponentIn X p.1 = connectedComponentIn X q.1 → q.2 < p.2)
    (hU : U.1 = (T₁.1.1 ∪ T₂.1.1, fun l => T₁.1.2 l ∪ T₂.1.2 l)) :
    (T₁.stack T₂).IsotopicB U := by
  obtain ⟨n₁, m₁, c₁, a₁, σ₁, ht₁, hB₁, he₁⟩ := T₁.2
  obtain ⟨n₂, m₂, c₂, a₂, σ₂, ht₂, hB₂, he₂⟩ := T₂.2
  have e0 : Height.unitUp 0 = Height.up := funext Height.unitUp_zero
  have e0' : Height.unitDown 0 = Height.down := funext Height.unitDown_zero
  have e1 : Height.unitUp 1 = id := funext Height.unitUp_one
  have e1' : Height.unitDown 1 = id := funext Height.unitDown_one
  have hsm : ∀ {Hf : ℝ → ℝ → ℝ}, ContDiff ℝ ∞ (fun q : ℝ × ℝ => Hf q.1 q.2) →
      ∀ u, ContDiff ℝ ∞ (Hf u) := fun hH u => hH.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨n₁ + n₂, m₁ + m₂,
    fun u => Fin.append (fun i => Prod.map (id : S → S) (Height.unitUp u) ∘ c₁ i)
      (fun i => Prod.map (id : S → S) (Height.unitDown u) ∘ c₂ i),
    fun u => Fin.append (fun j => Prod.map (id : S → S) (Height.unitUp u) ∘ a₁ j)
      (fun j => Prod.map (id : S → S) (Height.unitDown u) ∘ a₂ j),
    Fin.append σ₁ σ₂,
    isSmoothBandDeformation_append
      (isSmoothBandDeformation_push (isSmoothBandDeformation_const ht₁.1) Height.contDiff_unitUp)
      (isSmoothBandDeformation_push (isSmoothBandDeformation_const ht₂.1)
        Height.contDiff_unitDown),
    fun u _ => isTangleParam_append_of_ends
      (isTangleParam_push ht₁ (hsm Height.contDiff_unitUp u) (Height.deriv_unitUp_pos u))
      (isTangleParam_push ht₂ (hsm Height.contDiff_unitDown u) (Height.deriv_unitDown_pos u))
      ?_ ?_, ?_, ?_⟩
  · rw [bandSystemSet_comp, bandSystemSet_comp, ← hB₁, ← hB₂]
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    have e1 : (Prod.map (id : S → S) (Height.unitDown u) q).1 =
        (Prod.map (id : S → S) (Height.unitUp u) p).1 := congrArg Prod.fst e
    have e2 : (Prod.map (id : S → S) (Height.unitDown u) q).2 =
        (Prod.map (id : S → S) (Height.unitUp u) p).2 := congrArg Prod.snd e
    have e1' : q.1 = p.1 := e1
    have e2' : Height.unitDown u q.2 = Height.unitUp u p.2 := e2
    exact (Height.unitDown_lt_unitUp_of_lt u (habove p hp q hq e1'.symm)).ne e2'
  · rw [bandSystemSet_comp, bandSystemSet_comp, ← hB₁, ← hB₂]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpb hqb hcomp
    exact (Height.unitDown_lt_unitUp_of_lt u (hends p hp q hq (prodMap_id_mem_boundary_iff.1 hpb)
      (prodMap_id_mem_boundary_iff.1 hqb) hcomp)).ne'
  · change (Prod.map id Height.up '' T₁.1.1 ∪ Prod.map id Height.down '' T₂.1.1,
      fun l => Prod.map id Height.up '' T₁.1.2 l ∪ Prod.map id Height.down '' T₂.1.2 l) = _
    rw [hB₁, hB₂, he₁, he₂]
    refine Prod.ext ?_ (funext fun l => ?_)
    · simp only [bandSystemSet_append, bandSystemSet_comp, e0, e0']
    · simp only [bandEnds_append, bandEnds_comp, e0, e0']
  · rw [hU, hB₁, hB₂, he₁, he₂]
    refine Prod.ext ?_ (funext fun l => ?_)
    · simp only [bandSystemSet_append, bandSystemSet_comp, e1, e1', Prod.map_id, image_id]
    · simp only [bandEnds_append, bandEnds_comp, e1, e1', Prod.map_id, image_id]

end Skein
