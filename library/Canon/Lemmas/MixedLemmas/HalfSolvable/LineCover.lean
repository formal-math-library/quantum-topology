/-
The infinite cyclic covering of a space given by a map to the circle.
-/
import Canon.Lemmas.Covering.ProdMap
import Canon.Lemmas.Covering.QuotientPullback
import Canon.Lemmas.MixedLemmas.HalfSolvable.Translates
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The infinite cyclic covering given by a map to the circle

A continuous map `f : X → S¹` gives the infinite cyclic covering `LineCover f` of `X`, the pull-back
of the line over the circle.  The real coordinate is its height, and the deck transformation `k`
raises it by `2 π k`.

## Main definitions

* `MixedLemmas.HalfSolvable.LineCover f`: the covering space, with the deck transformations.
* `MixedLemmas.HalfSolvable.LineCover.height`: the height.
* `MixedLemmas.HalfSolvable.LineCover.endMap`: the covering of an end `ℝ × V → X`.

## Main results

* `MixedLemmas.HalfSolvable.LineCover.isAddQuotientCoveringMap`: it is a covering with group `ℤ`.
* `MixedLemmas.HalfSolvable.LineCover.isOpenEmbedding_endMap`: the end of the covering space.
-/

open CyclicCovering Set Topology

noncomputable section

namespace MixedLemmas.HalfSolvable

variable {X V : Type} [TopologicalSpace X] [TopologicalSpace V]

/-- The infinite cyclic covering given by a map to the circle: the pairs of a point and a real
angle of its image. -/
abbrev LineCover (f : C(X, Circle)) : Type := {z : X × ℝ // f z.1 = Circle.exp z.2}

/-- The deck transformations: the integer `k` raises the angle by `k` full turns. -/
@[implicit_reducible]
def LineCover.addAction (f : C(X, Circle)) : AddAction ℤ (LineCover f) where
  vadd k z := ⟨(z.1.1, z.1.2 + k * (2 * Real.pi)), z.2.trans (by
    rw [Circle.exp_eq_exp]
    exact ⟨-k, by push_cast; ring⟩)⟩
  zero_vadd z := Subtype.ext (Prod.ext rfl (by
    show z.1.2 + ((0 : ℤ) : ℝ) * (2 * Real.pi) = z.1.2
    simp))
  add_vadd k l z := Subtype.ext (Prod.ext rfl (by
    show z.1.2 + ((k + l : ℤ) : ℝ) * (2 * Real.pi) =
      z.1.2 + (l : ℝ) * (2 * Real.pi) + (k : ℝ) * (2 * Real.pi)
    push_cast
    ring))

attribute [local instance] LineCover.addAction

namespace LineCover

/-- The height of a point of the covering space: its real angle. -/
def height (f : C(X, Circle)) : C(LineCover f, ℝ) := ⟨fun z => z.1.2, by fun_prop⟩

/-- The deck transformation `k` raises the height by `k` full turns. -/
theorem isTurnHeight_height (f : C(X, Circle)) : IsTurnHeight (height f) := fun _ _ => rfl

/-- The covering given by a map to the circle is an infinite cyclic covering. -/
theorem isAddQuotientCoveringMap (f : C(X, Circle)) :
    IsAddQuotientCoveringMap (fun z : LineCover f => z.1.1) ℤ where
  toIsQuotientMap := by
    let := Circle.isAddQuotientCoveringMap_exp.pullbackAddAction f
    exact (Circle.isAddQuotientCoveringMap_exp.pullback f.continuous).toIsQuotientMap
  toContinuousConstVAdd := ⟨fun k => Continuous.subtype_mk
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).add continuous_const)) _⟩
  apply_eq_iff_mem_orbit := by
    rintro ⟨⟨x, r⟩, h⟩ ⟨⟨y, s⟩, h'⟩
    constructor
    · rintro (rfl : x = y)
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h.symm.trans h')
      exact ⟨m, Subtype.ext (Prod.ext rfl hm.symm)⟩
    · rintro ⟨k, hk⟩
      exact (congrArg (fun z : LineCover f => z.1.1) hk).symm
  disjoint := fun z => by
    refine ⟨height f ⁻¹' Metric.ball (height f z) Real.pi,
      (height f).continuous.continuousAt (Metric.ball_mem_nhds _ Real.pi_pos), fun k => ?_⟩
    rintro ⟨_, ⟨w, hw, rfl⟩, hw'⟩
    have h1 : dist (height f (k +ᵥ w)) (height f w) < 2 * Real.pi := by
      have := dist_triangle_right (height f (k +ᵥ w)) (height f w) (height f z)
      rw [mem_preimage, Metric.mem_ball] at hw hw'
      linarith
    rw [isTurnHeight_height, Real.dist_eq, add_sub_cancel_left, abs_mul,
      abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos] at h1
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)

variable {f : C(X, Circle)} {p : C(V, Circle)} {β : C(ℝ × V, X)} (hf : ∀ s v, f (β (s, v)) = p v)

/-- The covering of an end on which the map to the circle does not depend on the line. -/
def endMap : C(ℝ × LineCover p, LineCover f) :=
  ⟨fun z => ⟨(β (z.1, z.2.1.1), z.2.1.2), (hf _ _).trans z.2.2⟩, by fun_prop⟩

/-- The points over the part of the end with given parameters. -/
theorem endMap_image_prod_univ (S : Set ℝ) :
    endMap hf '' (S ×ˢ univ) = (fun z : LineCover f => z.1.1) ⁻¹' (β '' (S ×ˢ univ)) := by
  ext z
  constructor
  · rintro ⟨⟨s, v⟩, ⟨hs, -⟩, rfl⟩
    exact ⟨(s, v.1.1), ⟨hs, mem_univ _⟩, rfl⟩
  · rintro ⟨⟨s, v⟩, ⟨hs, -⟩, h⟩
    have h1 : p v = Circle.exp z.1.2 := by rw [← hf s, h, z.2]
    exact ⟨(s, ⟨(v, z.1.2), h1⟩), ⟨hs, mem_univ _⟩, Subtype.ext (Prod.ext h rfl)⟩

/-- The covering of an end is an end of the covering space. -/
theorem isOpenEmbedding_endMap (hβ : IsOpenEmbedding β) : IsOpenEmbedding (endMap hf) := by
  have h1 : IsLocalHomeomorph (endMap hf) := by
    refine IsLocalHomeomorph.of_comp (g := fun z : LineCover f => z.1.1) ?_
      (isAddQuotientCoveringMap f).isCoveringMap.isLocalHomeomorph (endMap hf).continuous
    exact hβ.isLocalHomeomorph.comp (f := fun z : ℝ × LineCover p => (z.1, z.2.1.1))
      (IsCoveringMap.id.prodMap (isAddQuotientCoveringMap p).isCoveringMap).isLocalHomeomorph
  refine h1.isOpenEmbedding_of_injective fun z w h => ?_
  have h2 : (z.1, z.2.1.1) = (w.1, w.2.1.1) :=
    hβ.injective (congrArg (fun z : LineCover f => z.1.1) h)
  exact Prod.ext (Prod.ext_iff.1 h2).1 (Subtype.ext (Prod.ext (Prod.ext_iff.1 h2).2
    (congrArg (height f) h)))

/-- A part of bounded height over a compact set is compact. -/
theorem isCompact_inter {L : Set X} (hL : IsCompact L) (a b : ℝ) [T2Space X] :
    IsCompact ((fun z : LineCover f => z.1.1) ⁻¹' L ∩ height f ⁻¹' Icc a b) := by
  have h1 : IsClosed {z : X × ℝ | f z.1 = Circle.exp z.2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have h2 := h1.isClosedEmbedding_subtypeVal.isCompact_preimage (hL.prod (isCompact_Icc (a := a)
    (b := b)))
  exact h2

end LineCover

end MixedLemmas.HalfSolvable
