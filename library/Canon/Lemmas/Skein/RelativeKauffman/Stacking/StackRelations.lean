/-
The relative Kauffman skein module of the cylinder: stacking carries the skein relations between
straight links to skein relations.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.CopyRelations
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.StackLinks

/-!
# Stacking and the skein relations

A Kauffman quadruple of straight relative links of the cylinder, stacked on a straight link or
under one, is a Kauffman quadruple of relative links; likewise for a twist of the framing and for
a union with a trivial knot.  The ball of the relation is carried into the upper or into the
lower copy of the cylinder, and the parametrisation of the stack
(`exists_isRelLinkParam_stack`) shows that the bands crossing inside the ball are pieces of
bands of the stack.

## Main results

* `Skein.RelKauffmanCylinder.isRelKauffmanQuadruple_stackSet_left`,
  `Skein.RelKauffmanCylinder.isRelKauffmanQuadruple_stackSet_right`: Kauffman quadruples.
* `Skein.RelKauffmanCylinder.isRelFramingTwist_stackSet_left`,
  `Skein.RelKauffmanCylinder.isRelFramingTwist_stackSet_right`: twists of the framing.
* `Skein.RelKauffmanCylinder.isRelTrivialUnion_stackSet_left`,
  `Skein.RelKauffmanCylinder.isRelTrivialUnion_stackSet_right`: unions with a trivial knot.
-/

open scoped Manifold ContDiff Topology

open Set Function

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

variable {k : ℕ} {ξ : Fin k → ℝ → E3}

/-! ## The two copies -/

/-- The upper copy of the open cylinder lies in the open cylinder and misses the lower copy of
the cylinder. -/
theorem stackUp_mem_interior_and_notMem {K : Set E3} (hK : K ⊆ cyl) {p : E3}
    (hp : p ∈ interior cyl) : stackUp p ∈ interior cyl ∧ stackUp p ∉ stackDown '' K := by
  refine ⟨stackUp_mem_interior_cyl_of_mem_interior hp, ?_⟩
  rintro ⟨q, hq, h⟩
  obtain ⟨h0, h1, -⟩ := eq_of_stackUp_eq_stackDown (interior_subset hp) (hK hq) h.symm
  have := sq_add_sq_lt_one_of_mem_interior_cyl hp
  rw [h0, h1] at this
  norm_num at this

/-- The lower copy of the open cylinder lies in the open cylinder and misses the upper copy of
the cylinder. -/
theorem stackDown_mem_interior_and_notMem {K : Set E3} (hK : K ⊆ cyl) {p : E3}
    (hp : p ∈ interior cyl) : stackDown p ∈ interior cyl ∧ stackDown p ∉ stackUp '' K := by
  refine ⟨stackDown_mem_interior_cyl_of_mem_interior hp, ?_⟩
  rintro ⟨q, hq, h⟩
  obtain ⟨-, -, h0, h1, -⟩ := eq_of_stackUp_eq_stackDown (hK hq) (interior_subset hp) h
  have := sq_add_sq_lt_one_of_mem_interior_cyl hp
  rw [h0, h1] at this
  norm_num at this

/-- A straight link lies in the cylinder. -/
theorem _root_.Skein.IsStraightLink.subset_cyl {d : ℝ} {K : Set E3} (hK : IsStraightLink ξ d K) :
    K ⊆ cyl := by
  obtain ⟨n, m, b, a, hp, -, rfl⟩ := hK
  exact Directed.IsRelLink.subset_region ⟨n, m, b, a, hp, rfl⟩

/-- The stacks on a straight link have stack parametrisations. -/
theorem hasStackParam_stackUp (hξ : IsStackPts ξ) {d' : ℝ} {K : Set E3}
    (hK : IsStraightLink ξ d' K) : HasStackParam ξ stackUp (stackDown '' K) d' := by
  obtain ⟨n₂, m₂, b₂, a₂, hp₂, hs₂, rfl⟩ := hK
  intro d hd hdd' n m b a hp hs
  obtain ⟨N, M, B, A, -, -, hBA, -, hset, hcopy, -, hwin, -⟩ :=
    exists_isRelLinkParam_stack hξ hd hp hs hp₂
      fun j s hs' t ht => hs₂ j s ⟨hs'.1, hs'.2.trans hdd'⟩ t ht
  exact ⟨N, M, B, A, hBA, hset, hcopy, hwin⟩

/-- The stacks under a straight link have stack parametrisations. -/
theorem hasStackParam_stackDown (hξ : IsStackPts ξ) {d' : ℝ} {K : Set E3}
    (hK : IsStraightLink ξ d' K) : HasStackParam ξ stackDown (stackUp '' K) d' := by
  obtain ⟨n₂, m₂, b₂, a₂, hp₂, hs₂, rfl⟩ := hK
  intro d hd hdd' n m b a hp hs
  obtain ⟨N, M, B, A, -, -, hBA, -, hset, -, hcopy, -, hwin⟩ :=
    exists_isRelLinkParam_stack hξ hd hp₂
      (fun j s hs' t ht => hs₂ j s ⟨hs'.1, hs'.2.trans hdd'⟩ t ht) hp hs
  exact ⟨N, M, B, A, hBA, hset.trans (union_comm _ _), hcopy, hwin⟩

/-! ## The relations -/

variable (o : Manifold.Orientation 𝓘(ℝ, E3) E3)

/-- **A Kauffman quadruple of straight links stacked on a straight link** is a Kauffman
quadruple. -/
theorem isRelKauffmanQuadruple_stackSet_left (hξ : IsStackPts ξ) {d d' : ℝ}
    {Lp Lm L0 Li K : Set E3} (hd : 0 < d) (hd' : 0 < d')
    (h : IsStraightQuadruple o ξ d Lp Lm L0 Li) (hK : IsStraightLink ξ d' K) :
    Directed.IsRelKauffmanQuadruple o cyl ξ (stackSet Lp K) (stackSet Lm K) (stackSet L0 K)
      (stackSet Li K) :=
  (hasStackParam_stackUp hξ hK).isRelKauffmanQuadruple o hd' contDiff_stackUp stackUp_injective
    (preserves_stackUp o) (fun _ hp => stackUp_mem_interior_and_notMem hK.subset_cyl hp) hd h

/-- **A straight link stacked on a Kauffman quadruple of straight links** is a Kauffman
quadruple. -/
theorem isRelKauffmanQuadruple_stackSet_right (hξ : IsStackPts ξ) {d d' : ℝ}
    {Lp Lm L0 Li K : Set E3} (hd : 0 < d) (hd' : 0 < d')
    (h : IsStraightQuadruple o ξ d Lp Lm L0 Li) (hK : IsStraightLink ξ d' K) :
    Directed.IsRelKauffmanQuadruple o cyl ξ (stackSet K Lp) (stackSet K Lm) (stackSet K L0)
      (stackSet K Li) := by
  have key := (hasStackParam_stackDown hξ hK).isRelKauffmanQuadruple o hd' contDiff_stackDown
    stackDown_injective (preserves_stackDown o)
    (fun _ hp => stackDown_mem_interior_and_notMem hK.subset_cyl hp) hd h
  rwa [union_comm _ (stackUp '' K), union_comm _ (stackUp '' K), union_comm _ (stackUp '' K),
    union_comm _ (stackUp '' K)] at key

/-- **A twist of the framing of straight links stacked on a straight link** is a twist of the
framing. -/
theorem isRelFramingTwist_stackSet_left (hξ : IsStackPts ξ) {d d' : ℝ} {L L' K : Set E3}
    (hd : 0 < d) (hd' : 0 < d') (h : IsStraightTwist o ξ d L L') (hK : IsStraightLink ξ d' K) :
    Directed.IsRelFramingTwist o cyl ξ (stackSet L K) (stackSet L' K) :=
  (hasStackParam_stackUp hξ hK).isRelFramingTwist o hd' contDiff_stackUp stackUp_injective
    (preserves_stackUp o) (fun _ hp => stackUp_mem_interior_and_notMem hK.subset_cyl hp) hd h

/-- **A straight link stacked on a twist of the framing of straight links** is a twist of the
framing. -/
theorem isRelFramingTwist_stackSet_right (hξ : IsStackPts ξ) {d d' : ℝ} {L L' K : Set E3}
    (hd : 0 < d) (hd' : 0 < d') (h : IsStraightTwist o ξ d L L') (hK : IsStraightLink ξ d' K) :
    Directed.IsRelFramingTwist o cyl ξ (stackSet K L) (stackSet K L') := by
  have key := (hasStackParam_stackDown hξ hK).isRelFramingTwist o hd' contDiff_stackDown
    stackDown_injective (preserves_stackDown o)
    (fun _ hp => stackDown_mem_interior_and_notMem hK.subset_cyl hp) hd h
  rwa [union_comm _ (stackUp '' K), union_comm _ (stackUp '' K)] at key

/-- **A union with a trivial knot of straight links stacked on a straight link** is a union with
a trivial knot. -/
theorem isRelTrivialUnion_stackSet_left (hξ : IsStackPts ξ) {d d' : ℝ} {L L' K : Set E3}
    (hd : 0 < d) (hd' : 0 < d') (h : IsStraightTrivialUnion o ξ d L L')
    (hK : IsStraightLink ξ d' K) :
    Directed.IsRelTrivialUnion o cyl ξ (stackSet L K) (stackSet L' K) :=
  (hasStackParam_stackUp hξ hK).isRelTrivialUnion o hd' contDiff_stackUp stackUp_injective
    (preserves_stackUp o) (fun _ hp => stackUp_mem_interior_and_notMem hK.subset_cyl hp) hd h

/-- **A straight link stacked on a union with a trivial knot of straight links** is a union with
a trivial knot. -/
theorem isRelTrivialUnion_stackSet_right (hξ : IsStackPts ξ) {d d' : ℝ} {L L' K : Set E3}
    (hd : 0 < d) (hd' : 0 < d') (h : IsStraightTrivialUnion o ξ d L L')
    (hK : IsStraightLink ξ d' K) :
    Directed.IsRelTrivialUnion o cyl ξ (stackSet K L) (stackSet K L') := by
  have key := (hasStackParam_stackDown hξ hK).isRelTrivialUnion o hd' contDiff_stackDown
    stackDown_injective (preserves_stackDown o)
    (fun _ hp => stackDown_mem_interior_and_notMem hK.subset_cyl hp) hd h
  rwa [union_comm _ (stackUp '' K), union_comm _ (stackUp '' K)] at key

end RelKauffmanCylinder

end Skein
