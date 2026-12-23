/-
The relative Kauffman skein module of the cylinder: the closures of the relations between coned
relative links are the relations between framed links.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Closure

/-!
# Closures of the relations between coned links

A coned relative link of the cylinder is closed up by an outer system to a framed link of
Euclidean space.  The rectangles of an outer system do not meet the interior of the cylinder,
and the coordinate balls of the relations between relative links lie in this interior.  So the
closures of a coned Kauffman quadruple form a Kauffman quadruple of framed links, the closures of
a coned twist form a twist, and the closure of the union of a coned link with a trivial knot is
the union of the closure with that knot.

## Main results

* `Skein.RelKauffmanCylinder.IsOuterSystem.disjoint_interior_arcSet`: an outer system does not
  meet the interior of the cylinder.
* `Skein.RelKauffmanCylinder.isKauffmanQuadruple_closure`,
  `Skein.RelKauffmanCylinder.isFramingTwist_closure`,
  `Skein.RelKauffmanCylinder.isTrivialUnion_closure`: the closures of the three relations.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-- The closure of a relative link meets a set in the interior of the cylinder where the link
does. -/
theorem union_arcSet_inter {n : ℕ} {ξ : Fin (2 * n) → ℝ → E3}
    (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ) {m' : Equiv.Perm (Fin (2 * n))} {ε' : ℝ}
    {c : Fin n → ℝ × ℝ → E3} (hc : IsOuterSystem ε' ξ m' c) {S : Set E3}
    (hS : S ⊆ interior cyl) (L : Set E3) : (L ∪ arcSet c) ∩ S = L ∩ S := by
  rw [union_inter_distrib_right, union_eq_left]
  intro x hx
  exact absurd hx.1 (Set.disjoint_left.1 (hc.disjoint_interior_arcSet hξ) (hS hx.2))

/-- **The closures of a coned Kauffman quadruple form a Kauffman quadruple of framed links.**
The four closures are the unions of the four coned relative links of the cylinder with one outer
system.  The ball of the crossing lies in the interior of the cylinder, which the outer system
does not meet, and the two strands of each crossing are pieces of bands of the closures. -/
theorem isKauffmanQuadruple_closure (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {n : ℕ}
    (ξ : Fin (2 * n) → ℝ → E3) (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    (m' : Equiv.Perm (Fin (2 * n))) {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    {c : Fin n → ℝ × ℝ → E3} (hc : IsOuterSystem ε' ξ m' c) {Lp Lm L0 Li : Set E3}
    (h : IsConedQuadruple o ξ ε Lp Lm L0 Li) {Kp Km K0 Ki : FramedLink 𝓘(ℝ, E3) E3}
    (hp : (Kp : Set E3) = Lp ∪ arcSet c) (hm : (Km : Set E3) = Lm ∪ arcSet c)
    (h0 : (K0 : Set E3) = L0 ∪ arcSet c) (hi : (Ki : Set E3) = Li ∪ arcSet c) :
    IsKauffmanQuadruple o Kp Km K0 Ki := by
  obtain ⟨-, -, φ, hφ, hφc, ⟨n₁, m₁, b₁, a₁, hp₁, hc₁, e₁, ho₁, hu₁⟩,
    ⟨n₂, m₂, b₂, a₂, hp₂, hc₂, e₂, ho₂, hu₂⟩, ep, em, e0, ei, dm, d0, di⟩ := h
  obtain ⟨N₁, B₁, hB₁, hs₁, hst₁⟩ := exists_closure ξ hξ m' hε hε' hc hp₁ hc₁
  obtain ⟨N₂, B₂, hB₂, hs₂, hst₂⟩ := exists_closure ξ hξ m' hε hε' hc hp₂ hc₂
  refine ⟨φ, hφ, ⟨N₁, B₁, hB₁, by rw [hp, hs₁, e₁], hst₁ φ _ ho₁, hst₁ φ _ hu₁⟩,
    ⟨N₂, B₂, hB₂, by rw [hm, hs₂, e₂], hst₂ φ _ ho₂, hst₂ φ _ hu₂⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp, union_arcSet_inter hξ hc hφc, ep]
  · rw [hm, union_arcSet_inter hξ hc hφc, em]
  · rw [h0, union_arcSet_inter hξ hc hφc, e0]
  · rw [hi, union_arcSet_inter hξ hc hφc, ei]
  · rw [hp, hm, union_sdiff_distrib, union_sdiff_distrib, dm]
  · rw [hp, h0, union_sdiff_distrib, union_sdiff_distrib, d0]
  · rw [hp, hi, union_sdiff_distrib, union_sdiff_distrib, di]

/-- **The closures of a coned twist form a twist of framed links.**  If a coned relative link of
the cylinder is obtained from another by a positive twist of the framing, then so is its closure
by an outer system from the closure of the other. -/
theorem isFramingTwist_closure (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {n : ℕ}
    (ξ : Fin (2 * n) → ℝ → E3) (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    (m' : Equiv.Perm (Fin (2 * n))) {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    {c : Fin n → ℝ × ℝ → E3} (hc : IsOuterSystem ε' ξ m' c) {L L' : Set E3}
    (h : IsConedTwist o ξ ε L L') {K K' : FramedLink 𝓘(ℝ, E3) E3}
    (hK : (K : Set E3) = L ∪ arcSet c) (hK' : (K' : Set E3) = L' ∪ arcSet c) :
    IsFramingTwist o K K' := by
  obtain ⟨-, φ, hφ, hφc, ⟨n₁, m₁, b₁, a₁, hp₁, hc₁, e₁, hf₁⟩, e, e', d⟩ := h
  obtain ⟨N₁, B₁, hB₁, hs₁, hst₁⟩ := exists_closure ξ hξ m' hε hε' hc hp₁ hc₁
  refine ⟨φ, hφ, ⟨N₁, B₁, hB₁, by rw [hK, hs₁, e₁], hst₁ φ _ hf₁⟩, ?_, ?_, ?_⟩
  · rw [hK, union_arcSet_inter hξ hc hφc, e]
  · rw [hK', union_arcSet_inter hξ hc hφc, e']
  · rw [hK, hK', union_sdiff_distrib, union_sdiff_distrib, d]

set_option linter.unusedVariables false in
/-- **The closure of a union with a trivial knot.**  If a coned relative link of the cylinder
is the union of another with a trivial framed knot, then its closure by an outer system is the
union of the closure of the other with that trivial framed knot. -/
theorem isTrivialUnion_closure (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {n : ℕ}
    (ξ : Fin (2 * n) → ℝ → E3) (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    (m' : Equiv.Perm (Fin (2 * n))) {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    {c : Fin n → ℝ × ℝ → E3} (hc : IsOuterSystem ε' ξ m' c) {L L' : Set E3}
    (h : IsConedTrivialUnion o ξ ε L L') {K K' : FramedLink 𝓘(ℝ, E3) E3}
    (hK : (K : Set E3) = L ∪ arcSet c) (hK' : (K' : Set E3) = L' ∪ arcSet c) :
    IsTrivialUnion o K K' := by
  obtain ⟨-, -, φ, hφ, hφc, hd, rfl⟩ := h
  refine ⟨φ, hφ, ?_, ?_⟩
  · rw [hK, disjoint_union_right]
    exact ⟨hd, (hc.disjoint_interior_arcSet hξ).mono_left hφc⟩
  · rw [hK', hK, union_right_comm]

end RelKauffmanCylinder

end Skein
