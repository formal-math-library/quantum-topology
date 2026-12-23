/-
Surgery presentations of closed manifolds with a cable.
-/
import Canon.Lemmas.Kirby.BraidExterior.Closure
import Canon.Lemmas.Kirby.BraidExterior.SameExteriorTrans
import Canon.Lemmas.Kirby.CableSpace.Tube
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSurgeryValue

/-!
# Surgery presentations with a cable

A presentation of a closed manifold with an integral class records the numbers of copies of the
components and the closed braid whose exterior is that of the cable.

## Main definitions

* `SeibergWitten.TorsionSide.CablePresentation`: a surgery presentation with its cable.
-/

open scoped Manifold ContDiff
open Set Metric Module Knot SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide

/-- An integral surgery presentation of a closed manifold with an integral class positive on the
meridians, with the cable of as many copies as the values on them in the tube twisted once, which
has the exterior of a closed braid. -/
structure CablePresentation {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    [CompactSpace M] [SecondCountableTopology M] (o : Manifold.Orientation (𝓡 3) M)
    (c : (closedPiece o).H →+ ℤ) where
  /-- One less than the number of components. -/
  num : ℕ
  /-- The link. -/
  link : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (num + 1)
  /-- The tube of the surgery. -/
  tube : Tube link
  /-- The map of the surgery. -/
  map : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M
  /-- The meridians. -/
  meridian : Fin (num + 1) → C(Circle, M)
  /-- The numbers of copies. -/
  copies : Fin (num + 1) → ℕ
  /-- The map is that of an integral surgery. -/
  isSurgeryMap : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) tube 0 1 o map
  /-- The meridians are those of the tube. -/
  meridian_eq : ∀ i (z : Circle), meridian i z = map (tube i (0, (z : ℂ)))
  /-- There is at least one copy of each component. -/
  one_le_copies : ∀ i, 1 ≤ copies i
  /-- They are the values of the class. -/
  apply_meridian : ∀ i, c ((closedPiece o).classMap
    (integralH1.map (meridian i) integralH1.circleGenerator)) = (copies i : ℤ)
  /-- The twisted tube keeps the orientation. -/
  preservesOrientation :
    (tube.twist fun _ => 1).PreservesOrientation (Manifold.sphereOrientation 3)
  /-- In it the numbers are the values on the parallels. -/
  sum_linkingMatrix_mul : ∀ i, ∑ j, link.linkingMatrix
    (fun l => ((tube.twist fun _ => 1).corePair l).sphereLinkingNumber 0 1) i j * (copies j : ℤ) =
      (copies i : ℤ)
  /-- One less than the number of strands. -/
  strands : ℕ
  /-- The braid. -/
  braid : Braid.BraidGroup (strands + 1)
  /-- A closure of it with a tube. -/
  closure : Braid.ClosureTube braid
  /-- The cable has the same exterior. -/
  sameExterior : ((tube.twist fun _ => 1).cableTube copies).SameExterior closure.tube

namespace CablePresentation

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
  {o : Manifold.Orientation (𝓡 3) M} {c : (closedPiece o).H →+ ℤ} (p : CablePresentation o c)

/-- The exponents of the cores of the surgery. -/
def cores : List ℤ :=
  List.ofFn fun i =>
    -c ((closedPiece o).classMap (integralH1.map (p.meridian i) integralH1.circleGenerator))

/-- The exponents of the cable. -/
def cable : List ℤ :=
  (List.ofFn fun i => List.replicate (p.copies i - 1) (p.copies i : ℤ)).flatten

/-- No exponent of the cable is zero. -/
theorem cable_ne_zero : ∀ l ∈ p.cable, l ≠ 0 := fun l hl => by
  obtain ⟨_, hl', hl⟩ := List.mem_flatten.1 hl
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl'
  rw [List.eq_of_mem_replicate hl]
  exact_mod_cast (Nat.one_le_iff_ne_zero.1 (p.one_le_copies i))

end CablePresentation

end SeibergWitten.TorsionSide

end
