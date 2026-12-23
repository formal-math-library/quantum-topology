/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.ThirdQuotient.SignedAut
import Canon.Lemmas.TopologicalTheories.Subfactor.TwoDTwo.Objects

/-!
# The exchange of the arms of the larger 2D2 graph

The exchange of the two arms, with the sign `-1` on the horizontal edge `{3, 9}`, is a connection
of dimension one of the larger 2D2 graph to itself. Its square is the unit, it carries `τ` to
`σ`, and `τ` is its own conjugate.

## Main definitions

* `FarTopology.Subfactor.ThirdQuotient.armConn`, `armShape`: the connection.

## Main statements

* `FarTopology.Subfactor.ThirdQuotient.arm_sq_mem_flat`, `arm_tau_mem_flat`,
  `tau_conj_mem_flat`.
-/

open Subfactor

namespace FarTopology.Subfactor.ThirdQuotient

open TwoDTwo

/-- The exchange of the arms as a permutation. -/
def armEquiv : bigGraph.V ≃ bigGraph.V where
  toFun := armSwap
  invFun := armSwap
  left_inv := show ∀ a : Fin 10, armSwap (armSwap a) = a by decide
  right_inv := show ∀ a : Fin 10, armSwap (armSwap a) = a by decide

/-- The exchange preserves the edges. -/
theorem adj_armEquiv (a b : bigGraph.V) :
    bigGraph.adj (armEquiv a) (armEquiv b) ↔ bigGraph.adj a b :=
  iff_of_eq ((show ∀ a b : Fin 10, (bigAdjTable (armSwap a) (armSwap b) = true) =
    (bigAdjTable a b = true) by simp only [eq_iff_iff]; decide) a b)

/-- The exchange preserves the colours and the weights. -/
theorem bigWeight_armSwap : ∀ a : Fin 10,
    bigEven (armSwap a) = bigEven a ∧ bigWeight (armSwap a) = bigWeight a := by
  decide

/-- The sign of a horizontal edge. -/
def armUnit (a b : Fin 10) : ℤˣ :=
  if (a = 3 ∧ b = 9) ∨ (a = 9 ∧ b = 3) then -1 else 1

/-- The connection of the signed exchange of the arms. -/
@[reducible] noncomputable def armConn : Connection bigGraph bigGraph :=
  signedAut armEquiv adj_armEquiv
    (fun a => iff_of_eq (congrArg (· = true) (bigWeight_armSwap a).1))
    (fun a => congrArg₂ (fun c w => colourFactor c * value w) (bigWeight_armSwap a).1
      (bigWeight_armSwap a).2)
    armUnit (show ∀ a b : Fin 10, armUnit a b = armUnit b a by decide)

/-- The connection of the exchange in the category of connections. -/
noncomputable abbrev armObj : ConnCat bigGraph :=
  armConn

/-- The exchange with its scaled presentation. -/
noncomputable def armShape : BigShape :=
  .leaf armConn
    (signedAutScaling _ _ _ _ _ _ (fun a => congrArg value (bigWeight_armSwap a).2) bigGauge_pos)
    (fun a => [a]) (fun _ _ => List.mem_singleton) (fun a => List.nodup_singleton a)

/-- The conjugate of the first connection of dimension `φ`. -/
noncomputable def tauDualShape : BigShape :=
  .leaf tauData.toConnection.dual tauData.dualScaling (fun a => outEdges tauLower a)
    (show ∀ a e, e ∈ outEdges tauLower a ↔ tauLower e = a by decide)
    (show ∀ a, (outEdges tauLower a).Nodup by decide)

/-- The products `σ ε` and `ε τ` for the exchange `ε`. -/
noncomputable def pairShape (A B : BigShape) : BigShape :=
  .node bigGauge_pos A B

/-- The entries of the field from the unit to the square of the exchange. -/
def armSquareTable :
    List (((Fin 10 × Fin 10) × Fin 10) × CellRing) :=
  [(((0, 0), 0), -1), (((1, 1), 1), -1), (((2, 5), 2), -1), (((3, 4), 3), -1), (((4, 3), 4), -1),
    (((5, 2), 5), -1), (((6, 6), 6), -1), (((7, 8), 7), -1), (((8, 7), 8), -1), (((9, 9), 9), 1)]

/-- The entries of the field from `ε τ` to `σ ε`. -/
def armTauTable :
    List (((Fin 15 × Fin 10) × (Fin 10 × Fin 15)) × CellRing) :=
  [(((0, 5), (0, 0)), 1), (((1, 1), (1, 1)), 1), (((2, 4), (1, 2)), 1), (((3, 0), (5, 3)), 1),
    (((4, 5), (5, 4)), 1), (((5, 1), (4, 5)), 1), (((6, 3), (3, 6)), 1), (((7, 2), (3, 7)), 1),
    (((8, 3), (2, 8)), 1), (((9, 8), (6, 9)), 1), (((10, 6), (8, 10)), 1), (((11, 8), (8, 11)), 1),
    (((12, 7), (7, 12)), 1), (((13, 9), (7, 13)), -1), (((14, 7), (9, 14)), 1)]

/-- The entries of the field from the conjugate of `τ` to `τ`. -/
def tauConjTable :
    List ((Fin 15 × Fin 15) × CellRing) :=
  [((0, 3), 1), ((1, 1), 1), ((2, 5), 1), ((3, 0), 1), ((4, 4), 1), ((5, 2), 1), ((6, 6), 1),
    ((7, 8), 1), ((8, 7), 1), ((9, 10), 1), ((10, 9), 1), ((11, 11), 1), ((12, 12), 1),
    ((13, 14), 1), ((14, 13), 1)]

/-- A non-zero flat field from the unit to the square of the exchange. -/
theorem arm_sq_mem_flat :
    ∃ c, c ∈ Connection.Flat oneShape.conn (squareShape armShape).conn ∧ c ≠ 0 :=
  exists_mem_flat_of_table oneShape (squareShape armShape)
    (fun f e => tableEntry armSquareTable f e) (by decide +kernel)
    ((9, 9) : (Fin 10 × Fin 10)) (9 : Fin 10)
    ⟨trivial, trivial, by decide⟩ trivial (by decide +kernel) (by decide +kernel)

/-- A non-zero flat field from `ε τ` to `σ ε`. -/
theorem arm_tau_mem_flat :
    ∃ c, c ∈ Connection.Flat (pairShape armShape tauShape).conn
      (pairShape sigmaShape armShape).conn ∧ c ≠ 0 :=
  exists_mem_flat_of_table (pairShape armShape tauShape) (pairShape sigmaShape armShape)
    (fun f e => tableEntry armTauTable f e) (by decide +kernel)
    ((1, 1) : (Fin 15 × Fin 10)) ((1, 1) : (Fin 10 × Fin 15))
    ⟨trivial, trivial, by decide⟩ ⟨trivial, trivial, by decide⟩ (by decide +kernel)
    (by decide +kernel)

/-- A non-zero flat field from the conjugate of `τ` to `τ`. -/
theorem tau_conj_mem_flat :
    ∃ c, c ∈ Connection.Flat tauDualShape.conn tauShape.conn ∧ c ≠ 0 :=
  exists_mem_flat_of_table tauDualShape tauShape
    (fun f e => tableEntry tauConjTable f e) (by decide +kernel)
    (1 : Fin 15) (1 : Fin 15) trivial trivial (by decide +kernel) (by decide +kernel)

end FarTopology.Subfactor.ThirdQuotient
