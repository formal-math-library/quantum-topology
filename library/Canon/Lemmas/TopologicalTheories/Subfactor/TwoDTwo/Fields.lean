/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.TwoDTwo.Connection
import Canon.Lemmas.TopologicalTheories.Subfactor.TwoDTwo.Tau
import Canon.Lemmas.Subfactor.Connection.Shape

/-!
# Flat fields between the connections of the 2D2 pair

For the connection `α` of the 2D2 pair and the two connections `τ`, `σ` of dimension the golden
ratio there are non-zero flat fields from `1` and `τ` to `τ τ`, from `1` and `σ` to `σ σ`, from
`τ σ τ` to `σ τ σ` and from `τ σ τ` to `α ᾱ`. In the scaled gauge they are short tables of
elements of `ℤ[√φ]`, whose intertwining equations are checked by evaluation.

## Main statements

* `FarTopology.Subfactor.TwoDTwo.exists_mem_flat_of_table`: a table gives a flat field.
* `FarTopology.Subfactor.TwoDTwo.unit_tau_mem_flat`, `tau_tau_mem_flat`,
  `unit_sigma_mem_flat`, `sigma_sigma_mem_flat`, `braid_mem_flat`, `gen_mem_flat`.
-/

open Subfactor

namespace FarTopology.Subfactor.TwoDTwo

/-- The gauge weights of the larger graph. -/
noncomputable abbrev bigGauge : bigGraph.V → ℝ :=
  fun a => value (bigWeight a)

/-- The gauge weights of the larger graph are positive. -/
theorem bigGauge_pos (a : bigGraph.V) : 0 < bigGauge a :=
  tauData.νK_pos a

/-- Iterated products of connections of the larger graph to itself. -/
abbrev BigShape : Type 1 :=
  Shape value bigGraph bigGraph bigGauge bigGauge

/-- The identity connection. -/
noncomputable def oneShape : BigShape :=
  .leaf (Connection.one bigGraph)
    (Connection.Scaling.ofAut (Equiv.refl _) (fun _ _ => Iff.rfl) (fun _ => Iff.rfl)
      (fun _ => rfl) (fun _ => rfl) bigGauge_pos)
    (fun a => [a]) (fun _ _ => List.mem_singleton) (fun a => List.nodup_singleton a)

/-- The edges out of each vertex, of fifteen edges with the given upper ends. -/
def outEdges (up : Fin 15 → Fin 10) (a : Fin 10) : List (Fin 15) :=
  (List.finRange 15).filter fun e => up e = a

/-- The edges out of a vertex are those with this upper end. -/
theorem mem_outEdges (up : Fin 15 → Fin 10) (a : Fin 10) (e : Fin 15) :
    e ∈ outEdges up a ↔ up e = a := by
  simp [outEdges]

/-- The edges out of a vertex are different. -/
theorem nodup_outEdges (up : Fin 15 → Fin 10) (a : Fin 10) : (outEdges up a).Nodup :=
  (List.nodup_finRange 15).filter _

/-- The edges out of a vertex of the larger graph towards the smaller one. -/
def upperEdges (a : Fin 10) : List (Fin 18) :=
  (List.finRange 18).filter fun e => upper e = a

/-- The edges into a vertex of the smaller graph. -/
def lowerEdges (b : Fin 8) : List (Fin 18) :=
  (List.finRange 18).filter fun e => lower e = b

/-- The edges out of a vertex are those with this upper end. -/
theorem mem_upperEdges (a : Fin 10) (e : Fin 18) : e ∈ upperEdges a ↔ upper e = a := by
  simp [upperEdges]

/-- The edges into a vertex are those with this lower end. -/
theorem mem_lowerEdges (b : Fin 8) (e : Fin 18) : e ∈ lowerEdges b ↔ lower e = b := by
  simp [lowerEdges]

/-- The edges out of a vertex are different. -/
theorem nodup_upperEdges (a : Fin 10) : (upperEdges a).Nodup :=
  (List.nodup_finRange 18).filter _

/-- The edges into a vertex are different. -/
theorem nodup_lowerEdges (b : Fin 8) : (lowerEdges b).Nodup :=
  (List.nodup_finRange 18).filter _

/-- The first connection. -/
noncomputable def tauShape : BigShape :=
  .leaf tauData.toConnection tauData.scaling (outEdges tauUpper) (mem_outEdges tauUpper)
    (nodup_outEdges tauUpper)

/-- The second connection. -/
noncomputable def sigmaShape : BigShape :=
  .leaf sigmaData.toConnection sigmaData.scaling (outEdges sigmaUpper) (mem_outEdges sigmaUpper)
    (nodup_outEdges sigmaUpper)

/-- The connection `α ᾱ`. -/
noncomputable def generatorShape : BigShape :=
  .node data.νL_pos
    (.leaf conn data.scaling upperEdges mem_upperEdges nodup_upperEdges)
    (.leaf conn.dual data.dualScaling lowerEdges mem_lowerEdges nodup_lowerEdges)

/-- The square of a connection. -/
noncomputable def squareShape (A : BigShape) : BigShape :=
  .node bigGauge_pos A A

/-- The product `(A B) A`. -/
noncomputable def wordShape (A B : BigShape) : BigShape :=
  .node bigGauge_pos (.node bigGauge_pos A B) A

/-- An entry of a table. -/
def tableEntry {α β : Type} [BEq α] [BEq β] (T : List ((α × β) × CellRing)) (f : α) (e : β) :
    CellRing :=
  (T.lookup (f, e)).getD 0

/-- A table cut down to parallel paths. -/
noncomputable def parallelPart {sh sh' : BigShape} (c : sh'.Plain → sh.Plain → CellRing)
    (f : sh'.Plain) (e : sh.Plain) : CellRing :=
  if sh'.startOf f = sh.startOf e ∧ sh'.endOf f = sh.endOf e then c f e else 0

/-- The intertwining equations of a table at two vertices. -/
def FlatAtPair (sh sh' : BigShape) (c : sh'.Plain → sh.Plain → CellRing) (a a' : Fin 10) : Prop :=
  sh'.AllFrom a fun f => sh.AllFrom a' fun e' =>
    sh'.plainκ * ((sh.sumFrom a fun e => parallelPart c f e * sh.plainS e e') * sh.plainD e') =
      sh.plainκ * sh'.sumFrom a' fun f' => sh'.plainS f f' * sh'.plainD f' * parallelPart c f' e'

/-- The equations at two vertices are decidable. -/
noncomputable instance (sh sh' : BigShape) (c : sh'.Plain → sh.Plain → CellRing)
    (a a' : Fin 10) : Decidable (FlatAtPair sh sh' c a a') := by
  unfold FlatAtPair
  infer_instance

/-- A table satisfying the equations, with one positive entry on two composable parallel paths,
gives a non-zero flat field. -/
theorem exists_mem_flat_of_table (sh sh' : BigShape) (c : sh'.Plain → sh.Plain → CellRing)
    (h : ∀ a a' : Fin 10, bigAdjTable a a' = true → FlatAtPair sh sh' c a a')
    (f₀ : sh'.Plain) (e₀ : sh.Plain) (hf : sh'.Composable f₀) (he : sh.Composable e₀)
    (hpar : sh'.startOf f₀ = sh.startOf e₀ ∧ sh'.endOf f₀ = sh.endOf e₀)
    (hpos : IsPos (c f₀ e₀)) : ∃ x, x ∈ Connection.Flat sh.conn sh'.conn ∧ x ≠ 0 :=
  ⟨_, Shape.flat_of_plain sh sh' (parallelPart c) (fun _ _ hfe => if_neg hfe) h,
    Shape.flat_of_plain_ne_zero sh sh' (parallelPart c) f₀ e₀ hf he (by
      rw [parallelPart, if_pos hpar]
      exact (value_pos hpos).ne')⟩

/-- The entries of the field from the unit to the square of the first connection. -/
def unitTauTable :
    List (((Fin 15 × Fin 15) × Fin 10) × CellRing) :=
  [(((0, 3), 0), ⟨1, 0, 1, 0⟩), (((1, 1), 1), ⟨-1, 0, 1, 0⟩), (((2, 5), 1), ⟨-1, 0, 1, 0⟩),
    (((3, 0), 2), ⟨0, 0, 1, 0⟩), (((4, 4), 2), ⟨0, 0, 1, 0⟩), (((5, 2), 3), ⟨1, 0, 0, 0⟩),
    (((6, 6), 4), ⟨1, 0, 0, 0⟩), (((7, 8), 4), ⟨1, 0, 0, 0⟩), (((8, 7), 5), ⟨0, 0, 1, 0⟩),
    (((9, 10), 6), ⟨1, 0, 1, 0⟩), (((10, 9), 7), ⟨0, 0, 1, 0⟩), (((11, 11), 7), ⟨0, 0, 1, 0⟩),
    (((12, 12), 8), ⟨0, 0, 1, 0⟩), (((13, 14), 8), ⟨0, 0, 1, 0⟩), (((14, 13), 9), ⟨1, 0, 1, 0⟩)]

/-- The entries of the field from the first connection to its square. -/
def tauTauTable :
    List (((Fin 15 × Fin 15) × Fin 15) × CellRing) :=
  [(((0, 4), 0), ⟨0, 0, -1, 0⟩), (((1, 1), 1), ⟨-1, 0, 1, 0⟩), (((1, 2), 2), ⟨-1, 0, 0, 0⟩),
    (((2, 5), 1), ⟨-1, 0, 0, 0⟩), (((3, 0), 4), ⟨0, 0, -1, 0⟩), (((4, 3), 3), ⟨0, 0, -1, 0⟩),
    (((4, 4), 4), ⟨1, 0, 0, 0⟩), (((5, 1), 5), ⟨-1, 0, 0, 0⟩), (((6, 6), 6), ⟨0, -1, 0, 1⟩),
    (((6, 7), 7), ⟨0, -1, 0, 0⟩), (((7, 8), 6), ⟨0, -1, 0, 0⟩), (((8, 6), 8), ⟨0, -1, 0, 0⟩),
    (((9, 11), 9), ⟨0, 0, -1, 0⟩), (((10, 9), 11), ⟨0, 0, -1, 0⟩), (((11, 10), 10), ⟨0, 0, -1, 0⟩),
    (((11, 11), 11), ⟨1, 0, 0, 0⟩), (((12, 12), 12), ⟨-1, 0, 0, 0⟩),
    (((12, 13), 13), ⟨0, 0, 1, 0⟩), (((13, 14), 12), ⟨0, 0, 1, 0⟩), (((14, 12), 14), ⟨0, 0, 1, 0⟩)]

/-- The entries of the field from the unit to the square of the second connection. -/
def unitSigmaTable :
    List (((Fin 15 × Fin 15) × Fin 10) × CellRing) :=
  [(((0, 3), 0), ⟨-1, 0, -1, 0⟩), (((1, 1), 1), ⟨1, 0, -1, 0⟩), (((2, 5), 1), ⟨1, 0, -1, 0⟩),
    (((3, 0), 5), ⟨0, 0, -1, 0⟩), (((4, 4), 5), ⟨0, 0, -1, 0⟩), (((5, 2), 4), ⟨-1, 0, 0, 0⟩),
    (((6, 6), 3), ⟨-1, 0, 0, 0⟩), (((7, 8), 3), ⟨-1, 0, 0, 0⟩), (((8, 7), 2), ⟨0, 0, -1, 0⟩),
    (((9, 10), 6), ⟨-1, 0, -1, 0⟩), (((10, 9), 8), ⟨0, 0, -1, 0⟩), (((11, 11), 8), ⟨0, 0, -1, 0⟩),
    (((12, 12), 7), ⟨0, 0, -1, 0⟩), (((13, 14), 7), ⟨0, 0, 1, 0⟩), (((14, 13), 9), ⟨1, 0, 1, 0⟩)]

/-- The entries of the field from the second connection to its square. -/
def sigmaSigmaTable :
    List (((Fin 15 × Fin 15) × Fin 15) × CellRing) :=
  [(((0, 4), 0), ⟨0, 0, -1, 0⟩), (((1, 1), 1), ⟨-1, 0, 1, 0⟩), (((1, 2), 2), ⟨-1, 0, 0, 0⟩),
    (((2, 5), 1), ⟨-1, 0, 0, 0⟩), (((3, 0), 4), ⟨0, 0, -1, 0⟩), (((4, 3), 3), ⟨0, 0, -1, 0⟩),
    (((4, 4), 4), ⟨1, 0, 0, 0⟩), (((5, 1), 5), ⟨-1, 0, 0, 0⟩), (((6, 6), 6), ⟨0, -1, 0, 1⟩),
    (((6, 7), 7), ⟨0, -1, 0, 0⟩), (((7, 8), 6), ⟨0, -1, 0, 0⟩), (((8, 6), 8), ⟨0, -1, 0, 0⟩),
    (((9, 11), 9), ⟨0, 0, -1, 0⟩), (((10, 9), 11), ⟨0, 0, -1, 0⟩), (((11, 10), 10), ⟨0, 0, -1, 0⟩),
    (((11, 11), 11), ⟨1, 0, 0, 0⟩), (((12, 12), 12), ⟨-1, 0, 0, 0⟩),
    (((12, 13), 13), ⟨0, 0, 1, 0⟩), (((13, 14), 12), ⟨0, 0, -1, 0⟩),
    (((14, 12), 14), ⟨0, 0, 1, 0⟩)]

/-- The entries of the field from `(τ σ) τ` to `(σ τ) σ`. -/
def braidTable :
    List ((((Fin 15 × Fin 15) × Fin 15) × ((Fin 15 × Fin 15) × Fin 15)) × CellRing) :=
  [((((0, 8), 5), ((0, 8), 5)), ⟨-1, 0, 0, 0⟩), ((((1, 1), 1), ((1, 1), 1)), ⟨1, 0, -1, 0⟩),
    ((((1, 1), 1), ((2, 6), 5)), ⟨0, 2, 0, -1⟩), ((((1, 1), 2), ((1, 2), 6)), ⟨0, -1, 0, 1⟩),
    ((((1, 2), 6), ((1, 1), 2)), ⟨0, 1, 0, 0⟩), ((((1, 2), 7), ((2, 7), 4)), ⟨-1, 0, 1, 0⟩),
    ((((2, 6), 5), ((1, 1), 1)), ⟨0, 1, 0, 0⟩), ((((2, 6), 5), ((2, 6), 5)), ⟨-1, 0, 1, 0⟩),
    ((((2, 7), 3), ((2, 7), 3)), ⟨-1, 0, 0, 0⟩), ((((2, 7), 4), ((1, 2), 7)), ⟨0, 0, 1, 0⟩),
    ((((3, 0), 8), ((8, 5), 2)), ⟨-1, 0, -1, 0⟩), ((((4, 8), 5), ((8, 5), 1)), ⟨0, 0, 1, 0⟩),
    ((((5, 1), 1), ((6, 5), 1)), ⟨0, -1, 0, 1⟩), ((((5, 1), 2), ((7, 4), 8)), ⟨2, 0, -1, 0⟩),
    ((((5, 2), 6), ((6, 5), 2)), ⟨1, 0, 0, 0⟩), ((((5, 2), 7), ((7, 3), 0)), ⟨-2, 0, 1, 0⟩),
    ((((6, 5), 1), ((5, 1), 1)), ⟨0, 1, 0, 0⟩), ((((6, 5), 2), ((5, 2), 6)), ⟨1, 0, 0, 0⟩),
    ((((7, 3), 0), ((5, 2), 7)), ⟨-1, 0, -1, 0⟩), ((((7, 4), 8), ((5, 1), 2)), ⟨1, 0, 1, 0⟩),
    ((((8, 5), 1), ((4, 8), 5)), ⟨-1, 0, 1, 0⟩), ((((8, 5), 2), ((3, 0), 8)), ⟨-2, 0, 1, 0⟩),
    ((((9, 12), 10), ((9, 12), 10)), ⟨-1, 0, 0, 0⟩),
    ((((9, 12), 11), ((9, 13), 14)), ⟨0, 1, 0, -1⟩),
    ((((9, 13), 14), ((9, 12), 11)), ⟨0, -1, 0, 0⟩),
    ((((10, 9), 12), ((12, 10), 9)), ⟨1, 0, -1, 0⟩),
    ((((10, 9), 12), ((13, 14), 11)), ⟨0, 1, 0, -1⟩),
    ((((10, 9), 13), ((12, 11), 13)), ⟨0, -1, 0, 0⟩),
    ((((11, 12), 10), ((13, 14), 10)), ⟨0, -1, 0, 1⟩),
    ((((11, 12), 11), ((12, 11), 12)), ⟨-1, 0, 0, 0⟩),
    ((((11, 13), 14), ((12, 10), 9)), ⟨0, -1, 0, 1⟩),
    ((((11, 13), 14), ((13, 14), 11)), ⟨1, 0, -1, 0⟩),
    ((((12, 10), 9), ((10, 9), 12)), ⟨1, 0, -1, 0⟩),
    ((((12, 10), 9), ((11, 13), 14)), ⟨0, -1, 0, 1⟩),
    ((((12, 11), 12), ((11, 12), 11)), ⟨-1, 0, 0, 0⟩),
    ((((12, 11), 13), ((10, 9), 13)), ⟨0, -1, 0, 1⟩),
    ((((13, 14), 10), ((11, 12), 10)), ⟨0, 1, 0, 0⟩),
    ((((13, 14), 11), ((10, 9), 12)), ⟨0, 1, 0, -1⟩),
    ((((13, 14), 11), ((11, 13), 14)), ⟨1, 0, -1, 0⟩),
    ((((14, 10), 9), ((14, 11), 12)), ⟨0, 1, 0, 0⟩),
    ((((14, 11), 12), ((14, 10), 9)), ⟨0, 1, 0, -1⟩),
    ((((14, 11), 13), ((14, 11), 13)), ⟨1, 0, 0, 0⟩)]

/-- The entries of the field from `(τ σ) τ` to `α ᾱ`. -/
def generatorTable :
    List (((Fin 18 × Fin 18) × ((Fin 15 × Fin 15) × Fin 15)) × CellRing) :=
  [(((0, 1), ((0, 8), 5)), ⟨0, 0, -1, 0⟩), (((1, 0), ((2, 7), 3)), ⟨0, 0, -1, 0⟩),
    (((1, 1), ((1, 1), 1)), ⟨1, 0, 1, 0⟩), (((1, 1), ((2, 6), 5)), ⟨0, 1, 0, -1⟩),
    (((2, 2), ((1, 1), 1)), ⟨0, 0, -2, 0⟩), (((2, 2), ((2, 6), 5)), ⟨0, 2, 0, -2⟩),
    (((2, 4), ((2, 7), 4)), ⟨0, -2, 0, 0⟩), (((2, 7), ((1, 2), 6)), ⟨0, 0, 0, 2⟩),
    (((3, 3), ((2, 6), 5)), ⟨0, 2, 0, 0⟩), (((3, 5), ((1, 1), 2)), ⟨-2, 0, -2, 0⟩),
    (((3, 9), ((1, 2), 7)), ⟨0, 0, 0, 2⟩), (((4, 2), ((4, 8), 5)), ⟨0, -2, 0, 0⟩),
    (((4, 7), ((3, 0), 8)), ⟨0, -2, 0, 2⟩), (((5, 3), ((5, 1), 1)), ⟨-2, 0, -2, 0⟩),
    (((5, 5), ((5, 1), 2)), ⟨0, 0, 2, 0⟩), (((5, 9), ((5, 2), 7)), ⟨0, 0, 0, 2⟩),
    (((6, 6), ((5, 1), 2)), ⟨-1, 0, -1, 0⟩), (((6, 8), ((5, 2), 6)), ⟨1, 0, 1, 0⟩),
    (((7, 2), ((6, 5), 1)), ⟨0, 0, 0, 2⟩), (((7, 4), ((7, 3), 0)), ⟨0, -2, 0, 2⟩),
    (((7, 7), ((7, 4), 8)), ⟨2, 0, -2, 0⟩), (((8, 6), ((6, 5), 2)), ⟨1, 0, 1, 0⟩),
    (((8, 8), ((7, 4), 8)), ⟨1, 0, 0, 0⟩), (((9, 3), ((8, 5), 1)), ⟨0, 0, 0, 2⟩),
    (((9, 5), ((8, 5), 2)), ⟨0, 0, 0, 2⟩), (((10, 10), ((9, 12), 10)), ⟨-2, 0, -2, 0⟩),
    (((11, 11), ((9, 12), 10)), ⟨-2, 0, 2, 0⟩), (((11, 12), ((9, 12), 11)), ⟨-2, 0, 0, 0⟩),
    (((11, 14), ((9, 13), 14)), ⟨0, -2, 0, 2⟩), (((12, 11), ((11, 12), 10)), ⟨-2, 0, 0, 0⟩),
    (((12, 12), ((11, 12), 11)), ⟨-1, 0, 0, 0⟩), (((12, 14), ((10, 9), 12)), ⟨1, 0, 0, 0⟩),
    (((12, 14), ((11, 13), 14)), ⟨0, -2, 0, 1⟩), (((13, 13), ((11, 12), 11)), ⟨1, 0, 0, 0⟩),
    (((13, 15), ((10, 9), 12)), ⟨0, 2, 0, -1⟩), (((13, 15), ((11, 13), 14)), ⟨1, 0, 0, 0⟩),
    (((13, 16), ((10, 9), 13)), ⟨0, 2, 0, -2⟩), (((14, 11), ((13, 14), 10)), ⟨0, 2, 0, -2⟩),
    (((14, 12), ((12, 10), 9)), ⟨1, 0, 0, 0⟩), (((14, 12), ((13, 14), 11)), ⟨0, 2, 0, -1⟩),
    (((14, 14), ((12, 11), 12)), ⟨-1, 0, 0, 0⟩), (((15, 13), ((12, 10), 9)), ⟨0, 2, 0, -1⟩),
    (((15, 13), ((13, 14), 11)), ⟨-1, 0, 0, 0⟩), (((15, 15), ((12, 11), 12)), ⟨1, 0, 0, 0⟩),
    (((15, 16), ((12, 11), 13)), ⟨2, 0, 0, 0⟩), (((16, 13), ((14, 10), 9)), ⟨0, 2, 0, -2⟩),
    (((16, 15), ((14, 11), 12)), ⟨2, 0, 0, 0⟩), (((16, 16), ((14, 11), 13)), ⟨2, 0, -2, 0⟩),
    (((17, 17), ((14, 11), 13)), ⟨2, 0, 2, 0⟩)]

/-- A non-zero flat field from the unit to the square of the first connection. -/
theorem unit_tau_mem_flat :
    ∃ c, c ∈ Connection.Flat oneShape.conn (squareShape tauShape).conn ∧ c ≠ 0 :=
  exists_mem_flat_of_table oneShape (squareShape tauShape) (fun f e => tableEntry unitTauTable f e)
    (by decide +kernel) ((0, 3) : (Fin 15 × Fin 15)) (0 : Fin 10)
    ⟨trivial, trivial, by decide⟩ trivial (by decide +kernel) (by decide +kernel)

/-- A non-zero flat field from the first connection to its square. -/
theorem tau_tau_mem_flat :
    ∃ c, c ∈ Connection.Flat tauShape.conn (squareShape tauShape).conn ∧ c ≠ 0 :=
  exists_mem_flat_of_table tauShape (squareShape tauShape) (fun f e => tableEntry tauTauTable f e)
    (by decide +kernel) ((4, 4) : (Fin 15 × Fin 15)) (4 : Fin 15)
    ⟨trivial, trivial, by decide⟩ trivial (by decide +kernel) (by decide +kernel)

/-- A non-zero flat field from the unit to the square of the second connection. -/
theorem unit_sigma_mem_flat :
    ∃ c, c ∈ Connection.Flat oneShape.conn (squareShape sigmaShape).conn ∧ c ≠ 0 :=
  exists_mem_flat_of_table oneShape (squareShape sigmaShape)
    (fun f e => tableEntry unitSigmaTable f e)
    (by decide +kernel) ((13, 14) : (Fin 15 × Fin 15)) (7 : Fin 10)
    ⟨trivial, trivial, by decide⟩ trivial (by decide +kernel) (by decide +kernel)

/-- A non-zero flat field from the second connection to its square. -/
theorem sigma_sigma_mem_flat :
    ∃ c, c ∈ Connection.Flat sigmaShape.conn (squareShape sigmaShape).conn ∧ c ≠ 0 :=
  exists_mem_flat_of_table sigmaShape (squareShape sigmaShape)
    (fun f e => tableEntry sigmaSigmaTable f e)
    (by decide +kernel) ((4, 4) : (Fin 15 × Fin 15)) (4 : Fin 15)
    ⟨trivial, trivial, by decide⟩ trivial (by decide +kernel) (by decide +kernel)

/-- A non-zero flat field from `(τ σ) τ` to `(σ τ) σ`. -/
theorem braid_mem_flat :
    ∃ c, c ∈ Connection.Flat (wordShape tauShape sigmaShape).conn
      (wordShape sigmaShape tauShape).conn ∧
      c ≠ 0 :=
  exists_mem_flat_of_table (wordShape tauShape sigmaShape) (wordShape sigmaShape tauShape)
    (fun f e => tableEntry braidTable f e) (by decide +kernel)
    (((1, 2), 6) : ((Fin 15 × Fin 15) × Fin 15))
    (((1, 1), 2) : ((Fin 15 × Fin 15) × Fin 15))
    ⟨⟨trivial, trivial, by decide⟩, trivial, by decide⟩
    ⟨⟨trivial, trivial, by decide⟩, trivial, by decide⟩ (by decide +kernel) (by decide +kernel)

/-- A non-zero flat field from `(τ σ) τ` to `α ᾱ`. -/
theorem gen_mem_flat :
    ∃ c, c ∈ Connection.Flat (wordShape tauShape sigmaShape).conn generatorShape.conn ∧
      c ≠ 0 :=
  exists_mem_flat_of_table (wordShape tauShape sigmaShape) generatorShape
    (fun f e => tableEntry generatorTable f e) (by decide +kernel)
    ((1, 1) : (Fin 18 × Fin 18))
    (((1, 1), 1) : ((Fin 15 × Fin 15) × Fin 15))
    ⟨trivial, trivial, by decide⟩
    ⟨⟨trivial, trivial, by decide⟩, trivial, by decide⟩ (by decide +kernel) (by decide +kernel)

end FarTopology.Subfactor.TwoDTwo
