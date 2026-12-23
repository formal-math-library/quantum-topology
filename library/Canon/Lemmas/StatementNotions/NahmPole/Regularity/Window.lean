/-
Coordinate windows of solutions with a Nahm pole.
-/
import Canon.Gauge.MatrixBundle
import Canon.Gauge.NahmPole
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.FrameCalculus

/-!
# Windows at a Nahm pole

A window is an open set of coordinates with a coframe of the product form, on whose part `y > 0`
smooth fields solve the Kapustin–Witten equations and differ from the pole by `O(y^(ε-1))`.  It is
gauge fixed when also `∑ [t_a, Φ_a] = 0` in the coframe and all derivatives of the fields have the
bounds of the scaling, `∂^l = O(y^(-|l|-1))`.

## Main definitions

* `KapustinWitten.StatementNotions.frameComp`: components in a coframe.
* `KapustinWitten.StatementNotions.IsScaled`: the bounds of the scaling.
* `KapustinWitten.StatementNotions.IsPoleWindow`: a window.
* `KapustinWitten.StatementNotions.IsFixedWindow`: a gauge fixed window.
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace KapustinWitten.StatementNotions

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The iterated partial derivatives, the head of the list acting last. -/
def partialDeriv : List (Fin 4) → (Coord → F) → Coord → F
  | [], f => f
  | μ :: l, f => fun z => fderiv ℝ (partialDeriv l f) z (Pi.single μ 1)

/-- The bounds of the scaling of weight `s`: smooth for `y > 0`, with the derivatives of order `k`
`O(y^(s-k))` on the compact subsets of `Ω`. -/
def IsScaled (s : ℝ) (Ω : Set Coord) (f : Coord → F) : Prop :=
  ContDiffOn ℝ ∞ f (Ω ∩ upperPart) ∧ ∀ l : List (Fin 4), ∀ K, IsCompact K → K ⊆ Ω →
    ∃ C : ℝ, ∀ z ∈ K ∩ upperPart, ‖partialDeriv l f z‖ ≤ C * z 3 ^ (s - l.length)

/-- The components of a one-form in the coframe `e`. -/
def frameComp (e : Coord → Matrix (Fin 4) (Fin 4) ℝ) (p : Coord → Fin 4 → 𝔸) (z : Coord)
    (a : Fin 4) : 𝔸 :=
  ∑ μ, (e z)⁻¹ μ a • p z μ

/-- The pole `y⁻¹ ∑ t_a e^a` in coordinates. -/
def poleForm (t : Fin 3 → 𝔸) (e : Coord → Matrix (Fin 4) (Fin 4) ℝ) (z : Coord) (μ : Fin 4) : 𝔸 :=
  (z 3)⁻¹ • ∑ a : Fin 3, e z a.castSucc μ • t a

/-- A window at a Nahm pole: a product coframe on an open set and, where `y > 0`, smooth fields
with values in the Lie algebra that solve the equations and differ from the pole by
`O(y^(ε-1))`. -/
structure IsPoleWindow (G : Submonoid 𝔸) (t : Fin 3 → 𝔸) (ε : ℝ) (Ω : Set Coord)
    (e : Coord → Matrix (Fin 4) (Fin 4) ℝ) (A Φ : Coord → Fin 4 → 𝔸) : Prop where
  exponent : 0 < ε
  isOpen : IsOpen Ω
  coframe : ∀ a μ, ContDiffOn ℝ ∞ (fun z => e z a μ) Ω
  det_pos : ∀ z ∈ Ω, 0 < (e z).det
  product : ∀ z ∈ Ω, e z 3 3 = 1 ∧ ∀ a : Fin 3, e z a.castSucc 3 = 0 ∧ e z 3 a.castSucc = 0
  tangential : ∀ z ∈ Ω, ∀ z' ∈ Ω, Fin.init z = Fin.init z' → e z = e z'
  connection : ∀ μ, ContDiffOn ℝ ∞ (fun z => A z μ) (Ω ∩ upperPart)
  higgs : ∀ μ, ContDiffOn ℝ ∞ (fun z => Φ z μ) (Ω ∩ upperPart)
  mem : ∀ z ∈ Ω ∩ upperPart, ∀ μ, A z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧
    Φ z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G)
  equations : ∀ z ∈ Ω ∩ upperPart,
    jetEquations ((e z)ᵀ * e z) (divCoeff (fun w => (e w)ᵀ * e w) Ω z) (jet A z) (jet Φ z) = 0
  bound : ∀ K, IsCompact K → K ⊆ Ω → ∃ C : ℝ, ∀ z ∈ K ∩ upperPart, ∀ μ,
    ‖A z μ‖ ≤ C * z 3 ^ (ε - 1) ∧ ‖Φ z μ - poleForm t e z μ‖ ≤ C * z 3 ^ (ε - 1)

/-- A window in the algebraic gauge `∑ [t_a, Φ_a] = 0`, with the bounds of the scaling. -/
structure IsFixedWindow (G : Submonoid 𝔸) (t : Fin 3 → 𝔸) (ε : ℝ) (Ω : Set Coord)
    (e : Coord → Matrix (Fin 4) (Fin 4) ℝ) (A Φ : Coord → Fin 4 → 𝔸) : Prop where
  window : IsPoleWindow G t ε Ω e A Φ
  constraint : ∀ z ∈ Ω ∩ upperPart,
    ∑ a : Fin 3, (t a * frameComp e Φ z a.castSucc - frameComp e Φ z a.castSucc * t a) = 0
  scaled_connection : ∀ μ, IsScaled (-1) Ω fun z => A z μ
  scaled_higgs : ∀ μ, IsScaled (-1) Ω fun z => Φ z μ

end KapustinWitten.StatementNotions

end
