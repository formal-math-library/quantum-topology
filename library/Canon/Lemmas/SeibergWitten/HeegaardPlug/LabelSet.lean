/-
Sets of pairs near the generators of a plug, with degrees.
-/
import Canon.Lemmas.MonopoleFloer.Lines.GradedLabels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ChainDegree
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelSection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineLength
import Canon.Lemmas.SeibergWitten.MovingPath.Basic

/-!
# Pairs with labels

For large perturbations of a plug the solutions of the Seiberg-Witten equations are near generators
of the Heegaard diagram. The sets of the pairs near the generators, with a degree, are the labels of
the solutions. The field of the plug may move in a small set without changing them.

## Main definitions

* `SeibergWitten.HeegaardPlug.PlugField.labelSet`: the pairs near a generator.
* `SeibergWitten.HeegaardPlug.PlugField.gradedSet`: these pairs, with a degree.
* `SeibergWitten.HeegaardPlug.PlugField.IsMotion`: fields that move in a small set.
* `SeibergWitten.HeegaardPlug.HasDegrees`: degrees that fall along holomorphic discs.
-/

open ContinuousLog Filter FloerAnalysis HeegaardFloer Manifold Metric Set SymmetricProductSpace
open Topology
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

namespace PlugField

variable {thin : Set (S × ℝ)} (F : PlugField o ι a b c thin T L)

/-- The pairs near the generator `[y, k]`, for perturbations of the strength `r`: the spinor divided
by `√r` is near that of a pair with this label. The spinors belong to the unit field `n`. -/
def labelSet (n : M → Fin 3 → ℝ) (ε r : ℝ) (y : SymmetricProductSpace S g) (k : ℕ) :
    Set (MonopoleFloer.Field M) :=
  {x | ∃ x', MonopoleFloer.IsSmoothField x' ∧ F.HasLabel n ε y k x' ∧
    ∀ z, ‖(√r)⁻¹ • x.2 z - x'.2 z‖ < 1 / 32}

/-- The pairs near the generator `[y q, k]` with the label `l.label = (q, k)`, if its action is at
most `c₀`, with the degree `l.degree`. Degrees fall where the numbers `E` grow. -/
def gradedSet (n : M → Fin 3 → ℝ) (ε r c₀ : ℝ)
    (E : SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ) {J : Type*}
    (y : J → SymmetricProductSpace S g)
    (l : MonopoleFloer.GradedLabel fun q : J × ℕ => F.action (y q.1) + q.2) :
    Set (MonopoleFloer.Field M) :=
  {x | F.action (y l.label.1) + l.label.2 ≤ c₀ ∧ x ∈ F.labelSet n ε r (y l.label.1) l.label.2 ∧
    E (y l.label.1, l.label.2) (x.1, (√r)⁻¹ • x.2) = -l.degree}

/-- The field `v` moves in the set `A`, where it may have any values. Off `A` it is the field of the
plug, and `f` is the opposite frame. The field rests at early and late times, and `κ` bounds its
derivatives. -/
structure IsMotion (A : Set M) (f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) (κ : ℝ)
    (v : ℝ → M → Fin 3 → ℝ) : Prop where
  smooth : IsSmoothFunctionFamily v
  exists_eq : ∃ S : ℝ, ∀ t, v t = v (max (-S) (min S t))
  derivSize_le (t : ℝ) (x : M) : MovingPath.derivSize f 2 v t x ≤ κ
  frame_eq (k : Fin 3) (x : M) (hx : x ∉ A) : f k x = -F.frame k x
  eq_field (t : ℝ) (x : M) (hx : x ∉ A) : v t x = F.field x

end PlugField

variable [RiemannSurface S] [Nonempty S] [CompactSpace S] {thin : ℕ → Set (S × ℝ)}

/-- The numbers `E n r q z` are degrees of the pairs `z` near the generator `q`: they agree with the
degrees of the references `Ref`, up to a function `e` of the phases over `K`. For the generators in
`Q` they fall from one number of zeros near the short orbit to the next one, and between references
that follow a holomorphic disc they fall by its index. -/
structure HasDegrees (F : ∀ n, PlugField o ι a b c (thin n) T L) (d : M → Fin 3 → ℝ) (K : Set S)
    (Q : Set (SymmetricProductSpace S g))
    (Ref : ℕ → ℝ → SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ → Prop)
    (E : ℕ → ℝ → SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ)
    (e : ℕ → ℝ → LogClasses K → ℤ) : Prop where
  eventually_eq : ∀ᶠ n in atTop, ∀ᶠ r in atTop, ∀ q z w, (F n).IsClear d K z →
    (F n).IsClear d K w → (∀ δ, Ref n r q w δ → E n r q z = δ + e n r ((F n).phaseClass d K z w)) ∧
      ((F n).phaseClass d K z w = 1 → E n r q z = E n r q w)
  eventually_two_le (x : SymmetricProductSpace S g) (hx : x ∈ Q) (k : ℕ)
    (hk : ((k + 1 : ℕ) : ℝ) < T) : ∀ᶠ n in atTop, ∀ᶠ r in atTop, ∀ z, (F n).IsClear d K z →
      2 ≤ E n r (x, k) z - E n r (x, k + 1) z
  mem_closure (y x : SymmetricProductSpace S g) (hy : y ∈ Q) (hx : x ∈ Q)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g))
    (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) y x u) (μ : ℤ)
    (n l : ℕ) (h : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hμ : HasMaslovIndex SymmetricProductSpace.mk (fun j => range (a j)) (fun j => range (b j)) y x
      u μ)
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
      (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩) n) (hl : ((l + n : ℕ) : ℝ) < T) :
    u ∈ closure {v | HasStart F d K Ref (y, l) (x, l + n) μ v}

end SeibergWitten.HeegaardPlug
