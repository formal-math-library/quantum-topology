import Canon.Other.Proofs.FiniteType.Kontsevich.MorseKnot
import Canon.Other.Proofs.FiniteType.ChordSpace
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Basic

/-!
# The preliminary Kontsevich integral

A pairing chooses one horizontal chord at each of the levels `t₁ > ⋯ > t_m`; each chord contributes
the logarithmic derivative, in the level, of the difference of its two moving end points, and each
descending end contributes a sign. Over the strictly decreasing non-critical levels one sums, over
all pairings, the class of the chord diagram drawn by the pairing times its weight, and integrates
with the Lebesgue measure of the levels. The value lies in chord diagrams modulo the four-term and
one-term relations; the
integral is taken after applying an arbitrary linear functional, so no norm on that space is
needed.
-/

noncomputable section

open Set MeasureTheory

namespace Canon

open FiniteType

namespace Kontsevich

variable {n m : ℕ} (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3))

/-- The height at a point of the parameter space. -/
def heightAt (a : Fin n × ℝ) : ℝ := height (γ a.1 a.2)

/-- The horizontal position at a point of the parameter space. -/
def positionAt (a : Fin n × ℝ) : ℂ := horizontal (γ a.1 a.2)

/-- The rate of change of the height along the curve. -/
def heightSpeed (a : Fin n × ℝ) : ℝ := deriv (height ∘ γ a.1) a.2

/-- The derivative `dz/dt` of the horizontal position as a function of the height, on the branch
through a point where the height speed is non-zero. -/
def branchDeriv (a : Fin n × ℝ) : ℂ := deriv (horizontal ∘ γ a.1) a.2 / (heightSpeed γ a : ℂ)

/-- The logarithmic derivative in the level `t` of `z - z'` for a horizontal chord. -/
def chordRate (c : (Fin n × ℝ) × (Fin n × ℝ)) : ℂ :=
  (branchDeriv γ c.1 - branchDeriv γ c.2) / (positionAt γ c.1 - positionAt γ c.2)

/-- The sign `-1` at a point where the curve descends and `1` elsewhere. -/
def downSign (a : Fin n × ℝ) : ℂ := if heightSpeed γ a < 0 then -1 else 1

/-- The horizontal chords at level `t`: unordered pairs of distinct parameters in one period with
height `t`, each listed once by putting the smaller (component, parameter) first. -/
def chordsAt (t : ℝ) : Set ((Fin n × ℝ) × (Fin n × ℝ)) :=
  {c | c.1.2 ∈ Ico (0 : ℝ) 1 ∧ c.2.2 ∈ Ico (0 : ℝ) 1 ∧
    heightAt γ c.1 = t ∧ heightAt γ c.2 = t ∧ (c.1.1 < c.2.1 ∨ c.1.1 = c.2.1 ∧ c.1.2 < c.2.2)}

/-- The levels that the curves reach and that are not critical values of the height. -/
def levels : Set ℝ :=
  {t | (∃ a, heightAt γ a = t) ∧ ∀ a, heightAt γ a = t → heightSpeed γ a ≠ 0}

/-- The domain of integration in degree `m`: strictly decreasing non-critical levels, the first
one on top. -/
def simplex (m : ℕ) : Set (Fin m → ℝ) := {t | StrictAnti t ∧ ∀ j, t j ∈ levels γ}

/-- The pairings at the levels `t`: one horizontal chord at each level. -/
def pairings (t : Fin m → ℝ) : Set (Fin m → (Fin n × ℝ) × (Fin n × ℝ)) :=
  {P | ∀ j, P j ∈ chordsAt γ (t j)}

/-- The two end points of each chord of a pairing; `false` is the first one. -/
def endpoints (P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)) (e : Fin m × Bool) : Fin n × ℝ :=
  if e.2 then (P e.1).2 else (P e.1).1

/-- The scalar carried by a pairing: the signs of its descending ends times the product of the
logarithmic derivatives of its chords. -/
def pairingWeight (P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)) : ℂ :=
  ∏ j, downSign γ (P j).1 * downSign γ (P j).2 * chordRate γ (P j)

open scoped Classical in
/-- However the ends on each circle are ordered, every chord is named twice in all. -/
lemma count_sorted_ends (c : Fin m × Bool → Fin n) (le : Fin m × Bool → Fin m × Bool → Bool)
    (a : Fin m) :
    ∑ x : (Skeleton.circles n).Component, (((Finset.univ.filter fun e =>
      Sum.inl (c e) = x).toList.mergeSort le).map Prod.fst).count a = 2 := by
  have key : ∀ x : (Skeleton.circles n).Component, ((((Finset.univ.filter fun e =>
      Sum.inl (c e) = x).toList.mergeSort le)).map Prod.fst).count a =
      (Finset.univ.filter fun e => Sum.inl (c e) = x ∧ e.1 = a).card := fun x => by
    rw [List.count_eq_countP, List.countP_map, (List.mergeSort_perm _ _).countP_eq,
      List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((Finset.nodup_toList _).filter _)]
    congr 1
    ext e
    simp
  simp only [key]
  rw [← Finset.card_biUnion fun x _ y _ hxy => Finset.disjoint_left.2 fun e h₁ h₂ => hxy
    (by simp only [Finset.mem_filter] at h₁ h₂; exact h₁.2.1.symm.trans h₂.2.1)]
  calc _ = (({a} : Finset (Fin m)) ×ˢ (Finset.univ : Finset Bool)).card := by
          congr 1; ext ⟨i, b⟩; cases b <;> simp
    _ = 2 := by simp

open scoped Classical in
/-- The chord word of a choice of `m` chords between points of the curves: along the `i`-th circle
the ends on the `i`-th curve, named by their chords, in increasing order of the parameter. -/
def pairingWord (P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)) :
    ChordWord (Skeleton.circles n) (Fin m) where
  word x := ((Finset.univ.filter fun e => Sum.inl (endpoints P e).1 = x).toList.mergeSort
    fun a b => decide ((endpoints P a).2 ≤ (endpoints P b).2)).map Prod.fst
  count_eq_two := count_sorted_ends (fun e => (endpoints P e).1) _

/-- The chord diagram of a choice of `m` chords whose `2m` end points are distinct. -/
def pairingDiagram (P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)) :
    ChordDiagram (Skeleton.circles n) m :=
  ChordDiagram.mk (pairingWord P)

/-- The integrand at the levels `t`: the sum over all pairings of weight times class of the chord
diagram. At non-critical levels the sum is finite. -/
def integrand (m : ℕ) (t : Fin m → ℝ) : ChordSpace ℂ (Skeleton.circles n) m :=
  ∑ᶠ P ∈ pairings γ t, pairingWeight γ P • ChordSpace.ofDiagram ℂ (pairingDiagram P)

/-- The factor `(2πi)^(-m)` in front of the term with `m` chords. -/
def prefactor (m : ℕ) : ℂ := ((2 * Real.pi * Complex.I) ^ m)⁻¹

/-- `x` is the term with `m` chords: every linear functional of the integrand is integrable over
the simplex of levels, and its integral times `(2πi)^(-m)` is the value of the functional at
`x`. -/
def HasTerm (m : ℕ) (x : ChordSpace ℂ (Skeleton.circles n) m) : Prop :=
  ∀ φ : ChordSpace ℂ (Skeleton.circles n) m →ₗ[ℂ] ℂ,
    IntegrableOn (fun t => φ (integrand γ m t)) (simplex γ m) ∧
      φ x = prefactor m * ∫ t in simplex γ m, φ (integrand γ m t)

/-- `Z` has, in every degree, the term given by the integral. -/
def HasIntegral (Z : ∀ m, ChordSpace ℂ (Skeleton.circles n) m) : Prop :=
  ∀ m, HasTerm γ m (Z m)

end Kontsevich

open Kontsevich

/-- The preliminary Kontsevich integral of a Morse link, as a relation between the link and a
series of unframed chord diagrams on its components, one term in each degree `m`: the term is
`(2πi)^(-m)` times the integral, over non-critical levels `t₁ > ⋯ > t_m`, of the sum over all
choices of one horizontal chord at each level of the diagram so drawn, weighted by
`(-1)^↓ ∏ d log (zⱼ - zⱼ')`.

-/
def Link.IsKontsevichIntegral (L : Link)
    (Z : ∀ m, ChordSpace ℂ (Skeleton.circles L.numComponents) m) : Prop :=
  L.IsMorse ∧ HasIntegral L.curve Z

/-- The preliminary Kontsevich integral `Z(K)` of a Morse knot, as a relation between the knot
and a series of chord diagrams on one circle modulo the four-term and one-term relations.

-/
def Knot.IsKontsevichIntegral (K : Knot) (Z : ∀ m, ChordSpace ℂ Skeleton.circle m) : Prop :=
  K.1.IsMorse ∧ HasIntegral (fun _ : Fin 1 => K.curve) Z

end Canon
