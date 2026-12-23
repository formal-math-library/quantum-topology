/-
An interaction on the interval with a face of two vertices and three edges.
-/
import Canon.FieldTheory.BVBFV.FeynmanData
import Canon.Lemmas.FieldTheory.BVBFV.IntervalPropagator
import Canon.Lemmas.FieldTheory.BVBFV.PointPowerIntegral
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexNeeded.Bracket

/-!
# An interaction with a triple edge on the interval

On the interval with the left end in the `A`-representation and the right one in the
`B`-representation take six components and the interaction

`A⁰ A¹ A² B₃ B₄ + dt B₀ (A¹ B₁ - A³ B₃) (A² B₂ - A⁴ B₄) A⁵`.

It is unimodular and satisfies the classical master equation, and the interval has no residual
fields for this polarisation.  The two kinds of monomials can be joined by three edges.

## Main definitions

* `QuantisationTheory.BVBFV.TwoVertexNeeded.interaction`: the interaction.
* `QuantisationTheory.BVBFV.TwoVertexNeeded.coordinates`: the empty coordinates on residual fields.

## Main results

* `QuantisationTheory.BVBFV.TwoVertexNeeded.satisfiesCME_interaction`
* `QuantisationTheory.BVBFV.TwoVertexNeeded.isUnimodular_interaction`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.TwoVertexNeeded

open _root_.BVBFV Manifold IntervalForms IntervalModel IntervalPropagator

/-- The interval with the left end in the `A`-representation. -/
abbrev space : PolarisedManifold 0 := interval leftEnd

/-- The index of the first pair of a monomial with coefficient `dt`. -/
def firstPair (z : Fin 2 × Fin 2) : Fin 6 := if z.1 = 0 then 1 else 3

/-- The index of the second pair. -/
def secondPair (z : Fin 2 × Fin 2) : Fin 6 := if z.2 = 0 then 2 else 4

/-- The sign of a monomial with coefficient `dt`. -/
def pairSign (z : Fin 2 × Fin 2) : ℝ := (-1) ^ ((z.1 : ℕ) + z.2)

/-- The number of fields of a monomial: `none` is the constant one. -/
abbrev size : Option (Fin 2 × Fin 2) → ℕ
  | none => 5
  | some _ => 6

/-- The fields of the monomials. -/
def letters : (t : Option (Fin 2 × Fin 2)) → Fin (size t) → Fin 6 ⊕ Fin 6
  | none => ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 3, Sum.inr 4]
  | some z => ![Sum.inr 0, Sum.inl (firstPair z), Sum.inr (firstPair z), Sum.inl (secondPair z),
      Sum.inr (secondPair z), Sum.inl 5]

/-- The form degrees of the coefficients. -/
abbrev formDegree : Option (Fin 2 × Fin 2) → ℕ
  | none => 0
  | some _ => 1

/-- The coefficients. -/
def coefficient : (t : Option (Fin 2 × Fin 2)) → (x : space.M) →
    TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin (formDegree t)]→L[ℝ] ℝ
  | none => constantForm 1
  | some z => fun x => pairSign z • dt x

/-- The interaction `A⁰ A¹ A² B₃ B₄ + dt B₀ (A¹ B₁ - A³ B₃) (A² B₂ - A⁴ B₄) A⁵`. -/
abbrev interaction : Interaction 0 space.M (Fin 6) where
  Monomial := Option (Fin 2 × Fin 2)
  arity := size
  field := letters
  coeffDegree := formDegree
  coeff := coefficient
  degree_eq := by decide
  isSmooth
    | none => isSmoothForm_constantForm 1
    | some z => isSmoothForm_dt.const_smul _
  closed
    | none => extDeriv_constantForm 1
    | some z => by
      refine (Manifold.extDeriv_smul (pairSign z) dt).trans ?_
      exact (congrArg (pairSign z • ·) extDeriv_dt).trans (smul_zero _)

/-- The coordinates on the residual fields: there are none. -/
def coordinates : ResidualBases mixedGauge where
  rank _ := 0
  basisA p :=
    haveI := (subsingleton_left (p : ℕ)).1
    Basis.empty _
  basisB p :=
    haveI := (subsingleton_left (0 + 1 - (p : ℕ))).2
    Basis.empty _
  duality _ i := i.elim0

/-- The forms of the Feynman rules. -/
abbrev data : GaugeData 0 space.M space.N := coordinates.gaugeData

/-- There are no residual coordinates. -/
instance : IsEmpty data.Res :=
  ⟨fun r => Fin.elim0 (show Fin 0 from r.2)⟩

/-- More forms of degree one than the dimension have product zero. -/
theorem wedgeValue_pair_dt (z z' : Fin 2 × Fin 2) (x : space.M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (0 + 1))) :
    wedgeValue [interaction.coeffAt (some z) x, interaction.coeffAt (some z') x] v = 0 := by
  by_cases hq : degreeSum [interaction.coeffAt (some z) x, interaction.coeffAt (some z') x] = q
  swap
  · exact wedgeValue_of_degreeSum_ne hq v
  subst hq
  set L := [interaction.coeffAt (some z) x, interaction.coeffAt (some z') x]
  rw [wedgeValue_eq_wedgeList L rfl]
  refine (wedgeList L).toAlternatingMap.map_linearDependent _ fun hli => ?_
  have h := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at h
  exact absurd (show 2 ≤ 1 from h) (by decide)

set_option synthInstance.maxSize 4000 in
/-- A contraction of two monomials with different degrees leaves a common field. -/
theorem exists_common_field : ∀ (s t : Option (Fin 2 × Fin 2)), (s.isSome && t.isSome) = false →
    ∀ (a : Fin (size s)) (b : Fin (size t)),
      letters t b = (letters s a).swap → (letters s a).isLeft →
        ∃ p, p ≠ a ∧ ∃ r, r ≠ b ∧ letters t r = letters s p := by
  decide +kernel

/-- Every field is odd in dimension one. -/
theorem odd_fieldDegree (f : Fin 6 ⊕ Fin 6) : Odd (fieldDegree 0 f) := by
  rcases f with i | i
  · exact odd_one
  · exact ⟨-1, rfl⟩

/-- **The classical master equation holds.** -/
theorem satisfiesCME_interaction : interaction.SatisfiesCME := by
  refine satisfiesCME_of_common_field fun i s t a b ha hb => ?_
  by_cases h : Option.isSome s && Option.isSome t
  · obtain ⟨z, rfl⟩ := Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.1 h).1
    obtain ⟨z', rfl⟩ := Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.1 h).2
    exact Or.inl fun x q v => wedgeValue_pair_dt z z' x v
  · obtain ⟨p, hp, r, hr, e⟩ := exists_common_field s t (by simpa using h) a b
      (by rw [show letters s a = Sum.inl i from ha]; exact hb)
      (by rw [show letters s a = Sum.inl i from ha]; rfl)
    exact Or.inr ⟨p, r, hp, hr, e, odd_fieldDegree _⟩

/-- A loop closes at one of the two pairs of a monomial with coefficient `dt`. -/
theorem loop_cases : ∀ (t : Option (Fin 2 × Fin 2)) (a b : Fin (size t)),
    letters t b = (letters t a).swap → (letters t a).isLeft →
      t.isSome ∧ ((a.1 = 1 ∧ b.1 = 2) ∨ (a.1 = 3 ∧ b.1 = 4)) := by
  decide +kernel

/-- The monomial with the other index at one of its pairs, for a loop at the first pair there and
for one at the second pair there. -/
def exchange : (Σ t : Option (Fin 2 × Fin 2), Fin (size t) × Fin (size t)) →
    Σ t : Option (Fin 2 × Fin 2), Fin (size t) × Fin (size t)
  | ⟨none, ab⟩ => ⟨none, ab⟩
  | ⟨some z, ab⟩ => ⟨some (if ab.1.1 = 1 then (1 - z.1, z.2) else (z.1, 1 - z.2)), ab⟩

/-- It changes the fields of the loop and the sign alone. -/
theorem exchange_data : ∀ (z : Fin 2 × Fin 2) (a b : Fin 6),
    letters (some z) b = (letters (some z) a).swap → (letters (some z) a).isLeft →
      ∃ z', exchange ⟨some z, (a, b)⟩ = ⟨some z', (a, b)⟩ ∧ z' ≠ z ∧
        (-1 : ℤ) ^ ((z'.1 : ℕ) + z'.2) = -(-1) ^ ((z.1 : ℕ) + z.2) ∧
        (∃ i, letters (some z') a = Sum.inl i ∧ letters (some z') b = Sum.inr i) ∧
        ∀ p, p ≠ a ∧ p ≠ b → letters (some z') p = letters (some z) p := by
  decide +kernel

/-- **The interaction is unimodular.** -/
theorem isUnimodular_interaction : interaction.IsUnimodular := by
  refine isUnimodular_of_involution exchange (by decide +kernel) ?_
  rintro ⟨_ | z, a, b⟩ i ha hb
  · exact absurd (loop_cases none a b (by rw [show letters none a = _ from ha]; exact hb)
      (by rw [show letters none a = _ from ha]; rfl)).1 Bool.false_ne_true
  obtain ⟨z', hz', hne, hsign, ⟨i', hloop⟩, hfield⟩ := exchange_data z a b
    (by rw [show letters (some z) a = _ from ha]; exact hb)
    (by rw [show letters (some z) a = _ from ha]; rfl)
  refine ⟨fun h => hne (Option.some_injective _ (congrArg Sigma.fst (hz'.symm.trans h))),
    fun w x q v => ?_⟩
  have hcoeff : ∀ z : Fin 2 × Fin 2, wedgeValue [interaction.coeffAt (some z) x] v =
      pairSign z * wedgeValue [(⟨1, dt x⟩ : HomForm (EuclideanSpace ℝ (Fin (0 + 1))))] v :=
    fun z => wedgeValue_smul [] [] (pairSign z)
      (show EuclideanSpace ℝ (Fin (0 + 1)) [⋀^Fin 1]→L[ℝ] ℝ from dt x) v
  have hpair : pairSign z' = -pairSign z := by
    simpa [pairSign] using congrArg (Int.cast (R := ℝ)) hsign
  rw [hz']
  exact loopTerm_add_eq_zero w v ⟨ha, hb⟩ hloop hfield rfl
    (by rw [hcoeff, hcoeff, hpair, neg_mul])

end QuantisationTheory.BVBFV.TwoVertexNeeded

end
