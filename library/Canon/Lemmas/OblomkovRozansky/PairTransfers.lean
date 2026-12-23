/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CrossingPairRelations
import Canon.Lemmas.OblomkovRozansky.ImageTransfer
import Canon.Lemmas.OblomkovRozansky.LocusMultiplication
import Canon.Lemmas.OblomkovRozansky.LocusVanishingCongr
import Canon.Lemmas.OblomkovRozansky.MiddleUnits
import Canon.Lemmas.OblomkovRozansky.PathImages

/-!
# The transfers of the relations between negative crossings

For two crossings of disjoint or adjacent pairs of strands, and for the products on the two sides
of the cubic relation, the action left on the fixed forms on the fibre product differs from that of
the bottom of the image by the character of an invertible minor of the middle transitions. So the
pull back followed by the multiplication by this minor maps the forms on the image acyclically to
the fixed forms, given functions linear along the line that cut out the fibre product. Both sides
of the cubic relation are transferred from one image.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `OblomkovRozansky.exists_isAcyclicMap_farPair`,
  `OblomkovRozansky.exists_isAcyclicMap_ascendingPair`,
  `OblomkovRozansky.exists_isAcyclicMap_descendingPair`.
* `OblomkovRozansky.exists_isAcyclicMap_ascendingTriple`,
  `OblomkovRozansky.exists_isAcyclicMap_descendingTriple`.
-/

noncomputable section

open Matrix MatrixFactorization TensorProduct
open MatrixFactorization.EquivariantFactorization (IsAcyclicMap)
open MatrixFactorization.BorelSpace (intertwinesUpTo_locusOperator_zero)

namespace OblomkovRozansky

variable {n : ℕ}

/-- A window of one strand has the entry of the strand as its weight. -/
theorem windowWeight_one (φ : BorelSpace.Morphism (configurationSpace n 3) (configurationSpace n 2))
    (l : Fin (n - 1)) (h : l.val + 1 ≤ n) (x : ScaledTorus n 3) :
    windowWeight h φ x = x.1 (φ.copies 1) (leftStrand l) * (x.1 (φ.copies 0) (leftStrand l))⁻¹ :=
  Fin.prod_univ_one _

/-- A window of a pair of strands has the entries of both strands as its weight. -/
theorem windowWeight_two (φ : BorelSpace.Morphism (configurationSpace n 3) (configurationSpace n 2))
    (l : Fin (n - 1)) (h : l.val + 2 ≤ n) (x : ScaledTorus n 3) :
    windowWeight h φ x = x.1 (φ.copies 1) (leftStrand l) * (x.1 (φ.copies 0) (leftStrand l))⁻¹ *
      (x.1 (φ.copies 1) (rightStrand l) * (x.1 (φ.copies 0) (rightStrand l))⁻¹) :=
  Fin.prod_univ_two _

/-- The bottom of the unit only sees the first copy and the scalings. -/
theorem unitBottomCharacter_restrictTorus (x : ScaledTorus n 3) :
    unitBottomCharacter n ((1 : GL (Fin n) ℂ), restrictTorus n (proj12 n).copies x) =
      unitBottomCharacter n
        ((1 : GL (Fin n) ℂ), restrictTorus n (proj13 n).toMorphism.copies x) := by
  simp only [unitBottomCharacter, MonoidHom.mul_apply, MonoidHom.finsetProd_apply,
    MonoidHom.pow_apply, MonoidHom.inv_apply, torusEntry_apply]
  rfl

/-- The copies of the three projections. -/
theorem projection_copies :
    (proj12 n).copies 0 = 0 ∧ (proj12 n).copies 1 = 1 ∧ (proj23 n).copies 0 = 1 ∧
      (proj23 n).copies 1 = 2 ∧ (proj13 n).toMorphism.copies 0 = 0 ∧
      (proj13 n).toMorphism.copies 1 = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The scalars left on a fibre product are those of the bottom of the image times a character
when their torus parts are. -/
theorem scalar_eq_bottomScalar {j : Fin (n - 1)} {χ₀ χ : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ}
    {p : ℕ} {κ : ℂˣ} (x : ScaledTorus n 3 × ℤˣ) (v : ℂ)
    (h : χ₀ ((1 : GL (Fin n) ℂ), restrictTorus n (proj12 n).copies x.1) *
        (x.1.2.1⁻¹ * x.1.1 1 (leftStrand j) * (x.1.1 2 (leftStrand j))⁻¹) =
      κ * χ ((1 : GL (Fin n) ℂ), restrictTorus n (proj13 n).toMorphism.copies x.1)) :
    (χ₀ ((1 : GL (Fin n) ℂ), restrictTorus n (proj12 n).copies x.1) : ℂ) *
        ((x.2 : ℤ) : ℂ) ^ p * ((x.1.2.2 * x.1.2.1 : ℂˣ) : ℂ) *
        (((pairCharacter j x)⁻¹ : ℂˣ) : ℂ) * v =
      (κ : ℂ) • bottomScalar χ (p + 1)
        (restrictTorus n (proj13 n).toMorphism.copies x.1, x.2) v := by
  have h' := congrArg Units.val h
  push_cast at h'
  have hu : (Units.map (Int.castRingHom ℂ).toMonoidHom x.2)⁻¹ =
      Units.map (Int.castRingHom ℂ).toMonoidHom x.2 := by
    rw [← map_inv, Int.units_inv_eq_self]
  have hp : (((pairCharacter j x)⁻¹ : ℂˣ) : ℂ) * ((x.1.2.2 * x.1.2.1 : ℂˣ) : ℂ) =
      ((x.1.2.1⁻¹ * x.1.1 1 (leftStrand j) * (x.1.1 2 (leftStrand j))⁻¹ : ℂˣ) : ℂ) *
        ((x.2 : ℤ) : ℂ) := by
    show ((_ * Units.map (Int.castRingHom ℂ).toMonoidHom x.2)⁻¹ : ℂˣ).val * _ = _
    rw [_root_.mul_inv_rev, hu]
    simp
    field_simp
  rw [bottomScalar_apply, smul_eq_mul, ← mul_assoc, ← mul_assoc, ← h', pow_succ]
  push_cast at hp ⊢
  linear_combination ((χ₀ ((1 : GL (Fin n) ℂ), restrictTorus n (proj12 n).copies x.1) : ℂ) *
    ((x.2 : ℤ) : ℂ) ^ p * v) * hp

variable {a : ℕ} {w : List ℕ} {j : Fin (n - 1)} {ι : Type*} [Fintype ι]
  {g : ι → (configurationSpace n 3).Point → ℂ} {α β : ι → (configurationSpace n 2).leftInvariants}

/-- **The pull back to the fibre product of a path with a crossing, times an invertible
semi-invariant, is an acyclic map from the forms on the longer image.** -/
theorem exists_isAcyclicMap_twisted [Fact ((configurationSpace n 2).IsClosedLocus (pathLocus a w))]
    (hgen : ∀ G ∈ (configurationSpace n 3).leftInvariants,
      (∀ z ∈ equationLocus (pathLocus a w) j, G z = 0) →
      ∃ co : ι → (configurationSpace n 3).leftInvariants,
        ∀ z ∈ fibreAmbient j, G z = ∑ k, (co k).1 z * g k z)
    (hzero : ∀ k, ∀ z ∈ equationLocus (pathLocus a w) j, g k z = 0)
    (hlin : ∀ k y x, g k (chartPoint j 0 y x) = (α k).1 y + x * (β k).1 y)
    (hlin₁ : ∀ k y x, chartPoint j 1 y x ∈ equationLocus (pathLocus a w) j →
      (β k).1 y + x * (α k).1 y = 0)
    {χ : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ} {p : ℕ}
    {s t : (configurationSpace n 3).leftInvariants}
    (hst : ∀ z ∈ equationLocus (pathLocus a w) j, s.1 z * t.1 z = 1)
    {κ : ScaledTorus n 3 → ℂˣ} {ρ : ScaledTorus n 3 × ℤˣ →* Module.End ℂ ℂ}
    (hρ : ∀ x v, ρ x v = (κ x.1 : ℂ) •
      bottomScalar χ p (restrictTorus n (proj13 n).toMorphism.copies x.1, x.2) v)
    (hκ : ∀ x, ∀ z ∈ equationLocus (pathLocus a w) j,
      (κ x : ℂ) * s.1 ((torusIncl (GL (Fin n) ℂ) n 3 x)⁻¹ • z) = s.1 z)
    (hfix : ∀ (r : Root n 3) (c : ℂ), ∀ z ∈ equationLocus (pathLocus a w) j,
      s.1 ((rootSubgroup (G := GL (Fin n) ℂ) r c)⁻¹ • z) = s.1 z) :
    ∃ f : (configurationSpace n 2).LocusForms (pathLocus a (w ++ [j.val])) ℂ →ₗ[ℂ]
        (proj13 n).locusInvariants (equationLocus (pathLocus a w) j) ρ,
      IsAcyclicMap (potential n)
        ((configurationSpace n 2).locusAction (pathLocus a (w ++ [j.val])) (bottomScalar χ p))
        ((proj13 n).locusInvariantsAction (equationLocus (pathLocus a w) j) ρ)
        ((configurationSpace n 2).locusOperator (pathLocus a (w ++ [j.val])) 0)
        ((proj13 n).fixedEnd (intertwinesUpTo_locusOperator_zero ρ)) f := by
  obtain ⟨f, hf⟩ := exists_isAcyclicMap_pullback (ψ := bottomScalar χ p)
    (W := pathLocus a (w ++ [j.val])) (fun z hz => proj13_mem_pathLocus hz)
    (fun z hz => fibreLocus_le_fibreAmbient hz.1)
    (fun _ hz => potential_eq_zero_of_mem_pathLocus hz)
    (fun b _ hb y hy => by
      obtain ⟨z, hz, rfl⟩ := exists_mem_equationLocus hy
      exact hb z hz)
    hgen hzero hlin hlin₁
  exact (proj13 n).exists_isAcyclicMap_mul hst (κ := fun x => (κ x.1 : ℂ)) hρ
    (fun x => hκ x.1) hfix hf

section Units

variable {i : Fin (n - 1)} {z : (configurationSpace n 3).Point}

/-- On a fibre product with a first crossing the first transition is in its parabolic. -/
theorem isParabolic_proj12 (hz : z ∈ equationLocus (crossingLocus i) j) :
    IsParabolic i.val 2 (transition ((proj12 n).toFun z)) :=
  isParabolic_of_mem_parabolicLocus (crossingLocus_le_parabolicLocus hz.1.1)

/-- On a fibre product with a crossing the last transition is in its parabolic. -/
theorem isParabolic_proj23
    {Z : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}
    (hz : z ∈ equationLocus Z j) : IsParabolic j.val 2 (transition ((proj23 n).toFun z)) :=
  isParabolic_of_mem_parabolicLocus hz.1.2.1

end Units

/-- A minor of the transition of a projection, as a function on `𝒳_3`. -/
abbrev pullMinor {l m : ℕ}
    (φ : BorelSpace.Morphism (configurationSpace n 3) (configurationSpace n 2)) (h : l + m ≤ n) :
    (configurationSpace n 3).leftInvariants :=
  pullInvariant φ (windowMinor h).2

/-- The inverse minor of the transition of a projection, as a function on `𝒳_3`. -/
abbrev pullMinorInv {l m : ℕ}
    (φ : BorelSpace.Morphism (configurationSpace n 3) (configurationSpace n 2)) (h : l + m ≤ n) :
    (configurationSpace n 3).leftInvariants :=
  pullInvariant φ (windowMinorInv h).2

section Two

variable {i : Fin (n - 1)}
  (hgen : ∀ G ∈ (configurationSpace n 3).leftInvariants,
    (∀ z ∈ equationLocus (crossingLocus i) j, G z = 0) →
    ∃ co : ι → (configurationSpace n 3).leftInvariants,
      ∀ z ∈ fibreAmbient j, G z = ∑ k, (co k).1 z * g k z)
  (hzero : ∀ k, ∀ z ∈ equationLocus (crossingLocus i) j, g k z = 0)
  (hlin : ∀ k y x, g k (chartPoint j 0 y x) = (α k).1 y + x * (β k).1 y)
  (hlin₁ : ∀ k y x, chartPoint j 1 y x ∈ equationLocus (crossingLocus i) j →
    (β k).1 y + x * (α k).1 y = 0)
  {ρ : ScaledTorus n 3 × ℤˣ →* Module.End ℂ ℂ}
  (hρ : ∀ x v, ρ x v =
    (crossingBottomCharacter i
        ((1 : GL (Fin n) ℂ), restrictTorus n (proj12 n).copies x.1) : ℂ) *
      ((x.2 : ℤ) : ℂ) ^ (lowerCount n + 1) * ((x.1.2.2 * x.1.2.1 : ℂˣ) : ℂ) *
      (((pairCharacter j x)⁻¹ : ℂˣ) : ℂ) * v)

include hgen hzero hlin hlin₁ hρ

/-- A product of two crossings with a semi-invariant made of minors of the two transitions. -/
theorem exists_isAcyclicMap_two {χ : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ}
    {l₁ m₁ l₂ m₂ : ℕ} (h₁ : l₁ + m₁ ≤ n) (h₂ : l₂ + m₂ ≤ n)
    (sep₁ : l₁ + m₁ ≤ i.val ∨ i.val + 2 ≤ l₁ ∧ m₁ ≤ 2 ∨ l₁ = i.val ∧ m₁ = 2)
    (sep₂ : l₂ + m₂ ≤ j.val ∨ j.val + 2 ≤ l₂ ∧ m₂ ≤ 2 ∨ l₂ = j.val ∧ m₂ = 2) (k₁ k₂ : ℕ)
    (hchar : ∀ x : ScaledTorus n 3,
      crossingBottomCharacter i ((1 : GL (Fin n) ℂ), restrictTorus n (proj12 n).copies x) *
          (x.2.1⁻¹ * x.1 1 (leftStrand j) * (x.1 2 (leftStrand j))⁻¹) =
        windowWeight h₁ (proj12 n) x ^ k₁ * windowWeight h₂ (proj23 n) x ^ k₂ *
          χ ((1 : GL (Fin n) ℂ), restrictTorus n (proj13 n).toMorphism.copies x)) :
    ∃ f : (configurationSpace n 2).LocusForms (pathLocus i.val [j.val]) ℂ →ₗ[ℂ]
        (proj13 n).locusInvariants (equationLocus (crossingLocus i) j) ρ,
      IsAcyclicMap (potential n)
        ((configurationSpace n 2).locusAction (pathLocus i.val [j.val])
          (bottomScalar χ (lowerCount n + 2)))
        ((proj13 n).locusInvariantsAction (equationLocus (crossingLocus i) j) ρ)
        ((configurationSpace n 2).locusOperator (pathLocus i.val [j.val]) 0)
        ((proj13 n).fixedEnd (intertwinesUpTo_locusOperator_zero ρ)) f := by
  have hZ := crossingLocus_eq_pathLocus i
  have p₁ := fun z (hz : z ∈ equationLocus (crossingLocus i) j) => isParabolic_proj12 hz
  have p₂ := fun z (hz : z ∈ equationLocus (crossingLocus i) j) => isParabolic_proj23 hz
  rw [hZ] at hgen hzero hlin₁ p₁ p₂ ⊢
  have : Fact ((configurationSpace n 2).IsClosedLocus (pathLocus i.val [])) :=
    hZ ▸ inferInstanceAs (Fact ((configurationSpace n 2).IsClosedLocus (crossingLocus i)))
  refine exists_isAcyclicMap_twisted (w := []) hgen hzero hlin hlin₁
    (s := pullMinor (proj12 n) h₁ ^ k₁ * pullMinor (proj23 n) h₂ ^ k₂)
    (t := pullMinorInv (proj12 n) h₁ ^ k₁ * pullMinorInv (proj23 n) h₂ ^ k₂)
    (κ := fun x => windowWeight h₁ (proj12 n) x ^ k₁ * windowWeight h₂ (proj23 n) x ^ k₂)
    (fun z hz => ?_) (fun x v => (hρ x v).trans (scalar_eq_bottomScalar x v (hchar x.1)))
    (fun x z hz => ?_) fun r c z hz => ?_
  · simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, Pi.mul_apply, Pi.pow_apply]
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, windowMinor_mul_inv h₁ sep₁ (p₁ z hz),
      windowMinor_mul_inv h₂ sep₂ (p₂ z hz), one_pow, one_pow, mul_one]
  · simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, Pi.mul_apply, Pi.pow_apply,
      Units.val_mul, Units.val_pow_eq_pow_val]
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow,
      windowMinor_pull_torus h₁ sep₁ (proj12 n) (p₁ z hz),
      windowMinor_pull_torus h₂ sep₂ (proj23 n) (p₂ z hz)]
  · simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, Pi.mul_apply, Pi.pow_apply]
    rw [windowMinor_pull_root h₁ sep₁ (proj12 n) (p₁ z hz),
      windowMinor_pull_root h₂ sep₂ (proj23 n) (p₂ z hz)]

/-- **The transfer of two crossings of disjoint pairs of strands.** -/
theorem exists_isAcyclicMap_farPair (hij : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) :
    ∃ f : (configurationSpace n 2).LocusForms (pathLocus i.val [j.val]) ℂ →ₗ[ℂ]
        (proj13 n).locusInvariants (equationLocus (crossingLocus i) j) ρ,
      IsAcyclicMap (potential n)
        ((configurationSpace n 2).locusAction (pathLocus i.val [j.val])
          (bottomScalar (farBottomCharacter i j) (lowerCount n + 2)))
        ((proj13 n).locusInvariantsAction (equationLocus (crossingLocus i) j) ρ)
        ((configurationSpace n 2).locusOperator (pathLocus i.val [j.val]) 0)
        ((proj13 n).fixedEnd (intertwinesUpTo_locusOperator_zero ρ)) f := by
  refine exists_isAcyclicMap_two hgen hzero hlin hlin₁ hρ (l₁ := j.val) (m₁ := 1) (l₂ := i.val)
    (m₂ := 1) (by omega) (by omega) (by omega) (by omega) 1 1 fun x => ?_
  rw [windowWeight_one, windowWeight_one]
  simp only [crossingBottomCharacter, farBottomCharacter, MonoidHom.mul_apply,
    MonoidHom.inv_apply, MonoidHom.pow_apply, torusEntry_apply, scaleCharacter_apply,
    unitBottomCharacter_restrictTorus]
  refine Units.ext ?_
  simp [restrictTorus, projection_copies]
  field_simp

/-- **The transfer of two adjacent crossings, the lower one first.** -/
theorem exists_isAcyclicMap_ascendingPair (h : i.val + 1 = j.val) :
    ∃ f : (configurationSpace n 2).LocusForms (pathLocus i.val [j.val]) ℂ →ₗ[ℂ]
        (proj13 n).locusInvariants (equationLocus (crossingLocus i) j) ρ,
      IsAcyclicMap (potential n)
        ((configurationSpace n 2).locusAction (pathLocus i.val [j.val])
          (bottomScalar (adjacentBottomCharacter i) (lowerCount n + 2)))
        ((proj13 n).locusInvariantsAction (equationLocus (crossingLocus i) j) ρ)
        ((configurationSpace n 2).locusOperator (pathLocus i.val [j.val]) 0)
        ((proj13 n).fixedEnd (intertwinesUpTo_locusOperator_zero ρ)) f := by
  refine exists_isAcyclicMap_two hgen hzero hlin hlin₁ hρ (l₁ := i.val) (m₁ := 2) (l₂ := i.val)
    (m₂ := 1) (by omega) (by omega) (by omega) (by omega) 1 2 fun x => ?_
  have e : leftStrand j = rightStrand i := Fin.ext (by simp [leftStrand, rightStrand, h])
  rw [windowWeight_two, windowWeight_one, e]
  simp only [crossingBottomCharacter, adjacentBottomCharacter, MonoidHom.mul_apply,
    MonoidHom.inv_apply, MonoidHom.pow_apply, torusEntry_apply, scaleCharacter_apply,
    unitBottomCharacter_restrictTorus]
  refine Units.ext ?_
  simp [restrictTorus, projection_copies]
  field_simp

/-- **The transfer of two adjacent crossings, the higher one first.** -/
theorem exists_isAcyclicMap_descendingPair (h : j.val + 1 = i.val) :
    ∃ f : (configurationSpace n 2).LocusForms (pathLocus i.val [j.val]) ℂ →ₗ[ℂ]
        (proj13 n).locusInvariants (equationLocus (crossingLocus i) j) ρ,
      IsAcyclicMap (potential n)
        ((configurationSpace n 2).locusAction (pathLocus i.val [j.val])
          (bottomScalar (adjacentBottomCharacter j) (lowerCount n + 2)))
        ((proj13 n).locusInvariantsAction (equationLocus (crossingLocus i) j) ρ)
        ((configurationSpace n 2).locusOperator (pathLocus i.val [j.val]) 0)
        ((proj13 n).fixedEnd (intertwinesUpTo_locusOperator_zero ρ)) f := by
  refine exists_isAcyclicMap_two hgen hzero hlin hlin₁ hρ (l₁ := j.val) (m₁ := 1) (l₂ := j.val)
    (m₂ := 2) (by omega) (by omega) (by omega) (by omega) 2 1 fun x => ?_
  have e : leftStrand i = rightStrand j := Fin.ext (by simp [leftStrand, rightStrand, h])
  rw [windowWeight_two, windowWeight_one, ← e]
  simp only [crossingBottomCharacter, adjacentBottomCharacter, MonoidHom.mul_apply,
    MonoidHom.inv_apply, MonoidHom.pow_apply, torusEntry_apply, scaleCharacter_apply,
    unitBottomCharacter_restrictTorus, ← e]
  refine Units.ext ?_
  simp [restrictTorus, projection_copies]
  field_simp

end Two

section Three

variable {b c : ℕ} {k : Fin (n - 1)}
  (hgen : ∀ G ∈ (configurationSpace n 3).leftInvariants,
    (∀ z ∈ equationLocus (pathLocus b [c]) j, G z = 0) →
    ∃ co : ι → (configurationSpace n 3).leftInvariants,
      ∀ z ∈ fibreAmbient j, G z = ∑ e, (co e).1 z * g e z)
  (hzero : ∀ e, ∀ z ∈ equationLocus (pathLocus b [c]) j, g e z = 0)
  (hlin : ∀ e y x, g e (chartPoint j 0 y x) = (α e).1 y + x * (β e).1 y)
  (hlin₁ : ∀ e y x, chartPoint j 1 y x ∈ equationLocus (pathLocus b [c]) j →
    (β e).1 y + x * (α e).1 y = 0)
  {ρ : ScaledTorus n 3 × ℤˣ →* Module.End ℂ ℂ}
  (hρ : ∀ x v, ρ x v =
    (adjacentBottomCharacter k
        ((1 : GL (Fin n) ℂ), restrictTorus n (proj12 n).copies x.1) : ℂ) *
      ((x.2 : ℤ) : ℂ) ^ (lowerCount n + 2) * ((x.1.2.2 * x.1.2.1 : ℂˣ) : ℂ) *
      (((pairCharacter j x)⁻¹ : ℂˣ) : ℂ) * v)

include hgen hzero hlin hlin₁ hρ

/-- A product of three crossings with a semi-invariant made of a minor of the last transition. -/
theorem exists_isAcyclicMap_three [Fact ((configurationSpace n 2).IsClosedLocus (pathLocus b [c]))]
    {l m : ℕ} (h₂ : l + m ≤ n)
    (sep : l + m ≤ j.val ∨ j.val + 2 ≤ l ∧ m ≤ 2 ∨ l = j.val ∧ m = 2) (k₂ : ℕ)
    (hchar : ∀ x : ScaledTorus n 3,
      adjacentBottomCharacter k ((1 : GL (Fin n) ℂ), restrictTorus n (proj12 n).copies x) *
          (x.2.1⁻¹ * x.1 1 (leftStrand j) * (x.1 2 (leftStrand j))⁻¹) =
        windowWeight h₂ (proj23 n) x ^ k₂ *
          tripleBottomCharacter k
            ((1 : GL (Fin n) ℂ), restrictTorus n (proj13 n).toMorphism.copies x)) :
    ∃ f : (configurationSpace n 2).LocusForms (pathLocus b [c, j.val]) ℂ →ₗ[ℂ]
        (proj13 n).locusInvariants (equationLocus (pathLocus b [c]) j) ρ,
      IsAcyclicMap (potential n)
        ((configurationSpace n 2).locusAction (pathLocus b [c, j.val])
          (bottomScalar (tripleBottomCharacter k) (lowerCount n + 3)))
        ((proj13 n).locusInvariantsAction (equationLocus (pathLocus b [c]) j) ρ)
        ((configurationSpace n 2).locusOperator (pathLocus b [c, j.val]) 0)
        ((proj13 n).fixedEnd (intertwinesUpTo_locusOperator_zero ρ)) f := by
  refine exists_isAcyclicMap_twisted (w := [c]) hgen hzero hlin hlin₁
    (s := pullMinor (proj23 n) h₂ ^ k₂) (t := pullMinorInv (proj23 n) h₂ ^ k₂)
    (κ := fun x => windowWeight h₂ (proj23 n) x ^ k₂)
    (fun z hz => ?_) (fun x v => (hρ x v).trans (scalar_eq_bottomScalar x v (hchar x.1)))
    (fun x z hz => ?_) fun r e z hz => ?_
  · simp only [SubmonoidClass.coe_pow, Pi.pow_apply]
    rw [← mul_pow, windowMinor_mul_inv h₂ sep (isParabolic_proj23 hz), one_pow]
  · simp only [SubmonoidClass.coe_pow, Pi.pow_apply, Units.val_pow_eq_pow_val]
    rw [← mul_pow, windowMinor_pull_torus h₂ sep (proj23 n) (isParabolic_proj23 hz)]
  · simp only [SubmonoidClass.coe_pow, Pi.pow_apply]
    rw [windowMinor_pull_root h₂ sep (proj23 n) (isParabolic_proj23 hz)]

/-- **The transfer of the side of the cubic relation that ends in the lower crossing.** -/
theorem exists_isAcyclicMap_ascendingTriple {m : Fin (n - 1)} (hb : b = j.val) (hc : c = m.val)
    (hk : k = j) (h : j.val + 1 = m.val) :
    ∃ f : (configurationSpace n 2).LocusForms (pathLocus j.val [m.val, j.val]) ℂ →ₗ[ℂ]
        (proj13 n).locusInvariants (equationLocus (pathLocus b [c]) j) ρ,
      IsAcyclicMap (potential n)
        ((configurationSpace n 2).locusAction (pathLocus j.val [m.val, j.val])
          (bottomScalar (tripleBottomCharacter j) (lowerCount n + 3)))
        ((proj13 n).locusInvariantsAction (equationLocus (pathLocus b [c]) j) ρ)
        ((configurationSpace n 2).locusOperator (pathLocus j.val [m.val, j.val]) 0)
        ((proj13 n).fixedEnd (intertwinesUpTo_locusOperator_zero ρ)) f := by
  subst hb hc hk
  have := Fact.mk (isClosedLocus_ascendingPair h)
  refine exists_isAcyclicMap_three hgen hzero hlin hlin₁ hρ (l := k.val) (m := 2) (by omega)
    (by omega) 1 fun x => ?_
  rw [windowWeight_two]
  simp only [tripleBottomCharacter, adjacentBottomCharacter, MonoidHom.mul_apply,
    MonoidHom.inv_apply, MonoidHom.pow_apply, torusEntry_apply, scaleCharacter_apply,
    unitBottomCharacter_restrictTorus]
  refine Units.ext ?_
  simp [restrictTorus, projection_copies]
  field_simp

/-- **The transfer of the side of the cubic relation that ends in the higher crossing**, from the
image of the other side. -/
theorem exists_isAcyclicMap_descendingTriple (hb : b = j.val) (hc : c = k.val)
    (h : k.val + 1 = j.val) :
    ∃ f : (configurationSpace n 2).LocusForms (pathLocus k.val [j.val, k.val]) ℂ →ₗ[ℂ]
        (proj13 n).locusInvariants (equationLocus (pathLocus b [c]) j) ρ,
      IsAcyclicMap (potential n)
        ((configurationSpace n 2).locusAction (pathLocus k.val [j.val, k.val])
          (bottomScalar (tripleBottomCharacter k) (lowerCount n + 3)))
        ((proj13 n).locusInvariantsAction (equationLocus (pathLocus b [c]) j) ρ)
        ((configurationSpace n 2).locusOperator (pathLocus k.val [j.val, k.val]) 0)
        ((proj13 n).fixedEnd (intertwinesUpTo_locusOperator_zero ρ)) f := by
  subst hb hc
  have := Fact.mk (isClosedLocus_descendingPair h)
  have e : leftStrand j = rightStrand k := Fin.ext (by simp [leftStrand, rightStrand, h])
  obtain ⟨f, hf⟩ := exists_isAcyclicMap_three hgen hzero hlin hlin₁ hρ (l := k.val) (m := 1)
    (by omega) (by omega) 2 fun x => by
      rw [windowWeight_one, e]
      simp only [tripleBottomCharacter, adjacentBottomCharacter, MonoidHom.mul_apply,
        MonoidHom.inv_apply, MonoidHom.pow_apply, torusEntry_apply, scaleCharacter_apply,
        unitBottomCharacter_restrictTorus]
      refine Units.ext ?_
      simp [restrictTorus, projection_copies]
      field_simp
  have hcubic : ∀ F ∈ (configurationSpace n 2).leftInvariants,
      (∀ z ∈ pathLocus k.val [j.val, k.val], F z = 0) ↔
        ∀ z ∈ pathLocus j.val [k.val, j.val], F z = 0 := fun F hF => by
    rw [← h]
    exact forall_pathLocus_cubic_iff (by omega) hF
  exact ⟨_, hf.comp (BorelSpace.isAcyclicMap_locusCongr hcubic (potential n) _)⟩

end Three

end OblomkovRozansky
