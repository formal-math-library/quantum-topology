import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.CharacteristicTerms
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Residue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyMelvinFour

/-!
# The residue as a phase of the value at order four

An extension of odd determinant has one characteristic set and an even link Kirby equivalent to it
has only the empty one, so the invariance of `τ₄` turns the value of a characteristic sublink into
`exp (-3πi m / 8)` for its residue `m`. So the residue is unique, additive along extensions and
`τ₄` is the sum of these phases.

## Main results

* `Canon.SpatialFramedLink.hasRokhlinResidue_iff`,
  `Canon.SpatialFramedLink.HasRokhlinResidue.unique`
* `Canon.SpatialFramedLink.hasRokhlinResidue_empty_of_even`
* `Canon.SpatialFramedLink.HasRokhlinResidue.extension`
* `Canon.SpatialFramedLink.isKirbyMelvinValue_four_iff`
* `Canon.ClosedOrientedManifold.IsPresentedBy.isKirbyMelvinInvariant_four_iff_sum`
-/

noncomputable section

open Complex Finset

namespace Canon

/-- The phase of a residue is the power of that of one. -/
theorem exp_residue_intCast (k : ℤ) :
    Complex.exp (-(3 * Real.pi * I * (((k : ZMod 16)).val : ℂ) / 8)) =
      Complex.exp (-(3 * Real.pi * I / 8)) ^ k := by
  rw [← Complex.exp_int_mul]
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨3 * (k / 16), ?_⟩
  have hv : (((k : ZMod 16)).val : ℤ) = k - 16 * (k / 16) := by
    rw [ZMod.val_intCast]; push_cast; omega
  rw [← Int.cast_natCast, hv]
  push_cast
  ring

/-- Adding an integer to a residue multiplies its phase. -/
theorem exp_residue_add (m : ZMod 16) (k : ℤ) :
    Complex.exp (-(3 * Real.pi * I * (((m + k : ZMod 16)).val : ℂ) / 8)) =
      Complex.exp (-(3 * Real.pi * I * (m.val : ℂ) / 8)) *
        Complex.exp (-(3 * Real.pi * I / 8)) ^ k := by
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective m
  rw [← Int.cast_add, exp_residue_intCast, exp_residue_intCast, zpow_add₀ (Complex.exp_ne_zero _)]

/-- A residue modulo sixteen is known from its phase. -/
theorem exp_residue_injective :
    Function.Injective fun m : ZMod 16 => Complex.exp (-(3 * Real.pi * I * (m.val : ℂ) / 8)) := by
  intro a b h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h' : (3 : ℂ) * b.val = 3 * a.val + 16 * n :=
    mul_right_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero)
      (by linear_combination 8 * hn)
  have h'' : (3 : ℤ) * b.val = 3 * a.val + 16 * n := by exact_mod_cast h'
  exact ZMod.val_injective 16 (by have := a.val_lt; have := b.val_lt; omega)

namespace SpatialFramedLink

variable {F G : SpatialFramedLink}

/-- A link with one characteristic set has its term as value at order four. -/
theorem isKirbyMelvinValue_four_iff_of_unique {C : Finset (Fin F.numComponents)}
    (hC : IsCharacteristicSet F.linkingMatrix C) (hdet : Odd F.linkingMatrix.det) (x : ℂ) :
    F.IsKirbyMelvinValue 4 x ↔
      x = Complex.exp (-(3 * Real.pi * I / 8)) ^ IntegralForm.signature F.linkingMatrix *
        F.sublinkValue C := by
  classical
  have h : univ.filter (IsCharacteristicSet F.linkingMatrix) = {C} :=
    eq_singleton_iff_unique_mem.2 ⟨by simpa using hC,
      fun C' hC' => (mem_filter.1 hC').2.eq_of_odd_det hdet hC⟩
  rw [isKirbyMelvinValue_four_iff_sum, h, sum_singleton]

variable {C : Finset (Fin F.numComponents)} {m m' : ZMod 16}

/-- The phase of the residue of a characteristic sublink is its term at order four. -/
theorem HasRokhlinResidue.exp_eq (h : F.HasRokhlinResidue C m) :
    Complex.exp (-(3 * Real.pi * I * (m.val : ℂ) / 8)) =
      Complex.exp (-(3 * Real.pi * I / 8)) ^ IntegralForm.signature F.linkingMatrix *
        F.sublinkValue C := by
  obtain ⟨G, E, e, he, hCG, hdet, hE, hGE, rfl⟩ := h
  obtain ⟨D, hD⟩ := G.exists_representsFramed
  have hx : G.IsKirbyMelvinValue 4 (D.kirbyMelvinValue 4) := ⟨by norm_num, D, hD, rfl⟩
  have h₁ := (isKirbyMelvinValue_four_iff_of_unique hCG hdet _).1 hx
  have h₂ := (isKirbyMelvinValue_four_iff_of_unique
    ((isCharacteristicSet_empty_iff _).2 fun i => by simpa [linkingMatrix] using hE i)
    (hGE.odd_det hdet) _).1 ((hGE.isKirbyMelvinValue_four_iff _).1 hx)
  rw [sublinkValue_empty, mul_one, h₁, he.sublinkValue_map] at h₂
  rw [exp_residue_intCast, zpow_add₀ (Complex.exp_ne_zero _), zpow_sub₀ (Complex.exp_ne_zero _),
    ← h₂, mul_div_cancel_left₀ _ (zpow_ne_zero _ (Complex.exp_ne_zero _)), mul_comm]

/-- A characteristic sublink has one residue. -/
theorem HasRokhlinResidue.unique (h : F.HasRokhlinResidue C m) (h' : F.HasRokhlinResidue C m') :
    m = m' :=
  exp_residue_injective (h.exp_eq.trans h'.exp_eq.symm)

/-- The residues of a sublink are told by its term at order four. -/
theorem hasRokhlinResidue_iff : F.HasRokhlinResidue C m ↔
    IsCharacteristicSet F.linkingMatrix C ∧
      Complex.exp (-(3 * Real.pi * I * (m.val : ℂ) / 8)) =
        Complex.exp (-(3 * Real.pi * I / 8)) ^ IntegralForm.signature F.linkingMatrix *
          F.sublinkValue C := by
  refine ⟨fun h => ⟨h.isCharacteristicSet, h.exp_eq⟩, fun ⟨hC, h⟩ => ?_⟩
  obtain ⟨m', hm⟩ := exists_hasRokhlinResidue hC
  rwa [exp_residue_injective (h.trans hm.exp_eq.symm)]

/-- With all framings even the residue of the empty sublink is the signature. -/
theorem hasRokhlinResidue_empty_of_even (hF : ∀ i, Even (F.framingNumber i)) :
    F.HasRokhlinResidue ∅ (IntegralForm.signature F.linkingMatrix : ZMod 16) :=
  hasRokhlinResidue_iff.2
    ⟨(isCharacteristicSet_empty_iff _).2 fun i => by simpa [linkingMatrix] using hF i,
      by rw [exp_residue_intCast, sublinkValue_empty, mul_one]⟩

/-- In an extension the residue moves by the difference of the signatures. -/
theorem HasRokhlinResidue.extension (h : F.HasRokhlinResidue C m)
    {e : Fin F.numComponents ↪ Fin G.numComponents} (he : F.IsExtension G e)
    (hC : IsCharacteristicSet G.linkingMatrix (C.map e)) :
    G.HasRokhlinResidue (C.map e) (m + ((IntegralForm.signature G.linkingMatrix -
      IntegralForm.signature F.linkingMatrix : ℤ) : ZMod 16)) := by
  refine hasRokhlinResidue_iff.2 ⟨hC, ?_⟩
  rw [exp_residue_add, h.exp_eq, he.sublinkValue_map, mul_right_comm,
    ← zpow_add₀ (Complex.exp_ne_zero _), add_sub_cancel]

open Classical in
/-- The value at order four is the sum of the phases of the residues of the characteristic
sublinks. -/
theorem isKirbyMelvinValue_four_iff {μ : Finset (Fin F.numComponents) → ZMod 16}
    (hμ : ∀ C, IsCharacteristicSet F.linkingMatrix C → F.HasRokhlinResidue C (μ C)) (x : ℂ) :
    F.IsKirbyMelvinValue 4 x ↔ x = ∑ C ∈ univ.filter (IsCharacteristicSet F.linkingMatrix),
      Complex.exp (-(3 * Real.pi * I * ((μ C).val : ℂ) / 8)) := by
  rw [isKirbyMelvinValue_four_iff_sum, mul_sum,
    sum_congr rfl fun C hC => (hμ C (mem_filter.1 hC).2).exp_eq.symm]

end SpatialFramedLink

open Classical in
/-- The invariant at order four of a manifold is the sum of the phases of the residues of the
characteristic sublinks of any presentation. -/
theorem ClosedOrientedManifold.IsPresentedBy.isKirbyMelvinInvariant_four_iff_sum
    {M : ClosedOrientedManifold 3} {F : SpatialFramedLink} (hF : M.IsPresentedBy F)
    {μ : Finset (Fin F.numComponents) → ZMod 16}
    (hμ : ∀ C, IsCharacteristicSet F.linkingMatrix C → F.HasRokhlinResidue C (μ C)) (x : ℂ) :
    M.IsKirbyMelvinInvariant 4 x ↔ x = ∑ C ∈ univ.filter (IsCharacteristicSet F.linkingMatrix),
      Complex.exp (-(3 * Real.pi * I * ((μ C).val : ℂ) / 8)) :=
  (hF.isKirbyMelvinInvariant_four_iff x).trans (SpatialFramedLink.isKirbyMelvinValue_four_iff hμ x)

end Canon

end
