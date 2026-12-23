import Canon.Lemmas.ClassicalLanglands.CurveField.DivisorClass
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.DeRhamTrace

/-!
# The top de Rham cohomology of a curve on two affine opens

Let `S₁` and `S₂` be disjoint non-empty finite sets of places of a curve field.  The sum of the
residues at `S₁` identifies the forms regular off `S₁ ∪ S₂`, modulo those regular off `S₁`, those
regular off `S₂` and the differentials of functions regular off `S₁ ∪ S₂`, with the constants.
This is the second de Rham cohomology of the curve computed on the complements of the two sets,
by which derived rigidified local systems of rank one are classified.

## Main results

* `CurveField.exists_sum_placeResidue_eq`: the sum of residues at `S₁` is surjective.
-/

noncomputable section

open AlgebraicSet KaehlerDifferential Module

namespace SatakeTheory.RankOne.CurveField

open _root_.CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]

/-- The forms regular off a set of places. -/
def formsOff (S : Finset (Place k K)) : Submodule k Ω[K⁄k] :=
  ⨅ (x : Place k K) (_ : x ∉ S), regularForms x

/-- Membership in the forms regular off a set of places. -/
theorem mem_formsOff {S : Finset (Place k K)} {ω : Ω[K⁄k]} :
    ω ∈ formsOff S ↔ ∀ x ∉ S, ω ∈ regularForms x := by
  simp [formsOff, Submodule.mem_iInf]

variable [CharZero k]

/-- The residues of a form add up to zero over any set off which it is regular. -/
theorem sum_placeResidue_eq_zero_of_mem_formsOff {S : Finset (Place k K)} {ω : Ω[K⁄k]}
    (hω : ω ∈ formsOff S) : ∑ x ∈ S, placeResidue x ω = 0 := by
  rw [← finsum_placeResidue_eq_zero ω, finsum_eq_sum_of_support_subset]
  intro x hx
  by_contra h
  exact hx (placeResidue_eq_zero (mem_formsOff.1 hω x h))

/-- **The sum of residues at `S₁` is surjective** on the forms regular off `S₁ ∪ S₂`. -/
theorem exists_sum_placeResidue_eq [DecidableEq (Place k K)] {S₁ S₂ : Finset (Place k K)}
    (hd : Disjoint S₁ S₂) (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) (c : k) :
    ∃ ω ∈ formsOff (S₁ ∪ S₂), ∑ x ∈ S₁, placeResidue x ω = c := by
  obtain ⟨x₁, hx₁⟩ := h₁
  obtain ⟨x₂, hx₂⟩ := h₂
  have hne : x₁ ≠ x₂ := fun h => Finset.disjoint_left.1 hd hx₁ (h ▸ hx₂)
  choose π _ hπ using fun x : Place k K => exists_ord_eq_one x
  let r : Place k K →₀ k := Finsupp.single x₁ c - Finsupp.single x₂ c
  obtain ⟨ω, hω⟩ := exists_form_residues r (by simp [r, Finsupp.sum_sub_index]) π hπ
  refine ⟨ω, mem_formsOff.2 fun x hx => ?_, ?_⟩
  · have := hω x
    have h0 : r x = 0 := by
      simp only [Finset.mem_union, not_or] at hx
      simp [r, show x₁ ≠ x from fun h => hx.1 (h ▸ hx₁),
        show x₂ ≠ x from fun h => hx.2 (h ▸ hx₂)]
    rwa [h0, zero_smul, zero_sub, Submodule.neg_mem_iff] at this
  · have hres : ∀ x, placeResidue x ω = r x := fun x => by
      have := placeResidue_eq_zero (hω x)
      rw [map_sub, map_smul, placeResidue_inv_smul_D x (hπ x), smul_eq_mul, mul_one] at this
      exact (sub_eq_zero.1 this).symm
    rw [Finset.sum_congr rfl fun x _ => hres x, Finset.sum_eq_single x₁]
    · simp [r, hne]
    · intro x hx hx'
      simp [r, Ne.symm hx',
        show x₂ ≠ x from fun h => Finset.disjoint_left.1 hd hx (h ▸ hx₂)]
    · exact fun h => absurd hx₁ h

end SatakeTheory.RankOne.CurveField
