/-
Primitive idempotents of a power of a field.
-/
import Canon.Lemmas.OpenClosedTFT.SemisimpleBulk
import Canon.RepresentationTheory.Modular.GAlgebra

/-!
# The points of a split semisimple bulk algebra

In an algebra isomorphic to a power of a field the primitive idempotents are the preimages of the
unit vectors, so they correspond to the coordinates.

## Main statements

* `OpenClosedTFT.isPrimitiveIdempotentElem_iff`: the primitive idempotents.
* `OpenClosedTFT.exists_pointsEquiv`: their bijection with the coordinates.
-/

namespace OpenClosedTFT

variable {k C : Type*} [Field k] [CommRing C] [Algebra k C] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- The primitive idempotents are the preimages of the unit vectors. -/
theorem isPrimitiveIdempotentElem_iff (φ : C ≃ₐ[k] (ι → k)) {e : C} :
    IsPrimitiveIdempotentElem e ↔ ∃ i, e = φ.symm (Pi.single i 1) := by
  have h : IsPrimitiveIdempotentElem e ↔ IsIdempotentElem (φ e) ∧ φ e ≠ 0 ∧
      ∀ g, IsIdempotentElem g → g * φ e = g → g = 0 ∨ g = φ e := by
    constructor
    · intro he
      refine ⟨he.isIdempotentElem.map φ, fun h0 => he.ne_zero (φ.injective (by simpa using h0)),
        fun g hg hge => ?_⟩
      have hg' : IsIdempotentElem (φ.symm g) := hg.map φ.symm
      have hge' : φ.symm g * e = φ.symm g := φ.injective (by simpa using hge)
      rcases he.eq_zero_or_eq_zero (φ.symm g) (e - φ.symm g) hg'
          (by
            show (e - φ.symm g) * (e - φ.symm g) = e - φ.symm g
            linear_combination he.isIdempotentElem.eq + hg'.eq - 2 * hge')
          (by linear_combination hge' - hg'.eq) (by linear_combination hge' - hg'.eq)
          (add_sub_cancel _ _) with h0 | h0
      · exact Or.inl (by simpa using congrArg φ h0)
      · exact Or.inr (by simpa using (congrArg φ (sub_eq_zero.1 h0)).symm)
    · rintro ⟨hi, hne, hmin⟩
      refine ⟨by simpa using hi.map φ.symm, fun h0 => hne (by simp [h0]),
        fun f g hf _ hfg _ hsum => ?_⟩
      rcases hmin (φ f) (hf.map φ)
          (by rw [← hsum, ← map_mul, mul_add, hf.eq, hfg, add_zero]) with h0 | h0
      · exact Or.inl (φ.injective (by simpa using h0))
      · rw [← hsum] at h0
        exact Or.inr (add_left_cancel ((φ.injective h0).symm.trans (add_zero f).symm))
  rw [h, primitive_pi_iff]
  exact exists_congr fun i => ⟨fun h => by rw [← h, φ.symm_apply_apply],
    fun h => by rw [h, φ.apply_symm_apply]⟩

omit [Fintype ι] in
/-- The primitive idempotents correspond to the coordinates. -/
theorem exists_pointsEquiv (φ : C ≃ₐ[k] (ι → k)) :
    ∃ p : ι ≃ {e : C // IsPrimitiveIdempotentElem e}, ∀ i, (p i : C) = φ.symm (Pi.single i 1) :=
  ⟨Equiv.ofBijective (fun i => ⟨_, (isPrimitiveIdempotentElem_iff φ).2 ⟨i, rfl⟩⟩)
    ⟨fun i j hij => by
      have h := congrFun (φ.symm.injective (congrArg Subtype.val hij)) i
      by_contra hne
      simp [hne] at h,
    fun e => ((isPrimitiveIdempotentElem_iff φ).1 e.2).imp fun i hi => Subtype.ext hi.symm⟩,
    fun _ => rfl⟩

end OpenClosedTFT
