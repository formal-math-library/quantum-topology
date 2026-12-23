import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# The fibres of a product of rings over its centre

The fibre of a ring at a maximal ideal of its centre is the quotient by the two-sided ideal that
the maximal ideal spans.  If the centre of `R` is a field, then `R` is a fibre of `R × S`, and of
`S × R`.  So the fibres of a ring may be of different kinds.

## Main results

* `Ring.exists_isMaximal_fibre_prod`: `R` is a fibre of `R × S`.
* `Ring.exists_isMaximal_fibre_prod_right`: `R` is a fibre of `S × R`.
-/

namespace Ring

/-- If a surjective map from a ring `A` to a ring `R` whose centre is a field is onto on centres
and kills an element `e` of the centre with `e x = x` for all `x` in its kernel, then `R` is the
fibre of `A` at a maximal ideal of the centre. -/
theorem exists_isMaximal_fibre_of_surjective {A R : Type*} [Ring A] [Ring R]
    (hR : IsField (Subring.center R)) (φ : A →+* R) (hφ : Function.Surjective φ)
    (hc : ∀ r ∈ Subring.center R, ∃ z ∈ Subring.center A, φ z = r) {e : A}
    (he : e ∈ Subring.center A) (h₀ : φ e = 0) (h₁ : ∀ x, φ x = 0 → e * x = x) :
    ∃ m : Ideal (Subring.center A), m.IsMaximal ∧
      Nonempty ((TwoSidedIdeal.span (Subtype.val '' (m : Set (Subring.center A)))).ringCon.Quotient
        ≃+* R) := by
  let ψ : Subring.center A →+* Subring.center R :=
    (φ.comp (Subring.center A).subtype).codRestrict (Subring.center R) fun z =>
      Subring.mem_center_iff.2 fun r => by
        obtain ⟨a, rfl⟩ := hφ r
        change φ a * φ z = φ z * φ a
        rw [← map_mul, ← map_mul, Subring.mem_center_iff.1 z.2 a]
  have hψ : Function.Surjective ψ := fun r => by
    obtain ⟨z, hz, h⟩ := hc r r.2
    exact ⟨⟨z, hz⟩, Subtype.ext h⟩
  let := hR.toField
  have hm : (RingHom.ker ψ).IsMaximal := RingHom.ker_isMaximal_of_surjective ψ hψ
  refine ⟨RingHom.ker ψ, hm, ?_⟩
  set I := TwoSidedIdeal.span (Subtype.val '' (RingHom.ker ψ : Set (Subring.center A))) with hI
  have hIφ : ∀ x, x ∈ I ↔ φ x = 0 := fun x => by
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have hle : I ≤ TwoSidedIdeal.ker φ := by
        rw [hI, TwoSidedIdeal.span_le]
        rintro _ ⟨z, hz, rfl⟩
        exact (TwoSidedIdeal.mem_ker φ).2 (congrArg Subtype.val (RingHom.mem_ker.1 hz))
      exact (TwoSidedIdeal.mem_ker φ).1 (hle hx)
    · rw [← h₁ x hx]
      exact I.mul_mem_right _ _ (TwoSidedIdeal.subset_span
        ⟨⟨e, he⟩, RingHom.mem_ker.2 (Subtype.ext h₀), rfl⟩)
  have hle : I.ringCon ≤ RingCon.ker φ := fun x y h => by
    rw [RingCon.ker_apply, ← sub_eq_zero, ← map_sub]
    exact (hIφ _).1 ((I.rel_iff x y).1 h)
  refine ⟨RingEquiv.ofBijective (RingCon.lift I.ringCon φ hle) ⟨fun a b h => ?_, fun r => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := I.ringCon.mk'_surjective a
    obtain ⟨y, rfl⟩ := I.ringCon.mk'_surjective b
    refine (RingCon.eq _).2 ((I.rel_iff x y).2 ((hIφ _).2 ?_))
    rw [map_sub, sub_eq_zero]
    exact h
  · obtain ⟨x, rfl⟩ := hφ r
    exact ⟨I.ringCon.mk' x, rfl⟩

variable (R S : Type*) [Ring R] [Ring S]

/-- If the centre of `R` is a field, then `R` is the fibre of `R × S` at a maximal ideal of the
centre. -/
theorem exists_isMaximal_fibre_prod (hR : IsField (Subring.center R)) :
    ∃ m : Ideal (Subring.center (R × S)), m.IsMaximal ∧
      Nonempty ((TwoSidedIdeal.span
        (Subtype.val '' (m : Set (Subring.center (R × S))))).ringCon.Quotient ≃+* R) :=
  exists_isMaximal_fibre_of_surjective (e := (0, 1)) hR (RingHom.fst R S) Prod.fst_surjective
    (fun r hr => ⟨(r, 0), Subring.mem_center_iff.2 fun g =>
      Prod.ext (Subring.mem_center_iff.1 hr g.1) (by simp), rfl⟩)
    (Subring.mem_center_iff.2 fun g => by ext <;> simp) rfl
    fun x hx => Prod.ext ((zero_mul _).trans hx.symm) (one_mul _)

/-- If the centre of `R` is a field, then `R` is the fibre of `S × R` at a maximal ideal of the
centre. -/
theorem exists_isMaximal_fibre_prod_right (hR : IsField (Subring.center R)) :
    ∃ m : Ideal (Subring.center (S × R)), m.IsMaximal ∧
      Nonempty ((TwoSidedIdeal.span
        (Subtype.val '' (m : Set (Subring.center (S × R))))).ringCon.Quotient ≃+* R) :=
  exists_isMaximal_fibre_of_surjective (e := (1, 0)) hR (RingHom.snd S R) Prod.snd_surjective
    (fun r hr => ⟨(0, r), Subring.mem_center_iff.2 fun g =>
      Prod.ext (by simp) (Subring.mem_center_iff.1 hr g.2), rfl⟩)
    (Subring.mem_center_iff.2 fun g => by ext <;> simp) rfl
    fun x hx => Prod.ext (one_mul _) ((zero_mul _).trans hx.symm)

end Ring
