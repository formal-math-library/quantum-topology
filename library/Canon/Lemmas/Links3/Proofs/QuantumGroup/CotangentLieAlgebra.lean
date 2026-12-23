import Canon.Published3.Poisson.CotangentLieAlgebra
import Canon.QuantumGroup.DualPoissonGroup.Proofs.CotangentLie

/-!
# The cotangent Lie algebra of the `l`-centre at the identity

The `l`-centre of a quantum group at a root of unity is a mixed Laurent polynomial ring with a
Poisson bracket, `QuantumGroup.Uq.lCenterBracket`, that vanishes at the identity. The proofs write
the Lie algebra of its linear part in coordinates. It is the official cotangent Lie algebra.

## Main definitions and results

In the namespace `Published3.Links.CotangentLie`:

* `coordinates`: the coordinates of the official cotangent Lie algebra at the point `y = 0`,
  `c = 1`, `x = 0` of a mixed Laurent polynomial ring.
* `exists_lieEquiv`: the Lie algebra of the proofs.
-/

noncomputable section

open AddMonoidAlgebra LaurentCotangent QuantumGroup QuantumGroup.Uq

namespace Published3.Links.CotangentLie

section Differential

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {P : PoissonAlgebra k A}
  {ε : A →ₐ[k] k} (h : ∀ f g, ε (P.bracket f g) = 0)

variable (ε) in
/-- The difference of a function and its value at the point. -/
def subValue : A →ₗ[k] RingHom.ker ε where
  toFun f := ⟨f - algebraMap k A (ε f), by simp [RingHom.mem_ker]⟩
  map_add' f g := Subtype.ext (by simp [add_sub_add_comm])
  map_smul' c f := Subtype.ext (by simp [Algebra.smul_def, mul_sub])

/-- A function that vanishes at the point is not changed. -/
theorem subValue_coe (f : RingHom.ker ε) : subValue ε f = f := by
  have h : ε f = 0 := f.2
  exact Subtype.ext (by simp [subValue, h])

/-- The differential of a product of functions at the point. -/
theorem mk_subValue_mul (f g : A) : CotangentLieAlgebra.mk P ε h (subValue ε (f * g)) =
    ε f • CotangentLieAlgebra.mk P ε h (subValue ε g) +
      ε g • CotangentLieAlgebra.mk P ε h (subValue ε f) := by
  have h1 : CotangentLieAlgebra.mk P ε h (subValue ε f * subValue ε g) = 0 :=
    (Ideal.toCotangent_eq_zero _ _).2 (by
      rw [pow_two]
      exact Ideal.mul_mem_mul (subValue ε f).2 (subValue ε g).2)
  have h2 : subValue ε (f * g) =
      subValue ε f * subValue ε g + (ε f • subValue ε g + ε g • subValue ε f) :=
    Subtype.ext (by
      simp [subValue, Algebra.smul_def]
      ring)
  rw [h2, map_add, h1, zero_add, map_add, map_smul, map_smul]

end Differential

section Coordinates

variable {K α I β : Type*} [Field K] [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]
  [DecidableEq I] [Fintype I]
  {P : PoissonAlgebra K (AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ)))}
  (h : ∀ f g, aug K α I β (P.bracket f g) = 0)

/-- The coordinates of the official cotangent Lie algebra. -/
def coordinates : CotangentLieAlgebra P (aug K α I β) h ≃ₗ[K] (α → K) × (I → K) × (β → K) :=
  LinearEquiv.ofLinearMap
    (Ideal.Cotangent.lift
      ((lin K α I β).domRestrict ((RingHom.ker (aug K α I β)).restrictScalars K)) fun f g => by
        have hf : aug K α I β f = 0 := f.2
        have hg : aug K α I β g = 0 := g.2
        exact (lin_mul f.1 g.1).trans (by rw [hf, hg, zero_smul, zero_smul, add_zero]))
    (CotangentLieAlgebra.mk P _ h ∘ₗ subValue _ ∘ₗ LaurentCotangent.lift K α I β)
    (LinearMap.ext fun v => by
      change lin K α I β (_ - algebraMap K _ _) = v
      rw [map_sub, lin_lift, Algebra.algebraMap_eq_smul_one, map_smul, lin_one, smul_zero,
        sub_zero])
    (LinearMap.ext fun u => by
      obtain ⟨f, rfl⟩ := Ideal.toCotangent_surjective _ u
      have h1 := apply_eq_apply_lift (CotangentLieAlgebra.mk P _ h ∘ₗ subValue _)
        (mk_subValue_mul h) f
      rw [LinearMap.comp_apply, subValue_coe] at h1
      exact h1.symm)

end Coordinates

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {k : Type v} [Field k] [CharZero k]
  {C : CartanDatum I} {w : List I} {ζ : kˣ} {l : ℕ} (hC : C.IsFiniteType) (hl : 1 < l)
  (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l)
  (hw : C.IsLongestWord w)

/-- **The Lie algebra of the proofs** is isomorphic to the official cotangent Lie algebra of the
`l`-centre at the identity; the isomorphism sends a differential to its coordinates. -/
theorem exists_lieEquiv :
    letI := cotangentLieRing hC hl hodd hd hζ hw
    letI := cotangentLieAlgebra hC hl hodd hd hζ hw
    ∃ e : CotangentLieAlgebra (lCenterBracket hC hl hodd hd hζ hw) _
        (aug_lCenterBracket hC hl hodd hd hζ hw) ≃ₗ⁅k⁆
          (Fin w.length → k) × (I → k) × (Fin w.length → k),
      ∀ f, e (CotangentLieAlgebra.mk _ _ _ f) = lin k (Fin w.length) I (Fin w.length) f := by
  let _ := cotangentLieRing hC hl hodd hd hζ hw
  let _ := cotangentLieAlgebra hC hl hodd hd hζ hw
  refine ⟨{ coordinates (aug_lCenterBracket hC hl hodd hd hζ hw) with
    map_lie' := fun {u v} => ?_ }, fun f => rfl⟩
  obtain ⟨f, rfl⟩ := Ideal.toCotangent_surjective _ u
  obtain ⟨g, rfl⟩ := Ideal.toCotangent_surjective _ v
  exact lin_lCenterBracket hC hl hodd hd hζ hw f g

end Published3.Links.CotangentLie
