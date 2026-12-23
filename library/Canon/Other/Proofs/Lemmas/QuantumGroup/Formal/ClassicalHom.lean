import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Classical

/-!
# The constant term as a homomorphism to the classical limit

The constant term in `ℏ` of a series in the symbols gives a homomorphism from `U_ℏ` to its
classical limit.

## Main definitions

* `Canon.FormalQuantumGroup.classicalHom`: the constant term.
-/

noncomputable section

namespace Canon.FormalQuantumGroup

section Hom

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] (a : I → I → ℤ) (d : I → kˣ)

/-- The constant term of the series of an element, as a homomorphism to the classical limit. -/
def classicalConst : PowerSeries (Free I k) →ₐ[k] Classical a k where
  __ := (Classical.mk a k).toRingHom.comp (PowerSeries.constantCoeff (R := Free I k))
  commutes' r := by simp [PowerSeries.algebraMap_apply]

omit [Algebra ℚ k] in
/-- The value of `classicalConst`. -/
@[simp] lemma classicalConst_apply (x : PowerSeries (Free I k)) :
    classicalConst a x = Classical.mk a k (PowerSeries.constantCoeff x) := rfl

/-- The closed ideal of the relations has constant terms vanishing in the classical limit. -/
lemma classicalConst_eq_zero {x : PowerSeries (Free I k)} (hx : x ∈ definingIdeal a d) :
    classicalConst a x = 0 := by
  refine (TwoSidedIdeal.mem_ker (f := classicalConst (k := k) a)).1
    (TwoSidedIdeal.span_le.2 ?_ ((TwoSidedIdeal.mem_iInf _).1 hx 1))
  rintro y (hy | rfl)
  · exact (TwoSidedIdeal.mem_ker _).2 (Classical.mk_constantCoeff_rel d hy)
  · exact (TwoSidedIdeal.mem_ker _).2 (by simp)

/-- The homomorphism from `U_ℏ` to its classical limit. -/
def classicalHom : FormalQuantumGroup a d →ₐ[k] Classical a k where
  toFun := Quotient.lift (classicalConst a) fun x y h ↦ by
    rw [← sub_eq_zero, ← map_sub]
    exact classicalConst_eq_zero a d ((TwoSidedIdeal.rel_iff _ _ _).1 h)
  map_one' := map_one (classicalConst a)
  map_mul' := by
    rintro ⟨x⟩ ⟨y⟩
    exact map_mul (classicalConst a) x y
  map_zero' := map_zero (classicalConst a)
  map_add' := by
    rintro ⟨x⟩ ⟨y⟩
    exact map_add (classicalConst a) x y
  commutes' c := (classicalConst a).commutes c

/-- The value on the class of a series. -/
@[simp] lemma classicalHom_mk (x : PowerSeries (Free I k)) :
    classicalHom a d (mk a d x) = Classical.mk a k (PowerSeries.constantCoeff x) := rfl

/-- A series of scalars goes to its constant term. -/
lemma classicalHom_algebraMap (s : PowerSeries k) :
    classicalHom a d (algebraMap (PowerSeries k) (FormalQuantumGroup a d) s) =
      algebraMap k (Classical a k) (PowerSeries.constantCoeff s) := by
  change classicalHom a d (mk a d (scalarSeries s)) = _
  rw [classicalHom_mk, scalarSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_map, AlgHom.commutes, PowerSeries.coeff_zero_eq_constantCoeff_apply]

end Hom

end Canon.FormalQuantumGroup

end
