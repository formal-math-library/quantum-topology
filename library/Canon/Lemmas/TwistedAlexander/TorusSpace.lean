/-
The twisted homology of the torus with coefficients `R[t^{±1}]`, in every degree.
-/
import Canon.Lemmas.TwistedAlexander.TorusThreeSpace

/-!
# The twisted Alexander modules of the torus

The torus `T² = S¹ × S¹` is covered by the plane, so its homology twisted by a representation
of the fundamental group is the group homology of `ℤ²`.  Let `φ` be `d` times the winding number
of the first coordinate (`TwistedAlexanderB.torusClass d`) and let the fundamental group act on
`R[t^{±1}]` by `g • p = t^{φ(g)} p` (`TwistedAlexanderB.weightRep`).  If `1 - t^d` is not a zero
divisor, the twisted homology of `T²` (`TwistedAlexanderB.torusModule R d n`) is

* `R[t^{±1}] / (1 - t^d)` in the degrees zero and one, and
* zero in the degrees above one

(`TwistedAlexanderB.nonempty_torusModule_zero_equiv`, `…_one_equiv`,
`TwistedAlexanderB.subsingleton_torusModule`).  Over a domain and for `d ≠ 0` its orders are
therefore `1 - t^d` in the degrees zero and one and the units above
(`TwistedAlexanderB.isOrder_torusModule_zero`, `…_one`,
`TwistedAlexanderB.isOrder_torusModule_iff_isUnit`).
-/

open scoped LaurentPolynomial

open LaurentPolynomial CategoryTheory

noncomputable section

namespace TwistedAlexanderB

/-- The kernel of the first coordinate of `ℤ²` has a series of length one. -/
theorem hasCyclicSeries_ker_fst_int_sq :
    HasCyclicSeries 1 (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ)).ker := by
  let ψ := MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ)
  let ψ₂ : ψ.ker →* Multiplicative ℤ := (MonoidHom.snd _ _).comp ψ.ker.subtype
  refine ⟨ψ₂, ⟨(1, Multiplicative.ofAdd 1), rfl⟩, rfl, ?_⟩
  change Subsingleton ψ₂.ker
  refine subsingleton_of_forall_eq 1 fun x => ?_
  exact Subtype.ext (Subtype.ext (Prod.ext x.1.2 x.2))

variable (R : Type) [CommRing R] (d : ℤ)

/-- In every degree `n`, the homology of `ℤ²` with coefficients `R[t^{±1}]`, on which `(a, b)`
acts as multiplication by `t^{d a}`, is the quotient by `1 - t^d` of the homology with trivial
coefficients `R[t^{±1}]` of the kernel `ℤ` of the first coordinate, if `1 - t^d` is not a zero
divisor. -/
theorem exists_surjective_int_sq (hc : ∀ a : R[T;T⁻¹], (1 - T d) * a = 0 → a = 0) (n : ℕ) :
    ∃ j : groupHomology (Rep.of (weightRep (R := R)
          (1 : (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ)).ker →*
            Multiplicative ℤ))) n →ₗ[R[T;T⁻¹]]
        groupHomology (Rep.of (weightRep (R := R) ((zpowGroupHom d).comp
          (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))))) n,
      Function.Surjective j ∧ ∀ y, j y = 0 ↔ ∃ y', y = (1 - T d : R[T;T⁻¹]) • y' := by
  have hz : (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))
      (Multiplicative.ofAdd 1, 1) = Multiplicative.ofAdd 1 := rfl
  have hd : (((zpowGroupHom d).comp (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ)))
      (Multiplicative.ofAdd 1, 1)).toAdd = d := by
    simp
  obtain ⟨j, hj, hker⟩ := exists_surjective_of_hasCyclicSeries_ker R ((zpowGroupHom d).comp
      (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ)))
    (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ)) hz 1 hasCyclicSeries_ker_fst_int_sq
    (MonoidHom.ext fun x => by
      have hx : (x : Multiplicative ℤ × Multiplicative ℤ).1 = 1 := x.2
      simp [hx])
    (by rw [hd]; exact hc) n
  rw [hd] at hker
  exact ⟨j, hj, hker⟩

/-- The homology of `ℤ²` with coefficients `R[t^{±1}]`, on which `(a, b)` acts as multiplication
by `t^{d a}`, is `R[t^{±1}] / (1 - t^d)` in the degrees zero and one and vanishes in the degrees
above one, if `1 - t^d` is not a zero divisor. -/
theorem homology_int_sq (hc : ∀ a : R[T;T⁻¹], (1 - T d) * a = 0 → a = 0) :
    Nonempty (groupHomology (Rep.of (weightRep (R := R) ((zpowGroupHom d).comp
        (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))))) 0
      ≃ₗ[R[T;T⁻¹]] R[T;T⁻¹] ⧸ Ideal.span {(1 - T d : R[T;T⁻¹])}) ∧
    Nonempty (groupHomology (Rep.of (weightRep (R := R) ((zpowGroupHom d).comp
        (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))))) 1
      ≃ₗ[R[T;T⁻¹]] R[T;T⁻¹] ⧸ Ideal.span {(1 - T d : R[T;T⁻¹])}) ∧
    ∀ n, 1 < n → Subsingleton (groupHomology (Rep.of (weightRep (R := R) ((zpowGroupHom d).comp
      (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))))) n) := by
  obtain ⟨hv, ⟨e₁⟩, -⟩ := homology_of_hasCyclicSeries R 1 _ hasCyclicSeries_ker_fst_int_sq
  obtain ⟨e₀⟩ := nonempty_H0_equiv_one R
    (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ)).ker
  refine ⟨?_, ?_, fun n hn => ?_⟩
  · obtain ⟨j, hj, hker⟩ := exists_surjective_int_sq R d hc 0
    obtain ⟨e'⟩ := nonempty_pi_quotient_equiv_of_surjective
      (e₀.trans (LinearEquiv.funUnique (Fin 1) R[T;T⁻¹] R[T;T⁻¹]).symm) _ j hj hker
    exact ⟨e'.trans (LinearEquiv.funUnique (Fin 1) R[T;T⁻¹] _)⟩
  · obtain ⟨j, hj, hker⟩ := exists_surjective_int_sq R d hc 1
    obtain ⟨e'⟩ := nonempty_pi_quotient_equiv_of_surjective
      (e₁.trans (LinearEquiv.funUnique (Fin 1) R[T;T⁻¹] R[T;T⁻¹]).symm) _ j hj hker
    exact ⟨e'.trans (LinearEquiv.funUnique (Fin 1) R[T;T⁻¹] _)⟩
  · obtain ⟨j, hj, -⟩ := exists_surjective_int_sq R d hc n
    have := hv n hn
    exact hj.subsingleton

/-- The class of the torus `Circle × Circle` that is `d` times the winding number of the first
coordinate. -/
def torusClass : FundamentalGroup (Circle × Circle) (1, 1) →* Multiplicative ℤ :=
  ((zpowGroupHom d).comp (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))).comp
    (FundamentalGroup.torusEquiv 1 1).toMonoidHom

/-- The class `torusClass d` of a loop class is `d` times the winding number of its first
coordinate loop. -/
theorem torusClass_apply (g : FundamentalGroup (Circle × Circle) (1, 1)) :
    torusClass d g =
      Circle.fundamentalGroupEquiv 1 (FundamentalGroup.map ContinuousMap.fst (1, 1) g) ^ d :=
  rfl

/-- The `n`-th homology of the torus with coefficients `R[t^{±1}]` twisted by the class
`torusClass d`: the homology of the chains of the universal cover tensored over the fundamental
group with `R[t^{±1}]`, on which `g` acts as multiplication by `t^{φ(g)}`. -/
abbrev torusModule (n : ℕ) : ModuleCat R[T;T⁻¹] :=
  ((AlgebraicTopology.universalCoverChains R[T;T⁻¹] (Circle × Circle)
    (1, 1)).coinvariantsTensorObj (Rep.of (weightRep (R := R) (torusClass d)))).homology n

/-- The twisted homology of the torus is the homology of the group `ℤ²` with coefficients
`R[t^{±1}]`, on which `(a, b)` acts as multiplication by `t^{d a}`. -/
def torusModuleEquiv (n : ℕ) :
    torusModule R d n ≃ₗ[R[T;T⁻¹]]
      groupHomology (Rep.of (weightRep (R := R) ((zpowGroupHom d).comp
        (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))))) n :=
  ((AlgebraicTopology.torusGroupHomologyIso R[T;T⁻¹]
      (Rep.of (weightRep (R := R) (torusClass d))) n).symm ≪≫
    groupHomologyWeightRepIso (FundamentalGroup.torusEquiv 1 1) _ n).toLinearEquiv

variable {d}

/-- **Degree zero.**  The zeroth twisted homology of the torus is `R[t^{±1}] / (1 - t^d)`. -/
theorem nonempty_torusModule_zero_equiv (hc : ∀ a : R[T;T⁻¹], (1 - T d) * a = 0 → a = 0) :
    Nonempty (torusModule R d 0 ≃ₗ[R[T;T⁻¹]]
      R[T;T⁻¹] ⧸ Ideal.span {(1 - T d : R[T;T⁻¹])}) := by
  obtain ⟨⟨e⟩, -, -⟩ := homology_int_sq R d hc
  exact ⟨(torusModuleEquiv R d 0).trans e⟩

/-- **Degree one.**  The first twisted homology of the torus is `R[t^{±1}] / (1 - t^d)`. -/
theorem nonempty_torusModule_one_equiv (hc : ∀ a : R[T;T⁻¹], (1 - T d) * a = 0 → a = 0) :
    Nonempty (torusModule R d 1 ≃ₗ[R[T;T⁻¹]]
      R[T;T⁻¹] ⧸ Ideal.span {(1 - T d : R[T;T⁻¹])}) := by
  obtain ⟨-, ⟨e⟩, -⟩ := homology_int_sq R d hc
  exact ⟨(torusModuleEquiv R d 1).trans e⟩

/-- **Degrees above one.**  The twisted homology of the torus vanishes in the degrees above
one. -/
theorem subsingleton_torusModule (hc : ∀ a : R[T;T⁻¹], (1 - T d) * a = 0 → a = 0) {n : ℕ}
    (hn : 1 < n) : Subsingleton (torusModule R d n) := by
  obtain ⟨-, -, hv⟩ := homology_int_sq R d hc
  have := hv n hn
  exact (torusModuleEquiv R d n).toEquiv.subsingleton

variable [IsDomain R]

/-- Over a domain and for `d ≠ 0`, the polynomial `1 - t^d` is an order of the zeroth twisted
homology of the torus. -/
theorem isOrder_torusModule_zero (hd : d ≠ 0) :
    Module.IsOrderB R[T;T⁻¹] (torusModule R d 0) (1 - T d) := by
  obtain ⟨e⟩ := nonempty_torusModule_zero_equiv R (one_sub_T_mul_eq_zero R hd)
  exact Module.IsOrderB.map_linearEquiv e.symm (Module.isOrder_quotient_span_singleton _)

/-- Over a domain and for `d ≠ 0`, the polynomial `1 - t^d` is an order of the first twisted
homology of the torus. -/
theorem isOrder_torusModule_one (hd : d ≠ 0) :
    Module.IsOrderB R[T;T⁻¹] (torusModule R d 1) (1 - T d) := by
  obtain ⟨e⟩ := nonempty_torusModule_one_equiv R (one_sub_T_mul_eq_zero R hd)
  exact Module.IsOrderB.map_linearEquiv e.symm (Module.isOrder_quotient_span_singleton _)

/-- Over a domain and for `d ≠ 0`, the orders of the twisted homology of the torus in the
degrees above one are the units. -/
theorem isOrder_torusModule_iff_isUnit (hd : d ≠ 0) {n : ℕ} (hn : 1 < n) (Δ : R[T;T⁻¹]) :
    Module.IsOrderB R[T;T⁻¹] (torusModule R d n) Δ ↔ IsUnit Δ :=
  haveI := subsingleton_torusModule R (one_sub_T_mul_eq_zero R hd) hn
  Module.isOrder_iff_isUnit_of_subsingleton

end TwistedAlexanderB
