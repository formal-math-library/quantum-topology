/-
The twisted homology of the 3-torus with coefficients `R[t^{±1}]`, in every degree.
-/
import Canon.Lemmas.TwistedAlexander.ContractibleCover
import Canon.Lemmas.TwistedAlexander.TorusLowDegrees
import Canon.Lemmas.RingTheory.ModuleOrder
import Canon.Lemmas.RingTheory.ModuleOrderTransport

/-!
# The twisted Alexander modules of the 3-torus

The 3-torus `T³ = S¹ × S¹ × S¹` is a closed 3-manifold covered by the 3-space, so its homology
twisted by a representation of the fundamental group is the group homology of `ℤ³`.  Let `φ` be
`d` times the winding number of the first coordinate (`TwistedAlexanderB.torusThreeClass d`), a
class in `H¹(T³; ℤ)` of divisibility `|d|`, and let the fundamental group act on `R[t^{±1}]` by
`g • p = t^{φ(g)} p` (`TwistedAlexanderB.weightRep`).  If `1 - t^d` is not a zero divisor, the
twisted homology of `T³` (`TwistedAlexanderB.torusThreeModule R d n`) is

* `R[t^{±1}] / (1 - t^d)` in degree zero,
* the sum of two copies of `R[t^{±1}] / (1 - t^d)` in degree one,
* `R[t^{±1}] / (1 - t^d)` in degree two, and
* zero in the degrees above two

(`TwistedAlexanderB.nonempty_torusThreeModule_zero_equiv`, `…_one_equiv`, `…_two_equiv`,
`TwistedAlexanderB.subsingleton_torusThreeModule`).  Over a domain and for `d ≠ 0` its orders
are therefore `1 - t^d`, `(1 - t^d)²`, `1 - t^d` and the units
(`TwistedAlexanderB.isOrder_torusThreeModule_zero`, `…_one`, `…_two`,
`TwistedAlexanderB.isOrder_torusThreeModule_iff_isUnit`).

These are the values of Friedl and Vidussi for the twisted Alexander polynomials of `(T³, φ)`:
`1 - t^{div φ}` in degree zero, `(1 - t^{div φ})^{b₃}` with `b₃(T³) = 1` in degree two and `1`
above (Lemma 2.8), and in degree one a monic polynomial of breadth `2 |d|`, which is
`‖φ‖_T + (1 + b₃) div φ` since the Thurston norm of the 3-torus vanishes (Theorem 1.1).
-/

open scoped LaurentPolynomial

open LaurentPolynomial CategoryTheory

noncomputable section

namespace TwistedAlexanderB

/-- The group homology with coefficients `R[t^{±1}]`, on which `g` acts as multiplication by
`t^{ψ(g)}`, is carried along by isomorphisms of groups. -/
def groupHomologyWeightRepIso {π π' R : Type} [Group π] [Group π'] [CommRing R] (e : π ≃* π')
    (ψ : π' →* Multiplicative ℤ) (n : ℕ) :
    groupHomology (Rep.of (weightRep (R := R) (ψ.comp e.toMonoidHom))) n ≅
      groupHomology (Rep.of (weightRep (R := R) ψ)) n :=
  groupHomology.mapIso (A := Rep.of (weightRep (R := R) (ψ.comp e.toMonoidHom)))
    (B := Rep.of (weightRep (R := R) ψ)) e (LinearEquiv.refl R[T;T⁻¹] R[T;T⁻¹])
    (fun _ => rfl) n

/-- The class of the 3-torus `Circle × Circle × Circle` that is `d` times the winding number of
the first coordinate. -/
def torusThreeClass (d : ℤ) :
    FundamentalGroup (Circle × Circle × Circle) (1, 1, 1) →* Multiplicative ℤ :=
  ((zpowGroupHom d).comp
    (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ × Multiplicative ℤ))).comp
      (FundamentalGroup.torusThreeEquiv 1 1 1).toMonoidHom

/-- The class `torusThreeClass d` of a loop class is `d` times the winding number of its first
coordinate loop. -/
theorem torusThreeClass_apply (d : ℤ)
    (g : FundamentalGroup (Circle × Circle × Circle) (1, 1, 1)) :
    torusThreeClass d g =
      Circle.fundamentalGroupEquiv 1 (FundamentalGroup.map ContinuousMap.fst (1, 1, 1) g) ^ d :=
  rfl

variable (R : Type) [CommRing R] (d : ℤ)

/-- The `n`-th homology of the 3-torus with coefficients `R[t^{±1}]` twisted by the class
`torusThreeClass d`: the homology of the chains of the universal cover tensored over the
fundamental group with `R[t^{±1}]`, on which `g` acts as multiplication by `t^{φ(g)}`. -/
abbrev torusThreeModule (n : ℕ) : ModuleCat R[T;T⁻¹] :=
  ((AlgebraicTopology.universalCoverChains R[T;T⁻¹] (Circle × Circle × Circle)
    (1, 1, 1)).coinvariantsTensorObj (Rep.of (weightRep (R := R) (torusThreeClass d)))).homology n

/-- The twisted homology of the 3-torus is the homology of the group `ℤ³` with coefficients
`R[t^{±1}]`, on which `(a, b, c)` acts as multiplication by `t^{d a}`. -/
def torusThreeModuleEquiv (n : ℕ) :
    torusThreeModule R d n ≃ₗ[R[T;T⁻¹]]
      groupHomology (Rep.of (weightRep (R := R) ((zpowGroupHom d).comp
        (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ × Multiplicative ℤ))))) n :=
  ((AlgebraicTopology.torusThreeGroupHomologyIso R[T;T⁻¹]
      (Rep.of (weightRep (R := R) (torusThreeClass d))) n).symm ≪≫
    groupHomologyWeightRepIso (FundamentalGroup.torusThreeEquiv 1 1 1) _ n).toLinearEquiv

variable {d}

/-- **Degree zero.**  The zeroth twisted homology of the 3-torus is `R[t^{±1}] / (1 - t^d)`. -/
theorem nonempty_torusThreeModule_zero_equiv
    (hc : ∀ a : R[T;T⁻¹], (1 - T d) * a = 0 → a = 0) :
    Nonempty (torusThreeModule R d 0 ≃ₗ[R[T;T⁻¹]]
      R[T;T⁻¹] ⧸ Ideal.span {(1 - T d : R[T;T⁻¹])}) := by
  obtain ⟨e⟩ := homology_int_cube_zero R d hc
  exact ⟨(torusThreeModuleEquiv R d 0).trans e⟩

/-- **Degree one.**  The first twisted homology of the 3-torus is the sum of two copies of
`R[t^{±1}] / (1 - t^d)`. -/
theorem nonempty_torusThreeModule_one_equiv
    (hc : ∀ a : R[T;T⁻¹], (1 - T d) * a = 0 → a = 0) :
    Nonempty (torusThreeModule R d 1 ≃ₗ[R[T;T⁻¹]]
      (Fin 2 → R[T;T⁻¹] ⧸ Ideal.span {(1 - T d : R[T;T⁻¹])})) := by
  obtain ⟨e⟩ := homology_int_cube_one R d hc
  exact ⟨(torusThreeModuleEquiv R d 1).trans e⟩

/-- **Degree two.**  The second twisted homology of the 3-torus is
`R[t^{±1}] / (1 - t^d)`. -/
theorem nonempty_torusThreeModule_two_equiv
    (hc : ∀ a : R[T;T⁻¹], (1 - T d) * a = 0 → a = 0) :
    Nonempty (torusThreeModule R d 2 ≃ₗ[R[T;T⁻¹]]
      R[T;T⁻¹] ⧸ Ideal.span {(1 - T d : R[T;T⁻¹])}) := by
  obtain ⟨⟨e⟩, -⟩ := homology_int_cube R d hc
  exact ⟨(torusThreeModuleEquiv R d 2).trans e⟩

/-- **Degrees above two.**  The twisted homology of the 3-torus vanishes in the degrees above
two. -/
theorem subsingleton_torusThreeModule (hc : ∀ a : R[T;T⁻¹], (1 - T d) * a = 0 → a = 0)
    {n : ℕ} (hn : 2 < n) : Subsingleton (torusThreeModule R d n) := by
  obtain ⟨-, hv⟩ := homology_int_cube R d hc
  have := hv n hn
  exact (torusThreeModuleEquiv R d n).toEquiv.subsingleton

variable [IsDomain R]

/-- Over a domain, `1 - t^d` is not a zero divisor of `R[t^{±1}]` when `d ≠ 0`. -/
theorem one_sub_T_mul_eq_zero (hd : d ≠ 0) (a : R[T;T⁻¹]) (ha : (1 - T d) * a = 0) : a = 0 :=
  (mul_eq_zero.1 ha).resolve_left fun h =>
    hd (T_injective (R := R) ((sub_eq_zero.1 h).symm.trans T_zero.symm))

/-- Over a domain and for `d ≠ 0`, the polynomial `1 - t^d` is an order of the zeroth twisted
homology of the 3-torus. -/
theorem isOrder_torusThreeModule_zero (hd : d ≠ 0) :
    Module.IsOrderB R[T;T⁻¹] (torusThreeModule R d 0) (1 - T d) := by
  obtain ⟨e⟩ := nonempty_torusThreeModule_zero_equiv R (one_sub_T_mul_eq_zero R hd)
  exact Module.IsOrderB.map_linearEquiv e.symm (Module.isOrder_quotient_span_singleton _)

/-- Over a domain and for `d ≠ 0`, the polynomial `(1 - t^d)²` is an order of the first twisted
homology of the 3-torus. -/
theorem isOrder_torusThreeModule_one (hd : d ≠ 0) :
    Module.IsOrderB R[T;T⁻¹] (torusThreeModule R d 1) ((1 - T d) * (1 - T d)) := by
  obtain ⟨e⟩ := nonempty_torusThreeModule_one_equiv R (one_sub_T_mul_eq_zero R hd)
  have h := Module.isOrder_pi_quotient_span_singleton
    (fun _ : Fin 2 => (1 - T d : R[T;T⁻¹]))
  rw [Fin.prod_univ_two] at h
  exact Module.IsOrderB.map_linearEquiv e.symm h

/-- Over a domain and for `d ≠ 0`, the polynomial `1 - t^d` is an order of the second twisted
homology of the 3-torus. -/
theorem isOrder_torusThreeModule_two (hd : d ≠ 0) :
    Module.IsOrderB R[T;T⁻¹] (torusThreeModule R d 2) (1 - T d) := by
  obtain ⟨e⟩ := nonempty_torusThreeModule_two_equiv R (one_sub_T_mul_eq_zero R hd)
  exact Module.IsOrderB.map_linearEquiv e.symm (Module.isOrder_quotient_span_singleton _)

/-- Over a domain and for `d ≠ 0`, the orders of the twisted homology of the 3-torus in the
degrees above two are the units. -/
theorem isOrder_torusThreeModule_iff_isUnit (hd : d ≠ 0) {n : ℕ} (hn : 2 < n)
    (Δ : R[T;T⁻¹]) : Module.IsOrderB R[T;T⁻¹] (torusThreeModule R d n) Δ ↔ IsUnit Δ :=
  haveI := subsingleton_torusThreeModule R (one_sub_T_mul_eq_zero R hd) hn
  Module.isOrder_iff_isUnit_of_subsingleton

end TwistedAlexanderB
