/-
The bar involution of the quantum group over `ℚ(q)`: existence, uniqueness, nonvanishing facts.
-/
import Canon.Lemmas.QuantumGroup.SemilinearLift
import Canon.Lemmas.QuantumGroup.BarField
import Canon.Lemmas.QuantumGroup.CartanIndependent
import Canon.Lemmas.QuantumGroup.GradedDegree
import Canon.QuantumGroup.Idempotented

/-!
# The bar involution of `U_q(𝔤)` over `ℚ(q)`

* `Uq.one_ne_zero'`, `Uq.smul_one_injective`, `Uq.E_ne_zero_of_root_ne`,
  `Uq.F_ne_zero_of_root_ne`, `Uq.E_ne_F_of_root_ne`: the quantum group is not the zero ring, the
  scalars embed, and the generators `E i`, `F i` are nonzero and different when `K_i ≠ K_i⁻¹`.
* `Uq.ratBar`: the ring endomorphism of the quantum group over `ℚ(q)` that is antilinear for
  `QuantumGroup.ratFuncBar`, fixes `E i`, `F i` and sends `K μ` to `K (-μ)`.
* `Uq.existsUnique_bar`: it is the only ring endomorphism with these properties.
-/

namespace QuantumGroup

namespace Uq

section general

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The quantum group is not the zero ring. -/
theorem one_ne_zero' : (1 : Uq k q R) ≠ 0 := by
  rw [← K_zero (k := k) (q := q) (R := R)]
  exact K_ne_zero k q R 0

/-- The scalars embed into the quantum group. -/
theorem smul_one_injective : Function.Injective fun c : k => c • (1 : Uq k q R) := by
  intro a b h
  by_contra hab
  have h1 : (a - b) • (1 : Uq k q R) = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.mpr h
  exact one_ne_zero' R ((smul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hab))

/-- The generator `E i` is not zero when `K_i ≠ K_i⁻¹` and `q_i ≠ q_i⁻¹`. -/
theorem E_ne_zero_of_root_ne (i : I) (hr : R.root i ≠ -R.root i)
    (hq : ((q ^ C.d i : kˣ) : k) ≠ ((q ^ C.d i)⁻¹ : kˣ)) : E k q R i ≠ 0 := by
  intro h
  have h1 := E_mul_F_sub (k := k) (q := q) (R := R) i
  rw [h, zero_mul, mul_zero, sub_zero] at h1
  have h2 := (smul_eq_zero.mp h1.symm).resolve_left (inv_ne_zero (sub_ne_zero.mpr hq))
  exact hr (K_injective k q R (sub_eq_zero.mp h2))

/-- The generator `F i` is not zero when `K_i ≠ K_i⁻¹` and `q_i ≠ q_i⁻¹`. -/
theorem F_ne_zero_of_root_ne (i : I) (hr : R.root i ≠ -R.root i)
    (hq : ((q ^ C.d i : kˣ) : k) ≠ ((q ^ C.d i)⁻¹ : kˣ)) : F k q R i ≠ 0 := by
  intro h
  have h1 := E_mul_F_sub (k := k) (q := q) (R := R) i
  rw [h, zero_mul, mul_zero, sub_zero] at h1
  have h2 := (smul_eq_zero.mp h1.symm).resolve_left (inv_ne_zero (sub_ne_zero.mpr hq))
  exact hr (K_injective k q R (sub_eq_zero.mp h2))

/-- The generators `E i` and `F i` are different when `K_i ≠ K_i⁻¹` and `q_i ≠ q_i⁻¹`: the first
is a nonzero element of degree `α_i`, the second has degree `-α_i`. -/
theorem E_ne_F_of_root_ne (i : I) (hr : R.root i ≠ -R.root i)
    (hq : ((q ^ C.d i : kˣ) : k) ≠ ((q ^ C.d i)⁻¹ : kˣ)) : E k q R i ≠ F k q R i :=
  ne_of_mem_gradedPart hr (E_ne_zero_of_root_ne R i hr hq) (E_mem_gradedPart k q R i)
    (F_mem_gradedPart k q R i)

end general

section rat

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The bar involution of `ℚ(q)` sends the indeterminate `q` to `q⁻¹`. -/
theorem units_map_ratFuncBar_indeterminate :
    Units.map (ratFuncBar : RatFunc ℚ →* RatFunc ℚ) Udot.indeterminate =
      Udot.indeterminate⁻¹ := by
  ext
  simp [Udot.indeterminate]

/-- A positive power of the indeterminate `q` is different from its inverse. -/
theorem indeterminate_pow_ne_inv {d : ℕ} (hd : d ≠ 0) :
    ((Udot.indeterminate ^ d : (RatFunc ℚ)ˣ) : RatFunc ℚ) ≠
      ((Udot.indeterminate ^ d)⁻¹ : (RatFunc ℚ)ˣ) := by
  intro h
  have h1 : (Udot.indeterminate ^ d : (RatFunc ℚ)ˣ) = (Udot.indeterminate ^ d)⁻¹ := Units.ext h
  have h2 : (Udot.indeterminate ^ (2 * d) : (RatFunc ℚ)ˣ) = 1 := by
    rw [two_mul, pow_add]
    nth_rewrite 1 [h1]
    exact inv_mul_cancel _
  have h3 : (RatFunc.X : RatFunc ℚ) ^ (2 * d) = 1 := by
    have := congrArg (fun u : (RatFunc ℚ)ˣ => (u : RatFunc ℚ)) h2
    simpa [Udot.indeterminate] using this
  exact ratFunc_X_pow_ne_one (Nat.mul_ne_zero two_ne_zero hd) h3

/-- The indeterminate `q` is different from its inverse. -/
theorem indeterminate_ne_inv :
    (Udot.indeterminate : RatFunc ℚ) ≠ ((Udot.indeterminate⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
  have h := indeterminate_pow_ne_inv (d := 1) one_ne_zero
  rwa [pow_one] at h

/-- The ring endomorphism of the quantum group over `ℚ(q)` that is antilinear for the bar
involution of `ℚ(q)`, fixes the generators `E i` and `F i` and sends `K μ` to `K (-μ)`. -/
noncomputable def ratBar :
    Uq (RatFunc ℚ) Udot.indeterminate R →+* Uq (RatFunc ℚ) Udot.indeterminate R :=
  barHom R ratFuncBar units_map_ratFuncBar_indeterminate

/-- The properties of the bar involution `Uq.ratBar`. -/
theorem ratBar_spec :
    (∀ x, ratBar R (ratBar R x) = x) ∧
      (∀ (f : RatFunc ℚ) (x), ratBar R (f • x) = ratFuncBar f • ratBar R x) ∧
      (∀ i, ratBar R (E (RatFunc ℚ) Udot.indeterminate R i) =
        E (RatFunc ℚ) Udot.indeterminate R i) ∧
      (∀ i, ratBar R (F (RatFunc ℚ) Udot.indeterminate R i) =
        F (RatFunc ℚ) Udot.indeterminate R i) ∧
      ∀ μ, ratBar R (K (RatFunc ℚ) Udot.indeterminate R μ) =
        K (RatFunc ℚ) Udot.indeterminate R (-μ) :=
  ⟨barHom_barHom R ratFuncBar _ ratFuncBar_ratFuncBar, barHom_smul R ratFuncBar _,
    barHom_E R ratFuncBar _, barHom_F R ratFuncBar _, barHom_K R ratFuncBar _⟩

/-- Exactly one ring endomorphism `ψ` of the quantum group over `ℚ(q)` is an involution, is
antilinear for the bar involution of `ℚ(q)`, fixes the `E i` and `F i`, and sends `K μ` to
`K (-μ)`. -/
theorem existsUnique_bar :
    ∃! ψ : Uq (RatFunc ℚ) Udot.indeterminate R →+* Uq (RatFunc ℚ) Udot.indeterminate R,
      (∀ x, ψ (ψ x) = x) ∧ (∀ (f : RatFunc ℚ) (x), ψ (f • x) = ratFuncBar f • ψ x) ∧
        (∀ i, ψ (E (RatFunc ℚ) Udot.indeterminate R i) = E (RatFunc ℚ) Udot.indeterminate R i) ∧
        (∀ i, ψ (F (RatFunc ℚ) Udot.indeterminate R i) = F (RatFunc ℚ) Udot.indeterminate R i) ∧
        ∀ μ, ψ (K (RatFunc ℚ) Udot.indeterminate R μ) =
          K (RatFunc ℚ) Udot.indeterminate R (-μ) := by
  refine ⟨ratBar R, ratBar_spec R, fun ψ h => ?_⟩
  obtain ⟨-, h2, h3, h4, h5⟩ := ratBar_spec R
  exact ringHom_ext_semilinear h.2.1 h2 (fun i => (h.2.2.1 i).trans (h3 i).symm)
    (fun i => (h.2.2.2.1 i).trans (h4 i).symm) (fun μ => (h.2.2.2.2 μ).trans (h5 μ).symm)

end rat

end Uq

end QuantumGroup
