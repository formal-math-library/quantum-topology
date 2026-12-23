/-
The standard ribbon structure of `U_t(sl_N)` is unique.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.SlNRibbon

/-!
# The standard ribbon structure is unique

Let `q` be no root of unity. The values on extreme vectors fix the R-matrix and the ribbon element
of `U_t(sl_N)` on all modules of type 1, as the highest weight vectors generate these modules.

## Main results

* `QuantumGroup.Uq.eq_of_tmul_highest`: an operator on a tensor product that exchanges two
  coproducts is determined by its values on the highest weight vectors of the first factor.
* `QuantumGroup.SlN.existsUnique_isStandard`: there is exactly one standard ribbon structure.
-/

open TensorProduct

universe u

namespace QuantumGroup

/-- **An operator that exchanges two coproducts** is determined by its values on the products of
highest weight vectors with all vectors. -/
theorem Uq.eq_of_tmul_highest {I Λ k : Type*} [Fintype I] [DecidableEq I] [AddCommGroup Λ]
    [DecidableEq Λ] [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ}
    {χ : Λ → Λ → kˣ} (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hχ : IsTorusForm q R χ) {μ : Λ} (hμ : ∀ i, R.pairing i μ = 2 * (C.d i : ℤ)) {V W : Type*}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup W] [Module k W]
    {π : Uq k q R →ₐ[k] Module.End k V} (hπ : IsTypeOne χ π) {σ : Uq k q R →ₐ[k] Module.End k W}
    {A B : Module.End k (V ⊗[k] W)} {Δ : Uq k q R → Module.End k (V ⊗[k] W)}
    (hA : ∀ x, A * Hopf.tensorRep π σ x = Δ x * A) (hB : ∀ x, B * Hopf.tensorRep π σ x = Δ x * B)
    (h : ∀ x, ∀ v ∈ torusWeightSpace χ π x, (∀ i, π (E k q R i) v = 0) →
      ∀ w, A (v ⊗ₜ w) = B (v ⊗ₜ w)) : A = B := by
  have hst (x : Uq k q R) (t : V ⊗[k] W) (ht : A t = B t) :
      A (Hopf.tensorRep π σ x t) = B (Hopf.tensorRep π σ x t) := by
    have h₁ := LinearMap.congr_fun (hA x) t
    have h₂ := LinearMap.congr_fun (hB x) t
    simp only [Module.End.mul_apply] at h₁ h₂
    rw [h₁, h₂, ht]
  let P : Submodule k V := ⨅ w, LinearMap.ker ((A - B) ∘ₗ (TensorProduct.mk k V W).flip w)
  have hP (v : V) : v ∈ P ↔ ∀ w, A (v ⊗ₜ w) = B (v ⊗ₜ w) := by
    simp [P, Submodule.mem_iInf, sub_eq_zero]
  have hK (μ : Λ) (v : V) (hv : v ∈ P) : π (K k q R μ) v ∈ P := (hP _).2 fun w => by
    have := hst (K k q R μ) _ ((hP v).1 hv (σ (K k q R (-μ)) w))
    rw [Hopf.tensorRep_apply, comul_apply, comul_K, Algebra.TensorProduct.map_tmul,
      Module.endTensorEndAlgHom_apply] at this
    simpa [← Module.End.mul_apply (σ _), ← map_mul, K_mul_K] using this
  have hF (i : I) (v : V) (hv : v ∈ P) : π (F k q R i) v ∈ P := (hP _).2 fun w => by
    have := hst (F k q R i) _ ((hP v).1 hv w)
    rw [Hopf.tensorRep_apply, comul_apply, comul_F, map_add, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, map_add, Module.endTensorEndAlgHom_apply,
      Module.endTensorEndAlgHom_apply] at this
    simpa [(hP _).1 (hK _ v hv)] using this
  have htop : P = ⊤ := by
    rw [eq_top_iff, ← wordSpan_highest_eq_top hC hq hχ hμ hπ]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, v, ⟨x, hx, hE⟩, rfl⟩
    induction w with
    | nil => simpa using (hP v).2 (h x v hx hE)
    | cons i w ih => simpa using hF i _ ih
  exact TensorProduct.ext' fun v w => (hP v).1 (htop ▸ trivial) w

namespace SlN

variable {k : Type u} [Field k] {m : ℕ} {q : kˣ}

/-- **There is exactly one standard ribbon structure** on `U_t(sl_N)` when `q` is no root of unity:
the values on the extreme vectors fix the R-matrix and the ribbon element on every module of
type 1. -/
theorem existsUnique_isStandard (hgen : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) :
    ∃! 𝓡 : Hopf.RibbonCompletion k (Algebra m (q ^ (m + 1))), IsStandard m q 𝓡 := by
  obtain ⟨𝓡, -, h𝓡⟩ := exists_isStandard (m := m) hgen
  refine ⟨𝓡, h𝓡, fun 𝓢 h𝓢 => ?_⟩
  have hC := CartanDatum.isFiniteType_typeA m
  have hq := pow_ne_one (m := m) hgen
  have hχ := isTorusForm_torusForm (m := m) hgen
  have hμ (i) : (CartanDatum.typeA m).weightDatum.pairing i (fun _ => 2) =
      2 * ((CartanDatum.typeA m).d i : ℤ) := by
    simp [CartanDatum.weightDatum, LatticeDatum.weightLattice, mul_comm]
  have hcat : 𝓢.category = 𝓡.category := funext fun W => propext ((h𝓢.1 W).trans (h𝓡.1 W).symm)
  cases 𝓢 with | mk c₁ a₁ a₂ a₃ a₄ a₅ r₁ ν₁ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ => ?_
  cases 𝓡 with | mk c₂ a₁ a₂ a₃ a₄ a₅ r₂ ν₂ d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ => ?_
  obtain rfl : c₁ = c₂ := hcat
  obtain rfl : r₁ = r₂ := by
    funext V W hV hW
    refine Units.ext (Uq.eq_of_tmul_highest hC hq hχ hμ ((isTypeOne_iff V).1 ((h𝓡.1 V).1 hV))
      (b₂ V W hV hW) (d₂ V W hV hW) fun x v hv hE w => ?_)
    have hv' : IsHighestVector m q V x v := ⟨(isWeightVector_iff V x v).2 hv, hE⟩
    exact ((h𝓢.2.1 V W hV hW v w).1 x hv').trans ((h𝓡.2.1 V W hV hW v w).1 x hv').symm
  obtain rfl : ν₁ = ν₂ := by
    funext V hV
    have hV' := (isTypeOne_iff V).1 ((h𝓡.1 V).1 hV)
    refine Units.ext (LinearMap.ext fun v => LinearMap.mem_eqLocus.1 (?_ : v ∈ LinearMap.eqLocus
      (ν₁ V hV : Module.End k V.V) (ν₂ V hV : Module.End k V.V)))
    refine (Uq.wordSpan_highest_eq_top hC hq hχ hμ hV').ge.trans (Submodule.span_le.2 ?_) trivial
    rintro _ ⟨w, v, ⟨x, hx, hE⟩, rfl⟩
    have hv : IsHighestVector m q V x v := ⟨(isWeightVector_iff V x v).2 hx, hE⟩
    refine LinearMap.mem_eqLocus.2 ?_
    rw [(b₅ V hV).apply, (d₅ V hV).apply, h𝓢.2.2 V hV x v hv, h𝓡.2.2 V hV x v hv]
  rfl

end SlN

end QuantumGroup
