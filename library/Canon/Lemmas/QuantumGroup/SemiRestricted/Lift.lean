/-
Representations of `U_q sl(2)` in generic degree extend to the unrolled quantum group.
-/
import Canon.Lemmas.QuantumGroup.SemiRestricted.Decomposition
import Canon.Lemmas.QuantumGroup.QuantumSlTwo.Presentation

/-!
# The unrolled structure on a module of generic degree

The algebra `U_q sl(2)` maps to the unrolled quantum group by its four generators.  A
finite-dimensional representation of `U_q sl(2)` at `q = exp (π i / r)` with `E ^ r = F ^ r = 0`,
`K` diagonalisable and no eigenvalue of `K` a `2r`-th root of unity extends along this map to a
weight module of the unrolled quantum group without integral weights, although an operator `H` is
neither given nor unique.

## Main definitions and results

* `QuantumGroup.SemiRestricted.toUnrolled`: the map `U_q sl(2) → U_q^H sl(2)`.
* `QuantumGroup.SemiRestricted.exists_unrolled_lift`: the extension.
-/

namespace QuantumGroup

namespace SemiRestricted

open UnrolledSl2

variable {r : ℕ}

/-- The map `U_q sl(2) → U_q^H sl(2)` sending the generators to those of the same name. -/
noncomputable def toUnrolled {k : Type*} [Field k] (q : kˣ) :
    QuantumSlTwo q →ₐ[k] UnrolledSl2 k q :=
  QuantumSlTwo.lift q E F K Kinv K_mul_Kinv Kinv_mul_K K_mul_E_mul_Kinv
    (by
      rw [K_mul_F_mul_Kinv, inv_pow, zpow_neg]
      norm_cast)
    E_mul_F_sub

/-- A representation of `U_q sl(2)` with `E ^ r = F ^ r = 0`, diagonalisable `K` and no eigenvalue
of `K` a `2r`-th root of unity is the restriction of a weight module of the unrolled quantum
group none of whose weights is an integer. -/
theorem exists_unrolled_lift [NeZero r] {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : QuantumSlTwo (rootQ r) →ₐ[ℂ] Module.End ℂ V)
    (hEr : ρ (QuantumSlTwo.E _) ^ r = 0) (hFr : ρ (QuantumSlTwo.F _) ^ r = 0)
    (hdiag : ⨆ μ : ℂ, Module.End.eigenspace (ρ (QuantumSlTwo.K _)) μ = ⊤)
    (hgen : ∀ (a : ℂ) (v : V), v ≠ 0 → ρ (QuantumSlTwo.K _) v = a • v → a ^ (2 * r) ≠ 1) :
    ∃ ρ' : UnrolledSl2 ℂ (rootQ r) →ₐ[ℂ] Module.End ℂ V,
      ρ'.comp (toUnrolled (rootQ r)) = ρ ∧ isWeightModule r { V := V, ρ := ρ' } ∧
        ∀ (μ : ℂ) (v : V), v ≠ 0 → ρ' H v = μ • v → ∀ a : ℤ, μ ≠ a := by
  obtain ⟨n, γ, Φ, hγ, hΦ⟩ := exists_typical_decomposition (V := V) (NeZero.pos r)
    (E := ρ (QuantumSlTwo.E _)) (F := ρ (QuantumSlTwo.F _)) (K := ρ (QuantumSlTwo.K _))
    (K' := ρ (QuantumSlTwo.Kinv _))
    (by rw [← map_mul, QuantumSlTwo.Kinv_mul_K, map_one])
    (by rw [← map_mul, ← map_mul, QuantumSlTwo.K_mul_E_mul_Kinv, map_smul])
    (by
      rw [← map_mul, ← map_mul, QuantumSlTwo.K_mul_F_mul_Kinv, map_smul, inv_pow, zpow_neg]
      congr 2)
    (by rw [← map_mul, ← map_mul, ← map_sub, ← map_sub, QuantumSlTwo.E_mul_F_sub_F_mul_E,
      map_smul])
    hEr hFr hdiag hgen
  let S : UnrolledSl2 ℂ (rootQ r) →ₐ[ℂ] Module.End ℂ (Fin n → Fin r → ℂ) :=
    AlgHom.ofLinearMap
      { toFun := fun g => LinearMap.pi fun i =>
          (typicalModule r (γ i)).obj.ρ g ∘ₗ LinearMap.proj i
        map_add' := fun g g' => by
          refine LinearMap.ext fun x => funext fun i => ?_
          simp [map_add]
        map_smul' := fun c g => by
          refine LinearMap.ext fun x => funext fun i => ?_
          simp [map_smul] }
      (LinearMap.ext fun x => funext fun i => by simp)
      (fun g g' => LinearMap.ext fun x => funext fun i => by simp [map_mul])
  let ρ' : UnrolledSl2 ℂ (rootQ r) →ₐ[ℂ] Module.End ℂ V :=
    (LinearEquiv.conjAlgEquiv ℂ Φ).toAlgHom.comp S
  have hρ' : ∀ g x, ρ' g (Φ x) = Φ (fun i => (typicalModule r (γ i)).obj.ρ g (x i)) := by
    intro g x
    simp [ρ', S, LinearMap.pi]
  have hagree : ∀ (g : UnrolledSl2 ℂ (rootQ r)) (T : Module.End ℂ V),
      (∀ x, T (Φ x) = Φ (fun i => (typicalModule r (γ i)).obj.ρ g (x i))) → ρ' g = T := by
    intro g T hT
    refine LinearMap.ext fun v => ?_
    obtain ⟨x, rfl⟩ := Φ.surjective v
    rw [hρ', hT]
  have hE := hagree E _ fun x => (hΦ x).1
  have hF := hagree F _ fun x => (hΦ x).2.1
  have hK := hagree K _ fun x => (hΦ x).2.2.1
  have heig : ∀ (μ : ℂ) (x : Fin n → Fin r → ℂ), ρ' H (Φ x) = μ • Φ x →
      ∀ i, (typicalModule r (γ i)).obj.ρ H (x i) = μ • x i := by
    intro μ x hx i
    rw [hρ', ← map_smul] at hx
    simpa using congrFun (Φ.injective hx) i
  have hnonint : ∀ (μ : ℂ) (v : V), v ≠ 0 → ρ' H v = μ • v → ∀ a : ℤ, μ ≠ a := by
    intro μ v hv0 hv a ha
    obtain ⟨x, rfl⟩ := Φ.surjective v
    refine hv0 ?_
    suffices hx : x = 0 by rw [hx, map_zero]
    funext i j
    have h := congrFun (heig μ x hv i) j
    rw [highestWeightRep_H_apply, Pi.smul_apply, smul_eq_mul] at h
    by_contra h0
    have h2 := mul_right_cancel₀ h0 h
    refine hγ i (a - r + 1 + 2 * (j : ℕ)) ?_
    push_cast
    linear_combination h2 + ha
  refine ⟨ρ', ?_, ⟨?_, ?_, ?_, ?_⟩, hnonint⟩
  · refine QuantumSlTwo.algHom_ext ?_ ?_ ?_
    · simpa [toUnrolled] using hE
    · simpa [toUnrolled] using hF
    · simpa [toUnrolled] using hK
  · refine Module.End.iSup_eigenspace_eq_top_of_basis _
      ((Pi.basis fun _ : Fin n => Pi.basisFun ℂ (Fin r)).map Φ)
      (fun p => γ p.1 + r - 1 - 2 * (p.2 : ℕ)) fun p => ?_
    rw [Module.Basis.map_apply, Pi.basis_apply, Pi.basisFun_apply, hρ', ← map_smul]
    congr 1
    funext i
    by_cases hi : i = p.1
    · subst hi
      rw [Pi.single_eq_same, Pi.smul_apply, Pi.single_eq_same, highestWeightRep_H_single]
    · simp [Pi.single_eq_of_ne hi]
  · intro μ v hv
    obtain ⟨x, rfl⟩ := Φ.surjective v
    rw [hρ', ← map_smul]
    congr 1
    funext i
    exact (typicalModule r (γ i)).K_apply (heig μ x hv i)
  · rw [show ρ' E = _ from hE, hEr]
  · rw [show ρ' F = _ from hF, hFr]

end SemiRestricted

end QuantumGroup
