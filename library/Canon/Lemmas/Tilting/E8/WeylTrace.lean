/-
The quantum dimension of the Weyl module of the highest root of `E₈` at `ℓ = 30`.
-/
import Canon.Lemmas.RootSystem.AlcoveWalls
import Canon.Lemmas.RootSystem.E8Dominant
import Canon.Lemmas.Tilting.Character.QuantumDimension
import Canon.Lemmas.Tilting.Character.Weyl
import Canon.Lemmas.Tilting.Linkage.Wall

/-!
# The Weyl module of the highest root of `E₈` at `ℓ = 30`

Let `C` be a Cartan datum of type `E₈`, `θ` its highest root and `ζ` a unit of a field with
`ζ ^ 2` of order `30`, the Coxeter number.  Then `θ + ρ = s_θ ρ + 30 θ`: the weight `θ` is the
dot reflection of `0` in the upper wall of the alcove.  Weyl's product is alternating along the
linkage relation, so the trace of `K_{2ρ}` on the Weyl module of highest weight `θ` is `-1`
(`Tilting.trace_K_twoRho_weylModule_highestRoot_of_cartan_eq_E₈`).
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (e : I ≃ Fin 8)

/-- In type `E₈`, at a unit `ζ` with `ζ ^ 2` of order `30`, Weyl's product at `θ + ρ` is the
negative of Weyl's product at `ρ`, for the highest root `θ`: `θ + ρ = s_θ ρ + 30 θ`. -/
theorem qWeylProduct_toWeight_highestRoot_add_rho_of_cartan_eq_E₈ {k : Type*} [Field k]
    (ζ : kˣ) (hC : C.IsFiniteType)
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) (hζ : orderOf (ζ ^ 2) = 30) :
    C.qWeylProduct ζ (C.toWeight C.highestRoot + C.rho) = -C.qWeylProduct ζ C.rho := by
  have hθ : C.highestRoot ∈ C.roots := by
    rw [C.highestRoot_eq_of_cartan_eq_E₈ e he]
    exact (isGreatest_roots_of_cartan_apply_eq_E₈ he).1
  obtain ⟨s, hs, hdet, -, hsx⟩ := C.exists_mem_weylGroup_forall_apply_eq hθ
  have h29 : C.corootPairing C.highestRoot C.rho = 29 := by
    have h := C.corootPairing_highestRoot_add_rho_of_cartan_eq_E₈ e he 0
    simpa using h
  have hc : ∀ i, ((orderOf (ζ ^ 2) : ℕ) : ℤ) ∣ ((30 : ℤ) • C.highestRoot) i * (C.d i : ℤ) := by
    intro i
    rw [hζ]
    exact ⟨C.highestRoot i * (C.d i : ℤ), by simp [mul_assoc]⟩
  have hpt : C.toWeight C.highestRoot + C.rho =
      s C.rho + C.toWeight ((30 : ℤ) • C.highestRoot) := by
    rw [hsx, h29, toWeight_smul]
    module
  rw [hpt, C.qWeylProduct_apply_add_toWeight ζ hC hs hc, hdet]
  simp

end QuantumGroup.CartanDatum

namespace Tilting

open QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type*} [Field k]
  (ζ : kˣ)

/-- In type `E₈`, at a unit `ζ` with `ζ ^ 2` of order `30`, the trace of `K_{2ρ}` on the Weyl
module of the highest root is `-1`. -/
theorem trace_K_twoRho_weylModule_highestRoot_of_cartan_eq_E₈ (hC : C.IsSimple)
    (e : I ≃ Fin 8) (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j))
    (hζ : orderOf (ζ ^ 2) = 30) :
    LinearMap.trace k (WeylModule C k ζ (C.toWeight C.highestRoot))
      (WeylModule.action C k ζ (C.toWeight C.highestRoot)
        (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho)) = -1 := by
  have hx : C.IsDominant (C.toWeight C.highestRoot) := by
    rw [C.toWeight_highestRoot_of_cartan_eq_E₈ e he]
    intro i
    by_cases hi : i = e.symm 7
    · simp [hi]
    · simp [hi]
  have h0 : (0 : I → ℤ) ∈ C.alcove (orderOf (ζ ^ 2)) := by
    rw [hζ, C.alcove_eq_of_cartan_eq_E₈ e he]
    rfl
  have hρ : C.qWeylProduct ζ C.rho ≠ 0 := by
    have h := C.qWeylProduct_add_rho_ne_zero_of_mem_alcove ζ hC h0
    rwa [zero_add] at h
  have h1 := trace_K_twoRho_weylModule_mul_qWeylProduct_of_character_eq C ζ hC.1 hx
    (character_weylModule C ζ hC.1 hx)
  rw [C.qWeylProduct_toWeight_highestRoot_add_rho_of_cartan_eq_E₈ e ζ hC.1 he hζ] at h1
  have h2 : (LinearMap.trace k (WeylModule C k ζ (C.toWeight C.highestRoot))
      (WeylModule.action C k ζ (C.toWeight C.highestRoot)
        (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho)) + 1) *
      C.qWeylProduct ζ C.rho = 0 := by
    rw [add_mul, h1]
    ring
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h2).resolve_right hρ)

end Tilting
