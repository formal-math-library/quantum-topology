/-
A Frobenius image killed by all raising operators that `F^(ℓ)` moves out of the moment ideal.
-/
import Canon.Lemmas.ShortProofs.QuiverReductionTests.PlaneVacuum

/-!
# The plane at which `Fr(x₁²)` is moved out of the moment ideal by `F^(ℓ)` alone

For an arrow from a line to a plane and `ξ = (1, q²)` the image of `x₁²` under quantum Frobenius
is fixed by the small quantum group and killed by every divided power of `E`, but `F^(ℓ)` takes it
to a multiple of the image of `x₀ x₁`, outside the moment ideal.  So invariance under the raising
operators alone is weaker than invariance under the group.  The file uses the moment ideal only.

## Main results

* `ShortProofs.QuiverReductionTests.frobenius_square_lower`: the value, what fixes it, the move.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open QuantumGroup SourceTargetQuiver QuiverFrobenius ReductiveDatum

namespace ShortProofs.QuiverReductionTests

variable {q : ℂˣ} {ℓ : ℕ}

/-- **The lowering operators matter**: the image `a` of `x₁²` is a multiple of a power of the
coordinate, every `K_μ` fixes it, every `E^(n)` with `n ≠ 0` and the undivided `F` kill it, and
`F^(ℓ)` takes it outside the moment ideal. -/
theorem frobenius_square_lower (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) :
    let ρ := DetLocalizedQuantumQuiverAlgebra.action oneArrow ![1, 2] q
    let a := frobeniusEmbedding oneArrow ![1, 2] hℓ hℓ1 hq
      (FramedCoordinateRing.gen ℂ oneArrow ![1, 2] (.inl 0) (0 : Fin 1) (1 : Fin 2) ^ 2)
    (∃ c : ℂ, a = c •
        DetLocalizedQuantumQuiverAlgebra.gen q oneArrow ![1, 2] (.inl 0) (0 : Fin 1) (1 : Fin 2) ^
          (ℓ * 2)) ∧
      (∀ v, (∀ μ, (ρ.atVertex v).act (RestrictedUq.K (gl ((![1, 2] : Fin 2 → ℕ) v)).latticeDatum
          ℂ q μ) a = a) ∧
        ∀ p, (∀ n, n ≠ 0 → (ρ.atVertex v).act
            (RestrictedUq.E (gl ((![1, 2] : Fin 2 → ℕ) v)).latticeDatum ℂ q p n) a = 0) ∧
          (ρ.atVertex v).act (RestrictedUq.F (gl ((![1, 2] : Fin 2 → ℕ) v)).latticeDatum
            ℂ q p 1) a = 0) ∧
      (ρ.atVertex (1 : Fin 2)).act (RestrictedUq.F (gl ((![1, 2] : Fin 2 → ℕ) 1)).latticeDatum
          ℂ q ⟨0, Nat.one_pos⟩ ℓ) a ∉
        DetLocalizedQuantumQuiverAlgebra.momentIdeal q oneArrow ![1, 2]
          (fun v => ((![1, q ^ 2] : Fin 2 → ℂˣ) v : ℂ)) := by
  intro ρ a
  have hord : orderOf q = ℓ := (IsPrimitiveRoot.coe_units_iff.1 hq).eq_orderOf.symm
  have hF : ∀ w, (gl ((![1, 2] : Fin 2 → ℕ) w)).IsQuantumFrobenius q
      ((gl ((![1, 2] : Fin 2 → ℕ) w)).quantumFrobenius q) := fun w =>
    isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder
      ⟨hord ▸ hℓ1, hord ▸ hℓ, fun _ => Nat.coprime_one_right _⟩
  have heq := QuiverReduction.isFrobeniusEquivariant_frobeniusEmbedding (Q := oneArrow)
    (d := ![1, 2]) hℓ hℓ1 hq hF
  set σ := FramedCoordinateRing.action oneArrow ![1, 2]
  set X : Fin 2 → FramedCoordinateRing ℂ oneArrow ![1, 2] := fun j =>
    FramedCoordinateRing.gen ℂ oneArrow ![1, 2] (.inl 0) (0 : Fin 1) j
  have hnat := isNaturalAction_framedAction (Q := oneArrow) (d := ![1, 2])
  have hmul : ∀ v g x y, (σ.atVertex v).act (envelopingAlgebra.ι _ ℂ g) (x * y) =
      (σ.atVertex v).act (envelopingAlgebra.ι _ ℂ g) x * y +
        x * (σ.atVertex v).act (envelopingAlgebra.ι _ ℂ g) y := by
    intro v g x y
    rw [(σ.atVertex v).act_mul, envelopingAlgebra.comul_ι, TensorProduct.add_tmul]
    simp [TensorProduct.tensorTensorTensorComm]
  refine ⟨⟨(((q : ℂ) - ↑q⁻¹) ^ ℓ) ^ 2, ?_⟩, fun v => ⟨fun μ => ?_, fun p => ⟨fun n hn => ?_, ?_⟩⟩,
    fun h' => ?_⟩
  · simp only [a, map_pow, frobenius_coordinate hℓ hℓ1 hq, smul_pow, ← pow_mul]
  · rw [heq v, map_K_eq_one, map_one, Module.End.one_apply]
  · rw [heq v, (hF v).map_E, hord]
    split_ifs with hdvd
    swap
    · simp
    have he : (σ.atVertex v).act (envelopingAlgebra.ι _ ℂ
        (lieAlgebra.e (gl ((![1, 2] : Fin 2 → ℕ) v)) ℂ p)) (X 1 ^ 2) = 0 := by
      rw [pow_two, hmul]
      erw [hnat.act_e v (.inl 0) (0 : Fin 1) (1 : Fin 2) p]
      fin_cases v
      · exact p.elim0
      · have hp := p.isLt
        simp [SourceTargetQuiver.doubledSource, SourceTargetQuiver.doubledTarget] at hp ⊢
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
      (show n / ℓ ≠ 0 from Nat.div_ne_zero_iff.2 ⟨by omega, Nat.le_of_dvd (by omega) hdvd⟩)
    rw [hk, show envelopingAlgebra.E (gl ((![1, 2] : Fin 2 → ℕ) v)) ℂ p (k + 1) =
      ((k + 1).factorial : ℂ)⁻¹ • (envelopingAlgebra.ι _ ℂ (lieAlgebra.e _ ℂ p) ^ k *
        envelopingAlgebra.ι _ ℂ (lieAlgebra.e _ ℂ p)) by
      rw [← pow_succ]; rfl]
    rw [map_smul, map_mul, LinearMap.smul_apply, Module.End.mul_apply]
    erw [he]
    simp
  · rw [heq v, (hF v).map_F, hord, if_neg (by rw [Nat.dvd_one]; omega)]
    simp
  · let p₀ : Fin ((![1, 2] : Fin 2 → ℕ) 1 - 1) := ⟨0, Nat.one_pos⟩
    have hf : (σ.atVertex (1 : Fin 2)).act (envelopingAlgebra.ι _ ℂ
        (lieAlgebra.f (gl ((![1, 2] : Fin 2 → ℕ) 1)) ℂ p₀)) (X 1) = -X 0 := by
      refine (hnat.act_f (1 : Fin 2) (.inl 0) (0 : Fin 1) (1 : Fin 2) p₀).trans ?_
      simp [SourceTargetQuiver.doubledSource, SourceTargetQuiver.doubledTarget, X, p₀]
    have hF1 : envelopingAlgebra.F (gl ((![1, 2] : Fin 2 → ℕ) 1)) ℂ p₀ 1 =
        envelopingAlgebra.ι _ ℂ (lieAlgebra.f _ ℂ p₀) := by
      simp [envelopingAlgebra.F]
    rw [heq, (hF _).map_F, hord, if_pos dvd_rfl, Nat.div_self (by omega), hF1,
      pow_two (FramedCoordinateRing.gen ℂ oneArrow ![1, 2] _ _ _)] at h'
    rw [hmul] at h'
    erw [hf] at h'
    rw [show -X 0 * X 1 + X 1 * -X 0 = (-2 : ℂ) • (X 0 * X 1) by
      rw [neg_mul, mul_neg, mul_comm (X 1), neg_smul, two_smul, neg_add], map_smul] at h'
    have h2 := Submodule.smul_of_tower_mem _ (-2 : ℂ)⁻¹ h'
    rw [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at h2
    exact frobenius_product_notMem hℓ hℓ1 hq h2

end ShortProofs.QuiverReductionTests

end
