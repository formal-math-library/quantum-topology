import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.SectorEquiv
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.Setting

/-!
# The Drinfeld-Kohno intertwiner at a complex parameter

Off the rational multiples of `π i` the monodromy of the KZ equations on a tensor power of a module
is equivalent to the representation of the braid group by the R-matrix at `exp (ℏ / 2)` on the
power of a quantum deformation of the module: both split into sectors, and the sectors correspond.

## Main results

* `Canon.FiniteType.KZ.exists_intertwiner_complex`
-/

noncomputable section

open CategoryTheory Module
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Canon.FiniteType.KZ

open WeightRepresentation SerreAlgebra QuantumGroup

variable {I : Type} [DecidableEq I] [Fintype I] {D : CartanDatum I} {V : Type} [AddCommGroup V]
  [Module ℂ V] [LieRingModule (D.lieAlgebra ℂ) V] [LieModule ℂ (D.lieAlgebra ℂ) V]
  [FiniteDimensional ℂ V] {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ} {ℏ : ℂ}

/-- Off the rational multiples of `π i` the monodromy at `ℏ` of a tensor power of a module is
equivalent to the braid action of the R-matrix on the power of its quantum deformation. -/
theorem exists_intertwiner_complex (hD : D.IsFiniteType) (hd : Finset.univ.gcd D.d = 1)
    (ht : IsStandardCasimir D t) (hℏ : ∀ r : ℚ, ℏ ≠ Real.pi * Complex.I * r) {n : ℕ} (hn : 1 ≤ n)
    {ρ : BraidGroup n →* (Module.End ℂ (⨂[ℂ] _ : Fin n, V))ˣ} (hρ : IsMonodromy t ℏ ρ)
    {W : WeightRepresentation D.weightLattice
      (Units.mk0 (Complex.exp (ℏ / 2)) (Complex.exp_ne_zero _))}
    (hW : IsQuantumDeformation V W)
    (b : BraidedCategory (WeightRepresentation D.weightLattice
      (Units.mk0 (Complex.exp (ℏ / 2)) (Complex.exp_ne_zero _))))
    (hb : ∀ U U', IsRMatrixBraiding (fun μ ν => Units.mk0
      (Complex.exp (ℏ / 2 * D.weightForm μ ν)) (Complex.exp_ne_zero _)) (b.braiding U U').hom) :
    ∃ e : (⨂[ℂ] _ : Fin n, V) ≃ₗ[ℂ] ⨂[ℂ] _ : Fin n, W.space,
      ∀ (i : Fin (n - 1)) (p p' : Fin n) (h : p ≠ p'), (p : ℕ) = i → (p' : ℕ) = i + 1 →
        e.toLinearMap ∘ₗ (ρ (BraidGroup.σ i) : Module.End ℂ (⨂[ℂ] _ : Fin n, V)) =
          pairMap (b.braiding W W).hom.toLinearMap h ∘ₗ e.toLinearMap := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let M := D.weightDenominator
  have hM : 0 < M := D.weightDenominator_pos
  have hv : ∀ n : ℕ, 0 < n →
      Units.mk0 (Complex.exp (ℏ / (2 * M))) (Complex.exp_ne_zero _) ^ n ≠ 1 := fun n hn => by
    have h := exp_half_pow_ne_one (ℏ := ℏ / M) (fun r h => hℏ (r * M) (by
      rw [div_eq_iff (Nat.cast_ne_zero.2 hM.ne')] at h
      rw [h]; push_cast; ring)) n hn
    simpa [div_div, mul_comm] using h
  have hgeom := fun n => isUnit_geom_of_pow_ne_one (Or.inr hv) n
  let : Algebra RegularRing ℂ := (regularHom _ hgeom).toAlgebra
  have hψ : algebraMap RegularRing ℂ regularVar = Complex.exp (ℏ / (2 * M)) :=
    congrArg Units.val (map_regularVar _ hgeom)
  have hq0 : Units.mk0 (Complex.exp (ℏ / 2)) (Complex.exp_ne_zero _) =
      baseParameter ℂ (regularVar ^ M) := by
    rw [← zpow_natCast, baseParameter_regularVar_zpow_exp hM hψ (w := 1) (by simp)]
    simp
  have hκ0 : (fun μ ν => Units.mk0 (Complex.exp (ℏ / 2 * D.weightForm μ ν))
      (Complex.exp_ne_zero _)) = fun μ ν => baseParameter ℂ (regularVar ^ D.weightExponent μ ν) :=
    funext₂ fun μ ν => (baseParameter_regularVar_zpow_exp hM hψ (D.weightExponent_cast μ ν)).symm
  have hq := exp_half_pow_ne_one hℏ
  obtain ⟨ι, _, _, wt, S₁, S₂, hdom, hwt₁, hwt₂, h₁, h₂, hrank⟩ := exists_summands_pair hD hq hW
  refine exists_intertwiner_of_sectors hD ht hℏ S₁ S₂ (hwt₁.trans hwt₂.symm) h₁ h₂ hrank
    (b.braiding W W).hom (fun col μ η hη => ?_) hρ
  revert W b
  rw [hq0, hκ0]
  intro W hW b hb S₂ hwt₂ h₂ hrank
  exact exists_sector_equiv hψ hD hd ht hℏ b hb S₁ S₂ (fun j => hwt₁ ▸ hdom j)
    (hwt₁.trans hwt₂.symm) h₁ h₂ hrank col μ η hη

end Canon.FiniteType.KZ

end
