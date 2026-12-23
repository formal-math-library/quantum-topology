import Canon.Lemmas.Subfactor.CentralVectors
import Canon.Lemmas.Subfactor.TensorPowerIterate
import Canon.Subfactor.EvenPart

/-!
# Central vectors as morphisms from the unit bimodule

For a subalgebra `N` of a complex algebra `M`, a vector of `M ⊗_N ⋯ ⊗_N M` on which the two
actions of `N` agree is a morphism from the unit bimodule, so the central vectors of the tensor
power with `k + 1` factors are the morphisms from the unit to the product of `k + 1` copies of
`M`.

## Main results

* `FarTopology.Subfactor.finrank_central_eq_finrank_hom_iterate`
-/

open CategoryTheory MonoidalCategory TensorProduct MulOpposite Subfactor Module ModuleCat.Algebra

universe u

namespace FarTopology.Subfactor

variable {M : Type u} [Ring M] [Algebra ℂ M] (N : Subalgebra ℂ M) (k : ℕ)

/-- The image of one under a morphism from the unit to a tensor power is central. -/
theorem mem_central_of_hom (φ : regularBimod ℂ ↥N ⟶ (powerBimod N k).toModuleCat) :
    (powerBimod.equiv N k).symm (φ.hom (regularBimod.equiv ℂ ↥N 1)) ∈
      TensorPowerSucc.central N k := fun n => by
  have h : (n ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • φ.hom (regularBimod.equiv ℂ ↥N 1) =
      ((1 : N) ⊗ₜ[ℂ] op n) • φ.hom (regularBimod.equiv ℂ ↥N 1) := by
    rw [← map_smul φ.hom, ← map_smul φ.hom, regularBimod.smul_equiv, regularBimod.smul_equiv]
    simp
  exact congrArg (powerBimod.equiv N k).symm h

/-- **Central vectors are morphisms from the unit.** -/
noncomputable def centralEquiv :
    (regularBimod ℂ ↥N ⟶ (powerBimod N k).toModuleCat) ≃ₗ[ℂ] TensorPowerSucc.central N k where
  toFun φ := ⟨(powerBimod.equiv N k).symm (φ.hom (regularBimod.equiv ℂ ↥N 1)),
    mem_central_of_hom N k φ⟩
  map_add' _ _ := Subtype.ext (map_add (powerBimod.equiv N k).symm _ _)
  map_smul' c φ := Subtype.ext ((powerBimod.equiv N k).symm_apply_eq.2
    (powerBimod.equiv_base_smul N k c _).symm)
  invFun v := centralHom (powerBimod.equiv N k v.1) fun n =>
    congrArg (powerBimod.equiv N k) (v.2 n)
  left_inv φ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    obtain ⟨z, rfl⟩ := (regularBimod.equiv ℂ ↥N).surjective z
    have hz : regularBimod.equiv ℂ ↥N z =
        (z ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • regularBimod.equiv ℂ ↥N 1 := by
      rw [regularBimod.smul_equiv]; simp
    rw [hz]
    refine (map_smul _ _ _).trans ((congrArg (_ • ·) ?_).trans (map_smul _ _ _).symm)
    exact centralHom_one _ _
  right_inv v := Subtype.ext ((powerBimod.equiv N k).symm_apply_eq.2 (centralHom_one _ _))

/-- **The dimensions of the central vectors.** -/
theorem finrank_central_eq_finrank_hom_iterate :
    finrank ℂ (TensorPowerSucc.central N k) = finrank ℂ (𝟙_ (BimodCatB ℂ N) ⟶
      (fun Y : BimodCatB ℂ N => inclusionBimodule N ⊗ Y)^[k + 1] (𝟙_ (BimodCatB ℂ N))) := by
  obtain ⟨e⟩ := powerBimod.nonempty_iterate_iso N k
  exact (centralEquiv N k).finrank_eq.symm.trans
    (Linear.homCongr ℂ (Iso.refl _) e.symm).finrank_eq

end FarTopology.Subfactor
