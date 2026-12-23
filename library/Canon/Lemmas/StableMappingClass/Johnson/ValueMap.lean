/-
Transport of Johnson values along linear maps of the target.
-/
import Canon.Surface.JohnsonHomomorphism

/-!
# Johnson values and linear maps

A linear map `L` that carries the form `Q` to `k` times the form `Q'`, with `k * k = 1`, carries a
value `t` to `k • Λ³L t`.

## Main results

* `StableMappingClass.Johnson.contractLeft_map`: contraction after the induced algebra map.
* `StableMappingClass.Johnson.isJohnsonValue_map`: the transport.
-/

noncomputable section

namespace StableMappingClass.Johnson

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Contraction commutes with the algebra map induced by a linear map. -/
theorem contractLeft_map (L : M →ₗ[R] N) (d : Module.Dual R N) (t : ExteriorAlgebra R M) :
    CliffordAlgebra.contractLeft d (ExteriorAlgebra.map L t) =
      ExteriorAlgebra.map L (CliffordAlgebra.contractLeft (d ∘ₗ L) t) := by
  induction t using CliffordAlgebra.left_induction with
  | algebraMap r => simp [CliffordAlgebra.contractLeft_algebraMap]
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x m hx =>
    rw [map_mul, show ExteriorAlgebra.map L (CliffordAlgebra.ι 0 m) = ExteriorAlgebra.ι R (L m) from
      ExteriorAlgebra.map_apply_ι L m, ExteriorAlgebra.ι, CliffordAlgebra.contractLeft_ι_mul,
      CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, map_mul, hx]
    exact congrArg (fun z => d (L m) • _ - z * _) (ExteriorAlgebra.map_apply_ι L m).symm

/-- The induced map on an exterior power is the induced algebra map. -/
theorem coe_exteriorPower_map (n : ℕ) (L : M →ₗ[R] N) (t : ⋀[R]^n M) :
    (exteriorPower.map n L t : ExteriorAlgebra R N) =
      ExteriorAlgebra.map L (t : ExteriorAlgebra R M) := by
  have h : (⋀[R]^n N).subtype ∘ₗ exteriorPower.map n L =
      (ExteriorAlgebra.map L).toLinearMap ∘ₗ (⋀[R]^n M).subtype := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
    simp [ExteriorAlgebra.map_apply_ιMulti]
  exact LinearMap.congr_fun h t

/-- **Transport.** A linear map carrying the form to `k` times the form carries values to `k`
times their images. -/
theorem isJohnsonValue_map {G A A' : Type*} [Group G] [AddCommGroup A] [Module ℤ A]
    [AddCommGroup A'] [Module ℤ A'] (L : A →ₗ[ℤ] A') {h : G → A}
    {Q : LinearMap.BilinForm ℤ A} {Q' : LinearMap.BilinForm ℤ A'} {k : ℤ} (hk : k * k = 1)
    (hQ : ∀ a b, Q' (L a) (L b) = k * Q a b) {θ : G → G} {t : ⋀[ℤ]^3 A}
    (ht : Surface.IsJohnsonValue h Q θ t) :
    Surface.IsJohnsonValue (fun x => L (h x)) Q' θ (k • exteriorPower.map 3 L t) := by
  intro x
  obtain ⟨n, y, z, hy, hsum⟩ := ht x
  refine ⟨n, y, z, hy, ?_⟩
  have hd : Q'.flip (L (h x)) ∘ₗ L = k • Q.flip (h x) := LinearMap.ext fun a => by simp [hQ]
  have hleft : ∑ i, ExteriorAlgebra.ι ℤ (L (h (y i))) * ExteriorAlgebra.ι ℤ (L (h (z i))) =
      ExteriorAlgebra.map L (∑ i, ExteriorAlgebra.ι ℤ (h (y i)) * ExteriorAlgebra.ι ℤ (h (z i))) := by
    simp [map_sum, ExteriorAlgebra.map_apply_ι]
  rw [hleft, hsum, AddSubgroupClass.coe_zsmul, map_zsmul, coe_exteriorPower_map,
    contractLeft_map, hd]
  simp [Algebra.smul_def, ← mul_assoc, ← Int.cast_mul, hk]

end StableMappingClass.Johnson
