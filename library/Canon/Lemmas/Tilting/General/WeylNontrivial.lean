/-
The Weyl modules of dominant highest weight are not zero.
-/
import Canon.Lemmas.Tilting.Ribbon.WeylLattice

/-!
# Weyl modules of dominant highest weight are not zero

Let `C` be a Cartan datum of finite type, `ζ` a unit of a field `k` and `x` a dominant weight.
The lattice `U_A v_x` of the Weyl modules of highest weight `x` is a free module over
`ℤ[X, X⁻¹]` that contains the vector `v_x ≠ 0`, so its base change to `k`, the Weyl module at
`ζ`, has a basis indexed by a nonempty type.

* `Tilting.WeylModule.nontrivial_of_isDominant`: the Weyl module is not zero.
* `Tilting.WeylModule.highestWeightVector_ne_zero_of_isDominant`: its highest weight vector,
  which generates it, is not zero.
-/

namespace Tilting.WeylModule

open QuantumGroup

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type*} [Field k] (ζ : kˣ)

/-- For a Cartan datum of finite type, the Weyl module of a dominant highest weight at a unit
of a field is not zero. -/
theorem nontrivial_of_isDominant (hC : C.IsFiniteType) {x : I → ℤ} (hx : C.IsDominant x) :
    Nontrivial (WeylModule C k ζ x) := by
  obtain ⟨n, rfl⟩ : ∃ n : I → ℕ, x = fun i => (n i : ℤ) :=
    ⟨fun i => (x i).toNat, funext fun i => (Int.toNat_of_nonneg (hx i)).symm⟩
  have := WeylModule.IntegralForm.free C n hC
  have : Nontrivial (WeylModule.IntegralForm C (fun i => (n i : ℤ))) :=
    ⟨⟨⟨WeylModule.genericVector C _, Submodule.subset_span rfl⟩, 0, fun h =>
      simpleVac_ne_zero _ _ _ (congrArg Subtype.val h)⟩⟩
  let b := Module.Free.chooseBasis (laurentSubalgebra ℤ ℚ)
    (WeylModule.IntegralForm C (fun i => (n i : ℤ)))
  obtain ⟨i⟩ := b.index_nonempty
  exact ⟨⟨latticeBasis C k ζ _ b i, 0, (latticeBasis C k ζ _ b).ne_zero i⟩⟩

/-- For a Cartan datum of finite type, the highest weight vector of the Weyl module of a
dominant highest weight at a unit of a field is not zero. -/
theorem highestWeightVector_ne_zero_of_isDominant (hC : C.IsFiniteType) {x : I → ℤ}
    (hx : C.IsDominant x) : WeylModule.highestWeightVector C k ζ x ≠ 0 := by
  intro h0
  have := nontrivial_of_isDominant C ζ hC hx
  obtain ⟨w, hw⟩ := exists_ne (0 : WeylModule C k ζ x)
  have htop : (⊤ : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ)
      (WeylModule C k ζ x)) = ⊥ := by
    rw [← WeylModule.span_highestWeightVector C k ζ x, h0, Submodule.span_zero_singleton]
  exact hw ((Submodule.mem_bot _).1 (htop ▸ Submodule.mem_top))

end Tilting.WeylModule
