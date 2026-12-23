import Canon.Other.Proofs.Category.SplitGrothendieckGroup
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The rank of the pairing through an object

A linear functional `χ` on the endomorphisms of an object `Y` pairs the maps out of `Y` to `M`
with those from `M` back. When the spaces of maps are finite dimensional the rank of the pairing
is additive in `M`, so it is defined on the split Grothendieck group. A multiplicative `χ` makes
it detect `Y`.

## Main definitions

* `Canon.pairingRank`: the rank, on the split Grothendieck group.
-/

noncomputable section

namespace Canon

open CategoryTheory Limits

variable {k C : Type*} [Field k] [Category C] [Preadditive C] [Linear k C] {Y : C}
  (χ : (Y ⟶ Y) →ₗ[k] k)

/-- The pairing of the maps from `Y` to `M` with those from `M` to `Y`. -/
def compPairing (M : C) : (Y ⟶ M) →ₗ[k] (M ⟶ Y) →ₗ[k] k where
  toFun f := χ ∘ₗ Linear.leftComp k Y f
  map_add' f g := LinearMap.ext fun h => by simp
  map_smul' c f := LinearMap.ext fun h => by simp

lemma mem_ker_compPairing {M : C} {f : Y ⟶ M} :
    f ∈ LinearMap.ker (compPairing χ M) ↔ ∀ g : M ⟶ Y, χ (f ≫ g) = 0 := by
  simp [LinearMap.ext_iff, compPairing]

lemma finrank_quotient_compPairing {M : C} {W : Type*} [AddCommGroup W] [Module k W]
    (φ : (Y ⟶ M) →ₗ[k] W) (hφ : Function.Surjective φ)
    (h : LinearMap.ker φ = LinearMap.ker (compPairing χ M)) :
    Module.finrank k ((Y ⟶ M) ⧸ LinearMap.ker (compPairing χ M)) = Module.finrank k W :=
  (Submodule.quotEquivOfEq _ _ h).symm.finrank_eq.trans
    (φ.quotKerEquivOfSurjective hφ).finrank_eq

variable [∀ A B : C, FiniteDimensional k (A ⟶ B)]

/-- The rank of the pairing given by a functional on the endomorphisms of `Y`. -/
def pairingRank : SplitK0 C →+ ℤ :=
  SplitK0.lift (fun M => (Module.finrank k ((Y ⟶ M) ⧸ LinearMap.ker (compPairing χ M)) : ℤ))
    (fun A B e => by
      have hφ : Function.Surjective ((LinearMap.ker (compPairing χ B)).mkQ ∘ₗ
          Linear.rightComp k Y e.hom) :=
        (Submodule.mkQ_surjective _).comp fun g => ⟨g ≫ e.inv, by simp⟩
      rw [Nat.cast_inj]
      refine finrank_quotient_compPairing χ _ hφ ?_
      ext f
      simp only [LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.mem_comap,
        mem_ker_compPairing, Linear.rightComp_apply]
      exact ⟨fun h g => by simpa using h (e.inv ≫ g),
        fun h g => by simpa using h (e.hom ≫ g)⟩)
    fun A B b hb => by
      have htot := IsBilimit.binary_total hb
      let φ := ((LinearMap.ker (compPairing χ A)).mkQ ∘ₗ Linear.rightComp k Y b.fst).prod
        ((LinearMap.ker (compPairing χ B)).mkQ ∘ₗ Linear.rightComp k Y b.snd)
      have hφ : Function.Surjective φ := fun ⟨a, c⟩ => by
        obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ a
        obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ c
        exact ⟨f ≫ b.inl + g ≫ b.inr, by simp [φ, -map_add]⟩
      rw [← Nat.cast_add, ← Module.finrank_prod, Nat.cast_inj]
      refine finrank_quotient_compPairing χ φ hφ ?_
      ext f
      simp only [φ, LinearMap.ker_prod, Submodule.mem_inf, LinearMap.ker_comp,
        Submodule.ker_mkQ, Submodule.mem_comap, mem_ker_compPairing,
        Linear.rightComp_apply, Category.assoc]
      refine ⟨fun h g => ?_, fun h => ⟨fun g => h _, fun g => h _⟩⟩
      rw [← Category.id_comp g, ← htot, Preadditive.add_comp, Preadditive.comp_add, map_add,
        Category.assoc, Category.assoc, h.1, h.2, add_zero]

lemma pairingRank_of (M : C) : pairingRank χ (SplitK0.of M) =
    Module.finrank k ((Y ⟶ M) ⧸ LinearMap.ker (compPairing χ M)) :=
  SplitK0.lift_of _ _ _ M

/-- The rank vanishes where no composite back to `Y` is seen by the functional. -/
lemma pairingRank_eq_zero {M : C} (h : ∀ (f : Y ⟶ M) (g : M ⟶ Y), χ (f ≫ g) = 0) :
    pairingRank χ (SplitK0.of M) = 0 := by
  rw [pairingRank_of, Nat.cast_eq_zero]
  have : Subsingleton ((Y ⟶ M) ⧸ LinearMap.ker (compPairing χ M)) :=
    Submodule.Quotient.subsingleton_iff.2
      (eq_top_iff.2 fun f _ => (mem_ker_compPairing χ).2 (h f))
  exact Module.finrank_zero_of_subsingleton

/-- A multiplicative functional sees `Y` once. -/
lemma pairingRank_self (hone : χ (𝟙 Y) = 1) (hmul : ∀ f g, χ (f ≫ g) = χ f * χ g) {M : C}
    (e : Y ≅ M) : pairingRank χ (SplitK0.of M) = 1 := by
  rw [← SplitK0.of_eq_of_iso e, pairingRank_of, Nat.cast_eq_one]
  refine finrank_eq_one (Submodule.Quotient.mk (𝟙 Y)) (fun h => ?_) fun w => ?_
  · rw [Submodule.Quotient.mk_eq_zero, mem_ker_compPairing] at h
    simpa [hone] using h (𝟙 Y)
  · obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    refine ⟨χ f, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, mem_ker_compPairing]
    intro g
    simp [hmul]

end Canon

end
