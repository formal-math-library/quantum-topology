/-
Linear maps out of the skein algebra of oriented tangles.
-/
import Canon.Lemmas.ComparisonTheorems.TangleSkein.Basic

/-!
# Linear maps out of the skein algebra of tangles

A function of oriented tangles that satisfies the three local relations extends to a linear map of
the skein algebra.

## Main definitions

* `MixedLemmas.Homfly.TangleAlgebra.skeinFunctions`: the functions that satisfy the relations.

## Main results

* `MixedLemmas.Homfly.TangleAlgebra.exists_linearMap_ofTangle`: the universal property.
-/

open CategoryTheory MonoidalCategory TangleB

universe w u

noncomputable section

namespace MixedLemmas.Homfly.TangleAlgebra

variable {R : Type w} [CommRing R] (x v : Rˣ) (z : R) (n : ℕ) (N : Type u) [AddCommGroup N]
  [Module R N]

/-- The functions of oriented `n`-tangles that satisfy the three local relations. -/
def skeinFunctions : Submodule R (End (upRow n) → N) where
  carrier := {F |
    (∀ {p q : FT} (a : upRow n ⟶ p ⊗ (up ⊗ up) ⊗ q) (b : p ⊗ (up ⊗ up) ⊗ q ⟶ upRow n),
      (↑x⁻¹ : R) • F (a ≫ p ◁ (β_ up up).hom ▷ q ≫ b) -
        (x : R) • F (a ≫ p ◁ (β_ up up).inv ▷ q ≫ b) = z • F (a ≫ b)) ∧
    (∀ {p q : FT} (a : upRow n ⟶ p ⊗ up ⊗ q) (b : p ⊗ up ⊗ q ⟶ upRow n),
      F (a ≫ p ◁ FT.twist.hom.app up ▷ q ≫ b) = ((x : R) * (↑v⁻¹ : R)) • F (a ≫ b)) ∧
    ∀ {p q : FT} (a : upRow n ⟶ p ⊗ FT.of [] ⊗ q) (b : p ⊗ FT.of [] ⊗ q ⟶ upRow n),
      z • F (a ≫ p ◁ Homfly.circle ▷ q ≫ b) = ((↑v⁻¹ : R) - v) • F (a ≫ b)}
  zero_mem' := by simp
  add_mem' {F G} hF hG := by
    refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
    · simp only [Pi.add_apply, smul_add, ← hF.1, ← hG.1]
      abel
    · simp only [Pi.add_apply, smul_add, hF.2.1, hG.2.1]
    · simp only [Pi.add_apply, smul_add, hF.2.2, hG.2.2]
  smul_mem' r F hF := by
    refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
    · simp only [Pi.smul_apply, smul_comm _ r, ← hF.1, smul_sub]
    · simp only [Pi.smul_apply, smul_comm _ r, hF.2.1]
    · simp only [Pi.smul_apply, smul_comm _ r, hF.2.2]

variable {x v z n N}

/-- Tangles act on these functions, put below the argument. -/
def skeinFunctionsAction : End (upRow n) →* Module.End R (skeinFunctions x v z n N) where
  toFun T :=
    { toFun F := ⟨fun U => F.1 (T ≫ U), by
        refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
        · simpa using F.2.1 (T ≫ a) b
        · simpa using F.2.2.1 (T ≫ a) b
        · simpa using F.2.2.2 (T ≫ a) b⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by
    ext F U
    exact congrArg F.1 (Category.id_comp U)
  map_mul' T T' := by
    ext F U
    exact congrArg F.1 (Category.assoc T' T U)

/-- **The universal property for linear maps.** A function of oriented tangles that satisfies the
three local relations extends to a linear map of the skein algebra. -/
theorem exists_linearMap_ofTangle {F : End (upRow n) → N} (hF : F ∈ skeinFunctions x v z n N) :
    ∃ φ : TangleAlgebra R x v z n →ₗ[R] N, ∀ T, φ (ofTangle x v z T) = F T := by
  let ρ := lift (x := x) (v := v) (z := z) (A := Module.End R (skeinFunctions x v z n N))
    skeinFunctionsAction
    (fun a b => by
      ext G U
      simpa [skeinFunctionsAction] using G.2.1 a (b ≫ U))
    (fun a b => by
      ext G U
      simpa [skeinFunctionsAction] using G.2.2.1 a (b ≫ U))
    (fun a b => by
      ext G U
      simpa [skeinFunctionsAction] using G.2.2.2 a (b ≫ U))
  refine ⟨LinearMap.proj (𝟙 (upRow n)) ∘ₗ (skeinFunctions x v z n N).subtype ∘ₗ
    LinearMap.applyₗ (⟨F, hF⟩ : skeinFunctions x v z n N) ∘ₗ ρ.toLinearMap, fun T => ?_⟩
  have h : ρ (ofTangle x v z T) = skeinFunctionsAction T := lift_ofTangle _ _ _ _ T
  change (ρ (ofTangle x v z T) ⟨F, hF⟩).1 (𝟙 _) = F T
  rw [h]
  exact congrArg F (Category.comp_id T)

end MixedLemmas.Homfly.TangleAlgebra

end
