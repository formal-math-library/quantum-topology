/-
Multiples of tree values of bands.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SpineValue

/-!
# Multiples of tree values

Functionals of a band multiplied by a scalar have the tree value multiplied by it, so factors met
along moves pass to the values.

## Main results

* `IsBandTreeValue.smul`: the tree value of multiples.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat StringNet

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] {Rm : Type t} [Finite Rm] {κ : Type*}
  [Fintype κ] {r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}}
  {w : k} {S : BandShape C Rm κ} {pair : Rm → Rm} {b₀ : Rm} {sgn : Rm → Bool} {l : List Rm}
  {T : TreeShape}
  {Φ : (∀ lam q, 𝟙_ C ⟶ S.rootObj lam q) →
    (∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k) → k}
  {B : Center C} {f : 𝟙_ C ⟶ B.1}

omit [IsSpherical C] in
/-- **Multiples of the functionals have the multiples of the tree value.** -/
theorem IsBandTreeValue.smul (hf : IsBandTreeValue k r w S pair b₀ sgn l T Φ B f) (c : k) :
    IsBandTreeValue k r w S pair b₀ sgn l T (fun g θ => c * Φ g θ) B (c • f) := by
  obtain ⟨D, V, E, F, i, M, o, base, Y, Γ, j, disc, h, p, hp, x, hx, D', V', E', F', i', M', o',
    base', Z', ι, L, f₀, hT, e, P, rfl⟩ := hf
  refine ⟨D, V, E, F, i, M, o, base, Y, Γ, j, disc, h, p, hp, c • x, fun g θ => ?_, D', V', E',
    F', i', M', o', base', Z', ι, L, f₀, hT, e, P, ?_⟩
  · rw [Submodule.coe_smul, map_smul, hx]
    rfl
  · rw [Submodule.coe_smul, map_smul, map_smul, map_smul, Linear.smul_comp]

end ShortProofs.TuraevViroExtended

end
