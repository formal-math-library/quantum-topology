/-
Morphisms out of the identity absorb the loops of central objects.
-/
import Canon.Lemmas.TensorCat.MoritaCentre.ModFunctor.Endo
import Canon.Lemmas.TensorCat.MoritaCentre.InductionSection

/-!
# Morphisms out of the identity absorb loops

Let `Q` be a property of functors over the centre that is stable under the action and under
isomorphisms. A family `ν G : G ⟶ G (d ⊗ -)` on the objects with this property, natural and
compatible with the action, absorbs the loop of the induced object of the unit around `d`, which
is a sum of morphisms through the unit object.

* `TensorCat.ModFunctor.exists_absorb`: the statement.
-/

universe w v₁ u₁ v₂ u₂

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory DrinfeldCenter MonoidalLeftAction
open MoritaCentre (InductionSection)

namespace ModFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D]
  [MonoidalPreadditive C] [MonoidalPreadditive D]
  {k : Type w} [Ring k] [Linear k C] [Linear k D] [MonoidalLinear k C] [MonoidalLinear k D]
  {P : DrinfeldCenter D ⥤ DrinfeldCenter C} [P.Braided]

set_option backward.isDefEq.respectTransparency false in
/-- A natural family `ν G : G ⟶ G (d ⊗ -)` that is compatible with the action absorbs a sum of
morphisms through the unit object. -/
theorem exists_absorb (S : InductionSection k D) (d : D)
    (Q : ModFunctor k P → Prop) (hact : ∀ (c : C) (G : ModFunctor k P), Q G → Q (c ⊙ₗ G))
    (hiso : ∀ {G G' : ModFunctor k P}, (G ≅ G') → Q G → Q G') :
    ∃ (n : ℕ) (a : Fin n → (d ⟶ 𝟙_ D)) (b : Fin n → (𝟙_ D ⟶ d)),
      ∀ (ν : ∀ G : ModFunctor k P, Q G → (G ⟶ (precomp d).obj G)),
        (∀ {G G' : ModFunctor k P} (hG : Q G) (hG' : Q G') (f : G ⟶ G'),
          f ≫ ν G' hG' = ν G hG ≫ (precomp d).map f) →
        (∀ (c : C) (G : ModFunctor k P) (hG : Q G),
          c ⊴ₗ ν G hG ≫ (precompActionIso d c G).hom = ν (c ⊙ₗ G) (hact c G hG)) →
        ∀ (G : ModFunctor k P) (hG : Q G),
          ν G hG ≫ (precompMap (∑ j, a j ≫ b j)).app G = ν G hG := by
  obtain ⟨n, a, b, hab⟩ := S.exists_loop_eq_sum d
  refine ⟨n, a, b, fun ν hnat hlin G hG => ?_⟩
  let Y := S.J.obj (𝟙_ D)
  let e : (value P).obj Y ⊙ₗ G ≅ (precomp ((forget D).obj Y)).obj G :=
    isoMk (fun x => G.iso Y x) (fun g => G.iso_naturality_right Y g)
      (fun Z x => by
        rw [action_iso_hom]
        exact (iso_comp_cross G Z Y x).trans (by simp only [Category.assoc]))
  have hG' : Q ((precomp ((forget D).obj Y)).obj G) := hiso e (hact _ G hG)
  refine hom_ext fun x => ?_
  rw [← hab]
  refine app_comp_map_loop G Y d (S.η (𝟙_ D)) (S.κ (𝟙_ D)) (S.η_κ _) (ν G hG) (ν _ hG')
    (hnat hG hG' _) (fun y => ?_) x
  have h := congrArg (fun t => app t y) (hnat (hact _ G hG) hG' e.hom)
  rw [← hlin _ G hG] at h
  exact h.trans (congrArg (· ≫ _) (Category.comp_id _))

end ModFunctor

end TensorCat
