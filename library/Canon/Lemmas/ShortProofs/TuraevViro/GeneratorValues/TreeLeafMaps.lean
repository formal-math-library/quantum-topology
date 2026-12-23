/-
Morphisms at the leaves of a tree from those at the leaves of its shape.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.CenterEqToHom
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeBlockMaps

/-!
# Morphisms at leaves pulled back along a reading

When a map of darts reads a word, morphisms of the centre at the leaves below give morphisms at
the leaves above, with the same product.  The morphisms that are identities off one leaf below are
identities off the leaf over it.

## Main results

* `TreeShape.exists_leafMaps`: the morphisms above.
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet

namespace TreeShape

variable {ι ι' : Type t} (s : ι → ι) (σ : ι' → ι') (jj : ι → ι') {C : Type u} [Category.{v} C]
  [MonoidalCategory C] {cl z : ι → Center C} {cl' z' : ι' → Center C}

open Classical in
/-- **Morphisms at the leaves pulled back.** -/
theorem exists_leafMaps (T : TreeShape) {i : ι} {i' : ι'}
    (hjj : ∀ m < T.len 0, jj (s^[m] i) = σ^[m] i') {x : ι} {a : ι'} (hx : x ∈ T.leaves s i)
    (hjx : jj x = a) (hcl : ∀ u ∈ T.leaves s i, cl u = cl' (jj u))
    (hzz : ∀ u ∈ T.leaves s i, z' (jj u) = z u)
    (hne : ∀ u ∈ T.leaves s i, u ≠ x → jj u ≠ a) (hz : ∀ u, u ≠ x → z u = cl u)
    (hz' : ∀ b, b ≠ a → z' b = cl' b) (η : ∀ b, cl' b ⟶ z' b)
    (hη : ∀ b (hb : b ≠ a), (η b).f = eqToHom (congrArg (·.1) (hz' b hb).symm)) :
    ∃ η' : ∀ u, cl u ⟶ z u,
      (∀ (p : (cl x).1 = (cl' a).1) (q : (z' a).1 = (z x).1),
        (η' x).f = eqToHom p ≫ (η a).f ≫ eqToHom q) ∧
      (∀ u (hu : u ≠ x), (η' u).f = eqToHom (congrArg (·.1) (hz u hu).symm)) ∧
      ∃ (P : (T.block σ cl' i').1 = (T.block s cl i).1)
        (Q : (T.block s z i).1 = (T.block σ z' i').1),
        (T.blockMap σ η i').f = eqToHom P ≫ (T.blockMap s η' i).f ≫ eqToHom Q := by
  let η' : ∀ u, cl u ⟶ z u := fun u =>
    if hu : u ∈ T.leaves s i then eqToHom (hcl u hu) ≫ η (jj u) ≫ eqToHom (hzz u hu)
    else eqToHom (hz u fun e => hu (e ▸ hx)).symm
  have hin : ∀ u (hu : u ∈ T.leaves s i),
      η' u = eqToHom (hcl u hu) ≫ η (jj u) ≫ eqToHom (hzz u hu) := fun u hu => dif_pos hu
  refine ⟨η', ?_, fun u hu => ?_, ?_⟩
  · subst hjx
    intro p q
    simp only [hin x hx, Center.comp_f, Center.eqToHom_f]
  · by_cases hl : u ∈ T.leaves s i
    · simp only [hin u hl, Center.comp_f, Center.eqToHom_f, hη _ (hne u hl hu), eqToHom_trans]
    · rw [show η' u = _ from dif_neg hl, Center.eqToHom_f]
  · obtain ⟨P, Q, h⟩ := blockMap_map s σ jj η η' T 0 hjj fun u hu =>
      ⟨hcl u hu, hzz u hu, hin u hu⟩
    refine ⟨(congrArg (·.1) P).symm, (congrArg (·.1) Q).symm, ?_⟩
    simp [h, Center.eqToHom_f]

end TreeShape

/-- Equal colours and products give one bent value. -/
theorem contractLeg_eqToHom {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A A' P P' Q Z : C} (hA : A = A') (hP : P = P') (hAP : A ⊗ P = A' ⊗ P') (t : A' ⟶ Z)
    (ev : Q ⊗ Z ⟶ 𝟙_ C) (e : 𝟙_ C ⟶ A ⊗ P) :
    contractLeg ev ((e ≫ eqToHom hAP) ≫ t ▷ P') ≫ eqToHom hP.symm =
      contractLeg ev (e ≫ (eqToHom hA ≫ t) ▷ P) := by
  subst hA hP
  simp

end ShortProofs.TuraevViroExtended

end
