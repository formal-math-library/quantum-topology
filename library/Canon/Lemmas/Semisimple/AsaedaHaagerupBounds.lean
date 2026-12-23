import Canon.Lemmas.Semisimple.AsaedaHaagerupCount
import Canon.Lemmas.Semisimple.FrobeniusClass
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Transport of the numbers of the counting argument for index `(5 + √17) / 2`

The hypotheses `CategoryTheory.AsaedaHaagerupCount.Bounds k m s` on two objects of a linear
monoidal category are dimensions of spaces of morphisms between tensor words. They pass through
a linear monoidal functor that is full and faithful, and the first object may then be replaced by
an isomorphic one (`CategoryTheory.AsaedaHaagerupCount.Bounds.map`): this carries the numbers
from a model to the bimodules of a subfactor.

In a Frobenius class with generator `G` that contains `S`, the non-zero morphism from `S G S G`
to `G S` turns the bound on the morphisms from `S G S` to `G S G` into an equality
(`CategoryTheory.AsaedaHaagerupCount.Bounds.finrank_hom_SGS_GSG`).
-/

open CategoryTheory Limits Module MonoidalCategory

universe v' u' v u

namespace CategoryTheory.AsaedaHaagerupCount

variable {k : Type*} [Field k] {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

omit [MonoidalCategory D] [MonoidalCategory C] in
/-- A linear functor that is full and faithful preserves the dimensions of the spaces of
morphisms; the images of the two objects may be replaced by isomorphic objects. -/
theorem finrank_hom_eq_of_fullyFaithful (F : D ⥤ C) [F.Additive] [F.Linear k] [F.Full]
    [F.Faithful] {X Y : D} {X' Y' : C} (eX : F.obj X ≅ X') (eY : F.obj Y ≅ Y') :
    finrank k (X' ⟶ Y') = finrank k (X ⟶ Y) := by
  rw [← (Linear.homCongr k eX eY).finrank_eq]
  exact (LinearEquiv.ofBijective (F.mapLinearMap k)
    ⟨F.map_injective, F.map_surjective⟩).finrank_eq.symm

/-- **The numbers of a model pass through a linear monoidal full faithful functor**, and the
generator may be replaced by an isomorphic object. -/
theorem Bounds.map (F : D ⥤ C) [F.Monoidal] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
    {m s : D} {G : C} (e : F.obj m ≅ G) (hB : Bounds k m s) : Bounds k G (F.obj s) := by
  have t : ∀ {A B : D} {A' B' : C}, (F.obj A ≅ A') → (F.obj B ≅ B') →
      (F.obj (A ⊗ B) ≅ A' ⊗ B') := fun eA eB =>
    (Functor.Monoidal.μIso F _ _).symm ≪≫ tensorIso eA eB
  have u : F.obj (𝟙_ D) ≅ 𝟙_ C := (Functor.Monoidal.εIso F).symm
  have r : F.obj s ≅ F.obj s := Iso.refl _
  have fr : ∀ {X Y : D} {X' Y' : C}, (F.obj X ≅ X') → (F.obj Y ≅ Y') →
      finrank k (X' ⟶ Y') = finrank k (X ⟶ Y) := fun eX eY =>
    finrank_hom_eq_of_fullyFaithful F eX eY
  obtain ⟨f, hf⟩ := hB.ne_zero
  exact
    { hom_unit_G := (fr u e).trans_le hB.hom_unit_G
      hom_G_G := (fr e e).trans_le hB.hom_G_G
      hom_GG_GG := (fr (t e e) (t e e)).trans_le hB.hom_GG_GG
      hom_GGG_GG := (fr (t (t e e) e) (t e e)).trans_le hB.hom_GGG_GG
      hom_GGG_GGG := (fr (t (t e e) e) (t (t e e) e)).trans_le hB.hom_GGG_GGG
      hom_G_SG := (fr e (t r e)).trans hB.hom_G_SG
      hom_G_GS := (fr e (t e r)).trans hB.hom_G_GS
      hom_G_SGS := (fr e (t r (t e r))).trans_le hB.hom_G_SGS
      hom_SG_GS := (fr (t r e) (t e r)).trans_le hB.hom_SG_GS
      hom_GG_SG := (fr (t e e) (t r e)).trans hB.hom_GG_SG
      hom_GG_GS := (fr (t e e) (t e r)).trans hB.hom_GG_GS
      hom_GG_SGS := (fr (t e e) (t r (t e r))).trans_le hB.hom_GG_SGS
      hom_GG_SGG := (fr (t e e) (t r (t e e))).trans hB.hom_GG_SGG
      hom_GSG_GS := (fr (t e (t r e)) (t e r)).trans_le hB.hom_GSG_GS
      hom_SGS_GSG := (fr (t r (t e r)) (t e (t r e))).trans_le hB.hom_SGS_GSG
      hom_GSG_GG := (fr (t e (t r e)) (t e e)).trans hB.hom_GSG_GG
      hom_GSG_SGG := (fr (t e (t r e)) (t r (t e e))).trans_le hB.hom_GSG_SGG
      ne_zero := ⟨(t (t r e) (t r e)).inv ≫ F.map f ≫ (t e r).hom, fun h0 => hf <| by
        apply F.map_injective
        rw [F.map_zero, ← cancel_epi (t (t r e) (t r e)).inv, ← cancel_mono (t e r).hom,
          Category.assoc, h0, comp_zero, zero_comp]⟩ }

section Frobenius

variable [HasBinaryBiproducts C] {K : ObjectProperty C} {G S : C}

/-- In a Frobenius class with generator `G` that contains `S`, the space of morphisms from
`S G S` to `G S G` has dimension one: it is bounded by `1`, and by Frobenius reciprocity on the
right it has the dimension of the space of morphisms from `S G S G` to `G S`, which is not
zero. -/
theorem Bounds.finrank_hom_SGS_GSG (hK : K.IsFrobeniusClass k G) (hS : K S)
    (hB : Bounds k G S) : finrank k (S ⊗ (G ⊗ S) ⟶ G ⊗ (S ⊗ G)) = 1 := by
  have hG := hK.prop_gen
  have hA : K (S ⊗ (G ⊗ S)) := hK.prop_tensor hS (hK.prop_tensor hG hS)
  have hGS : K (G ⊗ S) := hK.prop_tensor hG hS
  refine le_antisymm hB.hom_SGS_GSG ?_
  obtain ⟨f, hf⟩ := hB.ne_zero
  have e₁ : (S ⊗ G) ⊗ (S ⊗ G) ≅ (S ⊗ (G ⊗ S)) ⊗ G :=
    (α_ (S ⊗ G) S G).symm ≪≫ whiskerRightIso (α_ S G S) G
  have h1 : finrank k ((S ⊗ (G ⊗ S)) ⊗ G ⟶ G ⊗ S) =
      finrank k ((S ⊗ G) ⊗ (S ⊗ G) ⟶ G ⊗ S) :=
    (Linear.homCongr k e₁ (Iso.refl (G ⊗ S))).finrank_eq.symm
  have h2 : finrank k (S ⊗ (G ⊗ S) ⟶ G ⊗ (S ⊗ G)) =
      finrank k (S ⊗ (G ⊗ S) ⟶ (G ⊗ S) ⊗ G) :=
    (Linear.homCongr k (Iso.refl (S ⊗ (G ⊗ S))) (α_ G S G)).finrank_eq.symm
  rw [h2, ← hK.finrank_tensorRight hA hGS, h1]
  have := hK.finite (hK.prop_tensor (hK.prop_tensor hS hG) (hK.prop_tensor hS hG)) hGS
  have : Nontrivial ((S ⊗ G) ⊗ (S ⊗ G) ⟶ G ⊗ S) := ⟨⟨f, 0, hf⟩⟩
  exact Module.finrank_pos

end Frobenius

end CategoryTheory.AsaedaHaagerupCount
