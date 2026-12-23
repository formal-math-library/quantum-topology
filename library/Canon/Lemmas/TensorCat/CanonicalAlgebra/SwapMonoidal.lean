/-
The morphisms `toFst` form a monoidal natural transformation of free module functors.
-/
import Canon.Lemmas.DeligneProduct.Variables
import Canon.Lemmas.TensorCat.CanonicalAlgebra.KleisliTensor

/-!
# The isomorphism between the two embeddings over the coend is monoidal

In the setting of `Canon.Lemmas.TensorCat.CanonicalAlgebra.Swap`, let `L = ⨁ᵢ E (X' i, X i)`,
where the monoidal functor `E : B × B ⥤ P` to a braided category `P` is braided for the reverse
braiding of its first variable and the braiding of its second one.  The morphisms
`toFst b b' : E (𝟙, b) ⟶ E (b, 𝟙) ⊗ L` are morphisms between free `L`-modules, from the value at
`b` of the second variable `b ↦ E (𝟙, b)` of `E` to that of its first variable `b ↦ E (b, 𝟙)`.

* `toFst_eq_of_exactPairing`: the morphism `toFst b b'` does not depend on the right dual `b'`
  of `b`;
* `isMonoidal_of_app_hom_eq_toFst`: a natural transformation between the two free module
  functors whose components are the morphisms `toFst` is monoidal.  This is the form, for the
  category of free modules, of the identities `toFst_tensor` and `toFst_unit`.

The algebra structure of `L` enters as an instance whose multiplication and unit are the
morphisms `mul` and `one`, so that the statement applies to any instance built from
`TensorCat.CanonicalAlgebra.monObj`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Semisimple CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor.OplaxMonoidal

universe w v₁ v₂ u₁ u₂ w'

namespace TensorCat

namespace CanonicalAlgebra

variable {k : Type w} [Semiring k]
  {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B] [Preadditive B]
  [MonoidalPreadditive B] [Linear k B] [MonoidalLinear k B]
  {P : Type u₂} [Category.{v₂} P] [MonoidalCategory P] [Preadditive P] [MonoidalPreadditive P]
  [Linear k P]
  {E : B × B ⥤ P} [E.Monoidal]
  {ι : Type w'} [Fintype ι] {X : ι → B} (X' : ι → B) [∀ i, ExactPairing (X i) (X' i)]
  [HasBiproduct (summand E X X')]
  (hE : IsBilinear E k) (h : CenterInduction.IsSplitSemisimple k X)

omit [BraidedCategory B] [MonoidalPreadditive P] [Fintype ι] in
include hE in
/-- The morphism `toFst` of an object does not depend on the choice of its right dual. -/
theorem toFst_eq_of_exactPairing (b b' b'' : B) (p : ExactPairing b b')
    (q : ExactPairing b b'') :
    (letI := p; toFst E X' h b b') = (letI := q; toFst E X' h b b'') := by
  have h1 := (letI := p; letI := q; emap_comp_toFst X' hE h b b' b b'' (𝟙 b))
  rw [emap_id, emap_id, Category.id_comp, id_whiskerRight, Category.comp_id] at h1
  exact h1.symm

section Monoidal

variable [BraidedCategory P] [MonObj (coendObj E X X')] [IsCommMonObj (coendObj E X X')]
  (hmul : (MonObj.mul : coendObj E X X' ⊗ coendObj E X X' ⟶ coendObj E X X') = mul E X' h)
  (hone : (MonObj.one : 𝟙_ P ⟶ coendObj E X X') = one E X' h)
  (hβ : ∀ a a' b b' : B, μ E (a, b) (a', b') ≫ emap E (β_ a' a).inv (β_ b b').hom =
    (β_ (E.obj (a, b)) (E.obj (a', b'))).hom ≫ μ E (a', b') (a, b))

include hE hmul hone hβ in
/-- **The morphisms `toFst` form a monoidal natural transformation.**  Let `L` be the coend
with its algebra structure, and let `E` be braided for the reverse braiding of its first
variable and the braiding of its second one.  A natural transformation from the free module
functor `b ↦ E (𝟙, b)` to the free module functor `b ↦ E (b, 𝟙)` whose component at every `b`
is the morphism `toFst b b'`, for some right dual `b'` of `b`, is monoidal. -/
theorem isMonoidal_of_app_hom_eq_toFst
    (τ : sndFunctor E ⋙ FreeMod.free (coendObj E X X') ⟶
      fstFunctor E ⋙ FreeMod.free (coendObj E X X'))
    (hτ : ∀ b : B, ∃ (b' : B) (_ : ExactPairing b b'), (τ.app b).hom = toFst E X' h b b') :
    NatTrans.IsMonoidal τ where
  unit := by
    obtain ⟨u', p, hu⟩ := hτ (𝟙_ B)
    have e1 : ε (sndFunctor E ⋙ FreeMod.free (coendObj E X X')) = FreeMod.inc (ε E) := by
      rw [Functor.LaxMonoidal.comp_ε, ε_sndFunctor]
      exact Category.id_comp _
    have e2 : ε (fstFunctor E ⋙ FreeMod.free (coendObj E X X')) = FreeMod.inc (ε E) := by
      rw [Functor.LaxMonoidal.comp_ε, ε_fstFunctor]
      exact Category.id_comp _
    rw [e1, e2]
    ext
    erw [FreeMod.inc_comp_hom]
    rw [hu, toFst_eq_of_exactPairing X' hE h (𝟙_ B) u' (𝟙_ B) p inferInstance,
      toFst_unit X' h,
      FreeMod.inc_hom, FreeMod.unit, hone]
    rfl
  tensor b c := by
    obtain ⟨b', pb, hb⟩ := hτ b
    obtain ⟨c', pc, hc⟩ := hτ c
    obtain ⟨d, pd, hd⟩ := hτ (b ⊗ c)
    have e1 : μ (sndFunctor E ⋙ FreeMod.free (coendObj E X X')) b c =
        FreeMod.inc (μ E (𝟙_ B, b) (𝟙_ B, c) ≫ emap E (λ_ (𝟙_ B)).hom (𝟙 (b ⊗ c))) := by
      rw [Functor.LaxMonoidal.comp_μ, μ_sndFunctor]
      exact Category.id_comp _
    have e2 : μ (fstFunctor E ⋙ FreeMod.free (coendObj E X X')) b c =
        FreeMod.inc (μ E (b, 𝟙_ B) (c, 𝟙_ B) ≫ emap E (𝟙 (b ⊗ c)) (λ_ (𝟙_ B)).hom) := by
      rw [Functor.LaxMonoidal.comp_μ, μ_fstFunctor]
      exact Category.id_comp _
    rw [e1, e2]
    ext
    erw [FreeMod.inc_comp_hom, FreeMod.comp_inc_hom]
    rw [FreeMod.tensorHom_eq, FreeMod.comp_hom,
      FreeMod.whiskerRight_hom, FreeMod.whiskerLeft_hom, hb, hc, hd, FreeMod.act, hmul]
    have hd' : (letI := pd; toFst E X' h (b ⊗ c) d) = toFst E X' h (b ⊗ c) (c' ⊗ b') :=
      toFst_eq_of_exactPairing X' hE h (b ⊗ c) d (c' ⊗ b') pd inferInstance
    rw [hd']
    change (μ E (𝟙_ B, b) (𝟙_ B, c) ≫ emap E (λ_ (𝟙_ B)).hom (𝟙 (b ⊗ c))) ≫
        toFst E X' h (b ⊗ c) (c' ⊗ b') =
      ((toFst E X' h b b' ▷ E.obj (𝟙_ B, c) ≫
        FreeMod.slide (coendObj E X X') (E.obj (b, 𝟙_ B)) (E.obj (𝟙_ B, c))) ≫
      (E.obj (b, 𝟙_ B) ◁ toFst E X' h c c' ≫
          (α_ (E.obj (b, 𝟙_ B)) (E.obj (c, 𝟙_ B)) (coendObj E X X')).inv) ▷ coendObj E X X' ≫
        (α_ (E.obj (b, 𝟙_ B) ⊗ E.obj (c, 𝟙_ B)) (coendObj E X X') (coendObj E X X')).hom ≫
        (E.obj (b, 𝟙_ B) ⊗ E.obj (c, 𝟙_ B)) ◁ mul E X' h) ≫
      (μ E (b, 𝟙_ B) (c, 𝟙_ B) ≫ emap E (𝟙 (b ⊗ c)) (λ_ (𝟙_ B)).hom) ▷ coendObj E X X'
    simp only [Category.assoc]
    exact (toFst_tensor X' h hβ hE b b' c c').symm

end Monoidal

end CanonicalAlgebra

end TensorCat
