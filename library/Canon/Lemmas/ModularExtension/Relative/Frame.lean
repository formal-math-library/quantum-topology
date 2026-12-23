import Canon.Lemmas.ModularExtension.Relative.Comparison
import Canon.Lemmas.ModularExtension.Relative.Junction
import Canon.Lemmas.ModularExtension.Relative.Reconstruction
import Canon.Lemmas.ModularExtension.Relative.Sections
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.ModularDeligneProduct

/-!
# Local modules over the canonical algebra from three functors to a Drinfeld centre

Let `B` be a braided fusion category with functors `ι₁ : B ⥤ M₁` and `ι₂ : B ⥤ M₂` to non-degenerate
braided fusion categories. A braided fusion category `W` is the category of local modules over the
canonical algebra of `B` in the Deligne product of `M₁`, with the reverse braiding, and `M₂`, if
`M₁`, `M₂` and `W`, the first and the last with the reverse braidings, have braided functors to the
Drinfeld centre of a fusion category `F` of the right dimension, which are full embeddings in `F`,
have values that centralize each other, and agree on `B` in `F`.

* `TensorCat.IsCentralEmbedding x`: the functor `x` to the Drinfeld centre of `F` is a full
  embedding in `F`.
* `TensorCat.canonicalAlgebra.isEquivalentExtension_fst`,
  `TensorCat.canonicalAlgebra.isEquivalentExtension_snd`: the theorem for extensions of a category
  `D` that lies in `M₁` or in `M₂`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor (MonoidallyIso)

universe v₁ v₂ v u₁ u₂ u₃ u₄ u₅ u₆ u₇

namespace TensorCat

/-- A linear functor to the Drinfeld centre of `F` is a **central embedding** in `F` if its
composition with the forgetful functor is full and faithful. -/
structure IsCentralEmbedding {M : Type u₂} [Category.{v₁} M] [Preadditive M] [Linear ℂ M]
    {F : Type u₅} [Category.{v} F] [Preadditive F] [Linear ℂ F] [MonoidalCategory F]
    [MonoidalPreadditive F] [MonoidalLinear ℂ F] (x : M ⥤ DrinfeldCenter F) : Prop where
  additive : x.Additive
  linear : x.Linear ℂ
  full : (x ⋙ DrinfeldCenter.forget F).Full
  faithful : (x ⋙ DrinfeldCenter.forget F).Faithful

namespace canonicalAlgebra

open CanonicalAlgebra LocalMod

variable {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RightRigidCategory B]
  [IsFusion ℂ B]
  {M₁ : Type u₂} [Category.{v} M₁] [Preadditive M₁] [Linear ℂ M₁] [MonoidalCategory M₁]
  [BraidedCategory M₁] [IsFusion ℂ M₁]
  {M₂ : Type u₃} [Category.{v} M₂] [Preadditive M₂] [Linear ℂ M₂] [MonoidalCategory M₂]
  [BraidedCategory M₂] [IsFusion ℂ M₂]
  {P : Type u₄} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P] [HasFiniteBiproducts P]
  [IsFusion ℂ P] [HasCoequalizers P] [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  (ι₁ : B ⥤ M₁) [ι₁.Braided] [ι₁.Additive] [ι₁.Linear ℂ]
  (ι₂ : B ⥤ M₂) [ι₂.Braided] [ι₂.Additive] [ι₂.Linear ℂ] [ι₂.Full]
  (T : RevBraided M₁ × M₂ ⥤ P) [T.Monoidal]
  [hT : Fact (IsDeligneProduct ℂ T)] [hb : Fact (IsProdBraided T)]
  {F : Type u₅} [Category.{v} F] [Preadditive F] [Linear ℂ F] [MonoidalCategory F]
  [MonoidalPreadditive F] [MonoidalLinear ℂ F] [IsFusion ℂ F]
  {W : Type u₆} [Category.{v} W] [Preadditive W] [Linear ℂ W] [MonoidalCategory W]
  [BraidedCategory W] [IsFusion ℂ W]
  {D : Type u₇} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  {A : P} [MonObj A] [IsCommMonObj A]

/-- The theorem for extensions of a category in the Deligne product. -/
theorem isEquivalentExtension_freeFunctor (hM₁ : HasTrivialMugerCenter M₁)
    (hM₂ : HasTrivialMugerCenter M₂) (hA : IsCondensable ℂ A) (i : canonicalAlgebra ι₁ ι₂ T ≅ A)
    [IsMonHom i.hom] (x₁ : RevBraided M₁ ⥤ DrinfeldCenter F) [x₁.Braided]
    (hx₁ : IsCentralEmbedding x₁) (x₂ : M₂ ⥤ DrinfeldCenter F) [x₂.Braided]
    (hx₂ : IsCentralEmbedding x₂) (w : RevBraided W ⥤ DrinfeldCenter F) [w.Braided]
    (hw : IsCentralEmbedding w)
    (hc : ∀ X Y, Centralize (x₁.obj X) (x₂.obj Y)) (hw₁ : ∀ X Y, Centralize (x₁.obj X) (w.obj Y))
    (hw₂ : ∀ X Y, Centralize (x₂.obj X) (w.obj Y))
    (hσ : MonoidallyIso (RevBraided.toRev ι₁ ⋙ x₁ ⋙ DrinfeldCenter.forget F)
      (ι₂ ⋙ x₂ ⋙ DrinfeldCenter.forget F))
    (hJ : ∀ X Y, Nonempty ((x₁ ⋙ DrinfeldCenter.forget F).obj X ≅
      (x₂ ⋙ DrinfeldCenter.forget F).obj Y) → ∃ b : B, Nonempty (Y ≅ ι₂.obj b))
    (hF : FPdimCat ℂ F * FPdimCat ℂ B ≤ FPdimCat ℂ M₁ * FPdimCat ℂ M₂)
    (hW : FPdimCat ℂ M₁ * FPdimCat ℂ M₂ ≤ FPdimCat ℂ W * FPdimCat ℂ B ^ 2)
    (d : D ⥤ P) [d.Braided] (hd : ∀ c, Centralize (d.obj c) A) (j : D ⥤ W) [j.Braided]
    (hj : ∀ (Φ : P ⥤ DrinfeldCenter F) [Φ.Braided], MonoidallyIso (fstFunctor T ⋙ Φ) x₁ →
      MonoidallyIso (sndFunctor T ⋙ Φ) x₂ → MonoidallyIso (d ⋙ Φ ⋙ DrinfeldCenter.forget F)
        (RevBraided.toRev j ⋙ w ⋙ DrinfeldCenter.forget F)) :
    IsEquivalentExtension (freeFunctor d hd) j := by
  obtain ⟨_, _, _, _⟩ := hx₁
  obtain ⟨_, _, _, _⟩ := hx₂
  obtain ⟨_, _, _, _⟩ := hw
  obtain ⟨Φ, _, K, _, _, _, hΦ, _, _, _, hK⟩ :=
    exists_equivalence ι₁ ι₂ T hA i x₁ x₂ hc hσ hJ hF
  let _ : RightRigidCategory P := (IsMultitensor.rigidCategory ℂ P).toRightRigidCategory
  have hP : HasTrivialMugerCenter P := hasTrivialMugerCenter_of_isDeligneProduct hT.out hb.out
    (RevBraided.hasTrivialMugerCenter_iff.2 hM₁) hM₂
  have hw (X : P) (Y : RevBraided W) : Centralize (Φ.obj X) (w.obj Y) := by
    obtain ⟨n, a, b, p, q, hpq⟩ := hT.out.exists_sum_comp_eq_id X
    refine Centralize.of_sum_comp_eq_id (fun l => Φ.map (p l)) (fun l => Φ.map (q l)) ?_ fun l => ?_
    · simp only [← Φ.map_comp, ← Φ.map_sum, hpq, Φ.map_id]
    · obtain ⟨θ, _⟩ := hΦ
      exact .of_iso_left (θ.app (a l, b l)).symm ((hw₁ _ _).tensor_left (hw₂ _ _))
  refine isEquivalentExtension_of_centralize hP hA K Φ hK w hw ?_ d hd j
    (hj Φ (monoidallyIso_fstFunctor_comp hΦ) (monoidallyIso_sndFunctor_comp hΦ))
  rw [← FrobeniusPerron.FPdim_eq_of_iso i, FPdim_eq, hT.out.FPdimCat_eq_mul]
  exact hW

/-- The theorem for extensions of a category in the first factor. -/
theorem isEquivalentExtension_fst (hM₁ : HasTrivialMugerCenter M₁)
    (hM₂ : HasTrivialMugerCenter M₂) (hA : IsCondensable ℂ A) (i : canonicalAlgebra ι₁ ι₂ T ≅ A)
    [IsMonHom i.hom] (x₁ : RevBraided M₁ ⥤ DrinfeldCenter F) [x₁.Braided]
    (hx₁ : IsCentralEmbedding x₁) (x₂ : M₂ ⥤ DrinfeldCenter F) [x₂.Braided]
    (hx₂ : IsCentralEmbedding x₂) (w : RevBraided W ⥤ DrinfeldCenter F) [w.Braided]
    (hw : IsCentralEmbedding w)
    (hc : ∀ X Y, Centralize (x₁.obj X) (x₂.obj Y)) (hw₁ : ∀ X Y, Centralize (x₁.obj X) (w.obj Y))
    (hw₂ : ∀ X Y, Centralize (x₂.obj X) (w.obj Y))
    (hσ : MonoidallyIso (RevBraided.toRev ι₁ ⋙ x₁ ⋙ DrinfeldCenter.forget F)
      (ι₂ ⋙ x₂ ⋙ DrinfeldCenter.forget F))
    (hF : FPdimCat ℂ F * FPdimCat ℂ B ≤ FPdimCat ℂ M₁ * FPdimCat ℂ M₂)
    (hW : FPdimCat ℂ M₁ * FPdimCat ℂ M₂ ≤ FPdimCat ℂ W * FPdimCat ℂ B ^ 2)
    (d : D ⥤ RevBraided M₁) [d.Braided]
    (hι : centralizer d.essImage ≤ (RevBraided.toRev ι₁).essImage)
    (hd : ∀ c, Centralize ((d ⋙ fstFunctor T).obj c) A) (j : D ⥤ W) [j.Braided]
    (hj : MonoidallyIso (d ⋙ x₁ ⋙ DrinfeldCenter.forget F)
      (RevBraided.toRev j ⋙ w ⋙ DrinfeldCenter.forget F)) :
    IsEquivalentExtension (freeFunctor (d ⋙ fstFunctor T) hd) j := by
  let U := DrinfeldCenter.forget F
  refine isEquivalentExtension_freeFunctor ι₁ ι₂ T hM₁ hM₂ hA i x₁ hx₁ x₂ hx₂ w hw hc hw₁ hw₂ hσ
    ?_ hF hW _ hd j fun Φ _ h₁ _ => ?_
  · rintro X Y ⟨e⟩
    obtain ⟨_, _, _, _⟩ := hx₁
    obtain ⟨_, _, _, _⟩ := hx₂
    have : x₁.Faithful := Functor.Faithful.of_comp x₁ U
    obtain ⟨b, ⟨f⟩⟩ := hι X fun Z ⟨c, ⟨g⟩⟩ => .of_iso_right g (.of_map x₁ (by
      obtain ⟨s, _⟩ := hj
      exact DrinfeldCenter.centralize_of_forget_iso e.symm (s.app c).symm (hw₂ _ _) (hc _ _).symm
        (hw₁ _ _)))
    obtain ⟨s, _⟩ := hσ
    exact ⟨b, ⟨(x₂ ⋙ U).preimageIso (e.symm ≪≫ ((x₁ ⋙ U).mapIso f).symm ≪≫ s.app b)⟩⟩
  · have h := (MonoidallyIso.assoc (fstFunctor T) Φ U).symm.trans (h₁.comp_right U)
    exact (MonoidallyIso.assoc d (fstFunctor T) (Φ ⋙ U)).trans ((h.comp_left d).trans hj)

/-- The theorem for extensions of a category in the second factor. -/
theorem isEquivalentExtension_snd (hM₁ : HasTrivialMugerCenter M₁)
    (hM₂ : HasTrivialMugerCenter M₂) (hA : IsCondensable ℂ A) (i : canonicalAlgebra ι₁ ι₂ T ≅ A)
    [IsMonHom i.hom] (x₁ : RevBraided M₁ ⥤ DrinfeldCenter F) [x₁.Braided]
    (hx₁ : IsCentralEmbedding x₁) (x₂ : M₂ ⥤ DrinfeldCenter F) [x₂.Braided]
    (hx₂ : IsCentralEmbedding x₂) (w : RevBraided W ⥤ DrinfeldCenter F) [w.Braided]
    (hw : IsCentralEmbedding w)
    (hc : ∀ X Y, Centralize (x₁.obj X) (x₂.obj Y)) (hw₁ : ∀ X Y, Centralize (x₁.obj X) (w.obj Y))
    (hw₂ : ∀ X Y, Centralize (x₂.obj X) (w.obj Y))
    (hσ : MonoidallyIso (RevBraided.toRev ι₁ ⋙ x₁ ⋙ DrinfeldCenter.forget F)
      (ι₂ ⋙ x₂ ⋙ DrinfeldCenter.forget F))
    (hF : FPdimCat ℂ F * FPdimCat ℂ B ≤ FPdimCat ℂ M₁ * FPdimCat ℂ M₂)
    (hW : FPdimCat ℂ M₁ * FPdimCat ℂ M₂ ≤ FPdimCat ℂ W * FPdimCat ℂ B ^ 2)
    (d : D ⥤ M₂) [d.Braided] (hι : centralizer d.essImage ≤ ι₂.essImage)
    (hd : ∀ c, Centralize ((d ⋙ sndFunctor T).obj c) A) (j : D ⥤ W) [j.Braided]
    (hj : MonoidallyIso (d ⋙ x₂ ⋙ DrinfeldCenter.forget F)
      (RevBraided.toRev j ⋙ w ⋙ DrinfeldCenter.forget F)) :
    IsEquivalentExtension (freeFunctor (d ⋙ sndFunctor T) hd) j := by
  let U := DrinfeldCenter.forget F
  refine isEquivalentExtension_freeFunctor ι₁ ι₂ T hM₁ hM₂ hA i x₁ hx₁ x₂ hx₂ w hw hc hw₁ hw₂ hσ
    ?_ hF hW _ hd j fun Φ _ _ h₂ => ?_
  · rintro X Y ⟨e⟩
    obtain ⟨_, _, _, _⟩ := hx₂
    have : x₂.Faithful := Functor.Faithful.of_comp x₂ U
    obtain ⟨b, ⟨f⟩⟩ := hι Y fun Z ⟨c, ⟨g⟩⟩ => .of_iso_right g (.of_map x₂ (by
      obtain ⟨s, _⟩ := hj
      exact DrinfeldCenter.centralize_of_forget_iso e (s.app c).symm (hw₁ _ _) (hc _ _) (hw₂ _ _)))
    exact ⟨b, ⟨f.symm⟩⟩
  · have h := (MonoidallyIso.assoc (sndFunctor T) Φ U).symm.trans (h₂.comp_right U)
    exact (MonoidallyIso.assoc d (sndFunctor T) (Φ ⋙ U)).trans ((h.comp_left d).trans hj)

end canonicalAlgebra

end TensorCat
