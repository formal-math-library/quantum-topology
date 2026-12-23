import Canon.Lemmas.ModularExtension.EquivalentExtension
import Canon.Lemmas.ModularExtension.Relative.Frame

/-!
# Central triples

Let `E` be a symmetric fusion category and `η : E ⥤ C` an embedding in a braided fusion category. A
**central triple** of an extension `(M, ι)` of `C`, an extension `(N, κ)` of `E` and an extension
`(Z, j)` of `C` is a fusion category `F` with central embeddings of `M`, of `N` and of `Z`, the last
with the reverse braiding, whose values centralize each other and which agree in `F` on `C` and on
`E`. It says that `(Z, j)` is the product of `(M, ι)` and `(N, κ)` over `E`.

* `TensorCat.IsCentralTriple η ι κ j a b z`: the functors `a`, `b` and `z` to the Drinfeld centre of
  `F` form a central triple.
* `TensorCat.IsCentralTriple.exists_left`, `TensorCat.IsCentralTriple.exists_right`,
  `TensorCat.IsCentralTriple.exists_rev`: the extensions may be replaced by equivalent ones.
* `TensorCat.IsCentralTriple.swap`: when `C` is `E`, the extensions `M` and `N` may be exchanged.
-/

open CategoryTheory MonoidalCategory
open CategoryTheory.Functor (MonoidallyIso)

universe v₀ v₁ v₂ v₃ v₄ v u₀ u₁ u₂ u₃ u₄ u₅ u₆

namespace CategoryTheory.Functor.MonoidallyIso

/-- A monoidal isomorphism between `K ⋙ G` and `K'`, followed by two functors. -/
theorem comp_comp {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] {X : Type u₂}
    [Category.{v₂} X] [MonoidalCategory X] {Y : Type u₃} [Category.{v₃} Y] [MonoidalCategory Y]
    {D : Type u₄} [Category.{v₄} D] [MonoidalCategory D] {F : Type u₅} [Category.{v} F]
    [MonoidalCategory F] {K : B ⥤ X} [K.LaxMonoidal] {G : X ⥤ Y} [G.LaxMonoidal] {K' : B ⥤ Y}
    [K'.LaxMonoidal] (h : MonoidallyIso (K ⋙ G) K') (x : Y ⥤ D) [x.LaxMonoidal] (U : D ⥤ F)
    [U.LaxMonoidal] : MonoidallyIso (K ⋙ (G ⋙ x) ⋙ U) (K' ⋙ x ⋙ U) :=
  ((assoc G x U).comp_left K).trans ((assoc K G (x ⋙ U)).symm.trans (h.comp_right (x ⋙ U)))

end CategoryTheory.Functor.MonoidallyIso

namespace TensorCat

/-- A full embedding followed by a central embedding is a central embedding. -/
theorem IsCentralEmbedding.comp {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear ℂ M]
    {M' : Type u₃} [Category.{v} M'] [Preadditive M'] [Linear ℂ M'] {F : Type u₅} [Category.{v} F]
    [Preadditive F] [Linear ℂ F] [MonoidalCategory F] [MonoidalPreadditive F] [MonoidalLinear ℂ F]
    {x : M ⥤ DrinfeldCenter F} (h : IsCentralEmbedding x) (G : M' ⥤ M) [G.Additive] [G.Linear ℂ]
    [G.Full] [G.Faithful] : IsCentralEmbedding (G ⋙ x) := by
  obtain ⟨_, _, _, _⟩ := h
  exact ⟨inferInstance, inferInstance, inferInstanceAs (G ⋙ x ⋙ DrinfeldCenter.forget F).Full,
    inferInstanceAs (G ⋙ x ⋙ DrinfeldCenter.forget F).Faithful⟩

variable {E : Type u₀} [Category.{v₀} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [BraidedCategory E] [IsFusion ℂ E]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]
  {Z : Type u₄} [Category.{v} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z]
  {F : Type u₅} [Category.{v} F] [Preadditive F] [Linear ℂ F] [MonoidalCategory F]
  [MonoidalPreadditive F] [MonoidalLinear ℂ F] [IsFusion ℂ F]

/-- The central embeddings `a`, `b` and `z` form a **central triple** of the extensions `(M, ι)`,
`(N, κ)` and `(Z, j)`. -/
structure IsCentralTriple (η : E ⥤ C) [η.Braided] (ι : C ⥤ M) [ι.Braided] (κ : E ⥤ N) [κ.Braided]
    (j : C ⥤ Z) [j.Braided] (a : M ⥤ DrinfeldCenter F) [a.Braided] (b : N ⥤ DrinfeldCenter F)
    [b.Braided] (z : RevBraided Z ⥤ DrinfeldCenter F) [z.Braided] : Prop where
  isCentralEmbedding_left : IsCentralEmbedding a
  isCentralEmbedding_right : IsCentralEmbedding b
  isCentralEmbedding_rev : IsCentralEmbedding z
  centralize_left_right : ∀ X Y, Centralize (a.obj X) (b.obj Y)
  centralize_left_rev : ∀ X Y, Centralize (a.obj X) (z.obj Y)
  centralize_right_rev : ∀ X Y, Centralize (b.obj X) (z.obj Y)
  monoidallyIso_rev : MonoidallyIso (ι ⋙ a ⋙ DrinfeldCenter.forget F)
    (RevBraided.toRev j ⋙ z ⋙ DrinfeldCenter.forget F)
  monoidallyIso_right : MonoidallyIso (η ⋙ ι ⋙ a ⋙ DrinfeldCenter.forget F)
    (κ ⋙ b ⋙ DrinfeldCenter.forget F)
  FPdimCat_eq : FPdimCat ℂ F = FPdimCat ℂ C * FPdimCat ℂ E ^ 2

namespace IsCentralTriple

variable {η : E ⥤ C} [η.Braided] {ι : C ⥤ M} [ι.Braided] {κ : E ⥤ N} [κ.Braided] {j : C ⥤ Z}
  [j.Braided] {a : M ⥤ DrinfeldCenter F} [a.Braided] {b : N ⥤ DrinfeldCenter F} [b.Braided]
  {z : RevBraided Z ⥤ DrinfeldCenter F} [z.Braided]

section Transport

variable {M' : Type u₆} [Category.{v} M'] [Preadditive M'] [Linear ℂ M'] [MonoidalCategory M']
  [BraidedCategory M']

/-- The first extension of a central triple may be replaced by an equivalent one. -/
theorem exists_left (h : IsCentralTriple η ι κ j a b z) {ι' : C ⥤ M'} [ι'.Braided]
    (e : IsEquivalentExtension ι' ι) :
    ∃ (a' : M' ⥤ DrinfeldCenter F) (_ : a'.Braided), IsCentralTriple η ι' κ j a' b z := by
  obtain ⟨G, _, _, _, _, t, ht⟩ := e
  have h₁ := MonoidallyIso.comp_comp ⟨t, ht⟩ a (DrinfeldCenter.forget F)
  exact ⟨G ⋙ a, inferInstance, h.isCentralEmbedding_left.comp G, h.isCentralEmbedding_right,
    h.isCentralEmbedding_rev, fun _ _ => h.centralize_left_right _ _,
    fun _ _ => h.centralize_left_rev _ _, h.centralize_right_rev, h₁.trans h.monoidallyIso_rev,
    (h₁.comp_left η).trans h.monoidallyIso_right, h.FPdimCat_eq⟩

/-- The second extension of a central triple may be replaced by an equivalent one. -/
theorem exists_right (h : IsCentralTriple η ι κ j a b z) {κ' : E ⥤ M'} [κ'.Braided]
    (e : IsEquivalentExtension κ' κ) :
    ∃ (b' : M' ⥤ DrinfeldCenter F) (_ : b'.Braided), IsCentralTriple η ι κ' j a b' z := by
  obtain ⟨G, _, _, _, _, t, ht⟩ := e
  have h₁ := MonoidallyIso.comp_comp ⟨t, ht⟩ b (DrinfeldCenter.forget F)
  exact ⟨G ⋙ b, inferInstance, h.isCentralEmbedding_left, h.isCentralEmbedding_right.comp G,
    h.isCentralEmbedding_rev, fun _ _ => h.centralize_left_right _ _, h.centralize_left_rev,
    fun _ _ => h.centralize_right_rev _ _, h.monoidallyIso_rev,
    h.monoidallyIso_right.trans h₁.symm, h.FPdimCat_eq⟩

/-- The third extension of a central triple may be replaced by an equivalent one. -/
theorem exists_rev (h : IsCentralTriple η ι κ j a b z) {j' : C ⥤ M'} [j'.Braided]
    (e : IsEquivalentExtension j' j) :
    ∃ (z' : RevBraided M' ⥤ DrinfeldCenter F) (_ : z'.Braided),
      IsCentralTriple η ι κ j' a b z' := by
  obtain ⟨G, _, _, _, _, t, ht⟩ := e
  have h₀ : MonoidallyIso (RevBraided.toRev j' ⋙ RevBraided.map G) (RevBraided.toRev j) := ⟨t, ht⟩
  have h₁ := h₀.comp_comp z (DrinfeldCenter.forget F)
  have : (RevBraided.map G).Full := inferInstanceAs G.Full
  have : (RevBraided.map G).Faithful := inferInstanceAs G.Faithful
  exact ⟨RevBraided.map G ⋙ z, inferInstance, h.isCentralEmbedding_left, h.isCentralEmbedding_right,
    h.isCentralEmbedding_rev.comp (RevBraided.map G), h.centralize_left_right,
    fun _ _ => h.centralize_left_rev _ _, fun _ _ => h.centralize_right_rev _ _,
    h.monoidallyIso_rev.trans h₁.symm, h.monoidallyIso_right, h.FPdimCat_eq⟩

end Transport

/-- The first two extensions of a symmetric category may be exchanged. -/
theorem swap {ι : E ⥤ M} [ι.Braided] {j : E ⥤ Z} [j.Braided]
    (h : IsCentralTriple (𝟭 E) ι κ j a b z) : IsCentralTriple (𝟭 E) κ ι j b a z :=
  have h₁ := (MonoidallyIso.id_comp _).symm.trans h.monoidallyIso_right
  ⟨h.isCentralEmbedding_right, h.isCentralEmbedding_left, h.isCentralEmbedding_rev,
    fun _ _ => (h.centralize_left_right _ _).symm, h.centralize_right_rev, h.centralize_left_rev,
    h₁.symm.trans h.monoidallyIso_rev, (MonoidallyIso.id_comp _).trans h₁.symm, h.FPdimCat_eq⟩

end IsCentralTriple

end TensorCat
