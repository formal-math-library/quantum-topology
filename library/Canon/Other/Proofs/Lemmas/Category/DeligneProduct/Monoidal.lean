import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.Extension
import Canon.Other.Proofs.Lemmas.Category.TensorExtension.Monoidal

/-!
# The monoidal structure on the target of an extension base

A monoidal structure on the source of an extension base gives a bifunctor on the target, right
exact linear in each variable, which agrees with the tensor product on values of the base. It makes
the target a monoidal category in which tensoring with an object is right exact linear.

See more: Deligne, *Catégories tannakiennes*, Proposition 5.16.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w v₁ u₁

variable {k : Type w} [CommRing k] {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E]
  {P : Type (w + 1)} [Category.{w} P] [Abelian P] [Linear k P] {b : E ⥤ P}

/-- A composite of right exact linear functors is right exact linear. -/
theorem isRightExactLinear_comp {L M N : Type*} [Category L] [Preadditive L] [Linear k L]
    [Category M] [Preadditive M] [Linear k M] [Category N] [Preadditive N] [Linear k N]
    {F : L ⥤ M} {G : M ⥤ N} (hF : IsRightExactLinear k F) (hG : IsRightExactLinear k G) :
    IsRightExactLinear k (F ⋙ G) := by
  obtain ⟨_, _, _⟩ := hF
  obtain ⟨_, _, _⟩ := hG
  exact ⟨inferInstance, inferInstance, comp_preservesFiniteColimits F G⟩

/-- The identity functor is right exact linear. -/
theorem isRightExactLinear_id {L : Type*} [Category L] [Preadditive L] [Linear k L] :
    IsRightExactLinear k (𝟭 L) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

variable (k) in
/-- A bifunctor on the target of a base, right exact linear in each variable, with comparisons to
the tensor product of the source. -/
abbrev BaseTensor (b : E ⥤ P) :=
  TensorExtension (fun F : P ⥤ P ↦ IsRightExactLinear k F) b

omit [MonoidalCategory E] in
/-- An extension base is a base for right exact linear endofunctors. -/
theorem IsExtensionBase.isTensorBase (hb : IsExtensionBase k b) :
    IsTensorBase (fun F : P ⥤ P ↦ IsRightExactLinear k F) b fun _ _ _ ↦ False :=
  IsTensorBase.of_bijective (hb.bijective P) isRightExactLinear_comp isRightExactLinear_id

/-- A base whose translates by objects of the source extend carries such a bifunctor. -/
theorem nonempty_baseTensor (hb : IsExtensionBase k b)
    (hl : ∀ x, ∃ G : P ⥤ P, IsRightExactLinear k G ∧ Nonempty (b ⋙ G ≅ tensorLeft x ⋙ b))
    (hr : ∀ y, ∃ G : P ⥤ P, IsRightExactLinear k G ∧ Nonempty (b ⋙ G ≅ tensorRight y ⋙ b)) :
    Nonempty (BaseTensor k b) := by
  obtain ⟨T, h₁, h₂, e, he₁, he₂⟩ := hb.exists_bifunctor hb
    (curriedTensor E ⋙ (Functor.whiskeringRight E E P).obj b) (fun x ↦ hl x) (fun y ↦ hr y)
  exact ⟨⟨T, h₁, h₂, e, he₁, he₂⟩⟩

namespace BaseTensor

variable (hb : IsTensorBase (fun F : P ⥤ P ↦ IsRightExactLinear k F) b fun _ _ _ ↦ False)
  (X : BaseTensor k b)
include hb

/-- Tensoring with a fixed object from either side is right exact. -/
theorem preservesFiniteColimits_tensor (A : P) :
    letI := X.monoidalCategory hb X.respects_none
    PreservesFiniteColimits (tensorLeft A) ∧ PreservesFiniteColimits (tensorRight A) :=
  ⟨(X.adm A).preservesFiniteColimits,
    (X.adm_flip A).preservesFiniteColimits⟩

end BaseTensor

end Canon
