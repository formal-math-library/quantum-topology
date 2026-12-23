import Canon.Lemmas.TensorCat.TC.Proofs.SourceLabels

/-!
# The 3-category of finite tensor categories is presented

The 3-category of finite tensor categories is the part on these of the Morita category of finitely
cocomplete linear categories.  It has a presentation, so that the functors with a presentation are
exactly the models of this 3-category.

## Main results

* `TensorCat.TCPresentation.nonempty_of_isTC`: the presentation.
* `TensorCat.TCPresentation.isTC_iff_nonempty`: the functors with a presentation are the models of
  the 3-category of finite tensor categories.
* `TensorCat.TCPresentation.exists_isDeligneMonoidal_of_isTC`: its monoidal product is the Deligne
  tensor product.
* `TensorCat.TCPresentation.exists_presentation`: over a perfect field presentations exist.
-/

universe w

open CategoryTheory HigherCat ComparisonTheorems.TCPresentation

namespace TensorCat.TCPresentation

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}

/-- The 3-category of finite tensor categories, as a part of the Morita category of finitely
cocomplete linear categories, has a presentation. -/
theorem nonempty_of_isTC (hA : IsTC k A) : Nonempty (TCPresentation k A) :=
  Supplements.nonempty_presentation_of_isTC hA

/-- **Presentations and the 3-category of finite tensor categories.** A functor on Segal's category
`Γ` is the 3-category of finite tensor categories, a part of the Morita category of finitely
cocomplete linear categories, exactly when it has a presentation. -/
theorem isTC_iff_nonempty : IsTC k A ↔ Nonempty (TCPresentation k A) :=
  ⟨nonempty_of_isTC, fun ⟨P⟩ => P.isTC⟩

/-- The monoidal product of the 3-category of finite tensor categories is the Deligne tensor
product, and its unit is the category of finite-dimensional vector spaces. Here every object is that
of a finite tensor category, up to equivalence, and two finite bimodule categories, two functors or
two transformations between them have equivalent cells only when they are equivalent, isomorphic or
equal. -/
theorem exists_isDeligneMonoidal_of_isTC (hA : IsTC k A) :
    ∃ (obj : FinTensorCat.{w, w, w + 1} k → (A.obj (1 : ℕ)).Obj)
      (one : ∀ {C D : FinTensorCat.{w, w, w + 1} k}, FinBimodCat k C D →
        (oneHom (A.obj (1 : ℕ)) (obj C) (obj D)).Obj)
      (two : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D},
        (M ⟶ N) → (twoHom (A.obj (1 : ℕ)) (one M) (one N)).Obj)
      (three : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f g : M ⟶ N},
        (f ⟶ g) → ((twoHom (A.obj (1 : ℕ)) (one M) (one N)).homSpace (two f) (two g)).Obj),
      IsDeligneMonoidal A obj one two three ∧
        (∀ x : (A.obj (1 : ℕ)).Obj, ∃ C, IsEquivalentObj (A.obj (1 : ℕ)) (obj C) x) ∧
        (∀ {C D : FinTensorCat.{w, w, w + 1} k} (M N : FinBimodCat k C D),
          IsEquivalentObj (oneHom (A.obj (1 : ℕ)) (obj C) (obj D)) (one M) (one N) ↔
            Nonempty (Bicategory.Equivalence M N)) ∧
        (∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} (f g : M ⟶ N),
          IsEquivalentObj (twoHom (A.obj (1 : ℕ)) (one M) (one N)) (two f) (two g) ↔
            Nonempty (f ≅ g)) ∧
        ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f g : M ⟶ N}
          (η θ : f ⟶ g), IsEquivalentObj ((twoHom (A.obj (1 : ℕ)) (one M) (one N)).homSpace
            (two f) (two g)) (three η) (three θ) → η = θ :=
  let ⟨P⟩ := nonempty_of_isTC hA
  ⟨P.obj, P.one, P.two, P.three, P.product, P.obj_essSurj, fun _ _ => P.one_equiv_iff,
    fun _ _ => P.two_equiv_iff, P.three_injective⟩

variable (k) in
/-- Over a perfect field some symmetric monoidal complete 3-fold Segal space has a presentation as
the 3-category of finite tensor categories. -/
theorem exists_presentation :
    ∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3,
      IsSymmetricMonoidal A ∧ (∀ m : SegalGamma, IsCompleteNFoldSegal (A.obj m)) ∧
        Nonempty (TCPresentation k A) :=
  have ⟨A, hA⟩ := Supplements.exists_isTC k
  have ⟨P⟩ := nonempty_of_isTC hA
  ⟨A, P.monoidal.1, P.monoidal.2, ⟨P⟩⟩

end TensorCat.TCPresentation
