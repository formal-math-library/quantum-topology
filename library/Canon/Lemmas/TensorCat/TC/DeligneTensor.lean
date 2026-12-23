/-
The condition that the monoidal product of labelled cells is the Deligne tensor product, read in
homotopy categories.
-/
import Canon.Bordism.Higher.RelativeTheory
import Canon.Lemmas.HigherCat.ArrowsMonoidal
import Canon.Lemmas.HigherCat.HoCatNFoldSegal
import Canon.Lemmas.TensorCat.SymmetricFamilyIso
import Canon.PrTensor.Presentation.Proofs.Transport.Equivalence
import Canon.TensorCat.TC.Presentation

/-!
# The Deligne tensor product as the tensor product of homotopy categories

The homotopy category of a symmetric monoidal complete fold Segal space is a symmetric monoidal
category, and so are those of its spaces of 1-morphisms and of 2-morphisms. The condition
`TensorCat.IsDeligneMonoidal` holds exactly when their tensor products take labelled cells to the
labels of the Deligne tensor products.

## Main result

* `TensorCat.isDeligneMonoidal_iff`
-/

universe w

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace

namespace TensorCat

open TCPresentation (arrowsFunctor homSpaceArrow doubleArrowMap)

variable {k : Type w} [Field k]

/-- The identities are the product of identities through the isomorphisms that present a functor as
a product. -/
theorem SubThreeCat.isProductTransformation_id_iff {C₁ C₂ C D₁ D₂ D : FinTensorCat.{w, w, w + 1} k}
    {TC : FinTensorCat.Product C₁ C₂ C} {TD : FinTensorCat.Product D₁ D₂ D}
    {M M' : FinBimodCat k C₁ D₁} {N N' : FinBimodCat k C₂ D₂} {Q Q' : FinBimodCat k C D}
    {E : FinBimodCat.ExternalProduct M N TC TD Q} {E' : FinBimodCat.ExternalProduct M' N' TC TD Q'}
    {f : M ⟶ M'} {g : N ⟶ N'} {h : Q ⟶ Q'} {e : SubThreeCat.ProductComparison E E' f g h} :
    SubThreeCat.IsProductTransformation E E' e e (𝟙 f) (𝟙 g) (𝟙 h) ↔
      SubThreeCat.IsProductVia E E' f g h e := by
  refine ⟨fun t => t.1, fun t => ⟨t, t, fun m n => ?_⟩⟩
  change 𝟙 _ ≫ (e m n).hom = (e m n).hom ≫ (E'.functor.map (𝟙 _)).app _ ≫
    (E'.functor.obj _).map (𝟙 _)
  simp

variable [PerfectField k]

/-- **The monoidal product of labelled cells is the Deligne tensor product.** Let `A` be a symmetric
monoidal complete 3-fold Segal space, and take on the homotopy categories of objects, of 1-morphisms
and of 2-morphisms the symmetric monoidal structures that `A` induces. Then
`TensorCat.IsDeligneMonoidal` says that the label of `Vect` is the unit, and that
* there are isomorphisms `[C] ⊗ [D] ≅ [C ⊠ D]`, for every Deligne tensor product `C ⊠ D`, that take
  `[M] ⊗ [N]` to `[M ⊠ N]` for bimodule categories, and the braiding to the exchange of the factors;
* there are isomorphisms `[M] ⊗ [N] ≅ [M ⊠ N]` that take `[f] ⊗ [g]` to `[f ⊠ g]` for bimodule
  functors;
* there are isomorphisms `[f] ⊗ [g] ≅ [f ⊠ g]` that take `[α] ⊗ [β]` to `[α ⊠ β]` for
  transformations. -/
theorem isDeligneMonoidal_iff {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
    (hA : IsSymmetricMonoidalComplete A)
    [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
    (h₀ : Nonempty (InducedComparisons A))
    [MonoidalCategory (hoCat ((A ⋙ arrowsFunctor 2).obj (1 : ℕ)))]
    [SymmetricCategory (hoCat ((A ⋙ arrowsFunctor 2).obj (1 : ℕ)))]
    (h₁ : Nonempty (InducedComparisons (A ⋙ arrowsFunctor 2)))
    [MonoidalCategory (hoCat ((A ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).obj (1 : ℕ)))]
    [SymmetricCategory (hoCat ((A ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).obj (1 : ℕ)))]
    (h₂ : Nonempty (InducedComparisons (A ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1)))
    (obj : FinTensorCat.{w, w, w + 1} k → (A.obj (1 : ℕ)).Obj)
    (one : ∀ {C D : FinTensorCat.{w, w, w + 1} k}, FinBimodCat k C D →
      (oneHom (A.obj (1 : ℕ)) (obj C) (obj D)).Obj)
    (two : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D},
      (M ⟶ N) → (twoHom (A.obj (1 : ℕ)) (one M) (one N)).Obj)
    (three : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f g : M ⟶ N},
      (f ⟶ g) →
        ((twoHom (A.obj (1 : ℕ)) (one M) (one N)).homSpace (two f) (two g)).Obj) :
    let one' : ∀ {C D : FinTensorCat.{w, w, w + 1} k}, FinBimodCat k C D →
        ((A ⋙ arrowsFunctor 2).obj (1 : ℕ)).Obj :=
      fun {C D} M => objMap (homSpaceArrow _ (obj C) (obj D)) (one M)
    let two' : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D}, (M ⟶ N) →
        ((A ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).obj (1 : ℕ)).Obj :=
      fun {_ _} {M N} f => objMap (doubleArrowMap _ (one M) (one N)) (two f)
    let twoHo : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D}, (M ⟶ N) →
        ((hoCat.mk (one' M) : hoCat ((A ⋙ arrowsFunctor 2).obj (1 : ℕ))) ⟶ hoCat.mk (one' N)) :=
      fun f => hoCat.homMk (objMap (homSpaceMap (homSpaceArrow _ _ _) _ _) (two f))
    let threeHo : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f g : M ⟶ N},
        (f ⟶ g) →
          ((hoCat.mk (two' f) : hoCat ((A ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).obj (1 : ℕ))) ⟶
            hoCat.mk (two' g)) :=
      fun η => hoCat.homMk (objMap (homSpaceMap (doubleArrowMap _ _ _) _ _) (three η))
    IsDeligneMonoidal A obj one two three ↔
      Nonempty (hoCat.mk (obj (FinTensorCat.vect k)) ≅ 𝟙_ (hoCat (A.obj (1 : ℕ)))) ∧
      (∃ φ : ∀ {C D E : FinTensorCat.{w, w, w + 1} k}, FinTensorCat.Product C D E →
          ((hoCat.mk (obj C) : hoCat (A.obj (1 : ℕ))) ⊗ hoCat.mk (obj D) ≅ hoCat.mk (obj E)),
        (∀ {C C' D D' E E' : FinTensorCat.{w, w, w + 1} k} {T : FinTensorCat.Product C D E}
            {T' : FinTensorCat.Product C' D' E'} {M : FinBimodCat k C C'} {N : FinBimodCat k D D'}
            {Q : FinBimodCat k E E'}, FinBimodCat.ExternalProduct M N T T' Q →
          (hoCat.homMk (one M) ⊗ₘ hoCat.homMk (one N)) ≫ (φ T').hom =
            (φ T).hom ≫ hoCat.homMk (one Q)) ∧
        ∀ {C D E : FinTensorCat.{w, w, w + 1} k} {T : FinTensorCat.Product C D E}
            {T' : FinTensorCat.Product D C E}, T.IsFlip T' →
          (β_ (hoCat.mk (obj C)) (hoCat.mk (obj D))).hom ≫ (φ T').hom = (φ T).hom) ∧
      (∀ {C₁ C₂ C D₁ D₂ D : FinTensorCat.{w, w, w + 1} k} (TC : FinTensorCat.Product C₁ C₂ C)
          (TD : FinTensorCat.Product D₁ D₂ D),
        ∃ φ : ∀ {M : FinBimodCat k C₁ D₁} {N : FinBimodCat k C₂ D₂} {Q : FinBimodCat k C D},
            FinBimodCat.ExternalProduct M N TC TD Q →
              ((hoCat.mk (one' M) : hoCat ((A ⋙ arrowsFunctor 2).obj (1 : ℕ))) ⊗
                hoCat.mk (one' N) ≅ hoCat.mk (one' Q)),
          ∀ {M M' : FinBimodCat k C₁ D₁} {N N' : FinBimodCat k C₂ D₂} {Q Q' : FinBimodCat k C D}
            {E : FinBimodCat.ExternalProduct M N TC TD Q}
            {E' : FinBimodCat.ExternalProduct M' N' TC TD Q'} {f : M ⟶ M'} {g : N ⟶ N'}
            {h : Q ⟶ Q'}, SubThreeCat.IsProductFunctor E E' f g h →
            (twoHo f ⊗ₘ twoHo g) ≫ (φ E').hom = (φ E).hom ≫ twoHo h) ∧
      ∀ {C₁ C₂ C D₁ D₂ D : FinTensorCat.{w, w, w + 1} k} {M M' : FinBimodCat k C₁ D₁}
          {N N' : FinBimodCat k C₂ D₂} {TC : FinTensorCat.Product C₁ C₂ C}
          {TD : FinTensorCat.Product D₁ D₂ D} {Q Q' : FinBimodCat k C D}
          (E : FinBimodCat.ExternalProduct M N TC TD Q)
          (E' : FinBimodCat.ExternalProduct M' N' TC TD Q'),
        ∃ φ : ∀ {f : M ⟶ M'} {g : N ⟶ N'} {h : Q ⟶ Q'}
            {e : SubThreeCat.ProductComparison E E' f g h}, SubThreeCat.IsProductVia E E' f g h e →
              ((hoCat.mk (two' f) :
                hoCat ((A ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).obj (1 : ℕ))) ⊗
                  hoCat.mk (two' g) ≅ hoCat.mk (two' h)),
          ∀ {f f' : M ⟶ M'} {g g' : N ⟶ N'} {h h' : Q ⟶ Q'}
            {e : SubThreeCat.ProductComparison E E' f g h}
            {e' : SubThreeCat.ProductComparison E E' f' g' h'} {α : f ⟶ f'} {β : g ⟶ g'}
            {γ : h ⟶ h'} (t : SubThreeCat.IsProductTransformation E E' e e' α β γ),
            (threeHo α ⊗ₘ threeHo β) ≫ (φ t.2.1).hom = (φ t.1).hom ≫ threeHo γ := by
  intro one' two' twoHo threeHo
  have a₁ := BraidedDualizability.Transport.IsSymmetricMonoidalComplete.compArrowsFunctor hA
  have a₂ : IsSymmetricMonoidalComplete (A ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1) :=
    BraidedDualizability.Transport.IsSymmetricMonoidalComplete.compArrowsFunctor a₁
  have hu : IsUnitObj A (obj (FinTensorCat.vect k)) ↔
      Nonempty (hoCat.mk (obj (FinTensorCat.vect k)) ≅ 𝟙_ (hoCat (A.obj (1 : ℕ)))) := by
    obtain ⟨⟨-, -, u, -, -, -⟩⟩ := h₀
    refine ⟨fun ⟨_, e, h⟩ => ?_, fun ⟨i⟩ => ?_⟩
    · obtain ⟨i⟩ := (isEquivalentObj_iff_nonempty_iso (hA.2 _).1 _ _).1 h
      exact ⟨i.symm ≪≫ (u.app (hoCat.mk e)).symm⟩
    · obtain ⟨e⟩ := HigherBord.nonempty_obj_zero hA.1
      exact ⟨hA.1, e, (isEquivalentObj_iff_nonempty_iso (hA.2 _).1 _ _).2
        ⟨(u.app (hoCat.mk e)).symm ≪≫ i.symm⟩⟩
  constructor
  · rintro ⟨-, u, s, p, q⟩
    refine ⟨hu.1 u, ?_, fun TC TD => ?_, fun E E' => ?_⟩
    · obtain ⟨φ, hφ, hβ⟩ := (isSymmetricTensorFamily_iff_exists_iso_tensor hA h₀
        _ _ _ _ _ _ _ _ _ _ _).1 s
      refine ⟨fun {C D E} T => φ ⟨C, D, E, T⟩, fun {C C' D D' E E' T T' M N Q} X =>
        hφ (x := ⟨C, D, E, T⟩) (x' := ⟨C', D', E', T'⟩) ⟨M, N, Q, X⟩, fun {C D E T T'} h => ?_⟩
      simpa [hoCat.homMk_idHom] using hβ ⟨C, D, E, T, T', ⟨h⟩⟩
    · obtain ⟨φ, hφ, -⟩ := (isSymmetricTensorFamily_iff_exists_iso_tensor a₁ h₁
        _ _ _ _ _ _ _ _ _ _ _).1 (p TC TD)
      exact ⟨fun {M N Q} E => φ ⟨M, N, Q, E⟩, fun {M M' N N' Q Q' E E' f g h} ⟨e, he⟩ =>
        hφ (x := ⟨M, N, Q, E⟩) (x' := ⟨M', N', Q', E'⟩)
          ⟨(f, g, h), e, SubThreeCat.isProductTransformation_id_iff.2 he⟩⟩
    · obtain ⟨φ, hφ, -⟩ := (isSymmetricTensorFamily_iff_exists_iso_tensor a₂ h₂
        _ _ _ _ _ _ _ _ _ _ _).1 (q E E')
      exact ⟨fun {f g h e} he => φ ⟨f, g, h, e, SubThreeCat.isProductTransformation_id_iff.2 he⟩,
        fun {f f' g g' h h' e e' α β γ} t =>
          hφ (x := ⟨f, g, h, e, SubThreeCat.isProductTransformation_id_iff.2 t.1⟩)
            (x' := ⟨f', g', h', e', SubThreeCat.isProductTransformation_id_iff.2 t.2.1⟩)
            ⟨(α, β, γ), t⟩⟩
  · rintro ⟨u, ⟨φ, hφ, hβ⟩, p, q⟩
    refine ⟨hA.1, hu.2 u,
      (isSymmetricTensorFamily_iff_exists_iso_tensor hA h₀ _ _ _ _ _ _ _ _ _ _ _).2
        ⟨fun x => φ x.2.2.2, fun s => hφ s.2.2.2, fun b => ?_⟩,
      fun TC TD => ?_, fun E E' => ?_⟩
    · simpa [hoCat.homMk_idHom] using hβ b.2.2.2.2.2.down
    · obtain ⟨χ, hχ⟩ := p TC TD
      exact (isSymmetricTensorFamily_iff_exists_iso_tensor a₁ h₁
        _ _ _ _ _ _ _ _ _ _ _).2 ⟨fun x => χ x.2.2.2, fun s =>
        hχ (s.2.imp fun _ t => t.1), fun b => b.elim⟩
    · obtain ⟨χ, hχ⟩ := q E E'
      exact (isSymmetricTensorFamily_iff_exists_iso_tensor a₂ h₂
        _ _ _ _ _ _ _ _ _ _ _).2 ⟨fun x => χ x.2.2.2.2.1, fun s => hχ s.2,
        fun b => b.elim⟩

end TensorCat
