/-
The composition of isomorphism classes of bimodule functors along a tensor category.
-/
import Canon.Lemmas.BraidedDualizability.TwoCells.InducedCongr
import Canon.Lemmas.PrTensor.InducedFunctorUnique
import Canon.StatementNotions.HomotopyOneCategory

/-!
# Functors induced on composites, as isomorphism classes

Two bimodule functors induce a functor on composites of bimodule categories, which is determined
up to isomorphism. So isomorphism classes of bimodule functors are composed along a tensor
category.

* `Published5Lemmas.classOperation R h h'`: a relation between 1-morphisms that is an operation on
  isomorphism classes, as that operation.
* `Published5Lemmas.bimodInduced c c' φ ψ`: the class induced by two classes of bimodule functors.
* `Published5Lemmas.centeredInduced c c' φ ψ`: the same for centered bimodule functors.
* `bimodInduced_id`, `bimodInduced_comp`, `centeredInduced_id`, `centeredInduced_comp`: identities
  and composites.
-/

namespace Published5Lemmas

open CategoryTheory PrTensor

open StatementNotions (HomotopyOneCategory)

open StatementNotions.HomotopyOneCategory (homMk homMk_eq_iff)

universe u

section operation

variable {B₁ B₂ B₃ : Type*} [Bicategory B₁] [Bicategory B₂] [Bicategory B₃] {a b : B₁} {a' b' : B₂}
  {x y : B₃}

/-- A relation between 1-morphisms `f`, `g` and `t` for which each pair `f`, `g` has a `t`, unique
up to isomorphism even if `f` and `g` are changed by isomorphisms, as an operation on isomorphism
classes. -/
noncomputable def classOperation (R : (a ⟶ b) → (a' ⟶ b') → (x ⟶ y) → Prop)
    (h : ∀ f g, ∃ t, R f g t)
    (h' : ∀ {f f' g g' t t'}, R f g t → R f' g' t' → (f ≅ f') → (g ≅ g') → Nonempty (t ≅ t'))
    (φ : (⟨a⟩ : HomotopyOneCategory B₁) ⟶ ⟨b⟩) (ψ : (⟨a'⟩ : HomotopyOneCategory B₂) ⟶ ⟨b'⟩) :
    (⟨x⟩ : HomotopyOneCategory B₃) ⟶ ⟨y⟩ :=
  @Quotient.map₂ _ _ (isIsomorphicSetoid _) (isIsomorphicSetoid _) _ (isIsomorphicSetoid _)
    (fun f g => Classical.choose (h f g))
    (fun f f' ⟨α⟩ g g' ⟨β⟩ => h' (Classical.choose_spec (h f g)) (Classical.choose_spec (h f' g'))
      α β) φ ψ

/-- The operation takes the classes of `f` and `g` to the class of `t` if `f`, `g` and `t` are
related. -/
theorem classOperation_homMk {R : (a ⟶ b) → (a' ⟶ b') → (x ⟶ y) → Prop} (h : ∀ f g, ∃ t, R f g t)
    (h' : ∀ {f f' g g' t t'}, R f g t → R f' g' t' → (f ≅ f') → (g ≅ g') → Nonempty (t ≅ t'))
    {f : a ⟶ b} {g : a' ⟶ b'} {t : x ⟶ y} (ht : R f g t) :
    classOperation R h h' (homMk f) (homMk g) = homMk t :=
  homMk_eq_iff.2 (h' (Classical.choose_spec (h f g)) ht (Iso.refl f) (Iso.refl g))

end operation

variable {k : Type u} [Field k]

section bimod

variable {A B C : TensCat k} {M M' M'' : BimodCatB A B} {N N' N'' : BimodCatB B C}
  {Q Q' Q'' : BimodCatB A C}

/-- Bimodule functors induced on composites by isomorphic pairs of functors are isomorphic. -/
theorem nonempty_iso_of_isInducedFunctor_of_iso_bimod {c : BimodCatB.Composite M N Q}
    {c' : BimodCatB.Composite M' N' Q'} {F F' : M ⟶ M'} {G G' : N ⟶ N'} {H H' : Q ⟶ Q'}
    (hH : BimodCatB.IsInducedFunctor c c' F G H) (hH' : BimodCatB.IsInducedFunctor c c' F' G' H')
    (α : F ≅ F') (β : G ≅ G') : Nonempty (H ≅ H') := by
  have := Q'.isLocallyPresentable
  have cH := PrTensorLemmas.isCocontinuousLinear_bimodCatHom H
  have cH' := PrTensorLemmas.isCocontinuousLinear_bimodCatHom H'
  obtain ⟨e, he⟩ := hH
  obtain ⟨e', he'⟩ := hH'
  have hb := c.isRelativeDeligneKellyProduct
  obtain ⟨γ, hγ⟩ := PrTensorLemmas.exists_hom_of_isInducedFunctorIso hb cH cH'
    Q.leftAction_bilinear.1 Q.rightAction_bilinear.1 Q'.leftAction_bilinear.1
    Q'.rightAction_bilinear.1 c'.bimoduleStructure.2 he he' α.hom β.hom
  obtain ⟨δ, hδ⟩ := PrTensorLemmas.exists_hom_of_isInducedFunctorIso hb cH' cH
    Q.leftAction_bilinear.1 Q.rightAction_bilinear.1 Q'.leftAction_bilinear.1
    Q'.rightAction_bilinear.1 c'.bimoduleStructure.2 he' he α.inv β.inv
  have hα : ∀ m, α.hom.1.app m ≫ α.inv.1.app m = 𝟙 _ := fun m =>
    congrArg (fun t : F ⟶ F => t.1.app m) α.hom_inv_id
  have hα' : ∀ m, α.inv.1.app m ≫ α.hom.1.app m = 𝟙 _ := fun m =>
    congrArg (fun t : F' ⟶ F' => t.1.app m) α.inv_hom_id
  have hβ : ∀ n, β.hom.1.app n ≫ β.inv.1.app n = 𝟙 _ := fun n =>
    congrArg (fun t : G ⟶ G => t.1.app n) β.hom_inv_id
  have hβ' : ∀ n, β.inv.1.app n ≫ β.hom.1.app n = 𝟙 _ := fun n =>
    congrArg (fun t : G' ⟶ G' => t.1.app n) β.inv_hom_id
  refine ⟨⟨γ, δ, Subtype.ext (hb.natTrans_ext cH cH _ _ fun m n => ?_),
    Subtype.ext (hb.natTrans_ext cH' cH' _ _ fun m n => ?_)⟩⟩
  · change γ.1.app _ ≫ δ.1.app _ = 𝟙 _
    rw [← cancel_mono (e m n).hom, Category.assoc, hδ, reassoc_of% hγ,
      NatTrans.naturality_assoc, ← Functor.map_comp, hβ, CategoryTheory.Functor.map_id,
      Category.comp_id, ← NatTrans.comp_app, ← Functor.map_comp, hα,
      CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id, Category.id_comp]
  · change δ.1.app _ ≫ γ.1.app _ = 𝟙 _
    rw [← cancel_mono (e' m n).hom, Category.assoc, hγ, reassoc_of% hδ,
      NatTrans.naturality_assoc, ← Functor.map_comp, hβ', CategoryTheory.Functor.map_id,
      Category.comp_id, ← NatTrans.comp_app, ← Functor.map_comp, hα',
      CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id, Category.id_comp]

/-- The class of bimodule functors that two classes of bimodule functors induce on composites. -/
noncomputable def bimodInduced (c : BimodCatB.Composite M N Q) (c' : BimodCatB.Composite M' N' Q')
    (φ : (⟨M⟩ : HomotopyOneCategory (BimodCatB A B)) ⟶ ⟨M'⟩)
    (ψ : (⟨N⟩ : HomotopyOneCategory (BimodCatB B C)) ⟶ ⟨N'⟩) :
    (⟨Q⟩ : HomotopyOneCategory (BimodCatB A C)) ⟶ ⟨Q'⟩ :=
  classOperation (BimodCatB.IsInducedFunctor c c')
    (PrTensorLemmas.exists_bimodCatHom_isInducedFunctor c c')
    nonempty_iso_of_isInducedFunctor_of_iso_bimod φ ψ

/-- If `H` is induced by `F` and `G`, then its class is induced by those of `F` and `G`. -/
theorem bimodInduced_homMk {c : BimodCatB.Composite M N Q} {c' : BimodCatB.Composite M' N' Q'}
    {F : M ⟶ M'} {G : N ⟶ N'} {H : Q ⟶ Q'} (h : BimodCatB.IsInducedFunctor c c' F G H) :
    bimodInduced c c' (homMk F) (homMk G) = homMk H :=
  classOperation_homMk _ _ h

/-- The identities induce the identity. -/
theorem bimodInduced_id (c : BimodCatB.Composite M N Q) :
    bimodInduced c c (𝟙 _) (𝟙 _) = 𝟙 _ :=
  bimodInduced_homMk (TensorCat.isInducedFunctor_id c.functor)

/-- Induced classes compose. -/
theorem bimodInduced_comp (c : BimodCatB.Composite M N Q) (c' : BimodCatB.Composite M' N' Q')
    (c'' : BimodCatB.Composite M'' N'' Q'')
    (φ : (⟨M⟩ : HomotopyOneCategory (BimodCatB A B)) ⟶ ⟨M'⟩)
    (ψ : (⟨N⟩ : HomotopyOneCategory (BimodCatB B C)) ⟶ ⟨N'⟩)
    (φ' : (⟨M'⟩ : HomotopyOneCategory (BimodCatB A B)) ⟶ ⟨M''⟩)
    (ψ' : (⟨N'⟩ : HomotopyOneCategory (BimodCatB B C)) ⟶ ⟨N''⟩) :
    bimodInduced c c'' (φ ≫ φ') (ψ ≫ ψ') = bimodInduced c c' φ ψ ≫ bimodInduced c' c'' φ' ψ' := by
  obtain ⟨F, rfl⟩ := Quotient.exists_rep φ
  obtain ⟨G, rfl⟩ := Quotient.exists_rep ψ
  obtain ⟨F', rfl⟩ := Quotient.exists_rep φ'
  obtain ⟨G', rfl⟩ := Quotient.exists_rep ψ'
  obtain ⟨H, h⟩ := PrTensorLemmas.exists_bimodCatHom_isInducedFunctor c c' F G
  obtain ⟨H', h'⟩ := PrTensorLemmas.exists_bimodCatHom_isInducedFunctor c' c'' F' G'
  exact (bimodInduced_homMk (BraidedDualizability.isInducedFunctor_comp_bimod h h')).trans
    (congrArg₂ (· ≫ ·) (bimodInduced_homMk h) (bimodInduced_homMk h')).symm

/-- The classes that the identities induce between two composites are inverse to each other. -/
theorem bimodInduced_id_comp {Q' : BimodCatB A C} (c : BimodCatB.Composite M N Q)
    (c' : BimodCatB.Composite M N Q') :
    bimodInduced c c' (𝟙 _) (𝟙 _) ≫ bimodInduced c' c (𝟙 _) (𝟙 _) = 𝟙 _ := by
  rw [← bimodInduced_comp, Category.comp_id, Category.comp_id, bimodInduced_id]

end bimod

section centered

variable {A B : BrTensCat k} {C D E : CentralAlg A B} {M M' M'' : CenteredBimod C D}
  {N N' N'' : CenteredBimod D E} {Q Q' Q'' : CenteredBimod C E}

/-- The class of centered bimodule functors that two such classes induce on composites. -/
noncomputable def centeredInduced (c : CenteredBimod.Composite M N Q)
    (c' : CenteredBimod.Composite M' N' Q')
    (φ : (⟨M⟩ : HomotopyOneCategory (CenteredBimod C D)) ⟶ ⟨M'⟩)
    (ψ : (⟨N⟩ : HomotopyOneCategory (CenteredBimod D E)) ⟶ ⟨N'⟩) :
    (⟨Q⟩ : HomotopyOneCategory (CenteredBimod C E)) ⟶ ⟨Q'⟩ :=
  classOperation (CenteredBimod.IsInducedFunctor c c')
    (PrTensorLemmas.exists_isInducedFunctor c c')
    BraidedDualizability.nonempty_iso_of_isInducedFunctor_of_iso φ ψ

/-- If `H` is induced by `F` and `G`, then its class is induced by those of `F` and `G`. -/
theorem centeredInduced_homMk {c : CenteredBimod.Composite M N Q}
    {c' : CenteredBimod.Composite M' N' Q'} {F : M ⟶ M'} {G : N ⟶ N'} {H : Q ⟶ Q'}
    (h : CenteredBimod.IsInducedFunctor c c' F G H) :
    centeredInduced c c' (homMk F) (homMk G) = homMk H :=
  classOperation_homMk _ _ h

/-- The class of the underlying bimodule functors of a class of centered bimodule functors. -/
def toBimodClass (φ : (⟨M⟩ : HomotopyOneCategory (CenteredBimod C D)) ⟶ ⟨M'⟩) :
    (⟨M.toBimodCatB⟩ : HomotopyOneCategory (BimodCatB C.toTensCat D.toTensCat)) ⟶
      ⟨M'.toBimodCatB⟩ :=
  @Quotient.map _ _ (isIsomorphicSetoid _) (isIsomorphicSetoid _) (fun f : M ⟶ M' => f.toHom)
    (fun _ _ ⟨η⟩ => ⟨⟨η.hom, η.inv, η.hom_inv_id, η.inv_hom_id⟩⟩) φ

/-- Centered bimodule functors are isomorphic if their underlying bimodule functors are. -/
theorem toBimodClass_injective : Function.Injective (toBimodClass (M := M) (M' := M')) := by
  intro φ ψ h
  obtain ⟨f, rfl⟩ := Quotient.exists_rep φ
  obtain ⟨g, rfl⟩ := Quotient.exists_rep ψ
  exact homMk_eq_iff.2 ((homMk_eq_iff.1 h).map fun η =>
    ⟨η.hom, η.inv, η.hom_inv_id, η.inv_hom_id⟩)

/-- The underlying class of a composite is the composite. -/
theorem toBimodClass_comp (φ : (⟨M⟩ : HomotopyOneCategory (CenteredBimod C D)) ⟶ ⟨M'⟩)
    (ψ : (⟨M'⟩ : HomotopyOneCategory (CenteredBimod C D)) ⟶ ⟨M''⟩) :
    toBimodClass (φ ≫ ψ) = toBimodClass φ ≫ toBimodClass ψ := by
  obtain ⟨f, rfl⟩ := Quotient.exists_rep φ
  obtain ⟨g, rfl⟩ := Quotient.exists_rep ψ
  rfl

/-- The underlying class of an induced class is the induced class. -/
theorem toBimodClass_centeredInduced (c : CenteredBimod.Composite M N Q)
    (c' : CenteredBimod.Composite M' N' Q')
    (φ : (⟨M⟩ : HomotopyOneCategory (CenteredBimod C D)) ⟶ ⟨M'⟩)
    (ψ : (⟨N⟩ : HomotopyOneCategory (CenteredBimod D E)) ⟶ ⟨N'⟩) :
    toBimodClass (centeredInduced c c' φ ψ) =
      bimodInduced c.toComposite c'.toComposite (toBimodClass φ) (toBimodClass ψ) := by
  obtain ⟨F, rfl⟩ := Quotient.exists_rep φ
  obtain ⟨G, rfl⟩ := Quotient.exists_rep ψ
  obtain ⟨H, h⟩ := PrTensorLemmas.exists_isInducedFunctor c c' F G
  exact (congrArg toBimodClass (centeredInduced_homMk h)).trans
    (bimodInduced_homMk (c := c.toComposite) (c' := c'.toComposite) h).symm

/-- The identities induce the identity. -/
theorem centeredInduced_id (c : CenteredBimod.Composite M N Q) :
    centeredInduced c c (𝟙 _) (𝟙 _) = 𝟙 _ :=
  toBimodClass_injective ((toBimodClass_centeredInduced c c (𝟙 _) (𝟙 _)).trans (bimodInduced_id _))

/-- Induced classes compose. -/
theorem centeredInduced_comp (c : CenteredBimod.Composite M N Q)
    (c' : CenteredBimod.Composite M' N' Q') (c'' : CenteredBimod.Composite M'' N'' Q'')
    (φ : (⟨M⟩ : HomotopyOneCategory (CenteredBimod C D)) ⟶ ⟨M'⟩)
    (ψ : (⟨N⟩ : HomotopyOneCategory (CenteredBimod D E)) ⟶ ⟨N'⟩)
    (φ' : (⟨M'⟩ : HomotopyOneCategory (CenteredBimod C D)) ⟶ ⟨M''⟩)
    (ψ' : (⟨N'⟩ : HomotopyOneCategory (CenteredBimod D E)) ⟶ ⟨N''⟩) :
    centeredInduced c c'' (φ ≫ φ') (ψ ≫ ψ') =
      centeredInduced c c' φ ψ ≫ centeredInduced c' c'' φ' ψ' :=
  toBimodClass_injective (by
    simp only [toBimodClass_comp, toBimodClass_centeredInduced]
    exact bimodInduced_comp _ _ _ _ _ _ _)

end centered

end Published5Lemmas
