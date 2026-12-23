/-
Existence and uniqueness of the constraints of the composition of bimodule categories, as
isomorphisms in the homotopy categories.
-/
import Canon.Lemmas.BraidedDualizability.Associator
import Canon.Lemmas.BraidedDualizability.Associator.Centered
import Canon.Lemmas.BraidedDualizability.TwoCells.AssociatorNaturality
import Canon.Lemmas.Links5.BimoduleFunctorInverse
import Canon.Lemmas.PrTensor.BimoduleCompositeExistence
import Canon.Lemmas.PrTensor.InducedDiagram
import Canon.StatementNotions.HomotopyOneCategory

/-!
# Constraints of the composition of bimodule categories

The associativity and unit equivalences of the relative Deligne–Kelly tensor product of bimodule
categories exist and are unique up to isomorphism. So each of them is one isomorphism in the
category of bimodule categories and isomorphism classes of bimodule functors.

* `Published5Lemmas.existsUnique_iso`: an isomorphism in the homotopy category of a bicategory from
  a property of 1-morphisms that is satisfied by an equivalence and by no other class.
* `Published5Lemmas.existsUnique_bimodAssociator`, `Published5Lemmas.existsUnique_bimodComparison`:
  the associativity equivalence, and the comparison of two composites of the same pair.
* `Published5Lemmas.existsUnique_centeredAssociator`,
  `Published5Lemmas.existsUnique_centeredComparison`: the same for centered bimodule categories.
-/

namespace Published5Lemmas

open CategoryTheory Bicategory PrTensor

open StatementNotions (HomotopyOneCategory)

open StatementNotions.HomotopyOneCategory (homMk homMk_eq_iff)

universe u

/-- A property of 1-morphisms from `a` to `b` that an equivalence satisfies, and of which any two
instances are isomorphic, gives one isomorphism in the homotopy category. -/
theorem existsUnique_iso {B : Type*} [Bicategory B] {a b : B} (p : (a ⟶ b) → Prop)
    (h : ∃ f : a ⟶ b, p f ∧ ∃ g : b ⟶ a, Nonempty (f ≫ g ≅ 𝟙 a) ∧ Nonempty (g ≫ f ≅ 𝟙 b))
    (h' : ∀ f f' : a ⟶ b, p f → p f' → Nonempty (f ≅ f')) :
    ∃! i : (⟨a⟩ : HomotopyOneCategory B) ≅ ⟨b⟩, ∃ f : a ⟶ b, p f ∧ i.hom = homMk f := by
  obtain ⟨f, hf, g, hfg, hgf⟩ := h
  refine ⟨⟨homMk f, homMk g, homMk_eq_iff.2 hfg, homMk_eq_iff.2 hgf⟩, ⟨f, hf, rfl⟩, ?_⟩
  rintro i ⟨f', hf', hi⟩
  exact Iso.ext (hi.trans (homMk_eq_iff.2 (h' f' f hf' hf)))

variable {k : Type u} [Field k]

section bimod

variable {A B C D : TensCat k} {M : BimodCatB A B} {N : BimodCatB B C} {K : BimodCatB C D}
  {P : BimodCatB A C} {Q : BimodCatB B D} {X Y : BimodCatB A D} {R R' : BimodCatB A C}

/-- The associativity equivalence of the composition of bimodule categories. -/
theorem exists_isAssociator_isEquivalence (cP : BimodCatB.Composite M N P)
    (cX : BimodCatB.Composite P K X) (cQ : BimodCatB.Composite N K Q)
    (cY : BimodCatB.Composite M Q Y) :
    ∃ a : X ⟶ Y, TensorCat.IsAssociator cP.functor cX.functor cQ.functor cY.functor
        a.toBimoduleFunctor ∧ a.toBimoduleFunctor.toFunctor.IsEquivalence := by
  obtain ⟨a, hac, ha, hae⟩ := BraidedDualizability.Associator.exists_isAssociator_isEquivalence
    cP.isRelativeDeligneKellyProduct cX.isRelativeDeligneKellyProduct
    cQ.isRelativeDeligneKellyProduct cY.isRelativeDeligneKellyProduct
    cP.bimoduleStructure.2 cX.bimoduleStructure.2 cQ.bimoduleStructure.2 cY.bimoduleStructure.2
    P.leftAction_bilinear.1 P.rightAction_bilinear.1 Q.leftAction_bilinear.1
    X.leftAction_bilinear.1 X.rightAction_bilinear.1 Y.leftAction_bilinear.1
    Y.rightAction_bilinear.1
  exact ⟨⟨a, hac.2.2⟩, ha, hae⟩

/-- Two associativity equivalences for the same composites are isomorphic. -/
theorem nonempty_iso_of_isAssociator {cP : BimodCatB.Composite M N P}
    {cX : BimodCatB.Composite P K X} {cQ : BimodCatB.Composite N K Q}
    {cY : BimodCatB.Composite M Q Y} {a a' : X ⟶ Y}
    (ha : TensorCat.IsAssociator cP.functor cX.functor cQ.functor cY.functor a.toBimoduleFunctor)
    (ha' : TensorCat.IsAssociator cP.functor cX.functor cQ.functor cY.functor
      a'.toBimoduleFunctor) : Nonempty (a ≅ a') := by
  have := Y.isLocallyPresentable
  obtain ⟨e, he⟩ := ha.exists_isAssociatorIso
  obtain ⟨e', he'⟩ := ha'.exists_isAssociatorIso
  obtain ⟨η⟩ := BraidedDualizability.TwoCells.nonempty_iso_of_isAssociatorIso
    cP.isRelativeDeligneKellyProduct cX.isRelativeDeligneKellyProduct cX.bimoduleStructure.2
    P.leftAction_bilinear.1 P.rightAction_bilinear.1 X.leftAction_bilinear.1
    X.rightAction_bilinear.1 Y.leftAction_bilinear.1 Y.rightAction_bilinear.1
    (PrTensorLemmas.isCocontinuousLinear_bimodCatHom a)
    (PrTensorLemmas.isCocontinuousLinear_bimodCatHom a') he he'
  exact ⟨⟨η.hom, η.inv, η.hom_inv_id, η.inv_hom_id⟩⟩

/-- Two functors induced by the same pair on composites of bimodule categories are isomorphic. -/
theorem nonempty_iso_of_isInducedFunctor_bimod {M' : BimodCatB A B} {N' : BimodCatB B C}
    {c : BimodCatB.Composite M N R} {c' : BimodCatB.Composite M' N' R'} {f : M ⟶ M'} {g : N ⟶ N'}
    {h h' : R ⟶ R'} (hh : BimodCatB.IsInducedFunctor c c' f g h)
    (hh' : BimodCatB.IsInducedFunctor c c' f g h') : Nonempty (h ≅ h') := by
  have := R'.isLocallyPresentable
  obtain ⟨η⟩ := PrTensorLemmas.nonempty_bimoduleFunctor_iso_of_isInducedFunctor
    c.isRelativeDeligneKellyProduct (PrTensorLemmas.isCocontinuousLinear_bimodCatHom h)
    (PrTensorLemmas.isCocontinuousLinear_bimodCatHom h') R.leftAction_bilinear.1
    R.rightAction_bilinear.1 R'.leftAction_bilinear.1 R'.rightAction_bilinear.1 hh hh'
  exact ⟨⟨η.hom, η.inv, η.hom_inv_id, η.inv_hom_id⟩⟩

/-- The associativity equivalence of bimodule categories as an isomorphism in the homotopy
category. -/
theorem existsUnique_bimodAssociator (cP : BimodCatB.Composite M N P)
    (cX : BimodCatB.Composite P K X) (cQ : BimodCatB.Composite N K Q)
    (cY : BimodCatB.Composite M Q Y) :
    ∃! i : (⟨X⟩ : HomotopyOneCategory (BimodCatB A D)) ≅ ⟨Y⟩, ∃ a : X ⟶ Y,
      TensorCat.IsAssociator cP.functor cX.functor cQ.functor cY.functor a.toBimoduleFunctor ∧
        i.hom = homMk a := by
  obtain ⟨a, ha, hae⟩ := exists_isAssociator_isEquivalence cP cX cQ cY
  exact existsUnique_iso _ ⟨a, ha, exists_inverse_bimodCatB a hae⟩
    fun _ _ ha ha' => nonempty_iso_of_isAssociator ha ha'

/-- The comparison of two composites of the same pair of bimodule categories as an isomorphism in
the homotopy category. -/
theorem existsUnique_bimodComparison (c : BimodCatB.Composite M N R)
    (c' : BimodCatB.Composite M N R') :
    ∃! i : (⟨R⟩ : HomotopyOneCategory (BimodCatB A C)) ≅ ⟨R'⟩, ∃ f : R ⟶ R',
      BimodCatB.IsInducedFunctor c c' (𝟙 M) (𝟙 N) f ∧ i.hom = homMk f := by
  obtain ⟨f, hf, hfe⟩ := c.exists_hom_isEquivalence c'
  exact existsUnique_iso _ ⟨f, hf, exists_inverse_bimodCatB f hfe⟩
    fun _ _ hf hf' => nonempty_iso_of_isInducedFunctor_bimod hf hf'

end bimod

section centered

variable {A B : BrTensCat k} {C D E F : CentralAlg A B} {M : CenteredBimod C D}
  {N : CenteredBimod D E} {K : CenteredBimod E F} {P : CenteredBimod C E} {Q : CenteredBimod D F}
  {X Y : CenteredBimod C F} {R R' : CenteredBimod C E}

/-- Centered bimodule functors are isomorphic when their underlying bimodule functors are. -/
theorem nonempty_iso_of_toHom {f f' : X ⟶ Y} (h : Nonempty (f.toHom ≅ f'.toHom)) :
    Nonempty (f ≅ f') :=
  h.map fun η => ⟨η.hom, η.inv, η.hom_inv_id, η.inv_hom_id⟩

/-- The associativity equivalence of centered bimodule categories as an isomorphism in the homotopy
category. -/
theorem existsUnique_centeredAssociator (cP : CenteredBimod.Composite M N P)
    (cX : CenteredBimod.Composite P K X) (cQ : CenteredBimod.Composite N K Q)
    (cY : CenteredBimod.Composite M Q Y) :
    ∃! i : (⟨X⟩ : HomotopyOneCategory (CenteredBimod C F)) ≅ ⟨Y⟩, ∃ a : X ⟶ Y,
      TensorCat.IsAssociator cP.toComposite.functor cX.toComposite.functor
          cQ.toComposite.functor cY.toComposite.functor a.toHom.toBimoduleFunctor ∧
        i.hom = homMk a := by
  obtain ⟨a, ha, hae⟩ := exists_isAssociator_isEquivalence cP.toComposite cX.toComposite
    cQ.toComposite cY.toComposite
  exact existsUnique_iso _
    ⟨⟨a, BraidedDualizability.Associator.centering_comm_of_isAssociator cP cX cQ cY a ha⟩, ha,
      exists_inverse_centeredBimod _ hae⟩
    fun _ _ ha ha' => nonempty_iso_of_toHom (nonempty_iso_of_isAssociator ha ha')

/-- The comparison of two composites of the same pair of centered bimodule categories as an
isomorphism in the homotopy category. -/
theorem existsUnique_centeredComparison (c : CenteredBimod.Composite M N R)
    (c' : CenteredBimod.Composite M N R') :
    ∃! i : (⟨R⟩ : HomotopyOneCategory (CenteredBimod C E)) ≅ ⟨R'⟩, ∃ f : R ⟶ R',
      CenteredBimod.IsInducedFunctor c c' (𝟙 M) (𝟙 N) f ∧ i.hom = homMk f := by
  obtain ⟨f, hf, hfe⟩ := c.toComposite.exists_hom_isEquivalence c'.toComposite
  exact existsUnique_iso _
    ⟨⟨f, PrTensorLemmas.centering_comm_of_isInducedFunctor c c' (𝟙 M) (𝟙 N) f hf⟩, hf,
      exists_inverse_centeredBimod _ hfe⟩
    fun _ _ hf hf' => nonempty_iso_of_toHom (nonempty_iso_of_isInducedFunctor_bimod hf hf')

end centered

end Published5Lemmas
