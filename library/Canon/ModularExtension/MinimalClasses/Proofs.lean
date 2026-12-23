import Canon.Lemmas.ModularExtension.ChargedTruncation.CentreTruncation
import Canon.Lemmas.ModularExtension.ChargedTruncation.Coherence
import Canon.Lemmas.ModularExtension.ChargedTruncation.Extension
import Canon.Lemmas.ModularExtension.ChargedTruncation.Nonvanishing
import Canon.Lemmas.ModularExtension.ChargedTruncation.SelfDual
import Canon.Lemmas.ModularExtension.Minimal.Classes
import Canon.Lemmas.ModularExtension.Minimal.DiagonalAlgebra
import Canon.Lemmas.ModularExtension.Minimal.DimensionFour
import Canon.Lemmas.ModularExtension.Minimal.SlightlyDegenerateDimension
import Canon.Lemmas.ModularExtension.Minimal.Torsor
import Canon.Lemmas.ModularExtension.Relative.Diagonal
import Canon.Lemmas.ModularExtension.Relative.Torsor
import Canon.ModularExtension.MinimalClasses.Proofs.SixteenKinds
import Canon.ModularExtension.MinimalClasses.Statements

/-!
# Minimal non-degenerate extensions: proofs

Every slightly degenerate braided fusion category over `ℂ` has a minimal non-degenerate
extension.  The classes of minimal non-degenerate extensions of `sVec` form the cyclic group of
order sixteen, and those of a slightly degenerate category form a torsor for it.
-/

universe v u w

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory FurtherTheorems Published3
  StandardForms.GaloisSignature StandardForms.SixteenFold

/-- **Existence of minimal non-degenerate extensions** (Johnson-Freyd–Reutter, main theorem).

Route: the paper identifies the centre of the fusion 2-category suspending `C` with that of the one
suspending `sVec`, by a count of components, an S-matrix and an invariant of the Klein bottle. In
its introduction it sketches another proof, in which the extension is `C` and a charged component,
by the theorem of Davydov and Nikshych on extensions by `ℤ/2` and the same results. Departure: none
of them is used, but the extension has the shape of the second proof. The Drinfeld centre of `C` has
a self-dual simple object with double braiding `-1` with the transparent fermion; its component over
the image `D` of `C`, written `X`, gives a category `D ⊕ X` in which two objects of `X` multiply to
the part in `D` of their product. The associator and the braiding are those of the centre, rescaled
on three and on two objects of `X` by numbers `λ`, `μ`: the projectors on three objects of `X`
satisfy the relations `p₁₂ p₂₃ p₁₂ = τ p₁₂` and their braided forms with a number `k`, so the
pentagon and the hexagons hold for `λ² τ = 1` and `μ² = λ k`. These steps are
`HigherFusion.exists_selfDual_charged`, `HigherFusion.exists_isCharged_drinfeldCenter`, the
coherence `HigherFusion.Truncation.IsCharged.exists_isCoherent` of charged data, and
`HigherFusion.exists_extension_of_isCharged`. -/
theorem exists_minimal_nondegenerate_extension_of_isSlightlyDegenerate_proved {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] [IsFusion ℂ C] (hC : IsSlightlyDegenerate ℂ C) :
    ∃ (M : Type u) (_ : Category.{v} M) (_ : Preadditive M) (_ : Linear ℂ M)
      (_ : MonoidalCategory M) (_ : BraidedCategory M) (_ : RightRigidCategory M)
      (_ : IsFusion ℂ M) (ι : C ⥤ M) (_ : ι.Braided),
      HasTrivialMugerCenter M ∧ IsTensorFunctor ℂ ι ∧ ι.Full ∧
        IsMinimalExtension ι ∧ IsFusionSubcategory ℂ ι.essImage ∧
        centralizer ι.essImage = (mugerCenter C).map ι ∧
        IsBraidedEquivalent ℂ (centralizer ι.essImage).FullSubcategory (SuperVec ℂ).1 ∧
        globalDim ℂ M = 2 * globalDim ℂ C := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have : IsFusion ℂ (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ
  obtain ⟨r⟩ := IsMultitensor.rigid (k := ℂ) (C := DrinfeldCenter C)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := DrinfeldCenter C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := DrinfeldCenter C)
  let F := DrinfeldCenter.ofBraided C
  have : F.Full := DrinfeldCenter.full_ofBraided
  have : F.Faithful := DrinfeldCenter.faithful_ofBraided
  have : F.Additive := DrinfeldCenter.additive_ofBraided
  have : F.Linear ℂ := DrinfeldCenter.linear_ofBraided ℂ
  obtain ⟨f, w, hf, hfs, hβ, hff, hcl, hws, hm, hd⟩ := HigherFusion.exists_selfDual_charged hC
  obtain ⟨T, hT, hD⟩ := HigherFusion.exists_isCharged_drinfeldCenter hf hβ hff hcl hm hd
  obtain ⟨τ, k, hτ, hk, hcoh⟩ := hT.exists_isCoherent hT.exists_p₁₂_p₂₃_p₁₂_ne_zero
  exact HigherFusion.exists_extension_of_isCharged F hC hff hcl hT hD hcoh hτ hk

/-- **The minimal non-degenerate extensions of `sVec` form the cyclic group of order sixteen**
(Lan–Kong–Wen, Theorems 4.25 and 4.26, in the case without unitarity).

Route: the dimension criterion is `dim D * dim D' = dim M` on a normalised frame
(`TensorCat.centralizer_essImage_eq_iff_globalDim_eq_four`).  The algebra is unique by
`TensorCat.nonempty_mon_iso_of_isCondensable`
(`TensorCat.Sixteen.exists_isCondensable_and_nonempty_mon_iso_diagonal`), and relative products
are local modules over it (`TensorCat.MinimalExtension.exists_isRelativeProductOverSVec`,
`TensorCat.IsDiagonalCondensation.isMinimalExtension`).  Departure from the source, which maps the
classes injectively to the Witt group and quotes the image: here they are separated by the braiding
invariant of an odd simple object, which is multiplicative, and the standard categories with a given
invariant give all sixteenth roots of unity
(`TensorCat.IsMinimalExtension.hasType`, `TensorCat.IsDiagonalCondensation.isInvariant_mul`,
`TensorCat.MinimalExtension.exists_commGroup_minimalMext_sVec`).

The list of the sixteen classes, which the source quotes, is read off this invariant: it is
`ε ζ⁻¹` on `I_ζ` and `κ` on `C(G_κ, q_κ)` (`TensorCat.MinimalExtension.mk_eq_kindEquiv_inl_iff`,
`TensorCat.MinimalExtension.mk_eq_kindEquiv_inr_iff`).  That different classes are not Witt
equivalent, also quoted there, is `TensorCat.MinimalExtension.not_isWittEquivalent_of_mk_ne`,
and that unitary extensions have the same classes is
`TensorCat.MinimalExtension.exists_equiv_mext_minimalMext`. -/
theorem minimalMext_sVec_addCyclic_sixteen_proved :
    (∀ (M : Type 1) [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
        [BraidedCategory M] [RightRigidCategory M] [IsFusion ℂ M] (ι : SVec.1 ⥤ M) [ι.Braided],
      HasTrivialMugerCenter M → ι.Additive → ι.Linear ℂ → ι.Full → ι.Faithful →
        (IsMinimalExtension ι ↔ centralizer ι.essImage = ι.essImage) ∧
        (IsMinimalExtension ι ↔ globalDim ℂ M = 4)) ∧
    (∀ (E₁ E₂ : MinimalExtension SVec.1) (P : Type 1) [Category.{0} P] [Preadditive P]
        [Linear ℂ P] [MonoidalCategory P] [BraidedCategory P] [MonoidalPreadditive P]
        [MonoidalLinear ℂ P] (T : E₁.carrier × E₂.carrier ⥤ P) [T.Monoidal],
      IsDeligneProduct ℂ T → IsProdBraided T →
      ∀ b : BinaryBicone (𝟙_ P) (T.obj (E₁.ι.obj SVec.fermion, E₂.ι.obj SVec.fermion)),
        b.IsBilimit →
          (∃ _ : MonObj b.pt, IsCondensable ℂ b.pt) ∧
          ∀ m₁ m₂ : MonObj b.pt,
            (letI := m₁; IsCondensable ℂ b.pt) → (letI := m₂; IsCondensable ℂ b.pt) →
              Nonempty ((letI := m₁; Mon.mk b.pt) ≅ (letI := m₂; Mon.mk b.pt))) ∧
    (∀ E₁ E₂ : MinimalExtension SVec.1, ∃ E₃ : MinimalExtension SVec.1,
      IsRelativeProductOverSVec E₁.ι E₂.ι E₃.ι) ∧
    (∀ (E₁ E₂ : MinimalExtension SVec.1) (Z : Type 1) [Category.{0} Z] [Preadditive Z]
        [Linear ℂ Z] [MonoidalCategory Z] [BraidedCategory Z] (j : SVec.1 ⥤ Z) [j.Braided],
      IsRelativeProductOverSVec E₁.ι E₂.ι j → IsMinimalExtension j) ∧
    Nat.card (MinimalMext SVec.1) = 16 ∧
    (∃ e : {ζ : ℂ // ζ ^ 8 = -1} ⊕ {κ : ℂ // κ ^ 8 = 1} ≃ MinimalMext SVec.1,
      (∀ (ζ : {ζ : ℂ // ζ ^ 8 = -1}) (E : MinimalExtension SVec.1),
        Quot.mk _ E = e (.inl ζ) ↔ IsIsingCategory E.carrier ζ) ∧
      ∀ (κ : {κ : ℂ // κ ^ 8 = 1}) (E : MinimalExtension SVec.1) [RightRigidCategory E.carrier],
        Quot.mk _ E = e (.inr κ) ↔
          ∃ θ : 𝟭 E.carrier ≅ 𝟭 E.carrier, IsPointedCategory κ θ (E.ι.obj SVec.fermion)) ∧
    (∀ E₁ E₂ : MinimalExtension SVec.1, (Quot.mk _ E₁ : MinimalMext SVec.1) ≠ Quot.mk _ E₂ →
      ¬ IsBraidedEquivalent ℂ E₁.carrier E₂.carrier ∧
        ¬ IsWittEquivalent ℂ E₁.carrier E₂.carrier) ∧
    (∃ u : Mext SVec.1 ≃ MinimalMext SVec.1,
      ∀ (U : ModularExtension SVec.1) (E : MinimalExtension SVec.1),
        u (Quot.mk _ U) = Quot.mk _ E ↔ IsEquivalentExtension U.ι E.ι) ∧
    ∃ _ : CommGroup (MinimalMext SVec.1),
      (∀ (x y : MinimalMext SVec.1) (E₁ E₂ E₃ : MinimalExtension SVec.1), Quot.mk _ E₁ = x →
        Quot.mk _ E₂ = y → IsRelativeProductOverSVec E₁.ι E₂.ι E₃.ι →
          x * y = Quot.mk _ E₃) ∧
      (∃ (_ : Preadditive (DrinfeldCenter SVec.1)) (_ : Linear ℂ (DrinfeldCenter SVec.1)),
        DrinfeldCenter.IsInherited ℂ SVec.1 ∧
          IsMinimalExtension (DrinfeldCenter.ofBraided SVec.1) ∧
          ∀ E : MinimalExtension SVec.1,
            IsEquivalentExtension (DrinfeldCenter.ofBraided SVec.1) E.ι →
              Quot.mk _ E = (1 : MinimalMext SVec.1)) ∧
      Nonempty (MinimalMext SVec.1 ≃* Multiplicative (ZMod 16)) := by
  refine ⟨fun M _ _ _ _ _ _ _ ι _ hM _ _ _ _ => ?_, fun E₁ E₂ P _ _ _ _ _ _ _ T _ hT hT' b hb =>
    Sixteen.exists_isCondensable_and_nonempty_mon_iso_diagonal E₁.isMinimalExtension
      E₂.isMinimalExtension hT hT' b hb,
    MinimalExtension.exists_isRelativeProductOverSVec, fun E₁ E₂ Z _ _ _ _ _ j _ h => ?_,
    MinimalExtension.card_minimalMext_sVec,
    ⟨MinimalExtension.kindEquiv, MinimalExtension.mk_eq_kindEquiv_inl_iff,
      MinimalExtension.mk_eq_kindEquiv_inr_iff⟩,
    fun _ _ => MinimalExtension.not_isWittEquivalent_of_mk_ne,
    MinimalExtension.exists_equiv_mext_minimalMext,
    MinimalExtension.exists_commGroup_minimalMext_sVec⟩
  · exact ⟨isMinimalExtension_sVec_iff_centralizer_essImage ι hM,
      (isMinimalExtension_sVec_iff_centralizer_essImage ι hM).trans
        (centralizer_essImage_eq_iff_globalDim_eq_four ι hM)⟩
  · exact (isRelativeProductOverSVec_iff_isDiagonalCondensation_fermion.1 h).isMinimalExtension
      E₁.isMinimalExtension E₂.isMinimalExtension

/-- **The minimal non-degenerate extensions of a slightly degenerate category form a torsor**
(Lan–Kong–Wen, Theorem 1.1, in the case without unitarity).

Route: a relative product of `M` and `N` is `Z` exactly when `M`, `N` and the reverse of `Z` are
centralizing subcategories of the Drinfeld centre of one fusion category, in which they agree on
`C` and on `E` (`TensorCat.IsCentralTriple`).  This is symmetric enough to give products
(`FurtherTheorems.exists_isRelativeProduct`), their commutativity
(`FurtherTheorems.IsRelativeProduct.symm`) and division (`FurtherTheorems.IsRelativeProduct.exists_right`,
`FurtherTheorems.IsRelativeProduct.isEquivalentExtension_right`): the missing category is always one of
local modules over a canonical algebra.  This is a departure: the source divides by the same
category, with a theorem on the local modules over the left and the right centre of a Frobenius
algebra.  The product is associative, since both ways to multiply three extensions condense the same
algebra in their Deligne product, in two stages
(`FurtherTheorems.RelativeProduct.isEquivalentExtension_assoc`).  The group is finite, as there are
finitely many braided fusion categories of a given dimension (`TensorCat.finite_minimalMext`). -/
theorem minimalMext_isTorsor_of_isSlightlyDegenerate_proved :
    (∀ (E : Type w) [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
        [SymmetricCategory E] [IsFusion ℂ E],
      ∃ _ : CommGroup (MinimalMext E), Finite (MinimalMext E) ∧
        (∀ E₁ E₂ : MinimalExtension E, ∃ E₃ : MinimalExtension E,
          IsRelativeProduct (𝟭 E) (𝟭 E) E₁.ι E₂.ι E₃.ι E₃.ι) ∧
        (∀ (x y : MinimalMext E) (E₁ E₂ E₃ : MinimalExtension E), Quot.mk _ E₁ = x →
          Quot.mk _ E₂ = y → IsRelativeProduct (𝟭 E) (𝟭 E) E₁.ι E₂.ι E₃.ι E₃.ι →
            x * y = Quot.mk _ E₃) ∧
        ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
          [BraidedCategory C] (η : E ⥤ C) [η.Braided], IsBraidedFusionOver ℂ η →
            Nonempty (MinimalExtension C) →
          (∀ (E₁ : MinimalExtension C) (E₂ : MinimalExtension E), ∃ E₃ : MinimalExtension C,
            IsRelativeProduct η (𝟭 E) E₁.ι E₂.ι E₃.ι (η ⋙ E₃.ι)) ∧
          (∀ (E₁ : MinimalExtension C) (E₂ : MinimalExtension E) (Z : Type u) [Category.{v} Z]
              [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z] [BraidedCategory Z] (j : C ⥤ Z)
              [j.Braided], IsRelativeProduct η (𝟭 E) E₁.ι E₂.ι j (η ⋙ j) →
            IsMinimalExtension j) ∧
          ∃ _ : MulAction (MinimalMext E) (MinimalMext C),
            (∀ (g : MinimalMext E) (x : MinimalMext C) (E₁ E₃ : MinimalExtension C)
                (E₂ : MinimalExtension E), Quot.mk _ E₁ = x → Quot.mk _ E₂ = g →
              IsRelativeProduct η (𝟭 E) E₁.ι E₂.ι E₃.ι (η ⋙ E₃.ι) → g • x = Quot.mk _ E₃) ∧
            ∀ x y : MinimalMext C, ∃! g : MinimalMext E, g • x = y) ∧
    ∀ (C : Type u) [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
      [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C], IsSlightlyDegenerate ℂ C →
      (∃ (η : SVec.1 ⥤ C) (_ : η.Braided), IsBraidedFusionOver ℂ η) ∧
      (∀ (M : Type u) [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
          [BraidedCategory M] [RightRigidCategory M] [IsFusion ℂ M] (ι : C ⥤ M) [ι.Braided],
        HasTrivialMugerCenter M → ι.Additive → ι.Linear ℂ → ι.Full → ι.Faithful →
          (IsMinimalExtension ι ↔ IsMinimalModularExtension ι) ∧
          (IsMinimalExtension ι ↔ centralizer ι.essImage = (mugerCenter C).map ι)) ∧
      ∀ (η : SVec.1 ⥤ C) [η.Braided], IsBraidedFusionOver ℂ η →
        ∀ (E₁ : MinimalExtension C) (E₂ : MinimalExtension SVec.1) (P : Type (max 1 u))
          [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P] [BraidedCategory P]
          [MonoidalPreadditive P] [MonoidalLinear ℂ P] (T : E₁.carrier × E₂.carrier ⥤ P)
          [T.Monoidal], IsDeligneProduct ℂ T → IsProdBraided T →
          ∀ b : BinaryBicone (𝟙_ P)
              (T.obj (E₁.ι.obj (η.obj SVec.fermion), E₂.ι.obj SVec.fermion)),
            b.IsBilimit → ∃ _ : MonObj b.pt,
              IsCondensable ℂ b.pt ∧ IsGluingAlgebra ((η ⋙ E₁.ι).prod E₂.ι ⋙ T) b.pt := by
  refine ⟨fun E _ _ _ _ _ _ => MinimalExtension.exists_commGroup_minimalMext E,
    fun C _ _ _ _ _ _ _ hC => ⟨?_, fun M _ _ _ _ _ _ _ ι _ hM _ _ _ _ =>
      isMinimalExtension_iff_of_isSlightlyDegenerate hC ι hM,
      fun η _ hη E₁ E₂ P _ _ _ _ _ _ _ T _ hT hT' b hb =>
        MinimalExtension.exists_isGluingAlgebra hη E₁ E₂ T hT hT' hb⟩⟩
  obtain ⟨η, _, h₁, h₂, h₃, h₄, hη⟩ := hC.exists_embedding_sVec
  exact ⟨η, inferInstance, inferInstance, inferInstance, h₁, h₂, h₃, h₄, hη.symm⟩

end TensorCat
