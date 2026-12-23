import Canon.Lemmas.Checks.ModularExtensions
import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.FSymbol.Invertible
import Canon.Lemmas.ModularExtension.Basic
import Canon.Lemmas.ModularExtension.FermionTwist
import Canon.Lemmas.ModularExtension.Sixteen.CenterInvariant
import Canon.Lemmas.ModularExtension.Sixteen.Classification
import Canon.Lemmas.ModularExtension.Sixteen.InvariantTransport
import Canon.Lemmas.ModularExtension.ToricSqExtension
import Canon.Lemmas.ModularExtension.VecG
import Canon.Lemmas.TensorCat.CentralizerModular
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.SVec
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.Lemmas.TensorCat.VecG.TrivialTwist
import Canon.ModularExtension.EquivalentExtension
import Canon.ModularExtension.MinimalClasses
import Canon.TensorCat.Invertible

/-!
# Tests for super-modular categories and modular extensions

Examples: the pointed model of super vector spaces, with the ribbon structure for which the odd
line has twist `-1` and dimension `1`, is super-modular, but not with the identity, its other
ribbon structure, for which the odd line has twist `1` and dimension `-1`; so is its product with
the toric code, which is strictly larger than its Müger centre, with its ribbon structure but not
with the identity in its place, which is no ribbon structure there; the pointed models of the
toric code and of the three fermion category are modular extensions of super vector spaces, along
the diagonal embedding, of rank `4 = 2 · 2`; the two are not equivalent and have different classes
in `Mext`; the three fermion category with the embedding along the first factor is a different
extension, equivalent to the diagonal one by a rotation, with the same class in `Mext`; the square
of the toric code is a minimal extension of the product of super vector spaces and the toric code,
a slightly degenerate category with `8` classes of simple objects, and has `16 = 2 · 8`; a matrix
model of the Ising fusion rules is a modular extension of super vector spaces that is not pointed;
the Drinfeld centre of super vector spaces, with its canonical embedding, is a minimal extension;
the pointed modular category of the cyclic group of order `25` extends the trivially braided
category of the cyclic group of order `5` along `j ↦ 5 j` and along `j ↦ 10 j`, two extensions
with the same underlying braided category that are not equivalent and have different classes in
`Mext`.
Non-examples: the toric code, a modular category, and the `ℤ/2`-graded vector spaces with trivial
braiding, whose Müger centre is everything, are not super-modular, nor is the product of super
vector spaces and the representations of `ℤ/2`, which has a transparent fermion but a Müger centre
with four classes of simple objects; the inclusion of vector spaces into the toric code is a
braided full embedding in a unitary modular category that is not a minimal extension; forgetting
the grading of `ℤ/2`-graded vector spaces is a faithful braided functor that is not full, so not a
minimal extension either; the model of super vector spaces is not a minimal extension of itself,
its Müger centre being non-trivial, nor is the category of lines of a bicharacter, which is not a
fusion category, nor a modular category when complex numbers act on the smaller copy as their
conjugates.
Properties: the identity functor of a braided category is a minimal extension exactly when the
category is a non-degenerate braided fusion category, so a unitary modular category is a modular
extension of itself; into a unitary modular category, a minimal extension is a linear full
embedding for which the centralizer of the image of the Müger centre is the image; for a minimal
extension the transparent objects of the larger category lie in the image, and the centralizer of
the image is the image of the Müger centre, the other form of the centralizer condition; in a
modular category that form is equivalent to the one asked, by the double centralizer theorem; from
a category all of whose objects are transparent, such as super vector spaces, a functor is a
minimal extension exactly when it is a linear full embedding in a non-degenerate braided fusion
category whose image is its own centralizer; super vector spaces have exactly sixteen minimal
extensions up to equivalence, with or without a unitary structure, and each has the Ising fusion
rules, with three classes of simple objects, or four classes, those of the unit, the fermion, an
invertible object and its product with the fermion; composing a minimal extension with a braided
equivalence, on either side, gives a minimal extension; a minimal extension of a category with
non-trivial Müger centre is strictly larger than it, and one of a category with trivial Müger
centre is not; a modular category is a minimal extension of the centralizer of each symmetric
fusion subcategory; the dimension of a modular extension of a braided fusion category is that of
the category times that of its Müger centre; equivalence of modular extensions is an equivalence
relation, with the elements of `Mext` as its classes, and stays the same if the equivalences need
not be unitary; it gives braided equivalent underlying categories, holds when the embedding is
replaced by an isomorphic one or the extension is transported along a unitary braided equivalence,
and is preserved by precomposing the embeddings with a braided autoequivalence; two extensions
have the same class exactly when they are related by the generated equivalence relation, and the
number of classes of simple objects is an invariant of the class of an extension, and so is the
extension up to braided equivalence; forgetting the unitary structures embeds `Mext B` in the set
of classes of minimal non-degenerate extensions, onto all of them for super vector spaces; a
unitary modular category has a class of modular extensions, and the model of super vector spaces
has at least two; a super-modular category contains a transparent fermion, its Müger centre has
exactly two classes of simple objects and is not trivial, so no unitary modular category is
super-modular; its ribbon structure is the identity on the unit object, is the double braiding
followed by the tensor product of its components on a tensor product, and commutes with duals, and
it is never the identity; the transparent fermion has twist `-1` and dimension `1`, as for the
ribbon structure of a unitary structure.
-/

namespace TensorCat.ModularExtensionSanity

open CategoryTheory MonoidalCategory

universe v v₁ v₂ v₃ u u₁ u₂ u₃

section Minimal

variable {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M]
  [MonoidalCategory M] [BraidedCategory M]

/-- The identity functor of a non-degenerate braided fusion category is a minimal extension:
everything centralizes the Müger centre, which is trivial. -/
theorem isMinimalExtension_id [IsFusion ℂ B] (h : HasTrivialMugerCenter B) :
    IsMinimalExtension (𝟭 B) :=
  TensorCat.isMinimalExtension_id B h

/-- A braided category is a minimal extension of itself exactly when it is a non-degenerate
braided fusion category. -/
theorem isMinimalExtension_id_iff :
    IsMinimalExtension (𝟭 B) ↔ IsFusion ℂ B ∧ HasTrivialMugerCenter B :=
  ⟨fun h => ⟨h.isFusion, h.hasTrivialMugerCenter⟩,
    fun h => @TensorCat.isMinimalExtension_id B _ _ _ _ _ h.1 h.2⟩

/-- The linear structure in which a complex number acts as its conjugate. -/
abbrev conjLinear (B : Type u) [Category.{v} B] [Preadditive B] [Linear ℂ B] : Linear ℂ B where
  homModule X Y := Module.compHom (X ⟶ Y) (starRingEnd ℂ)
  smul_comp X Y Z r f g := Linear.smul_comp X Y Z (starRingEnd ℂ r) f g
  comp_smul X Y Z f r g := Linear.comp_smul X Y Z f (starRingEnd ℂ r) g

/-- A minimal extension is `ℂ`-linear.  A non-degenerate braided fusion category is a minimal
extension of itself, but not when complex numbers act on the smaller copy as their conjugates:
the identity functor is then a braided full embedding that is not linear. -/
theorem not_isMinimalExtension_conjLinear (h : IsMinimalExtension (𝟭 B)) :
    ¬ @IsMinimalExtension B _ _ (conjLinear B) _ _ B _ _ _ _ _ (𝟭 B) _ := fun h' => by
  have := h.isFusion
  have h1 := @Functor.Linear.map_smul ℂ _ B B _ _ _ _ (conjLinear B) _ (𝟭 B)
    (@IsMinimalExtension.linear B _ _ (conjLinear B) _ _ B _ _ _ _ _ (𝟭 B) _ h') _ _
    (𝟙 (𝟙_ B)) Complex.I
  have h2 : starRingEnd ℂ Complex.I = Complex.I :=
    (IsFusion.unit_end (k := ℂ) (C := B)).1 h1
  rw [Complex.conj_I, neg_eq_self] at h2
  exact Complex.I_ne_zero h2

/-- A braided functor is a minimal extension exactly when its target is a fusion category with
trivial Müger centre, it is a linear full embedding, and the centralizer of the image of the
Müger centre is the image. -/
theorem isMinimalExtension_iff (ι : B ⥤ M) [ι.Braided] :
    IsMinimalExtension ι ↔ IsFusion ℂ M ∧ HasTrivialMugerCenter M ∧ ι.Additive ∧ ι.Linear ℂ ∧
      ι.Full ∧ ι.Faithful ∧ centralizer ((mugerCenter B).map ι) = ι.essImage :=
  ⟨fun h => ⟨h.isFusion, h.hasTrivialMugerCenter, h.additive, h.linear, h.full, h.faithful,
      h.centralizer_map_mugerCenter⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩

/-- The notion of the source: into a unitary modular category `M`, a braided functor is a
minimal extension exactly when it is a linear full embedding and the centralizer of the image
of the Müger centre is the image. -/
theorem isMinimalExtension_iff_of_isUnitaryModular [IsFusion ℂ M] [DaggerCategory M]
    [IsUnitaryModular M] (ι : B ⥤ M) [ι.Braided] :
    IsMinimalExtension ι ↔ ι.Additive ∧ ι.Linear ℂ ∧ ι.Full ∧ ι.Faithful ∧
      centralizer ((mugerCenter B).map ι) = ι.essImage :=
  ⟨fun h => ⟨h.additive, h.linear, h.full, h.faithful, h.centralizer_map_mugerCenter⟩,
    fun h => ⟨inferInstance, IsUnitaryModular.hasTrivialMugerCenter, h.1, h.2.1, h.2.2.1,
      h.2.2.2.1, h.2.2.2.2⟩⟩

/-- A minimal extension into a unitary braided fusion category is one into a unitary modular
category: the non-degeneracy that is asked of `M` makes `M` modular. -/
theorem isMinimalExtension_iff_isUnitaryModular [IsFusion ℂ M] [DaggerCategory M]
    [IsUnitaryBraidedFusion M] (ι : B ⥤ M) [ι.Braided] :
    IsMinimalExtension ι ↔ IsUnitaryModular M ∧ ι.Additive ∧ ι.Linear ℂ ∧ ι.Full ∧ ι.Faithful ∧
      centralizer ((mugerCenter B).map ι) = ι.essImage :=
  ⟨fun h => ⟨⟨h.hasTrivialMugerCenter⟩, h.additive, h.linear, h.full, h.faithful,
    h.centralizer_map_mugerCenter⟩,
    fun ⟨_, h⟩ => (isMinimalExtension_iff_of_isUnitaryModular ι).2 h⟩

/-- For a minimal extension, every transparent object of the larger category is isomorphic to
the image of an object. -/
theorem mugerCenter_le_essImage (ι : B ⥤ M) [ι.Braided] (h : IsMinimalExtension ι) :
    mugerCenter M ≤ ι.essImage :=
  h.mugerCenter_le_essImage

/-- Precomposing a minimal extension with a braided equivalence gives a minimal extension:
the braided autoequivalences of `B` act on its minimal extensions. -/
theorem isMinimalExtension_equivalence_comp {B' : Type u₃} [Category.{v₃} B'] [Preadditive B']
    [Linear ℂ B'] [MonoidalCategory B'] [BraidedCategory B'] (φ : B' ⥤ B) [φ.Braided]
    [φ.IsEquivalence] [φ.Additive] [φ.Linear ℂ] (ι : B ⥤ M) [ι.Braided]
    (h : IsMinimalExtension ι) : IsMinimalExtension (φ ⋙ ι) :=
  h.equivalence_comp φ (IsTensorFunctor.of_isEquivalence φ)

/-- A minimal extension followed by a braided equivalence is a minimal extension. -/
theorem isMinimalExtension_comp_equivalence {M' : Type u₃} [Category.{v₃} M'] [Preadditive M']
    [Linear ℂ M'] [MonoidalCategory M'] [BraidedCategory M'] (ι : B ⥤ M) [ι.Braided]
    (h : IsMinimalExtension ι) (F : M ⥤ M') [F.Braided] [F.IsEquivalence] [F.Additive]
    [F.Linear ℂ] : IsMinimalExtension (ι ⋙ F) :=
  h.comp_equivalence F

/-- A minimal extension of a braided category is an equivalence exactly when the Müger centre
of the category is trivial: otherwise the extension is strictly larger. -/
theorem essSurj_iff_of_isMinimalExtension (ι : B ⥤ M) [ι.Braided] (h : IsMinimalExtension ι) :
    ι.EssSurj ↔ HasTrivialMugerCenter B :=
  ⟨fun hι => by_contra fun hB => h.not_essSurj hB hι, h.essSurj⟩

/-- The other form of the centralizer condition follows from the one asked: for a minimal
extension `ι : B ⥤ M`, the objects of `M` that centralize the image of `B` are those of the
image of the Müger centre of `B`.  For a slightly degenerate `B`, whose Müger centre is a
copy of super vector spaces, the centralizer of `B` in `M` is the image of that copy. -/
theorem centralizer_essImage_of_isMinimalExtension (ι : B ⥤ M) [ι.Braided]
    (h : IsMinimalExtension ι) : centralizer ι.essImage = (mugerCenter B).map ι := by
  have := h.faithful
  ext Y
  constructor
  · intro hY
    have hY' : centralizer ((mugerCenter B).map ι) Y := fun Z hZ => by
      obtain ⟨X, -, ⟨e⟩⟩ := hZ
      exact hY Z ⟨X, ⟨e⟩⟩
    rw [h.centralizer_map_mugerCenter] at hY'
    obtain ⟨X, ⟨e⟩⟩ := hY'
    refine ⟨X, ?_, ⟨e⟩⟩
    rw [mugerCenter_iff]
    intro W
    exact Centralize.of_map ι ((hY (ι.obj W) (ι.obj_mem_essImage W)).of_iso_left e.symm)
  · rintro ⟨X, hX, ⟨e⟩⟩ Z ⟨W, ⟨i⟩⟩
    exact ((Centralize.map ι ((mugerCenter_iff B).1 hX W)).of_iso_left e).of_iso_right i

/-- The two forms of the centralizer condition agree in a modular category.  Let `M` be
modular for a ribbon structure `θ`, and let `ι` be a linear braided full embedding in `M` of
a rigid braided category `B` with direct sums and split idempotents.  Then `ι` is a minimal
extension exactly when the centralizer in `M` of the image of `B` is the image of the Müger
centre of `B`: the converse is the double centralizer theorem in `M`. -/
theorem isMinimalExtension_iff_centralizer_essImage [RightRigidCategory B]
    [RightRigidCategory M] [IsIdempotentComplete B] [Limits.HasBinaryBiproducts B]
    (θ : 𝟭 M ≅ 𝟭 M) (hM : IsModular ℂ θ) (ι : B ⥤ M) [ι.Braided] [ι.Additive] [ι.Linear ℂ]
    [ι.Full] [ι.Faithful] :
    IsMinimalExtension ι ↔ centralizer ι.essImage = (mugerCenter B).map ι := by
  refine ⟨centralizer_essImage_of_isMinimalExtension ι, fun h => ?_⟩
  have hF : IsFusion ℂ M := hM.1.1
  have hsplit : ∀ X : M, Simple X → Function.Bijective (algebraMap ℂ (End X)) := fun X _ =>
    IsLocallyFinite.bijective_algebraMap_end ℂ X
  have hthick : IsThickMonoidal ι.essImage := isThickMonoidal_essImage ι
  refine ⟨hF, ((isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter ℂ θ hM.1
    hsplit).1 hM).2, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [← h]
  exact centralizer_centralizer_eq_of_isModular ℂ θ hM hsplit ι.essImage
    fun W hW => essImage_rightDual ι hW

/-- When every object of `B` is transparent the two forms of the centralizer condition are
one condition: a braided functor from `B` is a minimal extension exactly when its target is a
fusion category with trivial Müger centre, it is a linear full embedding, and its image is its
own centralizer. -/
theorem isMinimalExtension_iff_of_mugerCenter_eq_top (ι : B ⥤ M) [ι.Braided]
    (hB : mugerCenter B = ⊤) :
    IsMinimalExtension ι ↔ IsFusion ℂ M ∧ HasTrivialMugerCenter M ∧ ι.Additive ∧ ι.Linear ℂ ∧
      ι.Full ∧ ι.Faithful ∧ centralizer ι.essImage = ι.essImage := by
  have hmap : (mugerCenter B).map ι = ι.essImage := by
    ext Y
    exact ⟨fun ⟨X, _, e⟩ => ⟨X, e⟩, fun ⟨X, e⟩ => ⟨X, hB ▸ trivial, e⟩⟩
  constructor
  · intro h
    exact ⟨h.isFusion, h.hasTrivialMugerCenter, h.additive, h.linear, h.full, h.faithful,
      hmap ▸ h.centralizer_map_mugerCenter⟩
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      hmap.symm ▸ h.2.2.2.2.2.2⟩

end Minimal

section SuperVectorSpaces

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]

/-- A braided functor from super vector spaces is a minimal extension exactly when its
target is a fusion category with trivial Müger centre, it is a linear full embedding, and its
image is its own centralizer. -/
theorem isMinimalExtension_sVec_iff (ι : SVec.1 ⥤ M) [ι.Braided] :
    IsMinimalExtension ι ↔ IsFusion ℂ M ∧ HasTrivialMugerCenter M ∧ ι.Additive ∧ ι.Linear ℂ ∧
      ι.Full ∧ ι.Faithful ∧ centralizer ι.essImage = ι.essImage :=
  isMinimalExtension_iff_of_mugerCenter_eq_top ι SVec.mugerCenter_eq_top

/-- The canonical embedding of super vector spaces in their Drinfeld centre, which sends an
object to itself with the braiding as its half-braiding, is a minimal extension: the centre
is a non-degenerate braided fusion category, and its objects that centralize the image are
those whose half-braiding is the braiding. -/
theorem isMinimalExtension_ofBraided_sVec :
    IsMinimalExtension (DrinfeldCenter.ofBraided SVec.1) :=
  Sixteen.isMinimalExtension_ofBraided_sVec

/-- The simple objects of a minimal extension `M` of super vector spaces, with `ψ` the image
of the fermion.  Either `M` has exactly three classes of simple objects, those of `𝟙`, `ψ`
and an object `σ` with `ψ ⊗ σ ≅ σ` and `σ ⊗ σ ≅ 𝟙 ⊕ ψ`, the Ising fusion rules; or it has
exactly four, those of `𝟙`, `ψ`, an invertible object `a` and `ψ ⊗ a`. -/
theorem exists_ising_or_pointed_of_isMinimalExtension (ι : SVec.1 ⥤ M) [ι.Braided]
    (hι : IsMinimalExtension ι) :
    (∃ σ : M, Simple σ ∧ IsEmpty (σ ≅ 𝟙_ M) ∧ IsEmpty (σ ≅ ι.obj SVec.fermion) ∧
        (∀ Y : M, Simple Y →
          Nonempty (Y ≅ 𝟙_ M) ∨ Nonempty (Y ≅ ι.obj SVec.fermion) ∨ Nonempty (Y ≅ σ)) ∧
        Nonempty (ι.obj SVec.fermion ⊗ σ ≅ σ) ∧
        ∃ b : Limits.BinaryBicone (𝟙_ M) (ι.obj SVec.fermion),
          Nonempty b.IsBilimit ∧ Nonempty (σ ⊗ σ ≅ b.pt)) ∨
      (∃ a : M, Simple a ∧ IsEmpty (a ≅ 𝟙_ M) ∧ IsEmpty (a ≅ ι.obj SVec.fermion) ∧
        IsEmpty (ι.obj SVec.fermion ⊗ a ≅ a) ∧
        (∀ Y : M, Simple Y →
          Nonempty (Y ≅ 𝟙_ M) ∨ Nonempty (Y ≅ ι.obj SVec.fermion) ∨ Nonempty (Y ≅ a) ∨
            Nonempty (Y ≅ ι.obj SVec.fermion ⊗ a)) ∧
        IsInvertible a) := by
  rcases hι.exists_ising_or_pointed with
    ⟨σ, hσ, -, h1, hψ, hall, hψσ, hb⟩ | ⟨a, ha, -, h1, hψ, hψa, hall, hinv⟩
  · exact Or.inl ⟨σ, hσ, h1, hψ, hall, hψσ, hb⟩
  · exact Or.inr ⟨a, ha, h1, hψ, hψa, hall, hinv⟩

/-- Super vector spaces have exactly sixteen minimal extensions: there are sixteen modular
extensions of `sVec`, no two of them equivalent as extensions, and every minimal extension of
`sVec`, with or without a unitary structure, is equivalent to exactly one of the sixteen. -/
theorem exists_sixteen_isMinimalExtension :
    ∃ E : Fin 16 → ModularExtension SVec.1,
      (∀ i j, IsEquivalentExtension (E i).ι (E j).ι → i = j) ∧
      ∀ (M : Type 1) [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
        [BraidedCategory M] (ι : SVec.1 ⥤ M) [ι.Braided], IsMinimalExtension ι →
        ∃! i, IsEquivalentExtension (E i).ι ι := by
  have hcard : Nat.card {ξ : ℂ // ξ ^ 16 = 1} = 16 := by
    have e : rootsOfUnity 16 ℂ ≃ {ξ : ℂ // ξ ^ 16 = 1} :=
      (rootsOfUnityEquivNthRoots ℂ 16).trans
        (Equiv.subtypeEquivRight fun x => by rw [Polynomial.mem_nthRoots (by norm_num)])
    rw [← Nat.card_congr e, Complex.card_rootsOfUnity]
  have : Finite {ξ : ℂ // ξ ^ 16 = 1} :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  obtain ⟨e⟩ : Nonempty (Fin 16 ≃ {ξ : ℂ // ξ ^ 16 = 1}) :=
    ⟨(Finite.equivFinOfCardEq hcard).symm⟩
  have key : ∀ (i : Fin 16) (M : Type 1) [Category.{0} M] [Preadditive M] [Linear ℂ M]
      [MonoidalCategory M] [BraidedCategory M] (ι : SVec.1 ⥤ M) [ι.Braided],
      IsEquivalentExtension (Sixteen.std (e i)).ι ι → Sixteen.IsInvariant ι (e i).1 :=
    fun i M _ _ _ _ _ ι _ h =>
      (Sixteen.hasType_std (e i)).isInvariant.of_isEquivalentExtension h
  refine ⟨fun i => Sixteen.std (e i), fun i j h => ?_, fun M _ _ _ _ _ ι _ hι => ?_⟩
  · exact e.injective (Subtype.ext ((Sixteen.std (e j)).isMinimalExtension.isInvariant_unique
      (key i _ _ h) (Sixteen.hasType_std (e j)).isInvariant))
  · obtain ⟨ξ, hξ⟩ := hι.exists_isInvariant
    obtain ⟨i, hi⟩ := e.surjective ⟨ξ, hι.pow_sixteen_of_isInvariant hξ⟩
    have hi' : Sixteen.IsInvariant ι (e i).1 := by rw [hi]; exact hξ
    exact ⟨i, hι.isEquivalentExtension_std (e i) hi', fun j hj =>
      e.injective (Subtype.ext (hι.isInvariant_unique (key j _ _ hj) hi'))⟩

/-- Not every minimal extension of super vector spaces is pointed: the modular extension by
the matrix model of the Ising fusion rules with parameter `exp (π i / 8)` has a simple object
`σ` with two channels in `σ ⊗ σ`, the unit and the fermion, and such an object is not
invertible. -/
theorem exists_modularExtension_sVec_not_isPointed :
    ∃ E : ModularExtension SVec.1, IsMinimalExtension E.ι ∧ ¬ IsPointed E.carrier := by
  have h8 : Complex.exp (Real.pi * Complex.I / 8) ^ 8 = -1 := by
    rw [← Complex.exp_nat_mul]
    have h : ((8 : ℕ) : ℂ) * (Real.pi * Complex.I / 8) = Real.pi * Complex.I := by
      push_cast
      ring
    rw [h, Complex.exp_pi_mul_I]
  have h16 : Complex.exp (Real.pi * Complex.I / 8) ^ 16 = 1 := by
    have h : Complex.exp (Real.pi * Complex.I / 8) ^ 16 =
        (Complex.exp (Real.pi * Complex.I / 8) ^ 8) ^ 2 := by ring
    rw [h, h8]
    norm_num
  refine ⟨Sixteen.std ⟨_, h16⟩, (Sixteen.std _).isMinimalExtension, ?_⟩
  rw [Sixteen.std_of_pow_eight ⟨_, h16⟩ h8]
  intro hp
  let h := Sixteen.isingExtensionData h8
  let R := Sixteen.Model.realization h
  have hs : Simple (R.X none) := R.simple (Sixteen.Model.realization_generates h) none
  exact R.not_isInvertible_X (s := none) (t := none) (u := some 1)
    (u' := some (Multiplicative.ofAdd 1)) (by simp [TambaraYamagami.fusion])
    (by simp [TambaraYamagami.fusion]) (by decide) (hp _ hs)

end SuperVectorSpaces

section Extension

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

/-- A unitary modular category has a modular extension: itself, with the identity functor. -/
theorem nonempty_modularExtension_self [IsFusion ℂ B] [DaggerCategory B] [IsUnitaryModular B] :
    ∃ E : ModularExtension B, E.carrier = B ∧ HEq E.ι (𝟭 B) :=
  ⟨ModularExtension.self B, rfl, HEq.rfl⟩

/-- The extension of a modular extension is a unitary modular category, in which the image of
`B` centralizes the image of the Müger centre of `B` and contains every transparent object. -/
theorem modularExtension_spec (E : ModularExtension B) :
    IsUnitaryModular E.carrier ∧ mugerCenter E.carrier ≤ E.ι.essImage ∧
      ∀ X Y : B, mugerCenter B Y → Centralize (E.ι.obj X) (E.ι.obj Y) :=
  ⟨E.isUnitaryModular, E.isMinimalExtension.mugerCenter_le_essImage,
    fun X _ hY => E.isMinimalExtension.centralize_map X hY⟩

/-- A unitary modular category, or any non-degenerate braided fusion category, is a minimal
extension of the centralizer of each of its symmetric fusion subcategories. -/
theorem isMinimalExtension_centralizer [IsFusion ℂ B] (hB : HasTrivialMugerCenter B)
    (P : ObjectProperty B) [IsThickMonoidal P] (hP : P ≤ centralizer P) :
    IsMinimalExtension (centralizer P).ι :=
  Checks.ModularExtensions.isMinimalExtension_centralizer hB P hP

/-- The dimension of a modular extension of a braided fusion category is the dimension of the
category times that of its Müger centre. -/
theorem FPdimCat_carrier [IsFusion ℂ B] (E : ModularExtension B) :
    haveI := isFusion_mugerCenter ℂ (C := B)
    FPdimCat ℂ E.carrier = FPdimCat ℂ B * FPdimCat ℂ (mugerCenter B).FullSubcategory :=
  Checks.ModularExtensions.FPdimCat_carrier E

/-- A modular extension of a category whose Müger centre is not trivial is strictly larger
than the category: the embedding is not essentially surjective. -/
theorem not_essSurj_ι (E : ModularExtension B) (h : ¬ HasTrivialMugerCenter B) :
    ¬ E.ι.EssSurj :=
  E.not_essSurj_ι h

/-- A modular extension of a category whose Müger centre is trivial is not larger than the
category: the embedding is essentially surjective. -/
theorem essSurj_ι_of_hasTrivialMugerCenter (E : ModularExtension B)
    (h : HasTrivialMugerCenter B) : E.ι.EssSurj :=
  E.essSurj_ι_of_hasTrivialMugerCenter h

/-- Equivalence of modular extensions is reflexive. -/
theorem equivalent_refl (E : ModularExtension B) : E.Equivalent E :=
  ModularExtension.Equivalent.refl E

/-- Equivalence of modular extensions is transitive. -/
theorem equivalent_trans {E₁ E₂ E₃ : ModularExtension B} (h₁ : E₁.Equivalent E₂)
    (h₂ : E₂.Equivalent E₃) : E₁.Equivalent E₃ :=
  h₁.trans h₂

/-- Equivalent modular extensions have braided equivalent underlying categories, in both
directions. -/
theorem isBraidedEquivalent_of_equivalent {E₁ E₂ : ModularExtension B} (h : E₁.Equivalent E₂) :
    IsBraidedEquivalent ℂ E₁.carrier E₂.carrier ∧
      IsBraidedEquivalent ℂ E₂.carrier E₁.carrier := by
  obtain ⟨F, hF, hEq, hAdd, hLin, -⟩ := h
  have h₁ : IsBraidedEquivalent ℂ E₁.carrier E₂.carrier :=
    ⟨F, hF, IsTensorFunctor.of_isEquivalence F, hEq⟩
  exact ⟨h₁, h₁.symm⟩

/-- Replacing the embedding of a modular extension by a braided functor that is monoidally
isomorphic to it gives an equivalent modular extension, by the identity functor: the
embeddings of equivalent extensions need only agree up to isomorphism. -/
theorem equivalent_of_iso (E : ModularExtension B) (ι' : B ⥤ E.carrier) [ι'.Braided]
    (e : E.ι ≅ ι') [NatTrans.IsMonoidal e.hom] :
    E.Equivalent ⟨E.carrier, ι', E.isMinimalExtension.of_iso e⟩ :=
  E.equivalent_of_iso ι' e

/-- Transport: a unitary braided equivalence `F` from a modular extension `(M, ι)` of `B` to
a unitary modular category `N` makes `(N, ι ⋙ F)` a modular extension of `B` equivalent to
`(M, ι)`. -/
theorem equivalent_comp_equivalence (E : ModularExtension B) {N : Type u} [Category.{v} N]
    [Preadditive N] [Linear ℂ N] [MonoidalCategory N] [BraidedCategory N] [IsFusion ℂ N]
    [DaggerCategory N] [IsUnitaryModular N] (F : E.carrier ⥤ N) [F.Braided] [F.IsEquivalence]
    [F.Additive] [F.Linear ℂ]
    (hF : ∀ {X Y : E.carrier} (f : X ⟶ Y),
      F.map (DaggerCategory.dagger f) = DaggerCategory.dagger (F.map f))
    (hε : DaggerCategory.dagger (Functor.LaxMonoidal.ε F) = Functor.OplaxMonoidal.η F)
    (hμ : ∀ X Y : E.carrier,
      DaggerCategory.dagger (Functor.LaxMonoidal.μ F X Y) = Functor.OplaxMonoidal.δ F X Y) :
    E.Equivalent ⟨N, E.ι ⋙ F, E.isMinimalExtension.comp_equivalence F⟩ :=
  E.equivalent_comp_equivalence F hF hε hμ

/-- Braided autoequivalences act on modular extensions by precomposition, compatibly with
equivalence: if `(M, ι)` and `(N, ι')` are equivalent modular extensions of `B` and `φ` is a
braided tensor autoequivalence of `B`, then `(M, φ ⋙ ι)` and `(N, φ ⋙ ι')` are equivalent
modular extensions of `B`. -/
theorem equivalent_precomp {E₁ E₂ : ModularExtension B} (φ : B ⥤ B) [φ.Braided]
    [φ.IsEquivalence] (hφ : IsTensorFunctor ℂ φ) (h : E₁.Equivalent E₂) :
    ModularExtension.Equivalent
      ⟨E₁.carrier, φ ⋙ E₁.ι, E₁.isMinimalExtension.equivalence_comp φ hφ⟩
      ⟨E₂.carrier, φ ⋙ E₂.ι, E₂.isMinimalExtension.equivalence_comp φ hφ⟩ := by
  obtain ⟨F, hF, hEq, hAdd, hLin, hdag, hε, hμ, e, he⟩ := h
  refine ⟨F, hF, hEq, hAdd, hLin, hdag, hε, hμ,
    Functor.associator φ E₁.ι F ≪≫ Functor.isoWhiskerLeft φ e, ?_⟩
  change NatTrans.IsMonoidal ((Functor.associator φ E₁.ι F).hom ≫ Functor.whiskerLeft φ e.hom)
  infer_instance

/-- Equivalent modular extensions have the same class in `Mext B`. -/
theorem mk_eq_of_equivalent {E₁ E₂ : ModularExtension B} (h : E₁.Equivalent E₂) :
    Mext.mk E₁ = Mext.mk E₂ :=
  Quot.sound h

/-- Forgetting the unitary structures, of the extensions and of the equivalences between them,
maps the set `Mext B` to the set of classes of minimal non-degenerate extensions. -/
theorem exists_map_minimalMext :
    ∃ f : Mext B → MinimalMext B, ∀ E : ModularExtension B,
      f (Mext.mk E) = MinimalMext.mk ⟨E.carrier, E.ι, E.isMinimalExtension⟩ :=
  ⟨Quot.lift (fun E => MinimalMext.mk ⟨E.carrier, E.ι, E.isMinimalExtension⟩)
    fun _ _ ⟨F, hF, hE, ha, hl, _, _, _, e, he⟩ => Quot.sound ⟨F, hF, hE, ha, hl, e, he⟩,
    fun _ => rfl⟩

/-- This map is injective. -/
theorem exists_injective_minimalMext :
    ∃ f : Mext B → MinimalMext B, Function.Injective f ∧ ∀ E : ModularExtension B,
      f (Mext.mk E) = MinimalMext.mk ⟨E.carrier, E.ι, E.isMinimalExtension⟩ :=
  Checks.ModularExtensions.exists_injective_minimalMext

/-- For super vector spaces this map is surjective: every class of minimal non-degenerate
extensions is that of a modular extension. -/
theorem exists_surjective_minimalMext_sVec :
    ∃ f : Mext SVec.1 → MinimalMext SVec.1, Function.Surjective f ∧
      ∀ E : ModularExtension SVec.1,
        f (Mext.mk E) = MinimalMext.mk ⟨E.carrier, E.ι, E.isMinimalExtension⟩ := by
  obtain ⟨f, hf⟩ := exists_map_minimalMext (B := SVec.1)
  obtain ⟨E, -, hE⟩ := exists_sixteen_isMinimalExtension
  refine ⟨f, fun x => ?_, hf⟩
  obtain ⟨E', rfl⟩ := Quot.mk_surjective x
  obtain ⟨i, hi, -⟩ := hE E'.carrier E'.ι E'.isMinimalExtension
  exact ⟨Mext.mk (E i), (hf (E i)).trans (Quot.sound hi)⟩

/-- Two modular extensions have the same class in `Mext B` exactly when they are related by
the equivalence relation generated by equivalence of extensions. -/
theorem mk_eq_mk_iff {E₁ E₂ : ModularExtension B} :
    Mext.mk E₁ = Mext.mk E₂ ↔ Relation.EqvGen ModularExtension.Equivalent E₁ E₂ :=
  Quot.eq

/-- Equivalence of modular extensions is an equivalence relation, and the elements of `Mext B` are
its classes. -/
theorem equivalence_equivalent :
    Equivalence (ModularExtension.Equivalent (B := B)) ∧
      ∀ E₁ E₂ : ModularExtension B, Mext.mk E₁ = Mext.mk E₂ ↔ E₁.Equivalent E₂ :=
  ⟨Checks.ModularExtensions.equivalence_equivalent,
    fun _ _ => Checks.ModularExtensions.mk_eq_mk_iff_equivalent⟩

/-- That the equivalence is unitary is no restriction: two modular extensions are equivalent exactly
when some `ℂ`-linear braided equivalence, unitary or not, respects the embeddings. -/
theorem equivalent_iff_isEquivalentExtension (E₁ E₂ : ModularExtension B) :
    E₁.Equivalent E₂ ↔ IsEquivalentExtension E₁.ι E₂.ι :=
  ⟨fun h => h.isEquivalentExtension, E₁.equivalent_of_isEquivalentExtension E₂⟩

/-- Every element of `Mext B` is the class of a modular extension. -/
theorem mk_surjective : Function.Surjective (Mext.mk : ModularExtension B → Mext B) :=
  Quot.mk_surjective

/-- The number of classes of simple objects of an extension depends only on its class in
`Mext B`. -/
theorem rank_eq_of_mk_eq {E₁ E₂ : ModularExtension B} (h : Mext.mk E₁ = Mext.mk E₂) :
    rank E₁.carrier = rank E₂.carrier :=
  ModularExtension.rank_eq_of_mk_eq h

/-- The underlying braided category of an extension depends only on its class in `Mext B`, up
to braided equivalence.  The class holds more: see
`mk_cyclicExtensionFive_ne_mk_cyclicExtensionTen`. -/
theorem isBraidedEquivalent_of_mk_eq {E₁ E₂ : ModularExtension B}
    (h : Mext.mk E₁ = Mext.mk E₂) : IsBraidedEquivalent ℂ E₁.carrier E₂.carrier :=
  ModularExtension.isBraidedEquivalent_of_mk_eq h

/-- A unitary modular category has a class of modular extensions, that of the category
itself: `Mext B` is not empty. -/
theorem nonempty_mext_of_isUnitaryModular [IsFusion ℂ B] [DaggerCategory B]
    [IsUnitaryModular B] : Nonempty (Mext B) :=
  ⟨Mext.mk (ModularExtension.self B)⟩

end Extension

section SuperModular

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RightRigidCategory B] [IsFusion ℂ B] [DaggerCategory B]
  [IsUnitaryBraidedFusion B] {θ : 𝟭 B ≅ 𝟭 B}

/-- A super-modular category has a transparent fermion: a transparent object whose
self-braiding is `-𝟙`, whose tensor square is the unit object, and which is not isomorphic to
the unit object. -/
theorem exists_fermion (h : IsSuperModular B θ) :
    ∃ X : B, mugerCenter B X ∧ (β_ X X).hom = -𝟙 (X ⊗ X) ∧ Nonempty (X ⊗ X ≅ 𝟙_ B) ∧
      ¬ Nonempty (X ≅ 𝟙_ B) :=
  h.exists_fermion

/-- The Müger centre of a super-modular category has exactly two classes of simple
objects. -/
theorem rank_mugerCenter (h : IsSuperModular B θ) :
    rank (mugerCenter B).FullSubcategory = 2 :=
  h.rank_mugerCenter

/-- The Müger centre of a super-modular category is not trivial: the transparent fermion is
not a direct sum of copies of the unit object. -/
theorem not_hasTrivialMugerCenter (h : IsSuperModular B θ) : ¬ HasTrivialMugerCenter B :=
  h.not_hasTrivialMugerCenter

/-- The ribbon structure of a super-modular category is the identity on the unit object. -/
theorem twist_app_tensorUnit (h : IsSuperModular B θ) : θ.hom.app (𝟙_ B) = 𝟙 (𝟙_ B) :=
  h.twist_app_tensorUnit

/-- The ribbon structure of a super-modular category on a tensor product is the double
braiding followed by the tensor product of its components, and its component at a dual object
is the dual of the component. -/
theorem twist_app_tensorObj (h : IsSuperModular B θ) (X Y : B) :
    θ.hom.app (X ⊗ Y) = (β_ X Y).hom ≫ (β_ Y X).hom ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y) ∧
      (θ.hom.app X)ᘁ = θ.hom.app Xᘁ :=
  ⟨h.isRibbon.1 X Y, h.isRibbon.2 X⟩

/-- The identity is never the ribbon structure of a super-modular category: the transparent
fermion has twist `-1`. -/
theorem not_isSuperModular_refl : ¬ IsSuperModular B (Iso.refl (𝟭 B)) :=
  IsSuperModular.ne_refl

/-- A super-modular category has a transparent fermion of twist `-1`, and the dimension of
this fermion is `1`: the twist of an object `X` with `X ⊗ X ≅ 𝟙` and self-braiding `-𝟙` is
minus its dimension, whose square is `1`, and the dimension is positive. -/
theorem exists_fermion_twistScalar (h : IsSuperModular B θ) :
    ∃ X : B, mugerCenter B X ∧ (β_ X X).hom = -𝟙 (X ⊗ X) ∧ Nonempty (X ⊗ X ≅ 𝟙_ B) ∧
      ¬ Nonempty (X ≅ 𝟙_ B) ∧ twistScalar ℂ θ X = -1 ∧ ribbonScalarDim ℂ θ X = 1 :=
  h.exists_fermion_twistScalar

/-- The ribbon structure of a super-modular category is `-𝟙` on every fermion: on every
object `X` with `X ⊗ X ≅ 𝟙` whose braiding with itself is `-𝟙`. -/
theorem twist_app_eq_neg_id (h : IsSuperModular B θ) {X : B} (e : X ⊗ X ≅ 𝟙_ B)
    (hβ : (β_ X X).hom = -𝟙 (X ⊗ X)) : θ.hom.app X = -𝟙 X :=
  h.twist_app_eq_neg_id e hβ

/-- The ribbon structure of a super-modular category is a positive twist, for the identity
embedding of `ℂ`: with it the category is pre-modular, and the chosen representative of every
class of simple objects has a positive dimension. -/
theorem isPositiveTwist (h : IsSuperModular B θ) : IsPositiveTwist (RingHom.id ℂ) θ :=
  h.isPositiveTwist

/-- The pre-modular structure of a super-modular category is determined by the category: two
ribbon structures with which a unitary braided fusion category is super-modular are equal. -/
theorem eq_of_isSuperModular {θ' : 𝟭 B ≅ 𝟭 B} (h : IsSuperModular B θ)
    (h' : IsSuperModular B θ') : θ = θ' :=
  h.eq_of_isSuperModular h'

end SuperModular

section Modular

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RightRigidCategory B] [IsFusion ℂ B] [DaggerCategory B]
  [IsUnitaryModular B]

/-- No unitary modular category is super-modular, whatever the ribbon structure. -/
theorem not_isSuperModular_of_isUnitaryModular (θ : 𝟭 B ≅ 𝟭 B) : ¬ IsSuperModular B θ :=
  fun h => h.not_hasTrivialMugerCenter IsUnitaryModular.hasTrivialMugerCenter

end Modular

section Models

open VecG groupCohomology

/-- The inclusion of vector spaces, the graded vector spaces of the trivial group, in the
toric code. -/
abbrev vecToToric :
    AbelianCocycleHom (k := ℂ) (1 : mulAbelianCocycles₃ Unit ℂˣ) (toricCocycle ℂ) :=
  AbelianCocycleHom.ofSubsingleton 1 (toricCocycle ℂ)

/-- The inclusion of vector spaces in the toric code is a linear, full and faithful braided
functor to a unitary modular category. -/
theorem full_faithful_pushforward_vecToToric :
    IsUnitaryModular (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))) ∧
      (pushforward vecToToric.toCocycleHom).Additive ∧
      (pushforward vecToToric.toCocycleHom).Linear ℂ ∧
      (pushforward vecToToric.toCocycleHom).Full ∧
      (pushforward vecToToric.toCocycleHom).Faithful :=
  ⟨inferInstance, inferInstance, inferInstance, pushforward_full_ofSubsingleton _ _,
    inferInstance⟩

/-- The inclusion of vector spaces in the toric code is not a minimal extension: the Müger
centre of vector spaces is everything, every object of the toric code centralizes its image,
and the three lines other than the unit are not in the image. -/
theorem not_isMinimalExtension_vecToToric :
    ¬ IsMinimalExtension (pushforward vecToToric.toCocycleHom) :=
  not_isMinimalExtension_ofSubsingleton _ _

/-- The model of super vector spaces is not a minimal extension of itself, though the
centralizer of the image of its Müger centre is the image: its Müger centre is not trivial,
the odd line being transparent. -/
theorem not_isMinimalExtension_id_sVec :
    centralizer ((mugerCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)))).map
        (𝟭 _)) = (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)))).essImage ∧
      ¬ IsMinimalExtension (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)))) :=
  ⟨centralizer_map_mugerCenter_id _,
    fun h => not_hasTrivialMugerCenter_sVec (k := ℂ) h.hasTrivialMugerCenter⟩

/-- The category of lines of a bicharacter, which has no direct sums and so is not a fusion
category, is not a minimal extension of itself, whatever its Müger centre. -/
theorem not_isMinimalExtension_id_pointed {G : Type u} [AddCommGroup G] (b : Bicharacter G ℂ) :
    ¬ IsMinimalExtension (𝟭 (Pointed b)) :=
  fun h => Pointed.not_isFusion b h.isFusion

/-- The homomorphism from the group with two elements to the trivial group; it is compatible
with the trivial abelian 3-cocycles of the two groups. -/
def twoToTrivial :
    AbelianCocycleHom (k := ℂ) (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)
      (1 : mulAbelianCocycles₃ Unit ℂˣ) where
  toMonoidHom := 1
  map_cocycle _ _ _ := rfl
  map_braid _ _ := rfl

/-- Forgetting the grading of `ℤ/2`-graded vector spaces with trivial braiding is a faithful
braided functor to vector spaces for which the centralizer of the image of the Müger centre
is the image; it is not full, so it is not a minimal extension. -/
theorem not_isMinimalExtension_twoToTrivial :
    (pushforward twoToTrivial.toCocycleHom).Faithful ∧
      centralizer ((mugerCenter _).map (pushforward twoToTrivial.toCocycleHom)) =
        (pushforward twoToTrivial.toCocycleHom).essImage ∧
      ¬ IsMinimalExtension (pushforward twoToTrivial.toCocycleHom) := by
  refine ⟨inferInstance, centralizer_map_mugerCenter_eq _ fun g => ?_, fun h => ?_⟩
  · exact ⟨fun _ => ⟨1, rfl⟩, fun _ _ _ => one_mul 1⟩
  · have := h.full
    obtain ⟨f, hf⟩ := (pushforward twoToTrivial.toCocycleHom).map_surjective
      (X := single ℂ _ (Multiplicative.ofAdd (0 : ZMod 2)))
      (Y := single ℂ _ (Multiplicative.ofAdd (1 : ZMod 2))) (𝟙 (single ℂ _ PUnit.unit))
    rw [single_hom_eq_zero (by decide) f, Functor.map_zero] at hf
    exact id_single_ne_zero _ hf.symm

/-- A minimal extension of a slightly degenerate category other than super vector spaces.  The
product of super vector spaces and the toric code, with eight classes of simple objects, is
embedded by `(a, b, c) ↦ (a, a, b, c)` in the square of the toric code, which has sixteen,
twice as many.  The embedding is a minimal extension, and the objects of the square that
centralize its image are those of the image of the transparent objects. -/
theorem isMinimalExtension_sVecToricToToricSq :
    (∀ p : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2), (sVecToricToToricSq ℂ).toMonoidHom p =
        Multiplicative.ofAdd (p.toAdd.1, p.toAdd.1, p.toAdd.2.1, p.toAdd.2.2)) ∧
      IsMinimalExtension (pushforward (sVecToricToToricSq ℂ).toCocycleHom) ∧
      centralizer (pushforward (sVecToricToToricSq ℂ).toCocycleHom).essImage =
        (mugerCenter _).map (pushforward (sVecToricToToricSq ℂ).toCocycleHom) ∧
      rank (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecToricCocycle ℂ))) = 8 ∧
      rank (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricSqCocycle ℂ))) = 16 := by
  refine ⟨fun _ => rfl, VecG.isMinimalExtension_sVecToricToToricSq,
    centralizer_essImage_of_isMinimalExtension _ VecG.isMinimalExtension_sVecToricToToricSq,
    ?_, ?_⟩
  · refine (VecG.rank_eq ℂ (mulAbelianCocycles₃.toCocycle (sVecToricCocycle ℂ))).trans ?_
    simp [Nat.card_eq_fintype_card]
  · refine (VecG.rank_eq ℂ (mulAbelianCocycles₃.toCocycle (toricSqCocycle ℂ))).trans ?_
    simp [Nat.card_eq_fintype_card]

/-- The pointed model of the toric code as a modular extension of the pointed model of super
vector spaces, along the diagonal embedding of `ℤ/2` in `ℤ/2 × ℤ/2`. -/
noncomputable def toricExtension :
    ModularExtension (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))) where
  carrier := VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))
  ι := pushforward (sVecToToric ℂ).toCocycleHom
  isMinimalExtension := isMinimalExtension_sVecToToric

/-- The pointed model of the three fermion category as a modular extension of the pointed
model of super vector spaces, along the diagonal embedding of `ℤ/2` in `ℤ/2 × ℤ/2`. -/
noncomputable def threeFermionExtension :
    ModularExtension (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))) where
  carrier := VecG ℂ (mulAbelianCocycles₃.toCocycle (threeFermionCocycle ℂ))
  ι := pushforward (sVecToThreeFermion ℂ).toCocycleHom
  isMinimalExtension := isMinimalExtension_sVecToThreeFermion

/-- The model of super vector spaces has two classes of simple objects and each of its two
extensions has four. For these pointed categories the rank is the Frobenius–Perron dimension,
and the dimension of a modular extension is the product of the dimensions of the extended
category and of its Müger centre: `4 = 2 · 2`. -/
theorem rank_toricExtension_threeFermionExtension :
    rank (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))) = 2 ∧
      rank toricExtension.carrier = 4 ∧ rank threeFermionExtension.carrier = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [VecG.rank_eq]
    simp [Nat.card_eq_fintype_card]
  · refine (VecG.rank_eq ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))).trans ?_
    simp [Nat.card_eq_fintype_card]
  · refine (VecG.rank_eq ℂ (mulAbelianCocycles₃.toCocycle (threeFermionCocycle ℂ))).trans ?_
    simp [Nat.card_eq_fintype_card]

/-- The pointed models of the toric code and of the three fermion category have the same
underlying objects, tensor product and embedding of super vector spaces; they differ in the
braiding, trivial on the first and `-1` on the second for the self-braiding of the generator
`(1, 0)`. -/
theorem braiding_toric_threeFermion :
    (toricCocycle ℂ).1.2 (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (1, 0)) = 1 ∧
      (threeFermionCocycle ℂ).1.2 (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (1, 0)) =
        -1 ∧
      (sVecToToric ℂ).toMonoidHom = (sVecToThreeFermion ℂ).toMonoidHom := by
  refine ⟨?_, ?_, rfl⟩
  · rw [toricCocycle_braid_self, if_neg (by decide)]
  · rw [threeFermionCocycle_braid_self, if_neg (by decide)]

/-- The toric code and the three fermion category are not equivalent as modular extensions of
super vector spaces: the first has a boson, the second has none. -/
theorem not_equivalent_toricExtension_threeFermionExtension :
    ¬ toricExtension.Equivalent threeFermionExtension := by
  rintro ⟨F, hF, hEq, -⟩
  exact @not_braided_equivalence_toric_threeFermion ℂ _ two_ne_zero F hF hEq

/-- The toric code and the three fermion category have different classes in `Mext` of the
model of super vector spaces. -/
theorem mk_toricExtension_ne_mk_threeFermionExtension :
    Mext.mk toricExtension ≠ Mext.mk threeFermionExtension := fun h =>
  not_exists_boson_threeFermion ℂ two_ne_zero
    ((ModularExtension.exists_boson_iff_of_mk_eq h).1 (exists_boson_toric ℂ))

/-- The pointed model of super vector spaces has at least two classes of modular extensions,
those of the toric code and of the three fermion category. -/
theorem nontrivial_mext_sVec :
    Nontrivial (Mext (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)))) :=
  ⟨⟨_, _, mk_toricExtension_ne_mk_threeFermionExtension⟩⟩

/-- The three fermion category as a modular extension of super vector spaces along the first
factor of `ℤ/2 × ℤ/2`: the diagonal embedding followed by the rotation `(a, b) ↦ (b, a + b)`,
which preserves the braiding of the three fermion category and sends `(a, a)` to `(a, 0)`. -/
noncomputable def threeFermionRotated :
    ModularExtension (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))) where
  carrier := VecG ℂ (mulAbelianCocycles₃.toCocycle (threeFermionCocycle ℂ))
  ι := pushforward (sVecToThreeFermion ℂ).toCocycleHom ⋙
    pushforward (threeFermionRotation ℂ).toCocycleHom
  isMinimalExtension :=
    have := pushforward_isEquivalence (threeFermionRotation ℂ).toCocycleHom
      (threeFermionRotation_bijective ℂ)
    isMinimalExtension_sVecToThreeFermion.comp_equivalence _

/-- The two embeddings of super vector spaces in the three fermion category send the odd line
to two different fermions, the lines of degrees `(1, 1)` and `(1, 0)`, and are not isomorphic
functors. -/
theorem ι_threeFermionRotated :
    threeFermionExtension.ι.obj (single ℂ _ (Multiplicative.ofAdd 1)) =
        single ℂ _ (Multiplicative.ofAdd (1, 1)) ∧
      threeFermionRotated.ι.obj (single ℂ _ (Multiplicative.ofAdd 1)) =
        single ℂ _ (Multiplicative.ofAdd (1, 0)) ∧
      ¬ Nonempty (threeFermionExtension.ι ≅ threeFermionRotated.ι) := by
  have h10 : threeFermionRotated.ι.obj (single ℂ _ (Multiplicative.ofAdd 1)) =
      single ℂ _ (Multiplicative.ofAdd (1, 0)) :=
    congrArg (single ℂ _) (by decide :
      (threeFermionRotation ℂ).toMonoidHom ((sVecToThreeFermion ℂ).toMonoidHom
        (Multiplicative.ofAdd 1)) = Multiplicative.ofAdd (1, 0))
  refine ⟨rfl, h10, ?_⟩
  rintro ⟨e⟩
  have h : single ℂ (mulAbelianCocycles₃.toCocycle (threeFermionCocycle ℂ))
      (Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 2)) ≅
      single ℂ _ (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)) :=
    e.app (single ℂ _ (Multiplicative.ofAdd 1)) ≪≫ eqToIso h10
  exact absurd (single_iso_iff.1 ⟨h⟩) (by decide)

/-- The two extensions of super vector spaces by the three fermion category, along the
diagonal and along the first factor, are equivalent: the rotation is a unitary braided
equivalence of the three fermion category, not isomorphic to the identity, that carries one
embedding to the other. -/
theorem equivalent_threeFermionExtension_threeFermionRotated :
    threeFermionExtension.Equivalent threeFermionRotated :=
  ⟨pushforward (threeFermionRotation ℂ).toCocycleHom, pushforward_braided _,
    pushforward_isEquivalence _ (threeFermionRotation_bijective ℂ), pushforward_additive _,
    pushforward_linear _, fun f => pushforward_map_dagger _ f, dagger_ε_pushforward _,
    dagger_μ_pushforward _, Iso.refl _,
    (inferInstance : NatTrans.IsMonoidal (𝟙 (pushforward (sVecToThreeFermion ℂ).toCocycleHom ⋙
      pushforward (threeFermionRotation ℂ).toCocycleHom)))⟩

/-- Two different modular extensions with the same class in `Mext`: the three fermion
category with its two embeddings of super vector spaces. -/
theorem mk_threeFermionExtension_eq_mk_threeFermionRotated :
    Mext.mk threeFermionExtension = Mext.mk threeFermionRotated :=
  Quot.sound equivalent_threeFermionExtension_threeFermionRotated

/-- The pointed modular category of the cyclic group of order `25` with braiding `ζ ^ (a b)`,
`ζ` a primitive 25th root of unity, as a modular extension of the trivially braided category
of the cyclic group of order `5` along `j ↦ 5 j`. -/
noncomputable def cyclicExtensionFive :
    ModularExtension (VecG ℂ (mulAbelianCocycles₃.toCocycle
      (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 5)) ℂˣ))) where
  carrier := VecG ℂ (mulAbelianCocycles₃.toCocycle cyclic25Cocycle)
  ι := pushforward (rep5To25 1).toCocycleHom
  isMinimalExtension := isMinimalExtension_rep5To25 (Or.inl rfl)

/-- The same category as a modular extension of the trivially braided category of the cyclic
group of order `5` along `j ↦ 10 j`. -/
noncomputable def cyclicExtensionTen :
    ModularExtension (VecG ℂ (mulAbelianCocycles₃.toCocycle
      (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 5)) ℂˣ))) where
  carrier := VecG ℂ (mulAbelianCocycles₃.toCocycle cyclic25Cocycle)
  ι := pushforward (rep5To25 2).toCocycleHom
  isMinimalExtension := isMinimalExtension_rep5To25 (Or.inr rfl)

/-- The data of the two extensions by the cyclic group of order `25`: `ζ` is a primitive 25th
root of unity, the associator is trivial and the braiding is `ζ ^ (a b)`, the two embeddings
send the generator of the cyclic group of order `5` to `5` and to `10`, and the two
extensions have the same underlying braided category. -/
theorem cyclicExtension_data :
    IsPrimitiveRoot zeta25 25 ∧
      (∀ a b c : Multiplicative (ZMod 25), cyclic25Cocycle.1.1 a b c = 1) ∧
      (∀ a b : Multiplicative (ZMod 25),
        cyclic25Cocycle.1.2 a b = zeta25 ^ (a.toAdd.val * b.toAdd.val)) ∧
      (rep5To25 1).toMonoidHom (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 5 ∧
      (rep5To25 2).toMonoidHom (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 10 ∧
      IsBraidedEquivalent ℂ cyclicExtensionFive.carrier cyclicExtensionTen.carrier :=
  ⟨isPrimitiveRoot_zeta25, cyclic25Cocycle_assoc, cyclic25Cocycle_braid, by decide, by decide,
    IsBraidedEquivalent.refl (k := ℂ)
      (C := VecG ℂ (mulAbelianCocycles₃.toCocycle cyclic25Cocycle))⟩

/-- Two modular extensions with the same underlying braided category and different classes in
`Mext`: no chain of equivalences relates the embeddings `j ↦ 5 j` and `j ↦ 10 j` of the
cyclic group of order `5` in the pointed modular category of the cyclic group of order `25`,
whose braided autoequivalences act on degrees by `± 1`. -/
theorem mk_cyclicExtensionFive_ne_mk_cyclicExtensionTen :
    Mext.mk cyclicExtensionFive ≠ Mext.mk cyclicExtensionTen := fun h =>
  not_exists_doubleBraiding_rep5To25_two
    ((ModularExtension.exists_doubleBraiding_iff_of_mk_eq h
      (single ℂ _ (Multiplicative.ofAdd 1)) ((zeta25 ^ 2 : ℂˣ) : ℂ)
      ((zeta25 ^ 10 : ℂˣ) : ℂ)).1 exists_doubleBraiding_rep5To25_one)

/-- The two extensions by the cyclic group of order `25` are not equivalent, although their
underlying braided categories are the same: equivalence of modular extensions compares the
embeddings. -/
theorem not_equivalent_cyclicExtensionFive_cyclicExtensionTen :
    ¬ cyclicExtensionFive.Equivalent cyclicExtensionTen := fun h =>
  mk_cyclicExtensionFive_ne_mk_cyclicExtensionTen (Quot.sound h)

/-- The pointed model of super vector spaces, with the ribbon structure `c g g`, the one with
positive dimensions, for which the odd line has twist `-1` and dimension `1`, is
super-modular. -/
theorem isSuperModular_sVec :
    IsSuperModular (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)))
        (VecG.twist (sVecCocycle ℂ)) ∧
      twistScalar ℂ (VecG.twist (sVecCocycle ℂ))
        (single ℂ _ (Multiplicative.ofAdd (1 : ZMod 2))) = -1 ∧
      ribbonScalarDim ℂ (VecG.twist (sVecCocycle ℂ))
        (single ℂ _ (Multiplicative.ofAdd (1 : ZMod 2))) = 1 := by
  refine ⟨VecG.isSuperModular_sVec, ?_, VecG.ribbonScalarDim_twist_single _ _⟩
  rw [VecG.twistScalar_twist_single, sVecCocycle_braid]
  change ((zsign ℂ (1 * 1) : ℂˣ) : ℂ) = -1
  rw [mul_one, zsign_one]
  rfl

/-- The ribbon structure of a super-modular category is the one with positive dimensions.
The identity is another ribbon structure on the model of super vector spaces, for which the
odd line has twist `1` and dimension `-1`; with it the model is pre-modular, and its Müger
centre is the category of super vector spaces, but it is not super-modular. -/
theorem not_isSuperModular_sVec_refl :
    IsPremodular ℂ (Iso.refl (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))))) ∧
      twistScalar ℂ (Iso.refl (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)))))
        (single ℂ _ (Multiplicative.ofAdd (1 : ZMod 2))) = 1 ∧
      ribbonScalarDim ℂ
        (Iso.refl (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)))))
        (single ℂ _ (Multiplicative.ofAdd (1 : ZMod 2))) = -1 ∧
      IsBraidedEquivalent ℂ
        (mugerCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)))).FullSubcategory
        SVec.1 ∧
      ¬ IsSuperModular (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)))
        (Iso.refl _) := by
  have hsym := sVecCocycle_pairing (k := ℂ)
  obtain ⟨e⟩ := nonempty_out_simpleClassEquiv_iso ℂ
    (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)) (Multiplicative.ofAdd (1 : ZMod 2))
  refine ⟨isPremodular_refl _ hsym, ?_, ?_, VecG.isSuperModular_sVec.2.2, IsSuperModular.ne_refl⟩
  · exact endScalar_id ℂ (id_nonzero (single ℂ _ (Multiplicative.ofAdd (1 : ZMod 2))))
  · rw [← ribbonScalarDim_eq_of_iso ℂ _ e, ribbonScalarDim_refl_out, sVecCocycle_braid]
    simp [zsign_one]

/-- The product of super vector spaces and the toric code: the graded vector spaces on
`ℤ/2 × ℤ/2 × ℤ/2` with trivial associator and braiding `(-1)^(a a' + b c')` between the lines
of degrees `(a, b, c)` and `(a', b', c')`, the Koszul sign on the first coordinate and the
braiding of the toric code on the other two. -/
theorem sVecToricCocycle_apply (p q r : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) :
    (sVecToricCocycle ℂ).1.1 p q r = 1 ∧
      (sVecToricCocycle ℂ).1.2 p q =
        (-1 : ℂˣ) ^ (p.toAdd.1 * q.toAdd.1 + p.toAdd.2.1 * q.toAdd.2.2).val := by
  refine ⟨rfl, ?_⟩
  rw [sVecToricCocycle_braid]
  generalize p.toAdd.1 * q.toAdd.1 + p.toAdd.2.1 * q.toAdd.2.2 = x
  fin_cases x
  · exact (pow_zero _).symm
  · exact (pow_one _).symm

/-- The product of super vector spaces and the toric code is super-modular: its transparent
objects are those of the first factor. -/
theorem isSuperModular_sVecToric :
    IsSuperModular (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecToricCocycle ℂ)))
      (VecG.twist (sVecToricCocycle ℂ)) :=
  VecG.isSuperModular_sVecToric

/-- The ribbon structure is part of a super-modular category: the identity is not a ribbon
structure on the product of super vector spaces and the toric code, because the double
braidings of the toric code are not identities, and with the identity in the place of the
twist `c g g` the product is not super-modular. -/
theorem not_isSuperModular_sVecToric_refl :
    ¬ IsRibbon (Iso.refl
        (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecToricCocycle ℂ))))) ∧
      ¬ IsSuperModular (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecToricCocycle ℂ)))
        (Iso.refl _) := by
  refine ⟨fun h => ?_, IsSuperModular.ne_refl⟩
  refine VecG.not_mugerCenter_sVecToric_single ℂ two_ne_zero
    ((mugerCenter_iff _).2 fun Y => ?_)
  have h1 := h.1 (single ℂ _ (Multiplicative.ofAdd ((0, 1, 0) : ZMod 2 × ZMod 2 × ZMod 2))) Y
  simpa [Centralize] using h1.symm

/-- The character `(a, b, c) ↦ (-1)^b` of the group `ℤ/2 × ℤ/2 × ℤ/2`. -/
def sVecToricSign : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) →* ℂˣ where
  toFun p := zsign ℂ p.toAdd.2.1
  map_one' := zsign_zero ℂ
  map_mul' p q := zsign_add ℂ p.toAdd.2.1 q.toAdd.2.1

/-- The ribbon structure of a super-modular category is not just any ribbon structure for
which the fermion has twist `-1`.  On the product of super vector spaces and the toric code
the twist `c g g` multiplied by the character `(a, b, c) ↦ (-1)^b` is another ribbon
structure, for which the transparent fermion, the line of degree `(1, 0, 0)`, still has twist
`-1`; but the line of degree `(0, 1, 0)` has dimension `-1`, and with this ribbon structure
the product is pre-modular and not super-modular. -/
theorem not_isSuperModular_sVecToric_charAut :
    IsPremodular ℂ (VecG.twist (sVecToricCocycle ℂ) ≪≫ charAut _ sVecToricSign) ∧
      twistScalar ℂ (VecG.twist (sVecToricCocycle ℂ) ≪≫ charAut _ sVecToricSign)
        (single ℂ _ (Multiplicative.ofAdd ((1, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2))) = -1 ∧
      ribbonScalarDim ℂ (VecG.twist (sVecToricCocycle ℂ) ≪≫ charAut _ sVecToricSign)
        (single ℂ _ (Multiplicative.ofAdd ((0, 1, 0) : ZMod 2 × ZMod 2 × ZMod 2))) = -1 ∧
      ¬ IsSuperModular (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecToricCocycle ℂ)))
        (VecG.twist (sVecToricCocycle ℂ) ≪≫ charAut _ sVecToricSign) := by
  have hχ : ∀ g, sVecToricSign g ^ 2 = 1 := fun g => by
    change zsign ℂ g.toAdd.2.1 ^ 2 = 1
    have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h g.toAdd.2.1 with h0 | h1
    · rw [h0, zsign_zero, one_pow]
    · rw [h1, zsign_one, neg_one_sq]
  have hd : ribbonScalarDim ℂ (VecG.twist (sVecToricCocycle ℂ) ≪≫ charAut _ sVecToricSign)
      (single ℂ _ (Multiplicative.ofAdd ((0, 1, 0) : ZMod 2 × ZMod 2 × ZMod 2))) = -1 := by
    rw [ribbonScalarDim, endScalar_ribbonDim_twist_trans_charAut_single]
    change ((zsign ℂ 1 : ℂˣ) : ℂ) = -1
    rw [zsign_one]
    rfl
  refine ⟨⟨inferInstance, isRibbon_twist_trans_charAut _ _ hχ⟩, ?_, hd, fun h => ?_⟩
  · rw [twistScalar, endScalar_twist_trans_charAut_single, sVecToricCocycle_braid]
    change ((zsign ℂ (1 * 1 + 0 * 0) : ℂˣ) : ℂ) * ((zsign ℂ 0 : ℂˣ) : ℂ) = -1
    rw [show (1 * 1 + 0 * 0 : ZMod 2) = 1 from by decide, zsign_one, zsign_zero]
    simp
  · obtain ⟨r, hr, hr'⟩ := h.2.1
      (single ℂ _ (Multiplicative.ofAdd ((0, 1, 0) : ZMod 2 × ZMod 2 × ZMod 2))) inferInstance
    rw [hd] at hr'
    have h1 : r = -1 := by
      have := congrArg Complex.re hr'
      simpa using this.symm
    linarith

/-- A super-modular category can be strictly larger than its Müger centre, and so need not be
the category of super vector spaces: in the product of super vector spaces and the toric code
the line of degree `(0, 1, 0)` is not transparent, and the product is not braided equivalent
to the category of super vector spaces. -/
theorem not_isBraidedEquivalent_sVecToric_sVec :
    ¬ mugerCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecToricCocycle ℂ)))
        (single ℂ _ (Multiplicative.ofAdd ((0, 1, 0) : ZMod 2 × ZMod 2 × ZMod 2))) ∧
      ¬ IsBraidedEquivalent ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecToricCocycle ℂ)))
        SVec.1 :=
  ⟨VecG.not_mugerCenter_sVecToric_single ℂ two_ne_zero,
    VecG.not_isBraidedEquivalent_sVecToric_sVec⟩

/-- A transparent fermion does not make a category super-modular.  In the product of super
vector spaces and the representations of `ℤ/2`, the graded vector spaces on `ℤ/2 × ℤ/2` with
trivial associator and braiding `(-1)^(a a')` between the lines of degrees `(a, b)` and
`(a', b')`, there is a transparent fermion, but every object is transparent: the Müger centre
has four classes of simple objects, and the category is not super-modular, whatever the
ribbon structure. -/
theorem not_isSuperModular_sVecRep :
    (∀ p q r : Multiplicative (ZMod 2 × ZMod 2), (sVecRepCocycle ℂ).1.1 p q r = 1 ∧
        (sVecRepCocycle ℂ).1.2 p q = (-1 : ℂˣ) ^ (p.toAdd.1 * q.toAdd.1).val) ∧
      (∃ X : VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecRepCocycle ℂ)),
        mugerCenter _ X ∧ (β_ X X).hom = -𝟙 (X ⊗ X) ∧ Nonempty (X ⊗ X ≅ 𝟙_ _) ∧
          ¬ Nonempty (X ≅ 𝟙_ _)) ∧
      rank (mugerCenter
        (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecRepCocycle ℂ)))).FullSubcategory = 4 ∧
      ∀ θ, ¬ IsSuperModular (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecRepCocycle ℂ))) θ := by
  refine ⟨fun p q r => ⟨rfl, ?_⟩, VecG.exists_fermion_sVecRep, VecG.rank_mugerCenter_sVecRep,
    VecG.not_isSuperModular_sVecRep⟩
  rw [sVecRepCocycle_braid]
  generalize p.toAdd.1 * q.toAdd.1 = x
  fin_cases x
  · exact (pow_zero _).symm
  · exact (pow_one _).symm

/-- The pointed model of the toric code, a unitary modular category, is not super-modular,
whatever the ribbon structure. -/
theorem not_isSuperModular_toric
    (θ : 𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))) ≅ 𝟭 _) :
    ¬ IsSuperModular (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))) θ :=
  VecG.not_isSuperModular_toric θ

/-- The `ℤ/2`-graded vector spaces with trivial braiding are not super-modular: every object
is transparent, and as a fusion category this is the category of super vector spaces, but no
object has self-braiding `-𝟙`. -/
theorem not_isSuperModular_trivialBraiding
    (θ : 𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle
      (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))) ≅ 𝟭 _) :
    ¬ IsSuperModular (VecG ℂ (mulAbelianCocycles₃.toCocycle
      (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))) θ :=
  VecG.not_isSuperModular_one θ

end Models

end TensorCat.ModularExtensionSanity
