/-
Modular extensions among the pointed models: the toric code and the three fermion category
as modular extensions of super vector spaces.
-/
import Canon.Lemmas.CategoryTheory.ConstMonoidal
import Canon.Lemmas.ModularExtension.Basic
import Canon.Lemmas.ModularExtension.SVecSquare
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.Lemmas.TensorCat.VecG.Cyclic
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.Lemmas.TensorCat.VecG.SVecBridge
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.Lemmas.TensorCat.VecG.TwistSelfBraiding
import Canon.Lemmas.TensorCat.VecG.Unitary
import Canon.ModularExtension.Basic

/-!
# Modular extensions of the pointed model of super vector spaces

In the matrix model of graded vector spaces over the complex numbers:

* `TensorCat.VecG.isUnitaryModular_toric`, `TensorCat.VecG.isUnitaryModular_threeFermion`:
  the toric code and the three fermion category are unitary modular categories.
* `TensorCat.VecG.isMinimalExtension_sVecToToric`,
  `TensorCat.VecG.isMinimalExtension_sVecToThreeFermion`: the diagonal embeddings of the
  model of super vector spaces in the toric code and in the three fermion category are
  minimal extensions.
* `TensorCat.VecG.not_isMinimalExtension_ofSubsingleton`: the embedding of the category of
  a trivial group in the category of a non-trivial group is a braided full embedding but
  not a minimal extension.
* `TensorCat.VecG.isSuperModular_sVec`: the model of super vector spaces is super-modular.
* `TensorCat.VecG.not_isSuperModular_of_braid_self_eq_one`: a pointed model in which every
  transparent line has trivial self-braiding is not super-modular. This covers the models
  with non-degenerate double braiding, such as the toric code and the three fermion
  category, and the trivially braided models.
* `TensorCat.VecG.sVecToricCocycle`, `TensorCat.VecG.isSuperModular_sVecToric`: the product
  of super vector spaces and the toric code, a super-modular category that is strictly
  larger than its Müger centre and is not braided equivalent to super vector spaces.
* `TensorCat.IsSuperModular.rank_mugerCenter`: the Müger centre of a super-modular category
  has two classes of simple objects.
* `TensorCat.VecG.sVecRepCocycle`, `TensorCat.VecG.not_isSuperModular_sVecRep`: the product
  of super vector spaces and the representations of `ℤ/2`, in which every object is
  transparent; it has a transparent fermion and is not super-modular.
* `TensorCat.VecG.isMinimalExtension_rep5To25`: the embeddings `j ↦ 5 j` and `j ↦ 10 j` of
  the trivially braided category of the cyclic group of order `5` in the pointed modular
  category of the cyclic group of order `25` with braiding `ζ ^ (a b)`, `ζ` a primitive 25th
  root of unity (`TensorCat.VecG.rep5To25`, `TensorCat.VecG.cyclic25Cocycle`), are minimal
  extensions.
* `TensorCat.prodCompTensorUnitIso`, `TensorCat.VecG.sVecSqTUnitIso`: for functors `F` and
  `G` into a monoidal category, `G` monoidal, the functor `c ↦ F c ⊗ G 𝟙` is isomorphic to
  `F`; so the functor `c ↦ c ⊠ 𝟙` into the Deligne square of super vector spaces is
  isomorphic to the embedding of the first factor.
* `TensorCat.VecG.sVecSqTSingleIso`, `TensorCat.VecG.centralize_sVecSq`: in that square
  `δ_a ⊠ δ_b` is the line `δ_(a, b)` and any two objects centralize each other.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory

namespace TensorCat

section General

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]

/-- For functors `F : C ⥤ E` and `G : D ⥤ E` into a monoidal category, with `G` monoidal, the
functor `c ↦ F c ⊗ G 𝟙` is isomorphic to `F`: the component at `c` is
`F c ⊗ G 𝟙 ≅ F c ⊗ 𝟙 ≅ F c`. -/
noncomputable def prodCompTensorUnitIso (F : C ⥤ E) (G : D ⥤ E) [G.Monoidal] :
    Functor.prod' (𝟭 C) ((Functor.const C).obj (𝟙_ D)) ⋙ (F.prod G) ⋙ tensor E ≅ F :=
  NatIso.ofComponents
    (fun c => whiskerLeftIso (F.obj c) (Functor.Monoidal.εIso G).symm ≪≫ ρ_ (F.obj c))
    (by
      intro c c' f
      change (F.map f ⊗ₘ G.map (𝟙 (𝟙_ D))) ≫ F.obj c' ◁ Functor.OplaxMonoidal.η G ≫
          (ρ_ (F.obj c')).hom =
        (F.obj c ◁ Functor.OplaxMonoidal.η G ≫ (ρ_ (F.obj c)).hom) ≫ F.map f
      rw [CategoryTheory.Functor.map_id, MonoidalCategory.tensorHom_id, ← whisker_exchange_assoc,
        rightUnitor_naturality, Category.assoc])

end General

namespace VecG

open groupCohomology

/-- The toric code model is a unitary modular category. -/
instance isUnitaryModular_toric :
    IsUnitaryModular (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))) :=
  isUnitaryModular (toricCocycle_nondegenerate two_ne_zero)

/-- The three fermion model is a unitary modular category. -/
instance isUnitaryModular_threeFermion :
    IsUnitaryModular (VecG ℂ (mulAbelianCocycles₃.toCocycle (threeFermionCocycle ℂ))) :=
  isUnitaryModular (threeFermionCocycle_nondegenerate two_ne_zero)

/-- The diagonal embedding of the model of super vector spaces in the toric code is a
minimal extension. -/
theorem isMinimalExtension_sVecToToric :
    IsMinimalExtension (pushforward (sVecToToric ℂ).toCocycleHom) where
  isFusion := inferInstance
  hasTrivialMugerCenter := isUnitaryModular_toric.hasTrivialMugerCenter
  additive := inferInstance
  linear := inferInstance
  full := pushforward_sVecToToric_full ℂ
  faithful := inferInstance
  centralizer_map_mugerCenter := centralizer_map_mugerCenter_sVecToToric ℂ two_ne_zero

/-- The diagonal embedding of the model of super vector spaces in the three fermion category
is a minimal extension. -/
theorem isMinimalExtension_sVecToThreeFermion :
    IsMinimalExtension (pushforward (sVecToThreeFermion ℂ).toCocycleHom) where
  isFusion := inferInstance
  hasTrivialMugerCenter := isUnitaryModular_threeFermion.hasTrivialMugerCenter
  additive := inferInstance
  linear := inferInstance
  full := pushforward_sVecToThreeFermion_full ℂ
  faithful := inferInstance
  centralizer_map_mugerCenter := centralizer_map_mugerCenter_sVecToThreeFermion ℂ two_ne_zero

section Trivial

variable {H : Type v₁} [CommGroup H] [Subsingleton H] {G : Type v₂} [CommGroup G]
  [Nontrivial G] (ζH : mulAbelianCocycles₃ H ℂˣ) (ζG : mulAbelianCocycles₃ G ℂˣ)

/-- The embedding of the category of a trivial group in the category of a non-trivial group
is not a minimal extension: every object centralizes the image. -/
theorem not_isMinimalExtension_ofSubsingleton :
    ¬ IsMinimalExtension
      (pushforward (AbelianCocycleHom.ofSubsingleton ζH ζG).toCocycleHom) := by
  intro h
  have h1 := h.centralizer_map_mugerCenter
  rw [centralizer_map_mugerCenter_ofSubsingleton] at h1
  exact essImage_pushforward_ofSubsingleton_ne_top ζH ζG h1.symm

end Trivial

section Rank

/-- The category of super vector spaces has two classes of simple objects, as its pointed
model has. -/
theorem _root_.TensorCat.SVec.rank_eq_two : rank SVec.1 = 2 := by
  obtain ⟨F, _, ⟨_, _, _, _, _⟩, _⟩ := isBraidedEquivalent_sVec
  rw [← rank_eq_of_equivalence F.asEquivalence, rank_eq, Nat.card_eq_fintype_card]
  rfl

/-- The Müger centre of a super-modular category has two classes of simple objects. -/
theorem _root_.TensorCat.IsSuperModular.rank_mugerCenter {B : Type v₂} [Category.{v₁} B]
    [Preadditive B] [Linear ℂ B] [MonoidalCategory B] [BraidedCategory B]
    [RightRigidCategory B] [IsFusion ℂ B] [DaggerCategory B] [IsUnitaryBraidedFusion B]
    {θ : 𝟭 B ≅ 𝟭 B} (h : IsSuperModular B θ) :
    rank (mugerCenter B).FullSubcategory = 2 := by
  obtain ⟨F, _, ⟨_, _, _, _, _⟩, _⟩ := h.2.2
  rw [rank_eq_of_equivalence F.asEquivalence, SVec.rank_eq_two]

end Rank

section SuperModular

/-- For the ribbon structure of the cocycle of a pointed model over `ℂ` every simple object
has dimension `1`, a positive real number. -/
theorem exists_pos_eq_ribbonScalarDim_twist {G : Type} [CommGroup G] [Finite G]
    (ζ : mulAbelianCocycles₃ G ℂˣ) (X : VecG ℂ (mulAbelianCocycles₃.toCocycle ζ))
    (hX : Simple X) : ∃ r : ℝ, 0 < r ∧ ribbonScalarDim ℂ (twist ζ) X = (r : ℂ) := by
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  obtain ⟨g, hg⟩ := (simpleClassEquiv ℂ (mulAbelianCocycles₃.toCocycle ζ)).surjective
    (SimpleClass.mk X)
  exact ⟨1, one_pos, by
    rw [← ribbonScalarDim_eq_of_iso ℂ _ e, ← hg, ribbonScalarDim_twist_out, Complex.ofReal_one]⟩

/-- The pointed model of super vector spaces, with the ribbon structure of its cocycle, is
super-modular: every simple object has dimension `1`, all objects are transparent, and
the model is braided equivalent to the category of super vector spaces. -/
theorem isSuperModular_sVec :
    IsSuperModular (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)))
      (twist (sVecCocycle ℂ)) :=
  ⟨isPremodular_twist _, exists_pos_eq_ribbonScalarDim_twist _,
    (isBraidedEquivalent_mugerCenter ℂ _ fun _ => by rw [mugerCenter_sVec]; trivial).trans
      isBraidedEquivalent_sVec⟩

variable {G : Type} [CommGroup G] [Finite G] {ζ : mulAbelianCocycles₃ G ℂˣ}
  [IsUnitaryAbelianCocycle ζ]

/-- A pointed model in which the elements `g` of the radical of the double braiding pairing
have `c g g = 1` is not super-modular: it has no transparent fermion. -/
theorem not_isSuperModular_of_braid_self_eq_one
    (hζ : ∀ g : G, (∀ h : G, ζ.1.2 g h * ζ.1.2 h g = 1) → ζ.1.2 g g = 1)
    (θ : 𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle ζ)) ≅ 𝟭 _) :
    ¬ IsSuperModular (VecG ℂ (mulAbelianCocycles₃.toCocycle ζ)) θ := by
  intro h
  obtain ⟨X, hX, hβ, he, -⟩ := h.exists_fermion
  exact not_exists_transparent_fermion two_ne_zero hζ ⟨X, hX, hβ, he⟩

/-- A pointed model with non-degenerate double braiding is not super-modular: its only
transparent objects have all their basis vectors in degree `1`, so none of them is a
fermion. -/
theorem not_isSuperModular_of_nondegenerate
    (hζ : ∀ g : G, (∀ h : G, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1)
    (θ : 𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle ζ)) ≅ 𝟭 _) :
    ¬ IsSuperModular (VecG ℂ (mulAbelianCocycles₃.toCocycle ζ)) θ :=
  not_isSuperModular_of_braid_self_eq_one (fun g hg => by rw [hζ g hg, ζ.2.quad_one]) θ

/-- The toric code model is not super-modular. -/
theorem not_isSuperModular_toric
    (θ : 𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))) ≅ 𝟭 _) :
    ¬ IsSuperModular (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))) θ :=
  not_isSuperModular_of_nondegenerate (toricCocycle_nondegenerate two_ne_zero) θ

/-- A trivially braided pointed model is not super-modular: all its objects are transparent
but none is a fermion. -/
theorem not_isSuperModular_one
    (θ : 𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G ℂˣ))) ≅ 𝟭 _) :
    ¬ IsSuperModular
      (VecG ℂ (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G ℂˣ))) θ :=
  not_isSuperModular_of_braid_self_eq_one (fun _ _ => rfl) θ

end SuperModular

section SVecToric

/-- The product of super vector spaces and the toric code is super-modular: its transparent
objects are those of the first factor. It is strictly larger than its Müger centre. -/
theorem isSuperModular_sVecToric :
    IsSuperModular (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecToricCocycle ℂ)))
      (twist (sVecToricCocycle ℂ)) := by
  have := pushforward_sVecToSVecToric_full ℂ
  exact ⟨isPremodular_twist _, exists_pos_eq_ribbonScalarDim_twist _,
    ((isBraidedEquivalent_mugerCenter_of_essImage ℂ
      (pushforward (sVecToSVecToric ℂ).toCocycleHom)
      (essImage_sVecToSVecToric ℂ two_ne_zero)).symm).trans isBraidedEquivalent_sVec⟩

/-- The product of super vector spaces and the toric code is not braided equivalent to the
category of super vector spaces: it has an object that is not transparent. -/
theorem not_isBraidedEquivalent_sVecToric_sVec :
    ¬ IsBraidedEquivalent ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecToricCocycle ℂ)))
      SVec.1 := by
  rintro ⟨F, _, ⟨_, _, _, _, _⟩, _⟩
  refine not_mugerCenter_sVecToric_single ℂ two_ne_zero (mugerCenter_of_map F ?_)
  rw [SVec.mugerCenter_eq_top]
  trivial

end SVecToric

section SVecRep

variable (k : Type*) [CommRing k]

/-- The abelian 3-cocycle of the product of super vector spaces and the representations of
`ℤ/2`: `ℤ/2 × ℤ/2` with trivial associator and braiding `(-1)^(a a')` on the pair `(a, b)`,
`(a', b')`. -/
def sVecRepCocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) kˣ :=
  signCocycle k (fun p q => p.1 * q.1) (fun a b x => add_mul a.1 b.1 x.1)
    (fun x a b => mul_add x.1 a.1 b.1)

variable {k}

/-- The braiding scalars of the product of super vector spaces and the representations of
`ℤ/2`. -/
theorem sVecRepCocycle_braid (p q : Multiplicative (ZMod 2 × ZMod 2)) :
    (sVecRepCocycle k).1.2 p q = zsign k (p.toAdd.1 * q.toAdd.1) := rfl

/-- The double braiding scalars of the product of super vector spaces and the representations
of `ℤ/2` are all `1`. -/
theorem sVecRepCocycle_pairing (p q : Multiplicative (ZMod 2 × ZMod 2)) :
    (sVecRepCocycle k).1.2 p q * (sVecRepCocycle k).1.2 q p = 1 := by
  rw [sVecRepCocycle, signCocycle_pairing, mul_comm q.toAdd.1, CharTwo.add_self_eq_zero,
    zsign_zero]

variable (k)

/-- Every object of the product of super vector spaces and the representations of `ℤ/2` is
transparent. -/
theorem mugerCenter_sVecRep :
    mugerCenter (VecG k (mulAbelianCocycles₃.toCocycle (sVecRepCocycle k))) = ⊤ := by
  ext X
  simp only [Pi.top_apply, Prop.top_eq_true, iff_true]
  exact (mugerCenter_iff X).2 fun _ _ => sVecRepCocycle_pairing _ _

/-- The abelian 3-cocycle of the product of super vector spaces and the representations of
`ℤ/2` has values of absolute value one. -/
instance isUnitaryAbelianCocycle_sVecRepCocycle :
    IsUnitaryAbelianCocycle (sVecRepCocycle ℂ) :=
  isUnitaryAbelianCocycle_signCocycle _ _ _

/-- In the product of super vector spaces and the representations of `ℤ/2`, the line of
degree `(1, 0)` is a transparent fermion: its self-braiding is `-𝟙`, its tensor square is the
unit object, and it is not isomorphic to the unit object. -/
theorem exists_fermion_sVecRep :
    ∃ X : VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecRepCocycle ℂ)),
      mugerCenter _ X ∧ (β_ X X).hom = -𝟙 (X ⊗ X) ∧ Nonempty (X ⊗ X ≅ 𝟙_ _) ∧
        ¬ Nonempty (X ≅ 𝟙_ _) := by
  refine ⟨single ℂ _ (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)), ?_, ?_, ?_, ?_⟩
  · rw [mugerCenter_sVecRep]
    trivial
  · apply hom_ext
    rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
    rw [mat_braiding_hom, if_pos rfl, mat_neg_apply, mat_id_apply_self]
    change ((zsign ℂ ((1 : ZMod 2) * 1) : ℂˣ) : ℂ) = -1
    rw [mul_one, zsign_one]
    rfl
  · exact ⟨(nonempty_single_tensor_single_iso _ _).some ≪≫ Iso.refl _⟩
  · rintro ⟨e⟩
    have h1 := single_iso_iff.1 ⟨e ≪≫ nonempty_unit_iso_single.some⟩
    exact absurd (congrArg (fun p : Multiplicative (ZMod 2 × ZMod 2) => p.toAdd.1) h1)
      (by decide)

/-- The Müger centre of the product of super vector spaces and the representations of `ℤ/2`
has four classes of simple objects. -/
theorem rank_mugerCenter_sVecRep :
    rank (mugerCenter
      (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecRepCocycle ℂ)))).FullSubcategory = 4 := by
  obtain ⟨F, _, ⟨_, _, _, _, _⟩, _⟩ := isBraidedEquivalent_mugerCenter ℂ
    (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecRepCocycle ℂ)))
    fun _ => by rw [mugerCenter_sVecRep]; trivial
  rw [rank_eq_of_equivalence F.asEquivalence, rank_eq, Nat.card_eq_fintype_card]
  rfl

/-- The product of super vector spaces and the representations of `ℤ/2` is not super-modular:
its Müger centre has four classes of simple objects, not two. -/
theorem not_isSuperModular_sVecRep
    (θ : 𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecRepCocycle ℂ))) ≅ 𝟭 _) :
    ¬ IsSuperModular (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecRepCocycle ℂ))) θ := fun h =>
  absurd (h.rank_mugerCenter.symm.trans rank_mugerCenter_sVecRep) (by decide)

end SVecRep

section Cyclic25

/-- The embedding `j ↦ 5 m j`, for `m = 1` or `m = 2`, is a minimal extension: the lines of
degrees `5 j` are the only ones that centralize all of them. -/
theorem isMinimalExtension_rep5To25 {m : ZMod 25} (hm : m = 1 ∨ m = 2) :
    IsMinimalExtension (pushforward (rep5To25 m).toCocycleHom) where
  isFusion := inferInstance
  hasTrivialMugerCenter := isUnitaryModular_cyclic25.hasTrivialMugerCenter
  additive := inferInstance
  linear := inferInstance
  full := pushforward_full _ (rep5To25_injective hm)
  faithful := inferInstance
  centralizer_map_mugerCenter := centralizer_map_mugerCenter_rep5To25 hm

end Cyclic25

/-! ### The first factor of the Deligne square of super vector spaces -/

section Square

/-- The functor `c ↦ c ⊠ 𝟙` into the Deligne square of super vector spaces is isomorphic to
the embedding of the first factor. -/
noncomputable def sVecSqTUnitIso :
    Functor.prod' (𝟭 SVecModel) ((Functor.const SVecModel).obj (𝟙_ SVecModel)) ⋙ sVecSqT ≅
      pushforward sVecSqFst.toCocycleHom :=
  prodCompTensorUnitIso (pushforward sVecSqFst.toCocycleHom) (pushforward sVecSqSnd.toCocycleHom)

/-- The external product of the lines `δ_a` and `δ_b` is the line `δ_(a, b)` of the Deligne
square of super vector spaces. -/
noncomputable def sVecSqTSingleIso (a b : ZMod 2) :
    sVecSqT.obj (single ℂ _ (Multiplicative.ofAdd a), single ℂ _ (Multiplicative.ofAdd b)) ≅
      single ℂ (mulAbelianCocycles₃.toCocycle sVecSqCocycle) (Multiplicative.ofAdd (a, b)) :=
  monoIso
    (X := sVecSqT.obj (single ℂ _ (Multiplicative.ofAdd a), single ℂ _ (Multiplicative.ofAdd b)))
    (Y := single ℂ (mulAbelianCocycles₃.toCocycle sVecSqCocycle) (Multiplicative.ofAdd (a, b)))
    (Equiv.prodPUnit PUnit)
    (fun _ => congrArg Multiplicative.ofAdd (Prod.ext (add_zero a).symm (zero_add b).symm))
    (fun _ => 1)

/-- Any two objects of the Deligne square of super vector spaces centralize each other: the
square is a symmetric category. -/
theorem centralize_sVecSq (X Y : SVecSq) : Centralize X Y := by
  rw [centralize_iff]
  intro i j
  have h : ∀ p q : ZMod 2 × ZMod 2,
      (p.1 * q.1 + p.2 * q.2) + (q.1 * p.1 + q.2 * p.2) = 0 := by
    intro p q
    rw [mul_comm q.1, mul_comm q.2]
    exact CharTwo.add_self_eq_zero _
  refine (signCocycle_pairing _ _ _ _ _).trans ?_
  rw [h]
  exact zsign_zero ℂ

end Square

end VecG

end TensorCat
