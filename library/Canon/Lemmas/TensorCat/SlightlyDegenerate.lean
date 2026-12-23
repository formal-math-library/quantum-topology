import Canon.Lemmas.ModularExtension.Basic
import Canon.Lemmas.SemisimpleAbelian.FullSubcategory
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.Equivalence.Simples
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.VecG.SimpleFamily
import Canon.Lemmas.TensorCat.VecG.SuperLine
import Canon.TensorCat.SlightlyDegenerate

/-!
# Slightly degenerate braided fusion categories: first properties

A braided fusion category whose Müger centre is braided equivalent to the category of super
vector spaces has a simple transparent fermion, the only simple transparent object besides the
unit object up to isomorphism; its Müger centre has two classes of simple objects, and, when
`2 ≠ 0` in the ground field, its Müger centre is not trivial.  The property is
invariant under braided equivalence.
-/

universe w v v₁ v₂ u u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory groupCohomology

section Fermion

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

/-- A slightly degenerate braided fusion category has a simple transparent fermion `δ`: a
simple transparent object whose self-braiding is `-𝟙`, with `δ ⊗ δ ≅ 𝟙` and `δ` not
isomorphic to the unit object.  It is the object of the Müger centre that corresponds to the
odd line, and every simple transparent object is isomorphic to the unit object or to `δ`. -/
theorem IsSlightlyDegenerate.exists_simple_fermion (h : IsSlightlyDegenerate k C) :
    ∃ δ : C, mugerCenter C δ ∧ Simple δ ∧ (β_ δ δ).hom = -𝟙 (δ ⊗ δ) ∧
      Nonempty (δ ⊗ δ ≅ 𝟙_ C) ∧ ¬ Nonempty (δ ≅ 𝟙_ C) ∧
      ∀ X : C, mugerCenter C X → Simple X → Nonempty (X ≅ 𝟙_ C) ∨ Nonempty (X ≅ δ) := by
  obtain ⟨F, _, ⟨_, _, _, _, _⟩, _⟩ := h
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  let f : VecG k (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k)) :=
    VecG.single k _ (Multiplicative.ofAdd 1)
  let X' : (mugerCenter C).FullSubcategory := F.objPreimage f
  let e : F.obj X' ≅ f := F.objObjPreimageIso f
  have h1 : (β_ (F.obj X') (F.obj X')).hom = -𝟙 _ :=
    braiding_self_eq_neg_id_of_iso (C := VecG k (mulAbelianCocycles₃.toCocycle
      (VecG.sVecCocycle k))) e (VecG.braiding_single_sVec k)
  have h2 : (β_ X' X').hom = -𝟙 _ := braiding_self_eq_neg_id_of_map (k := k) F h1
  have hs : Simple X' := by
    have : Simple (F.obj X') := @Simple.of_iso _ _ _ _ _ (VecG.single_simple _) e
    exact (simple_obj_iff F X').1 this
  refine ⟨X'.obj, X'.property,
    (SemisimpleAbelian.simple_fullSubcategory_iff k (mugerCenter C) X').1 hs, ?_, ?_, ?_, ?_⟩
  · have h3 := congrArg (mugerCenter C).ι.map h2
    rw [Functor.map_neg, CategoryTheory.Functor.map_id] at h3
    exact h3
  · obtain ⟨t⟩ := VecG.nonempty_single_tensor_single_iso (k := k)
      (ω := mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k)) (Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd 1)
    let i : F.obj (X' ⊗ X') ≅ F.obj (𝟙_ _) :=
      (Functor.Monoidal.μIso F X' X').symm ≪≫ (e ⊗ᵢ e) ≪≫ t ≪≫ Functor.Monoidal.εIso F
    exact ⟨(mugerCenter C).ι.mapIso (F.preimageIso i)⟩
  · rintro ⟨j⟩
    let j' : X' ≅ 𝟙_ _ := (mugerCenter C).ι.preimageIso j
    have h4 : Nonempty (VecG.single k (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k))
        (Multiplicative.ofAdd (1 : ZMod 2)) ≅ VecG.single k _ 1) :=
      ⟨e.symm ≪≫ F.mapIso j' ≪≫ (Functor.Monoidal.εIso F).symm⟩
    exact absurd (congrArg Multiplicative.toAdd (VecG.single_iso_iff.1 h4)) (by decide)
  · intro X hX hXs
    let Y : (mugerCenter C).FullSubcategory := ⟨X, hX⟩
    have hY : Simple Y :=
      (SemisimpleAbelian.simple_fullSubcategory_iff k (mugerCenter C) Y).2 hXs
    obtain ⟨g, ⟨φ⟩, -⟩ := VecG.existsUnique_iso_single_of_simple _ (F.obj Y) (simple_obj F Y)
    have hg : ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by
      decide
    rcases hg g with rfl | rfl
    · exact Or.inl ⟨(mugerCenter C).ι.mapIso (F.preimageIso (φ ≪≫ Functor.Monoidal.εIso F))⟩
    · exact Or.inr ⟨(mugerCenter C).ι.mapIso (F.preimageIso (φ ≪≫ e.symm))⟩

/-- A slightly degenerate braided fusion category has a transparent fermion: a transparent
object `X` whose self-braiding is `-𝟙`, with `X ⊗ X ≅ 𝟙` and `X` not isomorphic to the unit
object. -/
theorem IsSlightlyDegenerate.exists_fermion (h : IsSlightlyDegenerate k C) :
    ∃ X : C, mugerCenter C X ∧ (β_ X X).hom = -𝟙 (X ⊗ X) ∧ Nonempty (X ⊗ X ≅ 𝟙_ C) ∧
      ¬ Nonempty (X ≅ 𝟙_ C) := by
  obtain ⟨δ, hδ, -, hβ, ht, hn, -⟩ := h.exists_simple_fermion
  exact ⟨δ, hδ, hβ, ht, hn⟩

/-- The Müger centre of a slightly degenerate braided fusion category has two classes of
simple objects. -/
theorem IsSlightlyDegenerate.rank_mugerCenter (h : IsSlightlyDegenerate k C) :
    rank (mugerCenter C).FullSubcategory = 2 := by
  obtain ⟨F, _, ⟨_, _, _, _, _⟩, _⟩ := h
  exact (rank_eq_of_equivalence F.asEquivalence).trans (VecG.rank_sVec k)

/-- When `2 ≠ 0` in `k`, a braided fusion category with a transparent object of self-braiding
`-𝟙` whose tensor square is the unit object does not have trivial Müger centre: that object is
not a direct sum of copies of the unit object, on which the self-braiding of a summand is the
identity. -/
theorem not_hasTrivialMugerCenter_of_fermion (h2 : (2 : k) ≠ 0) {X : C} (hX : mugerCenter C X)
    (hβ : (β_ X X).hom = -𝟙 (X ⊗ X)) (t : X ⊗ X ≅ 𝟙_ C) : ¬ HasTrivialMugerCenter C := by
  intro ht
  obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := ht X hX
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have hunit : 𝟙 (𝟙_ C) ≠ 0 := by
    have : Simple (𝟙_ C) := IsFusion.simple_unit k C
    exact id_nonzero _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : 𝟙 b.pt = 0 := by rw [← Limits.IsBilimit.total hb]; simp
    have hX0 : 𝟙 X = 0 := by
      rw [← e.hom_inv_id, ← Category.comp_id e.hom, h0, Limits.comp_zero, Limits.zero_comp]
    apply hunit
    rw [← t.inv_hom_id, ← Category.id_comp t.hom, ← id_tensorHom_id, hX0,
      MonoidalPreadditive.zero_tensor, Limits.zero_comp, Limits.comp_zero]
  · let i : Fin n := ⟨0, hn⟩
    let s : 𝟙_ C ⟶ X := b.ι i ≫ e.inv
    let r : X ⟶ 𝟙_ C := e.hom ≫ b.π i
    have hsr : s ≫ r = 𝟙 _ := by simp [s, r]
    have h1 : (s ⊗ₘ s) ≫ (β_ X X).hom = (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (s ⊗ₘ s) :=
      BraidedCategory.braiding_naturality s s
    have h3 : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 _ := by
      rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
    rw [hβ, h3, Category.id_comp, Preadditive.comp_neg, Category.comp_id] at h1
    have h4 : (s ⊗ₘ s) ≫ (r ⊗ₘ r) = 𝟙 _ := by
      rw [tensorHom_comp_tensorHom, hsr, id_tensorHom_id]
    have hs : s ⊗ₘ s = 0 := by
      have h5 : (2 : k) • (s ⊗ₘ s) = 0 := by
        rw [two_smul]
        nth_rewrite 1 [← h1]
        exact neg_add_cancel _
      exact (smul_eq_zero.1 h5).resolve_left h2
    apply hunit
    rw [← (λ_ (𝟙_ C)).inv_hom_id, ← Category.id_comp (λ_ (𝟙_ C)).hom, ← h4, hs,
      Limits.zero_comp, Limits.zero_comp, Limits.comp_zero]

/-- When `2 ≠ 0` in `k`, a slightly degenerate braided fusion category is degenerate: its
Müger centre is not trivial. -/
theorem IsSlightlyDegenerate.not_hasTrivialMugerCenter (h2 : (2 : k) ≠ 0)
    (h : IsSlightlyDegenerate k C) : ¬ HasTrivialMugerCenter C := by
  obtain ⟨X, hX, hβ, ⟨t⟩, -⟩ := h.exists_fermion
  exact not_hasTrivialMugerCenter_of_fermion h2 hX hβ t

end Fermion

section Equivalence

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {D : Type u₂} [Category.{v₂} D] [Preadditive D]
  [Linear k D] [MonoidalCategory D] [BraidedCategory D]

/-- Braided equivalent categories have braided equivalent Müger centres. -/
theorem IsBraidedEquivalent.mugerCenter (h : IsBraidedEquivalent k C D) :
    IsBraidedEquivalent k (mugerCenter C).FullSubcategory (mugerCenter D).FullSubcategory := by
  obtain ⟨F, _, ⟨_, _, _, _, _⟩, _⟩ := h
  refine isBraidedEquivalent_mugerCenter_of_essImage k ((TensorCat.mugerCenter C).ι ⋙ F) ?_
  ext Y
  constructor
  · rintro ⟨X, ⟨e⟩⟩
    exact (TensorCat.mugerCenter D).prop_of_iso e (mugerCenter_map_of_essSurj F X.property)
  · intro hY
    have hX : TensorCat.mugerCenter C (F.objPreimage Y) :=
      mugerCenter_of_map F
        ((TensorCat.mugerCenter D).prop_of_iso (F.objObjPreimageIso Y).symm hY)
    exact ⟨⟨F.objPreimage Y, hX⟩, ⟨F.objObjPreimageIso Y⟩⟩

/-- Being slightly degenerate is invariant under braided equivalence. -/
theorem IsSlightlyDegenerate.of_isBraidedEquivalent [IsFusion k C] [IsFusion k D]
    (h : IsSlightlyDegenerate k C) (e : IsBraidedEquivalent k C D) :
    IsSlightlyDegenerate k D :=
  e.mugerCenter.symm.trans h

end Equivalence

end TensorCat
