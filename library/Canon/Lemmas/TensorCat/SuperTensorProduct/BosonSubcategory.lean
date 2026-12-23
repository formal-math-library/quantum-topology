import Canon.Lemmas.Checks.TannakianPart
import Canon.Lemmas.SemisimpleAbelian.FullSubcategory
import Canon.Lemmas.TensorCat.SuperTensorProduct.SimpleSpan
import Canon.Lemmas.TensorCat.SuperTensorProduct.SoleBoson
import Canon.Lemmas.TensorCat.WittGroup.SuperPresentation

/-!
# The Tannakian subcategory of a boson of order two

An object `X` of a braided fusion category that is its own inverse, is not the unit and braids
trivially with itself spans a Tannakian fusion subcategory. For each embedding of the
representations of a finite group with this image, the functions on the group go to an algebra
`𝟙 ⊕ X`.

* `TensorCat.IsBosonSubcategory k X S`: the simple objects of the fusion subcategory `S` are `𝟙` and
  `X`.
* `TensorCat.exists_isBosonSubcategory`, `TensorCat.IsBosonSubcategory.isTannakian`,
  `TensorCat.IsBosonSubcategory.nonempty_unitPlus`
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace TensorCat

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {B : Type u} [Category.{v} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B] [IsFusion k B]

/-- A braided fusion category with a sole boson is Tannakian. -/
theorem IsSoleBoson.isTannakian {p : B} (h : IsSoleBoson p) : IsTannakian k B := by
  let G := ULift.{w} ℤˣ
  have := fdRep_isFusion k G
  exact FurtherTheory.isTannakian_of_isBraidedEquivalent k
    (h.isBraidedEquivalent (isSoleBoson_characterLine (k := k) two_ne_zero MulEquiv.ulift))
    ⟨G, inferInstance, inferInstance, .refl, inferInstanceAs (𝟭 _).Braided,
      inferInstanceAs ((𝟭 (FDRep k G)).Linear k)⟩

/-- If the representations of a finite group have a sole boson, the group has order two. -/
theorem IsSoleBoson.natCard_eq_two {G : Type w} [Group G] [Finite G] [IsFusion k (FDRep k G)]
    {p : FDRep k G} (h : IsSoleBoson p) : Nat.card G = 2 := by
  let H := ULift.{w} ℤˣ
  have := fdRep_isFusion k H
  obtain ⟨F, _, hF, _⟩ :=
    h.isBraidedEquivalent (k := k)
      (isSoleBoson_characterLine (k := k) (K := H) two_ne_zero MulEquiv.ulift)
  have h₁ := FPdimCat_eq_of_isTensorEquivalent k ⟨F, inferInstance, hF, inferInstance⟩
  rw [Checks.TannakianPart.FPdimCat_fdRep, Checks.TannakianPart.FPdimCat_fdRep] at h₁
  have h₂ : Nat.card G = Nat.card H := by exact_mod_cast h₁
  rw [h₂]
  simp [H]

/-- The fusion subcategory whose simple objects are the unit and a boson of order two. -/
structure IsBosonSubcategory (k : Type w) [Field k] {B : Type u} [Category.{v} B] [Preadditive B]
    [Linear k B] [MonoidalCategory B] [BraidedCategory B] [IsFusion k B] (X : B)
    (S : ObjectProperty B) : Prop where
  isFusionSubcategory : IsFusionSubcategory k S
  square : Nonempty (X ⊗ X ≅ 𝟙_ B)
  isEmpty_iso : IsEmpty (X ≅ 𝟙_ B)
  braiding : (β_ X X).hom = 𝟙 (X ⊗ X)
  prop_iff (Z : B) : Simple Z → (S Z ↔ Nonempty (Z ≅ 𝟙_ B) ∨ Nonempty (Z ≅ X))

omit [CharZero k] in
/-- A boson of order two gives a fusion subcategory. -/
theorem exists_isBosonSubcategory {X : B} (s : X ⊗ X ≅ 𝟙_ B) (hX : IsEmpty (X ≅ 𝟙_ B))
    (hβ : (β_ X X).hom = 𝟙 (X ⊗ X)) : ∃ S, IsBosonSubcategory k X S := by
  have := IsFusion.simple_unit k B
  have := simple_of_tensor_self_iso_unit k s
  let Q : ObjectProperty B := fun Z => Nonempty (Z ≅ 𝟙_ B) ∨ Nonempty (Z ≅ X)
  have hQ : Q.IsClosedUnderIsomorphisms :=
    ⟨fun i h => h.imp (·.map (i.symm ≪≫ ·)) (·.map (i.symm ≪≫ ·))⟩
  have hQs {Z : B} (h : Q Z) : Simple Z := by
    obtain ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩ := h
    exacts [Simple.of_iso i, Simple.of_iso i]
  obtain ⟨S, hS, hSs⟩ := exists_isFusionSubcategory_of_simples k Q (.inl ⟨.refl _⟩)
    fun Y Z _ _ hY hZ => by
      have h : Q (Y ⊗ Z) := by
        obtain ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩ := hY
        · exact Q.prop_of_iso ((i ⊗ᵢ .refl Z) ≪≫ λ_ Z).symm hZ
        · obtain ⟨⟨j⟩⟩ | ⟨⟨j⟩⟩ := hZ
          exacts [.inr ⟨(i ⊗ᵢ j) ≪≫ ρ_ X⟩, .inl ⟨(i ⊗ᵢ j) ≪≫ s⟩]
      exact ⟨hQs h, h⟩
  exact ⟨S, hS, ⟨s⟩, hX, hβ, hSs⟩

namespace IsBosonSubcategory

variable {X : B} {S : ObjectProperty B}

omit [CharZero k] in
theorem prop (h : IsBosonSubcategory k X S) : S X :=
  (h.prop_iff X (simple_of_tensor_self_iso_unit k h.square.some)).2 (.inr ⟨.refl X⟩)

omit [CharZero k] in
theorem isSoleBoson (h : IsBosonSubcategory k X S) [S.IsMonoidal] :
    IsSoleBoson (⟨X, h.prop⟩ : S.FullSubcategory) := by
  have := h.isFusionSubcategory
  have := IsFusionSubcategory.isThickMonoidal k S
  have hs (Z : S.FullSubcategory) : Simple Z ↔ Simple Z.obj :=
    SemisimpleAbelian.simple_fullSubcategory_iff (k := k) S Z
  refine ⟨(hs _).2 (simple_of_tensor_self_iso_unit k h.square.some),
    ⟨fun i => h.isEmpty_iso.false (S.ι.mapIso i)⟩, h.square.map S.isoMk,
    ObjectProperty.hom_ext _ h.braiding, fun Z hZ => ?_⟩
  exact ((h.prop_iff _ ((hs Z).1 hZ)).1 Z.property).imp (·.map S.isoMk) (·.map S.isoMk)

/-- The subcategory is Tannakian. -/
theorem isTannakian (h : IsBosonSubcategory k X S) [S.IsMonoidal] :
    IsTannakian k S.FullSubcategory := by
  have := h.isFusionSubcategory
  have := IsFusionSubcategory.isThickMonoidal k S
  have : IsFusion k S.FullSubcategory := IsThickMonoidal.isFusion_fullSubcategory k S
  exact h.isSoleBoson.isTannakian

open scoped Obj in
open GroupTheoretical in
/-- The functions on a group whose representations are the subcategory. -/
theorem nonempty_unitPlus (h : IsBosonSubcategory k X S) {G : Type w} [Group G] [Finite G]
    (F : FDRep k G ⥤ B) [F.Braided] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
    (hF : F.essImage = S) : Nonempty (UnitPlus X (F.obj (funRep k G))) := by
  have := fdRep_isFusion k G
  obtain ⟨p, ⟨i⟩⟩ : F.essImage X := hF ▸ h.prop
  have hu {Z : FDRep k G} (j : F.obj Z ≅ 𝟙_ B) : Nonempty (Z ≅ 𝟙_ (FDRep k G)) :=
    ⟨F.preimageIso (j ≪≫ Functor.Monoidal.εIso F)⟩
  obtain ⟨t⟩ : Nonempty (p ⊗ p ≅ 𝟙_ (FDRep k G)) :=
    hu ((Functor.Monoidal.μIso F p p).symm ≪≫ (i ⊗ᵢ i) ≪≫ h.square.some)
  have hp : IsSoleBoson p := by
    refine ⟨simple_of_tensor_self_iso_unit k t, ⟨fun j => h.isEmpty_iso.false
      (i.symm ≪≫ F.mapIso j ≪≫ (Functor.Monoidal.εIso F).symm)⟩, ⟨t⟩, ?_, fun Z hZ => ?_⟩
    · have := IsFusion.simple_unit k (FDRep k G)
      have := IsFusion.simple_unit k B
      have : Simple (p ⊗ p) := Simple.of_iso t
      have : Simple (X ⊗ X) := Simple.of_iso h.square.some
      obtain ⟨s, hs⟩ :=
        IsLocallyFinite.exists_eq_smul_id_of_simple k _ ‹Simple (p ⊗ p)› (β_ p p).hom
      have h₁ := braiding_self_eq_smul_of_iso i (map_braiding_self_eq_smul F hs)
      rw [h.braiding, ← one_smul k (𝟙 _), smul_smul] at h₁
      have h₂ := smul_left_injective k (id_nonzero (X ⊗ X)) h₁
      rw [hs, ← mul_one s, ← h₂, one_smul]
    · have hZ' := simple_map_of_fullyFaithful k F Z
      obtain ⟨⟨j⟩⟩ | ⟨⟨j⟩⟩ := (h.prop_iff _ hZ').1 (hF ▸ F.obj_mem_essImage Z)
      · exact .inl (hu j)
      · exact .inr ⟨F.preimageIso (j ≪≫ i.symm)⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e : G ≃* ℤˣ := mulEquivOfPrimeCardEq hp.natCard_eq_two (by simp)
  have he := isSoleBoson_characterLine (k := k) two_ne_zero e
  obtain ⟨j⟩ := (hp.iso_of_simple _ he.simple).resolve_left (not_nonempty_iff.2 he.isEmpty_iso)
  exact ⟨(((funUnitPlus e two_ne_zero).ofIso j).map F).ofIso i⟩

end IsBosonSubcategory

end TensorCat
