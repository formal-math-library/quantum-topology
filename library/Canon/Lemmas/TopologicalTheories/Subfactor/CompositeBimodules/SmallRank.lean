import Canon.Lemmas.Semisimple.FrobeniusClass
import Canon.Lemmas.Semisimple.HaagerupFusionIso
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Self-adjoint objects of small dimension

Let `K` be a monoidal Schur class with a dimension: a real function on its members that is
additive, multiplicative, positive and `1` on the unit object
(`FarTopology.Subfactor.IsDimensionClass`). A member of `K` is self-adjoint when tensoring with it
on either side satisfies Frobenius reciprocity.

A self-adjoint member of dimension below `2` has only scalar endomorphisms: a summand of
dimension `d` has `1 ≤ d` or leaves a complement of dimension at least `1 / d`, and
`d + 1 / d ≥ 2`. Hence a self-adjoint object `g` of dimension one has `g ⊗ g ≅ 𝟙`, and a
self-adjoint object `τ` with dimension `δ < 2`, `δ ^ 2 = δ + 1` and a non-zero map `τ ⊗ τ ⟶ τ`
has `τ ⊗ τ ≅ 𝟙 ⊞ τ`.

## Main definitions

* `FarTopology.Subfactor.IsDimensionClass`: a monoidal Schur class with a dimension.
* `FarTopology.Subfactor.IsSelfAdjoint`: Frobenius reciprocity on both sides.

## Main results

* `FarTopology.Subfactor.IsDimensionClass.finrank_end_eq_one`
* `FarTopology.Subfactor.IsDimensionClass.exists_complement`
* `FarTopology.Subfactor.IsDimensionClass.nonempty_tensor_self_iso_unit`
* `FarTopology.Subfactor.IsDimensionClass.nonempty_tensor_self_iso_unit_biprod`
-/

open CategoryTheory Limits MonoidalCategory Module
open CategoryTheory.HaagerupCount (whiskerLeftBiprodIso biprodWhiskerRightIso)

universe v u

namespace FarTopology.Subfactor

variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [HasBinaryBiproducts C]

/-- A monoidal Schur class `K` in which every non-zero member contains one with one-dimensional
endomorphisms, with a dimension `d` on its members that is invariant under isomorphisms,
additive on direct sums, multiplicative on tensor products, `1` on the unit object and positive
on the non-zero members. -/
structure IsDimensionClass (K : ObjectProperty C) (d : C → ℝ) : Prop
    extends K.IsSchurClass k where
  /-- The class contains the unit object. -/
  prop_unit : K (𝟙_ C)
  /-- The class is closed under tensor products. -/
  prop_tensor : ∀ {A B : C}, K A → K B → K (A ⊗ B)
  /-- The endomorphisms of the unit object are the scalars. -/
  finrank_end_unit : finrank k (𝟙_ C ⟶ 𝟙_ C) = 1
  /-- A non-zero member receives a map from a member with one-dimensional endomorphisms. -/
  exists_summand : ∀ {Z : C}, K Z → ¬ IsZero Z →
    ∃ T, K T ∧ finrank k (T ⟶ T) = 1 ∧ finrank k (T ⟶ Z) ≠ 0
  /-- Isomorphic members have the same dimension. -/
  dim_iso : ∀ {A B : C}, K A → (A ≅ B) → d A = d B
  /-- The dimension is additive. -/
  dim_biprod : ∀ {A B : C}, K A → K B → d (A ⊞ B) = d A + d B
  /-- The dimension is multiplicative. -/
  dim_tensor : ∀ {A B : C}, K A → K B → d (A ⊗ B) = d A * d B
  /-- The dimension of the unit object. -/
  dim_unit : d (𝟙_ C) = 1
  /-- The dimension is non-negative. -/
  dim_nonneg : ∀ {A : C}, K A → 0 ≤ d A
  /-- A member of dimension zero is zero. -/
  isZero_of_dim_eq_zero : ∀ {A : C}, K A → d A = 0 → IsZero A

/-- Tensoring with `X` on either side satisfies Frobenius reciprocity on the class `K`. -/
structure IsSelfAdjoint (K : ObjectProperty C) (X : C) : Prop where
  /-- The object is a member. -/
  prop : K X
  /-- Reciprocity on the right. -/
  finrank_tensorRight : ∀ {A B : C}, K A → K B →
    finrank k (A ⊗ X ⟶ B) = finrank k (A ⟶ B ⊗ X)
  /-- Reciprocity on the left. -/
  finrank_tensorLeft : ∀ {A B : C}, K A → K B →
    finrank k (X ⊗ A ⟶ B) = finrank k (A ⟶ X ⊗ B)

variable {k} {K : ObjectProperty C} {d : C → ℝ}

namespace IsSelfAdjoint

variable {X Y : C}

/-- Self-adjointness passes along isomorphisms. -/
theorem of_iso (hK : K.IsSchurClass k) (h : IsSelfAdjoint k K X) (e : X ≅ Y) :
    IsSelfAdjoint k K Y where
  prop := hK.prop_of_iso e h.prop
  finrank_tensorRight {A B} hA hB := by
    rw [ObjectProperty.IsSchurClass.finrank_hom_congr (whiskerLeftIso A e.symm) (Iso.refl B),
      h.finrank_tensorRight hA hB]
    exact ObjectProperty.IsSchurClass.finrank_hom_congr (Iso.refl A) (whiskerLeftIso B e)
  finrank_tensorLeft {A B} hA hB := by
    rw [ObjectProperty.IsSchurClass.finrank_hom_congr (whiskerRightIso e.symm A) (Iso.refl B),
      h.finrank_tensorLeft hA hB]
    exact ObjectProperty.IsSchurClass.finrank_hom_congr (Iso.refl A) (whiskerRightIso e B)

/-- The square of a self-adjoint object is self-adjoint. -/
theorem tensor_self (hK : IsDimensionClass k K d) (h : IsSelfAdjoint k K X) :
    IsSelfAdjoint k K (X ⊗ X) where
  prop := hK.prop_tensor h.prop h.prop
  finrank_tensorRight {A B} hA hB := by
    rw [ObjectProperty.IsSchurClass.finrank_hom_congr (α_ A X X).symm (Iso.refl B),
      h.finrank_tensorRight (hK.prop_tensor hA h.prop) hB,
      h.finrank_tensorRight hA (hK.prop_tensor hB h.prop)]
    exact ObjectProperty.IsSchurClass.finrank_hom_congr (Iso.refl A) (α_ B X X)
  finrank_tensorLeft {A B} hA hB := by
    rw [ObjectProperty.IsSchurClass.finrank_hom_congr (α_ X X A) (Iso.refl B),
      h.finrank_tensorLeft (hK.prop_tensor h.prop hA) hB,
      h.finrank_tensorLeft hA (hK.prop_tensor h.prop hB)]
    exact ObjectProperty.IsSchurClass.finrank_hom_congr (Iso.refl A) (α_ X X B).symm

/-- The dimension of the morphisms from the unit object to the tensor product with `X`. -/
theorem finrank_unit_hom_tensor (hK : IsDimensionClass k K d) (h : IsSelfAdjoint k K X)
    (hY : K Y) : finrank k (𝟙_ C ⟶ Y ⊗ X) = finrank k (X ⟶ Y) := by
  rw [← h.finrank_tensorRight hK.prop_unit hY]
  exact ObjectProperty.IsSchurClass.finrank_hom_congr (λ_ X) (Iso.refl Y)

variable [MonoidalPreadditive C]

/-- The complement of the unit object in a self-adjoint object is self-adjoint. -/
theorem of_iso_unit_biprod (hK : IsDimensionClass k K d) (h : IsSelfAdjoint k K X) (hY : K Y)
    (e : X ≅ 𝟙_ C ⊞ Y) : IsSelfAdjoint k K Y where
  prop := hY
  finrank_tensorRight {A B} hA hB := by
    have e1 := h.finrank_tensorRight hA hB
    rw [ObjectProperty.IsSchurClass.finrank_hom_congr (whiskerLeftIso A e ≪≫
        whiskerLeftBiprodIso A (𝟙_ C) Y) (Iso.refl B),
      ObjectProperty.IsSchurClass.finrank_hom_congr (Iso.refl A) (whiskerLeftIso B e ≪≫
        whiskerLeftBiprodIso B (𝟙_ C) Y),
      hK.toIsSchurClass.finrank_biprod_hom (hK.prop_tensor hA hK.prop_unit)
        (hK.prop_tensor hA hY) hB,
      hK.toIsSchurClass.finrank_hom_biprod (hK.prop_tensor hB hK.prop_unit)
        (hK.prop_tensor hB hY) hA,
      ObjectProperty.IsSchurClass.finrank_hom_congr (ρ_ A) (Iso.refl B),
      ObjectProperty.IsSchurClass.finrank_hom_congr (Iso.refl A) (ρ_ B)] at e1
    exact Nat.add_left_cancel e1
  finrank_tensorLeft {A B} hA hB := by
    have e1 := h.finrank_tensorLeft hA hB
    rw [ObjectProperty.IsSchurClass.finrank_hom_congr (whiskerRightIso e A ≪≫
        biprodWhiskerRightIso (𝟙_ C) Y A) (Iso.refl B),
      ObjectProperty.IsSchurClass.finrank_hom_congr (Iso.refl A) (whiskerRightIso e B ≪≫
        biprodWhiskerRightIso (𝟙_ C) Y B),
      hK.toIsSchurClass.finrank_biprod_hom (hK.prop_tensor hK.prop_unit hA)
        (hK.prop_tensor hY hA) hB,
      hK.toIsSchurClass.finrank_hom_biprod (hK.prop_tensor hK.prop_unit hB)
        (hK.prop_tensor hY hB) hA,
      ObjectProperty.IsSchurClass.finrank_hom_congr (λ_ A) (Iso.refl B),
      ObjectProperty.IsSchurClass.finrank_hom_congr (Iso.refl A) (λ_ B)] at e1
    exact Nat.add_left_cancel e1

end IsSelfAdjoint

namespace IsDimensionClass

variable (hK : IsDimensionClass k K d)

include hK

/-- A member with one-dimensional endomorphisms has a dimension at most that of any member into
which it maps. -/
theorem dim_le {T Z : C} (hT : K T) (hZ : K Z) (h1 : finrank k (T ⟶ T) = 1)
    (h : finrank k (T ⟶ Z) ≠ 0) : d T ≤ d Z := by
  obtain ⟨Z', hZ', ⟨e⟩⟩ := hK.exists_iso_biprod hT hZ h1 h
  rw [hK.dim_iso hZ e, hK.dim_biprod hT hZ']
  linarith [hK.dim_nonneg hZ']

variable [MonoidalPreadditive C]

/-- **A self-adjoint member of dimension below two has only scalar endomorphisms.** -/
theorem finrank_end_eq_one {R : C} (hR : IsSelfAdjoint k K R) (h0 : ¬ IsZero R) (h2 : d R < 2) :
    finrank k (R ⟶ R) = 1 := by
  obtain ⟨T, hT, hT1, hTR⟩ := hK.exists_summand hR.prop h0
  obtain ⟨R', hR', ⟨e⟩⟩ := hK.exists_iso_biprod hT hR.prop hT1 hTR
  by_cases hz : IsZero R'
  · rw [ObjectProperty.IsSchurClass.finrank_hom_congr (e ≪≫ (isoBiprodZero hz).symm)
      (e ≪≫ (isoBiprodZero hz).symm), hT1]
  exfalso
  have hd : d R = d T + d R' := by rw [hK.dim_iso hR.prop e, hK.dim_biprod hT hR']
  have hTpos : 0 < d T := (hK.dim_nonneg hT).lt_of_ne fun h0' => by
    have hz' := hK.isZero_of_dim_eq_zero hT h0'.symm
    have : Subsingleton (T ⟶ T) := ⟨fun f g => hz'.eq_of_src f g⟩
    rw [finrank_zero_of_subsingleton] at hT1
    exact zero_ne_one hT1
  -- a summand of dimension at least one for every summand
  have key : ∀ {S : C}, K S → finrank k (S ⟶ S) = 1 → finrank k (S ⟶ R) ≠ 0 → 1 ≤ d S := by
    intro S hS hS1 hSR
    obtain ⟨S', hS', ⟨e'⟩⟩ := hK.exists_iso_biprod hS hR.prop hS1 hSR
    have h1 : finrank k (𝟙_ C ⟶ R ⊗ S) ≠ 0 := by
      rw [← hR.finrank_tensorLeft hK.prop_unit hS,
        ObjectProperty.IsSchurClass.finrank_hom_congr (ρ_ R) (Iso.refl S),
        hK.finrank_comm hR.prop hS]
      exact hSR
    rw [ObjectProperty.IsSchurClass.finrank_hom_congr (Iso.refl (𝟙_ C))
      (whiskerRightIso e' S ≪≫ biprodWhiskerRightIso S S' S),
      hK.toIsSchurClass.finrank_hom_biprod (hK.prop_tensor hS hS) (hK.prop_tensor hS' hS)
        hK.prop_unit] at h1
    have hSS : d R = d S + d S' := by rw [hK.dim_iso hR.prop e', hK.dim_biprod hS hS']
    have hSn := hK.dim_nonneg hS
    by_cases h : finrank k (𝟙_ C ⟶ S ⊗ S) = 0
    · have h2' : (1 : ℝ) ≤ d S' * d S := by
        rw [← hK.dim_tensor hS' hS, ← hK.dim_unit]
        exact hK.dim_le hK.prop_unit (hK.prop_tensor hS' hS) hK.finrank_end_unit (by omega)
      exfalso
      nlinarith [sq_nonneg (d S - 1), hK.dim_nonneg hS']
    · have h2' : (1 : ℝ) ≤ d S * d S := by
        rw [← hK.dim_tensor hS hS, ← hK.dim_unit]
        exact hK.dim_le hK.prop_unit (hK.prop_tensor hS hS) hK.finrank_end_unit h
      nlinarith
  obtain ⟨S, hS, hS1, hSR'⟩ := hK.exists_summand hR' hz
  have hSR : finrank k (S ⟶ R) ≠ 0 := by
    rw [ObjectProperty.IsSchurClass.finrank_hom_congr (Iso.refl S) e,
      hK.toIsSchurClass.finrank_hom_biprod hT hR' hS]
    omega
  linarith [key hT hT1 hTR, key hS hS1 hSR, hK.dim_le hS hR' hS1 hSR']

/-- **The complement of the unit object.** A self-adjoint member `X` into which the unit object
maps in one way is `𝟙 ⊞ R` with `R` self-adjoint, without maps from the unit object, of
dimension one less. -/
theorem exists_complement {X : C} (hX : IsSelfAdjoint k K X)
    (h1 : finrank k (𝟙_ C ⟶ X) = 1) :
    ∃ R : C, IsSelfAdjoint k K R ∧ Nonempty (X ≅ 𝟙_ C ⊞ R) ∧
      finrank k (𝟙_ C ⟶ R) = 0 ∧ d R = d X - 1 := by
  obtain ⟨R, hR, ⟨e⟩⟩ :=
    hK.exists_iso_biprod hK.prop_unit hX.prop hK.finrank_end_unit (by omega)
  refine ⟨R, hX.of_iso_unit_biprod hK hR e, ⟨e⟩, ?_, ?_⟩
  · rw [ObjectProperty.IsSchurClass.finrank_hom_congr (Iso.refl (𝟙_ C)) e,
      hK.toIsSchurClass.finrank_hom_biprod hK.prop_unit hR hK.prop_unit,
      hK.finrank_end_unit] at h1
    omega
  · rw [hK.dim_iso hX.prop e, hK.dim_biprod hK.prop_unit hR, hK.dim_unit]
    ring

omit [MonoidalPreadditive C] in
/-- A member of positive dimension is not zero. -/
theorem not_isZero {R : C} (hR : K R) (h : 0 < d R) : ¬ IsZero R := fun hz => by
  have e : R ≅ R ⊞ R :=
    hz.iso ((IsZero.iff_id_eq_zero _).2 (biprod.hom_ext _ _ (hz.eq_of_tgt _ _) (hz.eq_of_tgt _ _)))
  have h1 := hK.dim_iso hR e
  rw [hK.dim_biprod hR hR] at h1
  linarith

/-- **A self-adjoint object of dimension one squares to the unit object.** -/
theorem nonempty_tensor_self_iso_unit {g : C} (hg : IsSelfAdjoint k K g) (hd : d g = 1) :
    Nonempty (g ⊗ g ≅ 𝟙_ C) := by
  have hgg := hK.prop_tensor hg.prop hg.prop
  have h1 : finrank k (𝟙_ C ⟶ g ⊗ g) ≠ 0 := by
    rw [hg.finrank_unit_hom_tensor hK hg.prop,
      hK.finrank_end_eq_one hg (hK.not_isZero hg.prop (by linarith)) (by linarith)]
    exact one_ne_zero
  obtain ⟨Z, hZ, ⟨e⟩⟩ := hK.exists_iso_biprod hK.prop_unit hgg hK.finrank_end_unit h1
  have h := hK.dim_iso hgg e
  rw [hK.dim_biprod hK.prop_unit hZ, hK.dim_tensor hg.prop hg.prop, hd, hK.dim_unit] at h
  exact ⟨e ≪≫ (isoBiprodZero (hK.isZero_of_dim_eq_zero hZ (by linarith))).symm⟩

/-- **The golden rule.** A self-adjoint object `τ` of dimension `δ`, `0 < δ < 2`,
`δ ^ 2 = δ + 1`, without maps from the unit object and with a non-zero map `τ ⊗ τ ⟶ τ`, squares
to `𝟙 ⊞ τ`. -/
theorem nonempty_tensor_self_iso_unit_biprod {τ : C} (hτ : IsSelfAdjoint k K τ) (hpos : 0 < d τ)
    (h2 : d τ < 2) (hgold : d τ * d τ = d τ + 1) (h1τ : finrank k (𝟙_ C ⟶ τ) = 0)
    (hmul : finrank k (τ ⊗ τ ⟶ τ) ≠ 0) : Nonempty (τ ⊗ τ ≅ 𝟙_ C ⊞ τ) := by
  have hττ := hK.prop_tensor hτ.prop hτ.prop
  have hend := hK.finrank_end_eq_one hτ (hK.not_isZero hτ.prop hpos) h2
  obtain ⟨R, hR, ⟨e⟩, -, hdR⟩ := hK.exists_complement (hτ.tensor_self hK)
    (by rw [hτ.finrank_unit_hom_tensor hK hτ.prop, hend])
  rw [hK.dim_tensor hτ.prop hτ.prop, hgold, add_sub_cancel_right] at hdR
  have hRend := hK.finrank_end_eq_one hR (hK.not_isZero hR.prop (by linarith)) (by linarith)
  rw [ObjectProperty.IsSchurClass.finrank_hom_congr e (Iso.refl τ),
    hK.toIsSchurClass.finrank_biprod_hom hK.prop_unit hR.prop hτ.prop, h1τ, zero_add] at hmul
  obtain ⟨i⟩ := hK.toIsSchurClass.nonempty_iso_of_finrank_ne_zero hR.prop hτ.prop hRend hend hmul
  exact ⟨e ≪≫ biprod.mapIso (Iso.refl _) i⟩

end IsDimensionClass

end FarTopology.Subfactor
