/-
Double braidings that are scalar multiples of the identity.
-/
import Canon.Lemmas.TensorCat.HasFusionRules
import Canon.Lemmas.TensorCat.MugerCenterSimple
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Scalar double braidings

In a linear braided monoidal category the double braiding `c_{Y,X} ∘ c_{X,Y}` of an object `X`
with `Y` may be a scalar multiple of the identity of `X ⊗ Y`; this is so whenever `X ⊗ Y` is
simple, for instance when `X` is invertible and `Y` is simple.  The scalar is multiplicative in
`Y` and passes to direct summands.

* `TensorCat.doubleBraiding_tensor_right_of_smul`: the scalars multiply on `Y₁ ⊗ Y₂`.
* `TensorCat.doubleBraiding_of_retract_of_smul`: a retract of `Y` has the scalar of `Y`.
* `TensorCat.RealisesFusionRules.exists_doubleBraiding_eq_smul`: in a braided fusion category that
  realises fusion rules `N`, a label `z` whose products with all labelled objects are simple has
  a scalar `m a` for every label `a`, with `m 0 = 1` and `m c = m a * m b` whenever `c` occurs
  in the product of `a` and `b`.
* `TensorCat.RealisesFusionRules.mugerCenter_of_forall_centralize`: an object that centralizes all
  the labelled objects is transparent.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory

universe w v u t

section Scalar

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]

omit [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The double braiding is natural in its second argument. -/
theorem doubleBraiding_naturality_right (X : C) {Y Y' : C} (f : Y ⟶ Y') :
    X ◁ f ≫ (β_ X Y').hom ≫ (β_ Y' X).hom = (β_ X Y).hom ≫ (β_ Y X).hom ≫ X ◁ f := by
  rw [braiding_naturality_right_assoc, braiding_naturality_left]

/-- If the double braidings of `X` with `Y₁` and with `Y₂` are the scalars `a` and `b`, the
double braiding of `X` with `Y₁ ⊗ Y₂` is the scalar `a * b`. -/
theorem doubleBraiding_tensor_right_of_smul {X Y₁ Y₂ : C} {a b : k}
    (h₁ : (β_ X Y₁).hom ≫ (β_ Y₁ X).hom = a • 𝟙 (X ⊗ Y₁))
    (h₂ : (β_ X Y₂).hom ≫ (β_ Y₂ X).hom = b • 𝟙 (X ⊗ Y₂)) :
    (β_ X (Y₁ ⊗ Y₂)).hom ≫ (β_ (Y₁ ⊗ Y₂) X).hom = (a * b) • 𝟙 (X ⊗ (Y₁ ⊗ Y₂)) := by
  rw [braiding_tensor_right_hom, braiding_tensor_left_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, h₂]
  simp only [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, h₁]
  rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Iso.inv_hom_id, smul_smul, mul_comm]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- If the double braiding of `X` with `Y` is the scalar `a`, so is the double braiding of
`X` with a retract of `Y`. -/
theorem doubleBraiding_of_retract_of_smul {X Y Y' : C} {a : k} (r : Retract Y' Y)
    (h : (β_ X Y).hom ≫ (β_ Y X).hom = a • 𝟙 (X ⊗ Y)) :
    (β_ X Y').hom ≫ (β_ Y' X).hom = a • 𝟙 (X ⊗ Y') := by
  have h1 : (β_ X Y').hom ≫ (β_ Y' X).hom =
      (β_ X Y').hom ≫ (β_ Y' X).hom ≫ X ◁ (r.i ≫ r.r) := by
    rw [r.retract]
    simp
  rw [h1, whiskerLeft_comp, ← Category.assoc, ← Category.assoc, Category.assoc (β_ X Y').hom,
    ← doubleBraiding_naturality_right, Category.assoc, Category.assoc, reassoc_of% h]
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, ← whiskerLeft_comp, r.retract,
    whiskerLeft_id]

end Scalar

namespace RealisesFusionRules

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C] {ι : Type t} [Zero ι]
  {N : ι → ι → ι → ℕ} {L : ι → C}

/-- In a braided fusion category that realises the fusion rules `N`, let `z` be a label whose
products `L z ⊗ L a` are all simple.  Then the double braiding of `L z` with each `L a` is a
scalar `m a`, the scalar of the unit label is `1`, and `m c = m a * m b` whenever the label
`c` occurs in the product of `a` and `b`. -/
theorem exists_doubleBraiding_eq_smul (h : RealisesFusionRules k N L) (z : ι)
    (hz : ∀ a, Simple (L z ⊗ L a)) :
    ∃ m : ι → k,
      (∀ a, (β_ (L z) (L a)).hom ≫ (β_ (L a) (L z)).hom = m a • 𝟙 (L z ⊗ L a)) ∧
        m 0 = 1 ∧ ∀ a b c, N a b c ≠ 0 → m c = m a * m b := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsLocallyFinite.hasKernels k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have hex : ∀ a, ∃ c : k, c • 𝟙 (L z ⊗ L a) = (β_ (L z) (L a)).hom ≫ (β_ (L a) (L z)).hom :=
    fun a => have := hz a; endomorphism_simple_eq_smul_id k _
  choose m hm using hex
  have hinj : ∀ a (x y : k), x • 𝟙 (L z ⊗ L a) = y • 𝟙 (L z ⊗ L a) → x = y := by
    intro a x y hxy
    have := hz a
    by_contra hne
    have h0 : (x - y) • 𝟙 (L z ⊗ L a) = 0 := by rw [sub_smul, hxy, sub_self]
    rcases smul_eq_zero.1 h0 with h1 | h1
    · exact hne (sub_eq_zero.1 h1)
    · exact id_nonzero _ h1
  refine ⟨m, fun a => (hm a).symm, ?_, fun a b c hc => ?_⟩
  · obtain ⟨e⟩ := h.unit_iso
    have h1 : Centralize (L z) (L 0) := (centralize_unit_right (L z)).of_iso_right e.symm
    refine hinj 0 _ _ ?_
    rw [hm 0, one_smul]
    exact h1
  · obtain ⟨n, c', b', ⟨hb⟩, ⟨e⟩, hcount⟩ := h.exists_bicone a b
    have hj : ∃ j, c' j = c := by
      by_contra hne
      have : IsEmpty {j // c' j = c} := ⟨fun j => hne ⟨j.1, j.2⟩⟩
      exact hc ((hcount c).symm.trans (Nat.card_of_isEmpty))
    obtain ⟨j, rfl⟩ := hj
    have r : Retract (L (c' j)) (L a ⊗ L b) :=
      ⟨b'.ι j ≫ e.inv, e.hom ≫ b'.π j, by simp⟩
    exact hinj _ _ _ ((hm (c' j)).trans (doubleBraiding_of_retract_of_smul r
      (doubleBraiding_tensor_right_of_smul (hm a).symm (hm b).symm)))

omit [IsAlgClosed k] in
/-- In a braided fusion category that realises fusion rules, an object that centralizes all
the labelled objects is transparent. -/
theorem mugerCenter_of_forall_centralize (h : RealisesFusionRules k N L) (X : C)
    (hX : ∀ a, Centralize X (L a)) : mugerCenter C X := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  rw [mugerCenter_iff]
  intro Y
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k Y
  have h1 : ∀ j, Centralize (S j) X := fun j => by
    obtain ⟨a, ⟨f⟩⟩ := h.exists_iso (S j) (hX := hS j)
    exact ((hX a).of_iso_right f.symm).symm
  exact ((Centralize.of_isBilimit hb h1).of_iso_left e.symm).symm

end RealisesFusionRules

end TensorCat
