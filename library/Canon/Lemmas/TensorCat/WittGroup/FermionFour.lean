import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.Lemmas.TensorCat.IsingBraiding
import Canon.Lemmas.TensorCat.IsingDimension
import Canon.Lemmas.TensorCat.PointedEquivalence
import Canon.Lemmas.TensorCat.WittGroup.CenterLagrangian
import Canon.Lemmas.TensorCat.WittGroup.ClassGroup
import Canon.Lemmas.TensorCat.WittGroup.LagrangianCenter
import Canon.Lemmas.TensorCat.WittGroup.PointedFour
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Witt classes of non-degenerate categories of dimension four with a fermion

A non-degenerate braided fusion category of Frobenius–Perron dimension four with a fermion is
pointed, with an eighth root of unity `ω` as invariant, or Ising.

* `TensorCat.NondegenerateBraidedFusionCat.HasPointedInvariant C ω`: `C` is pointed of dimension
  four with a fermion, and another non-trivial simple object braids with itself by `ω`.
* `TensorCat.NondegenerateBraidedFusionCat.exists_hasPointedInvariant`: every eighth root of
  unity occurs.
* `TensorCat.NondegenerateBraidedFusionCat.wittClass_eq_of_hasPointedInvariant`: the class
  depends on `ω` only; `wittClass_eq_one_iff_of_hasPointedInvariant`: it is neutral exactly for
  `ω = 1`.
-/

open CategoryTheory MonoidalCategory

universe v

noncomputable section

namespace TensorCat

namespace NondegenerateBraidedFusionCat

attribute [local instance] category preadditive linear monoidalCategory braidedCategory
  isFusion_obj monoidalPreadditive_obj monoidalLinear_obj

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
  {C D : NondegenerateBraidedFusionCat.{v, v} k}

/-- The category has dimension four and an object of square one braiding with itself by `-1`. -/
def IsFermionFour (C : NondegenerateBraidedFusionCat.{v, v} k) : Prop :=
  FPdimCat k C.Obj = 4 ∧
    ∃ f : C.Obj, Nonempty (f ⊗ f ≅ 𝟙_ C.Obj) ∧ (β_ f f).hom = -𝟙 (f ⊗ f)

/-- The category is pointed of dimension four with a fermion, and a simple object other than the
unit and the fermion braids with itself by `ω`. -/
def HasPointedInvariant (C : NondegenerateBraidedFusionCat.{v, v} k) (ω : kˣ) : Prop :=
  IsPointed C.Obj ∧ FPdimCat k C.Obj = 4 ∧ ∃ f a : C.Obj, Nonempty (f ⊗ f ≅ 𝟙_ C.Obj) ∧
    (β_ f f).hom = -𝟙 (f ⊗ f) ∧ Simple a ∧ IsEmpty (a ≅ 𝟙_ C.Obj) ∧ IsEmpty (a ≅ f) ∧
    (β_ a a).hom = (ω : k) • 𝟙 (a ⊗ a)

omit [CharZero k] in
/-- A category with a pointed invariant has dimension four and a fermion. -/
theorem HasPointedInvariant.isFermionFour {ω : kˣ} (h : HasPointedInvariant C ω) :
    IsFermionFour C := by
  obtain ⟨-, h4, f, a, hff, hβ, -⟩ := h
  exact ⟨h4, f, hff, hβ⟩

/-- A pointed category of dimension four with a fermion has an invariant. -/
theorem IsFermionFour.exists_hasPointedInvariant (h : IsFermionFour C) (hP : IsPointed C.Obj) :
    ∃ ω : kˣ, ω ^ 8 = 1 ∧ HasPointedInvariant C ω := by
  obtain ⟨h4, f, hff, hβ⟩ := h
  obtain ⟨a, ω, ha, ha1, haf, h8, hω, -⟩ :=
    PointedFour.exists_invariant hP (hasTrivialMugerCenter_obj C) h4 hff hβ
  exact ⟨ω, h8, hP, h4, f, a, hff, hβ, ha, ha1, haf, hω a ha ha1 haf⟩

omit [CharZero k] in
/-- A category of dimension four with a fermion is pointed or Ising. -/
theorem IsFermionFour.isPointed_or_isIsingBraided (h : IsFermionFour C) :
    IsPointed C.Obj ∨ IsIsingBraided k C.Obj :=
  (em (IsPointed C.Obj)).imp_right fun hP => ⟨h.1, hP⟩

/-- An Ising braided category has dimension four and a fermion. -/
theorem isFermionFour_of_isIsingBraided (h : IsIsingBraided k C.Obj) : IsFermionFour C := by
  obtain ⟨-, δ, X, hδ, hX, hδ1, hall, hδδ, hδX, hXδ, hb⟩ :=
    exists_ising_rules_of_FPdimCat_eq_four k h.1 h.2
  have hX1 : IsEmpty (X ≅ 𝟙_ C.Obj) := ⟨fun e => h.2 fun Y hY => by
    rcases hall Y hY with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩
    · exact IsInvertible.unit.of_iso i.symm
    · exact (IsInvertible.of_tensorIso hδδ.some hδδ.some).of_iso i.symm
    · exact IsInvertible.unit.of_iso (e.symm ≪≫ i.symm)⟩
  have hXδ' : IsEmpty (X ≅ δ) := ⟨fun e => h.2 fun Y hY => by
    rcases hall Y hY with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩
    · exact IsInvertible.unit.of_iso i.symm
    · exact (IsInvertible.of_tensorIso hδδ.some hδδ.some).of_iso i.symm
    · exact (IsInvertible.of_tensorIso hδδ.some hδδ.some).of_iso (e.symm ≪≫ i.symm)⟩
  obtain ⟨hβ, -⟩ := exists_isingBraidingScalars k hδ hX hδ1 hX1 hXδ' hall hδδ hδX hXδ hb
  exact ⟨h.1, δ, hδδ, by rw [hβ, neg_one_smul]⟩

/-- The invariant is an eighth root of unity. -/
theorem HasPointedInvariant.pow_eight {ω : kˣ} (h : HasPointedInvariant C ω) : ω ^ 8 = 1 := by
  obtain ⟨hP, h4, f, a, hff, hβ, ha, ha1, haf, hω⟩ := h
  obtain ⟨-, ω', -, -, -, h8, hω', -⟩ :=
    PointedFour.exists_invariant hP (hasTrivialMugerCenter_obj C) h4 hff hβ
  have : Simple (a ⊗ a) := (hP a ha).simple_tensor_left k a
  suffices ω = ω' by rw [this]; exact h8
  exact Units.ext (smul_left_injective k (id_nonzero (a ⊗ a))
    (hω.symm.trans (hω' a ha ha1 haf)))

/-- **Every eighth root of unity is an invariant.** -/
theorem exists_hasPointedInvariant (ω : kˣ) (hω : ω ^ 8 = 1) :
    ∃ C : NondegenerateBraidedFusionCat.{v, v} k, HasPointedInvariant C ω := by
  obtain ⟨G, _, _, ζ, f, a, hF, hP, hM, h4, ⟨e⟩, hβ, ha, ha1, haf, hω'⟩ :=
    PointedFour.exists_of_pow_eight ω hω
  obtain ⟨C, F, hB, hT, hE⟩ := exists_nondegenerateBraidedFusionCat_isBraidedEquivalent k _ hM
  have hTE : IsTensorEquivalent k _ C.Obj := ⟨F, inferInstance, hT, hE⟩
  have := hT.additive
  have := hT.linear
  refine ⟨C, IsPointed.of_isTensorEquivalent' hTE hP,
    by rw [← FPdimCat_eq_of_isTensorEquivalent k hTE, h4], F.obj f, F.obj a,
    ⟨Functor.Monoidal.μIso F f f ≪≫ F.mapIso e ≪≫ (Functor.Monoidal.εIso F).symm⟩, ?_,
    simple_obj F a, ⟨fun i => ha1.false (F.preimageIso
      (i ≪≫ Functor.Monoidal.εIso F))⟩, ⟨fun i => haf.false (F.preimageIso i)⟩,
    map_braiding_self_eq_smul F hω'⟩
  rw [map_braiding_self_eq_smul F (s := (-1 : k)) (by rw [hβ, neg_one_smul]), neg_one_smul]

/-- **The class depends on the invariant only.** -/
theorem wittClass_eq_of_hasPointedInvariant {ω : kˣ} (hC : HasPointedInvariant C ω)
    (hD : HasPointedInvariant D ω) : wittClass C = wittClass D := by
  obtain ⟨hP, h4, f, a, hff, hβ, ha, ha1, haf, hω⟩ := hC
  obtain ⟨hP', h4', f', a', hff', hβ', ha', ha1', haf', hω'⟩ := hD
  exact wittClass_eq_of_isBraidedEquivalent (PointedFour.isBraidedEquivalent_of_invariant_eq hP
    (hasTrivialMugerCenter_obj C) h4 hff hβ ha1 haf hP' (hasTrivialMugerCenter_obj D) h4' hff' hβ'
    ha1' haf' hω hω')

/-- **The class is neutral exactly for the invariant `1`.** -/
theorem wittClass_eq_one_iff_of_hasPointedInvariant {ω : kˣ} (hC : HasPointedInvariant C ω) :
    wittClass C = 1 ↔ ω = 1 := by
  obtain ⟨hP, h4, f, a, hff, hβ, ha, ha1, haf, hω⟩ := hC
  rw [wittClass_eq_one_iff, isCenter_iff_isFusionCenter]
  constructor
  · rintro ⟨A, _, _, _, _, _, _, hA, hE⟩
    obtain ⟨B, _, hB, hdim⟩ := exists_condensable_FPdim_sq_eq_of_center k hE
    exact Units.ext (PointedFour.eq_one_of_isCondensable hP (hasTrivialMugerCenter_obj C) h4 hff
      hβ ha1 haf hω hB (hdim.trans h4))
  · rintro rfl
    rw [Units.val_one, one_smul] at hω
    obtain ⟨A, _, _, hA, hdim⟩ := PointedFour.exists_isCondensable hP
      (hasTrivialMugerCenter_obj C) h4 hff hβ ha1 haf hω
    obtain ⟨hF, hE⟩ :=
      ProjMod.isBraidedEquivalent_drinfeldCenter k (hasTrivialMugerCenter_obj C) hA hdim
    exact ⟨ProjMod A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, hF, hE⟩

end NondegenerateBraidedFusionCat

end TensorCat
