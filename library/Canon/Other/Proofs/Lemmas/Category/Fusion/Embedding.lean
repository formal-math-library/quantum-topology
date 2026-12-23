import Canon.Other.Proofs.Lemmas.Category.Fusion.FPDim
import Canon.Other.Proofs.Lemmas.Category.Modular.BraidedImage
import Canon.Other.Proofs.Lemmas.Category.Modular.SplitFamily

/-!
# Fully faithful monoidal functors between fusion categories

A fully faithful linear monoidal functor between fusion categories carries simple objects to
simple objects, injectively on classes, and preserves multiplicities.
-/

open CategoryTheory MonoidalCategory Module

namespace Canon

universe w v v' u u'

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C] {D : Type u'} [Category.{v'} D] [Abelian D]
  [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D]
  [IsFusionCategory k D] (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Full] [F.Faithful]

include k in
omit [F.Additive] in
/-- A fully faithful linear functor between fusion categories preserves simplicity. -/
theorem simple_obj_of_fullyFaithful (X : C) [Simple X] : Simple (F.obj X) := by
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := D)
  have : HasScalarEnd_o k (F.obj X) := by
    refine ⟨fun a b h => (HasScalarEnd_o.bijective_smul_id (k := k) (X := X)).1 (F.map_injective ?_),
      fun f => ⟨endScalar k (F.preimage f), ?_⟩⟩
    · simpa [F.map_smul] using h
    · change endScalar k (F.preimage f) • 𝟙 (F.obj X) = f
      rw [← F.map_id, ← F.map_smul, endScalar_smul_id, F.map_preimage]
  exact simple_of_hasScalarEnd (k := k) (F.obj X)

variable (k) in
/-- The class of the image of a simple object under a fully faithful linear functor. -/
noncomputable def simpleImage (s : SimpleClass C) : SimpleClass D :=
  haveI := simple_obj_of_fullyFaithful (k := k) F s.rep
  SimpleClass.mk (F.obj s.rep)

omit [F.Additive] in
/-- The representative of the image of a class is the image of the representative. -/
theorem nonempty_simpleImage_rep_iso (s : SimpleClass C) :
    Nonempty ((simpleImage k F s).rep ≅ F.obj s.rep) :=
  haveI := simple_obj_of_fullyFaithful (k := k) F s.rep
  SimpleClass.rep_mk _

omit [F.Additive] in
/-- Classes with the same image are equal. -/
theorem simpleImage_injective : Function.Injective (simpleImage k F) := fun s t h => by
  refine SimpleClass.eq_of_iso (F.preimageIso ?_)
  exact (nonempty_simpleImage_rep_iso F s).some.symm ≪≫ eqToIso (congrArg SimpleClass.rep h) ≪≫
    (nonempty_simpleImage_rep_iso F t).some

/-- Summing over the multiplicities of an image is summing over those of the object. -/
theorem sum_multiplicity_obj [Fintype (SimpleClass C)] [Fintype (SimpleClass D)] {R : Type*}
    [CommSemiring R] (A : C) (g : SimpleClass D → R) :
    ∑ t, (multiplicity k (F.obj A) t : R) * g t =
      ∑ s, (multiplicity k A s : R) * g (simpleImage k F s) := by
  classical
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := C)
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := D)
  simp only [multiplicity_map (k := k) F A, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have := simple_obj_of_fullyFaithful (k := k) F s.rep
  simp only [multiplicity_simple]
  rw [Finset.sum_eq_single (simpleImage k F s)]
  · simp [simpleImage]
  · intro t _ ht
    rw [if_neg fun h => ht h.symm]
    simp
  · simp

/-- A constituent of an image is the image of a class. -/
theorem exists_eq_simpleImage {A : C} {t : SimpleClass D}
    (h : multiplicity k (F.obj A) t ≠ 0) :
    ∃ s, t = simpleImage k F s ∧ multiplicity k A s ≠ 0 := by
  classical
  have := IsMultifusionCategory.finite_simpleClass (C := C) k
  let := Fintype.ofFinite (SimpleClass C)
  have := IsMultifusionCategory.finite_simpleClass (C := D) k
  let := Fintype.ofFinite (SimpleClass D)
  have hsum := sum_multiplicity_obj (k := k) F (R := ℕ) A fun t' => if t' = t then 1 else 0
  simp only [Nat.cast_id, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at hsum
  rw [hsum] at h
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rcases eq_or_ne (simpleImage k F s) t with heq | hne
  · rw [if_pos heq] at hs
    exact ⟨s, heq.symm, hs⟩
  · exact absurd (if_neg hne) hs

variable [F.Monoidal]

omit [F.Additive] in
/-- The unit class goes to the unit class. -/
theorem simpleImage_unitClass : simpleImage k F (unitClass k C) = unitClass k D :=
  SimpleClass.eq_of_iso ((nonempty_simpleImage_rep_iso F _).some ≪≫
    F.mapIso (nonempty_unitClass_iso (k := k)).some ≪≫ (Functor.Monoidal.εIso F).symm ≪≫
      (nonempty_unitClass_iso (k := k)).some.symm)

/-- The image of a dual class is the dual of the image. -/
theorem simpleImage_dualClass (s : SimpleClass C) :
    simpleImage k F (GrothendieckRing.dualClass k s) =
      GrothendieckRing.dualClass k (simpleImage k F s) := by
  classical
  have := IsMultifusionCategory.finite_simpleClass (C := C) k
  let := Fintype.ofFinite (SimpleClass C)
  have := IsMultifusionCategory.finite_simpleClass (C := D) k
  let := Fintype.ofFinite (SimpleClass D)
  set s' := GrothendieckRing.dualClass k s
  have hsum := sum_multiplicity_obj (k := k) F (R := ℕ) (s.rep ⊗ s'.rep) fun t =>
    if t = unitClass k D then 1 else 0
  rw [← simpleImage_unitClass (k := k) F] at hsum
  simp only [Nat.cast_id, (simpleImage_injective (k := k) F).eq_iff, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, multiplicity_unitClass, s'] at hsum
  rw [simpleImage_unitClass (k := k) F, ← multiplicity_congr k
    (((nonempty_simpleImage_rep_iso (k := k) F s).some ⊗ᵢ
      (nonempty_simpleImage_rep_iso (k := k) F s').some) ≪≫
      Functor.Monoidal.μIso F s.rep s'.rep), multiplicity_unitClass] at hsum
  by_contra hne
  rw [if_neg fun h => hne h.symm] at hsum
  exact zero_ne_one hsum

end Canon
