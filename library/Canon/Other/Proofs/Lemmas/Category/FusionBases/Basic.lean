import Canon.Other.Proofs.Category.FusionSymbols
import Canon.Other.Proofs.Lemmas.Category.Split.Semisimple
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Bases of the fusion spaces of a multiplicity-free semisimple category

Let a linear monoidal category be split by objects `obj x` indexed by labels, such that `obj z`
occurs once in `obj x ⊗ obj y` for `z ∈ fusion x y` and does not occur otherwise. A choice of
inclusions `obj z ⟶ obj x ⊗ obj y` with the projections dual to them turns the associator into
6j-symbols. These vanish outside the fusion rules and are the coefficients in the expansion of
the associator.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe v u w

variable (k : Type*) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- Bases of the fusion spaces: a splitting family of objects indexed by labels, the one at `unit`
isomorphic to the unit object, with an inclusion and a projection for each allowed summand `z` of
`x ⊗ y`, normalised at the unit. -/
structure FusionBases {L : Type w} (fusion : L → L → Finset L) (unit : L) where
  /-- The simple objects. -/
  obj : L → C
  /-- The inclusion of the summand `z` of `x ⊗ y`. -/
  incl : ∀ x y z, obj z ⟶ obj x ⊗ obj y
  /-- The projection to the summand `z` of `x ⊗ y`. -/
  proj : ∀ x y z, obj x ⊗ obj y ⟶ obj z
  isSplittingFamily : IsSplittingFamily k obj
  incl_proj : ∀ x y z, z ∈ fusion x y → incl x y z ≫ proj x y z = 𝟙 _
  total : ∀ x y, ∑ z ∈ fusion x y, proj x y z ≫ incl x y z = 𝟙 _
  /-- The object at `unit` is the unit object. -/
  unitIso : obj unit ≅ 𝟙_ C
  incl_unit_left : ∀ x, incl unit x x ≫ unitIso.hom ▷ obj x ≫ (λ_ (obj x)).hom = 𝟙 _
  incl_unit_right : ∀ x, incl x unit x ≫ obj x ◁ unitIso.hom ≫ (ρ_ (obj x)).hom = 𝟙 _

namespace IsSplittingFamily

variable {k C} {L : Type w} {s : L → C} (h : IsSplittingFamily k s)

/-- The scalar of an endomorphism of a member of a splitting family. -/
noncomputable def coeff {i : L} (f : s i ⟶ s i) : k :=
  (h.exists_smul i f).choose

omit [MonoidalCategory C] in
theorem coeff_smul_id {i : L} (f : s i ⟶ s i) : h.coeff f • 𝟙 (s i) = f :=
  (h.exists_smul i f).choose_spec.symm

omit [MonoidalCategory C] in
include h in
theorem eq_of_smul_id_eq {i : L} {a b : k} (he : a • 𝟙 (s i) = b • 𝟙 (s i)) : a = b :=
  smul_left_injective k (h.id_ne_zero i) he

omit [MonoidalCategory C] in
theorem coeff_eq {i : L} {f : s i ⟶ s i} {c : k} (hf : f = c • 𝟙 (s i)) : h.coeff f = c :=
  h.eq_of_smul_id_eq ((h.coeff_smul_id f).trans hf)

omit [MonoidalCategory C] in
@[simp]
theorem coeff_zero {i : L} : h.coeff (0 : s i ⟶ s i) = 0 :=
  h.coeff_eq (zero_smul k _).symm

end IsSplittingFamily

namespace FusionBases

variable {k C} {L : Type w} {fusion : L → L → Finset L} {unit : L}
  (B : FusionBases k C fusion unit)

theorem incl_proj_of_ne (x y : L) {z z' : L} (hz : z ≠ z') :
    B.incl x y z ≫ B.proj x y z' = 0 :=
  B.isSplittingFamily.eq_zero z z' hz _

theorem incl_eq_zero {x y z : L} (hz : z ∉ fusion x y) : B.incl x y z = 0 := by
  rw [← Category.comp_id (B.incl x y z), ← B.total x y, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun z' hz' => ?_
  rw [← Category.assoc, B.incl_proj_of_ne x y (fun e => hz (by rwa [e])), zero_comp]

variable [MonoidalPreadditive C]

/-- The composite embedding of `w` into `(x ⊗ y) ⊗ z` through the summand `p` of `x ⊗ y`. -/
def inclLeft (x y z w p : L) : B.obj w ⟶ (B.obj x ⊗ B.obj y) ⊗ B.obj z :=
  B.incl p z w ≫ B.incl x y p ▷ B.obj z

/-- The composite embedding of `w` into `x ⊗ (y ⊗ z)` through the summand `q` of `y ⊗ z`. -/
def inclRight (x y z w q : L) : B.obj w ⟶ B.obj x ⊗ B.obj y ⊗ B.obj z :=
  B.incl x q w ≫ B.obj x ◁ B.incl y z q

/-- The projection of `x ⊗ (y ⊗ z)` to `w` through the summand `q` of `y ⊗ z`. -/
def projRight (x y z w q : L) : B.obj x ⊗ B.obj y ⊗ B.obj z ⟶ B.obj w :=
  B.obj x ◁ B.proj y z q ≫ B.proj x q w

omit [MonoidalPreadditive C] in
theorem inclRight_projRight {x y z w q : L} (hq : q ∈ fusion y z) (hw : w ∈ fusion x q) :
    B.inclRight x y z w q ≫ B.projRight x y z w q = 𝟙 _ := by
  simp [inclRight, projRight, ← whiskerLeft_comp_assoc, B.incl_proj y z q hq,
    B.incl_proj x q w hw]

theorem inclRight_projRight_of_ne (x y z w : L) {q q' : L} (hq : q ≠ q') :
    B.inclRight x y z w q ≫ B.projRight x y z w q' = 0 := by
  simp [inclRight, projRight, ← whiskerLeft_comp_assoc, B.incl_proj_of_ne y z hq]

theorem inclRight_eq_zero {x y z w q : L} (h : ¬(q ∈ fusion y z ∧ w ∈ fusion x q)) :
    B.inclRight x y z w q = 0 := by
  rw [inclRight]
  rcases not_and_or.1 h with h | h <;> simp [B.incl_eq_zero h]

theorem inclLeft_eq_zero {x y z w p : L} (h : ¬(p ∈ fusion x y ∧ w ∈ fusion p z)) :
    B.inclLeft x y z w p = 0 := by
  rw [inclLeft]
  rcases not_and_or.1 h with h | h <;> simp [B.incl_eq_zero h]

theorem total_right (x y z : L) :
    ∑ q ∈ fusion y z, ∑ w ∈ fusion x q, B.projRight x y z w q ≫ B.inclRight x y z w q = 𝟙 _ := by
  calc _ = ∑ q ∈ fusion y z, B.obj x ◁ B.proj y z q ≫
        (∑ w ∈ fusion x q, B.proj x q w ≫ B.incl x q w) ≫ B.obj x ◁ B.incl y z q := by
        simp [projRight, inclRight, Preadditive.sum_comp, Preadditive.comp_sum]
    _ = 𝟙 _ := by
        simp [B.total, ← whiskerLeft_comp, ← whiskerLeft_sum]

open scoped Classical in
/-- The 6j-symbols of the bases: the matrix entries of the associator. -/
noncomputable def symbol (x y z w p q : L) : k :=
  if q ∈ fusion y z ∧ w ∈ fusion x q then
    B.isSplittingFamily.coeff
      (B.inclLeft x y z w p ≫ (α_ _ _ _).hom ≫ B.projRight x y z w q)
  else 0

theorem symbol_eq_zero (x y z w p q : L)
    (h : ¬(p ∈ fusion x y ∧ w ∈ fusion p z ∧ q ∈ fusion y z ∧ w ∈ fusion x q)) :
    B.symbol x y z w p q = 0 := by
  rw [symbol]
  split_ifs with hq
  · rw [B.inclLeft_eq_zero fun hp => h ⟨hp.1, hp.2, hq.1, hq.2⟩, zero_comp,
      IsSplittingFamily.coeff_zero]
  · rfl

omit [MonoidalPreadditive C] in
theorem inclLeft_projRight {x y z w p q : L} (hq : q ∈ fusion y z) (hw : w ∈ fusion x q) :
    B.inclLeft x y z w p ≫ (α_ _ _ _).hom ≫ B.projRight x y z w q =
      B.symbol x y z w p q • 𝟙 _ := by
  rw [symbol, if_pos ⟨hq, hw⟩, IsSplittingFamily.coeff_smul_id]

/-- The associator in the chosen bases. -/
theorem inclLeft_associator (x y z w p : L) :
    B.inclLeft x y z w p ≫ (α_ _ _ _).hom =
      ∑ q ∈ fusion y z, B.symbol x y z w p q • B.inclRight x y z w q := by
  classical
  conv_lhs => rw [← Category.comp_id (B.inclLeft x y z w p ≫ _), ← B.total_right x y z]
  rw [Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Preadditive.comp_sum]
  by_cases hw : w ∈ fusion x q
  · rw [Finset.sum_eq_single w]
    · rw [← Category.assoc, Category.assoc (B.inclLeft x y z w p), B.inclLeft_projRight hq hw,
        Linear.smul_comp, Category.id_comp]
    · intro w' _ hne
      rw [← Category.assoc, B.isSplittingFamily.eq_zero w w' hne.symm
        ((B.inclLeft x y z w p ≫ (α_ _ _ _).hom) ≫ B.projRight x y z w' q), zero_comp]
    · exact fun h => absurd hw h
  · rw [B.inclRight_eq_zero fun h => hw h.2, smul_zero]
    refine Finset.sum_eq_zero fun w' hw' => ?_
    rw [← Category.assoc, B.isSplittingFamily.eq_zero w w' (fun e => hw (by rwa [e]))
      ((B.inclLeft x y z w p ≫ (α_ _ _ _).hom) ≫ B.projRight x y z w' q), zero_comp]

end FusionBases

end Canon
