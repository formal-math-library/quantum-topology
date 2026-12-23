/-
Bounded complexes over formal sums as formal sums with a degree on each summand.
-/
import Canon.Algebra.Homology.BoundedHomotopyCategory
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Bounded complexes as matrices

A bounded complex over the category of formal sums is one formal sum, the sum of all its terms,
with a degree on each summand.  Chain maps become matrices of degree `0`, the differential one of
degree `1`, both natural, and so does the sign of the degree.

## Main definitions

* `FoamCat.KirbyComplexes.GradedMat`: formal sums with degrees, all matrices as morphisms.
* `FoamCat.KirbyComplexes.IsOfDegree`: a matrix that raises all degrees by a given amount.
* `FoamCat.KirbyComplexes.Strict`: bounded complexes with chain maps.
* `FoamCat.KirbyComplexes.flat`: the functor, with `differential` and `degreeSign`.
-/

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits

namespace FoamCat.KirbyComplexes

variable (V : Type u) [Category.{v} V] [Preadditive V]

/-- A formal sum with a degree on each of its summands. -/
structure GradedSum where
  /-- The formal sum. -/
  mat : Mat_ V
  /-- The degree of a summand. -/
  deg : mat.ι → ℤ

/-- Formal sums with degrees, with all matrices as morphisms. -/
abbrev GradedMat : Type max u 1 := InducedCategory (Mat_ V) (GradedSum.mat (V := V))

variable {V}

/-- The formal sum of a graded one. -/
abbrev toMat : GradedMat V ⥤ Mat_ V := inducedFunctor _

/-- A matrix raises all degrees by `c`: its other entries vanish. -/
def IsOfDegree {O O' : GradedMat V} (f : O ⟶ O') (c : ℤ) : Prop :=
  ∀ z w, O'.deg w ≠ O.deg z + c → f.hom z w = 0

/-- Identities have degree zero. -/
theorem isOfDegree_id (O : GradedMat V) : IsOfDegree (𝟙 O) 0 := fun z w h =>
  Mat_.id_apply_of_ne _ z w fun e => h (by rw [e, add_zero])

/-- Degrees add up. -/
theorem IsOfDegree.comp {O O' O'' : GradedMat V} {f : O ⟶ O'} {g : O' ⟶ O''} {c c' : ℤ}
    (hf : IsOfDegree f c) (hg : IsOfDegree g c') : IsOfDegree (f ≫ g) (c + c') := by
  intro z u h
  refine Finset.sum_eq_zero fun w _ => ?_
  by_cases hw : O'.deg w = O.deg z + c
  · rw [hg w u (by omega), comp_zero]
  · rw [hf z w hw, zero_comp]

section Complexes

/-- The complex of an object of the homotopy category of bounded complexes. -/
def underlying (X : BoundedHomotopyCategory (Mat_ V)) : CochainComplex (Mat_ V) ℤ :=
  X.obj.as

/-- It is bounded. -/
theorem finite_support (X : BoundedHomotopyCategory (Mat_ V)) :
    {p : ℤ | ¬ IsZero ((underlying X).X p)}.Finite :=
  X.property

variable (V) in
/-- Bounded complexes over formal sums, with chain maps as morphisms. -/
abbrev Strict : Type max u v 1 :=
  InducedCategory (CochainComplex (Mat_ V) ℤ) (underlying (V := V))

/-- The complex of a bounded complex. -/
abbrev cx (X : Strict V) : CochainComplex (Mat_ V) ℤ := underlying X

variable (X : Strict V)

/-- A place of a complex: a degree in which it is not zero and a summand there. -/
abbrev Place : Type :=
  Σ p : {p : ℤ // ¬ IsZero ((cx X).X p)}, ((cx X).X p).ι

/-- A bounded complex is nonzero in finitely many degrees. -/
instance fintype_degrees : Fintype {p : ℤ // ¬ IsZero ((cx X).X p)} :=
  (finite_support X).fintype

/-- The formal sum of all terms of a complex, each summand with its degree. -/
abbrev flatObj : GradedMat V where
  mat :=
    { ι := Place X
      X := fun z => ((cx X).X z.1).X z.2 }
  deg z := z.1

variable {X}

/-- A morphism into a formal sum factors over the places of the degree of that sum, and only
those. -/
theorem sum_place_comp {p : ℤ} {A B : Mat_ V} (M : A ⟶ (cx X).X p) (N : (cx X).X p ⟶ B)
    (a : A.ι) (b : B.ι) :
    (∑ z : (flatObj X).mat.ι, if h : (z.1 : ℤ) = p then
      (M ≫ eqToHom (congrArg (cx X).X h).symm) a z.2 ≫
        (eqToHom (congrArg (cx X).X h) ≫ N) z.2 b else 0) = (M ≫ N) a b := by
  classical
  rw [Fintype.sum_sigma]
  by_cases hp : IsZero ((cx X).X p)
  · rw [hp.eq_of_tgt M 0, zero_comp]
    refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun s _ => ?_
    exact dif_neg fun (h : (q : ℤ) = p) => q.2 (h ▸ hp)
  · rw [Finset.sum_eq_single ⟨p, hp⟩]
    · rw [Mat_.comp_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [dif_pos rfl]
      exact congrArg₂ (· ≫ ·) (congrFun (congrFun (Category.comp_id M) a) s)
        (congrFun (congrFun (Category.id_comp N) s) b)
    · intro q _ hq
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [dif_neg fun h => hq (Subtype.ext h)]
    · exact fun h => absurd (Finset.mem_univ _) h

/-- A family of matrices from the terms of `X` to those of `Y` that are `c` higher, as one
matrix. -/
def flatHom {Y : Strict V} (c : ℤ) (h : ∀ p, (cx X).X p ⟶ (cx Y).X (p + c)) :
    flatObj X ⟶ flatObj Y :=
  InducedCategory.homMk fun z w =>
    if e : ((z.1 : ℤ) + c) = w.1 then (h z.1 ≫ eqToHom (congrArg (cx Y).X e)) z.2 w.2 else 0

/-- Such a family has degree `c`. -/
theorem isOfDegree_flatHom {Y : Strict V} (c : ℤ)
    (h : ∀ p, (cx X).X p ⟶ (cx Y).X (p + c)) : IsOfDegree (flatHom c h) c :=
  fun _ _ e => dif_neg fun e' => e e'.symm

/-- The entries of such a matrix. -/
theorem flatHom_apply {Y : Strict V} (c : ℤ) (h : ∀ p, (cx X).X p ⟶ (cx Y).X (p + c))
    (z : Place X) (w : Place Y) (e : (z.1 : ℤ) + c = w.1) :
    (flatHom c h).hom z w = (h z.1 ≫ eqToHom (congrArg (cx Y).X e)) z.2 w.2 :=
  dif_pos e

/-- Its other entries vanish. -/
theorem flatHom_apply_ne {Y : Strict V} (c : ℤ) (h : ∀ p, (cx X).X p ⟶ (cx Y).X (p + c))
    (z : Place X) (w : Place Y) (e : ¬ (z.1 : ℤ) + c = w.1) : (flatHom c h).hom z w = 0 :=
  dif_neg e

/-- Such families compose degree by degree. -/
theorem flatHom_comp {Y Z : Strict V} (c c' : ℤ) (h : ∀ p, (cx X).X p ⟶ (cx Y).X (p + c))
    (h' : ∀ p, (cx Y).X p ⟶ (cx Z).X (p + c')) :
    flatHom c h ≫ flatHom c' h' = flatHom (c + c') fun p =>
      h p ≫ h' (p + c) ≫ eqToHom (congrArg (cx Z).X (add_assoc p c c')) := by
  refine InducedCategory.hom_ext (Mat_.hom_ext _ _ fun z u => ?_)
  show (∑ w : (flatObj Y).mat.ι,
      (flatHom c h).hom z w ≫ (flatHom c' h').hom w u) = dite _ _ _
  by_cases e : (z.1 : ℤ) + (c + c') = u.1
  · rw [dif_pos e]
    have key : (h z.1 ≫ h' (z.1 + c) ≫ eqToHom (congrArg (cx Z).X (add_assoc _ c c'))) ≫
        eqToHom (congrArg (cx Z).X e) =
          h z.1 ≫ h' (z.1 + c) ≫ eqToHom (congrArg (cx Z).X ((add_assoc _ c c').trans e)) := by
      simp
    rw [key, ← sum_place_comp]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : (w.1 : ℤ) = z.1 + c
    · rw [dif_pos hw]
      refine congrArg₂ (· ≫ ·) (dif_pos hw.symm) (Eq.trans (dif_pos (by omega)) ?_)
      refine congrFun (congrFun ?_ w.2) u.2
      have nat : ∀ {a b : ℤ} (eab : a = b) (ea : a + c' = u.1) (eb : b + c' = u.1),
          h' a ≫ eqToHom (congrArg (cx Z).X ea) =
            eqToHom (congrArg (cx Y).X eab) ≫ h' b ≫ eqToHom (congrArg (cx Z).X eb) := by
        rintro a b rfl ea eb
        simp
      exact nat hw (by omega) (by omega)
    · rw [dif_neg hw]
      exact (congrArg (· ≫ _) (dif_neg fun e' => hw e'.symm)).trans zero_comp
  · rw [dif_neg e]
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases hw : (z.1 : ℤ) + c = w.1
    · exact (congrArg (_ ≫ ·) (dif_neg (by omega))).trans comp_zero
    · exact (congrArg (· ≫ _) (dif_neg hw)).trans zero_comp

/-- The identity family is the identity matrix. -/
theorem flatHom_id : flatHom (X := X) (Y := X) 0
    (fun p => eqToHom (congrArg (cx X).X (add_zero p).symm)) = 𝟙 (flatObj X) := by
  classical
  refine InducedCategory.hom_ext (Mat_.hom_ext _ _ fun z w => ?_)
  show dite _ _ _ = (𝟙 (flatObj X).mat : (flatObj X).mat ⟶ (flatObj X).mat) z w
  obtain ⟨⟨p, hp⟩, a⟩ := z
  obtain ⟨⟨q, hq⟩, b⟩ := w
  by_cases h : p + 0 = q
  · rw [dif_pos h, eqToHom_trans]
    obtain rfl : p = q := by omega
    rw [eqToHom_refl, Mat_.id_apply]
    by_cases hab : a = b
    · subst hab
      simp
    · rw [dif_neg hab, Mat_.id_apply_of_ne _ _ _ fun e => hab (by cases e; rfl)]
  · rw [dif_neg h, Mat_.id_apply_of_ne _ _ _ fun e => h (by
      rw [add_zero]; exact congrArg (fun w => (w.1 : ℤ)) e)]

/-- A chain map as a matrix of degree zero. -/
def flatMap {Y : Strict V} (f : X ⟶ Y) : flatObj X ⟶ flatObj Y :=
  flatHom 0 fun p => f.hom.f p ≫ eqToHom (congrArg (cx Y).X (add_zero p).symm)

/-- The entries of the matrix of a chain map. -/
theorem flatMap_apply {Y : Strict V} (f : X ⟶ Y) (z : Place X) (w : Place Y) :
    (flatMap f).hom z w = if e : (z.1 : ℤ) = w.1 then
      (f.hom.f z.1 ≫ eqToHom (congrArg (cx Y).X e)) z.2 w.2 else 0 := by
  by_cases e : (z.1 : ℤ) = w.1
  · rw [dif_pos e]
    refine (dif_pos (show (z.1 : ℤ) + 0 = w.1 by omega)).trans ?_
    refine congrFun (congrFun ?_ z.2) w.2
    rw [Category.assoc, eqToHom_trans]
  · rw [dif_neg e]
    exact dif_neg (by omega)

variable (V) in
/-- **Complexes as matrices.** -/
def flat : Strict V ⥤ GradedMat V where
  obj := flatObj
  map := flatMap
  map_id X := by
    rw [← flatHom_id]
    exact congrArg (flatHom 0) (funext fun p => by simp)
  map_comp f g := by
    rw [flatMap, flatMap, flatMap, flatHom_comp]
    refine congrArg (flatHom 0) (funext fun p => ?_)
    simp

/-- Chain maps have degree zero. -/
theorem isOfDegree_flat_map {Y : Strict V} (f : X ⟶ Y) : IsOfDegree ((flat V).map f) 0 :=
  show IsOfDegree (flatMap f) 0 from isOfDegree_flatHom 0 _

/-- Sums of families give sums of matrices. -/
theorem flatHom_add {Y : Strict V} (c : ℤ) (h h' : ∀ p, (cx X).X p ⟶ (cx Y).X (p + c)) :
    (flatHom c fun p => h p + h' p).hom = (flatHom c h).hom + (flatHom c h').hom := by
  refine Mat_.hom_ext _ _ fun z w => ?_
  show _ = (flatHom c h).hom z w + (flatHom c h').hom z w
  by_cases e : ((z.1 : ℤ) + c) = w.1
  · rw [flatHom_apply _ _ _ _ e, flatHom_apply _ _ _ _ e, flatHom_apply _ _ _ _ e,
      Preadditive.add_comp]
    rfl
  · rw [flatHom_apply_ne _ _ _ _ e, flatHom_apply_ne _ _ _ _ e, flatHom_apply_ne _ _ _ _ e,
      add_zero]

/-- Families that agree up to the equality of their degrees give the same matrix. -/
theorem flatHom_congr {Y : Strict V} {c c' : ℤ} (hc : c = c')
    (h : ∀ p, (cx X).X p ⟶ (cx Y).X (p + c)) (h' : ∀ p, (cx X).X p ⟶ (cx Y).X (p + c'))
    (H : ∀ p, h p ≫ eqToHom (congrArg (fun n => (cx Y).X (p + n)) hc) = h' p) :
    flatHom c h = flatHom c' h' := by
  subst hc
  exact congrArg (flatHom c) (funext fun p => by simpa using H p)

/-- The differential out of an equal degree. -/
theorem eqToHom_comp_d (Y : Strict V) {a b q : ℤ} (h : a = b) (h' : b + 1 = q) :
    eqToHom (congrArg (cx Y).X h) ≫ (cx Y).d b (b + 1) ≫ eqToHom (congrArg (cx Y).X h') =
      (cx Y).d a (a + 1) ≫
        eqToHom (congrArg (cx Y).X ((congrArg (· + 1) h).trans h')) := by
  subst h
  simp

/-- The zero family gives the zero matrix. -/
theorem flatHom_zero {Y : Strict V} (c : ℤ) :
    (flatHom (X := X) (Y := Y) c fun _ => 0).hom = 0 := by
  refine Mat_.hom_ext _ _ fun z w => ?_
  show (flatHom c fun _ => (0 : _ ⟶ _)).hom z w = 0
  by_cases e : (z.1 : ℤ) + c = w.1
  · rw [flatHom_apply _ _ _ _ e, zero_comp]
    rfl
  · exact flatHom_apply_ne _ _ _ _ e

variable (X) in
/-- The differential as a matrix. -/
def differential : flatObj X ⟶ flatObj X :=
  InducedCategory.homMk fun z w => ((cx X).d z.1 w.1) z.2 w.2

/-- It is the family of differentials. -/
theorem differential_eq : differential X = flatHom 1 fun p => (cx X).d p (p + 1) := by
  refine InducedCategory.hom_ext (Mat_.hom_ext _ _ fun z w => ?_)
  show ((cx X).d z.1 w.1) z.2 w.2 = dite _ _ _
  by_cases e : ((z.1 : ℤ) + 1) = w.1
  · rw [dif_pos e]
    refine congrFun (congrFun ?_ z.2) w.2
    exact (((cx X).d_comp_eqToHom (show (ComplexShape.up ℤ).Rel (z.1 : ℤ) (w.1 : ℤ) from e)
      (rfl : (ComplexShape.up ℤ).Rel (z.1 : ℤ) (z.1 + 1)))).symm
  · rw [dif_neg e, (cx X).shape _ _ e]
    rfl

/-- The differential has degree one. -/
theorem isOfDegree_differential : IsOfDegree (differential X) 1 := by
  rw [differential_eq]
  exact isOfDegree_flatHom 1 _

variable (X) in
/-- The sign of the degree as a matrix. -/
def degreeSign : flatObj X ⟶ flatObj X :=
  InducedCategory.homMk fun z w =>
    ((z.1 : ℤ).negOnePow : ℤ) • (𝟙 (flatObj X).mat : (flatObj X).mat ⟶ _) z w

/-- The sign is a family in degree zero. -/
theorem degreeSign_eq : degreeSign X = flatHom 0 fun p =>
    (p.negOnePow : ℤ) • eqToHom (congrArg (cx X).X (add_zero p).symm) := by
  refine InducedCategory.hom_ext (Mat_.hom_ext _ _ fun z w => ?_)
  show _ • _ = dite _ _ _
  rw [← InducedCategory.id_hom, ← flatHom_id]
  show _ • dite _ _ _ = dite _ _ _
  by_cases e : ((z.1 : ℤ) + 0) = w.1
  · rw [dif_pos e, dif_pos e, Preadditive.zsmul_comp]
    rfl
  · rw [dif_neg e, dif_neg e, smul_zero]

/-- The sign has degree zero. -/
theorem isOfDegree_degreeSign : IsOfDegree (degreeSign X) 0 := by
  rw [degreeSign_eq]
  exact isOfDegree_flatHom 0 _

/-- The differential squares to zero. -/
theorem differential_comp_self : (differential X ≫ differential X).hom = 0 := by
  rw [differential_eq, flatHom_comp]
  simp only [HomologicalComplex.d_comp_d_assoc, zero_comp]
  exact flatHom_zero _

/-- The sign squares to one. -/
theorem degreeSign_comp_self : degreeSign X ≫ degreeSign X = 𝟙 _ := by
  rw [degreeSign_eq, flatHom_comp, ← flatHom_id]
  refine congrArg (flatHom 0) (funext fun p => ?_)
  simp only [add_zero, Preadditive.zsmul_comp, Preadditive.comp_zsmul, eqToHom_trans, smul_smul]
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

/-- A multiple of a family gives the multiple of its matrix. -/
theorem flatHom_zsmul {Y : Strict V} (c n : ℤ) (h : ∀ p, (cx X).X p ⟶ (cx Y).X (p + c)) :
    (flatHom c fun p => n • h p).hom = n • (flatHom c h).hom := by
  refine Mat_.hom_ext _ _ fun z w => ?_
  show _ = n • (flatHom c h).hom z w
  by_cases e : (z.1 : ℤ) + c = w.1
  · rw [flatHom_apply _ _ _ _ e, flatHom_apply _ _ _ _ e, Preadditive.zsmul_comp]
    rfl
  · rw [flatHom_apply_ne _ _ _ _ e, flatHom_apply_ne _ _ _ _ e, smul_zero]

/-- A family of degree `c` changes the sign by that of `c`. -/
theorem flatHom_comp_degreeSign {Y : Strict V} (c : ℤ)
    (h : ∀ p, (cx X).X p ⟶ (cx Y).X (p + c)) :
    (flatHom c h ≫ degreeSign Y).hom =
      (c.negOnePow : ℤ) • (degreeSign X ≫ flatHom c h).hom := by
  rw [degreeSign_eq, degreeSign_eq, flatHom_comp, flatHom_comp, ← flatHom_zsmul]
  refine congrArg InducedCategory.Hom.hom
    (flatHom_congr ((add_zero c).trans (zero_add c).symm) _ _ fun p => ?_)
  have nat : ∀ {a b : ℤ} (hab : a = b),
      eqToHom (congrArg (cx X).X hab) ≫ h b = h a ≫
        eqToHom (congrArg (fun n => (cx Y).X (n + c)) hab) := by
    rintro a b rfl
    simp
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc, eqToHom_trans,
    reassoc_of% (nat (add_zero p).symm), smul_smul, Int.negOnePow_add, Units.val_mul, mul_comm]

/-- The differential changes the sign. -/
theorem differential_comp_degreeSign :
    (differential X ≫ degreeSign X).hom = -(degreeSign X ≫ differential X).hom := by
  rw [differential_eq, flatHom_comp_degreeSign, Int.negOnePow_one, Units.val_neg, Units.val_one,
    neg_one_zsmul]

/-- The differential commutes with chain maps. -/
theorem flatMap_comp_differential {Y : Strict V} (f : X ⟶ Y) :
    flatMap f ≫ differential Y = differential X ≫ flatMap f := by
  rw [flatMap, differential_eq, differential_eq, flatHom_comp, flatHom_comp]
  refine flatHom_congr (add_comm 0 1) _ _ fun p => ?_
  simp only [Category.assoc, eqToHom_trans]
  rw [eqToHom_comp_d Y (add_zero p).symm (q := p + (1 + 0)) (by omega)]
  exact f.hom.comm_assoc p (p + 1) _

/-- The sign commutes with chain maps. -/
theorem flatMap_comp_degreeSign {Y : Strict V} (f : X ⟶ Y) :
    flatMap f ≫ degreeSign Y = degreeSign X ≫ flatMap f := by
  refine InducedCategory.hom_ext ?_
  show (flatHom 0 _ ≫ degreeSign Y).hom = _
  rw [flatHom_comp_degreeSign, Int.negOnePow_zero, Units.val_one, one_zsmul]
  rfl

end Complexes

end FoamCat.KirbyComplexes

end
