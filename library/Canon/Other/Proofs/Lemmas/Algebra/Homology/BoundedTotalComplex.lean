import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The total complex of a bifunctor on a bounded complex

For a bifunctor `F` that is additive in both arguments and a finite set of degrees `j`
of a complex `A`, the terms `F (A j) (K (k - j))` form a complex in `k`. It is functorial in
`K`, respects homotopy, and commutes with additive functors that commute with `F`. A complex
whose terms decompose in this way, compatibly with the differentials, is isomorphic to it.
-/

noncomputable section

open CategoryTheory Limits

namespace Canon.BoundedTotal

variable {C₁ C₂ C : Type*} [Category C₁] [Category C₂] [Category C] [Preadditive C₁]
  [Preadditive C₂] [Preadditive C] [HasFiniteBiproducts C]
  (F : C₁ ⥤ C₂ ⥤ C) [F.Additive] [∀ X, (F.obj X).Additive]
  (A : CochainComplex C₁ ℤ) (J : Finset ℤ)

/-- The identity between two terms of a complex in equal degrees, and zero otherwise. -/
def diagonal {D : Type*} [Category D] [Preadditive D] (K : CochainComplex D ℤ) (i j : ℤ) :
    K.X i ⟶ K.X j :=
  if h : i = j then (K.XIsoOfEq h).hom else 0

/-- The term in degree `k`. -/
abbrev term (K : CochainComplex C₂ ℤ) (k : ℤ) : C :=
  ⨁ fun j : J => (F.obj (A.X j)).obj (K.X (k - j))

variable {A J}

/-- A pair of maps of the factors as a map of one summand to another. -/
def pairMap {K L : CochainComplex C₂ ℤ} {k l : ℤ} (j j' : J) (a : A.X j ⟶ A.X j')
    (f : K.X (k - j) ⟶ L.X (l - j')) :
    (F.obj (A.X j)).obj (K.X (k - j)) ⟶ (F.obj (A.X j')).obj (L.X (l - j')) :=
  (F.map a).app _ ≫ (F.obj _).map f

omit [Preadditive C] [HasFiniteBiproducts C] [F.Additive] [∀ X, (F.obj X).Additive] in
lemma pairMap_comp {K L M : CochainComplex C₂ ℤ} {k l m : ℤ} (j j' j'' : J) (a : A.X j ⟶ A.X j')
    (a' : A.X j' ⟶ A.X j'') (f : K.X (k - j) ⟶ L.X (l - j'))
    (f' : L.X (l - j') ⟶ M.X (m - j'')) :
    pairMap F j j' a f ≫ pairMap F j' j'' a' f' = pairMap F j j'' (a ≫ a') (f ≫ f') := by
  simp only [pairMap, Functor.map_comp, NatTrans.comp_app, Category.assoc,
    NatTrans.naturality_assoc]

omit [HasFiniteBiproducts C] [∀ X, (F.obj X).Additive] in
lemma pairMap_zero_left {K L : CochainComplex C₂ ℤ} {k l : ℤ} (j j' : J)
    (f : K.X (k - j) ⟶ L.X (l - j')) : pairMap F (A := A) j j' 0 f = 0 := by
  simp [pairMap]

omit [HasFiniteBiproducts C] [F.Additive] in
lemma pairMap_zero_right {K L : CochainComplex C₂ ℤ} {k l : ℤ} (j j' : J) (a : A.X j ⟶ A.X j') :
    pairMap F (K := K) (L := L) (k := k) (l := l) j j' a 0 = 0 := by
  simp [pairMap]

variable (A J)

/-- The entry from the summand `j` to the summand `j'` of the differential: the differential of
the second complex, or that of the first with the sign of the second degree. -/
def entry (K : CochainComplex C₂ ℤ) (k k' : ℤ) (j j' : J) :
    (F.obj (A.X j)).obj (K.X (k - j)) ⟶ (F.obj (A.X j')).obj (K.X (k' - j')) :=
  pairMap F j j' (diagonal A j j') (K.d (k - j) (k' - j')) +
    (k - j).negOnePow • pairMap F j j' (A.d j j') (diagonal K (k - j) (k' - j'))

/-- The differential. -/
def differential (K : CochainComplex C₂ ℤ) (k : ℤ) : term F A J K k ⟶ term F A J K (k + 1) :=
  biproduct.matrix (entry F A J K k (k + 1))

variable {A J}

lemma sum_eq_single {M : Type*} [AddCommMonoid M] {f : J → M} (j : J)
    (h : ∀ j', j' ≠ j → f j' = 0) : ∑ j', f j' = f j :=
  Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun j' _ => h j'

lemma diagonal_of_ne {D : Type*} [Category D] [Preadditive D] (K : CochainComplex D ℤ) {i j : ℤ}
    (h : i ≠ j) : diagonal K i j = 0 :=
  dif_neg h

lemma diagonal_self {D : Type*} [Category D] [Preadditive D] (K : CochainComplex D ℤ) (i : ℤ) :
    diagonal K i i = 𝟙 _ :=
  (dif_pos rfl).trans rfl

lemma diagonal_comp_d {D : Type*} [Category D] [Preadditive D] (K : CochainComplex D ℤ)
    {i i' j : ℤ} (h : i = i') : diagonal K i i' ≫ K.d i' j = K.d i j := by
  subst h; rw [diagonal_self, Category.id_comp]

lemma d_comp_diagonal {D : Type*} [Category D] [Preadditive D] (K : CochainComplex D ℤ)
    {i j j' : ℤ} (h : j = j') : K.d i j ≫ diagonal K j j' = K.d i j' := by
  subst h; rw [diagonal_self, Category.comp_id]

lemma differential_comp (K : CochainComplex C₂ ℤ) (k : ℤ) :
    differential F A J K k ≫ differential F A J K (k + 1) = 0 := by
  refine biproduct.hom_ext' _ _ fun j => biproduct.hom_ext _ _ fun j'' => ?_
  simp only [differential, comp_zero, zero_comp, Category.assoc, biproduct.ι_matrix_assoc]
  rw [biproduct.matrix_π, biproduct.lift_desc]
  simp only [entry, Preadditive.comp_add, Preadditive.add_comp, Linear.units_smul_comp,
    Linear.comp_units_smul, pairMap_comp, smul_add, Finset.sum_add_distrib, smul_smul]
  have hdd : ∑ j' : J, pairMap F j j'' (diagonal A (j : ℤ) j' ≫ diagonal A j' j'')
      (K.d (k - j) (k + 1 - j') ≫ K.d (k + 1 - j') (k + 1 + 1 - j'')) = 0 :=
    Finset.sum_eq_zero fun j' _ => by rw [K.d_comp_d, pairMap_zero_right]
  have haa : ∑ j' : J, ((k + 1 - (j' : ℤ)).negOnePow * (k - j).negOnePow) • pairMap F j j''
      (A.d j j' ≫ A.d j' j'')
      (diagonal K (k - j) (k + 1 - j') ≫ diagonal K (k + 1 - j') (k + 1 + 1 - j'')) = 0 :=
    Finset.sum_eq_zero fun j' _ => by rw [A.d_comp_d, pairMap_zero_left, smul_zero]
  have hca : ∑ j' : J, (k + 1 - (j' : ℤ)).negOnePow • pairMap F j j''
      (diagonal A (j : ℤ) j' ≫ A.d j' j'')
      (K.d (k - j) (k + 1 - j') ≫ diagonal K (k + 1 - j') (k + 1 + 1 - j'')) =
      (k + 1 - (j : ℤ)).negOnePow • pairMap F j j'' (A.d j j'')
        (K.d (k - j) (k + 1 - j) ≫ diagonal K (k + 1 - j) (k + 1 + 1 - j'')) := by
    rw [sum_eq_single j fun j' h => ?_, diagonal_self, Category.id_comp]
    rw [diagonal_of_ne A fun e => h (Subtype.ext e.symm), zero_comp, pairMap_zero_left, smul_zero]
  have hac : ∑ j' : J, (k - (j : ℤ)).negOnePow • pairMap F j j''
      (A.d j j' ≫ diagonal A j' j'')
      (diagonal K (k - j) (k + 1 - j') ≫ K.d (k + 1 - j') (k + 1 + 1 - j'')) =
      (k - (j : ℤ)).negOnePow • pairMap F j j'' (A.d j j'')
        (diagonal K (k - j) (k + 1 - j'') ≫ K.d (k + 1 - j'') (k + 1 + 1 - j'')) := by
    rw [sum_eq_single j'' fun j' h => ?_, diagonal_self, Category.comp_id]
    rw [diagonal_of_ne A fun e => h (Subtype.ext e), comp_zero, pairMap_zero_left, smul_zero]
  rw [hdd, haa, hca, hac]
  by_cases h : (j : ℤ) + 1 = j''
  · rw [d_comp_diagonal K (by omega), diagonal_comp_d K (show k - j = k + 1 - j'' by omega),
      show (k + 1 - (j : ℤ)).negOnePow = -(k - j).negOnePow by
          rw [show k + 1 - (j : ℤ) = k - j + 1 by omega, Int.negOnePow_succ],
        Units.neg_smul]
    simp
  · rw [A.shape _ _ h]
    simp [pairMap_zero_left]

variable (A J) in
/-- The total complex. -/
def total (K : CochainComplex C₂ ℤ) : CochainComplex C ℤ :=
  CochainComplex.of (term F A J K) (differential F A J K) (differential_comp F K)

@[simp]
lemma total_d (K : CochainComplex C₂ ℤ) (k : ℤ) :
    (total F A J K).d k (k + 1) = differential F A J K k :=
  CochainComplex.of_d ..

omit [F.Additive] [∀ X, (F.obj X).Additive] in
lemma map_differential {K L : CochainComplex C₂ ℤ} (f : K ⟶ L) (k : ℤ) :
    (biproduct.map fun j : J => (F.obj (A.X j)).map (f.f (k - j))) ≫ differential F A J L k =
      differential F A J K k ≫
        biproduct.map fun j : J => (F.obj (A.X j)).map (f.f (k + 1 - j)) := by
  refine biproduct.hom_ext' _ _ fun j => biproduct.hom_ext _ _ fun j' => ?_
  simp only [differential, Category.assoc, biproduct.ι_map_assoc, biproduct.ι_matrix_assoc,
    biproduct.map_π, biproduct.matrix_π, biproduct.lift_π_assoc, biproduct.ι_desc]
  simp only [entry, pairMap, Preadditive.comp_add, Preadditive.add_comp, Linear.units_smul_comp,
    Linear.comp_units_smul, Category.assoc, ← Functor.map_comp, NatTrans.naturality_assoc,
    f.comm]
  congr 2
  unfold diagonal
  by_cases h : k - (j : ℤ) = k + 1 - j'
  · rw [dif_pos h, dif_pos h, HomologicalComplex.XIsoOfEq_hom_naturality]
  · rw [dif_neg h, dif_neg h, comp_zero, zero_comp]

/-- The map of total complexes of a map. -/
def map {K L : CochainComplex C₂ ℤ} (f : K ⟶ L) : total F A J K ⟶ total F A J L where
  f k := biproduct.map fun j : J => (F.obj (A.X j)).map (f.f (k - j))
  comm' := by
    rintro k _ rfl
    rw [total_d, total_d]
    exact map_differential F f k

lemma map_id (K : CochainComplex C₂ ℤ) : map F (A := A) (J := J) (𝟙 K) = 𝟙 _ := by
  ext k : 1
  refine biproduct.hom_ext' _ _ fun j => ?_
  simp [map, total, term]

lemma map_comp {K L M : CochainComplex C₂ ℤ} (f : K ⟶ L) (g : L ⟶ M) :
    map F (A := A) (J := J) (f ≫ g) = map F f ≫ map F g := by
  ext k : 1
  refine biproduct.hom_ext' _ _ fun j => ?_
  simp [map, total, term]

/-- The part of a homotopy of the second complexes. -/
def homotopyHom {K L : CochainComplex C₂ ℤ} {f g : K ⟶ L} (h : Homotopy f g) (k k' : ℤ) :
    term F A J K k ⟶ term F A J L k' :=
  biproduct.matrix fun j j' => pairMap F j j' (diagonal A j j') (h.hom (k - j) (k' - j'))

lemma homotopyHom_comm {K L : CochainComplex C₂ ℤ} {f g : K ⟶ L} (h : Homotopy f g) (k : ℤ) :
    (biproduct.map fun j : J => (F.obj (A.X j)).map (f.f (k + 1 - j))) =
      differential F A J K (k + 1) ≫ homotopyHom F h (k + 1 + 1) (k + 1) +
        homotopyHom F h (k + 1) k ≫ differential F A J L k +
        biproduct.map fun j : J => (F.obj (A.X j)).map (g.f (k + 1 - j)) := by
  refine biproduct.hom_ext' _ _ fun j => biproduct.hom_ext _ _ fun j'' => ?_
  simp only [differential, homotopyHom, Preadditive.comp_add, Preadditive.add_comp,
    Category.assoc, biproduct.ι_matrix_assoc, biproduct.ι_map_assoc, biproduct.matrix_π,
    biproduct.lift_desc]
  simp only [entry, Preadditive.comp_add, Preadditive.add_comp, Linear.units_smul_comp,
    Linear.comp_units_smul, pairMap_comp, Finset.sum_add_distrib]
  have e₁ : ∑ j' : J, pairMap F j j'' (diagonal A (j : ℤ) j' ≫ diagonal A j' j'')
      (K.d (k + 1 - j) (k + 1 + 1 - j') ≫ h.hom (k + 1 + 1 - j') (k + 1 - j'')) =
      pairMap F j j'' (diagonal A j j'')
        (K.d (k + 1 - j) (k + 1 + 1 - j) ≫ h.hom (k + 1 + 1 - j) (k + 1 - j'')) := by
    rw [sum_eq_single j fun j' hn => ?_, diagonal_self, Category.id_comp]
    rw [diagonal_of_ne A fun e => hn (Subtype.ext e.symm), zero_comp, pairMap_zero_left]
  have e₂ : ∑ j' : J, pairMap F j j'' (diagonal A (j : ℤ) j' ≫ diagonal A j' j'')
      (h.hom (k + 1 - j) (k - j') ≫ L.d (k - j') (k + 1 - j'')) =
      pairMap F j j'' (diagonal A j j'')
        (h.hom (k + 1 - j) (k - j) ≫ L.d (k - j) (k + 1 - j'')) := by
    rw [sum_eq_single j fun j' hn => ?_, diagonal_self, Category.id_comp]
    rw [diagonal_of_ne A fun e => hn (Subtype.ext e.symm), zero_comp, pairMap_zero_left]
  have e₃ : ∑ j' : J, (k + 1 - (j : ℤ)).negOnePow • pairMap F j j''
      (A.d j j' ≫ diagonal A j' j'')
      (diagonal K (k + 1 - j) (k + 1 + 1 - j') ≫ h.hom (k + 1 + 1 - j') (k + 1 - j'')) =
      (k + 1 - (j : ℤ)).negOnePow • pairMap F j j'' (A.d j j'')
        (diagonal K (k + 1 - j) (k + 1 + 1 - j'') ≫
          h.hom (k + 1 + 1 - j'') (k + 1 - j'')) := by
    rw [sum_eq_single j'' fun j' hn => ?_, diagonal_self, Category.comp_id]
    rw [diagonal_of_ne A fun e => hn (Subtype.ext e), comp_zero, pairMap_zero_left, smul_zero]
  have e₄ : ∑ j' : J, (k - (j' : ℤ)).negOnePow • pairMap F j j''
      (diagonal A (j : ℤ) j' ≫ A.d j' j'')
      (h.hom (k + 1 - j) (k - j') ≫ diagonal L (k - j') (k + 1 - j'')) =
      (k - (j : ℤ)).negOnePow • pairMap F j j'' (A.d j j'')
        (h.hom (k + 1 - j) (k - j) ≫ diagonal L (k - j) (k + 1 - j'')) := by
    rw [sum_eq_single j fun j' hn => ?_, diagonal_self, Category.id_comp]
    rw [diagonal_of_ne A fun e => hn (Subtype.ext e.symm), zero_comp, pairMap_zero_left,
      smul_zero]
  rw [e₁, e₂, e₃, e₄]
  by_cases hj : (j : ℤ) = j''
  · obtain rfl : j = j'' := Subtype.ext hj
    have hr : (ComplexShape.up ℤ).Rel (k + 1 - j) (k + 1 + 1 - j) := by simp; omega
    have hr' : (ComplexShape.up ℤ).Rel (k - j) (k + 1 - j) := by simp; omega
    have hc := h.comm (k + 1 - j)
    rw [dNext_eq h.hom hr, prevD_eq h.hom hr'] at hc
    rw [A.shape _ _ (fun e => by simp at e), pairMap_zero_left, pairMap_zero_left,
      smul_zero, smul_zero, add_zero, add_zero, diagonal_self, hc]
    simp [pairMap]
  · rw [diagonal_of_ne A hj, biproduct.ι_π_ne _ fun e => hj (congrArg Subtype.val e)]
    simp only [pairMap_zero_left, zero_add]
    by_cases hr : (j : ℤ) + 1 = j''
    · rw [show diagonal K (k + 1 - (j : ℤ)) (k + 1 + 1 - j'') ≫
          h.hom (k + 1 + 1 - j'') (k + 1 - j'') =
          h.hom (k + 1 - j) (k - j) ≫ diagonal L (k - j) (k + 1 - j'') from ?_,
        show (k + 1 - (j : ℤ)).negOnePow = -(k - j).negOnePow by
          rw [show k + 1 - (j : ℤ) = k - j + 1 by omega, Int.negOnePow_succ],
        Units.neg_smul,
        neg_add_cancel, comp_zero, comp_zero, add_zero]
      rw [← hr]
      obtain ⟨u, hu⟩ : ∃ u, u = k + 1 - (j : ℤ) := ⟨_, rfl⟩
      obtain ⟨v, hv⟩ : ∃ v, v = k - (j : ℤ) := ⟨_, rfl⟩
      rw [show k + 1 + 1 - ((j : ℤ) + 1) = u by omega, show k + 1 - ((j : ℤ) + 1) = v by omega,
        ← hu, ← hv, diagonal_self, diagonal_self, Category.id_comp, Category.comp_id]
    · rw [A.shape _ _ hr, pairMap_zero_left, pairMap_zero_left]
      simp

/-- Homotopic maps give homotopic maps. -/
def mapHomotopy {K L : CochainComplex C₂ ℤ} {f g : K ⟶ L} (h : Homotopy f g) :
    Homotopy (map F (A := A) (J := J) f) (map F g) where
  hom := homotopyHom F h
  zero k k' hk := biproduct.hom_ext' _ _ fun j => biproduct.hom_ext _ _ fun j' => by
    simp only [homotopyHom, biproduct.matrix_π, biproduct.ι_desc, Category.assoc]
    by_cases hj : (j : ℤ) = j'
    · rw [h.zero _ _ fun e => hk (by
        change k' - (j' : ℤ) + 1 = k - j at e
        show k' + 1 = k
        omega), pairMap_zero_right]
      exact ((congrArg (· ≫ _) comp_zero).trans zero_comp).symm
    · rw [diagonal_of_ne A hj, pairMap_zero_left]
      exact ((congrArg (· ≫ _) comp_zero).trans zero_comp).symm
  comm k := by
    obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    refine Eq.trans ?_ (congrArg₂ (fun a b => a + b + (map F g).f (k + 1))
      (dNext_eq (C := total F A J K) (D := total F A J L) (homotopyHom F h)
        (show (ComplexShape.up ℤ).Rel (k + 1) (k + 1 + 1) from rfl)).symm
      (prevD_eq (C := total F A J K) (D := total F A J L) (homotopyHom F h)
        (show (ComplexShape.up ℤ).Rel k (k + 1) from rfl)).symm)
    rw [total_d, total_d]
    exact homotopyHom_comm F h k

variable (A J) in
/-- The total complex as a functor on the homotopy category. -/
def functor :
    HomotopyCategory C₂ (ComplexShape.up ℤ) ⥤ HomotopyCategory C (ComplexShape.up ℤ) :=
  CategoryTheory.Quotient.lift _
    ({ obj := total F A J
       map := map F
       map_id := map_id F
       map_comp := map_comp F } ⋙ HomotopyCategory.quotient _ _)
    fun _ _ _ _ ⟨h⟩ => HomotopyCategory.eq_of_homotopy _ _ (mapHomotopy F h)

section Commute

variable (S₂ : C₂ ⥤ C₂) (S : C ⥤ C) [S₂.PreservesZeroMorphisms] [S.Additive]
  (α : ∀ X, F.obj X ⋙ S ≅ S₂ ⋙ F.obj X)
  (hα : ∀ {X X' : C₁} (a : X ⟶ X') (Y : C₂),
    S.map ((F.map a).app Y) ≫ (α X').hom.app Y = (α X).hom.app Y ≫ (F.map a).app (S₂.obj Y))

/-- The commutation on one summand. -/
def commuteSummand (X : C₁) (K : CochainComplex C₂ ℤ) (i : ℤ) :
    S.obj ((F.obj X).obj (K.X i)) ≅ (F.obj X).obj (((S₂.mapHomologicalComplex _).obj K).X i) :=
  (α X).app (K.X i)

/-- The commutation on one term. -/
def commuteTerm (K : CochainComplex C₂ ℤ) (k : ℤ) :
    S.obj (term F A J K k) ≅ term F A J ((S₂.mapHomologicalComplex _).obj K) k where
  hom := biproduct.lift fun j : J =>
    S.map (biproduct.π (fun j : J => (F.obj (A.X j)).obj (K.X (k - j))) j) ≫
      (commuteSummand F S₂ S α (A.X j) K (k - j)).hom
  inv := biproduct.desc fun j : J =>
    (commuteSummand F S₂ S α (A.X j) K (k - j)).inv ≫
      S.map (biproduct.ι (fun j : J => (F.obj (A.X j)).obj (K.X (k - j))) j)
  hom_inv_id := by
    rw [biproduct.lift_desc]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← S.map_comp]
    rw [← S.map_sum, biproduct.total, S.map_id]
  inv_hom_id := by
    refine biproduct.hom_ext' _ _ fun j => biproduct.hom_ext _ _ fun j' => ?_
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp,
      ← S.map_comp_assoc]
    by_cases h : j = j'
    · subst h
      rw [biproduct.ι_π_self, biproduct.ι_π_self, S.map_id, Category.id_comp, Iso.inv_hom_id]
    · rw [biproduct.ι_π_ne _ h, biproduct.ι_π_ne _ h, S.map_zero, zero_comp, comp_zero]

omit [HasFiniteBiproducts C] [F.Additive] [∀ X, (F.obj X).Additive] [S.Additive] in
include hα in
lemma commute_pairMap {K L : CochainComplex C₂ ℤ} {k l : ℤ} (j j' : J) (a : A.X j ⟶ A.X j')
    (f : K.X (k - j) ⟶ L.X (l - j')) :
    S.map (pairMap F j j' a f) ≫ (commuteSummand F S₂ S α _ L _).hom =
      (commuteSummand F S₂ S α _ K _).hom ≫
        pairMap F (K := (S₂.mapHomologicalComplex _).obj K)
          (L := (S₂.mapHomologicalComplex _).obj L) j j' a (S₂.map f) := by
  show S.map (_ ≫ _) ≫ (α _).hom.app _ =
    (α _).hom.app _ ≫ (F.map a).app (S₂.obj _) ≫ (F.obj _).map (S₂.map f)
  have hn : S.map ((F.obj (A.X j')).map f) ≫ (α (A.X j')).hom.app (L.X (l - j')) =
      (α (A.X j')).hom.app (K.X (k - j)) ≫ (F.obj (A.X j')).map (S₂.map f) :=
    (α _).hom.naturality f
  rw [Functor.map_comp, Category.assoc, hn, reassoc_of% hα]

lemma diagonal_mapHomologicalComplex (K : CochainComplex C₂ ℤ) (a b : ℤ) :
    diagonal ((S₂.mapHomologicalComplex _).obj K) a b = S₂.map (diagonal K a b) := by
  unfold diagonal
  by_cases h : a = b
  · rw [dif_pos h, dif_pos h]
    subst h
    simp [HomologicalComplex.XIsoOfEq]
    rfl
  · rw [dif_neg h, dif_neg h, S₂.map_zero]
    rfl

include hα in
lemma commute_entry (K : CochainComplex C₂ ℤ) (k : ℤ) (j j' : J) :
    (commuteSummand F S₂ S α _ K _).hom ≫
        entry F A J ((S₂.mapHomologicalComplex _).obj K) k (k + 1) j j' =
      S.map (entry F A J K k (k + 1) j j') ≫ (commuteSummand F S₂ S α _ K _).hom := by
  rw [entry, entry, diagonal_mapHomologicalComplex, Functor.map_add, Units.smul_def,
    Units.smul_def, Functor.map_zsmul, Preadditive.add_comp, Preadditive.zsmul_comp]
  exact (Preadditive.comp_add _ _ _ _ _ _).trans (congrArg₂ (· + ·)
    (commute_pairMap F S₂ S α hα j j' _ _).symm
    ((Preadditive.comp_zsmul _ _ _).trans
      (congrArg _ (commute_pairMap F S₂ S α hα j j' _ _).symm)))

include hα in
lemma commute_differential (K : CochainComplex C₂ ℤ) (k : ℤ) :
    (commuteTerm F S₂ S α K k).hom ≫
        differential F A J ((S₂.mapHomologicalComplex _).obj K) k =
      S.map (differential F A J K k) ≫ (commuteTerm F S₂ S α K (k + 1)).hom := by
  refine biproduct.hom_ext _ _ fun j' => ?_
  simp only [commuteTerm, differential, Category.assoc, biproduct.matrix_π, biproduct.lift_desc,
    biproduct.lift_π, ← S.map_comp_assoc, commute_entry F S₂ S α hα]
  rw [biproduct.desc_eq, S.map_sum, Preadditive.sum_comp]

include hα in
/-- An additive functor that commutes with `F` in the second argument commutes with the total
complex. -/
def commuteIso (K : CochainComplex C₂ ℤ) :
    (S.mapHomologicalComplex _).obj (total F A J K) ≅
      total F A J ((S₂.mapHomologicalComplex _).obj K) :=
  HomologicalComplex.Hom.isoOfComponents
    (commuteTerm F S₂ S α K)
    (by
      rintro k _ rfl
      simp only [Functor.mapHomologicalComplex_obj_d, total_d]
      exact commute_differential F S₂ S α hα K k)

include hα in
/-- Second complexes that are isomorphic up to homotopy after shifting one by `S₂` give total
complexes that are so after shifting by `S`. -/
lemma nonempty_iso_map {K K' : CochainComplex C₂ ℤ}
    (h : Nonempty ((HomotopyCategory.quotient C₂ _).obj K ≅
      (HomotopyCategory.quotient C₂ _).obj ((S₂.mapHomologicalComplex _).obj K')))
    {Z Z' : CochainComplex C ℤ} (e : total F A J K ≅ Z) (e' : total F A J K' ≅ Z') :
    Nonempty ((HomotopyCategory.quotient C _).obj Z ≅
      (HomotopyCategory.quotient C _).obj ((S.mapHomologicalComplex _).obj Z')) :=
  h.map fun i => ((HomotopyCategory.quotient C _).mapIso e).symm ≪≫ (functor F A J).mapIso i ≪≫
    (HomotopyCategory.quotient C _).mapIso
      ((commuteIso F S₂ S α hα K').symm ≪≫ (S.mapHomologicalComplex _).mapIso e')

end Commute

section Decomposition

variable {K : CochainComplex C₂ ℤ} (Z : CochainComplex C ℤ)
  (q : ∀ i j k : ℤ, i + j = k → ((F.obj (A.X i)).obj (K.X j) ⟶ Z.X k))
  (p : ∀ i j k : ℤ, i + j = k → (Z.X k ⟶ (F.obj (A.X i)).obj (K.X j)))
  (hzero : ∀ i j k h, i ∉ J → q i j k h = 0)
  (hqp : ∀ i j k h, q i j k h ≫ p i j k h = 𝟙 _)
  (hqp' : ∀ i j i' j' k h h', i ≠ i' → q i j k h ≫ p i' j' k h' = 0)
  (htotal : ∀ k, ∑ i : J, p i (k - i) k (by omega) ≫ q i (k - i) k (by omega) = 𝟙 (Z.X k))
  (hd : ∀ i j k (h : i + j = k), q i j k h ≫ Z.d k (k + 1) =
    (F.obj (A.X i)).map (K.d j (j + 1)) ≫ q i (j + 1) (k + 1) (by omega) +
      j.negOnePow • ((F.map (A.d i (i + 1))).app (K.X j) ≫ q (i + 1) j (k + 1) (by omega)))

omit [∀ X, (F.obj X).Additive] in
include hzero in
lemma differential_comp_desc (k : ℤ) (j : J) :
    biproduct.ι (fun j : J => (F.obj (A.X j)).obj (K.X (k - j))) j ≫
        differential F A J K k ≫
          biproduct.desc (fun j' : J => q j' (k + 1 - j') (k + 1) (by omega)) =
      (F.obj (A.X j)).map (K.d (k - j) (k - j + 1)) ≫ q j (k - j + 1) (k + 1) (by omega) +
        (k - (j : ℤ)).negOnePow •
          ((F.map (A.d j (j + 1))).app (K.X (k - j)) ≫ q (j + 1) (k - j) (k + 1) (by omega)) := by
  rw [differential, biproduct.ι_matrix_assoc, biproduct.lift_desc]
  simp only [entry, Preadditive.add_comp, Linear.units_smul_comp, Finset.sum_add_distrib,
    ← Finset.smul_sum]
  refine congrArg₂ (fun a b => a + (k - (j : ℤ)).negOnePow • b) ?_ ?_
  · rw [sum_eq_single j fun j' h => ?_, diagonal_self]
    · simp only [pairMap, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
      have key : ∀ u (_ : u = k - (j : ℤ) + 1) (h : (j : ℤ) + u = k + 1),
          (F.obj (A.X j)).map (K.d (k - j) u) ≫ q j u (k + 1) h =
            (F.obj (A.X j)).map (K.d (k - j) (k - j + 1)) ≫ q j _ (k + 1) (by omega) := by
        rintro u rfl h
        rfl
      exact key _ (by omega) _
    · rw [diagonal_of_ne A fun e => h (Subtype.ext e.symm), pairMap_zero_left, zero_comp]
  · by_cases hj : (j : ℤ) + 1 ∈ J
    · rw [sum_eq_single ⟨_, hj⟩ fun j' h => ?_]
      · simp only [pairMap]
        have key : ∀ u (_ : u = k - (j : ℤ)) (h : (j : ℤ) + 1 + u = k + 1),
            ((F.map (A.d j (j + 1))).app _ ≫ (F.obj _).map (diagonal K (k - j) u)) ≫
              q (j + 1) u (k + 1) h =
            (F.map (A.d j (j + 1))).app _ ≫ q (j + 1) (k - j) (k + 1) (by omega) := by
          rintro u rfl h
          rw [diagonal_self, CategoryTheory.Functor.map_id, Category.comp_id]
        exact key _ (by omega) _
      · rw [A.shape _ _ fun e => h (Subtype.ext e.symm), pairMap_zero_left, zero_comp]
    · rw [hzero _ _ _ _ hj, comp_zero]
      refine Finset.sum_eq_zero fun j' _ => ?_
      rw [A.shape _ _ fun e => hj (by rw [show (j : ℤ) + 1 = j' from e]; exact j'.2),
        pairMap_zero_left, zero_comp]

/-- A complex that decomposes into the terms, compatibly with the differentials, is the total
complex. -/
def isoOfDecomposition : total F A J K ≅ Z :=
  HomologicalComplex.Hom.isoOfComponents
    (fun k =>
      { hom := biproduct.desc fun j : J => q j (k - j) k (by omega)
        inv := biproduct.lift fun j : J => p j (k - j) k (by omega)
        hom_inv_id := biproduct.hom_ext' _ _ fun j => biproduct.hom_ext _ _ fun j' => by
          change (biproduct.ι (fun j : J => (F.obj (A.X j)).obj (K.X (k - j))) j ≫
              biproduct.desc (fun j : J => q j (k - j) k (by omega)) ≫
                biproduct.lift fun j : J => p j (k - j) k (by omega)) ≫ biproduct.π _ j' =
            (biproduct.ι _ j ≫ 𝟙 (term F A J K k)) ≫ biproduct.π _ j'
          rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.comp_id]
          by_cases h : j = j'
          · subst h
            rw [hqp, biproduct.ι_π_self]
          · rw [hqp' _ _ _ _ _ _ _ fun e => h (Subtype.ext e), biproduct.ι_π_ne _ h]
        inv_hom_id := biproduct.lift_desc.trans (htotal k) })
    (by
      rintro k _ rfl
      refine biproduct.hom_ext' _ _ fun j => ?_
      rw [total_d]
      change biproduct.ι (fun j : J => (F.obj (A.X j)).obj (K.X (k - j))) j ≫
          biproduct.desc (fun j : J => q j (k - j) k (by omega)) ≫ Z.d k (k + 1) =
        biproduct.ι (fun j : J => (F.obj (A.X j)).obj (K.X (k - j))) j ≫ differential F A J K k ≫
          biproduct.desc fun j : J => q j (k + 1 - j) (k + 1) (by omega)
      rw [biproduct.ι_desc_assoc, hd]
      exact (differential_comp_desc F Z q hzero k j).symm)

end Decomposition

section Flip

variable [F.flip.Additive] [∀ Y, (F.flip.obj Y).Additive] {K : CochainComplex C₂ ℤ}
    (Z : CochainComplex C ℤ)
  (q : ∀ i j k : ℤ, i + j = k → ((F.obj (A.X i)).obj (K.X j) ⟶ Z.X k))
  (p : ∀ i j k : ℤ, i + j = k → (Z.X k ⟶ (F.obj (A.X i)).obj (K.X j)))
  (hzero : ∀ i j k h, j ∉ J → q i j k h = 0)
  (hqp : ∀ i j k h, q i j k h ≫ p i j k h = 𝟙 _)
  (hqp' : ∀ i j i' j' k h h', i ≠ i' → q i j k h ≫ p i' j' k h' = 0)
  (htotal : ∀ k, ∑ j : J, p (k - j) j k (by omega) ≫ q (k - j) j k (by omega) = 𝟙 (Z.X k))
  (hd : ∀ i j k (h : i + j = k), q i j k h ≫ Z.d k (k + 1) =
    (F.obj (A.X i)).map (K.d j (j + 1)) ≫ q i (j + 1) (k + 1) (by omega) +
      j.negOnePow • ((F.map (A.d i (i + 1))).app (K.X j) ≫ q (i + 1) j (k + 1) (by omega)))

/-- A complex that decomposes into the terms is the total complex of the flipped bifunctor as
well, a term `(i, j)` changing by the sign `(-1) ^ (i j)`. -/
def isoOfDecompositionFlip : total F.flip K J A ≅ Z :=
  isoOfDecomposition (F := F.flip) (A := K) (K := A) Z
    (fun j i k h => (i * j).negOnePow • q i j k (by omega))
    (fun j i k h => (i * j).negOnePow • p i j k (by omega))
    (fun j i k h hj => by rw [hzero i j k _ hj, smul_zero])
    (fun j i k h => by
      rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self, one_smul,
        hqp]
      rfl)
    (fun j i j' i' k h h' hne => by
      rw [Linear.units_smul_comp, Linear.comp_units_smul, hqp' i j i' j' k _ _ (by omega),
        smul_zero, smul_zero])
    (fun k => by
      rw [← htotal k]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self, one_smul])
    (fun j i k h => by
      rw [Linear.units_smul_comp, hd i j k (by omega), smul_add, smul_smul, Linear.comp_units_smul,
        Linear.comp_units_smul, smul_smul]
      refine (add_comm _ _).trans ?_
      refine congrArg₂ (· + ·) (congrArg (fun u : ℤˣ => u • _) ?_)
        (congrArg (fun u : ℤˣ => u • _) ?_)
      · rw [← Int.negOnePow_add]
        ring_nf
      · rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]
        exact ⟨-i, by ring⟩)

end Flip

end Canon.BoundedTotal
