/-
The total complex up to homotopy.
-/
import Canon.Lemmas.StatementNotions.KirbyComplexColours.TotalComplex

/-!
# The total complex takes homotopies to homotopies

A homotopy in one entry, with the signs of the entries before it, gives a homotopy of total
complexes.  Changing one entry after another, the total complex is a functor of tuples of
objects of the homotopy category of bounded complexes.

## Main definitions

* `FoamCat.KirbyComplexes.homotopyMatrix`: a homotopy as a matrix of degree minus one.
* `FoamCat.KirbyComplexes.totalFunctor`: the total complex on homotopy classes.
-/

noncomputable section

universe v u v' u'

open CategoryTheory CategoryTheory.Limits

namespace FoamCat.KirbyComplexes

variable {C : Type u} [Category.{v} C] [Preadditive C]

section Matrices

variable {X Y : Strict C} {f g : X ⟶ Y}

/-- A homotopy as a matrix. -/
def homotopyMatrix (h : Homotopy f.hom g.hom) : flatObj X ⟶ flatObj Y :=
  flatHom (-1) fun p => h.hom p (p + -1)

/-- The defining equation of a homotopy, between matrices. -/
theorem homotopyMatrix_spec (h : Homotopy f.hom g.hom) :
    (flatMap f).hom = (differential X ≫ homotopyMatrix h).hom +
      (homotopyMatrix h ≫ differential Y).hom + (flatMap g).hom := by
  have hd : ∀ p, (cx X).d p (p + 1) ≫ h.hom (p + 1) (p + 1 + -1) ≫
      eqToHom (congrArg (cx Y).X (show p + 1 + -1 = p + (1 + -1) by omega)) ≫
        eqToHom (congrArg (cx Y).X (show p + (1 + -1) = p + 0 by omega)) =
      dNext p h.hom ≫ eqToHom (congrArg (cx Y).X (add_zero p).symm) := by
    intro p
    rw [dNext_eq h.hom (rfl : (ComplexShape.up ℤ).Rel p (p + 1)), Category.assoc, eqToHom_trans]
    have nat : ∀ {a b : ℤ} (hab : a = b) (e : a = p + 0) (e' : b = p + 0),
        h.hom (p + 1) a ≫ eqToHom (congrArg (cx Y).X e) =
          h.hom (p + 1) b ≫ eqToHom (congrArg (cx Y).X e') := by
      rintro a b rfl e e'
      rfl
    rw [nat (b := p) (by omega) (by omega) (by omega)]
  have pd : ∀ p, h.hom p (p + -1) ≫ (cx Y).d (p + -1) (p + -1 + 1) ≫
      eqToHom (congrArg (cx Y).X (show p + -1 + 1 = p + (-1 + 1) by omega)) ≫
        eqToHom (congrArg (cx Y).X (show p + (-1 + 1) = p + 0 by omega)) =
      prevD p h.hom ≫ eqToHom (congrArg (cx Y).X (add_zero p).symm) := by
    intro p
    rw [prevD_eq h.hom (show (ComplexShape.up ℤ).Rel (p + -1) p by
      show p + -1 + 1 = p
      omega), Category.assoc, eqToHom_trans]
    refine congrArg (h.hom p (p + -1) ≫ ·) ?_
    have nat : ∀ {a b : ℤ} (hab : a = b) (e : a = p + 0) (e' : b = p + 0),
        (cx Y).d (p + -1) a ≫ eqToHom (congrArg (cx Y).X e) =
          (cx Y).d (p + -1) b ≫ eqToHom (congrArg (cx Y).X e') := by
      rintro a b rfl e e'
      rfl
    exact nat (b := p) (by omega) (by omega) (by omega)
  rw [homotopyMatrix, differential_eq, differential_eq, flatHom_comp, flatHom_comp,
    flatHom_congr (show (1 : ℤ) + -1 = 0 by omega) _ _ fun p => (by
      simp only [Category.assoc]; exact hd p),
    flatHom_congr (show (-1 : ℤ) + 1 = 0 by omega) _ _ fun p => (by
      simp only [Category.assoc]; exact pd p),
    flatMap, flatMap, ← flatHom_add, ← flatHom_add]
  refine congrArg InducedCategory.Hom.hom (congrArg (flatHom 0) (funext fun p => ?_))
  rw [h.comm p, Preadditive.add_comp, Preadditive.add_comp]

/-- It has degree minus one. -/
theorem isOfDegree_homotopyMatrix (h : Homotopy f.hom g.hom) :
    IsOfDegree (homotopyMatrix h) (-1) :=
  isOfDegree_flatHom _ _

/-- It changes the sign. -/
theorem homotopyMatrix_comp_degreeSign (h : Homotopy f.hom g.hom) :
    (homotopyMatrix h ≫ degreeSign Y).hom = -(degreeSign X ≫ homotopyMatrix h).hom := by
  rw [homotopyMatrix, flatHom_comp_degreeSign, Int.negOnePow_neg, Int.negOnePow_one,
    Units.val_neg, Units.val_one, neg_one_zsmul]

end Matrices

variable {r : ℕ} {E : Type u'} [Category.{v'} E] [Preadditive E] {Φ : (Fin r → C) ⥤ E}
  (hΦ : AdditiveInEach Φ)

section OneEntry

variable {X Y : Fin r → Strict C} (f : X ⟶ Y) (i : Fin r) (g : X i ⟶ Y i)
  (h : Homotopy (f i).hom g.hom)

/-- The chain maps, with the signs before the place `i`. -/
def signedMap (j : Fin r) : flatObj (X j) ⟶ flatObj (Y j) :=
  if j < i then degreeSign (X j) ≫ flatMap (f j) else flatMap (f j)

/-- The homotopy at the place `i` among the signed chain maps. -/
def slotMap : ∀ j, flatObj (X j) ⟶ flatObj (Y j) :=
  Function.update (signedMap f i) i (homotopyMatrix h)

/-- The same as a map of tuples. -/
abbrev slotHomotopy : flatTuple.obj X ⟶ flatTuple.obj Y := slotMap f i g h

/-- At the place it is the homotopy. -/
theorem slotMap_self : slotMap f i g h i = homotopyMatrix h :=
  Function.update_self ..

/-- Elsewhere it is the signed chain map. -/
theorem slotMap_of_ne {j : Fin r} (hj : j ≠ i) : slotMap f i g h j = signedMap f i j :=
  Function.update_of_ne hj _ _

/-- It has degree minus one. -/
theorem isHomogeneous_slotHomotopy :
    IsHomogeneous (hΦ := hΦ) ((gradedTuple hΦ).map (slotHomotopy f i g h)) (-1) := by
  have deg : ∀ j, IsOfDegree (slotMap f i g h j) (if j = i then -1 else 0) := by
    intro j
    show IsOfDegree (slotMap f i g h j) _
    rcases eq_or_ne j i with rfl | hj
    · rw [slotMap_self, if_pos rfl]
      exact isOfDegree_homotopyMatrix h
    · rw [slotMap_of_ne f i g h hj, if_neg hj]
      unfold signedMap
      split_ifs
      · have := (isOfDegree_degreeSign (X := X j)).comp (isOfDegree_flat_map (f j))
        rw [add_zero] at this
        exact this
      · exact isOfDegree_flat_map (f j)
  have := isHomogeneous_map hΦ _ _ deg
  rwa [Finset.sum_ite_eq' Finset.univ i fun _ => (-1 : ℤ), if_pos (Finset.mem_univ i)] at this

/-- Off its own place and that of the homotopy, a summand of the differential commutes with the
signed chain maps. -/
theorem koszulAt_comp_signedMap {j k : Fin r} (hk : j ≠ k ∨ i < j) :
    koszulAt (X j) j k ≫ signedMap f i j = signedMap f i j ≫ koszulAt (Y j) j k := by
  unfold signedMap
  split_ifs with hji
  · have hs : koszulAt (X j) j k ≫ degreeSign (X j) =
        degreeSign (X j) ≫ koszulAt (X j) j k := by
      rcases lt_trichotomy j k with hjk | hjk | hjk
      · rw [koszulAt_of_lt hjk]
      · rcases hk with hk | hk
        · exact absurd hjk hk
        · exact absurd hji (lt_asymm hk)
      · rw [koszulAt_of_gt hjk, Category.id_comp, Category.comp_id]
    rw [← Category.assoc, hs, Category.assoc, Category.assoc, flatMap_comp_koszulAt]
  · exact (flatMap_comp_koszulAt (f j) j k).symm

/-- The homotopy on the whole sums. -/
abbrev slotMatrix : (bigTotal hΦ).obj X ⟶ (bigTotal hΦ).obj Y :=
  (gradedTuple hΦ).map (slotHomotopy f i g h)

/-- The summands of the differential at other places commute with the homotopy up to sign. -/
theorem koszul_comp_slotHomotopy {k : Fin r} (hk : k ≠ i) :
    (gradedTuple hΦ).map (koszul X k ≫ slotHomotopy f i g h) +
      (gradedTuple hΦ).map (slotHomotopy f i g h ≫ koszul Y k) = 0 := by
  rw [add_eq_zero_iff_eq_neg]
  have at_i := slotMap_self f i g h
  have off : ∀ {j}, j ≠ i → slotMap f i g h j = signedMap f i j := slotMap_of_ne f i g h
  rcases lt_or_gt_of_ne hk with hki | hki
  · refine gradedTuple_map_eq_neg _ _ k ?_ fun j hj => ?_
    · show (koszulAt (X k) k k ≫ slotMap f i g h k).hom =
        -(slotMap f i g h k ≫ koszulAt (Y k) k k).hom
      rw [off hk, koszulAt_self, koszulAt_self, signedMap, if_pos hki, ← Category.assoc,
        Category.assoc (degreeSign (X k)), flatMap_comp_differential]
      show (differential (X k) ≫ degreeSign (X k)).hom ≫ (flatMap (f k)).hom = _
      rw [differential_comp_degreeSign, Preadditive.neg_comp]
      exact congrArg Neg.neg (Category.assoc _ _ _)
    · show koszulAt (X j) j k ≫ slotMap f i g h j =
        slotMap f i g h j ≫ koszulAt (Y j) j k
      rcases eq_or_ne j i with rfl | hji
      · rw [at_i, koszulAt_of_gt hki, koszulAt_of_gt hki, Category.id_comp, Category.comp_id]
      · rw [off hji]
        exact koszulAt_comp_signedMap f i (Or.inl hj)
  · refine gradedTuple_map_eq_neg _ _ i ?_ fun j hj => ?_
    · show (koszulAt (X i) i k ≫ slotMap f i g h i).hom =
        -(slotMap f i g h i ≫ koszulAt (Y i) i k).hom
      rw [at_i, koszulAt_of_lt hki, koszulAt_of_lt hki, homotopyMatrix_comp_degreeSign, neg_neg]
    · show koszulAt (X j) j k ≫ slotMap f i g h j =
        slotMap f i g h j ≫ koszulAt (Y j) j k
      rw [off hj]
      refine koszulAt_comp_signedMap f i ?_
      rcases eq_or_ne j k with rfl | hjk
      · exact Or.inr hki
      · exact Or.inl hjk

/-- The defining equation of a homotopy, for the whole sums. -/
theorem bigTotal_map_eq :
    (bigTotal hΦ).map f =
      totalDiff hΦ X ≫ slotMatrix hΦ f i g h + slotMatrix hΦ f i g h ≫ totalDiff hΦ Y +
          (bigTotal hΦ).map (Function.update f i g) := by
  classical
  simp only [slotMatrix, totalDiff, Preadditive.comp_sum, Preadditive.sum_comp]
  simp only [← Functor.map_comp]
  rw [← Finset.sum_add_distrib,
    Finset.sum_eq_single i (fun k _ hk => koszul_comp_slotHomotopy hΦ f i g h hk)
      (fun hi => absurd (Finset.mem_univ i) hi)]
  let T := tupleMatrix hΦ
  let F : (fun j => (flatObj (X j)).mat) ⟶ fun j => (flatObj (Y j)).mat :=
    fun j => (flatMap (f j)).hom
  have left : ∀ j, (koszulAt (X j) j i ≫ slotMap f i g h j).hom =
      Function.update F i (differential (X i) ≫ homotopyMatrix h).hom j := by
    intro j
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self, koszulAt_self]
      exact congrArg (fun t => (differential (X j) ≫ t).hom) (slotMap_self f j g h)
    · rw [Function.update_of_ne hj, slotMap_of_ne f i g h hj, signedMap]
      refine congrArg InducedCategory.Hom.hom ?_
      rcases lt_or_gt_of_ne hj with hji | hji
      · rw [if_pos hji, koszulAt_of_lt hji, ← Category.assoc, degreeSign_comp_self,
          Category.id_comp]
      · rw [if_neg (lt_asymm hji), koszulAt_of_gt hji, Category.id_comp]
  have right : ∀ j, (slotMap f i g h j ≫ koszulAt (Y j) j i).hom =
      Function.update F i (homotopyMatrix h ≫ differential (Y i)).hom j := by
    intro j
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self, koszulAt_self]
      exact congrArg (fun t => (t ≫ differential (Y j)).hom) (slotMap_self f j g h)
    · rw [Function.update_of_ne hj, slotMap_of_ne f i g h hj, signedMap]
      refine congrArg InducedCategory.Hom.hom ?_
      rcases lt_or_gt_of_ne hj with hji | hji
      · rw [if_pos hji, koszulAt_of_lt hji, Category.assoc, flatMap_comp_degreeSign,
          ← Category.assoc, degreeSign_comp_self, Category.id_comp]
      · rw [if_neg (lt_asymm hji), koszulAt_of_gt hji, Category.comp_id]
  have third : ∀ j, (flatMap (Function.update f i g j)).hom =
      Function.update F i (flatMap g).hom j := by
    intro j
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  show T.map F = T.map (fun j => (koszulAt (X j) j i ≫ slotMap f i g h j).hom) +
    T.map (fun j => (slotMap f i g h j ≫ koszulAt (Y j) j i).hom) +
      T.map (fun j => (flatMap (Function.update f i g j)).hom)
  rw [funext left, funext right, funext third, ← additiveInEach_tupleMatrix hΦ,
    ← additiveInEach_tupleMatrix hΦ, ← homotopyMatrix_spec h, Function.update_eq_self]

/-- A homotopy in one entry gives one of the total complexes. -/
def totalHomotopy : Homotopy (totalMap hΦ f) (totalMap hΦ (Function.update f i g)) where
  hom n m := levelIncl hΦ X n ≫ slotMatrix hΦ f i g h ≫ levelProj hΦ Y m
  zero n m hnm := (isHomogeneous_slotHomotopy hΦ f i g h).between_eq_zero fun e => hnm (by
    show m + 1 = n
    omega)
  comm n := by
    have hp : (ComplexShape.up ℤ).Rel (n + -1) n := show n + -1 + 1 = n by omega
    rw [dNext_eq _ (rfl : (ComplexShape.up ℤ).Rel n (n + 1)), prevD_eq _ hp]
    show levelIncl hΦ X n ≫ (bigTotal hΦ).map f ≫ levelProj hΦ Y n =
      (levelIncl hΦ X n ≫ totalDiff hΦ X ≫ levelProj hΦ X (n + 1)) ≫
          (levelIncl hΦ X (n + 1) ≫ slotMatrix hΦ f i g h ≫
            levelProj hΦ Y n) +
        (levelIncl hΦ X n ≫ slotMatrix hΦ f i g h ≫
            levelProj hΦ Y (n + -1)) ≫
          (levelIncl hΦ Y (n + -1) ≫ totalDiff hΦ Y ≫ levelProj hΦ Y n) +
        levelIncl hΦ X n ≫ (bigTotal hΦ).map (Function.update f i g) ≫ levelProj hΦ Y n
    simp only [Category.assoc]
    rw [(isHomogeneous_totalDiff hΦ X).levelIncl_comp_assoc rfl,
      (isHomogeneous_slotHomotopy hΦ f i g h).levelIncl_comp_assoc rfl,
      bigTotal_map_eq hΦ f i g h]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]

end OneEntry

/-- Homotopic tuples of chain maps give homotopic maps of total complexes. -/
theorem quotient_totalMap_eq {X Y : Fin r → Strict C} (f g : X ⟶ Y)
    (hfg : ∀ j, (HomotopyCategory.quotient (Mat_ C) (ComplexShape.up ℤ)).map (f j).hom =
      (HomotopyCategory.quotient (Mat_ C) (ComplexShape.up ℤ)).map (g j).hom) :
    (HomotopyCategory.quotient (Mat_ E) (ComplexShape.up ℤ)).map (totalMap hΦ f) =
      (HomotopyCategory.quotient (Mat_ E) (ComplexShape.up ℤ)).map (totalMap hΦ g) := by
  suffices ∀ (s : Finset (Fin r)) (f : X ⟶ Y),
      (∀ j, (HomotopyCategory.quotient (Mat_ C) (ComplexShape.up ℤ)).map (f j).hom =
        (HomotopyCategory.quotient (Mat_ C) (ComplexShape.up ℤ)).map (g j).hom) →
      (∀ j ∉ s, f j = g j) →
      (HomotopyCategory.quotient (Mat_ E) (ComplexShape.up ℤ)).map (totalMap hΦ f) =
        (HomotopyCategory.quotient (Mat_ E) (ComplexShape.up ℤ)).map (totalMap hΦ g) from
    this Finset.univ f hfg fun j hj => absurd (Finset.mem_univ j) hj
  intro s
  induction s using Finset.induction with
  | empty =>
    intro f _ h
    rw [show f = g from funext fun j => h j (Finset.notMem_empty j)]
  | @insert a s _ ih =>
    intro f hfg h
    rw [HomotopyCategory.eq_of_homotopy _ _
      (totalHomotopy hΦ f a (g a) (HomotopyCategory.homotopyOfEq _ _ (hfg a)))]
    refine ih _ (fun j => ?_) fun j hj => ?_
    · rcases eq_or_ne j a with rfl | hj
      · rw [Function.update_self]
      · rw [Function.update_of_ne hj]
        exact hfg j
    · rcases eq_or_ne j a with rfl | hja
      · rw [Function.update_self]
      · rw [Function.update_of_ne hja]
        exact h j fun hm => (Finset.mem_insert.1 hm).elim hja hj

/-- The complexes of a tuple of objects of the homotopy category. -/
def strictOf (X : Fin r → BoundedHomotopyCategory (Mat_ C)) : Fin r → Strict C :=
  X

/-- A tuple of chosen chain maps in a tuple of classes. -/
def representatives {X Y : Fin r → BoundedHomotopyCategory (Mat_ C)} (φ : X ⟶ Y) :
    strictOf X ⟶ strictOf Y :=
  fun _ => InducedCategory.homMk (φ _).hom.out

/-- They lie in their classes. -/
theorem quotient_representatives {X Y : Fin r → BoundedHomotopyCategory (Mat_ C)} (φ : X ⟶ Y)
    (j : Fin r) : (HomotopyCategory.quotient (Mat_ C) (ComplexShape.up ℤ)).map
      (representatives φ j).hom = (φ j).hom :=
  HomotopyCategory.quotient_map_out (φ j).hom

/-- **The total complex on homotopy classes.** -/
def totalFunctor :
    (Fin r → BoundedHomotopyCategory (Mat_ C)) ⥤ BoundedHomotopyCategory (Mat_ E) where
  obj X := ⟨(HomotopyCategory.quotient _ _).obj (totalComplex hΦ (strictOf X)),
    isBounded_totalComplex hΦ (strictOf X)⟩
  map φ := ObjectProperty.homMk
    ((HomotopyCategory.quotient _ _).map (totalMap hΦ (representatives φ)))
  map_id X := ObjectProperty.hom_ext _ (by
    refine (quotient_totalMap_eq hΦ (representatives (𝟙 X)) (𝟙 (strictOf X))
      fun j => ?_).trans ?_
    · exact (quotient_representatives (𝟙 X) j).trans
        ((HomotopyCategory.quotient (Mat_ C) (ComplexShape.up ℤ)).map_id _).symm
    · exact (congrArg _ ((totalChain hΦ).map_id (strictOf X))).trans
        (CategoryTheory.Functor.map_id _ _))
  map_comp {X Y Z} φ ψ := ObjectProperty.hom_ext _ (by
    refine (quotient_totalMap_eq hΦ (representatives (φ ≫ ψ))
      (representatives φ ≫ representatives ψ) fun j => ?_).trans ?_
    · refine (quotient_representatives (φ ≫ ψ) j).trans (Eq.symm ?_)
      exact ((HomotopyCategory.quotient (Mat_ C) (ComplexShape.up ℤ)).map_comp _ _).trans
        (congrArg₂ (· ≫ ·) (quotient_representatives φ j) (quotient_representatives ψ j))
    · exact (congrArg _ ((totalChain hΦ).map_comp _ _)).trans (Functor.map_comp _ _ _))

end FoamCat.KirbyComplexes

end
