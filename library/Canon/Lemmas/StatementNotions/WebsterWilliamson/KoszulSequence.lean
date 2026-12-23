import Canon.Lemmas.StatementNotions.WebsterWilliamson.Resolution
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ShiftedMaps
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Koszul complexes in a triangulated category

Morphisms `z i : E ⟶ E⟦2⟧`, for `i` in `Fin n`, define a sequence of morphisms whose `j`-th object
is the sum, over the subsets with `j` elements, of copies of `E⟦-2 j⟧`. A cohomological functor
turns it into the Koszul complex of the operators that the `z i` define on the groups of `E`.
-/

open CategoryTheory Limits Pretriangulated

namespace StatementNotions.WebsterWilliamson

universe v u w w'

/-- The subsets of `Fin n` with `j` elements. -/
abbrev Sets (n j : ℕ) : Type :=
  {I : Finset (Fin n) // I.card = j}

/-- A subset with one more element. -/
def Sets.insert {n j : ℕ} (J : Sets n j) (a : {a // a ∉ J.1}) : Sets n (j + 1) :=
  ⟨Insert.insert a.1 J.1, by rw [Finset.card_insert_of_notMem a.2, J.2]⟩

/-- The sign of an element that is added to a subset. -/
def Sets.sign {n j : ℕ} (J : Sets n j) (a : {a // a ∉ J.1}) : ℤ :=
  (-1) ^ ((Insert.insert a.1 J.1).filter (· < a.1)).card

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] {E : C} {n : ℕ}

variable [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

variable (E n) in
/-- The objects of the Koszul complex. -/
noncomputable def koszulObj (j : ℕ) : C :=
  ⨁ fun _ : Sets n j => E⟦(-2 : ℤ) * j⟧

/-- The inclusions of the summands. -/
noncomputable def koszulι {j : ℕ} (J : Sets n j) : E⟦(-2 : ℤ) * j⟧ ⟶ koszulObj E n j :=
  biproduct.ι (fun _ : Sets n j => E⟦(-2 : ℤ) * j⟧) J

/-- The projections to the summands. -/
noncomputable def koszulπ {j : ℕ} (J : Sets n j) : koszulObj E n j ⟶ E⟦(-2 : ℤ) * j⟧ :=
  biproduct.π (fun _ : Sets n j => E⟦(-2 : ℤ) * j⟧) J

theorem koszulι_koszulπ {j : ℕ} (J : Sets n j) :
    koszulι J ≫ koszulπ J = 𝟙 (E⟦(-2 : ℤ) * j⟧) :=
  biproduct.ι_π_self _ J

theorem koszulι_koszulπ_of_ne {j : ℕ} {J J' : Sets n j} (h : J ≠ J') :
    koszulι J ≫ koszulπ J' = (0 : E⟦(-2 : ℤ) * j⟧ ⟶ _) :=
  biproduct.ι_π_ne _ h

theorem sum_koszulπ_koszulι (j : ℕ) : ∑ J, koszulπ J ≫ koszulι J = 𝟙 (koszulObj E n j) :=
  biproduct.total

theorem koszul_hom_ext {j : ℕ} {T : C} {f g : T ⟶ koszulObj E n j}
    (h : ∀ J, f ≫ koszulπ J = g ≫ koszulπ J) : f = g :=
  biproduct.hom_ext _ _ h

/-- The differentials of the Koszul complex. -/
noncomputable def koszulD (z : Fin n → ShiftedHom E E (2 : ℤ)) (j : ℕ) :
    koszulObj E n (j + 1) ⟶ koszulObj E n j :=
  biproduct.lift fun J => ∑ a, J.sign a • koszulπ (J.insert a) ≫ between (z a.1) (by lia)

theorem koszulD_koszulπ (z : Fin n → ShiftedHom E E (2 : ℤ)) (j : ℕ) (J : Sets n j) :
    koszulD z j ≫ koszulπ J =
      ∑ a, J.sign a • koszulπ (J.insert a) ≫ between (z a.1) (by lia) :=
  biproduct.lift_π _ J

section Groups

variable {k : Type w} [Ring k] (F : C ⥤ ModuleCat.{w'} k) [F.IsHomological] [F.ShiftSequence ℤ]

/-- The groups of an object of the Koszul complex are families of elements of groups of `E`. -/
noncomputable def koszulGroupEquiv (j : ℕ) {a s : ℤ} (h : (-2 : ℤ) * j + a = s) :
    (F.shift a).obj (koszulObj E n j) ≃ₗ[k] (Sets n j → (F.shift s).obj E) where
  toFun x J := F.shiftMap (koszulπ J) a s h x
  map_add' x y := funext fun J => map_add _ x y
  map_smul' c x := funext fun J => map_smul _ c x
  invFun f := ∑ J, (F.shift a).map (koszulι J) ((F.shiftIso _ a s h).inv.app E (f J))
  left_inv x := by
    have h1 : ∀ J : Sets n j, (F.shift a).map (koszulι J)
        ((F.shiftIso _ a s h).inv.app E (F.shiftMap (koszulπ J) a s h x)) =
        (F.shift a).map (koszulπ J ≫ koszulι J) x := fun J => by
      rw [Functor.shiftMap, ConcreteCategory.comp_apply,
        ← ConcreteCategory.comp_apply ((F.shiftIso _ a s h).hom.app E), Iso.hom_inv_id_app,
        ConcreteCategory.id_apply, Functor.map_comp, ConcreteCategory.comp_apply]
    refine (Finset.sum_congr rfl fun J _ => h1 J).trans ?_
    rw [← LinearMap.sum_apply, ← ModuleCat.hom_sum, ← Functor.map_sum, sum_koszulπ_koszulι,
      CategoryTheory.Functor.map_id]
    rfl
  right_inv f := by
    funext J
    have h1 : ∀ J', F.shiftMap (koszulπ J) a s h ((F.shift a).map (koszulι J')
        ((F.shiftIso _ a s h).inv.app E (f J'))) = if J' = J then f J else 0 := fun J' => by
      rw [← ConcreteCategory.comp_apply, ← F.shiftMap_comp']
      split_ifs with hJ
      · subst hJ
        rw [koszulι_koszulπ, Functor.shiftMap, CategoryTheory.Functor.map_id, Category.id_comp,
          ← ConcreteCategory.comp_apply, Iso.inv_hom_id_app, ConcreteCategory.id_apply]
      · rw [koszulι_koszulπ_of_ne hJ, F.shiftMap_zero]
        rfl
    refine (map_sum (F.shiftMap (koszulπ J) a s h).hom _ _).trans
      ((Finset.sum_congr rfl fun J' _ => h1 J').trans ?_)
    rw [Finset.sum_ite_eq' _ J, if_pos (Finset.mem_univ J)]

/-- A cohomological functor turns the differentials into those of a Koszul complex. -/
theorem koszulGroupEquiv_koszulD (z : Fin n → ShiftedHom E E (2 : ℤ)) (j : ℕ) {a s s' : ℤ}
    (h : (-2 : ℤ) * (j + 1 : ℕ) + a = s) (h' : (-2 : ℤ) * j + a = s') (hs : 2 + s = s')
    (x : (F.shift a).obj (koszulObj E n (j + 1))) (J : Sets n j) :
    koszulGroupEquiv F j h' ((F.shift a).map (koszulD z j) x) J =
      ∑ b, J.sign b • F.shiftMap (z b.1) s s' hs (koszulGroupEquiv F (j + 1) h x (J.insert b)) := by
  have h1 : F.shiftMap (koszulD z j ≫ koszulπ J) a s' h' =
      ∑ b, J.sign b • F.shiftMap (koszulπ (J.insert b)) a s h ≫ F.shiftMap (z b.1) s s' hs := by
    rw [koszulD_koszulπ, Functor.shiftMap, Functor.map_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Functor.map_zsmul, Preadditive.zsmul_comp]
    congr 1
    refine (F.shiftMap_comp' _ _ a s' h').trans ?_
    rw [shiftMap_between F _ _ h h' hs]
    exact (Category.assoc _ _ _).symm
  have h2 := F.shiftMap_comp' (koszulD z j) (koszulπ J) a s' h'
  refine (congrArg (fun f => f.hom x) (h2.symm.trans h1)).trans ?_
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  rfl

end Groups

end StatementNotions.WebsterWilliamson
