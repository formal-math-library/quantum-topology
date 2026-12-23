import Canon.Lemmas.StatementNotions.WebsterWilliamson.ClassOperators
import Canon.Lemmas.StatementNotions.WebsterWilliamson.KoszulModel
import Canon.Lemmas.StatementNotions.WebsterWilliamson.KoszulSequence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ShiftTransformation
import Canon.Lemmas.StatementNotions.WebsterWilliamson.TowerGroups
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Functors to complexes on a Koszul tower

Let `N` be a functor to complexes of modules. Its values on the terms of a Koszul tower are the
chains of a Koszul complex, with the differentials of `N` and of the tower. The elements of its
value on the first object of the tower that the boundary maps carry to the `j`-th term are the
cycles of this complex.
-/

open CategoryTheory Limits Pretriangulated

namespace StatementNotions.WebsterWilliamson

universe v u w w'

/-- The cohomology of a complex of modules as a quotient of the cocycles. -/
noncomputable def homologyQuotient {k : Type w} [Ring k] (L : CochainComplex (ModuleCat.{w'} k) ℤ)
    (c : ℤ) : L.homology c ≃ₗ[k] (LinearMap.ker (L.d c (c + 1)).hom ⧸
    (LinearMap.range (L.d (c - 1) c).hom).submoduleOf (LinearMap.ker (L.d c (c + 1)).hom)) :=
  (ShortComplex.homologyMapIso (L.isoSc' (c - 1) c (c + 1) (by simp) (by simp)) ≪≫
    (L.sc' (c - 1) c (c + 1)).moduleCatHomologyIso).toLinearEquiv ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (by
      ext x
      exact exists_congr fun y => Subtype.ext_iff)

section Shift

variable {C A : Type*} [Category* C] [Category* A] [HasShift C ℤ] {F G : C ⥤ A}
  [F.ShiftSequence ℤ] [G.ShiftSequence ℤ]

variable (F) in
theorem isoShift_zero_hom_app (X : C) : (F.isoShift (0 : ℤ)).hom.app X =
    F.map ((shiftFunctorZero C ℤ).hom.app X) ≫ (F.isoShiftZero ℤ).inv.app X := by
  refine Eq.trans ?_ ((F.isoShiftZero ℤ).inv.naturality _).symm
  exact congrArg ((F.isoShiftZero ℤ).inv.app _ ≫ ·) (F.shiftIso_zero_hom_app 0 X)

theorem isoShiftZero_comp_shiftTrans (θ : F ⟶ G) (X : C) :
    (F.isoShiftZero ℤ).inv.app X ≫ (shiftTrans θ (0 : ℤ)).app X =
      θ.app X ≫ (G.isoShiftZero ℤ).inv.app X := by
  have h := θ.naturality ((shiftFunctorZero C ℤ).hom.app X)
  rw [← cancel_epi (F.map ((shiftFunctorZero C ℤ).hom.app X)), ← Category.assoc,
    ← isoShift_zero_hom_app]
  refine ((F.isoShift (0 : ℤ)).hom_inv_id_app_assoc X _).trans ?_
  refine (congrArg (θ.app (X⟦(0 : ℤ)⟧) ≫ ·) (isoShift_zero_hom_app G X)).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h.symm).trans (Category.assoc _ _ _))

variable (F) in
theorem shiftMap_comp_isoShift {X Y : C} {m : ℤ} (f : ShiftedHom X Y m) {s s' : ℤ} (h : s + m = s')
    (h' : m + s = s') : F.shiftMap f s s' h' ≫ (F.isoShift s').inv.app Y =
      (F.isoShift s).inv.app X ≫ F.map (between f h) := by
  have aux {W X Y Z : A} (i : W ≅ X) (j : Y ≅ Z) {a : X ⟶ Z} {b : W ⟶ Y}
      (hab : i.hom ≫ a = b ≫ j.hom) : a ≫ j.inv = i.inv ≫ b := by
    rw [Iso.eq_inv_comp, ← Category.assoc, hab, Category.assoc, j.hom_inv_id, Category.comp_id]
  refine aux ((F.isoShift s).app X) ((F.isoShift s').app Y) ?_
  refine (F.isoShift_hom_naturality_assoc s f _).symm.trans ?_
  refine (congrArg (F.map ((shiftFunctor C s).map f) ≫ ·) (isoShift_hom_app_comp h' Y)).trans ?_
  rw [between, F.map_comp, Category.assoc]
  rfl

variable {k : Type w} [Ring k] {F G : C ⥤ ModuleCat.{w'} k} [F.ShiftSequence ℤ]
  [G.ShiftSequence ℤ] {X U : C} (e : X ≅ U)

variable (F) in
/-- An element of a value of a functor, as an element in degree zero for an isomorphic object. -/
noncomputable def start : F.obj U →ₗ[k] (F.shift (0 : ℤ)).obj X :=
  (F.map e.inv ≫ (F.isoShiftZero ℤ).inv.app X).hom

theorem start_bijective : Function.Bijective (start F e) :=
  ConcreteCategory.bijective_of_isIso (F.map e.inv ≫ (F.isoShiftZero ℤ).inv.app X)

theorem start_shiftTrans (θ : F ⟶ G) (x : F.obj U) :
    start G e (θ.app U x) = (shiftTrans θ (0 : ℤ)).app X (start F e x) := by
  have h : (F.map e.inv ≫ (F.isoShiftZero ℤ).inv.app X) ≫ (shiftTrans θ (0 : ℤ)).app X =
      θ.app U ≫ G.map e.inv ≫ (G.isoShiftZero ℤ).inv.app X := by
    rw [Category.assoc, isoShiftZero_comp_shiftTrans, θ.naturality_assoc]
  exact (ConcreteCategory.congr_hom h x).symm

end Shift

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

section Natural

variable {k : Type w} [Field k] {F G : C ⥤ ModuleCat.{w'} k} [F.IsHomological] [F.ShiftSequence ℤ]
  [G.IsHomological] [G.ShiftSequence ℤ] (θ : F ⟶ G)

/-- The groups of a Koszul tower are natural in the functor. -/
theorem koszulGroupEquiv_shiftTrans {E : C} {n : ℕ} (j : ℕ) {a s : ℤ} (h : (-2 : ℤ) * j + a = s)
    (x : (F.shift a).obj (koszulObj E n j)) (J : Sets n j) :
    koszulGroupEquiv G j h ((shiftTrans θ a).app _ x) J =
      (shiftTrans θ s).app _ (koszulGroupEquiv F j h x J) :=
  (ConcreteCategory.congr_hom (shiftMap_comp_shiftTrans θ (koszulπ J) h) x).symm

variable {P : ℕ → C} {d : ∀ j, P (j + 1) ⟶ P j} {T : TriangleTower d} (O : T.Operator F)
  (O' : T.Operator G) (hT : ∃ m, ∀ j, m ≤ j → IsZero (T.N j)) (a : ℕ → ℤ)
  (ha : ∀ j, a j + 1 = a (j + 1))

/-- The iterated boundary maps are natural in the functor. -/
theorem iter_shiftTrans (j : ℕ) (x : (F.shift (a 0)).obj (T.N 0)) :
    (O'.layered hT).iter a ha j ((shiftTrans θ (a 0)).app _ x) =
      (shiftTrans θ (a j)).app _ ((O.layered hT).iter a ha j x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    refine (congrArg ((O'.layered hT).bound j _ _ (ha j)) ih).trans ?_
    exact (ConcreteCategory.congr_hom (shiftMap_comp_shiftTrans θ (T.bound j)
      (by have := ha j; omega : 1 + a j = a (j + 1))) _).symm

end Natural

/-- The functor to the terms in position `c`. -/
abbrev position {k : Type w} [Ring k] (N : C ⥤ CochainComplex (ModuleCat.{w'} k) ℤ) (c : ℤ) :
    C ⥤ ModuleCat.{w'} k :=
  N ⋙ HomologicalComplex.eval _ _ c

variable {k : Type} [Field k] {N : C ⥤ CochainComplex (ModuleCat.{w'} k) ℤ}
  [∀ c, (position N c).IsHomological] [∀ c, (position N c).ShiftSequence ℤ] {E : C} {n : ℕ}
  (K : ClassFamily E n) {r : ℤ}

/-- The groups of the Koszul complex as chains. -/
noncomputable def chainEquiv (c : ℤ) (j : ℕ) {a s : ℤ} (h : (-2 : ℤ) * j + a = s + r) :
    ((position N c).shift a).obj (koszulObj E n j) ≃ₗ[k]
      (Sets n j → ((K.operators r).outer N).X s c) :=
  koszulGroupEquiv (position N c) j h ≪≫ₗ LinearEquiv.piCongrRight fun _ =>
    (((position N c).isoShift (s + r)).app E).symm.toLinearEquiv

theorem chainEquiv_koszulD (c : ℤ) (j : ℕ) {a s s' : ℤ} (h : (-2 : ℤ) * (j + 1 : ℕ) + a = s + r)
    (h' : (-2 : ℤ) * j + a = s' + r) (hs : s + 2 = s')
    (x : ((position N c).shift a).obj (koszulObj E n (j + 1))) :
    chainEquiv K c j h' (((position N c).shift a).map (koszulD (K.xl - K.xr) j) x) =
      ((K.operators r).outer N).koszul rfl hs c (chainEquiv K c (j + 1) h x) := by
  funext J
  have h1 := koszulGroupEquiv_koszulD (position N c) (K.xl - K.xr) j h h' (by omega) x J
  have h2 (z : ShiftedHom E E (2 : ℤ)) (y : ((position N c).shift (s + r)).obj E) :
      ((position N c).isoShift (s' + r)).inv.app E
        ((position N c).shiftMap z (s + r) (s' + r) (by omega) y) =
      (position N c).map (between z (by omega)) (((position N c).isoShift (s + r)).inv.app E y) :=
    ConcreteCategory.congr_hom (shiftMap_comp_isoShift (position N c) z (by omega) (by omega)) y
  have h3 (a : Fin n) (y : ((position N c).shift (s + r)).obj E) :
      ((position N c).isoShift (s' + r)).inv.app E
        ((position N c).shiftMap ((K.xl - K.xr) a) (s + r) (s' + r) (by omega) y) =
      (((K.operators r).outer N).xl a c hs - ((K.operators r).outer N).xr a c hs)
        (((position N c).isoShift (s + r)).inv.app E y) := by
    have h4 : (position N c).shiftMap ((K.xl - K.xr) a) (s + r) (s' + r) (by omega) =
        (position N c).shiftMap (K.xl a) (s + r) (s' + r) (by omega) -
          (position N c).shiftMap (K.xr a) (s + r) (s' + r) (by omega) := by
      simp only [Functor.shiftMap, Pi.sub_apply, Functor.map_sub, Preadditive.sub_comp]
    rw [h4]
    refine (map_sub (((position N c).isoShift (s' + r)).inv.app E).hom _ _).trans ?_
    exact congrArg₂ (· - ·) (h2 _ _) (h2 _ _)
  refine (congrArg (((position N c).isoShift (s' + r)).inv.app E) h1).trans ?_
  refine (map_sum (((position N c).isoShift (s' + r)).inv.app E).hom _ _).trans
    (Finset.sum_congr rfl fun b _ => ?_)
  refine (map_zsmul (((position N c).isoShift (s' + r)).inv.app E).hom _ _).trans ?_
  exact congrArg (J.sign b • ·) (h3 b.1 _)

variable (N) in
/-- The differential between two positions. -/
def differential (c c' : ℤ) : position N c ⟶ position N c' where
  app X := (N.obj X).d c c'
  naturality _ _ f := (N.map f).comm c c'

theorem chainEquiv_differential {c c' : ℤ} (hc : c + 1 = c') (j : ℕ) {a s : ℤ}
    (h : (-2 : ℤ) * j + a = s + r) (x : ((position N c).shift a).obj (koszulObj E n j)) :
    chainEquiv K c' j h ((shiftTrans (differential N c c') a).app _ x) =
      fun J => ((K.operators r).outer N).d s hc (chainEquiv K c j h x J) := by
  funext J
  have h1 : (shiftTrans (differential N c c') (s + r)).app E ≫
      ((position N c').isoShift (s + r)).inv.app E =
        ((position N c).isoShift (s + r)).inv.app E ≫ (differential N c c').app (E⟦s + r⟧) := by
    simp [shiftTrans]
  exact (congrArg (((position N c').isoShift (s + r)).inv.app E)
    (koszulGroupEquiv_shiftTrans (differential N c c') j h x J)).trans
      (ConcreteCategory.congr_hom h1 _)

variable {K} {T : TriangleTower (koszulD (K.xl - K.xr))}
  (hT : ∃ m, ∀ j, m ≤ j → IsZero (T.N j)) (O : ∀ c, T.Operator (position N c))

/-- The cycles of a layer are the cycles of the Koszul complex. -/
theorem mem_cycles_iff_koszul (c : ℤ) {j : ℕ} {s : ℤ} (h : (-2 : ℤ) * j + j = s + r)
    (x : ((position N c).shift (j : ℤ)).obj (koszulObj E n j)) :
    x ∈ ((O c).layered hT).cycles (fun i => i) j ↔
      ∀ i (hi : i + 1 = j),
        ((K.operators r).outer N).koszul hi rfl c (chainEquiv K c j h x) = 0 := by
  cases j with
  | zero => exact ⟨fun _ i hi => absurd hi (Nat.succ_ne_zero i), fun _ => trivial⟩
  | succ i =>
    have h1 := chainEquiv_koszulD K c i h (show _ = s + 2 + r by push_cast at h ⊢; omega) rfl x
    have h2 : ((O c).layered hT).d i (i + 1 : ℕ) x =
        ((position N c).shift ((i + 1 : ℕ) : ℤ)).map (koszulD (K.xl - K.xr) i) x := by
      rw [← T.proj_incl i, Functor.map_comp]
      rfl
    constructor
    · rintro hx i' hi
      obtain rfl : i' = i := Nat.succ_injective hi
      exact h1.symm.trans ((congrArg _ (h2.symm.trans hx)).trans (map_zero _))
    · exact fun hx => h2.trans ((chainEquiv K c i _).map_eq_zero_iff.1 (h1.trans (hx i rfl)))

end StatementNotions.WebsterWilliamson
