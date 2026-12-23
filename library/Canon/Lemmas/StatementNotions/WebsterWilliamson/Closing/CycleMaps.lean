import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.CycleClasses
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Maps of the classes of cycles

The classes of the cycles of a complex of extension groups are natural: an exact functor, a map of
complexes and the product with a class map the class of a cycle to the class of its image.

## Main definitions

* `StatementNotions.WebsterWilliamson.extPull`: the inverse image of classes along an exact functor
  and a map, followed by the product with a class.

## Main results

* `StatementNotions.WebsterWilliamson.cyclesClass_comp`: the classes of the exact sequences are
  natural.
* `StatementNotions.WebsterWilliamson.IsCycleClass.pull`: the classes of the cycles are natural.
-/

universe w w' v v' u u'

open CategoryTheory Abelian Limits TensorProduct

noncomputable section

namespace StatementNotions.WebsterWilliamson

open Edge

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

section Maps

variable {R : Type} [CommRing R] [Linear R A] [Linear R B] [F.Linear R]
  {K : Type} [CommRing K] [Algebra R K] [HasExt.{w} A] [HasExt.{w'} B] {X Y Z : A}

variable (R K) in
/-- The values of an exact functor on classes, with coefficients in `K`. -/
def extFunctorMap (X Y : A) (n : ℕ) : K ⊗[R] Ext X Y n →ₗ[K] K ⊗[R] Ext (F.obj X) (F.obj Y) n :=
  (F.mapExtLinearMap R X Y n).baseChange K

theorem extFunctorMap_extPre {m n n' : ℕ} (u : Ext X Y m) (h : m + n = n') (x : K ⊗[R] Ext Y Z n) :
    extFunctorMap F R K X Z n' (extPre R K u Z h x) =
      extPre R K (u.mapExactFunctor F) (F.obj Z) h (extFunctorMap F R K Y Z n x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c x => exact congrArg (c ⊗ₜ ·) (Ext.mapExactFunctor_comp F u x h)

end Maps

variable {C : CochainComplex A ℤ} {D : CochainComplex B ℤ}
  (f : D ⟶ (F.mapHomologicalComplex _).obj C)

/-- A map of complexes on the cycles. -/
def functorCyclesMap (j : ℤ) : D.cycles j ⟶ F.obj (C.cycles j) :=
  HomologicalComplex.cyclesMap f j ≫ ((C.sc j).mapCyclesIso F).hom

theorem functorCyclesMap_iCycles (j : ℤ) :
    functorCyclesMap F f j ≫ F.map (C.iCycles j) = D.iCycles j ≫ f.f j := by
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg _ (ShortComplex.mapCyclesIso_hom_iCycles (C.sc j) F)).trans ?_
  exact HomologicalComplex.cyclesMap_i f j

/-- A map of complexes on the cycles of two successive degrees. -/
def functorCyclesSequenceMap (i j : ℤ) : cyclesSequence D i j ⟶ (cyclesSequence C i j).map F where
  τ₁ := functorCyclesMap F f i
  τ₂ := f.f i
  τ₃ := functorCyclesMap F f j
  comm₁₂ := functorCyclesMap_iCycles F f i
  comm₂₃ := by
    refine (cancel_mono (F.map (C.iCycles j))).1 ?_
    have h₁ : D.toCycles i j ≫ functorCyclesMap F f j ≫ F.map (C.iCycles j) = D.d i j ≫ f.f j :=
      (congrArg _ (functorCyclesMap_iCycles F f j)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f.f j) (D.toCycles_i i j)))
    have h₂ : F.map (C.toCycles i j) ≫ F.map (C.iCycles j) = F.map (C.d i j) :=
      (F.map_comp _ _).symm.trans (congrArg F.map (C.toCycles_i i j))
    exact ((Category.assoc _ _ _).trans ((congrArg (f.f i ≫ ·) h₂).trans (f.comm i j))).trans
      (h₁.symm.trans (Category.assoc _ _ _).symm)

theorem cyclesMap_functorCyclesMap {s : D ⟶ D} {t : C ⟶ C}
    (h : s ≫ f = f ≫ (F.mapHomologicalComplex _).map t) (j : ℤ) :
    HomologicalComplex.cyclesMap s j ≫ functorCyclesMap F f j =
      functorCyclesMap F f j ≫ F.map (HomologicalComplex.cyclesMap t j) := by
  refine (cancel_mono (F.map (C.iCycles j))).1 ?_
  have h₁ := HomologicalComplex.congr_hom h j
  have h₂ : F.map (HomologicalComplex.cyclesMap t j) ≫ F.map (C.iCycles j) =
      F.map (C.iCycles j) ≫ F.map (t.f j) := by
    rw [← F.map_comp, HomologicalComplex.cyclesMap_i, F.map_comp]
  rw [Category.assoc, Category.assoc, h₂, functorCyclesMap_iCycles,
    ← Category.assoc (functorCyclesMap F f j), functorCyclesMap_iCycles]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ f.f j) (HomologicalComplex.cyclesMap_i s j)).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (D.iCycles j ≫ ·) h₁).trans
    (Category.assoc _ _ _).symm)

variable [HasExt.{w} A] [HasExt.{w'} B] (hC : ∀ p : ℤ, 0 < p → C.ExactAt p)
  (hD : ∀ p : ℤ, 0 < p → D.ExactAt p)

theorem boundaryClass_comp (j : ℕ) : (boundaryClass hD j).comp
    (Ext.mk₀ (functorCyclesMap F f j)) (add_zero 1) =
      (Ext.mk₀ (functorCyclesMap F f (j + 1 : ℕ))).comp ((boundaryClass hC j).mapExactFunctor F)
        (zero_add 1) := by
  let hS := cyclesSequence_shortExact (C := C) (i := j) (j := (j + 1 : ℕ)) (by simp)
    (hC _ (by positivity))
  refine (ShortComplex.ShortExact.extClass_naturality
    (cyclesSequence_shortExact (i := j) (j := (j + 1 : ℕ)) (by simp) (hD _ (by positivity)))
    (hS.map_of_exact F) (functorCyclesSequenceMap F f j (j + 1 : ℕ))).trans ?_
  exact congrArg (fun u => (Ext.mk₀ (functorCyclesMap F f (j + 1 : ℕ))).comp u (zero_add 1))
    (Ext.mapExactFunctor_extClass F hS).symm

/-- The classes of the exact sequences are natural. -/
theorem cyclesClass_comp (j : ℕ) : (cyclesClass hD j).comp
    (Ext.mk₀ (functorCyclesMap F f (0 : ℕ))) (add_zero j) =
      (Ext.mk₀ (functorCyclesMap F f j)).comp ((cyclesClass hC j).mapExactFunctor F)
        (zero_add j) := by
  induction j with
  | zero =>
    rw [cyclesClass, cyclesClass, Ext.mapExactFunctor_mk₀, F.map_id, Ext.mk₀_id_comp,
      Ext.comp_mk₀_id]
  | succ j ih =>
    rw [cyclesClass, cyclesClass, Ext.mapExactFunctor_comp, Ext.comp_assoc_of_third_deg_zero, ih,
      ← Ext.comp_assoc_of_second_deg_zero, boundaryClass_comp F f hC hD]
    exact Ext.comp_assoc _ _ _ _ _ (by omega)

section Classes

variable {R : Type} [CommRing R] [Linear R A] [Linear R B] [F.Linear R] {K : Type} [Field K]
  [Algebra R K] {L : A} {L' : B} {c : ℕ} (u : Ext (F.obj L) L' c)

variable (R K) in
/-- The inverse image of classes along an exact functor and a map, followed by the product with a
class. -/
def extPull {X : A} {X' : B} (g : X' ⟶ F.obj X) {n n' : ℕ} (h : n + c = n') :
    K ⊗[R] Ext X L n →ₗ[K] K ⊗[R] Ext X' L' n' :=
  extPost R K X' u h ∘ₗ extPre R K (Ext.mk₀ g) (F.obj L) (zero_add n) ∘ₗ extFunctorMap F R K X L n

theorem extPull_extPre {X Y : A} {X' Y' : B} {m : ℕ} {v : Ext X Y m} {v' : Ext X' Y' m}
    {g : X' ⟶ F.obj X} {g' : Y' ⟶ F.obj Y}
    (hv : v'.comp (Ext.mk₀ g') (add_zero m) = (Ext.mk₀ g).comp (v.mapExactFunctor F) (zero_add m))
    {n₁ n₂ n₃ n₄ : ℕ} (h₁ : m + n₁ = n₂) (h₂ : n₂ + c = n₄) (h₃ : n₁ + c = n₃) (h₄ : m + n₃ = n₄)
    (x : K ⊗[R] Ext Y L n₁) :
    extPull F R K u g h₂ (extPre R K v L h₁ x) = extPre R K v' L' h₄ (extPull F R K u g' h₃ x) := by
  change extPost R K _ u h₂ (extPre R K _ _ _ (extFunctorMap F R K _ _ _ _)) = _
  rw [extFunctorMap_extPre, extPre_extPre _ _ _ _ (zero_add m) h₁, ← hv,
    ← extPre_extPre _ _ (zero_add n₁) h₁ (add_zero m) h₁, extPost_extPre _ _ _ _ h₃ h₄]
  rfl

variable {s : D ⟶ D} {t : C ⟶ C} (h : s ≫ f = f ≫ (F.mapHomologicalComplex _).map t)

include h in
/-- The classes of the cycles are natural. -/
theorem IsCycleClass.pull {α : K} {j n a n' a' : ℕ} {ha : j + n = a} (hn : n + c = n')
    (ha' : a + c = a') (ha'' : j + n' = a') {x : K ⊗[R] Ext (C.X j) L a}
    {y : K ⊗[R] Ext (C.cycles (0 : ℕ)) L n} (hxy : IsCycleClass hC t α ha x y) :
    IsCycleClass hD s α ha'' (extPull F R K u (f.f j) ha' x)
      (extPull F R K u (functorCyclesMap F f (0 : ℕ)) hn y) where
  mem_eigenspace := by
    refine map_mem_maxGenEigenspace (f := extOperator C R K t L n) _ (fun y => ?_) hxy.1
    refine extPull_extPre F u ?_ (zero_add n) hn hn (zero_add n') y
    rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀,
      cyclesMap_functorCyclesMap F f h]
  eq := by
    refine (extPull_extPre F u (cyclesClass_comp F f hC hD j) ha ha' hn ha'' y).symm.trans ?_
    rw [hxy.2]
    refine extPull_extPre F u ?_ (zero_add a) ha' ha' (zero_add a') x
    rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
    exact (Ext.mk₀_comp_mk₀ _ _).trans (congrArg Ext.mk₀ (functorCyclesMap_iCycles F f j).symm)

end Classes

end StatementNotions.WebsterWilliamson
