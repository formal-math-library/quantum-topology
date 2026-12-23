import Canon.Lemmas.StatementNotions.EtaleCohomology.ExtLift
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.VertexClasses

/-!
# Direct images of the classes of cycles

Let an exact functor be bijective on the extensions by an object `M`, as the restriction of sheaves
to an open subset that contains the support of `M`. Then a map to `M` and a class on `M` give a
direct image of extension groups. It respects the classes of the cycles of complexes, in particular
those of the Koszul cycles of cubes.

## Main definitions

* `StatementNotions.WebsterWilliamson.extImage`: the direct image of classes.

## Main results

* `StatementNotions.WebsterWilliamson.extImage_extPre`: the direct image is linear.
* `StatementNotions.WebsterWilliamson.IsCycleClass.image`: the classes of the cycles.
* `StatementNotions.WebsterWilliamson.IsCycleClass.image_vertexSum`: the classes of the Koszul cycles.
-/

universe w w' v v' u u'

open CategoryTheory Abelian Limits TensorProduct

noncomputable section

namespace StatementNotions.WebsterWilliamson

open Edge EtaleCohomology

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] {B : Type u'} [Category.{v'} B]
  [Abelian B] [HasExt.{w'} B] {R : Type} [CommRing R] [Linear R A] [Linear R B] {K : Type} [Field K]
  [Algebra R K] (V : A ⥤ B) [V.Additive] [V.Linear R] [PreservesFiniteLimits V]
  [PreservesFiniteColimits V] {L M L₂ : A} {L' : B} (f : V.obj L ≅ L') (r : L ⟶ M)
  (hM : ∀ X n, Function.Bijective (V.mapExtAddHom X M n)) {d : ℕ} (τ : Ext M L₂ d)

section

variable {X W : A} {X' W' : B} {e : V.obj X ≅ X'} {e' : V.obj W ≅ W'}

variable (R) in
theorem extMap_eq_iff {m : ℕ} {v : Ext W X m} {v' : Ext W' X' m} : extMap R V e' e m v = v' ↔
    v'.comp (Ext.mk₀ e.inv) (add_zero m) =
      (Ext.mk₀ e'.inv).comp (v.mapExactFunctor V) (zero_add m) := by
  rw [extMap_apply, eq_comm]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h]
    simp
  · rw [← h]
    simp

variable (R K) in
/-- The direct image of classes: a class is extended along an exact functor, and multiplied by a
class. -/
def extImage (e : V.obj X ≅ X') {n n' : ℕ} (h : n + d = n') :
    K ⊗[R] Ext X' L' n →ₗ[K] K ⊗[R] Ext X L₂ n' :=
  (τ.postcompOfLinear R X h ∘ₗ extLift R V e f r (hM X) n).baseChange K

/-- The direct image is linear. -/
theorem extImage_extPre {m : ℕ} {v : Ext W X m} {v' : Ext W' X' m}
    (hv : v'.comp (Ext.mk₀ e.inv) (add_zero m) =
      (Ext.mk₀ e'.inv).comp (v.mapExactFunctor V) (zero_add m)) {n₁ n₂ n₃ n₄ : ℕ}
    (h₁ : m + n₁ = n₂) (h₂ : n₂ + d = n₄) (h₃ : n₁ + d = n₃) (h₄ : m + n₃ = n₄)
    (x : K ⊗[R] Ext X' L' n₁) : extImage R K V f r hM τ e' h₂ (extPre R K v' L' h₁ x) =
      extPre R K v L₂ h₄ (extImage R K V f r hM τ e h₃ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c x =>
    refine congrArg (c ⊗ₜ ·) ?_
    change (extLift R V e' f r (hM W) n₂ (v'.comp x h₁)).comp τ h₂ =
      v.comp ((extLift R V e f r (hM X) n₁ x).comp τ h₃) h₄
    rw [← (extMap_eq_iff R V).2 hv, extLift_comp R V (hM W) h₁]
    exact Ext.comp_assoc _ _ _ _ _ (by omega)

end

section Complexes

variable {C : CochainComplex A ℤ} {D : CochainComplex B ℤ}
  (g : D ⟶ (V.mapHomologicalComplex _).obj C) [IsIso g]

omit [HasExt.{w} A] [HasExt.{w'} B] in
instance (j : ℤ) : IsIso (functorCyclesMap V g j) :=
  IsIso.comp_isIso' (ShortComplex.isIso_cyclesMap_of_isIso_of_mono
    ((HomologicalComplex.shortComplexFunctor B (.up ℤ) j).map g)) (Iso.isIso_hom _)

variable (hC : ∀ p : ℤ, 0 < p → C.ExactAt p) (hD : ∀ p : ℤ, 0 < p → D.ExactAt p) {s : D ⟶ D}
  {t : C ⟶ C} (h : s ≫ g = g ≫ (V.mapHomologicalComplex _).map t)

include h in
/-- The direct image respects the classes of the cycles. -/
theorem IsCycleClass.image {α : K} {j n a n' a' : ℕ} {ha : j + n = a} (hn : n + d = n')
    (ha' : a + d = a') (ha'' : j + n' = a') {x : K ⊗[R] Ext (D.X j) L' a}
    {y : K ⊗[R] Ext (D.cycles (0 : ℕ)) L' n} (hxy : IsCycleClass hD s α ha x y) :
    IsCycleClass hC t α ha'' (extImage R K V f r hM τ (asIso (g.f j)).symm ha' x)
      (extImage R K V f r hM τ (asIso (functorCyclesMap V g (0 : ℕ))).symm hn y) where
  mem_eigenspace := by
    refine map_mem_maxGenEigenspace (f := extOperator D R K s L' n) _ (fun y ↦ ?_) hxy.1
    refine extImage_extPre V f r hM τ ?_ (zero_add n) hn hn (zero_add n') y
    rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
    exact congrArg Ext.mk₀ (cyclesMap_functorCyclesMap V g h _)
  eq := by
    refine (extImage_extPre V f r hM τ (e := (asIso (functorCyclesMap V g (0 : ℕ))).symm)
      (e' := (asIso (functorCyclesMap V g j)).symm) (cyclesClass_comp V g hC hD j) ha ha' hn ha''
        y).symm.trans ?_
    rw [hxy.2]
    refine extImage_extPre V f r hM τ ?_ (zero_add a) ha' ha' (zero_add a') x
    rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
    exact congrArg Ext.mk₀ (functorCyclesMap_iCycles V g j).symm

end Complexes

section Cubes

variable [HasFiniteBiproducts A] [HasFiniteBiproducts B] {N : ℕ} {P : Finset (Fin N) ⥤ A}
  {Q : Finset (Fin N) ⥤ B} (φ : Q ≅ P ⋙ V)

omit [HasExt.{w} A] [HasExt.{w'} B] [PreservesFiniteLimits V] [PreservesFiniteColimits V] in
instance : IsIso (vertexMap V φ.hom) :=
  IsIso.comp_isIso' inferInstance inferInstance

theorem extImage_vertexSum (c : ℤ) {a a' : ℕ} (ha : a + d = a')
    (x : ∀ S : Finset (Fin N), K ⊗[R] Ext (Q.obj S) L' a) :
    extImage R K V f r hM τ (asIso ((vertexMap V φ.hom).f c)).symm ha (vertexSum R K Q L' a c x) =
      vertexSum R K P L₂ a' c fun S ↦ extImage R K V f r hM τ (φ.app S).symm ha (x S) := by
  rw [vertexSum, vertexSum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  refine extImage_extPre V f r hM τ ?_ (zero_add a) ha ha (zero_add a') (x S.1)
  rw [Ext.mk₀_comp_mk₀, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
  exact congrArg Ext.mk₀ (vertexMap_vertexOut V φ.hom S.2).symm

/-- The direct image respects the classes of Koszul cycles. -/
theorem IsCycleClass.image_vertexSum (hP : ∀ p : ℤ, 0 < p → (cubeComplex.obj P).ExactAt p)
    (hQ : ∀ p : ℤ, 0 < p → (cubeComplex.obj Q).ExactAt p) {t : P ⟶ P} {s : Q ⟶ Q}
    (h : s ≫ φ.hom = φ.hom ≫ Functor.whiskerRight t V) {α : K} {j n a n' a' : ℕ} {ha : j + n = a}
    (hn : n + d = n') (ha' : a + d = a') (ha'' : j + n' = a')
    {x : ∀ S : Finset (Fin N), K ⊗[R] Ext (Q.obj S) L' a}
    {y : K ⊗[R] Ext ((cubeComplex.obj Q).cycles (0 : ℕ)) L' n}
    (hxy : IsCycleClass hQ (cubeComplex.map s) α ha (vertexSum R K Q L' a j x) y) :
    IsCycleClass hP (cubeComplex.map t) α ha''
      (vertexSum R K P L₂ a' j fun S ↦ extImage R K V f r hM τ (φ.app S).symm ha' (x S))
      (extImage R K V f r hM τ
        (asIso (functorCyclesMap V (vertexMap V φ.hom) (0 : ℕ))).symm hn y) := by
  rw [← extImage_vertexSum]
  exact hxy.image V f r hM τ _ hP hQ (cubeComplex_map_vertexMap V φ.hom h) hn ha' ha''

end Cubes

end StatementNotions.WebsterWilliamson
