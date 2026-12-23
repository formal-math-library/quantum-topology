import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.Maps
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# The classes of the cycles of a complex of extension groups

Let `C` be a bounded complex in an abelian category that is exact in positive degrees, and let an
endomorphism of `C` act on the extension groups of degree `a` of every term by the scalar `μ a`. The
homology of the complex of extension groups of degree `a` is then the generalised eigenspace of
`μ a` on the extension groups of the cycles of degree zero.

## Main definitions

* `StatementNotions.WebsterWilliamson.cyclesClass`: the class of the exact sequence from the cycles of
  degree zero to those of degree `j`.
* `StatementNotions.WebsterWilliamson.IsCycleClass`: the class of a cycle.

## Main results

* `StatementNotions.WebsterWilliamson.exists_isCycleClass`: the classes of the cycles are the
  generalised eigenspace, and those of the boundaries vanish.
* `StatementNotions.WebsterWilliamson.IsCycleClass.unique`: the class of a cycle is unique.
-/

universe w w' v u

open CategoryTheory Abelian Limits DerivedCategory TensorProduct

noncomputable section

namespace StatementNotions.WebsterWilliamson

open Edge

/-- The classes of the cycles of a layer, for groups that are isomorphic to those of the tower. -/
theorem LayeredTower.exists_classes {k : Type u} [Field k] (T : LayeredTower.{u, v} k) {a : ℕ → ℤ}
    (ha : ∀ j, a j + 1 = a (j + 1)) (j : ℕ) {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (e : V ≃ₗ[k] T.P j (a j)) (e' : W ≃ₗ[k] T.N 0 (a 0))
    {F : Module.End k W} (hF : ∀ y, e' (F y) = T.op 0 (a 0) (e' y)) {S : Submodule k V}
    (hS : ∀ x, x ∈ S ↔ e x ∈ T.cycles a j) : ∃ z : S →ₗ[k] F.maxGenEigenspace (T.μ (a j)),
      Function.Surjective z ∧ (∀ x, T.iter a ha j (e' (z x)) = T.proj j (a j) (e x)) ∧
        ∀ x, z x = 0 ↔ e x ∈ LinearMap.range (T.d j (a j)) := by
  obtain ⟨z, hz, hz₁, hz₂⟩ := T.exists_cyclesToEigenspace ha j rfl
  have hF' (y) : e'.symm (T.op 0 (a 0) y) = F (e'.symm y) := by
    rw [LinearEquiv.symm_apply_eq, hF, LinearEquiv.apply_symm_apply]
  let f : S →ₗ[k] T.cycles a j := (e.toLinearMap ∘ₗ S.subtype).codRestrict _ fun x => (hS x).1 x.2
  let g : (T.op 0 (a 0)).maxGenEigenspace (T.μ (a j)) →ₗ[k] F.maxGenEigenspace (T.μ (a j)) :=
    (e'.symm.toLinearMap ∘ₗ Submodule.subtype _).codRestrict _
      fun y => map_mem_maxGenEigenspace e'.symm.toLinearMap hF' y.2
  have hg (y) : e' (g y) = y := e'.apply_symm_apply _
  refine ⟨g ∘ₗ z ∘ₗ f, fun y => ?_, fun x => (congrArg _ (hg _)).trans (hz₁ _), fun x => ?_⟩
  · obtain ⟨x, hx⟩ := hz ⟨e' y, map_mem_maxGenEigenspace e'.toLinearMap hF y.2⟩
    refine ⟨⟨e.symm x.1, (hS _).2 ?_⟩, Subtype.ext (e'.injective ((hg _).trans ?_))⟩
    · rw [LinearEquiv.apply_symm_apply]
      exact x.2
    · exact (congrArg (fun x => (z x).1) (Subtype.ext (e.apply_symm_apply _))).trans congr(($hx).1)
  · refine Iff.trans ?_ (hz₂ (f x))
    refine ⟨fun h => Subtype.ext ((hg _).symm.trans ?_), fun h => ?_⟩
    · exact (congrArg (fun y => e' (Subtype.val y)) h).trans (map_zero e')
    · exact (congrArg g h).trans (map_zero g)

section Coefficients

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] {R : Type} [CommRing R]
  [Linear R A] (K : Type) [CommRing K] [Algebra R K] {X Y Z : A}

variable (R) in
/-- The product with a class on the left, with coefficients in `K`. -/
def extPre {m : ℕ} (u : Ext X Y m) (Z : A) {n n' : ℕ} (h : m + n = n') :
    K ⊗[R] Ext Y Z n →ₗ[K] K ⊗[R] Ext X Z n' :=
  (u.precompOfLinear R Z h).baseChange K

variable (R) in
/-- The product with a class on the right, with coefficients in `K`. -/
def extPost (X : A) {m : ℕ} (u : Ext Y Z m) {n n' : ℕ} (h : n + m = n') :
    K ⊗[R] Ext X Y n →ₗ[K] K ⊗[R] Ext X Z n' :=
  (u.postcompOfLinear R X h).baseChange K

variable {K}

theorem extPre_extPre {W : A} {m m' n n' n'' s : ℕ} (u : Ext X Y m) (u' : Ext W X m')
    (h : m + n = n') (h' : m' + n' = n'') (hs : m' + m = s) (h'' : s + n = n'')
    (x : K ⊗[R] Ext Y Z n) :
    extPre R K u' Z h' (extPre R K u Z h x) = extPre R K (u'.comp u hs) Z h'' x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c x => exact congrArg (c ⊗ₜ ·) (Ext.comp_assoc u' u x hs h (by omega)).symm

theorem extPost_extPre {W : A} {m m' n n₁ n₂ n' : ℕ} (u : Ext W X m) (v : Ext Y Z m')
    (h₁ : m + n = n₁) (h₂ : n₁ + m' = n') (h₃ : n + m' = n₂) (h₄ : m + n₂ = n')
    (x : K ⊗[R] Ext X Y n) : extPost R K W v h₂ (extPre R K u Y h₁ x) =
      extPre R K u Z h₄ (extPost R K X v h₃ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c x => exact congrArg (c ⊗ₜ ·) (Ext.comp_assoc u x v h₁ h₃ (by omega))

variable (K) [HasDerivedCategory.{w'} A]

variable (R X Y) in
/-- Classes as maps in the derived category. -/
def extMaps (n : ℕ) : K ⊗[R] Ext X Y n ≃ₗ[K] Maps R K X ((singleFunctor A 0).obj Y) n :=
  (Ext.homLinearEquiv (R := R)).baseChange R K _ _

theorem extMaps_extPre (f : X ⟶ Y) (Z : A) (n : ℕ) (x : K ⊗[R] Ext Y Z n) :
    extMaps R K X Z n (extPre R K (Ext.mk₀ f) Z (zero_add n) x) =
      Maps.map f (𝟙 _) n (extMaps R K Y Z n x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c x =>
    simp [extMaps, extPre, Maps.map, ShiftedHom.mk₀_comp]

theorem extMaps_extClass {S : ShortComplex A} (hS : S.ShortExact) (Z : A) {n n' : ℕ}
    (h : 1 + n = n') (h' : (n : ℤ) + 1 = n') (x : K ⊗[R] Ext S.X₁ Z n) :
    extMaps R K S.X₃ Z n' (extPre R K hS.extClass Z h x) =
      Maps.bound hS _ h' (extMaps R K S.X₁ Z n x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c x =>
    simp [extMaps, extPre, Maps.bound]

end Coefficients

section Complex

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] {C : CochainComplex A ℤ}
  (hC : ∀ p : ℤ, 0 < p → C.ExactAt p)

/-- The class of the exact sequence of a term between the cycles of two successive degrees. -/
def boundaryClass (j : ℕ) : Ext (C.cycles (j + 1 : ℕ)) (C.cycles j) 1 :=
  (cyclesSequence_shortExact (i := j) (j := (j + 1 : ℕ)) (by simp)
    (hC _ (by positivity))).extClass

/-- The class of the exact sequence from the cycles of degree zero to those of degree `j`. -/
def cyclesClass : ∀ j : ℕ, Ext (C.cycles j) (C.cycles (0 : ℕ)) j
  | 0 => Ext.mk₀ (𝟙 _)
  | j + 1 => (boundaryClass hC j).comp (cyclesClass j) (add_comm 1 j)

variable {R : Type} [CommRing R] [Linear R A] {K : Type} [Field K] [Algebra R K] [Module.Flat R K]
  {m : ℕ} (hm : ∀ j : ℕ, m ≤ j → IsZero (C.X j)) {t : C ⟶ C} {L : A} {μ : ℤ → K}
  (hμ : Function.Injective μ)
  (ht : ∀ (j a : ℕ) (x : K ⊗[R] Ext (C.X j) L a),
    extPre R K (Ext.mk₀ (t.f j)) L (zero_add a) x = μ a • x)

section Tower

variable [HasDerivedCategory.{w'} A]

omit [HasExt.{w} A] [Module.Flat R K] in
theorem maps_eq_zero {X : A} {a : ℤ} (ha : a < 0) (x : Maps R K X ((singleFunctor A 0).obj L) a) :
    x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | add x y hx hy => rw [hx, hy, add_zero]
  | tmul c x =>
    have h : TStructure.t.IsGE (((singleFunctor A 0).obj L)⟦a⟧) (-a) :=
      TStructure.t.isGE_shift _ 0 a (-a)
    rw [TStructure.t.zero_of_isLE_of_isGE x 0 (-a) (by omega) inferInstance h, tmul_zero]

include ht in
omit [Module.Flat R K] in
theorem maps_endomorphism (j : ℕ) (a : ℤ) (x : Maps R K (C.X j) ((singleFunctor A 0).obj L) a) :
    Maps.map (t.f j) (𝟙 _) a x = μ a • x := by
  obtain ha | ha := lt_or_ge a 0
  · rw [maps_eq_zero ha x, map_zero, smul_zero]
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    obtain ⟨x, rfl⟩ := (extMaps R K (C.X j) L a).surjective x
    exact (extMaps_extPre K (t.f j) L a x).symm.trans
      ((congrArg _ (ht j a x)).trans (map_smul _ _ _))

/-- The tower of the groups of classes. -/
abbrev extTower : LayeredTower.{0, w'} K :=
  layeredTower hC hm hμ (maps_endomorphism (R := R) ht)

/-- The degrees of the iterated boundary maps from the degree `n` on. -/
abbrev towerDegree (n i : ℕ) : ℤ := (n + i : ℕ)

theorem towerDegree_succ (n i : ℕ) : towerDegree n i + 1 = towerDegree n (i + 1) := by
  simp [add_assoc]

theorem iter_extMaps (n j : ℕ) (y : K ⊗[R] Ext (C.cycles (0 : ℕ)) L n) :
    (extTower hC hm hμ ht).iter (towerDegree n) (towerDegree_succ n) j (extMaps R K _ L n y) =
      extMaps R K _ L (n + j) (extPre R K (cyclesClass hC j) L (add_comm j n) y) := by
  induction j with
  | zero =>
    refine congrArg (extMaps R K _ L n) ?_
    induction y using TensorProduct.induction_on with
    | zero => exact (map_zero _).symm
    | add x y hx hy => exact (congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm
    | tmul c x => exact congrArg (c ⊗ₜ ·) (Ext.mk₀_id_comp x).symm
  | succ j ih =>
    refine (congrArg _ ih).trans ?_
    refine (extMaps_extClass K _ L (by omega) (towerDegree_succ n j) _).symm.trans ?_
    exact congrArg _ (extPre_extPre _ _ _ _ _ _ _)

theorem extMaps_extPre_d (i a : ℕ) (x : K ⊗[R] Ext (C.X (i + 1 : ℕ)) L a) :
    extMaps R K _ L a (extPre R K (Ext.mk₀ (C.d i (i + 1 : ℕ))) L (zero_add a) x) =
      (extTower hC hm hμ ht).d i a (extMaps R K _ L a x) := by
  refine (extMaps_extPre K _ L a x).trans ?_
  refine (congrArg (fun f => Maps.map f (𝟙 _) a (extMaps R K _ L a x))
    (HomologicalComplex.toCycles_i C (i : ℤ) ((i + 1 : ℕ) : ℤ)).symm).trans ?_
  exact Maps.map_comp_left _ _ _

end Tower

variable (R K C L) in
/-- The classes of a term of the complex that vanish on the term before. -/
def extCycles (j a : ℕ) : Submodule K (K ⊗[R] Ext (C.X j) L a) :=
  ⨅ i : {i : ℕ // i + 1 = j}, LinearMap.ker (extPre R K (Ext.mk₀ (C.d i j)) L (zero_add a))

omit [Module.Flat R K] in
theorem mem_extCycles {j a : ℕ} {x : K ⊗[R] Ext (C.X j) L a} : x ∈ extCycles C R K L j a ↔
    ∀ i : ℕ, i + 1 = j → extPre R K (Ext.mk₀ (C.d i j)) L (zero_add a) x = 0 := by
  simp [extCycles]

variable (R K C L t) in
/-- The operator of an endomorphism of the complex on the classes of the cycles. -/
def extOperator (n : ℕ) : Module.End K (K ⊗[R] Ext (C.cycles (0 : ℕ)) L n) :=
  extPre R K (Ext.mk₀ (HomologicalComplex.cyclesMap t (0 : ℕ))) L (zero_add n)

omit [Module.Flat R K] in
variable (t) in
/-- The class `y` of a cycle `x` of degree `j` with eigenvalue `α`: the class of the exact sequence
from the cycles of degree zero maps it to the restriction of `x`. -/
structure IsCycleClass (α : K) {j n a : ℕ} (h : j + n = a) (x : K ⊗[R] Ext (C.X j) L a)
    (y : K ⊗[R] Ext (C.cycles (0 : ℕ)) L n) : Prop where
  mem_eigenspace : y ∈ (extOperator C R K t L n).maxGenEigenspace α
  eq : extPre R K (cyclesClass hC j) L h y = extPre R K (Ext.mk₀ (C.iCycles j)) L (zero_add a) x

include hm hμ ht in
/-- Every cycle has a class, every element of the eigenspace is the class of a cycle, and the
boundaries are the cycles with class zero. -/
theorem exists_isCycleClass {n j a : ℕ} (h : j + n = a) :
    ∃ z : extCycles C R K L j a →ₗ[K] (extOperator C R K t L n).maxGenEigenspace (μ a),
      Function.Surjective z ∧ (∀ x, IsCycleClass hC t (μ a) h x.1 (z x).1) ∧
      ∀ x, z x = 0 ↔ ∃ y, extPre R K (Ext.mk₀ (C.d j (j + 1 : ℕ))) L (zero_add a) y = x.1 := by
  obtain rfl : a = n + j := by omega
  let := HasDerivedCategory.standard A
  let T := extTower hC hm hμ ht
  have hcyc (x : K ⊗[R] Ext (C.X j) L (n + j)) : x ∈ extCycles C R K L j (n + j) ↔
      extMaps R K _ L _ x ∈ T.cycles (towerDegree n) j := by
    rw [mem_extCycles]
    cases j with
    | zero => exact iff_of_true (fun i hi => absurd hi (Nat.succ_ne_zero i)) trivial
    | succ i =>
      refine Iff.trans ?_ (Eq.congr_left (extMaps_extPre_d hC hm hμ ht i _ x))
      refine Iff.trans ⟨fun h => h i rfl, fun h i' hi => ?_⟩ (map_eq_zero_iff _
        (extMaps R K _ L _).injective).symm
      obtain rfl := Nat.succ_injective hi
      exact h
  obtain ⟨z, hz, hz₁, hz₂⟩ := T.exists_classes (towerDegree_succ n) j
    (extMaps R K (C.X j) L (n + j)) (extMaps R K (C.cycles (0 : ℕ)) L n)
    (F := extOperator C R K t L n) (fun y => extMaps_extPre K _ L n y) hcyc
  refine ⟨z, hz, fun x => ⟨(z x).2, (extMaps R K _ L _).injective ?_⟩, fun x => (hz₂ x).trans ?_⟩
  · refine (iter_extMaps hC hm hμ ht n j _).symm.trans ((hz₁ x).trans ?_)
    exact (extMaps_extPre K _ L _ _).symm
  · refine ⟨fun ⟨y, hy⟩ => ?_, fun ⟨y, hy⟩ => ⟨extMaps R K _ L _ y, ?_⟩⟩
    · obtain ⟨y, rfl⟩ := (extMaps R K _ L _).surjective y
      exact ⟨y, (extMaps R K _ L _).injective ((extMaps_extPre_d hC hm hμ ht j _ y).trans hy)⟩
    · exact (extMaps_extPre_d hC hm hμ ht j _ y).symm.trans (congrArg _ hy)

include hm hμ ht in
/-- The class of a cycle is unique. -/
theorem IsCycleClass.unique {j n a : ℕ} {h : j + n = a} {x : K ⊗[R] Ext (C.X j) L a}
    {y y' : K ⊗[R] Ext (C.cycles (0 : ℕ)) L n} (hy : IsCycleClass hC t (μ a) h x y)
    (hy' : IsCycleClass hC t (μ a) h x y') : y = y' := by
  obtain rfl : a = n + j := by omega
  let := HasDerivedCategory.standard A
  let T := extTower hC hm hμ ht
  have h₁ : extMaps R K _ L n (y - y') ∈ (T.op 0 (towerDegree n 0)).maxGenEigenspace
      (T.μ (towerDegree n j)) :=
    map_mem_maxGenEigenspace (extMaps R K _ L n).toLinearMap (fun y => extMaps_extPre K _ L n y)
      (Submodule.sub_mem _ hy.1 hy'.1)
  have h₀ : extPre R K (cyclesClass hC j) L h (y - y') = 0 := by
    rw [map_sub, hy.2, hy'.2, sub_self]
  have h₂ := T.eq_zero_of_iter_eq_zero (towerDegree n) (towerDegree_succ n) h₁ le_rfl
    ((iter_extMaps hC hm hμ ht n j _).trans ((congrArg _ h₀).trans (map_zero _)))
  exact sub_eq_zero.1 ((extMaps R K _ L n).map_eq_zero_iff.1 h₂)

end Complex

end StatementNotions.WebsterWilliamson
