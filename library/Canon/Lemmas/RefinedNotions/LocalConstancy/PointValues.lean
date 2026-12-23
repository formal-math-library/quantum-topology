/-
The components of a field at a point, as classical observables.
-/
import Canon.Lemmas.FieldTheory.BV.CELeibniz
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.SlotAlgebra
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Derivative
import Canon.Lemmas.FieldTheory.LocalConstancy.CELeading

/-!
# Point values

The component `c` of the field at a point is an observable, linear in the field.  Products of such
observables are used to find a closed observable with a prescribed first coefficient.

## Main definitions

* `BVTheory.pointValue`: the component of the field at a point.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {U : Set M}

/-- The component `c` of the field at the point `x`, as a sequence of functionals. -/
def pointValue (x : M) (c : Fin E.size) : Jet E :=
  Pi.single 1 (evalFieldMap E.projectField x c)

/-- The linear coefficient on a smooth array. -/
theorem pointValue_one_apply (x : M) (c : Fin E.size) {s : Kernel E 1} (hs : IsSmoothKernel s) :
    pointValue x c 1 s = E.projectKernel s (fun _ => x) fun _ => c := by
  rw [pointValue, Pi.single_eq_same, evalFieldMap_apply _ _ _ hs, FieldBundle.projectKernel]
  simp only [FieldBundle.projectField, Matrix.mulVec, dotProduct, Fin.prod_univ_one]
  exact (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin E.size)) _ _ fun β => by
    simp only [Equiv.funUnique_apply]
    congr 2
    funext i
    rw [Subsingleton.elim i default]).symm

/-- The other coefficients vanish. -/
theorem pointValue_of_ne (x : M) (c : Fin E.size) {k : ℕ} (hk : k ≠ 1) :
    pointValue x c k = 0 :=
  Pi.single_eq_of_ne hk _

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- **The component at a point of `U` is an observable on `U`**, of minus the degree of the
component. -/
theorem isClassicalObservable_pointValue {x : M} (hx : x ∈ U) (c : Fin E.size) :
    IsClassicalObservable U (-E.degree c) (pointValue x c) := by
  refine isClassicalObservable_of_coeff fun k => ?_
  rcases eq_or_ne k 1 with rfl | hk
  · refine ⟨?_, ⟨{x}, singleton_subset_iff.2 hx, isCompact_singleton, fun y hy => ?_⟩,
      fun π s hs => ?_, fun s hs h0 => ?_⟩
    · rw [pointValue, Pi.single_eq_same]
      exact (isProperFieldMap_projectField.evalFieldMap_spec c).1
    · by_contra hyx
      refine notMem_distSupport (W := {fun _ : Fin 1 => x}ᶜ) isClosed_singleton.isOpen_compl
        (fun h => hyx fun i _ => by simp [show y = fun _ => x from h]) (fun w hw hws => ?_) hy
      have h0 : w (fun _ => x) = 0 := image_eq_zero_of_notMem_tsupport fun h => hws h rfl
      rw [pointValue_one_apply x c hw.1, FieldBundle.projectKernel]
      simp [h0]
    · rw [Subsingleton.elim π 1, reindex_one]
    · rw [pointValue_one_apply x c hs.1, FieldBundle.projectKernel]
      refine Finset.sum_eq_zero fun β _ => ?_
      by_cases hβ : E.degree c = E.degree (β 0)
      · rw [h0 _ β (by simp [FieldBundle.wordDegree, hβ]), mul_zero]
      · simp [E.proj_eq_zero x c (β 0) hβ]
  · rw [pointValue_of_ne x c hk]
    exact zero_mem _

/-- **The differential of a component begins in degree two** when the linear bracket does not
reach the component. -/
theorem LInfinityTheory.ceDifferential_pointValue [MeasurableSpace M] (T : LInfinityTheory n M)
    (x : M) {c : Fin T.bundle.size}
    (hc : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u →
      (T.bracket 1).toFieldOp u x c = 0) {j : ℕ} (hj : j < 2) :
    T.ceDifferential (pointValue x c) j = 0 := by
  have hO := isClassicalObservable_pointValue (mem_univ x) c
  have h0 : ∀ i < 1, pointValue x c i = 0 := fun i hi => pointValue_of_ne x c hi.ne
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · exact T.ceDifferential_eq_zero hO h0 zero_lt_one
  · have hQ := T.isEllipticComplex.isFieldOperator
    rw [T.ceDifferential_leading hO h0]
    funext w
    by_cases hw : IsSmoothKernel w
    · have hs := hQ.isSmoothKernel_applyAt 1 0 hw.parity
      have hu := hw.parity.contMDiff_toField
      have he : (fun y b => applyAt 1 (T.bracket 1).toFieldOp 0 (parity w) (fun _ => y)
          fun _ => b) = (T.bracket 1).toFieldOp fun y b => parity w (fun _ => y) fun _ => b := by
        funext y b
        simp only [applyAt, Function.update_eq_const_of_subsingleton]
        simp [Function.const_def]
      rw [opDerivationSmooth_apply _ _ hw, opDerivation, Fin.sum_univ_one, pointValue,
        Pi.single_eq_same, evalFieldMap_apply _ _ _ hs, he, hQ.projectField_apply _ hu, hc _ hu]
      rfl
    · exact if_neg hw

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- For a trivial bundle the linear coefficient is the component. -/
theorem pointValue_one_apply_of_proj_eq_one (hE : ∀ x, E.proj x = 1) (x : M) (c : Fin E.size)
    {s : Kernel E 1} (hs : IsSmoothKernel s) :
    pointValue x c 1 s = s (fun _ => x) fun _ => c := by
  rw [pointValue, Pi.single_eq_same, evalFieldMap_apply _ _ _ hs, FieldBundle.projectField, hE,
    Matrix.one_mulVec]

/-- **The product of two components** on an array of two points. -/
theorem observableMul_pointValue (hE : ∀ x, E.proj x = 1) (x y : M) (b c : Fin E.size)
    {s : Kernel E 2} (hs : IsSmoothKernel s) :
    observableMul (pointValue x b) (pointValue y c) 2 s =
      (-1 : ℝ) ^ (E.degree b * E.degree c) * s ![x, y] ![b, c] + s ![y, x] ![c, b] := by
  have hy := isClassicalObservable_pointValue (mem_univ y) c
  have hxy : Fin.append (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) = ![x, y] := by
    funext i
    fin_cases i <;> rfl
  have hbc : Fin.append (fun _ : Fin 1 => b) (fun _ : Fin 1 => c) = ![b, c] := by
    funext i
    fin_cases i <;> rfl
  have hten : ∀ {t : Kernel E (1 + 1)}, IsSmoothKernel t →
      tensor (pointValue x b 1) (pointValue y c 1) t =
        (-1 : ℝ) ^ (E.degree b * E.degree c) * t ![x, y] ![b, c] :=
    fun {t} ht => by
      rw [tensor_apply, pointValue_one_apply_of_proj_eq_one hE x b
        (isSmoothKernel_apply_tensorSlice (hy.isDistribution 1)
          (hy.hasCompactSupportIn 1).isCompact_distSupport ht),
        pointValue_one_apply_of_proj_eq_one hE y c (ht.tensorSlice _ _)]
      rw [tensorSlice, hxy, hbc]
      simp [FieldBundle.wordDegree]
  rw [observableMul_eq_sum, Finset.sum_eq_single (1, 1) (fun p hp hp1 => ?_)
    fun h => absurd (by simp) h]
  · refine (congrFun (mulTerm_add (pointValue x b 1) (pointValue y c 1)) s).trans ?_
    rw [onSmooth_apply _ hs, shuffleProduct, show shuffles 1 1 = {1, Equiv.swap 0 1} by decide,
      Finset.sum_pair (by decide), hten (hs.reindex _), hten (hs.reindex _), reindex_one, reindex]
    refine congrArg₂ _ rfl ?_
    rw [show (![x, y] : Fin (1 + 1) → M) ∘ Equiv.swap 0 1 = ![y, x] from ?_,
      show (![b, c] : Fin (1 + 1) → Fin E.size) ∘ Equiv.swap 0 1 = ![c, b] from ?_, ← mul_assoc]
    · have hk : koszulSign (Equiv.swap (0 : Fin (1 + 1)) 1) (![b, c] : Fin (1 + 1) → Fin E.size) =
          (-1 : ℝ) ^ (E.degree b * E.degree c) := by
        simp [koszulSign, Fin.prod_univ_two, mul_comm (E.degree b)]
      rw [hk, ← mul_zpow, neg_one_mul, neg_neg, one_zpow, one_mul]
    · funext i
      fin_cases i <;> rfl
    · funext i
      fin_cases i <;> rfl
  · have hp2 : p.1 ≠ 1 := fun h => hp1 <| Prod.ext h <| by
      have := Finset.mem_antidiagonal.mp hp
      show p.2 = 1
      omega
    rw [pointValue_of_ne x b hp2]
    simpa using mulTerm_smul_left (m := 2) 0 (0 : Functional E p.1) (pointValue y c p.2)

omit [T2Space M] in
/-- **Orders add in products**: where the first coefficients of the factors vanish, so do those of
the product. -/
theorem observableMul_eq_zero_of_lt {A B : Jet E} {d : ℤ} (hA : IsClassicalObservable U d A)
    {i j : ℕ} (hAi : ∀ k < i, A k = 0) (hBj : ∀ k < j, B k = 0) {m : ℕ} (hm : m < i + j) :
    observableMul A B m = 0 := by
  rw [observableMul_eq_sum]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  by_cases h : p.1 < i
  · simpa [hAi _ h] using mulTerm_smul_left (m := m) 0 (0 : Functional E p.1) (B p.2)
  · simpa [hBj _ (show p.2 < j by omega)] using mulTerm_sum_right (m := m) (hA.isDistribution p.1)
      (hA.hasCompactSupportIn p.1).isCompact_distSupport (∅ : Finset ℕ)
      (G := fun _ => (0 : Functional E p.2)) (by simp) (by simp)

omit [T2Space M] in
/-- The product with zero. -/
theorem observableMul_zero_right {A : Jet E} {d : ℤ} (hA : IsClassicalObservable U d A) :
    observableMul A 0 = 0 :=
  funext fun m => observableMul_eq_zero_of_lt hA (i := 0) (j := m + 1) (by simp) (by simp) (by simp)

/-- The product with a component that the linear bracket does not reach raises by one the order
of an observable and that of its differential. -/
theorem LInfinityTheory.observableMul_pointValue_eq_zero [MeasurableSpace M]
    (T : LInfinityTheory n M) {x : M} (hx : x ∈ U) {c : Fin T.bundle.size}
    (hc : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u →
      (T.bracket 1).toFieldOp u x c = 0) {A : Jet T.bundle} {d : ℤ}
    (hA : IsClassicalObservable U d A) {i : ℕ} (h0 : ∀ j < i, A j = 0)
    (h1 : ∀ j < i + 1, T.ceDifferential A j = 0) :
    (∀ j < i + 1, observableMul (pointValue x c) A j = 0) ∧
      ∀ j < i + 2, T.ceDifferential (observableMul (pointValue x c) A) j = 0 := by
  have hO := isClassicalObservable_pointValue hx c
  have hO0 : ∀ k < 1, pointValue x c k = 0 := fun k hk => pointValue_of_ne x c hk.ne
  refine ⟨fun j hj => observableMul_eq_zero_of_lt hO hO0 h0 (by omega), fun j hj => ?_⟩
  rw [T.ceDifferential_observableMul hO hA, Pi.add_apply, Pi.smul_apply,
    observableMul_eq_zero_of_lt (T.ceDifferential_mem hO)
      (fun k hk => T.ceDifferential_pointValue x hc hk) h0 (by omega),
    observableMul_eq_zero_of_lt hO hO0 h1 (by omega), smul_zero, add_zero]

section Derivative

variable {f : ℤ} {u : M → Fin E.size → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u)
  (hdeg : ∀ z c, E.degree c ≠ f → u z c = 0) (hproj : E.projectField u = u)
include hu hdeg hproj

/-- **The derivative of a component** in the direction of a field is its value at the field. -/
theorem coderivation_pointValue (x : M) (c : Fin E.size) :
    coderivation f (constantField u) (pointValue x c) = u x c • observableOne E := by
  rw [coderivation_constantField hu hdeg hproj (isClassicalObservable_pointValue (mem_univ x) c)]
  funext m w
  rcases m with _ | m
  · have hw := isSmoothKernel_zero_power w
    have hv : (fun y b => insertField u w (fun _ => y) fun _ => b) =
        fun y => w Fin.elim0 Fin.elim0 • u y := funext fun y => funext fun b =>
      (mul_comm _ _).trans (congrArg (· * u y b) (congrArg₂ w (Subsingleton.elim _ _)
        (Subsingleton.elim _ _)))
    have h : fieldDerivative u (pointValue x c) 0 w = w Fin.elim0 Fin.elim0 * u x c := by
      refine (onSmooth_apply _ hw).trans ((congrFun (Pi.single_eq_same _ _) _).trans
        ((evalFieldMap_apply _ _ _ (isSmoothKernel_insertField hu hw)).trans ?_))
      rw [hv, ← congrFun (congrFun hproj x) c]
      simp only [FieldBundle.projectField, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    simp only [Pi.smul_apply, h, observableOne, smul_eq_mul]
    by_cases hc : E.degree c = f
    · rw [hc, neg_add_cancel, mul_zero, zpow_zero, one_mul, mul_comm]
    · rw [hdeg x c hc, mul_zero, mul_zero, zero_mul]
  · have h : pointValue x c (1 + (m + 1)) = (0 : Functional E _) := pointValue_of_ne x c (by omega)
    have h1 : fieldDerivative u (pointValue x c) (m + 1) w = 0 := by
      rw [fieldDerivative, h]
      by_cases hw : IsSmoothKernel w <;> simp [onSmooth, hw]
    simp [h1, observableOne]

/-- **The derivative of a product** whose first factor is a component. -/
theorem coderivation_observableMul_pointValue {x : M} (hx : x ∈ U) (c : Fin E.size) {A : Jet E}
    {d : ℤ} (hA : IsClassicalObservable U d A) :
    coderivation f (constantField u) (observableMul (pointValue x c) A) = u x c • A +
      (f * -E.degree c).negOnePow •
        observableMul (pointValue x c) (coderivation f (constantField u) A) := by
  rw [coderivation_observableMul (isInsertion_constantField hu hdeg hproj)
    exists_compact_constantField (isClassicalObservable_pointValue hx c) hA,
    coderivation_pointValue hu hdeg hproj, observableMul_smul_left, observableOne_mul hA]

/-- The derivative of an observable in one degree depends on its coefficient in the next. -/
theorem coderivation_constantField_congr {A B : Jet E} {d : ℤ} (hA : IsClassicalObservable U d A)
    (hB : IsClassicalObservable U d B) {m : ℕ} (h : A (1 + m) = B (1 + m)) :
    coderivation f (constantField u) A m = coderivation f (constantField u) B m := by
  rw [coderivation_constantField hu hdeg hproj hA, coderivation_constantField hu hdeg hproj hB]
  simp only [Pi.smul_apply, fieldDerivative, h]

end Derivative

end BVTheory
