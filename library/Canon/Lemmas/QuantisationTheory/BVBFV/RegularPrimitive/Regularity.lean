/-
The homotopy keeps regular functionals regular.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.FieldHomotopy
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.Substitution

/-!
# The homotopy on regular functionals

On fields of given words the homotopy is a finite sum of the functional with `h` on one field and
`π` on some of the others; each change of a field keeps regular functionals regular.

## Main results

* `QuantisationTheory.BVBFV.RegularPrimitive.isLogSum_stateHomotopy`: the homotopy.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open _root_.BVBFV (compositeDegree sideForms koszulSign insertion compositeSpace formalFunctionals)
open FieldTheoryResults.BVBFV
open FieldTheoryResults.BVBFV.ResidualStates (map_zero_vector)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.RegularPrimitive

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

/-- A composite field as a variable. -/
def toPoint (b : WordKind ι) (p : FieldValue n aPart b) :
    (compositeSpace n N ι ρ aPart deg).Point :=
  ⟨Sum.inr (b.inDegree p.1), p.2⟩

/-- The list of fields of given words. -/
def fieldList {k : ℕ} (c : Fin k → WordKind ι) (p : ∀ a, FieldValue n aPart (c a)) :
    List (compositeSpace n N ι ρ aPart deg).Point :=
  List.ofFn fun a => toPoint (c a) (p a)

variable {k : ℕ} {c : Fin k → WordKind ι}

theorem length_fieldList (p : ∀ a, FieldValue n aPart (c a)) :
    (fieldList (ρ := ρ) (deg := deg) c p).length = k :=
  List.length_ofFn

theorem drop_fieldList (p : ∀ a, FieldValue n aPart (c a)) {j : ℕ} (hj : j < k) :
    (fieldList (ρ := ρ) (deg := deg) c p).drop j =
      toPoint (c ⟨j, hj⟩) (p ⟨j, hj⟩) :: (fieldList c p).drop (j + 1) := by
  rw [List.drop_eq_getElem_cons (by rwa [length_fieldList])]
  simp [fieldList]

theorem take_fieldList_succ (p : ∀ a, FieldValue n aPart (c a)) {j : ℕ} (hj : j < k)
    (m : List (compositeSpace n N ι ρ aPart deg).Point) :
    (fieldList c p).take (j + 1) ++ m =
      (fieldList c p).take j ++ toPoint (c ⟨j, hj⟩) (p ⟨j, hj⟩) :: m := by
  rw [List.take_succ_eq_append_getElem (by rwa [length_fieldList]), List.append_assoc,
    List.singleton_append]
  simp [fieldList]

/-- A change of one entry is a change of that field. -/
theorem modify_fieldList (p : ∀ a, FieldValue n aPart (c a)) {j : ℕ} (hj : j < k)
    (g : (compositeSpace n N ι ρ aPart deg).Point → (compositeSpace n N ι ρ aPart deg).Point)
    {g' : FieldValue n aPart (c ⟨j, hj⟩) → FieldValue n aPart (c ⟨j, hj⟩)}
    (hg : ∀ x, g (toPoint (c ⟨j, hj⟩) x) = toPoint (c ⟨j, hj⟩) (g' x)) :
    (fieldList c p).modify j g = fieldList c (Function.update p ⟨j, hj⟩ (g' (p ⟨j, hj⟩))) := by
  refine List.ext_getElem (by simp [length_fieldList]) fun a ha ha' => ?_
  have hak : a < k := by rwa [length_fieldList] at ha'
  rw [List.getElem_modify]
  simp only [fieldList, List.getElem_ofFn]
  by_cases h : j = a
  · subst h
    rw [if_pos rfl, Function.update_self, hg]
  · rw [if_neg h, Function.update_of_ne (fun e => h (congrArg Fin.val e).symm)]

theorem modify_take_append (p : ∀ a, FieldValue n aPart (c a)) {j : ℕ} (hj : j < k)
    (g : (compositeSpace n N ι ρ aPart deg).Point → (compositeSpace n N ι ρ aPart deg).Point)
    (m : List (compositeSpace n N ι ρ aPart deg).Point) :
    ((fieldList c p).take (j + 1) ++ m).modify j g =
      (fieldList c p).take j ++ g (toPoint (c ⟨j, hj⟩) (p ⟨j, hj⟩)) :: m := by
  have hl : ((fieldList (ρ := ρ) (deg := deg) c p).take j).length = j := by
    rw [List.length_take, length_fieldList]
    omega
  rw [take_fieldList_succ p hj, List.modify_eq_take_cons_drop (by simp [hl])]
  simp [hl, List.drop_append]

variable [T2Space N] [CompactSpace N] {oN : Manifold.Orientation (𝓡 n) N}

/-- A functional of lists gives a regular function of fields of given words. -/
def IsRegularOnWords (oN : Manifold.Orientation (𝓡 n) N) (c : Fin k → WordKind ι)
    (f : List (compositeSpace n N ι ρ aPart deg).Point → ℂ) : Prop :=
  IsLogSum oN c fun q β => f (fieldList c fun a => ⟨q a, β a⟩)

variable (H : ∀ inA : Bool, SideHomotopy oN (bif inA then aPart else aPartᶜ))
  {f : List (compositeSpace n N ι ρ aPart deg).Point → ℂ}

theorem pointHomotopy_toPoint (b : WordKind ι) (x : FieldValue n aPart b) :
    pointHomotopy H (toPoint (ρ := ρ) (deg := deg) b x) = toPoint b (fieldHomotopy H b x) := by
  obtain ⟨_ | q, α⟩ := x <;> rfl

/-- `π` at one place keeps regularity. -/
theorem IsRegularOnWords.projection (hn : 1 ≤ n) (hf : IsRegularOnWords oN c f) {j : ℕ}
    (hj : j < k) :
    IsRegularOnWords oN c fun m => f (m.modify j (pointProjection H)) := by
  have h := isLogSum_fieldProjection H hn hf ⟨j, hj⟩
  unfold IsRegularOnWords
  convert h using 3 with q β
  dsimp only
  rw [modify_fieldList _ hj _ (g' := fieldProjection H _) fun x => rfl]
  rfl

/-- `h` at one place with its sign keeps regularity. -/
theorem IsRegularOnWords.homotopy (hn : 1 ≤ n) (hf : IsRegularOnWords oN c f) {j : ℕ}
    (hj : j < k) :
    IsRegularOnWords oN c fun m =>
      koszulSign ℂ (-1) ((compositeSpace n N ι ρ aPart deg).listDegree (m.take j)) *
        f (m.modify j (pointHomotopy H)) := by
  have h := isLogSum_fieldHomotopy H hn hf ⟨j, hj⟩
  unfold IsRegularOnWords
  convert h using 3 with q β
  dsimp only
  rw [modify_fieldList _ hj _ (g' := fieldHomotopy H _) (pointHomotopy_toPoint H _)]
  refine congrArg₂ (· * ·) ?_ rfl
  simp only [koszulSign, neg_one_mul, Int.negOnePow_neg]
  refine congrArg (fun z : ℤ => (((z.negOnePow : ℤˣ) : ℤ) : ℂ)) ?_
  simp only [_root_.BVBFV.GradedSpace.listDegree, fieldList, List.map_take, List.map_ofFn]
  rw [List.sum_take_ofFn]
  exact Finset.sum_congr rfl fun a _ => rfl

/-- The sums with `π` from one place on. -/
theorem IsRegularOnWords.mixedSum (hn : 1 ≤ n) (hf : IsRegularOnWords oN c f) (wt : ℕ → ℕ → ℂ)
    (j : ℕ)
    (s u : ℕ) : IsLogSum oN c fun q β =>
      RegularPrimitive.mixedSum (pointProjection H) wt
        ((fieldList c fun a => ⟨q a, β a⟩).drop j)
        (fun m => f ((fieldList c fun a => ⟨q a, β a⟩).take j ++ m)) s u := by
  induction hd : k - j generalizing j f s u with
  | zero =>
    convert hf.const_mul (wt s u) using 3 with q β
    rw [List.drop_eq_nil_of_le (by rw [length_fieldList]; omega),
      List.take_of_length_le (by rw [length_fieldList]; omega)]
    exact congrArg _ (congrArg f (List.append_nil _))
  | succ d ih =>
    have hj : j < k := by omega
    refine (cast (congrArg _ (funext₂ fun q β => ?_))
      ((ih hf (j + 1) s (u + 1) (by omega)).add
        (ih (hf.projection H hn hj) (j + 1) (s + 1) u (by omega))))
    rw [drop_fieldList _ hj, RegularPrimitive.mixedSum]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine congrArg (fun g => RegularPrimitive.mixedSum _ wt _ g _ _) (funext fun m => ?_)
      rw [take_fieldList_succ _ hj]
      rfl
    · refine congrArg (fun g => RegularPrimitive.mixedSum _ wt _ g _ _) (funext fun m => ?_)
      rw [modify_take_append _ hj]
      rfl

/-- The homotopy from one place on, with the sign of the places before. -/
theorem IsRegularOnWords.slotHomotopy (hn : 1 ≤ n) (hf : IsRegularOnWords oN c f) (j : ℕ)
    (s u : ℕ) : IsLogSum oN c fun q β =>
      koszulSign ℂ (-1) ((compositeSpace n N ι ρ aPart deg).listDegree
          ((fieldList c fun a => ⟨q a, β a⟩).take j)) *
        RegularPrimitive.slotHomotopy (pointProjection H) (pointHomotopy H)
          ((fieldList c fun a => ⟨q a, β a⟩).drop j)
          (fun m => f ((fieldList c fun a => ⟨q a, β a⟩).take j ++ m)) s u := by
  induction hd : k - j generalizing j f s u with
  | zero =>
    convert isLogSum_zero (aPart := aPart) oN c using 3 with q β
    rw [List.drop_eq_nil_of_le (by rw [length_fieldList]; omega)]
    exact mul_zero _
  | succ d ih =>
    have hj : j < k := by omega
    refine (cast (congrArg _ (funext₂ fun q β => ?_))
      (((hf.homotopy H hn hj).mixedSum H hn betaWeight (j + 1) s u).add
        ((ih hf (j + 1) s (u + 1) (by omega)).add
          (ih (hf.projection H hn hj) (j + 1) (s + 1) u (by omega)))))
    set L := fieldList (ρ := ρ) (deg := deg) c fun a => (⟨q a, β a⟩ : FieldValue n aPart (c a))
    set x : (compositeSpace n N ι ρ aPart deg).Point := toPoint (c ⟨j, hj⟩) ⟨q ⟨j, hj⟩, β ⟨j, hj⟩⟩
    set σ := koszulSign ℂ (-1) ((compositeSpace n N ι ρ aPart deg).listDegree (L.take j))
    have hσ : koszulSign ℂ (-1) ((compositeSpace n N ι ρ aPart deg).listDegree (L.take (j + 1))) =
        σ * koszulSign ℂ (-1) ((compositeSpace n N ι ρ aPart deg).degree x.1) := by
      rw [← List.append_nil (L.take (j + 1)), take_fieldList_succ _ hj,
        _root_.BVBFV.listDegree_append, _root_.BVBFV.koszulSign_add_right]
      exact congrArg (fun z => σ * koszulSign ℂ (-1) z) List.sum_singleton
    have hlen : (L.take j).length = j := by
      rw [List.length_take, length_fieldList]
      omega
    rw [drop_fieldList _ hj, RegularPrimitive.slotHomotopy, mul_add, hσ, mul_assoc, mul_assoc,
      ← mul_add, ← mul_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [← mixedSum_smul]
      refine congrArg (fun g => RegularPrimitive.mixedSum _ betaWeight _ g _ _) (funext fun m => ?_)
      rw [modify_take_append _ hj, take_fieldList_succ _ hj, List.take_left' hlen]
      rfl
    · refine congrArg (σ * ·) (congrArg (_ * ·) (congrArg₂ (· + ·) ?_ ?_))
      · refine congrArg (fun g => RegularPrimitive.slotHomotopy _ _ _ g _ _) (funext fun m => ?_)
        rw [take_fieldList_succ _ hj]
        rfl
      · refine congrArg (fun g => RegularPrimitive.slotHomotopy _ _ _ g _ _) (funext fun m => ?_)
        rw [modify_take_append _ hj]
        rfl

variable {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}

/-- A residual variable passes the homotopy with its sign. -/
theorem stateHomotopy_cons_residual
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (x : (Bool × ι × ρ) × ℝ) (l : List (compositeSpace n N ι ρ aPart deg).Point) :
    stateHomotopy H F (residualVariable x :: l) =
      koszulSign (LaurentSeries ℂ) (-1)
          ((compositeSpace n N ι ρ aPart deg).degree (Sum.inl x.1)) *
        stateHomotopy H (insertion (residualVariable x) F) l :=
  slotHomotopy_cons_fixed _ _ (show pointProjection H (residualVariable x) = _ from rfl) _ _
    (fun m => map_zero_vector hF [] m _) 0 0

/-- **The homotopy keeps the orders of a regular functional regular.** -/
theorem isLogSum_stateHomotopy (hn : 1 ≤ n)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ)) {e : ℤ}
    (r : List ((Bool × ι × ρ) × ℝ)) (hreg : IsLogSum oN c (orderCoefficient F r c e)) :
    IsLogSum oN c (orderCoefficient (stateHomotopy H F) r c e) := by
  induction r generalizing F with
  | nil =>
    have h := IsRegularOnWords.slotHomotopy H hn (f := fun m => (F m).coeff e) hreg 0 0 0
    refine cast (congrArg _ (funext₂ fun q β => ?_)) h
    show _ = (stateHomotopy H F _).coeff e
    rw [coeff_stateHomotopy]
    simp only [List.take_zero, List.drop_zero, List.nil_append, _root_.BVBFV.koszulSign,
      _root_.BVBFV.GradedSpace.listDegree, List.map_nil, List.sum_nil, mul_zero,
      Int.negOnePow_zero, Units.val_one, Int.cast_one, one_mul]
    rfl
  | cons x r ih =>
    have h := (ih (F := insertion (residualVariable x) F) (_root_.BVBFV.insertion_mem hF _)
      hreg).const_mul (koszulSign ℂ (-1)
        ((compositeSpace n N ι ρ aPart deg).degree (Sum.inl x.1)))
    refine cast (congrArg _ (funext₂ fun q β => ?_)) h
    show _ = (stateHomotopy H F (residualVariable x :: variableList r _ β)).coeff e
    rw [stateHomotopy_cons_residual H hF, coeff_koszulSign_mul]
    rfl

end QuantisationTheory.BVBFV.RegularPrimitive

end
