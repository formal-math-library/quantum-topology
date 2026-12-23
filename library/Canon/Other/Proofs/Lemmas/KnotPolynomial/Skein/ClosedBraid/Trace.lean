import Canon.Other.Proofs.Lemmas.DiagramAlgebra.HeckeAlgebra.Descent
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.HeckeAlgebra.MarkovTrace
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.ClosedBraid.Rotation
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.ClosedBraid.Stabilisation
import Mathlib.LinearAlgebra.FreeAlgebra

/-!
# The skein value of closed braids as a trace

For `z μ = v⁻¹ - v` the skein value of a closed braid, renormalised by the number of letters and
of strands, factors through the Hecke algebras with `T * T = z T + 1` and gives the Ocneanu trace
with parameter `(v μ)⁻¹`.
-/

noncomputable section

namespace Canon

namespace BraidWord

open BraidGroup
open HeckeAlgebra (mk T toLimit ofLE ofBraid IsOcneanuTrace)

variable {n : ℕ}

/-- The word with all the given generators as positive letters. -/
def positive (l : List (Fin (n - 1))) : BraidWord n := l.map fun i => (i, true)

/-- No generators give the empty word. -/
@[simp] lemma positive_nil : positive ([] : List (Fin (n - 1))) = ([] : BraidWord n) := rfl

/-- A further generator gives a further positive letter. -/
@[simp] lemma positive_cons (i : Fin (n - 1)) (l : List (Fin (n - 1))) :
    positive (i :: l) = (i, true) :: positive l := rfl

/-- The positive word of the same generators on one more strand is the word with a strand added. -/
lemma positive_castSucc (l : List (Fin (n + 1 - 1))) :
    positive (n := n + 1 + 1) (l.map Fin.castSucc) = addStrand (positive l) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (_ :: ·) ih

/-- A further letter adds its sign to the exponent sum. -/
lemma exponentSum_cons (a : Fin (n - 1) × Bool) (w : BraidWord n) :
    Multiplicative.toAdd (exponentSum (ofWord (a :: w))) =
      (if a.2 then 1 else -1) + Multiplicative.toAdd (exponentSum (ofWord w)) := by
  rcases a with ⟨i, b⟩
  cases b <;> simp

/-- Exponent sums add under concatenation. -/
lemma exponentSum_append (u w : BraidWord n) :
    Multiplicative.toAdd (exponentSum (ofWord (u ++ w))) =
      Multiplicative.toAdd (exponentSum (ofWord u)) +
        Multiplicative.toAdd (exponentSum (ofWord w)) := by
  simp

/-- The exponent sum of a positive word is its length. -/
lemma exponentSum_positive (l : List (Fin (n - 1))) :
    Multiplicative.toAdd (exponentSum (ofWord (positive l))) = (l.length : ℤ) := by
  induction l with
  | nil => simp
  | cons i l ih => rw [positive_cons, exponentSum_cons, ih]; simp; ring

variable {K : Type*} [Field K] {v : Kˣ} {z μ : K} (hμ : z * μ = (↑v⁻¹ : K) - v)

/-- The values `μ ^ (c - 1)` of the trivial links. -/
abbrev powValue (μ : K) (c : ℕ) : K := μ ^ (c - 1)

include hμ in
/-- The powers of `μ` satisfy the rule for trivial links. -/
lemma pow_rule (c : ℕ) (hc : 1 ≤ c) :
    z * powValue μ (c + 1) = ((↑v⁻¹ : K) - v) * powValue μ c := by
  rw [powValue, powValue, show c + 1 - 1 = c - 1 + 1 by omega, pow_succ', ← mul_assoc, hμ]

/-- The skein value of a closed word. -/
def closureValue (w : BraidWord n) : K := w.closureDiagram.skeinValue (pow_rule hμ)

/-- The value of a closed word does not change under rotation of the word. -/
lemma closureValue_rotate (u w : BraidWord n) :
    closureValue hμ (u ++ w) = closureValue hμ (w ++ u) := by
  induction u generalizing w with
  | nil => simp
  | cons a u ih =>
    rw [List.cons_append, closureValue, ← skeinValue_closureDiagram_rotate _ a (u ++ w),
      List.append_assoc]
    exact (ih (w ++ [a])).trans (by rw [List.append_assoc, List.singleton_append])

/-- The closed empty word on one strand has the value one. -/
lemma closureValue_one_strand : closureValue hμ ([] : BraidWord 1) = 1 := by
  rw [closureValue, LinkDiagram.skeinValue_of_numCrossings_eq_zero _ rfl,
    show (closureDiagram ([] : BraidWord 1)).numFreeCircles = 1 from rfl]
  exact pow_zero μ

/-- The renormalised value of a positive word. -/
def wordValue (l : List (Fin (n - 1))) : K :=
  (↑v⁻¹ : K) ^ l.length * μ⁻¹ ^ (n - 1) * closureValue hμ (positive l)

/-- The renormalised value does not change under rotation of the word. -/
lemma wordValue_rotate (u w : List (Fin (n - 1))) :
    wordValue hμ (u ++ w) = wordValue hμ (w ++ u) := by
  simp only [wordValue, positive, List.map_append, closureValue_rotate hμ (u.map _),
    List.length_append, add_comm u.length]

/-- The linear extension of the renormalised value to the free algebra. -/
def freeTrace (n : ℕ) : FreeAlgebra K (Fin (n - 1)) →ₗ[K] K :=
  (FreeAlgebra.basisFreeMonoid K _).constr K fun l => wordValue hμ l.toList

/-- The product of the generators in a list. -/
def monomial (l : List (Fin (n - 1))) : FreeAlgebra K (Fin (n - 1)) :=
  (l.map (FreeAlgebra.ι K)).prod

/-- The monomial basis of the free algebra consists of the products of generators. -/
lemma basisFreeMonoid_eq (l : FreeMonoid (Fin (n - 1))) :
    FreeAlgebra.basisFreeMonoid K _ l = monomial l.toList := by
  simp [FreeAlgebra.basisFreeMonoid, FreeAlgebra.equivMonoidAlgebraFreeMonoid, monomial,
    FreeMonoid.lift_apply]

/-- The image of a positive braid is the product of its generators. -/
lemma ofBraid_positive (l : List (Fin (n - 1))) :
    (ofBraid (a := z) (b := (1 : K)) isUnit_one (ofWord (positive l)) : HeckeAlgebra z 1 n) =
      mk z 1 n (monomial l) := by
  induction l with
  | nil => simp [monomial]
  | cons i l ih => simp [monomial, T, ih]

/-- On a monomial the free trace is the renormalised value of its word. -/
lemma freeTrace_monomial (l : List (Fin (n - 1))) :
    freeTrace hμ n (monomial l) = wordValue hμ l := by
  rw [← FreeMonoid.toList_ofList l, ← basisFreeMonoid_eq, freeTrace, Module.Basis.constr_basis]

/-- Linear maps that agree on the monomials are equal. -/
lemma linearMap_ext_monomial {M : Type*} [AddCommMonoid M] [Module K M]
    {f f' : FreeAlgebra K (Fin (n - 1)) →ₗ[K] M} (h : ∀ l, f (monomial l) = f' (monomial l))
    (x : FreeAlgebra K (Fin (n - 1))) : f x = f' x := by
  rw [(FreeAlgebra.basisFreeMonoid K _).ext (f₁ := f) (f₂ := f') fun l => by
    simpa [basisFreeMonoid_eq] using h l.toList]

/-- The monomial of a concatenation is the product of the monomials. -/
lemma monomial_append (u w : List (Fin (n - 1))) :
    monomial (K := K) (u ++ w) = monomial u * monomial w := by
  simp [monomial]

/-- The free trace is symmetric. -/
lemma freeTrace_mul_comm (x y : FreeAlgebra K (Fin (n - 1))) :
    freeTrace hμ n (x * y) = freeTrace hμ n (y * x) :=
  linearMap_ext_monomial (f := (freeTrace hμ n).comp (LinearMap.mulRight K y))
    (f' := (freeTrace hμ n).comp (LinearMap.mulLeft K y)) (fun u =>
      linearMap_ext_monomial (f := (freeTrace hμ n).comp (LinearMap.mulLeft K (monomial u)))
        (f' := (freeTrace hμ n).comp (LinearMap.mulRight K (monomial u))) (fun w => by
          simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
            LinearMap.mulRight_apply, ← monomial_append, freeTrace_monomial]
          exact wordValue_rotate hμ u w) y) x

/-- The free trace respects the Hecke relations. -/
lemma freeTrace_rel {x x' : FreeAlgebra K (Fin (n - 1))} (h : HeckeAlgebra.Rel z 1 n x x')
    (y : FreeAlgebra K (Fin (n - 1))) : freeTrace hμ n (x * y) = freeTrace hμ n (x' * y) := by
  refine linearMap_ext_monomial (f := (freeTrace hμ n).comp (LinearMap.mulLeft K x))
    (f' := (freeTrace hμ n).comp (LinearMap.mulLeft K x')) (fun l => ?_) y
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply]
  have e₁ : ∀ i, FreeAlgebra.ι K i * monomial l = monomial (i :: l) := fun i => by
    simp [monomial]
  have e₂ : ∀ i j, FreeAlgebra.ι K i * monomial (j :: l) = monomial (i :: j :: l) := fun i j => by
    simp [monomial]
  have e₃ : ∀ i j k, FreeAlgebra.ι K i * monomial (j :: k :: l) = monomial (i :: j :: k :: l) :=
    fun i j k => by simp [monomial]
  cases h with
  | quadratic i =>
    simp only [mul_assoc, e₁, e₂, add_mul, smul_mul_assoc, one_mul, map_add, map_smul,
      freeTrace_monomial, smul_eq_mul]
    have hs := skeinValue_closureDiagram_skein (pow_rule hμ) i ((i, true) :: positive l)
    rw [skeinValue_closureDiagram_cancel] at hs
    simp only [wordValue, closureValue, positive_cons, List.length_cons] at hs ⊢
    linear_combination (↑v⁻¹ : K) ^ (l.length + 1) * μ⁻¹ ^ (n - 1) * hs +
      (↑v⁻¹ : K) ^ l.length * μ⁻¹ ^ (n - 1) *
        (closureDiagram (positive l)).skeinValue (pow_rule hμ) * v.inv_mul
  | comm i j hij =>
    simp only [mul_assoc, e₁, e₂, freeTrace_monomial]
    simp only [wordValue, closureValue, positive_cons, List.length_cons,
      skeinValue_closureDiagram_comm _ hij]
  | braid i j hij =>
    simp only [mul_assoc, e₁, e₂, e₃, freeTrace_monomial]
    simp only [wordValue, closureValue, positive_cons, List.length_cons,
      skeinValue_closureDiagram_braid _ hij]

/-- The renormalised value as a functional on the Hecke algebra. -/
def closureTrace (n : ℕ) : HeckeAlgebra z 1 n →ₗ[K] K :=
  HeckeAlgebra.descend (freeTrace hμ n) (freeTrace_mul_comm hμ) fun _ _ h => freeTrace_rel hμ h

/-- The trace of the image of a free element is its free trace. -/
lemma closureTrace_mk (x : FreeAlgebra K (Fin (n - 1))) :
    closureTrace hμ n (mk z 1 n x) = freeTrace hμ n x :=
  HeckeAlgebra.descend_mk _ _ _ x

/-- The closed-braid trace is symmetric. -/
lemma closureTrace_mul_comm (x y : HeckeAlgebra z 1 n) :
    closureTrace hμ n (x * y) = closureTrace hμ n (y * x) :=
  HeckeAlgebra.descend_mul_comm _ _ _ x y

/-- The inclusion carries a monomial to the monomial of the same generators. -/
lemma ofLE_mk_monomial (l : List (Fin (n + 1 - 1))) :
    ofLE (a := z) (b := (1 : K)) (n + 1).le_succ (mk z 1 (n + 1) (monomial l)) =
      mk z 1 (n + 1 + 1) (monomial (l.map Fin.castSucc)) := by
  induction l with
  | nil => simp [monomial]
  | cons i l ih =>
    simp only [monomial, List.map_cons, List.prod_cons, map_mul] at ih ⊢
    rw [ih]
    congr 1
    exact HeckeAlgebra.ofLE_T (a := z) (b := (1 : K)) (n + 1).le_succ i

variable (hμ0 : μ ≠ 0) (hz : z ≠ 0)

/-- A stabilisation multiplies the renormalised value by `v⁻¹ μ⁻¹`. -/
lemma wordValue_stabilisation (l : List (Fin (n + 1 - 1))) :
    wordValue hμ (n := n + 1 + 1) (Fin.last n :: l.map Fin.castSucc) =
      (↑v⁻¹ : K) * μ⁻¹ * wordValue hμ l := by
  have h : closureValue hμ (positive (n := n + 1 + 1) (Fin.last n :: l.map Fin.castSucc)) =
      closureValue hμ (positive l) := by
    rw [positive_cons, positive_castSucc]
    exact skeinValue_closureDiagram_stabilisation (pow_rule hμ) true (positive l)
  simp only [wordValue, h, List.length_cons, List.length_map]
  simp only [Nat.add_sub_cancel, pow_succ]
  ring

include hμ0 hz in
/-- An added strand does not change the renormalised value. -/
lemma wordValue_addStrand (l : List (Fin (n + 1 - 1))) :
    wordValue hμ (n := n + 1 + 1) (l.map Fin.castSucc) = wordValue hμ l := by
  have hs := skeinValue_closureDiagram_skein (pow_rule hμ) (n := n + 1 + 1) (Fin.last n)
    (addStrand (positive l))
  rw [skeinValue_closureDiagram_stabilisation, skeinValue_closureDiagram_stabilisation] at hs
  have h : closureValue hμ (positive (n := n + 1 + 1) (l.map Fin.castSucc)) =
      μ * closureValue hμ (positive l) := by
    refine mul_left_cancel₀ hz ?_
    rw [← mul_assoc, hμ, sub_mul]
    rw [positive_castSucc]
    exact hs.symm.trans (sub_mul ..).symm |>.trans (sub_mul ..)
  simp only [wordValue, h, List.length_map]
  simp only [Nat.add_sub_cancel, pow_succ]
  field_simp

include hμ0 hz in
/-- The closed-braid trace is compatible with adding one strand. -/
lemma closureTrace_ofLE_succ (x : HeckeAlgebra z 1 (n + 1)) :
    closureTrace hμ (n + 1 + 1) (ofLE (n + 1).le_succ x) = closureTrace hμ (n + 1) x := by
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective K (HeckeAlgebra.Rel z 1 (n + 1)) x
  refine linearMap_ext_monomial
    (f := (closureTrace hμ (n + 1 + 1)).comp
      ((ofLE (n + 1).le_succ).toLinearMap.comp (mk z 1 (n + 1)).toLinearMap))
    (f' := (closureTrace hμ (n + 1)).comp (mk z 1 (n + 1)).toLinearMap) (fun l => ?_) x
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, ofLE_mk_monomial,
    closureTrace_mk, freeTrace_monomial]
  exact wordValue_addStrand hμ hμ0 hz l

include hμ0 hz in
/-- The closed-braid traces are compatible with the inclusions. -/
lemma closureTrace_ofLE {k m : ℕ} (h : k + 1 ≤ m + 1) (x : HeckeAlgebra z 1 (k + 1)) :
    closureTrace hμ (m + 1) (ofLE h x) = closureTrace hμ (k + 1) x := by
  induction m, Nat.le_of_succ_le_succ h using Nat.le_induction with
  | base => rw [DirectedSystem.map_self (f := fun _ _ h => ofLE h) x]
  | succ m hkm ih =>
    rw [← DirectedSystem.map_map (f := fun _ _ h => ofLE h) (Nat.succ_le_succ hkm)
      (m + 1).le_succ x, closureTrace_ofLE_succ hμ hμ0 hz, ih]

/-- The trace on all levels, through at least one strand. -/
def levelTrace (n : ℕ) : HeckeAlgebra z 1 n →ₗ[K] K :=
  (closureTrace hμ (n - 1 + 1)).comp (ofLE (by omega)).toLinearMap

/-- On at least one strand the trace of a level is the closed-braid trace. -/
lemma levelTrace_succ (x : HeckeAlgebra z 1 (n + 1)) :
    levelTrace hμ (n + 1) x = closureTrace hμ (n + 1) x :=
  congrArg (closureTrace hμ (n + 1)) (DirectedSystem.map_self (f := fun _ _ h => ofLE h) x)

include hμ0 hz in
/-- The traces of all levels are compatible with the inclusions. -/
lemma levelTrace_ofLE {k m : ℕ} (h : k ≤ m) (x : HeckeAlgebra z 1 k) :
    levelTrace hμ m (ofLE h x) = levelTrace hμ k x := by
  simp only [levelTrace, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply]
  rw [← closureTrace_ofLE hμ hμ0 hz (show k - 1 + 1 ≤ m - 1 + 1 by omega)]
  congr 1
  rw [DirectedSystem.map_map (f := fun _ _ h => ofLE h),
    DirectedSystem.map_map (f := fun _ _ h => ofLE h)]

/-- The closed-braid trace on the inductive limit. -/
def limitTrace : HeckeAlgebra.Limit z (1 : K) →ₗ[K] K :=
  DirectLimit.Module.lift K ℕ (HeckeAlgebra z (1 : K)) (fun _ _ h => ofLE h) (levelTrace hμ)
    fun _ _ h x => levelTrace_ofLE hμ hμ0 hz h x

/-- On each level the trace of the limit is the closed-braid trace. -/
lemma limitTrace_toLimit (x : HeckeAlgebra z 1 (n + 1)) :
    limitTrace hμ hμ0 hz (toLimit z 1 (n + 1) x) = closureTrace hμ (n + 1) x :=
  levelTrace_succ hμ x

/-- The skein values of closed braids form an Ocneanu trace. -/
theorem isOcneanuTrace_limitTrace :
    IsOcneanuTrace ((↑v⁻¹ : K) * μ⁻¹) (limitTrace hμ hμ0 hz) where
  map_one := by
    rw [← map_one (toLimit z (1 : K) 1), limitTrace_toLimit,
      ← map_one (mk z (1 : K) 1), closureTrace_mk,
      show (1 : FreeAlgebra K (Fin (1 - 1))) = monomial [] from rfl, freeTrace_monomial]
    simp [wordValue]
    exact closureValue_one_strand hμ
  map_mul_comm x y := by
    obtain ⟨m, u, w, rfl, rfl⟩ := HeckeAlgebra.exists_toLimit₂ x y
    rw [← HeckeAlgebra.toLimit_ofLE m.le_succ u, ← HeckeAlgebra.toLimit_ofLE m.le_succ w,
      ← map_mul (toLimit _ _ _), ← map_mul (toLimit _ _ _), limitTrace_toLimit, limitTrace_toLimit,
      closureTrace_mul_comm]
  map_mul_T m x := by
    rw [← HeckeAlgebra.toLimit_ofLE (m + 1).le_succ x, ← map_mul, limitTrace_toLimit,
      limitTrace_toLimit, closureTrace_ofLE_succ hμ hμ0 hz]
    obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective K (HeckeAlgebra.Rel z 1 (m + 1)) x
    refine linearMap_ext_monomial
      (f := (closureTrace hμ (m + 1 + 1)).comp
        ((LinearMap.mulRight K (T z 1 (m + 1 + 1) (Fin.last m))).comp
          ((ofLE (m + 1).le_succ).toLinearMap.comp (mk z 1 (m + 1)).toLinearMap)))
      (f' := ((↑v⁻¹ : K) * μ⁻¹) • (closureTrace hμ (m + 1)).comp (mk z 1 (m + 1)).toLinearMap)
      (fun l => ?_) x
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.mulRight_apply, LinearMap.smul_apply, ofLE_mk_monomial, smul_eq_mul, T, ← map_mul,
      closureTrace_mk]
    have e : ∀ (u : List (Fin (m + 1 + 1 - 1))) (i : Fin (m + 1 + 1 - 1)),
        monomial (K := K) u * FreeAlgebra.ι K i = monomial (u ++ [i]) := fun u i => by
      simp [monomial]
    rw [e, freeTrace_monomial, freeTrace_monomial, wordValue_rotate, List.singleton_append]
    exact
      wordValue_stabilisation hμ l

/-- The skein value of a closed braid is its renormalised Ocneanu trace. -/
theorem skeinValue_closureDiagram_eq_trace {tr : HeckeAlgebra.Limit z (1 : K) →ₗ[K] K}
    (hμ0 : μ ≠ 0) (hz : z ≠ 0) (htr : IsOcneanuTrace ((↑v⁻¹ : K) * μ⁻¹) tr) {n : ℕ}
    (w : BraidWord (n + 1)) :
    w.closureDiagram.skeinValue (pow_rule hμ) =
      μ ^ n * (v : K) ^ Multiplicative.toAdd (exponentSum (ofWord w)) *
        tr (toLimit z 1 (n + 1)
          (ofBraid (a := z) isUnit_one (ofWord w) : HeckeAlgebra z 1 (n + 1))) := by
  rw [htr.eq_ocneanuTrace, ← (isOcneanuTrace_limitTrace hμ hμ0 hz).eq_ocneanuTrace,
    limitTrace_toLimit]
  set X : BraidWord (n + 1) → K := fun w =>
    closureTrace hμ (n + 1) (ofBraid (a := z) isUnit_one (ofWord w) : HeckeAlgebra z 1 (n + 1))
  show closureValue hμ w = μ ^ n * (v : K) ^ _ * X w
  have hX : ∀ u r, X (u ++ r) = X (r ++ u) := fun u r => by
    simp only [X, ofWord_append, map_mul, Units.val_mul]
    exact closureTrace_mul_comm hμ _ _
  induction hk : (w.filter fun a => !a.2).length using Nat.strong_induction_on generalizing w with
  | _ k ih =>
    by_cases hneg : ∃ i, (i, false) ∈ w
    · obtain ⟨i, hi⟩ := hneg
      obtain ⟨u, r, rfl⟩ := List.append_of_mem hi
      rw [closureValue_rotate hμ u, hX u, List.cons_append]
      have hplus := ih _ ?_ ((i, true) :: (r ++ u)) rfl
      have hsmooth := ih _ ?_ (r ++ u) rfl
      rotate_left
      · rw [← hk]; simp [List.filter_append]; omega
      · rw [← hk]; simp [List.filter_append]; omega
      have hs := skeinValue_closureDiagram_skein (pow_rule hμ) i (r ++ u)
      change _ * closureValue hμ _ - _ * closureValue hμ _ = _ * closureValue hμ _ at hs
      have hinv : ((ofBraid (a := z) isUnit_one (σ i)⁻¹ : (HeckeAlgebra z 1 (n + 1))ˣ) :
          HeckeAlgebra z 1 (n + 1)) = T z 1 (n + 1) i - z • 1 := by
        simp [ofBraid, HeckeAlgebra.unitT]
      have hXi : X ((i, false) :: (r ++ u)) = X ((i, true) :: (r ++ u)) - z * X (r ++ u) := by
        simp only [X, ofWord_cons, cond_true, cond_false, map_mul, Units.val_mul, hinv,
          HeckeAlgebra.ofBraid_σ, sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul, smul_eq_mul]
      have he : Multiplicative.toAdd (exponentSum (ofWord (u ++ (i, false) :: r))) =
          Multiplicative.toAdd (exponentSum (ofWord (r ++ u))) - 1 := by
        rw [exponentSum_append, exponentSum_cons, exponentSum_append]
        simp
        ring
      have he' : Multiplicative.toAdd (exponentSum (ofWord ((i, true) :: (r ++ u)))) =
          Multiplicative.toAdd (exponentSum (ofWord (r ++ u))) + 1 := by
        rw [exponentSum_cons]
        simp
        ring
      rw [he'] at hplus
      rw [he, hXi]
      set e := Multiplicative.toAdd (exponentSum (ofWord (r ++ u)))
      rw [zpow_sub_one₀ v.ne_zero]
      rw [zpow_add_one₀ v.ne_zero] at hplus
      refine mul_left_cancel₀ v.ne_zero ?_
      rw [hplus, hsmooth, Units.val_inv_eq_inv_val] at hs
      linear_combination (μ ^ n * (v : K) ^ e * z * X (r ++ u)) * mul_inv_cancel₀ v.ne_zero - hs
    · obtain ⟨l, rfl⟩ : ∃ l, positive l = w := by
        refine ⟨w.map Prod.fst, (List.map_map ..).trans ((List.map_congr_left ?_).trans
          (List.map_id w))⟩
        rintro ⟨i, b⟩ hb
        cases b
        · exact absurd ⟨i, hb⟩ hneg
        · rfl
      have hXl : X (positive l) = wordValue hμ l := by
        simp only [X, ofBraid_positive, closureTrace_mk, freeTrace_monomial]
      have he := exponentSum_positive l
      rw [hXl, he, zpow_natCast, wordValue]
      simp only [Nat.add_sub_cancel]
      simp only [inv_pow, Units.val_inv_eq_inv_val]
      field_simp

end BraidWord

end Canon
