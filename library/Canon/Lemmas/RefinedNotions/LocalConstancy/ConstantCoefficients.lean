/-
Brackets of first order with constant coefficients on Euclidean space, given by tables.
-/
import Canon.FieldTheory.BV.LocalLInfinity
import Canon.Lemmas.FurtherTheory.BV.PlaneDeRham
import Canon.Lemmas.RefinedNotions.LocalConstancy.CancellingTerms
import Canon.Lemmas.FurtherNotions.BV.PolyDifferential
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Brackets of first order with constant coefficients

A linear and a binary bracket of first order with constant integral coefficients on a trivial bundle
over `ℝⁿ` are given by two tables of terms. Their degree, their symmetry and the L∞ relations are
read off the tables: a composite of two of them is a table of second derivatives, and its
coefficients have to cancel.

## Main definitions

* `RefinedNotions.LocalConstancy.firstOrderOp`: the operator of a table.
* `RefinedNotions.LocalConstancy.tableBracket`: the brackets of two tables.

## Main results

* `RefinedNotions.LocalConstancy.firstOrderOp_applyFirst`: the composite of two tables.
* `RefinedNotions.LocalConstancy.coderivationSquare_tableBracket`: the L∞ relations.
-/

open BVTheory FurtherNotions FurtherNotions.PolyDifferential
open FurtherTheory.BVExamples (euclideanBundle)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.LocalConstancy

/-- A term of an operator of first order with constant coefficients on arrays with `k` places: its
coefficient, the components of the arguments, the place that is differentiated and the direction. -/
@[ext]
structure FirstOrderTerm (n N k : ℕ) where
  /-- The coefficient. -/
  coeff : ℤ
  /-- The components of the arguments. -/
  word : Fin k → Fin N
  /-- The place that is differentiated. -/
  place : Fin k
  /-- The direction of the derivative. -/
  dir : Fin n

/-- Terms are equal if their data are. -/
instance {n N k : ℕ} : DecidableEq (FirstOrderTerm n N k) :=
  fun _ _ => decidable_of_iff _ FirstOrderTerm.ext_iff.symm

section Derivatives

variable {n k l m : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {s : Kernel E k}

/-- A derivative of a smooth array is taken in each component. -/
theorem slotDeriv_apply (hs : IsSmoothKernel s) (p : Fin k) (v : EuclideanSpace ℝ (Fin n))
    (y : Fin k → EuclideanSpace ℝ (Fin n)) (w : Fin k → Fin E.size) :
    slotDeriv p v s y w = fderiv ℝ (fun z => s z w) y (Pi.single p v) := by
  have h := hasFDerivAt_pi'.1
    ((contMDiff_pow_iff_contDiff.1 hs).differentiable (by simp) y).hasFDerivAt w
  rw [h.fderiv]
  rfl

/-- A derivative of a smooth array is smooth. -/
theorem isSmoothKernel_slotDeriv (hs : IsSmoothKernel s) (p : Fin k)
    (v : EuclideanSpace ℝ (Fin n)) : IsSmoothKernel (slotDeriv p v s) :=
  (isDiffOpOfOrder_slotDeriv p v).contMDiff_apply s hs

/-- Derivatives of a smooth array commute. -/
theorem slotDeriv_comm (hs : IsSmoothKernel s) (p q : Fin k) (v u : EuclideanSpace ℝ (Fin n)) :
    slotDeriv p v (slotDeriv q u s) = slotDeriv q u (slotDeriv p v s) := by
  have hs' := contMDiff_pow_iff_contDiff.1 hs
  have h : ∀ (p q : Fin k) (v u : EuclideanSpace ℝ (Fin n)) y, slotDeriv p v (slotDeriv q u s) y =
      fderiv ℝ (fderiv ℝ s) y (Pi.single p v) (Pi.single q u) := fun p q v u y => by
    have hd : DifferentiableAt ℝ (fderiv ℝ s) y :=
      (hs'.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y
    show fderiv ℝ (fun z => fderiv ℝ s z (Pi.single q u)) y (Pi.single p v) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  funext y
  rw [h, h]
  exact (hs'.contDiffAt.isSymmSndFDerivAt
    (by simp; exact WithTop.coe_le_coe.2 (le_top (a := 2)))) _ _

/-- A derivative after a permutation of the places is one in the place that was moved. -/
theorem slotDeriv_reindex (hs : IsSmoothKernel s) (π : Equiv.Perm (Fin k)) (p : Fin k)
    (v : EuclideanSpace ℝ (Fin n)) :
    slotDeriv p v (reindex π s) = reindex π (slotDeriv (π.symm p) v s) := by
  funext y w
  rw [slotDeriv_apply (hs.reindex π)]
  let P : (Fin k → EuclideanSpace ℝ (Fin n)) →L[ℝ] Fin k → EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (π i)
  have hs' := (contDiff_pi.1 (contMDiff_pow_iff_contDiff.1 hs) (w ∘ π)).differentiable (by simp)
  have h : HasFDerivAt (fun z => reindex π s z w)
      (koszulSign π w • (fderiv ℝ (fun z => s z (w ∘ π)) (y ∘ π)).comp P) y :=
    ((hs' (P y)).hasFDerivAt.comp y P.hasFDerivAt).const_mul _
  rw [h.fderiv, reindex, slotDeriv_apply hs]
  refine congrArg (koszulSign π w * ·) (congrArg (fderiv ℝ (fun z => s z (w ∘ π)) (y ∘ π))
    (funext fun i => ?_))
  show (Pi.single p v : Fin k → EuclideanSpace ℝ (Fin n)) (π i) =
    (Pi.single (π.symm p) v : Fin k → EuclideanSpace ℝ (Fin n)) i
  by_cases hi : π i = p
  · subst hi
    simp
  · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne fun h => hi (by rw [h, π.apply_symm_apply])]

end Derivatives

section Operators

variable {n N k l m : ℕ} {deg : Fin N → ℤ}

/-- The operator with the terms `L a` in component `a` of its values, on the diagonal. -/
def firstOrderOp (L : Fin N → List (FirstOrderTerm n N k)) : MultiOp (euclideanBundle n deg) k :=
  fun s x a => ((L a).map fun t => (t.coeff : ℝ) *
    slotDeriv t.place (EuclideanSpace.single t.dir 1) s (fun _ => x) t.word).sum

/-- The sum over a list of polydifferential operators is one. -/
theorem isPolyDifferentialOperator_list {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {ι : Type*}
    (B : ι → MultiOp E k) (L : List ι) (hB : ∀ t ∈ L, IsPolyDifferentialOperator (B t)) :
    IsPolyDifferentialOperator fun s => (L.map fun t => B t s).sum := by
  induction L with
  | nil =>
    simpa using PolyDifferential.sum (∅ : Finset ℕ) (B := fun _ => (0 : MultiOp E k)) (by simp)
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact PolyDifferential.add (hB t (by simp)) (ih fun u hu => hB u (by simp [hu]))

/-- The operator of a table is polydifferential. -/
theorem isPolyDifferentialOperator_firstOrderOp (L : Fin N → List (FirstOrderTerm n N k)) :
    IsPolyDifferentialOperator (firstOrderOp (deg := deg) L) := by
  let B : Fin N → FirstOrderTerm n N k → MultiOp (euclideanBundle n deg) k := fun a t s x =>
    (LinearMap.single ℝ (fun _ : Fin N => ℝ) a ∘ₗ
      ((t.coeff : ℝ) • (LinearMap.proj t.word : ((Fin k → Fin N) → ℝ) →ₗ[ℝ] ℝ)))
        (slotDeriv t.place (EuclideanSpace.single t.dir 1) s fun _ => x)
  have h := PolyDifferential.sum Finset.univ fun a _ =>
    isPolyDifferentialOperator_list (B a) (L a) fun t _ =>
      isPolyDifferentialOperator_of_linear (isDiffOpOfOrder_slotDeriv _ _) _
  convert h using 1
  funext s x a
  have e : ∀ b (M : List (FirstOrderTerm n N k)), (M.map fun t => B b t s).sum x a =
      if a = b then (M.map fun t => (t.coeff : ℝ) *
        slotDeriv t.place (EuclideanSpace.single t.dir 1) s (fun _ => x) t.word).sum else 0 :=
    fun b M => by
      induction M with
      | nil => simp
      | cons t M ih =>
        rw [List.map_cons, List.sum_cons, Pi.add_apply, Pi.add_apply, ih]
        by_cases h : a = b
        · subst h
          simp [B]
        · simp [B, h]
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_congr rfl fun b _ => e b (L b)]
  simp [firstOrderOp]

/-- The components of the arguments of a second derivative, and the place and the direction of each
of the two derivatives. -/
abbrev SecondOrderKey (n N m : ℕ) : Type := (Fin m → Fin N) × (Fin m × Fin n) × Fin m × Fin n

/-- A second derivative of an array on the diagonal. -/
def secondDeriv (s : Kernel (euclideanBundle n deg) m) (x : EuclideanSpace ℝ (Fin n))
    (u : SecondOrderKey n N m) : ℝ :=
  slotDeriv u.2.1.1 (EuclideanSpace.single u.2.1.2 1)
    (slotDeriv u.2.2.1 (EuclideanSpace.single u.2.2.2 1) s) (fun _ => x) u.1

/-- The place to which an operator in the first `k` places takes a place. -/
def blockPlace (k : ℕ) {l : ℕ} : Fin (k + l) → Fin (1 + l) :=
  Fin.addCases (fun _ => Fin.castAdd l 0) (Fin.natAdd 1)

/-- The terms of the composite of two operators of first order. -/
def compositeTerms (L' : Fin N → List (FirstOrderTerm n N (1 + l)))
    (L : Fin N → List (FirstOrderTerm n N k)) (a : Fin N) : List (SecondOrderKey n N (k + l) × ℤ) :=
  (L' a).flatMap fun t' => (L (t'.word (Fin.castAdd l 0))).flatMap fun t =>
    (List.finRange (k + l)).flatMap fun q => if blockPlace k q = t'.place then
      [((Fin.append t.word (t'.word ∘ Fin.natAdd 1), (q, t'.dir), (Fin.castAdd l t.place, t.dir)),
        t'.coeff * t.coeff)] else []

/-- A derivative of an array in one of the first places. -/
theorem fderiv_append {f : (Fin (k + l) → EuclideanSpace ℝ (Fin n)) → ℝ}
    {x : Fin k → EuclideanSpace ℝ (Fin n)} {z : Fin l → EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f (Fin.append x z)) (p : Fin k)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun x => f (Fin.append x z)) x (Pi.single p v) =
      fderiv ℝ f (Fin.append x z) (Pi.single (Fin.castAdd l p) v) := by
  let P : (Fin k → EuclideanSpace ℝ (Fin n)) →L[ℝ] Fin (k + l) → EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.pi (Fin.addCases (fun i => ContinuousLinearMap.proj i) fun _ => 0)
  have hP : HasFDerivAt (fun x => Fin.append x z) P x := hasFDerivAt_pi.2 fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using hasFDerivAt_apply i x
    · simpa using hasFDerivAt_const (z i) x
  have h : HasFDerivAt (fun x => f (Fin.append x z)) _ x := hf.hasFDerivAt.comp x hP
  rw [h.fderiv]
  refine congrArg (fderiv ℝ f (Fin.append x z)) (funext fun i => ?_)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [P, Pi.single_apply]
  · simp [P, Pi.single_apply, Fin.ext_iff]
    omega

/-- A table applied in the first places of an array. -/
theorem applyFirst_firstOrderOp (L : Fin N → List (FirstOrderTerm n N k))
    {s : Kernel (euclideanBundle n deg) (k + l)} (hs : IsSmoothKernel s)
    (y : Fin (1 + l) → EuclideanSpace ℝ (Fin n)) (γ : Fin (1 + l) → Fin N) :
    applyFirst (firstOrderOp L) s y γ = ((L (γ (Fin.castAdd l 0))).map fun t => (t.coeff : ℝ) *
      slotDeriv (Fin.castAdd l t.place) (EuclideanSpace.single t.dir 1) s (diagFirst k y)
        (Fin.append t.word (γ ∘ Fin.natAdd 1))).sum := by
  rw [applyFirst_eq, firstOrderOp]
  refine congrArg List.sum (List.map_congr_left fun t _ => congrArg ((t.coeff : ℝ) * ·) ?_)
  rw [slotDeriv_apply (hs.firstSlice _ _), slotDeriv_apply hs]
  exact fderiv_append
    ((contDiff_pi.1 (contMDiff_pow_iff_contDiff.1 hs) _).differentiable (by simp) _) _ _

/-- Derivatives of an array after repeating the first point. -/
theorem fderiv_diagFirst {f : (Fin (k + l) → EuclideanSpace ℝ (Fin n)) → ℝ}
    (hf : Differentiable ℝ f) (y : Fin (1 + l) → EuclideanSpace ℝ (Fin n)) (p : Fin (1 + l))
    (v : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (fun y => f (diagFirst k y)) y ∧
      fderiv ℝ (fun y => f (diagFirst k y)) y (Pi.single p v) =
        ((List.finRange (k + l)).map fun q =>
          if blockPlace k q = p then fderiv ℝ f (diagFirst k y) (Pi.single q v) else 0).sum := by
  let P : (Fin (1 + l) → EuclideanSpace ℝ (Fin n)) →L[ℝ] Fin (k + l) → EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (blockPlace k i)
  have hP : ∀ y, diagFirst k y = P y := fun y => funext fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [P, diagFirst, blockPlace]
  have h : HasFDerivAt (fun y => f (P y)) _ y := (hf (P y)).hasFDerivAt.comp y P.hasFDerivAt
  simp only [hP]
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv, ← Fin.sum_univ_def]
  show fderiv ℝ f (P y) (P (Pi.single p v)) = _
  rw [← Finset.univ_sum_single (P (Pi.single p v)), map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs with hq
  · subst hq
    simp [P]
  · simp [P, hq]

/-- **The composite of two operators of first order** with constant coefficients. -/
theorem firstOrderOp_applyFirst (L' : Fin N → List (FirstOrderTerm n N (1 + l)))
    (L : Fin N → List (FirstOrderTerm n N k)) {s : Kernel (euclideanBundle n deg) (k + l)}
    (hs : IsSmoothKernel s) (x : EuclideanSpace ℝ (Fin n)) (a : Fin N) :
    firstOrderOp L' (applyFirst (firstOrderOp L) s) x a =
      ((compositeTerms L' L a).map fun u => u.2 • secondDeriv s x u.1).sum := by
  have hsum : ∀ {ι κ : Type} (M : List ι) (g : ι → List κ) (f : κ → ℝ),
      ((M.flatMap g).map f).sum = (M.map fun t => ((g t).map f).sum).sum := fun M g f => by
    induction M with
    | nil => rfl
    | cons t M ih => simp [ih]
  have hmul : ∀ {ι : Type} (M : List ι) (c : ℝ) (f : ι → ℝ),
      c * (M.map f).sum = (M.map fun t => c * f t).sum := fun M c f => by
    induction M with
    | nil => simp
    | cons t M ih => simp [mul_add, ih]
  have hderiv : ∀ {ι : Type} (M : List ι) (f : ι → (Fin (1 + l) → EuclideanSpace ℝ (Fin n)) → ℝ)
      y v, (∀ t, DifferentiableAt ℝ (f t) y) →
        DifferentiableAt ℝ (fun y => (M.map fun t => f t y).sum) y ∧
          fderiv ℝ (fun y => (M.map fun t => f t y).sum) y v =
            (M.map fun t => fderiv ℝ (f t) y v).sum := fun M f y v hf => by
    induction M with
    | nil => simp
    | cons t M ih =>
      simp only [List.map_cons, List.sum_cons]
      exact ⟨(hf t).add ih.1, by rw [fderiv_fun_add (hf t) ih.1, ← ih.2]; rfl⟩
  rw [compositeTerms, hsum, firstOrderOp]
  refine congrArg List.sum (List.map_congr_left fun t' _ => ?_)
  rw [slotDeriv_apply ((isPolyDifferentialOperator_firstOrderOp L).isSmoothKernel_applyFirst hs)]
  simp only [applyFirst_firstOrderOp L hs]
  have hd : ∀ (t : FirstOrderTerm n N k) W, Differentiable ℝ fun y => slotDeriv
      (Fin.castAdd l t.place) (EuclideanSpace.single t.dir 1) s y W := fun t W =>
    (contDiff_pi.1 (contMDiff_pow_iff_contDiff.1
      (isSmoothKernel_slotDeriv hs _ _)) W).differentiable (by simp)
  rw [(hderiv _ _ _ _ fun t => (fderiv_diagFirst (hd t _) _ t'.place 0).1.const_mul _).2, hmul,
    hsum]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  rw [fderiv_const_mul (fderiv_diagFirst (hd t _) _ t'.place 0).1, smul_apply,
    (fderiv_diagFirst (hd t _) _ _ _).2, hsum, smul_eq_mul, hmul, hmul]
  refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
  split_ifs with hq
  · rw [List.map_singleton, List.sum_singleton, secondDeriv,
      slotDeriv_apply (isSmoothKernel_slotDeriv hs _ _), zsmul_eq_mul, Int.cast_mul, mul_assoc]
    have hx : (diagFirst k fun _ : Fin (1 + l) => x) = fun _ => x := funext fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [diagFirst]
    rw [hx]
  · simp

/-- The pairs of places whose order a permutation reverses. -/
def inversions (π : Equiv.Perm (Fin m)) : List (Fin m × Fin m) :=
  (List.finRange m ×ˢ List.finRange m).filter fun p => p.1 < p.2 ∧ π p.2 < π p.1

/-- The Koszul sign of a permutation, as an integer. -/
def wordSign (deg : Fin N → ℤ) (π : Equiv.Perm (Fin m)) (w : Fin m → Fin N) : ℤ :=
  ((inversions π).map fun p =>
    if deg (w (π p.1)) % 2 = 1 ∧ deg (w (π p.2)) % 2 = 1 then -1 else 1).prod

/-- It is the Koszul sign. -/
theorem cast_wordSign (π : Equiv.Perm (Fin m)) (w : Fin m → Fin N) :
    (wordSign deg π w : ℝ) = koszulSign (E := euclideanBundle n deg) π w := by
  have hfilter : ∀ (M : List (Fin m × Fin m)) (P : Fin m × Fin m → Prop) [DecidablePred P]
      (f : Fin m × Fin m → ℝ),
      ((M.filter P).map f).prod = (M.map fun p => if P p then f p else 1).prod := fun M P _ f => by
    induction M with
    | nil => rfl
    | cons p M ih => by_cases h : P p <;> simp [h, ih]
  have hprod : ∀ (M M' : List (Fin m)) (f : Fin m × Fin m → ℝ), ((M ×ˢ M').map f).prod =
      (M.map fun i => (M'.map fun j => f (i, j)).prod).prod := fun M M' f => by
    induction M with
    | nil => rfl
    | cons i M ih => simp [List.product_cons, ih, Function.comp_def]
  have hsign : ∀ a b : ℤ, (((if a % 2 = 1 ∧ b % 2 = 1 then -1 else 1 : ℤ)) : ℝ) =
      (-1 : ℝ) ^ (a * b) := fun a b => by
    split_ifs with h
    · rw [((Int.odd_iff.2 h.1).mul (Int.odd_iff.2 h.2)).neg_one_zpow]
      simp
    · rw [Even.neg_one_zpow, Int.cast_one]
      rw [Int.even_mul, ← Int.not_odd_iff_even, ← Int.not_odd_iff_even, Int.odd_iff, Int.odd_iff]
      exact not_and_or.1 h
  rw [wordSign, Int.cast_list_prod, List.map_map, inversions, hfilter, hprod, koszulSign]
  simp only [Function.comp_apply, hsign, Fin.prod_univ_def]

/-- The second derivative after a permutation of the places, with the two derivatives in order. -/
def permuteKey (π : Equiv.Perm (Fin m)) (u : SecondOrderKey n N m) : SecondOrderKey n N m :=
  let p := (π.symm u.2.1.1, u.2.1.2)
  let q := (π.symm u.2.2.1, u.2.2.2)
  if p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 ≤ q.2 then (u.1 ∘ π, p, q) else (u.1 ∘ π, q, p)

/-- A second derivative of an array with permuted places. -/
theorem secondDeriv_reindex {s : Kernel (euclideanBundle n deg) m} (hs : IsSmoothKernel s)
    (π : Equiv.Perm (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (u : SecondOrderKey n N m) :
    secondDeriv (reindex π s) x u = wordSign deg π u.1 * secondDeriv s x (permuteKey π u) := by
  obtain ⟨w, ⟨p, i⟩, q, j⟩ := u
  have h : secondDeriv (reindex π s) x (w, (p, i), q, j) = wordSign deg π w *
      secondDeriv s x (w ∘ π, (π.symm p, i), π.symm q, j) := by
    rw [secondDeriv, slotDeriv_reindex hs, slotDeriv_reindex (isSmoothKernel_slotDeriv hs _ _),
      reindex, cast_wordSign (n := n)]
    rfl
  rw [h, permuteKey]
  dsimp only
  split_ifs
  · rfl
  · rw [secondDeriv, secondDeriv, slotDeriv_comm hs]

/-- The terms of the composites of two operators of first order, for the arguments in the orders of
a list. -/
def squareTerms (deg : Fin N → ℤ) (P : List (Equiv.Perm (Fin (k + l))))
    (L' : Fin N → List (FirstOrderTerm n N (1 + l))) (L : Fin N → List (FirstOrderTerm n N k))
    (a : Fin N) : List (SecondOrderKey n N (k + l) × ℤ) :=
  P.flatMap fun π => (compositeTerms L' L a).map fun u =>
    (permuteKey π u.1, wordSign deg π u.1.1 * u.2)

/-- The sum of the composites for the orders in a list. -/
theorem sum_firstOrderOp_applyFirst (P : List (Equiv.Perm (Fin (k + l))))
    (L' : Fin N → List (FirstOrderTerm n N (1 + l))) (L : Fin N → List (FirstOrderTerm n N k))
    {s : Kernel (euclideanBundle n deg) (k + l)} (hs : IsSmoothKernel s)
    (x : EuclideanSpace ℝ (Fin n)) (a : Fin N) :
    (P.map fun π => firstOrderOp L' (applyFirst (firstOrderOp L) (reindex π s)) x a).sum =
      ((squareTerms deg P L' L a).map fun u => u.2 • secondDeriv s x u.1).sum := by
  induction P with
  | nil => rfl
  | cons π P ih =>
    rw [List.map_cons, List.sum_cons, ih, squareTerms, squareTerms, List.flatMap_cons,
      List.map_append, List.sum_append, firstOrderOp_applyFirst L' L (hs.reindex π), List.map_map]
    refine congrArg (· + _) (congrArg List.sum (List.map_congr_left fun u _ => ?_))
    simp only [Function.comp_apply, secondDeriv_reindex hs, zsmul_eq_mul, Int.cast_mul]
    ring

/-- A linear and a binary bracket, and no others. -/
def tableBracket (L : Fin N → List (FirstOrderTerm n N 1))
    (Q : Fin N → List (FirstOrderTerm n N 2)) : (k : ℕ) → MultiOp (euclideanBundle n deg) k
  | 1 => firstOrderOp L
  | 2 => firstOrderOp Q
  | _ => 0

/-- A numbering of the second derivatives. -/
def keyEquiv : SecondOrderKey n N m ≃ Fin (N ^ m * (m * n * (m * n))) :=
  (finFunctionFinEquiv.prodCongr ((finProdFinEquiv.prodCongr finProdFinEquiv).trans
    finProdFinEquiv)).trans finProdFinEquiv

/-- The coefficients of each second derivative in a list add up to zero. -/
def derivativesCancel (M : List (SecondOrderKey n N m × ℤ)) : Bool :=
  cancels (fun h => h * 48271 % 65537) (M.map fun u => ((keyEquiv u.1 : ℕ), u.2))

/-- Then so do the derivatives of every array. -/
theorem sum_secondDeriv_eq_zero {M : List (SecondOrderKey n N m × ℤ)}
    (h : derivativesCancel M = true) (s : Kernel (euclideanBundle n deg) m)
    (x : EuclideanSpace ℝ (Fin n)) : (M.map fun u => u.2 • secondDeriv s x u.1).sum = 0 :=
  sum_eq_zero_of_cancels_code (Fin.val_injective.comp keyEquiv.injective) _ h

/-- The operator of a table vanishes on the zero array. -/
theorem firstOrderOp_zero (L : Fin N → List (FirstOrderTerm n N k)) :
    firstOrderOp (deg := deg) L 0 = 0 := by
  funext x a
  refine List.sum_eq_zero fun r hr => ?_
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hr
  have h : slotDeriv t.place (EuclideanSpace.single t.dir 1)
      (0 : Kernel (euclideanBundle n deg) k) = 0 := by
    funext y
    show fderiv ℝ (fun _ => 0) y _ = 0
    simp
  rw [h]
  exact mul_zero _

variable {L : Fin N → List (FirstOrderTerm n N 1)} {Q : Fin N → List (FirstOrderTerm n N 2)}

/-- **The L∞ relations of two tables** hold if the coefficients of the composites cancel. -/
theorem coderivationSquare_tableBracket
    (h₁ : ∀ a, derivativesCancel (squareTerms (k := 1) (l := 0) deg [1] L L a) = true)
    (h₂ : ∀ a, derivativesCancel (squareTerms (k := 2) (l := 0) deg [1] L Q a ++
      squareTerms (k := 1) (l := 1) deg [1, Equiv.swap 0 1] Q L a) = true)
    (h₃ : ∀ a, derivativesCancel (squareTerms (k := 2) (l := 1) deg
      [1, Equiv.swap 1 2, Equiv.swap 0 2 * Equiv.swap 1 2] Q Q a) = true)
    (m : ℕ) (s : Kernel (euclideanBundle n deg) m) (hs : IsSmoothKernel s) :
    coderivationSquare (tableBracket L Q) m s = 0 := by
  have hB : ∀ k, 3 ≤ k → tableBracket (deg := deg) L Q k = 0 := fun k hk => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rfl
  have h0 : ∀ k, tableBracket (deg := deg) L Q k 0 = 0
    | 0 | _ + 3 => rfl
    | 1 => firstOrderOp_zero L
    | 2 => firstOrderOp_zero Q
  have hzero : ∀ (k l : ℕ) (t : Kernel (euclideanBundle n deg) (k + l)), k = 0 ∨ 3 ≤ k ∨ 2 ≤ l →
      tableBracket L Q (1 + l) (applyFirst (tableBracket L Q k) t) = 0 := by
    rintro k l t (rfl | h | h)
    · exact h0 _
    · rw [hB k h]
      exact h0 _
    · rw [hB _ (by omega)]
      rfl
  funext x a
  simp only [coderivationSquare, Finset.sum_apply, Pi.zero_apply]
  rcases m with _ | _ | _ | _ | m
  · exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun π _ => by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
      rw [hzero _ _ _ (Or.inl (by omega))]; rfl
  · rw [Finset.sum_eq_single ⟨(1, 0), by decide⟩ (fun p _ hp => Finset.sum_eq_zero fun π _ => by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
      have h1 : p.1.1 ≠ 1 := fun h => hp (Subtype.ext (Prod.ext h (by simpa [h] using this)))
      rw [hzero _ _ _ (Or.inl (by omega))]; rfl) (fun h => absurd (Finset.mem_univ _) h)]
    have h := (sum_firstOrderOp_applyFirst (k := 1) (l := 0) [1] L L hs x a).trans
      (sum_secondDeriv_eq_zero (h₁ a) s x)
    rw [List.map_singleton, List.sum_singleton] at h
    rw [show shuffles 1 0 = ({1} : Finset (Equiv.Perm (Fin (1 + 0)))) by decide,
      Finset.sum_singleton]
    exact h
  · rw [show (Finset.univ : Finset (Finset.antidiagonal (0 + 1 + 1))) =
      {⟨(0, 2), by decide⟩, ⟨(2, 0), by decide⟩, ⟨(1, 1), by decide⟩} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_eq_zero (fun π _ => by rw [hzero _ _ _ (Or.inl rfl)]; rfl), zero_add]
    have h := sum_secondDeriv_eq_zero (h₂ a) s x
    rw [List.map_append, List.sum_append] at h
    have h' := (congrArg₂ (· + ·) (sum_firstOrderOp_applyFirst (k := 2) (l := 0) [1] L Q hs x a)
      (sum_firstOrderOp_applyFirst (k := 1) (l := 1) [1, Equiv.swap 0 1] Q L hs x a)).trans h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h'
    rw [show shuffles 2 0 = ({1} : Finset (Equiv.Perm (Fin (2 + 0)))) by decide,
      show shuffles 1 1 = ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin (1 + 1)))) by decide,
      Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_singleton]
    exact h'
  · rw [Finset.sum_eq_single ⟨(2, 1), by decide⟩ (fun p _ hp => Finset.sum_eq_zero fun π _ => by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
      have h1 : p.1.1 ≠ 2 := fun h => hp (Subtype.ext (Prod.ext h (show p.1.2 = 1 by omega)))
      rw [hzero _ _ _ (by omega)]; rfl) (fun h => absurd (Finset.mem_univ _) h)]
    have h := (sum_firstOrderOp_applyFirst (k := 2) (l := 1)
      [1, Equiv.swap 1 2, Equiv.swap 0 2 * Equiv.swap 1 2] Q Q hs x a).trans
        (sum_secondDeriv_eq_zero (h₃ a) s x)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    have hsh : shuffles 2 1 = ({1, Equiv.swap 1 2, Equiv.swap 0 2 * Equiv.swap 1 2} :
        Finset (Equiv.Perm (Fin (2 + 1)))) := by
      simp only [shuffles, StrictMono]
      decide
    rw [hsh, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    exact h
  · exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun π _ => by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
      rw [hzero _ _ _ (by omega)]; rfl

/-- The brackets of two tables are polydifferential. -/
theorem isPolyDifferentialOperator_tableBracket :
    ∀ k, IsPolyDifferentialOperator (tableBracket (deg := deg) L Q k)
  | 1 => isPolyDifferentialOperator_firstOrderOp L
  | 2 => isPolyDifferentialOperator_firstOrderOp Q
  | 0 | _ + 3 => by
    simpa using! isPolyDifferentialOperator_list (E := euclideanBundle n deg)
      (fun _ : ℕ => (0 : MultiOp _ _)) [] (by simp)

/-- The operator of a table has degree one if its terms have. -/
theorem firstOrderOp_eq_zero {L : Fin N → List (FirstOrderTerm n N k)}
    (hL : ∀ a, ∀ t ∈ L a, ∑ i, deg (t.word i) + 1 = deg a) {s : Kernel (euclideanBundle n deg) k}
    (hs : IsSmoothKernel s) (x : EuclideanSpace ℝ (Fin n)) (a : Fin N)
    (h : ∀ y α, (euclideanBundle n deg).wordDegree α + 1 = deg a → s y α = 0) :
    firstOrderOp L s x a = 0 := by
  refine List.sum_eq_zero fun r hr => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
  rw [slotDeriv_apply hs, show (fun z => s z t.word) = fun _ => 0 from
    funext fun z => h z _ (hL a t ht)]
  simp

/-- The brackets of two tables have degree one if their terms have. -/
theorem tableBracket_eq_zero (hL : ∀ a, ∀ t ∈ L a, ∑ i, deg (t.word i) + 1 = deg a)
    (hQ : ∀ a, ∀ t ∈ Q a, ∑ i, deg (t.word i) + 1 = deg a) :
    ∀ k (s : Kernel (euclideanBundle n deg) k), IsSmoothKernel s → ∀ x a,
      (∀ y α, (euclideanBundle n deg).wordDegree α + 1 = deg a → s y α = 0) →
        tableBracket L Q k s x a = 0
  | 1, _, hs, x, a, h => firstOrderOp_eq_zero hL hs x a h
  | 2, _, hs, x, a, h => firstOrderOp_eq_zero hQ hs x a h
  | 0, _, _, _, _, _ | _ + 3, _, _, _, _, _ => rfl

/-- A term of a binary operator with its arguments exchanged. -/
def swapTerm (deg : Fin N → ℤ) (t : FirstOrderTerm n N 2) : FirstOrderTerm n N 2 :=
  ⟨wordSign deg (Equiv.swap 0 1) t.word * t.coeff, t.word ∘ Equiv.swap 0 1,
    Equiv.swap 0 1 t.place, t.dir⟩

/-- The brackets of two tables are graded symmetric if exchanging the arguments permutes the terms
of the binary one. -/
theorem tableBracket_reindex (hQ : ∀ a, ((Q a).map (swapTerm deg)).Perm (Q a)) :
    ∀ k (π : Equiv.Perm (Fin k)) (s : Kernel (euclideanBundle n deg) k), IsSmoothKernel s →
      tableBracket L Q k (reindex π s) = tableBracket L Q k s
  | 0, _, _, _ | _ + 3, _, _, _ => rfl
  | 1, π, s, _ => by rw [Subsingleton.elim π 1, reindex_one]
  | 2, π, s, hs => by
    have h : ∀ π : Equiv.Perm (Fin 2), π = 1 ∨ π = Equiv.swap 0 1 := by decide
    rcases h π with rfl | rfl
    · rw [reindex_one]
    · funext x a
      refine Eq.trans (congrArg List.sum (?_ : _ = ((Q a).map (swapTerm deg)).map _))
        ((hQ a).map _).sum_eq
      rw [List.map_map]
      refine List.map_congr_left fun t _ => ?_
      rw [slotDeriv_reindex hs, reindex, ← cast_wordSign (n := n)]
      simp only [Function.comp_apply, swapTerm, Int.cast_mul, Equiv.symm_swap]
      exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm

/-- The brackets of two tables commute with translations. -/
theorem tableBracket_translate (v : EuclideanSpace ℝ (Fin n)) :
    ∀ k (s : Kernel (euclideanBundle n deg) k) (x : EuclideanSpace ℝ (Fin n)),
      tableBracket L Q k (fun y => s fun i => y i + v) x = tableBracket L Q k s (x + v) := by
  have h : ∀ {k} (M : Fin N → List (FirstOrderTerm n N k)) (s : Kernel (euclideanBundle n deg) k) x,
      firstOrderOp M (fun y => s fun i => y i + v) x = firstOrderOp M s (x + v) := fun M s x => by
    have hs : ∀ p u, slotDeriv p u (fun y => s fun i => y i + v) (fun _ => x) =
        slotDeriv p u s fun _ => x + v := fun p u => by
      rw [slotDeriv, slotDeriv]
      exact congrArg (· (Pi.single p u)) (fderiv_comp_add_right (𝕜 := ℝ) (f := s) fun _ => v)
    exact funext fun a => by simp only [firstOrderOp, hs]
  intro k s x
  match k with
  | 0 | _ + 3 => rfl
  | 1 => exact h L s x
  | 2 => exact h Q s x

end Operators

end RefinedNotions.LocalConstancy
