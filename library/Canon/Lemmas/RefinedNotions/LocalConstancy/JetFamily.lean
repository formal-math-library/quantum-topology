/-
Smooth families of classical observables on Euclidean space.
-/
import Canon.Lemmas.RefinedNotions.LocalConstancy.TranslateJet

/-!
# Smooth families of observables

A family of sequences of coefficients is smooth when it takes smooth families of arrays to smooth
functions.  Products of smooth families are smooth, and their derivatives follow the Leibniz rule.

## Main definitions

* `BVTheory.IsSmoothJetFamily`: smooth families.
* `BVTheory.HasJetDeriv`: derivatives of curves.
* `BVTheory.jetProd`: products of several observables.

## Main results

* `BVTheory.isSmoothJetFamily_jetProd`: products of smooth families.
* `BVTheory.hasJetDeriv_jetProd`: the derivative in one factor.
-/

open scoped Manifold ContDiff Topology
open Set MeasureTheory

noncomputable section

namespace BVTheory

variable {n k l m : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))}

/-- The product of observables on a smooth array. -/
theorem observableMul_apply (A B : Jet E) {s : Kernel E m} (hs : IsSmoothKernel s) :
    observableMul A B m s = ∑ p : Finset.antidiagonal m, ∑ π ∈ shuffles p.1.1 p.1.2,
      A p.1.1 fun x α => B p.1.2 fun y β => (-1 : ℝ) ^ (E.wordDegree α * E.wordDegree β) *
        reindex π (castKernel (Finset.mem_antidiagonal.mp p.2).symm s) (Fin.append x y)
          (Fin.append α β) := by
  rw [observableMul, onSmooth_apply _ hs]
  simp only [jetMul, Finset.sum_apply, castFunctional, shuffleProduct, tensor]

/-- The arrays of the last places of a family, with the first places as parameters. -/
def tensorFamily {P : Type*} (σ : P → Kernel E m) (h : m = k + l) (π : Equiv.Perm (Fin (k + l)))
    (α : Fin k → Fin E.size) (z : P × (Fin k → EuclideanSpace ℝ (Fin n))) : Kernel E l :=
  fun y β => (-1 : ℝ) ^ (E.wordDegree α * E.wordDegree β) *
    reindex π (castKernel h (σ z.1)) (Fin.append z.2 y) (Fin.append α β)

/-- For a smooth family they form a smooth family. -/
theorem contDiff_tensorFamily {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {σ : P → Kernel E m}
    (hσ : ContDiff ℝ ∞ fun z : P × (Fin m → EuclideanSpace ℝ (Fin n)) => σ z.1 z.2)
    (h : m = k + l) (π : Equiv.Perm (Fin (k + l))) (α : Fin k → Fin E.size) :
    ContDiff ℝ ∞ fun z : (P × (Fin k → EuclideanSpace ℝ (Fin n))) ×
      (Fin l → EuclideanSpace ℝ (Fin n)) => tensorFamily σ h π α z.1 z.2 := by
  subst h
  refine contDiff_pi.2 fun β => contDiff_const.mul (contDiff_const.mul ?_)
  refine (contDiff_pi.1 hσ _).comp ((contDiff_fst.comp contDiff_fst).prodMk
    (contDiff_pi.2 fun i => ?_))
  have h : ∀ j, ContDiff ℝ ∞ fun z : (P × (Fin k → EuclideanSpace ℝ (Fin n))) ×
      (Fin l → EuclideanSpace ℝ (Fin n)) => Fin.append z.1.2 z.2 j := fun j => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]
      exact (contDiff_apply ℝ (EuclideanSpace ℝ (Fin n)) i).comp (contDiff_snd.comp contDiff_fst)
    · simp only [Fin.append_right]
      exact (contDiff_apply ℝ (EuclideanSpace ℝ (Fin n)) i).comp contDiff_snd
  exact h (π i)

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- A family of sequences of coefficients with parameters in a normed space is smooth when it takes
smooth families of arrays to smooth functions. -/
def IsSmoothJetFamily (A : Q → Jet E) : Prop :=
  ∀ (m : ℕ) (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (σ : P → Kernel E m),
    (ContDiff ℝ ∞ fun z : P × (Fin m → EuclideanSpace ℝ (Fin n)) => σ z.1 z.2) →
      ContDiff ℝ ∞ fun z : Q × P => A z.1 m (σ z.2)

/-- The translates of an observable by a smooth family of vectors form a smooth family. -/
theorem isSmoothJetFamily_translateJet [FiniteDimensional ℝ Q] {O : Jet E}
    (hO : ∀ k, IsDistribution (O k)) (hOc : ∀ k, IsCompact (distSupport (O k)))
    {L : Q → EuclideanSpace ℝ (Fin n)} (hL : ContDiff ℝ ∞ L) :
    IsSmoothJetFamily fun q => translateJet (L q) O := fun m P _ _ _ σ hσ =>
  (hO m).contDiff_apply (hOc m) (σ := fun z : Q × P => translateKernel (L z.1) (σ z.2))
    (hσ.comp ((contDiff_snd.comp contDiff_fst).prodMk (contDiff_pi.2 fun i =>
      ((contDiff_apply ℝ _ i).comp contDiff_snd).add (hL.comp (contDiff_fst.comp contDiff_fst)))))

/-- A constant family of observables is smooth. -/
theorem isSmoothJetFamily_const {O : Jet E} (hO : ∀ k, IsDistribution (O k))
    (hOc : ∀ k, IsCompact (distSupport (O k))) : IsSmoothJetFamily fun _ : Q => O :=
  fun m _ _ _ _ _ hσ => ((hO m).contDiff_apply (hOc m) hσ).comp contDiff_snd

/-- **The product of smooth families is smooth.** -/
theorem IsSmoothJetFamily.observableMul [FiniteDimensional ℝ Q] {A B : Q → Jet E}
    (hA : IsSmoothJetFamily A) (hB : IsSmoothJetFamily B) :
    IsSmoothJetFamily fun q => observableMul (A q) (B q) := fun m P _ _ _ σ hσ => by
  have hs : ∀ p, IsSmoothKernel (σ p) := fun p =>
    isSmoothKernel_iff_contDiff.2 (hσ.comp (contDiff_const.prodMk contDiff_id))
  simp only [observableMul_apply _ _ (hs _)]
  refine ContDiff.sum fun p _ => ContDiff.sum fun π _ => ?_
  have h := (Finset.mem_antidiagonal.mp p.2).symm
  exact (hA p.1.1 (Q × P) (fun z x α => B z.1 p.1.2 (tensorFamily σ h π α (z.2, x)))
    (contDiff_pi.2 fun α => (hB p.1.2 _ _ (contDiff_tensorFamily hσ h π α)).comp
      ((contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)))).comp
    (contDiff_fst.prodMk contDiff_id)

/-- A curve of sequences of coefficients with its derivative, on each smooth array. -/
def HasJetDeriv (A A' : ℝ → Jet E) : Prop :=
  ∀ m (s : Kernel E m), IsSmoothKernel s → ∀ t, HasDerivAt (fun t => A t m s) (A' t m s) t

/-- The derivative of a product in the first factor. -/
theorem HasJetDeriv.observableMul_left {A A' : ℝ → Jet E} (hA : HasJetDeriv A A') {B : Jet E}
    (hB : IsSmoothJetFamily fun _ : ℝ => B) :
    HasJetDeriv (fun t => observableMul (A t) B) fun t => observableMul (A' t) B := by
  intro m s hs t
  simp only [observableMul_apply _ _ hs]
  refine HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun π _ => hA _ _ ?_ t
  exact isSmoothKernel_iff_contDiff.2 (contDiff_pi.2 fun α =>
    (hB p.1.2 _ _ (contDiff_tensorFamily (P := ℝ) (σ := fun _ => s)
      ((isSmoothKernel_iff_contDiff.1 hs).comp contDiff_snd)
      (Finset.mem_antidiagonal.mp p.2).symm π α)).comp ((contDiff_const (c := (0 : ℝ))).prodMk
        ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)))

/-- The derivative of a product in the second factor. -/
theorem HasJetDeriv.observableMul_right {B B' : ℝ → Jet E} (hB' : HasJetDeriv B B')
    (hB : IsSmoothJetFamily B) {A : Jet E} (hA : ∀ k, IsDistribution (A k))
    (hAc : ∀ k, IsCompact (distSupport (A k))) :
    HasJetDeriv (fun t => observableMul A (B t)) fun t => observableMul A (B' t) := by
  intro m s hs t
  simp only [observableMul_apply _ _ hs]
  refine HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun π _ => ?_
  have h := (Finset.mem_antidiagonal.mp p.2).symm
  have hσ := fun α => contDiff_tensorFamily (P := ℝ) (σ := fun _ => s)
    ((isSmoothKernel_iff_contDiff.1 hs).comp contDiff_snd) h π α
  refine ((hA p.1.1).hasDerivAt_apply (hAc p.1.1)
    (σ := fun t x α => B t p.1.2 (tensorFamily (fun _ => s) h π α ((0 : ℝ), x)))
    (contDiff_pi.2 fun α => (hB p.1.2 _ _ (hσ α)).comp (contDiff_fst.prodMk
      ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_snd))) t).congr_deriv
    (congrArg (A p.1.1) (funext fun x => funext fun α => ?_))
  exact (hB' p.1.2 _ (isSmoothKernel_iff_contDiff.2 ((hσ α).comp
    ((contDiff_const (c := ((0 : ℝ), x))).prodMk contDiff_id))) t).deriv

/-- The product of several observables, with the first factor in front. -/
def jetProd {k : ℕ} (O : Fin k → Jet E) : Jet E :=
  (List.ofFn O).foldr observableMul (observableOne E)

/-- The product of one more observable. -/
theorem jetProd_succ (O : Fin (k + 1) → Jet E) :
    jetProd O = observableMul (O 0) (jetProd fun i => O i.succ) := by
  simp [jetProd, List.ofFn_succ]

/-- The unit is an observable with compact support. -/
theorem isSmoothJetFamily_observableOne : IsSmoothJetFamily fun _ : Q => observableOne E :=
  isSmoothJetFamily_const (fun k => (observableOne_mem ∅).isDistribution k) fun k =>
    ((observableOne_mem ∅).hasCompactSupportIn k).isCompact_distSupport

/-- **Products of smooth families are smooth.** -/
theorem isSmoothJetFamily_jetProd [FiniteDimensional ℝ Q] {k : ℕ} {A : Fin k → Q → Jet E}
    (hA : ∀ j, IsSmoothJetFamily (A j)) : IsSmoothJetFamily fun q => jetProd fun j => A j q := by
  induction k with
  | zero => exact isSmoothJetFamily_observableOne
  | succ k ih =>
    simp only [jetProd_succ]
    exact (hA 0).observableMul (ih fun j => hA j.succ)

/-- **The derivative of a product** in one of its factors. -/
theorem hasJetDeriv_jetProd {k : ℕ} {O : Fin k → Jet E} (hO : ∀ j k, IsDistribution (O j k))
    (hOc : ∀ j k, IsCompact (distSupport (O j k))) (j : Fin k) {B B' : ℝ → Jet E}
    (hB : IsSmoothJetFamily B) (hB' : HasJetDeriv B B') :
    HasJetDeriv (fun t => jetProd (Function.update O j (B t)))
      fun t => jetProd (Function.update O j (B' t)) := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    simp only [jetProd_succ]
    refine Fin.cases ?_ (fun j => ?_) j
    · have h : ∀ C : Jet E, (fun i : Fin k => Function.update O 0 C i.succ) = fun i => O i.succ :=
        fun C => funext fun i => Function.update_of_ne (Fin.succ_ne_zero i) _ _
      simp only [h, Function.update_self]
      exact hB'.observableMul_left (isSmoothJetFamily_jetProd fun j =>
        isSmoothJetFamily_const (hO j.succ) (hOc j.succ))
    · have h : ∀ C : Jet E, (fun i : Fin k => Function.update O j.succ C i.succ) =
          Function.update (fun i : Fin k => O i.succ) j C := fun C => funext fun i => by
        rcases eq_or_ne i j with rfl | hij
        · simp
        · simp [hij]
      have h0 : ∀ C : Jet E, Function.update O j.succ C 0 = O 0 := fun C =>
        Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
      simp only [h, h0]
      refine (ih (fun i => hO i.succ) (fun i => hOc i.succ) j).observableMul_right ?_ (hO 0) (hOc 0)
      have e : (fun t => jetProd (Function.update (fun i : Fin k => O i.succ) j (B t))) =
          fun t => jetProd fun i => if i = j then B t else O i.succ := funext fun t =>
        congrArg jetProd (funext fun i => by
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij])
      rw [e]
      refine isSmoothJetFamily_jetProd (A := fun i t => if i = j then B t else O i.succ) fun i => ?_
      by_cases hij : i = j
      · simpa [hij] using hB
      · simpa [hij] using isSmoothJetFamily_const (hO i.succ) (hOc i.succ)

end BVTheory
