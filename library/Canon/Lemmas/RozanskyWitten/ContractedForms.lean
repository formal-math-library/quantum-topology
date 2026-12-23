/-
Forms of type `(0, q)` obtained by contracting tensor valued one-forms.
-/
import Canon.Lemmas.RozanskyWitten.Representatives
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Contracted products of tensor valued one-forms

* `RozanskyWitten.contractForm r π e s φ`: the alternatized contraction of the one-forms `φ i`.
* `RozanskyWitten.contractInsert r π e s p t φ`: the same with the tensor `t` in slot `p` and
  one-forms in the others.
* The forms are of type `(0, q)`; with symmetric conjugate derivatives in every slot the first is
  killed by `∂̄`, and `∂̄` of the second puts `∂̄t` in slot `p`.
-/

open scoped ContDiff Topology Manifold
open Manifold Set
open Complex (I)

set_option maxSynthPendingDepth 3

noncomputable section

namespace RozanskyWitten

section Alternatization

variable {α A : Type*} [AddCommGroup A] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The signed sum over the orders of the arguments kills a function symmetric in two of them. -/
theorem sum_sign_eq_zero_of_swap (g : (ι → α) → A) (v : ι → α) {i j : ι} (hij : i ≠ j)
    (h : ∀ w, g (w ∘ Equiv.swap i j) = g w) :
    ∑ p : Equiv.Perm ι, Equiv.Perm.sign p • g (v ∘ p) = 0 := by
  refine Finset.sum_involution (fun p _ => p * Equiv.swap i j) ?_ ?_ (fun p _ => Finset.mem_univ _)
    fun p _ => ?_
  · intro p _
    have e : g (v ∘ (p * Equiv.swap i j)) = g (v ∘ p) := h (v ∘ p)
    rw [e, map_mul, Equiv.Perm.sign_swap hij]
    simp [Units.smul_def]
  · intro p _ _ hp
    exact hij (by simpa using congrArg (fun q : Equiv.Perm ι => q j) (mul_left_cancel
      (show p * Equiv.swap i j = p * 1 by rw [hp, mul_one])))
  · simp [mul_assoc]

/-- Functions differing by one symmetric in two arguments have the same signed sum. -/
theorem sum_sign_congr_of_swap (g g' : (ι → α) → A) (v : ι → α) {i j : ι} (hij : i ≠ j)
    (h : ∀ w, g (w ∘ Equiv.swap i j) - g' (w ∘ Equiv.swap i j) = g w - g' w) :
    ∑ p : Equiv.Perm ι, Equiv.Perm.sign p • g (v ∘ p) =
      ∑ p : Equiv.Perm ι, Equiv.Perm.sign p • g' (v ∘ p) := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  simpa only [smul_sub] using sum_sign_eq_zero_of_swap (fun w => g w - g' w) v hij h

end Alternatization

section Components

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V]
  [NormedSpace ℂ V] {z : E}

/-- `∂̄` of the value at a fixed vector of a family of real linear maps. -/
theorem dbarAt_apply_const {f : E → E →L[ℝ] V} (hf : DifferentiableAt ℝ f z) (u w : E) :
    dbarAt f z u w = dbarAt (fun y => f y w) z u :=
  (dbarAt_clm (evalAt w) hf u).symm

/-- `∂̄` is taken componentwise. -/
theorem dbarAt_pi_apply {κ : Type*} [Fintype κ] {W : κ → Type*} [∀ i, NormedAddCommGroup (W i)]
    [∀ i, NormedSpace ℂ (W i)] {f : E → (i : κ) → W i} (hf : DifferentiableAt ℝ f z) (u : E)
    (i : κ) : dbarAt f z u i = dbarAt (fun y => f y i) z u :=
  (dbarAt_clm (ContinuousLinearMap.proj (R := ℂ) (φ := W) i) hf u).symm

end Components

variable {m q : ℕ}

theorem isAntilinearForm_alternatization
    {M : ContinuousMultilinearMap ℝ (fun _ : Fin q => Coord m) ℂ}
    (hM : ∀ (v : Fin q → Coord m) (j : Fin q), M (Function.update v j (I • v j)) = -(I • M v)) :
    IsAntilinearForm (ContinuousMultilinearMap.alternatization M) := by
  intro v j
  rw [ContinuousMultilinearMap.alternatization_apply_apply,
    ContinuousMultilinearMap.alternatization_apply_apply, Finset.smul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have e : Function.update v j (I • v j) ∘ p =
      Function.update (v ∘ p) (p.symm j) (I • (v ∘ p) (p.symm j)) := by
    funext i
    rcases eq_or_ne i (p.symm j) with rfl | hi
    · simp
    · rw [Function.update_of_ne hi]
      have : p i ≠ j := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
      simp [Function.update_of_ne this]
  rw [e, hM, smul_comm I, smul_neg]

/-- A map into continuous multilinear maps on coordinate space is smooth when its values are. -/
theorem contDiffOn_multilinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {n : WithTop ℕ∞} {F : E → ContinuousMultilinearMap ℝ (fun _ : Fin q => Coord m) ℂ}
    (h : ∀ v : Fin q → Coord m, ContDiffOn ℝ n (fun y => F y v) s) : ContDiffOn ℝ n F s := by
  let b := Module.finBasis ℝ (Coord m)
  let val : ContinuousMultilinearMap ℝ (fun _ : Fin q => Coord m) ℂ →L[ℝ]
      ((Fin q → Fin (Module.finrank ℝ (Coord m))) → ℂ) :=
    ContinuousLinearMap.pi fun l =>
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin q => Coord m) ℂ fun i => b (l i)
  have hinj : Function.Injective val := fun M N hMN =>
    ContinuousMultilinearMap.toMultilinearMap_injective
      (Module.Basis.ext_multilinear (fun _ => b) fun l => congrFun hMN l)
  obtain ⟨L, hL⟩ := val.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
  refine ((LinearMap.toContinuousLinearMap L).contDiff.comp_contDiffOn
    (contDiffOn_pi.2 fun l => h _ : ContDiffOn ℝ n (fun y => val (F y)) s)).congr fun y _ => ?_
  exact (DFunLike.congr_fun hL (F y)).symm

/-- A map into alternating maps on coordinate space is smooth when its values are. -/
theorem contDiffOn_alternating {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {n : WithTop ℕ∞} {F : E → Coord m [⋀^Fin q]→L[ℝ] ℂ}
    (h : ∀ v : Fin q → Coord m, ContDiffOn ℝ n (fun y => F y v) s) : ContDiffOn ℝ n F s := by
  let b := Module.finBasis ℝ (Coord m)
  let val : (Coord m [⋀^Fin q]→L[ℝ] ℂ) →L[ℝ]
      ((Fin q → Fin (Module.finrank ℝ (Coord m))) → ℂ) :=
    ContinuousLinearMap.pi fun l =>
      ContinuousAlternatingMap.apply ℝ (Coord m) ℂ fun i => b (l i)
  have hinj : Function.Injective val := fun M N hMN =>
    ContinuousAlternatingMap.toContinuousMultilinearMap_injective
      (ContinuousMultilinearMap.toMultilinearMap_injective
        (Module.Basis.ext_multilinear (fun _ => b) fun l => congrFun hMN l))
  obtain ⟨L, hL⟩ := val.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
  refine ((LinearMap.toContinuousLinearMap L).contDiff.comp_contDiffOn
    (contDiffOn_pi.2 fun l => h _ : ContDiffOn ℝ n (fun y => val (F y)) s)).congr fun y _ => ?_
  exact (DFunLike.congr_fun hL (F y)).symm

section Contract

/-- The tuple of tensors with `t` in slot `p` and `ψ` in the others. -/
def insertTensor {r : Fin (q + 1) → ℕ} (p : Fin (q + 1)) (t : CovariantTensor (Coord m) (r p))
    (ψ : (j : Fin q) → CovariantTensor (Coord m) (r (p.succAbove j))) :
    (i : Fin (q + 1)) → CovariantTensor (Coord m) (r i) :=
  Fin.insertNth (α := fun i => CovariantTensor (Coord m) (r i)) p t ψ

@[simp]
theorem insertTensor_same {r : Fin (q + 1) → ℕ} (p : Fin (q + 1))
    (t : CovariantTensor (Coord m) (r p))
    (ψ : (j : Fin q) → CovariantTensor (Coord m) (r (p.succAbove j))) :
    insertTensor p t ψ p = t := by simp [insertTensor]

@[simp]
theorem insertTensor_succAbove {r : Fin (q + 1) → ℕ} (p : Fin (q + 1))
    (t : CovariantTensor (Coord m) (r p))
    (ψ : (j : Fin q) → CovariantTensor (Coord m) (r (p.succAbove j))) (j : Fin q) :
    insertTensor p t ψ (p.succAbove j) = ψ j := by simp [insertTensor]

variable {H J : Type*} [Fintype H] [DecidableEq H] [Fintype J]

/-- The contraction of one-forms as a multilinear map on vectors. -/
def contractMultilinear (r : Fin q → ℕ) (π : Fin m → Fin m → ℂ) (e : J × Fin 2 → H)
    (s : (i : Fin q) → Fin (r i) → H)
    (φ : (i : Fin q) → Coord m →L[ℝ] CovariantTensor (Coord m) (r i)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin q => Coord m) ℂ :=
  ((contraction r (Matrix.of π) e s).restrictScalars ℝ).compContinuousLinearMap φ

/-- The alternatized contraction of one-forms. -/
def contractForm (r : Fin q → ℕ) (π : Fin m → Fin m → ℂ) (e : J × Fin 2 → H)
    (s : (i : Fin q) → Fin (r i) → H)
    (φ : (i : Fin q) → Coord m →L[ℝ] CovariantTensor (Coord m) (r i)) :
    Coord m [⋀^Fin q]→L[ℝ] ℂ :=
  ContinuousMultilinearMap.alternatization (contractMultilinear r π e s φ)

/-- The contraction of a tensor in slot `p` and one-forms in the others. -/
def insertMultilinear (r : Fin (q + 1) → ℕ) (π : Fin m → Fin m → ℂ) (e : J × Fin 2 → H)
    (s : (i : Fin (q + 1)) → Fin (r i) → H) (p : Fin (q + 1))
    (t : CovariantTensor (Coord m) (r p))
    (φ : (j : Fin q) → Coord m →L[ℝ] CovariantTensor (Coord m) (r (p.succAbove j))) :
    ContinuousMultilinearMap ℝ (fun _ : Fin q => Coord m) ℂ :=
  (((contraction r (Matrix.of π) e s).curryMid p t).restrictScalars ℝ).compContinuousLinearMap φ

/-- The alternatized contraction of a tensor in slot `p` and one-forms in the others. -/
def contractInsert (r : Fin (q + 1) → ℕ) (π : Fin m → Fin m → ℂ) (e : J × Fin 2 → H)
    (s : (i : Fin (q + 1)) → Fin (r i) → H) (p : Fin (q + 1))
    (t : CovariantTensor (Coord m) (r p))
    (φ : (j : Fin q) → Coord m →L[ℝ] CovariantTensor (Coord m) (r (p.succAbove j))) :
    Coord m [⋀^Fin q]→L[ℝ] ℂ :=
  ContinuousMultilinearMap.alternatization (insertMultilinear r π e s p t φ)

variable {r : Fin q → ℕ} {r' : Fin (q + 1) → ℕ} {π : Fin m → Fin m → ℂ} {e : J × Fin 2 → H}
  {s : (i : Fin q) → Fin (r i) → H} {s' : (i : Fin (q + 1)) → Fin (r' i) → H}
  {p : Fin (q + 1)}

theorem contractForm_apply (φ : (i : Fin q) → Coord m →L[ℝ] CovariantTensor (Coord m) (r i))
    (v : Fin q → Coord m) :
    contractForm r π e s φ v = ∑ σ : Equiv.Perm (Fin q), Equiv.Perm.sign σ •
      contraction r (Matrix.of π) e s fun i => φ i (v (σ i)) := by
  rw [contractForm, ContinuousMultilinearMap.alternatization_apply_apply]
  rfl

theorem contractInsert_apply (t : CovariantTensor (Coord m) (r' p))
    (φ : (j : Fin q) → Coord m →L[ℝ] CovariantTensor (Coord m) (r' (p.succAbove j)))
    (v : Fin q → Coord m) :
    contractInsert r' π e s' p t φ v = ∑ σ : Equiv.Perm (Fin q), Equiv.Perm.sign σ •
      contraction r' (Matrix.of π) e s' (insertTensor p t fun j => φ j (v (σ j))) := by
  rw [contractInsert, ContinuousMultilinearMap.alternatization_apply_apply]
  rfl

theorem isAntilinearForm_contractForm
    {φ : (i : Fin q) → Coord m →L[ℝ] CovariantTensor (Coord m) (r i)}
    (hφ : ∀ i u, φ i (I • u) = -(I • φ i u)) :
    IsAntilinearForm (contractForm r π e s φ) := by
  refine isAntilinearForm_alternatization fun v j => ?_
  show contraction r (Matrix.of π) e s (fun i => φ i (Function.update v j (I • v j) i)) =
    -(I • contraction r (Matrix.of π) e s fun i => φ i (v i))
  have : (fun i => φ i (Function.update v j (I • v j) i)) =
      Function.update (fun i => φ i (v i)) j ((-I) • φ j (v j)) := by
    funext i
    rcases eq_or_ne i j with rfl | hi
    · simp [hφ]
    · simp [hi]
  rw [this, ContinuousMultilinearMap.map_update_smul, Function.update_eq_self, neg_smul]

theorem isAntilinearForm_contractInsert {t : CovariantTensor (Coord m) (r' p)}
    {φ : (j : Fin q) → Coord m →L[ℝ] CovariantTensor (Coord m) (r' (p.succAbove j))}
    (hφ : ∀ j u, φ j (I • u) = -(I • φ j u)) :
    IsAntilinearForm (contractInsert r' π e s' p t φ) := by
  refine isAntilinearForm_alternatization fun v j => ?_
  show contraction r' (Matrix.of π) e s'
      (insertTensor p t fun i => φ i (Function.update v j (I • v j) i)) =
    -(I • contraction r' (Matrix.of π) e s' (insertTensor p t fun i => φ i (v i)))
  have : (insertTensor p t fun i => φ i (Function.update v j (I • v j) i)) =
      Function.update (insertTensor p t fun i => φ i (v i)) (p.succAbove j) ((-I) • φ j (v j)) := by
    funext i
    rcases Fin.eq_self_or_eq_succAbove p i with rfl | ⟨i, rfl⟩
    · rw [insertTensor_same, Function.update_of_ne (Fin.succAbove_ne _ j).symm,
        insertTensor_same]
    · rw [insertTensor_succAbove]
      rcases eq_or_ne i j with rfl | hi
      · simp [hφ]
      · rw [Function.update_of_ne (fun h => hi (Fin.succAbove_right_injective h)),
          insertTensor_succAbove, Function.update_of_ne hi]
  rw [this, ContinuousMultilinearMap.map_update_smul, neg_smul]
  congr 3
  refine Function.update_eq_iff.2 ⟨?_, fun _ _ => rfl⟩
  simp

end Contract

section Calculus

variable {H J : Type*} [Fintype H] [DecidableEq H] [Fintype J]
  {r : Fin q → ℕ} {r' : Fin (q + 1) → ℕ} {e : J × Fin 2 → H}
  {s : (i : Fin q) → Fin (r i) → H} {s' : (i : Fin (q + 1)) → Fin (r' i) → H}
  {p : Fin (q + 1)} {π : Coord m → Fin m → Fin m → ℂ} {U : Set (Coord m)}

theorem contDiffOn_contraction {t : Coord m → (i : Fin q) → CovariantTensor (Coord m) (r i)}
    (hπ : ContDiffOn ℝ ∞ π U) (ht : ∀ i, ContDiffOn ℝ ∞ (fun y => t y i) U) :
    ContDiffOn ℝ ∞ (fun y => contraction r (Matrix.of (π y)) e s (t y)) U := by
  simp only [contraction_apply, Matrix.of_apply]
  refine ContDiffOn.sum fun l _ =>
    ((contDiffOn_prod fun j _ => ?_).mul (contDiffOn_prod fun i _ => ?_))
  · exact (contDiff_apply_apply ℝ ℂ (l (e (j, 0))) (l (e (j, 1)))).comp_contDiffOn hπ
  · exact ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin (r i) => Coord m) ℂ
      fun a => EuclideanSpace.single (l (s i a)) (1 : ℂ)).restrictScalars
        ℝ).contDiff.comp_contDiffOn
        (ht i)

variable {φ : (i : Fin q) → Coord m → Coord m →L[ℝ] CovariantTensor (Coord m) (r i)}
  {φ' : (j : Fin q) → Coord m → Coord m →L[ℝ] CovariantTensor (Coord m) (r' (p.succAbove j))}
  {t : Coord m → CovariantTensor (Coord m) (r' p)}

theorem contDiffOn_contractMultilinear (hπ : ContDiffOn ℝ ∞ π U)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) U) :
    ContDiffOn ℝ ∞ (fun y => contractMultilinear r (π y) e s fun i => φ i y) U :=
  contDiffOn_multilinear fun _ => contDiffOn_contraction hπ
    fun i => (hφ i).clm_apply contDiffOn_const

theorem contDiffOn_contractForm (hπ : ContDiffOn ℝ ∞ π U) (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) U) :
    ContDiffOn ℝ ∞ (fun y => contractForm r (π y) e s fun i => φ i y) U :=
  contDiffOn_alternating fun v => by
    simp only [contractForm_apply, Units.smul_def]
    exact ContDiffOn.sum fun σ _ =>
      (contDiffOn_contraction hπ fun i => (hφ i).clm_apply contDiffOn_const).const_smul
        ((Equiv.Perm.sign σ : ℤˣ) : ℤ)

theorem contDiffOn_insertTuple (ht : ContDiffOn ℝ ∞ t U) (hφ : ∀ j, ContDiffOn ℝ ∞ (φ' j) U)
    (v : Fin q → Coord m) (i : Fin (q + 1)) :
    ContDiffOn ℝ ∞ (fun y => insertTensor p (t y) (fun j => φ' j y (v j)) i) U := by
  rcases Fin.eq_self_or_eq_succAbove p i with rfl | ⟨j, rfl⟩
  · simpa using ht
  · simpa using (hφ j).clm_apply contDiffOn_const

theorem contDiffOn_insertMultilinear (hπ : ContDiffOn ℝ ∞ π U) (ht : ContDiffOn ℝ ∞ t U)
    (hφ : ∀ j, ContDiffOn ℝ ∞ (φ' j) U) :
    ContDiffOn ℝ ∞ (fun y => insertMultilinear r' (π y) e s' p (t y) fun j => φ' j y) U :=
  contDiffOn_multilinear fun v => contDiffOn_contraction hπ (contDiffOn_insertTuple ht hφ v)

theorem contDiffOn_contractInsert (hπ : ContDiffOn ℝ ∞ π U) (ht : ContDiffOn ℝ ∞ t U)
    (hφ : ∀ j, ContDiffOn ℝ ∞ (φ' j) U) :
    ContDiffOn ℝ ∞ (fun y => contractInsert r' (π y) e s' p (t y) fun j => φ' j y) U :=
  contDiffOn_alternating fun v => by
    simp only [contractInsert_apply, Units.smul_def]
    exact ContDiffOn.sum fun σ _ =>
      (contDiffOn_contraction hπ (contDiffOn_insertTuple ht hφ fun j => v (σ j))).const_smul
        ((Equiv.Perm.sign σ : ℤˣ) : ℤ)

theorem dbarAt_multilinear_apply
    {M : Coord m → ContinuousMultilinearMap ℝ (fun _ : Fin q => Coord m) ℂ}
    {z : Coord m} (hM : DifferentiableAt ℝ M z) (u : Coord m) (w : Fin q → Coord m) :
    dbarAt M z u w = dbarAt (fun y => M y w) z u := by
  have h := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin q => Coord m) ℂ w).hasFDerivAt.comp z
    hM.hasFDerivAt).fderiv
  simp only [dbarAt_apply, smul_apply, add_apply]
  rw [show (fun y => M y w) =
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin q => Coord m) ℂ w) ∘ M from rfl, h]
  rfl

variable {z : Coord m}

/-- `∂̄` of a contraction of one-forms. -/
theorem antilinearPart_extDeriv_contractForm (hU : IsOpen U) (hz : z ∈ U)
    (hπr : ContDiffOn ℝ ∞ π U) (hπ : DifferentiableAt ℂ π z) (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) U)
    (hlin : ∀ i, ∀ y ∈ U, ∀ u, φ i y (I • u) = -(I • φ i y u)) (v : Fin (q + 1) → Coord m) :
    antilinearPart (_root_.extDeriv (fun y => contractForm r (π y) e s fun i => φ i y) z) v =
      ∑ i, ∑ σ : Equiv.Perm (Fin (q + 1)), Equiv.Perm.sign σ •
        contraction r (Matrix.of (π z)) e s (Function.update (fun l => φ l z (v (σ l.succ))) i
          (dbarAt (φ i) z (v (σ 0)) (v (σ i.succ)))) := by
  have hn := hU.mem_nhds hz
  have hM := ((contDiffOn_contractMultilinear (e := e) (s := s) hπr hφ).contDiffAt
    hn).differentiableAt (by simp)
  rw [antilinearPart_extDeriv_alternatization
    (F := fun y => contractForm r (π y) e s fun i => φ i y)
    (M := fun y => contractMultilinear r (π y) e s fun i => φ i y)
    (Filter.Eventually.of_forall fun _ => rfl)
    (Filter.eventually_of_mem hn fun y hy => isAntilinearForm_contractForm fun i => hlin i y hy)
    (((contDiffOn_contractForm hπr hφ).contDiffAt hn).differentiableAt (by simp)) hM,
    ContinuousMultilinearMap.alternatization_apply_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.smul_sum]
  congr 1
  rw [ContinuousLinearMap.uncurryLeft_apply]
  refine (dbarAt_multilinear_apply hM _ _).trans ?_
  have hd : ∀ i, DifferentiableAt ℝ (φ i) z := fun i =>
    ((hφ i).contDiffAt hn).differentiableAt (by simp)
  have ht : DifferentiableAt ℝ (fun y => fun l => φ l y (v (σ l.succ))) z :=
    differentiableAt_pi.2 fun l => (hd l).clm_apply (differentiableAt_const _)
  refine (dbarAt_contraction r e s hπ ht (v (σ 0))).trans (Finset.sum_congr rfl fun i _ => ?_)
  congr 2
  rw [dbarAt_pi_apply ht, dbarAt_apply_const (hd i)]

/-- A contraction of one-forms with symmetric conjugate derivatives is killed by `∂̄`. -/
theorem antilinearPart_extDeriv_contractForm_eq_zero (hU : IsOpen U) (hz : z ∈ U)
    (hπr : ContDiffOn ℝ ∞ π U) (hπ : DifferentiableAt ℂ π z) (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) U)
    (hlin : ∀ i, ∀ y ∈ U, ∀ u, φ i y (I • u) = -(I • φ i y u))
    (hsymm : ∀ i u w, dbarAt (φ i) z u w = dbarAt (φ i) z w u) :
    antilinearPart (_root_.extDeriv (fun y => contractForm r (π y) e s fun i => φ i y) z) = 0 := by
  ext v
  rw [antilinearPart_extDeriv_contractForm hU hz hπr hπ hφ hlin]
  refine Finset.sum_eq_zero fun i _ => ?_
  refine sum_sign_eq_zero_of_swap (fun w => contraction r (Matrix.of (π z)) e s
    (Function.update (fun l => φ l z (w l.succ)) i (dbarAt (φ i) z (w 0) (w i.succ)))) v
    (Fin.succ_ne_zero i).symm fun w => ?_
  congr 1
  funext l
  rcases eq_or_ne l i with rfl | hl
  · simp [hsymm l]
  · simp [hl, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero l)
      (fun h => hl (Fin.succ_injective _ h))]

/-- `∂̄` of a contraction with a tensor in slot `p` puts `∂̄` of that tensor in the slot. -/
theorem antilinearPart_extDeriv_contractInsert (hU : IsOpen U) (hz : z ∈ U)
    (hπr : ContDiffOn ℝ ∞ π U) (hπ : DifferentiableAt ℂ π z) (ht : ContDiffOn ℝ ∞ t U)
    (hφ : ∀ j, ContDiffOn ℝ ∞ (φ' j) U)
    (hlin : ∀ j, ∀ y ∈ U, ∀ u, φ' j y (I • u) = -(I • φ' j y u))
    (hsymm : ∀ j u w, dbarAt (φ' j) z u w = dbarAt (φ' j) z w u)
    (Φ : (i : Fin (q + 1)) → Coord m →L[ℝ] CovariantTensor (Coord m) (r' i))
    (hp : Φ p = dbarAt t z) (hj : ∀ j, Φ (p.succAbove j) = φ' j z) :
    antilinearPart (_root_.extDeriv (fun y => contractInsert r' (π y) e s' p (t y)
        fun j => φ' j y) z) = (-1 : ℤ) ^ (p : ℕ) • contractForm r' (π z) e s' Φ := by
  ext v
  have hn := hU.mem_nhds hz
  have hM := ((contDiffOn_insertMultilinear (e := e) (s' := s') hπr ht hφ).contDiffAt
    hn).differentiableAt (by simp)
  rw [antilinearPart_extDeriv_alternatization
    (F := fun y => contractInsert r' (π y) e s' p (t y) fun j => φ' j y)
    (M := fun y => insertMultilinear r' (π y) e s' p (t y) fun j => φ' j y)
    (Filter.Eventually.of_forall fun _ => rfl)
    (Filter.eventually_of_mem hn fun y hy => isAntilinearForm_contractInsert fun j => hlin j y hy)
    (((contDiffOn_contractInsert hπr ht hφ).contDiffAt hn).differentiableAt (by simp)) hM,
    ContinuousMultilinearMap.alternatization_apply_apply, ContinuousAlternatingMap.smul_apply,
    contractForm_apply]
  let τ : (w : Fin (q + 1) → Coord m) → Fin (q + 1) →
      (i : Fin (q + 1)) → CovariantTensor (Coord m) (r' i) := fun w i =>
    Function.update (insertTensor p (t z) fun j => φ' j z (w j.succ)) i
      (insertTensor p (dbarAt t z (w 0))
        (fun j => dbarAt (φ' j) z (w 0) (w j.succ)) i)
  have hterm : ∀ w : Fin (q + 1) → Coord m,
      (dbarAt (fun y => insertMultilinear r' (π y) e s' p (t y) fun j => φ' j y) z).uncurryLeft w =
        ∑ i, contraction r' (Matrix.of (π z)) e s' (τ w i) := fun w => by
    rw [ContinuousLinearMap.uncurryLeft_apply]
    refine (dbarAt_multilinear_apply hM _ _).trans ?_
    have hdt : DifferentiableAt ℝ t z := (ht.contDiffAt hn).differentiableAt (by simp)
    have hd : ∀ j, DifferentiableAt ℝ (φ' j) z := fun j =>
      ((hφ j).contDiffAt hn).differentiableAt (by simp)
    have hins : DifferentiableAt ℝ (fun y => insertTensor p (t y) fun j => φ' j y (w j.succ)) z :=
      differentiableAt_pi.2 fun i => ((contDiffOn_insertTuple ht hφ (fun j => w j.succ)
        i).contDiffAt hn).differentiableAt (by simp)
    refine (dbarAt_contraction r' e s' hπ hins (w 0)).trans (Finset.sum_congr rfl fun i _ => ?_)
    congr 2
    rw [dbarAt_pi_apply hins]
    rcases Fin.eq_self_or_eq_succAbove p i with rfl | ⟨j, rfl⟩
    · simp only [insertTensor_same]
    · simp only [insertTensor_succAbove]
      rw [dbarAt_apply_const (hd j)]
  simp only [hterm, Finset.smul_sum (r := Equiv.Perm.sign _)]
  rw [Finset.sum_comm, Finset.sum_eq_single p]
  · rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight (consPerm p 1).symm) _ _ fun σ => ?_
    have e' : τ (v ∘ σ) p = fun i => Φ i (v ((σ * (consPerm p 1).symm) i)) := by
      funext i
      rcases Fin.eq_self_or_eq_succAbove p i with rfl | ⟨j, rfl⟩
      · have h0 : (consPerm i 1).symm i = 0 := by
          rw [Equiv.symm_apply_eq, consPerm_zero]
        simp [τ, hp, h0]
      · have hs : (consPerm p 1).symm (p.succAbove j) = j.succ := by
          rw [Equiv.symm_apply_eq, consPerm_succ]; simp
        simp [τ, hj, hs, Fin.succAbove_ne]
    rw [e', Equiv.coe_mulRight]
    simp only [map_mul, Equiv.Perm.sign_symm, sign_consPerm, map_one, mul_one, Units.smul_def,
      smul_smul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    congr 1
    rw [mul_comm _ ((-1 : ℤ) ^ (p : ℕ)), ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
      one_mul]
  · intro i _ hi
    obtain ⟨j, rfl⟩ := (Fin.eq_self_or_eq_succAbove p i).resolve_left hi
    refine sum_sign_eq_zero_of_swap (fun w => contraction r' (Matrix.of (π z)) e s'
      (τ w (p.succAbove j))) v (Fin.succ_ne_zero j).symm fun w => ?_
    congr 1
    funext l
    rcases Fin.eq_self_or_eq_succAbove p l with rfl | ⟨l, rfl⟩
    · simp [τ, (Fin.succAbove_ne _ j).symm]
    · rcases eq_or_ne l j with rfl | hl
      · simp [τ, hsymm l]
      · simp [τ, hl, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero l)
          (fun h => hl (Fin.succ_injective _ h))]
  · simp

end Calculus

end RozanskyWitten

end
