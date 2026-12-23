import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WeightedCohomology
import Mathlib.LinearAlgebra.DirectSum.TensorProduct

/-!
# The parts of one weight in single degrees

The part of one weight of the cohomology of a quotient stack consists of the parts of this weight in
single degrees.

## Main definitions

* `WebsterWilliamson.QuotientStack.weightComponent`: the component in one degree.
* `WebsterWilliamson.QuotientStack.weightPiece`: the part of one weight in one degree.

## Main results

* `WebsterWilliamson.QuotientStack.mem_weightGrading_iff`: the grading.
-/

open CategoryTheory Abelian StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson
open scoped DirectSum TensorProduct

noncomputable section

universe w

theorem WebsterWilliamson.baseChange_apply_apply {R K M M' L L' : Type*} [CommRing R] [CommRing K]
    [Algebra R K] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup L]
    [Module R L] [AddCommGroup L'] [Module R L'] {f : M →ₗ[R] M'} {g : L →ₗ[R] L'} {t : M →ₗ[R] L}
    {t' : M' →ₗ[R] L'} (h : ∀ x, g (t x) = t' (f x)) (y : K ⊗[R] M) :
    g.baseChange K (t.baseChange K y) = t'.baseChange K (f.baseChange K y) := by
  induction y with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x => exact congrArg (a ⊗ₜ[R] ·) (h x)

section Degrees

variable {R : Type*} [CommRing R] {E E' : ℕ → Type*} [∀ n, AddCommGroup (E n)]
  [∀ n, Module R (E n)] [∀ n, AddCommGroup (E' n)] [∀ n, Module R (E' n)] {K : Type*} [CommRing K]
  [Algebra R K] {g : ℕ → ℤ} {p : ℤ}

namespace DirectSum

theorem baseChange_component (x : K ⊗[R] ⨁ n, E n) (n : ℕ) :
    (component R ℕ E n).baseChange K x = TensorProduct.directSumRight R K K E x n := by
  induction x with
  | zero => rw [map_zero, map_zero]; rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]; rfl
  | tmul a x => exact (TensorProduct.directSumRight_tmul ..).symm

theorem eq_zero_of_component {x : K ⊗[R] ⨁ n, E n}
    (h : ∀ n, (component R ℕ E n).baseChange K x = 0) : x = 0 :=
  (TensorProduct.directSumRight R K K E).map_eq_zero_iff.1
    (DFinsupp.ext fun n ↦ (baseChange_component x n).symm.trans (h n))

theorem component_baseChange_lof (n : ℕ) (x : K ⊗[R] E n) :
    (component R ℕ E n).baseChange K ((lof R ℕ E n).baseChange K x) = x := by
  induction x with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a x => exact congrArg (a ⊗ₜ[R] ·) (lof_apply R n x)

theorem component_baseChange_lof_of_ne {n m : ℕ} (h : m ≠ n) (x : K ⊗[R] E n) :
    (component R ℕ E m).baseChange K ((lof R ℕ E n).baseChange K x) = 0 := by
  induction x with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | tmul a x =>
    exact (congrArg (a ⊗ₜ[R] ·) (of_eq_of_ne _ _ _ h)).trans (TensorProduct.tmul_zero _ _)

theorem component_baseChange_lmap (f : ∀ n, E n →ₗ[R] E' n) (n : ℕ) (x : K ⊗[R] ⨁ n, E n) :
    (component R ℕ E' n).baseChange K ((lmap f).baseChange K x) =
      (f n).baseChange K ((component R ℕ E n).baseChange K x) :=
  WebsterWilliamson.baseChange_apply_apply (f := component R ℕ E n) (g := component R ℕ E' n)
    (fun x ↦ lmap_apply _ x n) x

theorem baseChange_lof_apply (f : ∀ n, Module.End R (E n)) (n : ℕ) (x : K ⊗[R] E n) :
    (lof R ℕ E n).baseChange K ((f n).baseChange K x) =
      (lmap f).baseChange K ((lof R ℕ E n).baseChange K x) :=
  WebsterWilliamson.baseChange_apply_apply (f := lof R ℕ E n) (g := lof R ℕ E n)
    (fun x ↦ (lmap_lof _ n x).symm) x

theorem baseChange_lof_mem {n : ℕ} (g : ℕ → ℤ) (h : g n = p) (x : K ⊗[R] E n) :
    (lof R ℕ E n).baseChange K x ∈ (degreePart R E g p).baseChange K := by
  induction x with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | tmul a x => exact Submodule.tmul_mem_baseChange_of_mem a fun m hm ↦
      of_eq_of_ne _ _ _ fun h' ↦ hm (h' ▸ h)

theorem mem_baseChange_degreePart_iff {x : K ⊗[R] ⨁ n, E n} :
    x ∈ (degreePart R E g p).baseChange K ↔
      ∀ n, g n ≠ p → (component R ℕ E n).baseChange K x = 0 := by
  classical
  refine ⟨fun hx n hn ↦ ?_, fun h ↦ ?_⟩
  · have := WebsterWilliamson.baseChange_apply_mem (p := degreePart R E g p)
      (f := component R ℕ E n) (q := ⊥) (fun y hy ↦ hy n hn) hx
    rwa [Submodule.baseChange_bot, Submodule.mem_bot] at this
  · let e := TensorProduct.directSumRight R K K E
    have he (n) (y : K ⊗[R] E n) : e.symm (of _ n y) = (lof R ℕ E n).baseChange K y := by
      induction y with
      | zero => rw [map_zero, map_zero, map_zero]
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
      | tmul a x => exact TensorProduct.directSumRight_symm_lof_tmul R K a n x
    rw [← e.symm_apply_apply x, ← sum_support_of (e x), map_sum]
    refine sum_mem fun n hn ↦ he n _ ▸ baseChange_lof_mem g (not_imp_comm.1 (h n) ?_) _
    rw [baseChange_component]
    exact DFinsupp.mem_support_iff.1 hn

theorem exists_baseChange_lof_eq {x : K ⊗[R] ⨁ n, E n} (hg : Function.Injective g)
    (hx : x ∈ (degreePart R E g p).baseChange K) :
    (∃ n, g n = p ∧ ∃ y, (lof R ℕ E n).baseChange K y = x) ∨ x = 0 := by
  rw [mem_baseChange_degreePart_iff] at hx
  by_cases h : ∃ n, g n = p
  · obtain ⟨n, rfl⟩ := h
    refine .inl ⟨n, rfl, (component R ℕ E n).baseChange K x,
      sub_eq_zero.1 (eq_zero_of_component fun m ↦ ?_)⟩
    rw [map_sub]
    obtain rfl | hm := eq_or_ne m n
    · rw [component_baseChange_lof, sub_self]
    · rw [component_baseChange_lof_of_ne hm, hx m (hg.ne hm), sub_zero]
  · exact .inr (eq_zero_of_component fun n ↦ hx n fun h' ↦ h ⟨n, h'⟩)

end DirectSum

end Degrees

theorem WebsterWilliamson.eigenvaluePart_eq {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {φ : Module.End K V} {A : Set K} {α : K} (hα : α ∈ A)
    (h : ∀ β ∈ A, β ≠ α → φ.maxGenEigenspace β = ⊥) :
    eigenvaluePart φ A = φ.maxGenEigenspace α := by
  refine le_antisymm (iSup₂_le fun β hβ ↦ ?_) (le_iSup₂_of_le α hα le_rfl)
  obtain rfl | hβ' := eq_or_ne β α
  · rfl
  · exact h β hβ hβ' ▸ bot_le

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {U : QuotientStack k} {b : ℤ} {ε : ℕ} (hε : ε ≤ 1) {K : Type}
  [Field K] [CharZero K] [Algebra ℤ_[ℓ] K] {v : ℤ}

variable (K) in
/-- The component of the part of weight `v` in one degree. -/
def weightComponent (U : QuotientStack k) (n : ℕ) :
    (c.weightTheory b hε K v).H U →ₗ[K] K ⊗[ℤ_[ℓ]] Piece F ℓ U b ε n :=
  (DirectSum.component ℤ_[ℓ] ℕ (Piece F ℓ U b ε) n).baseChange K ∘ₗ
    Submodule.subtype (eigenvaluePart _ _)

variable (F ℓ b ε K v) in
/-- The part of weight `v` in one degree. -/
def weightPiece (U : QuotientStack k) (n : ℕ) : Submodule K (K ⊗[ℤ_[ℓ]] Piece F ℓ U b ε n) :=
  eigenvaluePart (frobeniusPiece.baseChange K) {α | IsWeilNumber (Nat.card k) v α}

theorem eq_zero_of_weightComponent {y : (c.weightTheory b hε K v).H U}
    (hy : ∀ n, weightComponent c hε K U n y = 0) : y = 0 :=
  Subtype.ext (DirectSum.eq_zero_of_component hy)

theorem weightComponent_mem (y : (c.weightTheory b hε K v).H U) (n : ℕ) :
    weightComponent c hε K U n y ∈ weightPiece F ℓ b ε K v U n :=
  apply_mem_eigenvaluePart (φ := (DirectSum.lmap fun _ ↦ frobeniusPiece).baseChange K)
    (f := (DirectSum.component ℤ_[ℓ] ℕ (Piece F ℓ U b ε) n).baseChange K)
    (DirectSum.component_baseChange_lmap _ n) y.2

theorem exists_weightComponent_eq {n : ℕ} {z : K ⊗[ℤ_[ℓ]] Piece F ℓ U b ε n}
    (hz : z ∈ weightPiece F ℓ b ε K v U n) :
    ∃ y : (c.weightTheory b hε K v).H U, weightComponent c hε K U n y = z ∧
      ∀ m ≠ n, weightComponent c hε K U m y = 0 :=
  ⟨⟨_, apply_mem_eigenvaluePart (ψ := (DirectSum.lmap fun _ ↦ frobeniusPiece).baseChange K)
    (f := (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ U b ε) n).baseChange K)
    (DirectSum.baseChange_lof_apply _ n) hz⟩,
    DirectSum.component_baseChange_lof n z,
    fun _ hm ↦ DirectSum.component_baseChange_lof_of_ne hm z⟩

theorem mem_weightGrading_iff {a p : ℤ} {y : (c.weightTheory b hε K v).H U} :
    y ∈ (c.weightGrading b hε K v a).piece U p ↔
      ∀ n : ℕ, 2 * n + a ≠ p → weightComponent c hε K U n y = 0 :=
  DirectSum.mem_baseChange_degreePart_iff

theorem weightComponent_pull {S : QuotientStack k} {φ : Map U S} (hφ : φ.IsSmooth) (n : ℕ)
    (y : (c.weightTheory b hε K v).H S) :
    weightComponent c hε K U n ((c.weightTheory b hε K v).pull hφ y) =
      (pullPiece F ℓ hφ b ε n).baseChange K (weightComponent c hε K S n y) :=
  DirectSum.component_baseChange_lmap (pullPiece F ℓ hφ b ε) n y.1

omit [IsAlgClosed F] in
theorem mulSum_apply_succ (χ : Character U) (n : ℕ) (x : ⨁ n, Piece F ℓ U b ε n) :
    c.mulSum χ x (n + 1) = c.mulPiece χ n (x n) := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, hx, hy, map_add]
  | of m x =>
    refine (congrArg (· (n + 1)) (c.mulSum_lof χ m x)).trans ?_
    obtain rfl | hm := eq_or_ne m n
    · exact (DirectSum.lof_apply ..).trans (congrArg _ (DirectSum.lof_apply ℤ_[ℓ] m x).symm)
    · exact (DirectSum.of_eq_of_ne _ _ _ (by lia)).trans ((congrArg (c.mulPiece χ n)
        (DirectSum.of_eq_of_ne _ _ _ hm.symm)).trans (map_zero _)).symm

omit [IsAlgClosed F] in
theorem mulSum_apply_zero (χ : Character U) (x : ⨁ n, Piece F ℓ U b ε n) :
    c.mulSum χ x 0 = 0 := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, hx, hy, add_zero]
  | of m x =>
    exact (congrArg (· 0) (c.mulSum_lof χ m x)).trans (DirectSum.of_eq_of_ne _ _ _ (by lia))

theorem weightComponent_mul_succ (χ : Character U) (n : ℕ) (y : (c.weightTheory b hε K v).H U) :
    weightComponent c hε K U (n + 1) ((c.weightTheory b hε K v).mul χ y) =
      (c.mulPiece χ n).baseChange K (weightComponent c hε K U n y) := by
  refine baseChange_apply_apply (f := DirectSum.component ℤ_[ℓ] ℕ (Piece F ℓ U b ε) n)
    (g := DirectSum.component ℤ_[ℓ] ℕ (Piece F ℓ U b ε) (n + 1)) (mulSum_apply_succ c χ n) y.1

theorem weightComponent_mul_zero (χ : Character U) (y : (c.weightTheory b hε K v).H U) :
    weightComponent c hε K U 0 ((c.weightTheory b hε K v).mul χ y) = 0 := by
  have h₁ : DirectSum.component ℤ_[ℓ] ℕ (Piece F ℓ U b ε) 0 ∘ₗ c.mulSum χ = 0 :=
    LinearMap.ext (mulSum_apply_zero c χ)
  have h₂ := congr(($h₁).baseChange K y.1)
  rwa [LinearMap.baseChange_comp, LinearMap.baseChange_zero] at h₂

end WebsterWilliamson.QuotientStack
