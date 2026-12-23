import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.Tower
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Homogeneous
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.TowerGrading

/-!
# The tower of the tensor product algebras is graded

The elements of degree `n` are those whose component at every content has degree `n`.

## Main definitions

* `Canon.Stendhal.Components.grading`: the grading of the tower.
-/

noncomputable section

namespace Canon.Stendhal.Components

universe u v

open scoped Classical
open TensorProductAlgebra (degreePiece)

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  {ℓ : ℕ} (lam : Fin ℓ → I → ℕ)

/-- The elements of one degree in every component. -/
def degree (n : ℤ) : Submodule k (Components P lam) :=
  Submodule.pi Set.univ fun ν => degreePiece P lam ν n

variable {P lam}

lemma mem_degree {n : ℤ} {b : Components P lam} :
    b ∈ degree P lam n ↔ ∀ ν, b ν ∈ degreePiece P lam ν n := by
  simp [degree, Submodule.mem_pi]

/-- A component alone is a sum of homogeneous elements. -/
lemma single_mem_iSup_degree (ν : I →₀ ℕ) (a : TensorProductAlgebra P lam ν) :
    (Pi.single ν a : Components P lam) ∈ ⨆ n, degree P lam n := by
  have ha : a ∈ ⨆ n, degreePiece P lam ν n :=
    (isInternal_quotient_degreePiece P lam ν).submodule_iSup_eq_top ▸ Submodule.mem_top
  induction ha using Submodule.iSup_induction' with
  | mem n a ha =>
    refine Submodule.mem_iSup_of_mem n (mem_degree.2 fun μ => ?_)
    rcases eq_or_ne μ ν with rfl | h
    · rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h]; exact zero_mem _
  | zero => rw [Pi.single_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [Pi.single_add]; exact add_mem ha hb

/-- An element with one component that is not zero is a sum of homogeneous elements. -/
lemma mem_iSup_degree {b : Components P lam} (ν : I →₀ ℕ) (h : ∀ μ, μ ≠ ν → b μ = 0) :
    b ∈ ⨆ n, degree P lam n := by
  have hb : b = Pi.single ν (b ν) := funext fun μ => by
    rcases eq_or_ne μ ν with rfl | hμ
    · rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hμ, h μ hμ]
  rw [hb]
  exact single_mem_iSup_degree ν _

/-- The degree decompositions in different components do not interfere. -/
lemma iSupIndep_degree : iSupIndep (degree P lam) :=
  iSupIndep_def.2 fun n => Submodule.disjoint_def.2 fun _ hb hb' => funext fun ν =>
    Submodule.disjoint_def.1 ((isInternal_quotient_degreePiece P lam ν).submodule_iSupIndep n) _
      (mem_degree.1 hb ν)
      ((iSup₂_le fun m hm _ ha => Submodule.mem_iSup_of_mem m
        (Submodule.mem_iSup_of_mem hm (mem_degree.1 ha ν)) :
        (⨆ (m) (_ : m ≠ n), degree P lam m) ≤
          (⨆ (m) (_ : m ≠ n), degreePiece P lam ν m).comap (LinearMap.proj ν)) hb')

lemma one_mem_degree : (1 : Components P lam) ∈ degree P lam 0 :=
  mem_degree.2 fun _ => SetLike.GradedOne.one_mem

lemma mul_mem_degree {m n : ℤ} {a b : Components P lam} (ha : a ∈ degree P lam m)
    (hb : b ∈ degree P lam n) : a * b ∈ degree P lam (m + n) :=
  mem_degree.2 fun ν => SetLike.GradedMul.mul_mem (mem_degree.1 ha ν) (mem_degree.1 hb ν)

/-- Adding a strand keeps degrees. -/
lemma shift_mem_degree (i : I) {n : ℤ} {b : Components P lam} (hb : b ∈ degree P lam n) :
    shift P lam i b ∈ degree P lam n := by
  refine mem_degree.2 fun μ => ?_
  rcases Nat.eq_zero_or_pos (μ i) with h | h
  · rw [shift_apply_eq_zero h]; exact zero_mem _
  · rw [← sub_single_add h, shift_apply_add]
    exact TensorProductAlgebra.addStrand_mem_degreePiece _ P lam i (mem_degree.1 hb _)

/-- The dot of colour `i` has degree `(i, i)`. -/
lemma dot_mem_degree (i : I) : dot P lam i ∈ degree P lam (D.dot i i) := by
  refine mem_degree.2 fun ν => ?_
  rw [dot, tail, Pi.mul_apply, predIdem, Finset.mul_sum]
  refine sum_mem fun w _ => ?_
  split_ifs with hw
  · obtain ⟨l, hl⟩ := hw
    rw [lastDot_apply w (a := l.length) (by simp [hl])]
    exact ⟨_, Submodule.subset_span (by
      convert HasDegree.x (P := P) (lam := lam) l.length w using 1
      simp [dotDegree, hl]),
      map_mul (TensorProductAlgebra.ofStendhal P lam ν) _ _⟩
  · rw [mul_zero]; exact zero_mem _

/-- The crossing of colours `i` and `j` has degree `-(i, j)`. -/
lemma cross_mem_degree (i j : I) : cross P lam i j ∈ degree P lam (-D.dot i j) := by
  refine mem_degree.2 fun ν => ?_
  rw [cross, tail, Pi.mul_apply, predIdem, Finset.mul_sum]
  refine sum_mem fun w _ => ?_
  split_ifs with hw
  · obtain ⟨l, hl⟩ := hw
    rw [lastCross_apply w (a := l.length) (by simp [hl])]
    exact ⟨_, Submodule.subset_span (by
      convert HasDegree.tau (P := P) (lam := lam) l.length w using 1
      simp [crossingDegree, hl]),
      map_mul (TensorProductAlgebra.ofStendhal P lam ν) _ _⟩
  · rw [mul_zero]; exact zero_mem _

variable {X : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- A block and a strand added to it live in one component. -/
lemma shift_block_mul_apply (R : RootDatum D X) (Λ : X) (i : I) (y : I →₀ ℤ)
    (b : Components P lam) {μ : I →₀ ℕ}
    (h : ∀ ν, contentBlock ν = y → μ ≠ ν + Finsupp.single i 1) :
    (shift P lam i ((tower P lam R Λ).block y) * b) μ = 0 := by
  rw [Pi.mul_apply]
  rcases Nat.eq_zero_or_pos (μ i) with hμ | hμ
  · rw [shift_apply_eq_zero hμ, zero_mul]
  · have h' := h (μ - Finsupp.single i 1)
    rw [← sub_single_add hμ, shift_apply_add]
    show TensorProductAlgebra.addStrand _ P lam i (if _ = y then 1 else 0) * _ = 0
    rw [if_neg fun e => h' e (sub_single_add hμ).symm, map_zero, zero_mul]

variable (P lam)

/-- The grading of the tower. -/
def grading (R : RootDatum D X) (Λ : X) : (tower P lam R Λ).Grading where
  piece := degree P lam
  mul_mem := mul_mem_degree
  iSupIndep_piece := iSupIndep_degree
  one_mem := one_mem_degree
  shift_mem i := shift_mem_degree i
  block_mem y := mem_degree.2 fun ν => by
    show (if contentBlock ν = y then (1 : TensorProductAlgebra P lam ν) else 0) ∈ _
    split_ifs
    exacts [SetLike.GradedOne.one_mem, zero_mem _]
  dot_mem := dot_mem_degree
  cross_mem := cross_mem_degree
  block_mul_mem y b := by
    by_cases hy : ∃ ν, contentBlock ν = y
    · obtain ⟨ν, rfl⟩ := hy
      refine mem_iSup_degree ν fun μ hμ => ?_
      show (if contentBlock μ = contentBlock ν then (1 : TensorProductAlgebra P lam μ) else 0) *
        b μ = 0
      rw [if_neg (contentBlock_injective.ne hμ), zero_mul]
    · refine mem_iSup_degree 0 fun μ _ => ?_
      show (if contentBlock μ = y then (1 : TensorProductAlgebra P lam μ) else 0) * b μ = 0
      rw [if_neg fun e => hy ⟨μ, e⟩, zero_mul]
  shift_block_mul_mem i y b := by
    by_cases hy : ∃ ν, contentBlock ν = y
    · obtain ⟨ν, rfl⟩ := hy
      exact mem_iSup_degree (ν + Finsupp.single i 1) fun μ hμ =>
        shift_block_mul_apply R Λ i _ b fun ν' e => by rwa [contentBlock_injective e]
    · exact mem_iSup_degree 0 fun μ _ =>
        shift_block_mul_apply R Λ i _ b fun ν' e => absurd ⟨ν', e⟩ hy
  fg_shift_block i y := by
    by_cases hy : ∃ ν, contentBlock ν = y
    · obtain ⟨ν, rfl⟩ := hy
      set μ := ν + Finsupp.single i 1
      set S := LinearMap.range ((LinearMap.proj μ : Components P lam →ₗ[k] _) ∘ₗ
        LinearMap.mulLeft k (shift P lam i ((tower P lam R Λ).block (contentBlock ν))))
      have hrange : LinearMap.range (LinearMap.mulLeft k
          ((tower P lam R Λ).shift i ((tower P lam R Λ).block (contentBlock ν)))) =
          S.map (LinearMap.single k (fun ν => TensorProductAlgebra P lam ν) μ) := by
        rw [← LinearMap.range_comp]
        congr 1
        refine LinearMap.ext fun b => funext fun μ' => ?_
        rcases eq_or_ne μ' μ with rfl | hne
        · simp
          rfl
        · simp only [LinearMap.comp_apply, LinearMap.single_apply, Pi.single_eq_of_ne hne]
          exact shift_block_mul_apply R Λ i _ b fun ν' e => by rwa [contentBlock_injective e]
      rw [hrange]
      exact (IsNoetherian.noetherian S).map _
    · rw [show LinearMap.mulLeft k ((tower P lam R Λ).shift i ((tower P lam R Λ).block y)) = 0 from
        LinearMap.ext fun b => funext fun μ =>
          shift_block_mul_apply R Λ i y b fun ν' e => absurd ⟨ν', e⟩ hy, LinearMap.range_zero]
      exact Submodule.fg_bot

end Canon.Stendhal.Components

end
