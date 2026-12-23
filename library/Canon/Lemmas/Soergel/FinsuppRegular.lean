import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Abel

/-!
# The operators `y_q - A_q` on polynomials with coefficients in a module

Let `V` be a module over a commutative ring `k` and let `A_1, …, A_n` be commuting endomorphisms
of `V`.  On the module `V[y_1, …, y_n] = (Fin n →₀ ℕ) →₀ V` of polynomials with coefficients in
`V`, the operators `y_q - A_q` (`Soergel.shiftSub`) form a regular sequence in any order: if
`j ∉ J` and `(y_j - A_j) g` lies in the sum of the images of the `y_s - A_s`, `s ∈ J`, then so
does `g` (`Soergel.mem_iSup_range_shiftSub`).

The proof evaluates the variables `y_s`, `s ∈ J`, at the operators `A_s`, one variable at a time
(`Soergel.shiftEval`).  The composite of these evaluations kills the images of the `y_s - A_s`,
is the identity modulo their sum, and commutes with `y_j - A_j`, which is injective.
-/

noncomputable section

namespace Soergel

variable {k : Type} [CommRing k] {n : ℕ}

variable {V : Type} [AddCommGroup V] [Module k V]

/-- The operator `y_q - A_q` on the module `V[y_1, …, y_n]` of polynomials with coefficients in
a module `V`, for a family `A` of endomorphisms of `V`. -/
def shiftSub (A : Fin n → V →ₗ[k] V) (q : Fin n) :
    ((Fin n →₀ ℕ) →₀ V) →ₗ[k] ((Fin n →₀ ℕ) →₀ V) :=
  Finsupp.lmapDomain V k (fun α => α + Finsupp.single q 1) - Finsupp.mapRange.linearMap (A q)

/-- The operator `y_q - A_q` sends the monomial `w y^α` to `w y^α y_q - (A_q w) y^α`. -/
theorem shiftSub_single (A : Fin n → V →ₗ[k] V) (q : Fin n) (α : Fin n →₀ ℕ) (w : V) :
    shiftSub A q (Finsupp.single α w) =
      Finsupp.single (α + Finsupp.single q 1) w - Finsupp.single α (A q w) := by
  simp [shiftSub, Finsupp.mapDomain_single]

/-- Evaluation of the variable `y_s` at the operator `A_s`: the monomial `w y^α` is sent to
`(A_s ^ α_s w) y^β`, where `β` is `α` with the exponent of `y_s` erased. -/
def shiftEval (A : Fin n → V →ₗ[k] V) (s : Fin n) :
    ((Fin n →₀ ℕ) →₀ V) →ₗ[k] ((Fin n →₀ ℕ) →₀ V) :=
  Finsupp.lsum k fun α => Finsupp.lsingle (α.erase s) ∘ₗ (A s ^ α s)

/-- The evaluation of `y_s` at `A_s` on a monomial. -/
theorem shiftEval_single (A : Fin n → V →ₗ[k] V) (s : Fin n) (α : Fin n →₀ ℕ) (w : V) :
    shiftEval A s (Finsupp.single α w) = Finsupp.single (α.erase s) ((A s ^ α s) w) := by
  simp [shiftEval]

/-- Evaluating `y_s` at `A_s` kills the image of `y_s - A_s`. -/
theorem shiftEval_comp_shiftSub_self (A : Fin n → V →ₗ[k] V) (s : Fin n) :
    shiftEval A s ∘ₗ shiftSub A s = 0 := by
  refine Finsupp.lhom_ext fun α w => ?_
  simp only [LinearMap.comp_apply, shiftSub_single, map_sub, shiftEval_single,
    LinearMap.zero_apply, Finsupp.erase_add, Finsupp.erase_single, add_zero, Finsupp.add_apply,
    Finsupp.single_eq_same, pow_succ, Module.End.mul_apply, sub_self]

/-- Evaluating `y_s` at `A_s` commutes with `y_j - A_j` for `j ≠ s`, when `A_s` and `A_j`
commute. -/
theorem shiftEval_comp_shiftSub_of_ne (A : Fin n → V →ₗ[k] V) {s j : Fin n} (hjs : j ≠ s)
    (hA : A s ∘ₗ A j = A j ∘ₗ A s) :
    shiftEval A s ∘ₗ shiftSub A j = shiftSub A j ∘ₗ shiftEval A s := by
  have hc : Commute (A s) (A j) := hA
  refine Finsupp.lhom_ext fun α w => ?_
  have h : (A s ^ α s) (A j w) = A j ((A s ^ α s) w) :=
    LinearMap.congr_fun (hc.pow_left (α s)).eq w
  simp only [LinearMap.comp_apply, shiftSub_single, map_sub, shiftEval_single,
    Finsupp.erase_add, Finsupp.erase_single_ne hjs.symm, Finsupp.add_apply,
    Finsupp.single_eq_of_ne hjs.symm, add_zero, h]

/-- Modulo the image of `y_s - A_s`, a polynomial is equal to its evaluation at `y_s = A_s`. -/
theorem sub_shiftEval_mem_range_shiftSub (A : Fin n → V →ₗ[k] V) (s : Fin n)
    (g : (Fin n →₀ ℕ) →₀ V) :
    g - shiftEval A s g ∈ LinearMap.range (shiftSub A s) := by
  have key : ∀ (a : ℕ) (β : Fin n →₀ ℕ) (w : V),
      Finsupp.single (β + Finsupp.single s a) w - Finsupp.single β ((A s ^ a) w) ∈
        LinearMap.range (shiftSub A s) := by
    intro a
    induction a with
    | zero => intro β w; simp
    | succ a ih =>
      intro β w
      have h : Finsupp.single (β + Finsupp.single s (a + 1)) w -
            Finsupp.single β ((A s ^ (a + 1)) w) =
          shiftSub A s (Finsupp.single (β + Finsupp.single s a) w) +
            (Finsupp.single (β + Finsupp.single s a) (A s w) -
              Finsupp.single β ((A s ^ a) (A s w))) := by
        rw [shiftSub_single, add_assoc, ← Finsupp.single_add, pow_succ, Module.End.mul_apply]
        abel
      rw [h]
      exact Submodule.add_mem _ (LinearMap.mem_range_self _ _) (ih β (A s w))
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    have h : f + g - shiftEval A s (f + g) = (f - shiftEval A s f) + (g - shiftEval A s g) := by
      rw [map_add]; abel
    rw [h]
    exact Submodule.add_mem _ hf hg
  | single α w =>
    rw [shiftEval_single]
    have h := key (α s) (α.erase s) w
    rwa [Finsupp.erase_add_single] at h

/-- The operator `y_j - A_j` is injective: a non-zero polynomial has a monomial whose exponent of
`y_j` is largest, and the coefficient of this monomial times `y_j` in the image is not zero. -/
theorem shiftSub_injective (A : Fin n → V →ₗ[k] V) (j : Fin n) :
    Function.Injective (shiftSub A j) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro g hg
  by_contra hne
  obtain ⟨α, hα, hmax⟩ := Finset.exists_max_image g.support (fun β => β j)
    (Finsupp.support_nonempty_iff.mpr hne)
  have h0 : g (α + Finsupp.single j 1) = 0 := by
    by_contra h
    have := hmax _ (Finsupp.mem_support_iff.mpr h)
    simp at this
  have h1 : shiftSub A j g (α + Finsupp.single j 1) =
      g α - A j (g (α + Finsupp.single j 1)) := by
    have hinj : Function.Injective fun β : Fin n →₀ ℕ => β + Finsupp.single j 1 :=
      add_left_injective _
    simp only [shiftSub, LinearMap.sub_apply, Finsupp.lmapDomain_apply, Finsupp.sub_apply,
      Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply]
    rw [Finsupp.mapDomain_apply hinj g α]
  rw [hg, h0, map_zero, sub_zero] at h1
  exact Finsupp.mem_support_iff.mp hα (by simpa using h1.symm)

/-- For every finite set `J` of indices there is an endomorphism of `V[y_1, …, y_n]` that kills
the images of the `y_s - A_s`, `s ∈ J`, is the identity modulo the sum of these images, and
commutes with the `y_j - A_j`, `j ∉ J`: the evaluation of the variables `y_s`, `s ∈ J`, at the
commuting operators `A_s`. -/
theorem exists_comp_shiftSub_eq_zero (A : Fin n → V →ₗ[k] V)
    (hA : ∀ i j, A i ∘ₗ A j = A j ∘ₗ A i) (J : Finset (Fin n)) :
    ∃ T : ((Fin n →₀ ℕ) →₀ V) →ₗ[k] ((Fin n →₀ ℕ) →₀ V),
      (∀ s ∈ J, T ∘ₗ shiftSub A s = 0) ∧
      (∀ g, g - T g ∈ ⨆ s ∈ J, LinearMap.range (shiftSub A s)) ∧
      ∀ j ∉ J, T ∘ₗ shiftSub A j = shiftSub A j ∘ₗ T := by
  induction J using Finset.induction_on with
  | empty => exact ⟨LinearMap.id, by simp, by simp, by simp⟩
  | insert s J hs ih =>
    obtain ⟨T, h1, h2, h3⟩ := ih
    refine ⟨T ∘ₗ shiftEval A s, ?_, ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · rw [LinearMap.comp_assoc, shiftEval_comp_shiftSub_self, LinearMap.comp_zero]
      · have hts : t ≠ s := fun h => hs (h ▸ ht)
        rw [LinearMap.comp_assoc, shiftEval_comp_shiftSub_of_ne A hts (hA s t),
          ← LinearMap.comp_assoc, h1 t ht, LinearMap.zero_comp]
    · intro g
      have hg : g - (T ∘ₗ shiftEval A s) g =
          (g - shiftEval A s g) + (shiftEval A s g - T (shiftEval A s g)) := by
        rw [LinearMap.comp_apply]; abel
      rw [hg]
      refine Submodule.add_mem _ ?_ ?_
      · have hle : LinearMap.range (shiftSub A s) ≤
            ⨆ t ∈ insert s J, LinearMap.range (shiftSub A t) :=
          le_iSup₂_of_le s (Finset.mem_insert_self s J) le_rfl
        exact hle (sub_shiftEval_mem_range_shiftSub A s g)
      · have hle : (⨆ t ∈ J, LinearMap.range (shiftSub A t)) ≤
            ⨆ t ∈ insert s J, LinearMap.range (shiftSub A t) :=
          iSup₂_le fun t ht => le_iSup₂_of_le t (Finset.mem_insert_of_mem ht) le_rfl
        exact hle (h2 (shiftEval A s g))
    · intro j hj
      have hjs : j ≠ s := fun h => hj (h ▸ Finset.mem_insert_self s J)
      have hjJ : j ∉ J := fun h => hj (Finset.mem_insert_of_mem h)
      rw [LinearMap.comp_assoc, shiftEval_comp_shiftSub_of_ne A hjs (hA s j),
        ← LinearMap.comp_assoc, h3 j hjJ, LinearMap.comp_assoc]

/-- The operators `y_q - A_q`, for commuting endomorphisms `A_q` of `V`, form a regular sequence
on `V[y_1, …, y_n]` in any order: if `j ∉ J` and `(y_j - A_j) g` lies in the sum of the images
of the `y_s - A_s`, `s ∈ J`, then `g` lies in this sum. -/
theorem mem_iSup_range_shiftSub (A : Fin n → V →ₗ[k] V) (hA : ∀ i j, A i ∘ₗ A j = A j ∘ₗ A i)
    (J : Finset (Fin n)) (j : Fin n) (hj : j ∉ J) (g : (Fin n →₀ ℕ) →₀ V)
    (hg : shiftSub A j g ∈ ⨆ s ∈ J, LinearMap.range (shiftSub A s)) :
    g ∈ ⨆ s ∈ J, LinearMap.range (shiftSub A s) := by
  obtain ⟨T, h1, h2, h3⟩ := exists_comp_shiftSub_eq_zero A hA J
  have hker : (⨆ s ∈ J, LinearMap.range (shiftSub A s)) ≤ LinearMap.ker T :=
    iSup₂_le fun s hs => LinearMap.range_le_ker_iff.mpr (h1 s hs)
  have h4 : shiftSub A j (T g) = 0 := by
    have h := LinearMap.congr_fun (h3 j hj) g
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
    rw [← h]
    exact hker hg
  have h5 : T g = 0 := shiftSub_injective A j (by rw [h4, map_zero])
  have h6 := h2 g
  rwa [h5, sub_zero] at h6

end Soergel
