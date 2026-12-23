/-
The support of an operator is the smallest set of sites on which it acts.
-/
import Canon.Quantum.SiteOperator

/-!
# The smallest set of sites on which an operator acts

A site outside some set of sites on which an operator acts can be left out of every such set, since
the entries of the operator do not see its state.

## Main results

* `Quantum.support_subset_iff_exists_localOpOn`: the sets of sites on which an operator acts are
  those that contain its support.
-/

open Finset Function

namespace Quantum

variable {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*} [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)] {M : Matrix (∀ x, L x) (∀ x, L x) ℂ} {s : X}

/-- At a site outside the support the entries of an operator are those of the identity. -/
theorem apply_update_of_notMem_support (hs : s ∉ support (Matrix.toEuclideanCLM (𝕜 := ℂ) M))
    (x y : ∀ x, L x) :
    (M x y ≠ 0 → x s = y s) ∧ ∀ c, x s = y s → M (update x s c) (update y s c) = M x y := by
  simp only [support, Set.mem_ofPred_eq, not_forall] at hs
  obtain ⟨S, ⟨A, hA⟩, hs⟩ := hs
  obtain rfl := EquivLike.injective _ hA
  have h (c : L s) (x : ∀ x, L x) (i : S) : update x s c i = x i :=
    update_of_ne (ne_of_mem_of_not_mem i.2 hs) c x
  simp only [Matrix.of_apply, h]
  refine ⟨fun h0 => (ite_ne_right_iff.1 h0).1 s hs, fun c e =>
    if_congr (forall₂_congr fun i _ => ?_) rfl rfl⟩
  rcases eq_or_ne i s with rfl | hi
  · simp [e]
  · rw [update_of_ne hi, update_of_ne hi]

/-- **The support of an operator is the smallest set of sites on which it acts**: the operator has
the form `A ⊗ Id`, with an operator `A` on the tensor factors in `S`, if and only if `S` contains
the support. -/
theorem support_subset_iff_exists_localOpOn {S : Finset X}
    {O : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)} :
    support O ⊆ S ↔ ∃ A, O = localOpOn S A := by
  refine ⟨fun h => ?_, fun h x hx => hx S h⟩
  obtain ⟨M, rfl⟩ := EquivLike.surjective (Matrix.toEuclideanCLM (n := ∀ x, L x) (𝕜 := ℂ)) O
  have hM (x y : ∀ x, L x) (s : X) (hs : s ∉ S) :=
    apply_update_of_notMem_support (fun h' => hs (h h')) x y
  rcases isEmpty_or_nonempty (∀ x, L x) with he | ⟨⟨z⟩⟩
  · exact ⟨0, Subsingleton.elim _ _⟩
  have key (x y : ∀ x, L x) (hxy : ∀ i ∉ S, x i = y i) (T : Finset X) (hT : Disjoint T S) :
      M (T.piecewise z x) (T.piecewise z y) = M x y := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert s T hs ih =>
      rw [disjoint_insert_left] at hT
      rw [piecewise_insert, piecewise_insert, (hM _ _ s hT.1).2, ih hT.2]
      rw [piecewise_eq_of_notMem _ _ _ hs, piecewise_eq_of_notMem _ _ _ hs, hxy s hT.1]
  refine ⟨Matrix.of fun u v => M (fun x => if h : x ∈ S then u ⟨x, h⟩ else z x)
    fun x => if h : x ∈ S then v ⟨x, h⟩ else z x, congrArg _ ?_⟩
  ext x y
  simp only [Matrix.of_apply]
  split_ifs with hxy
  · rw [← key x y hxy Sᶜ disjoint_compl_left, piecewise_compl, piecewise_compl]
    rfl
  · by_contra h0
    exact hxy fun i hi => (hM x y i hi).1 h0

end Quantum
