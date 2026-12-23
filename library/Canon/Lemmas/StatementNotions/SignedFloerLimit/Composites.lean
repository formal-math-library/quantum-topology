/-
Composites of isomorphisms between modules.
-/
import Canon.Lemmas.StatementNotions.SignedFloerLimit.Correspond

/-!
# Composites of moves

The isomorphisms that belong to single moves have composites.  These are in every groupoid that
contains the moves, and they form a groupoid when each move can be made backwards.  So two elements
of the limit that are the same and count correspond under a composite of moves.

## Main definitions

* `StatementNotions.SignedFloerLimit.IsComposite r`: the composites of isomorphisms in `r`.
* `StatementNotions.SignedFloerLimit.IsMoveComposite`: those of moves over the integers.

## Main results

* `StatementNotions.SignedFloerLimit.IsComposite.mem`: groupoids contain the composites.
* `StatementNotions.SignedFloerLimit.isGroupoid_isComposite`: the groupoid of composites.
* `StatementNotions.SignedFloerLimit.IsMoveComposite.of_eq`: elements up to sign.
-/

open HeegaardFloer FloerAnalysis
open scoped Polynomial

namespace StatementNotions.SignedFloerLimit

variable {R ι : Type*} [Semiring R] {A : ι → Type*} [∀ i, AddCommMonoid (A i)]
  [∀ i, Module R (A i)] {r q : ∀ i j, (A i ≃ₗ[R] A j) → Prop} {K : Set ι}
  {P : ι → Prop} {i j k : ι}

/-- The *composites* of isomorphisms in `r` that begin at the index `i`. -/
inductive IsComposite (r : ∀ i j, (A i ≃ₗ[R] A j) → Prop) (i : ι) :
    ∀ j, (A i ≃ₗ[R] A j) → Prop
  /-- No isomorphism. -/
  | refl : IsComposite r i i (.refl R _)
  /-- One isomorphism more. -/
  | tail {j k : ι} {F : A i ≃ₗ[R] A j} {G : A j ≃ₗ[R] A k} (h : IsComposite r i j F)
      (hG : r j k G) : IsComposite r i k (F.trans G)

/-- One isomorphism is a composite. -/
theorem IsComposite.single {F : A i ≃ₗ[R] A j} (h : r i j F) : IsComposite r i j F :=
  IsComposite.refl.tail h

/-- Groupoids that contain the isomorphisms contain the composites. -/
theorem IsComposite.mem {F : A i ≃ₗ[R] A j} (h : IsComposite r i j F) (hq : IsGroupoid q)
    (hr : ∀ {i j F}, r i j F → q i j F) : q i j F := by
  induction h with
  | refl => exact hq.refl i
  | tail _ hG ih => exact hq.trans ih (hr hG)

/-- Composites of composites. -/
theorem IsComposite.trans {F : A i ≃ₗ[R] A j} {G : A j ≃ₗ[R] A k} (h : IsComposite r i j F)
    (h' : IsComposite r j k G) : IsComposite r i k (F.trans G) := by
  induction h' with
  | refl => exact h
  | tail _ hG ih => exact ih.tail hG

/-- When the isomorphisms can be reversed, their composites form a groupoid. -/
theorem isGroupoid_isComposite (hr : ∀ {i j F}, r i j F → r j i F.symm) :
    IsGroupoid (IsComposite r) where
  refl _ := .refl
  symm h := by
    induction h with
    | refl => exact .refl
    | tail _ hG ih => exact (IsComposite.refl.tail (hr hG)).trans ih
  trans := .trans

/-- Composites keep what the isomorphisms keep. -/
theorem IsComposite.imp {F : A i ≃ₗ[R] A j} (h : IsComposite r i j F)
    (hr : ∀ {i j F}, r i j F → P i → P j) (hi : P i) : P j := by
  induction h with
  | refl => exact hi
  | tail _ hG ih => exact hr hG ih

/-- What holds on `K` and is kept by the isomorphisms holds at all indices that they reach. -/
theorem of_mem_reached (hK : ∀ i ∈ K, P i) (hr : ∀ {i j F}, r i j F → P i → P j)
    (h : i ∈ reached r K) : P i := by
  obtain ⟨k, hk, h⟩ := h
  induction h with
  | refl => exact hK k hk
  | tail _ h ih => exact hr h.choose_spec ih

section Moves

variable {X : BasedThreeManifold} {s : X.SpinClass} {n n' : FloerVertex X .hat s}
  {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}

/-- The *composites of moves* over the integers, from the group of `n` with the system `o` to that
of `n'` with the system `o'`. -/
abbrev IsMoveComposite (n n' : FloerVertex X .hat s) (o : n.diagram.Orientations)
    (o' : n'.diagram.Orientations) (e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o') : Prop :=
  IsComposite (A := fun p : (n : FloerVertex X .hat s) × n.diagram.Orientations =>
    integralGroup p.1 p.2) (fun p q => IsSignedStepMap p.1 q.1 p.2 q.2) ⟨n, o⟩ ⟨n', o'⟩ e

/-- Moves can be made backwards. -/
theorem IsMoveComposite.symm {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (h : IsMoveComposite n n' o o' e) : IsMoveComposite n' n o' o e.symm :=
  (isGroupoid_isComposite fun h => .symm _ h).symm h

/-- Moves keep the canonical class. -/
theorem IsMoveComposite.isInCanonicalClass {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (h : IsMoveComposite n n' o o' e) (ho : IsInCanonicalClass n o) : IsInCanonicalClass n' o' :=
  IsComposite.imp (P := fun i : (n : FloerVertex X .hat s) × n.diagram.Orientations =>
    IsInCanonicalClass i.1 i.2) h (fun hF => (isInCanonicalClass_iff hF).1) ho

/-- **Composites of moves** keep the elements up to sign. -/
theorem IsMoveComposite.of_eq {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (h : IsMoveComposite n n' o o' e) (x : integralGroup n o) : of n' o' (e x) = of n o x := by
  have hq : IsGroupoid (R := ℤ[X]) (A := fun p : (n : FloerVertex X .hat s) ×
      n.diagram.Orientations => integralGroup p.1 p.2) fun i j F =>
        ∀ x, of j.1 j.2 (F x) = of i.1 i.2 x :=
    { refl := fun _ _ => rfl
      symm := fun {_ _ F} h x => (h (F.symm x)).symm.trans (congrArg _ (F.apply_symm_apply x))
      trans := fun {_ _ _ F _} h h' x => (h' (F x)).trans (h x) }
  exact IsComposite.mem h hq (fun h _ => of_apply h) x

end Moves

end StatementNotions.SignedFloerLimit
