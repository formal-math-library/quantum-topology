import Canon.Lemmas.Published5.SchwartzAction.Closure
import Mathlib.LinearAlgebra.DFinsupp

/-!
# ∗-representations by unbounded operators from a family of actions

Let a ∗-ring act on vector spaces `E i` with linear maps `R i` to one Hilbert space, so that the
operators of conjugate elements are adjoint to each other for the inner products of the images.
Then the ring acts on the span of the images.

## Main results

* `Published5.SchwartzAction.exists_of_family`: the action on the span.
-/

namespace Published5.SchwartzAction

variable {L V : Type*} [Ring L] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- An action on a vector space with a linear map to a Hilbert space descends to the image if the
operators of conjugate elements are adjoint to each other. -/
theorem exists_of_linearMap [StarRing L] {F : Type*} [AddCommGroup F] [Module ℂ F]
    (b : L →+* Module.End ℂ F) (T : F →ₗ[ℂ] V)
    (h : ∀ A x y, inner ℂ (T (b A x)) (T y) = inner ℂ (T x) (T (b (star A) y))) :
    ∃ a : L →+* Module.End ℂ (LinearMap.range T), IsStar a ∧
      ∀ A x, (a A ⟨T x, x, rfl⟩ : V) = T (b A x) := by
  have key (A : L) {x y : F} (hxy : T x = T y) : T (b A x) = T (b A y) := by
    rw [← sub_eq_zero, ← map_sub, ← map_sub, ← inner_self_eq_zero (𝕜 := ℂ), h, map_sub, hxy,
      sub_self, inner_zero_left]
  choose s hs using fun x : LinearMap.range T => x.2
  have hval (A : L) (x : F) : T (b A (s ⟨T x, x, rfl⟩)) = T (b A x) := key A (hs _)
  refine ⟨
    { toFun := fun A =>
        { toFun := fun x => ⟨T (b A (s x)), _, rfl⟩
          map_add' := fun x y => Subtype.ext ?_
          map_smul' := fun c x => Subtype.ext ?_ }
      map_one' := LinearMap.ext fun x => Subtype.ext ?_
      map_mul' := fun A B => LinearMap.ext fun x => Subtype.ext ?_
      map_zero' := LinearMap.ext fun x => Subtype.ext ?_
      map_add' := fun A B => LinearMap.ext fun x => Subtype.ext ?_ }, fun A x y => ?_, hval⟩
  · change T (b A (s (x + y))) = T (b A (s x)) + T (b A (s y))
    rw [← map_add, ← map_add]
    exact key A (by rw [hs, map_add, hs, hs, Submodule.coe_add])
  · change T (b A (s (c • x))) = c • T (b A (s x))
    rw [← map_smul, ← map_smul]
    exact key A (by rw [hs, map_smul, hs, Submodule.coe_smul])
  · change T (b 1 (s x)) = x
    rw [map_one, Module.End.one_apply, hs]
  · change T (b (A * B) (s x)) = T (b A (s ⟨T (b B (s x)), _⟩))
    rw [hval, map_mul, Module.End.mul_apply]
  · change T (b 0 (s x)) = 0
    rw [map_zero, LinearMap.zero_apply, map_zero]
  · change T (b (A + B) (s x)) = T (b A (s x)) + T (b B (s x))
    rw [map_add, LinearMap.add_apply, map_add]
  · change inner ℂ (T (b A (s x))) (y : V) = inner ℂ (x : V) (T (b (star A) (s y)))
    rw [← hs y, h, hs]

/-- **The action on the span of a family of images.**  Let a ∗-ring act on vector spaces `E i` with
linear maps `R i` to a Hilbert space, the operators of conjugate elements being adjoint to each
other.  Then it acts on the span of the images. -/
theorem exists_of_family [StarRing L] {I : Type*} {E : I → Type*} [∀ i, AddCommGroup (E i)]
    [∀ i, Module ℂ (E i)] (a : ∀ i, L →+* Module.End ℂ (E i)) (R : ∀ i, E i →ₗ[ℂ] V)
    (h : ∀ i j A (x : E i) (y : E j),
      inner ℂ (R i (a i A x)) (R j y) = inner ℂ (R i x) (R j (a j (star A) y))) :
    ∃ (D : Submodule ℂ V) (α : L →+* Module.End ℂ D), IsStar α ∧
      (∀ i x, ∃ hx : R i x ∈ D, ∀ A, (α A ⟨R i x, hx⟩ : V) = R i (a i A x)) ∧
        ∀ D' : Submodule ℂ V, (∀ i x, R i x ∈ D') → D ≤ D' := by
  classical
  let T : (Π₀ i, E i) →ₗ[ℂ] V := DFinsupp.lsum ℂ R
  let b : L →+* Module.End ℂ (Π₀ i, E i) :=
    { toFun := fun A => DFinsupp.mapRange.linearMap fun i => a i A
      map_one' := LinearMap.ext fun x => DFinsupp.ext fun i => by simp
      map_mul' := fun A B => LinearMap.ext fun x => DFinsupp.ext fun i => by simp
      map_zero' := LinearMap.ext fun x => DFinsupp.ext fun i => by simp
      map_add' := fun A B => LinearMap.ext fun x => DFinsupp.ext fun i => by simp }
  have hT (i : I) (x : E i) : T (DFinsupp.single i x) = R i x := by simp [T]
  have hb (A : L) (i : I) (x : E i) : b A (DFinsupp.single i x) = DFinsupp.single i (a i A x) := by
    simp [b]
  have hsum (A : L) (x y : Π₀ i, E i) :
      inner ℂ (T (b A x)) (T y) = inner ℂ (T x) (T (b (star A) y)) := by
    induction x using DFinsupp.induction with
    | h0 => simp
    | ha i x x' _ _ hx =>
      rw [map_add, map_add, map_add, inner_add_left, inner_add_left, hx]
      congr 1
      clear hx
      induction y using DFinsupp.induction with
      | h0 => simp
      | ha j y y' _ _ hy =>
        rw [map_add, map_add, map_add, inner_add_right, inner_add_right, hy, hb, hb, hT, hT, hT, hT,
          h]
  obtain ⟨α, hα, hα'⟩ := exists_of_linearMap b T hsum
  refine ⟨LinearMap.range T, α, hα, fun i x => ⟨⟨_, hT i x⟩, fun A => ?_⟩, fun D' hD' => ?_⟩
  · rw [show (⟨R i x, _, hT i x⟩ : LinearMap.range T) = ⟨T (DFinsupp.single i x), _, rfl⟩ from
      Subtype.ext (hT i x).symm, hα', hb, hT]
  · rintro _ ⟨x, rfl⟩
    induction x using DFinsupp.induction with
    | h0 => simp
    | ha i x y _ _ hy =>
      rw [map_add, hT]
      exact add_mem (hD' i x) hy

end Published5.SchwartzAction
