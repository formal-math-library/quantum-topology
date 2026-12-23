import Canon.Other.Proofs.DiagramAlgebra.KLR.Grading
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Maps out of a KLR algebra that respect degrees

An algebra map is graded as soon as it is so on idempotents, and on dots and crossings of each
sequence.
-/

noncomputable section

namespace Canon.KLR

open AddMonoidAlgebra (single)

variable {I k : Type*} [CommRing k] {D : CartanDatum I} {P : KLRParameters D k} {ν : I →₀ ℕ}
  {B : Type*} [Ring B] [Algebra k B]

/-- An algebra map that sends the generators of each degree into the piece of that degree sends
every homogeneous element there. -/
lemma apply_mem_of_mem_degreePiece (Φ : KLRAlgebra P ν →ₐ[k] B) (G : ℤ → Submodule k B)
    [SetLike.GradedMonoid G] (he : ∀ s, Φ (e P s) ∈ G 0)
    (hx : ∀ a s, Φ (x P ν a * e P s) ∈ G (dotDegree D s.1 a))
    (ht : ∀ a s, Φ (tau P ν a * e P s) ∈ G (crossingDegree D s.1 a))
    {n : ℤ} {r : KLRAlgebra P ν} (hr : r ∈ degreePiece P ν n) : Φ r ∈ G n := by
  classical
  let M : Submonoid (AddMonoidAlgebra (KLRAlgebra P ν) ℤ) :=
    { carrier := {f | ∃ n r, f = single n r ∧ Φ r ∈ G n}
      one_mem' := ⟨0, 1, AddMonoidAlgebra.one_def, by
        rw [map_one]; exact SetLike.GradedOne.one_mem⟩
      mul_mem' := by
        rintro _ _ ⟨n, r, rfl, hr⟩ ⟨n', r', rfl, hr'⟩
        exact ⟨n + n', r * r', AddMonoidAlgebra.single_mul_single _ _ _ _, by
          rw [map_mul]; exact SetLike.GradedMul.mul_mem hr hr'⟩ }
  let A : Subalgebra k (AddMonoidAlgebra (KLRAlgebra P ν) ℤ) :=
    Algebra.adjoin k (M : Set (AddMonoidAlgebra (KLRAlgebra P ν) ℤ))
  have hgen : ∀ m r, Φ r ∈ G m → single m r ∈ A := fun m r h =>
    Algebra.subset_adjoin ⟨m, r, rfl, h⟩
  have hA : ∀ r, degreeMap P ν r ∈ A := fun r => by
    induction r using KLR.induction with
    | algebraMap c => rw [AlgHom.commutes]; exact A.algebraMap_mem c
    | e s => rw [e, degreeMap, lift_mk]; exact hgen _ _ (he s)
    | x a =>
      rw [x, degreeMap, lift_mk, degreeGen, weighted]
      exact sum_mem fun s _ => hgen _ _ (hx a s)
    | tau a =>
      rw [tau, degreeMap, lift_mk, degreeGen, weighted]
      exact sum_mem fun s _ => hgen _ _ (ht a s)
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
  have hcoeff : ∀ f ∈ A, ∀ m, Φ (f.coeff m) ∈ G m := fun f hf => by
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨n', r', rfl, hr'⟩ := hg
      intro m
      by_cases h : n' = m
      · subst h; simpa using hr'
      · simp [Ne.symm h]
    | zero => simp
    | add a b _ _ h h' => intro m; simpa using add_mem (h m) (h' m)
    | smul c a _ h => intro m; simpa using Submodule.smul_mem _ c (h m)
  have := hcoeff _ (hA r) n
  rw [(mem_degreePiece P ν).1 hr] at this
  simpa using this

end Canon.KLR
