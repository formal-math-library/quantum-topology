/-
The braid automorphism of a word in the index set of a quantum group.
-/
import Canon.Lemmas.QuantumGroup.PBW.Theorem

/-!
# The braid automorphism of a word

For a Cartan datum of finite type and `q` not a root of unity, the composite
`T_w = T_(i_1) ∘ ⋯ ∘ T_(i_N)` of Lusztig's braid automorphisms `Uq.braid` along a word
`w = [i_1, …, i_N]`.  It permutes the `K_μ` and the homogeneous parts by the Weyl group element
`C.wordProd w`, and the root vectors of a word are its values on the generators:
`E_r = T_(w.take r) (E_(i_r))`.
-/

namespace QuantumGroup

namespace Uq

open Finsupp

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} (k : Type v) [Field k]
  (q : kˣ)

/-- The braid automorphism `T_w = T_(i_1) ∘ ⋯ ∘ T_(i_N)` of a word `w = [i_1, …, i_N]`: the
composite of Lusztig's braid automorphisms, in which the automorphism of the last letter acts
first. -/
noncomputable def braidWord (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    List I → (Uq k q (RootDatum.rootLattice C) ≃ₐ[k] Uq k q (RootDatum.rootLattice C))
  | [] => AlgEquiv.refl
  | i :: w => (braidWord hC hq w).trans (braid k q hC hq i)

variable {k q}

/-- The braid automorphism of the empty word is the identity. -/
@[simp] theorem braidWord_nil (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (x : Uq k q (RootDatum.rootLattice C)) : braidWord k q hC hq [] x = x := rfl

/-- The braid automorphism of `i :: w` is `T_i ∘ T_w`. -/
@[simp] theorem braidWord_cons (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (w : List I) (x : Uq k q (RootDatum.rootLattice C)) :
    braidWord k q hC hq (i :: w) x = braid k q hC hq i (braidWord k q hC hq w x) := rfl

/-- The braid automorphism of a concatenation is the composite. -/
theorem braidWord_append (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (u w : List I) (x : Uq k q (RootDatum.rootLattice C)) :
    braidWord k q hC hq (u ++ w) x = braidWord k q hC hq u (braidWord k q hC hq w x) := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [List.cons_append, braidWord_cons, braidWord_cons, ih]

/-- The braid automorphism of a word as an iterated application of the `T_i`. -/
theorem braidWord_eq_foldr (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (w : List I) (x : Uq k q (RootDatum.rootLattice C)) :
    braidWord k q hC hq w x = w.foldr (fun i y => (braid k q hC hq i : _ →ₐ[k] _) y) x := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [braidWord_cons, ih, List.foldr_cons]; rfl

/-- `T_w` permutes the `K_μ` by the Weyl group element of `w`. -/
theorem braidWord_K (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (w : List I)
    (μ : I →₀ ℤ) :
    braidWord k q hC hq w (K k q (RootDatum.rootLattice C) μ) =
      K k q (RootDatum.rootLattice C) (C.wordProd w μ) := by
  induction w with
  | nil => rw [braidWord_nil, CartanDatum.wordProd_nil]; rfl
  | cons i w ih =>
    rw [braidWord_cons, ih, braid_K, CartanDatum.wordProd_cons]; rfl

/-- `T_w` permutes the homogeneous parts by the Weyl group element of `w`. -/
theorem braidWord_mem_gradedPart (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (w : List I) {μ : I →₀ ℤ} {x : Uq k q (RootDatum.rootLattice C)}
    (hx : x ∈ gradedPart k q (RootDatum.rootLattice C) μ) :
    braidWord k q hC hq w x ∈ gradedPart k q (RootDatum.rootLattice C) (C.wordProd w μ) := by
  induction w with
  | nil => rw [braidWord_nil, CartanDatum.wordProd_nil]; exact hx
  | cons i w ih =>
    rw [braidWord_cons, CartanDatum.wordProd_cons]
    exact (isBraidOp_braid hC hq i).map_gradedPart _ _ ih

/-- The root vector `E_r` of a word `w` is the value of the braid automorphism of the letters
before the position `r` on the generator `E` of the letter at `r`. -/
theorem rootVectorE_eq_braidWord (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (w : List I) (r : Fin w.length) :
    rootVectorE q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
        (fun j => K k q (RootDatum.rootLattice C) (single j 1))
        (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) w r =
      braidWord k q hC hq (w.take r) (E k q (RootDatum.rootLattice C) (w.get r)) := by
  rw [rootVectorE_eq_foldr hq (fun i => (braid k q hC hq i : _ →ₐ[k] _))
    (fun i j => braid_E hC hq i j) (fun i j => braid_F hC hq i j)
    (fun i μ => braid_K hC hq i μ), braidWord_eq_foldr]

/-- The root vector `F_r` of a word `w` is the value of the braid automorphism of the letters
before the position `r` on the generator `F` of the letter at `r`. -/
theorem rootVectorF_eq_braidWord (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (w : List I) (r : Fin w.length) :
    rootVectorF q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
        (fun j => K k q (RootDatum.rootLattice C) (single j 1))
        (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) w r =
      braidWord k q hC hq (w.take r) (F k q (RootDatum.rootLattice C) (w.get r)) := by
  rw [rootVectorF_eq_foldr hq (fun i => (braid k q hC hq i : _ →ₐ[k] _))
    (fun i j => braid_E hC hq i j) (fun i j => braid_F hC hq i j)
    (fun i μ => braid_K hC hq i μ), braidWord_eq_foldr]

end Uq

end QuantumGroup
