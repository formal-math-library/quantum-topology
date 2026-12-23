/-
The braid automorphism of the longest element on the generators.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.OppositionInvolution
import Canon.Lemmas.QuantumGroup.SymmetricPair.BraidWord

/-!
# The braid automorphism of the longest element

For the opposition involution `τ₀` and any longest reduced word `w₀`, at a parameter
transcendental over `ℚ`, `T_(w₀) E_j = -F_(τ₀ j) K_(τ₀ j)` and
`T_(w₀) F_j = -K_(τ₀ j)⁻¹ E_(τ₀ j)`
(Balagović–Kolb, Universal K-matrix for quantum symmetric pairs, §7.1).  Hence `T_(w₀)`
carries `T_u` to `T_(τ₀ u)` and commutes with `T_(w_X)` when `τ₀` preserves `X`.
-/

namespace QuantumGroup

open Finsupp

namespace Uq

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ} {σ : RatFunc ℚ →+* k}
  {τ₀ : Equiv.Perm I} {w₀ : List I}

/-- The values of `T_(w₀)` on `E_j` and `F_j`. -/
theorem braidWord_longest_E_F (hσ : σ RatFunc.X = q) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hτ₀ : C.IsOppositionInvolution τ₀)
    (hw₀ : C.IsLongestWord w₀) (j : I) :
    braidWord k q hC hq w₀ (E k q (RootDatum.rootLattice C) j) =
        -(F k q (RootDatum.rootLattice C) (τ₀ j) *
          K k q (RootDatum.rootLattice C) (single (τ₀ j) 1)) ∧
      braidWord k q hC hq w₀ (F k q (RootDatum.rootLattice C) j) =
        -(K k q (RootDatum.rootLattice C) (single (τ₀ j) (-1)) *
          E k q (RootDatum.rootLattice C) (τ₀ j)) := by
  obtain ⟨w, hw, hw'⟩ := hτ₀
  obtain ⟨u, hu⟩ := hw₀.isLongestWordIn_univ.exists_append_singleton (Set.mem_univ j)
  have h1 : C.wordProd u (single j 1) = single (τ₀ j) 1 := by
    have h2 := hw' j
    rwa [hw.isLongestWordIn_univ.wordProd_eq hu, CartanDatum.wordProd_append_singleton,
      AddMonoidHom.comp_apply, CartanDatum.rootLatticeReflection_single_self, single_neg, map_neg,
      neg_inj] at h2
  obtain ⟨hE, hF⟩ := braidWord_E_F_eq_of_map_X hσ hC hq hu.2.1 h1
  rw [braidWord_eq_of_wordProd_eq hσ hC hq hw₀.1 hu.2.1
    (hw₀.isLongestWordIn_univ.wordProd_eq hu), braidWord_append,
    braidWord_append, braidWord_cons, braidWord_cons, braidWord_nil, braidWord_nil, braid_E,
    braid_F]
  simp only [braidE, braidF, if_pos, map_neg, map_mul, hE, hF, braidWord_K, single_neg, h1,
    and_self]

/-- `T_(w₀) E_j = -F_(τ₀ j) K_(τ₀ j)`. -/
theorem braidWord_longest_E (hσ : σ RatFunc.X = q) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hτ₀ : C.IsOppositionInvolution τ₀)
    (hw₀ : C.IsLongestWord w₀) (j : I) :
    braidWord k q hC hq w₀ (E k q (RootDatum.rootLattice C) j) =
      -(F k q (RootDatum.rootLattice C) (τ₀ j) *
        K k q (RootDatum.rootLattice C) (single (τ₀ j) 1)) :=
  (braidWord_longest_E_F hσ hC hq hτ₀ hw₀ j).1

/-- `T_(w₀) F_j = -K_(τ₀ j)⁻¹ E_(τ₀ j)`. -/
theorem braidWord_longest_F (hσ : σ RatFunc.X = q) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hτ₀ : C.IsOppositionInvolution τ₀)
    (hw₀ : C.IsLongestWord w₀) (j : I) :
    braidWord k q hC hq w₀ (F k q (RootDatum.rootLattice C) j) =
      -(K k q (RootDatum.rootLattice C) (single (τ₀ j) (-1)) *
        E k q (RootDatum.rootLattice C) (τ₀ j)) :=
  (braidWord_longest_E_F hσ hC hq hτ₀ hw₀ j).2

/-- `T_(w₀) T_u = T_(τ₀ u) T_(w₀)`. -/
theorem braidWord_longest_append (hσ : σ RatFunc.X = q) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hτ₀ : C.IsOppositionInvolution τ₀)
    (hw₀ : C.IsLongestWord w₀) (u : List I) :
    braidWord k q hC hq (w₀ ++ u) = braidWord k q hC hq (u.map τ₀ ++ w₀) := by
  induction u with
  | nil => rw [List.append_nil, List.map_nil, List.nil_append]
  | cons l u ih =>
    obtain ⟨v, hv⟩ := hw₀.isLongestWordIn_univ.exists_append_singleton (Set.mem_univ l)
    have h1 : C.wordProd v (single l 1) = single (τ₀ l) 1 := by
      have h2 := hτ₀.wordProd_single hw₀ l
      rwa [hw₀.isLongestWordIn_univ.wordProd_eq hv, CartanDatum.wordProd_append_singleton,
        AddMonoidHom.comp_apply, CartanDatum.rootLatticeReflection_single_self, single_neg,
        map_neg, neg_inj] at h2
    have h2 := braidWord_append_singleton_eq_cons hσ hC hq hv.2.1 h1
    have h3 := braidWord_eq_of_wordProd_eq hσ hC hq hw₀.1 hv.2.1
      (hw₀.isLongestWordIn_univ.wordProd_eq hv)
    refine AlgEquiv.ext fun x => ?_
    rw [List.map_cons, List.cons_append, braidWord_cons, ← ih, braidWord_append, braidWord_append,
      h3, braidWord_cons]
    conv_lhs => rw [h2, braidWord_cons]
    conv_rhs => rw [braidWord_append, braidWord_cons, braidWord_nil]

/-- `T_(w₀)` commutes with `T_(w_X)` when `τ₀` preserves `X`. -/
theorem braidWord_longest_comm (hσ : σ RatFunc.X = q) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hτ₀ : C.IsOppositionInvolution τ₀)
    (hw₀ : C.IsLongestWord w₀) {X : Set I} (hX : ∀ i, τ₀ i ∈ X ↔ i ∈ X) {w : List I}
    (hw : C.IsLongestWordIn X w) (x : Uq k q (RootDatum.rootLattice C)) :
    braidWord k q hC hq w₀ (braidWord k q hC hq w x) =
      braidWord k q hC hq w (braidWord k q hC hq w₀ x) := by
  have hw' := hw.map hτ₀.isFormAutomorphism.toIsDiagramAutomorphism hX
  rw [← braidWord_append, braidWord_longest_append hσ hC hq hτ₀ hw₀, braidWord_append,
    braidWord_eq_of_wordProd_eq hσ hC hq hw'.2.1 hw.2.1 (hw'.wordProd_eq hw)]

end Uq

end QuantumGroup
