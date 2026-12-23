/-
Rank one: Cartan data with one simple root and ladder modules as weight representations.
-/
import Canon.QuantumGroup.CartanDatum
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.LadderModel

/-!
# Rank one

* `QuantumGroup.CartanDatum.rankOneFin n`: the Cartan datum with one simple root and symmetrizer
  `n + 1`; for `n = 0` it is the datum of `sl₂`.
* `QuantumGroup.qInt_ladder_identity`: `[m + 1] [Λ - m] - [m] [Λ - m + 1] = [Λ - 2 m]`.
* Ladder modules as weight representations when all letters have the same root `β`:
  `Ladder.rep_ι_apply_mem`, `Ladder.rep_word_apply_mem` (words shift the weight by their signed
  length times `β`) and `Ladder.rep_comm_sub_apply` (the commutator acts on a weight space by the
  scalar that the coefficients prescribe).
-/

namespace QuantumGroup

/-- The Cartan datum of rank one with symmetrizer `n + 1`: the Cartan matrix is `(2)` and
`i · i = 2 (n + 1)`.  For `n = 0` this is the Cartan datum of `sl₂`. -/
def CartanDatum.rankOneFin (n : ℕ) : CartanDatum (Fin 1) where
  cartan := fun _ _ => 2
  d := fun _ => n + 1
  cartan_diag := fun _ => rfl
  cartan_nonpos := fun i j hij => absurd (Subsingleton.elim i j) hij
  d_pos := fun _ => Nat.succ_pos n
  symm := fun _ _ => rfl

@[simp]
theorem CartanDatum.rankOneFin_d (n : ℕ) (i : Fin 1) : (CartanDatum.rankOneFin n).d i = n + 1 :=
  rfl

/-- `[m + 1] [Λ - m] - [m] [Λ - m + 1] = [Λ - 2 m]`. -/
theorem qInt_ladder_identity {R : Type*} [CommRing R] (v : Rˣ) (Λ m : ℤ) :
    qInt v (m + 1) * qInt v (Λ - m) - qInt v m * qInt v (Λ - m + 1) = qInt v (Λ - 2 * m) := by
  have key := qInt_mul_qInt_sub_cyclic v (m + 1) m (2 * m - Λ)
  have e1 : m - (2 * m - Λ) = Λ - m := by ring
  have e2 : 2 * m - Λ - (m + 1) = -(Λ - m + 1) := by ring
  have e3 : m + 1 - m = 1 := by ring
  have e4 : 2 * m - Λ = -(Λ - 2 * m) := by ring
  rw [e1, e2, e3, e4, qInt_neg, qInt_neg, qInt_one] at key
  linear_combination key

namespace Ladder

variable {k : Type*} [CommRing k] {I X : Type*} [AddCommGroup X] (c d : ℤ → k) (ω : ℤ → X)
  (β : X)

/-- A letter `(e, i)` shifts the weight by `e • β`, when the weight function drops by `β`. -/
theorem rep_ι_apply_mem (hω : ∀ m, ω (m + 1) = ω m - β) (s : ℤˣ × I) (μ : X) (f : ℤ → k)
    (hf : f ∈ wtSub ω μ) :
    rep c d (FreeAlgebra.ι k s) f ∈ wtSub ω (μ + ((s.1 : ℤˣ) : ℤ) • β) := by
  obtain ⟨e, i⟩ := s
  rcases Int.units_eq_one_or e with rfl | rfl
  · rw [rep_ι_one]
    simpa using eOp_mem_wtSub c ω β hω hf
  · rw [rep_ι_neg_one]
    simpa [sub_eq_add_neg] using fOp_mem_wtSub d ω β hω hf

/-- A word shifts the weight by the sum of the signs of its letters times `β`. -/
theorem rep_word_apply_mem (hω : ∀ m, ω (m + 1) = ω m - β) (w : List (ℤˣ × I)) (μ : X)
    (f : ℤ → k) (hf : f ∈ wtSub ω μ) :
    rep c d (w.map (FreeAlgebra.ι k)).prod f ∈
      wtSub ω (μ + (w.map fun s => ((s.1 : ℤˣ) : ℤ) • β).sum) := by
  have := prod_map_apply_mem (fun s => rep c d (FreeAlgebra.ι k s)) (wtSub ω)
    (fun s : ℤˣ × I => ((s.1 : ℤˣ) : ℤ) • β) (rep_ι_apply_mem c d ω β hω) w μ f hf
  rwa [map_list_prod, List.map_map]

omit [AddCommGroup X] in
/-- On the weight space of `μ`, the commutator of a raising and a lowering letter acts as the
scalar `t`, when `c (m + 1) * d m - d (m - 1) * c m = t` at every `m` of weight `μ`. -/
theorem rep_comm_sub_apply (i j : I) (μ : X) (t : k)
    (ht : ∀ m, ω m = μ → c (m + 1) * d m - d (m - 1) * c m = t) (f : ℤ → k)
    (hf : f ∈ wtSub ω μ) :
    rep c d (FreeAlgebra.ι k (1, i) * FreeAlgebra.ι k (-1, j) -
      FreeAlgebra.ι k (-1, j) * FreeAlgebra.ι k (1, i) -
      algebraMap k (FreeAlgebra k (ℤˣ × I)) t) f = 0 := by
  funext m
  rw [map_sub, map_sub, map_mul, map_mul, rep_ι_one, rep_ι_neg_one, AlgHom.commutes,
    LinearMap.sub_apply, Pi.sub_apply, commutator_apply, Module.algebraMap_end_apply,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  by_cases hm : ω m = μ
  · rw [ht m hm, sub_self]
  · rw [hf m hm, mul_zero, mul_zero, sub_self]

/-- The value of a power of the raising letter on a delta function. -/
theorem rep_ι_one_pow_single (i : I) (n : ℕ) (m : ℤ) (x : k) :
    rep c d (FreeAlgebra.ι k (1, i) ^ n) (Pi.single m x) =
      Pi.single (m - n) ((∏ j ∈ Finset.range n, c (m - j)) * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, ih, rep_ι_one, eOp_single,
      Finset.prod_range_succ]
    congr 1
    · push_cast; ring
    · ring

/-- The value of a power of the lowering letter on a delta function. -/
theorem rep_ι_neg_one_pow_single (i : I) (n : ℕ) (m : ℤ) (x : k) :
    rep c d (FreeAlgebra.ι k (-1, i) ^ n) (Pi.single m x) =
      Pi.single (m + n) ((∏ j ∈ Finset.range n, d (m + j)) * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, ih, rep_ι_neg_one, fOp_single,
      Finset.prod_range_succ]
    congr 1
    · push_cast; ring
    · ring

/-- **Ladder modules in rank one.**  Let the coefficients of a ladder module satisfy
`c (m + 1) * d m - d (m - 1) * c m = t (Λ - 2 * m)` for a function `t : ℤ → k`, so that the delta
function at `m` has weight `Λ - 2 * m`.  Then the delta function at `m₀` is killed by the left
ideal generated by any set of elements of the form `(E F - F E - t (Λ - 2 * m₀ + wt w)) * w`,
where `w` is a word and `wt w` is twice the sum of the signs of its letters. -/
theorem apply_eq_zero_of_mem_span_rankOne (Λ : ℤ) (t : ℤ → k)
    (hcd : ∀ m, c (m + 1) * d m - d (m - 1) * c m = t (Λ - 2 * m)) (m₀ : ℤ) (x : k)
    (S : Set (FreeAlgebra k (ℤˣ × I)))
    (hS : ∀ s ∈ S, ∃ (i j : I) (w : List (ℤˣ × I)),
      s = (FreeAlgebra.ι k (1, i) * FreeAlgebra.ι k (-1, j) -
            FreeAlgebra.ι k (-1, j) * FreeAlgebra.ι k (1, i) -
            algebraMap k (FreeAlgebra k (ℤˣ × I))
              (t (Λ - 2 * m₀ + (w.map fun s => ((s.1 : ℤˣ) : ℤ) • (2 : ℤ)).sum))) *
          (w.map (FreeAlgebra.ι k)).prod)
    {a : FreeAlgebra k (ℤˣ × I)} (ha : a ∈ Submodule.span (FreeAlgebra k (ℤˣ × I)) S) :
    rep c d a (Pi.single m₀ x) = 0 := by
  have hω : ∀ m : ℤ, Λ - 2 * (m + 1) = Λ - 2 * m - 2 := fun m => by ring
  refine apply_eq_zero_of_mem_span (rep c d) _ _ ?_ ha
  intro s hs
  obtain ⟨i, j, w, rfl⟩ := hS s hs
  have hw := rep_word_apply_mem c d (fun m => Λ - 2 * m) 2 hω w _ _
    (single_mem_wtSub (fun m => Λ - 2 * m) m₀ x)
  rw [map_mul, Module.End.mul_apply]
  refine rep_comm_sub_apply c d (fun m => Λ - 2 * m) i j _ _ ?_ _ hw
  intro m hm
  rw [hcd]
  exact congrArg _ hm

end Ladder

/-- The coefficients of the Verma ladder of highest weight `Λ`: the lowering letter shifts the
delta functions and the raising letter sends `δ_m` to `[m] [Λ - m + 1] δ_(m - 1)`. -/
theorem verma_ladder {k : Type*} [CommRing k] (v : kˣ) (Λ m : ℤ) :
    (fun m : ℤ => qInt v m * qInt v (Λ - m + 1)) (m + 1) * (fun _ : ℤ => (1 : k)) m -
        (fun _ : ℤ => (1 : k)) (m - 1) * (fun m : ℤ => qInt v m * qInt v (Λ - m + 1)) m =
      qInt v (Λ - 2 * m) := by
  have key := qInt_ladder_identity v Λ m
  have e : Λ - (m + 1) + 1 = Λ - m := by ring
  simp only [e, mul_one, one_mul]
  exact key

/-- The coefficients of the dual Verma ladder of lowest weight `Λ`: the raising letter shifts
the delta functions and the lowering letter sends `δ_m` to `[m + 1] [Λ - m] δ_(m + 1)`. -/
theorem dual_verma_ladder {k : Type*} [CommRing k] (v : kˣ) (Λ m : ℤ) :
    (fun _ : ℤ => (1 : k)) (m + 1) * (fun m : ℤ => qInt v (m + 1) * qInt v (Λ - m)) m -
        (fun m : ℤ => qInt v (m + 1) * qInt v (Λ - m)) (m - 1) * (fun _ : ℤ => (1 : k)) m =
      qInt v (Λ - 2 * m) := by
  have key := qInt_ladder_identity v Λ m
  have e : Λ - (m - 1) = Λ - m + 1 := by ring
  have e' : m - 1 + 1 = m := by ring
  simp only [e, e', mul_one, one_mul]
  exact key

end QuantumGroup
