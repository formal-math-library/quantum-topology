/-
The braid relations of Lusztig's braid elements on modules over a quantum group.
-/
import Canon.Lemmas.QuantumGroup.BraidEltRep
import Canon.Lemmas.QuantumGroup.QuantumWeyl.RankTwoWords
import Canon.Lemmas.QuantumGroup.QuantumWeyl.ScalarExtension

/-!
# The braid relations on modules

Let `ρ` be a module over `U_p(𝔤)` at a parameter `p` transcendental over `ℚ` which is, for each
index, a module with finitely many weights over the quantum `sl₂` of that index, and let
`T_i` be Lusztig's braid element of the index `i`.  Then the `T_i` are invertible and satisfy
the braid relations of the Weyl group (Lusztig, Introduction to Quantum Groups, 39.4.3):
if `b ++ [l]` is reduced and `b` sends `α_l` to `α_m`, then `T_b` carries `E_l`, `F_l` and `K_l`
to `E_m`, `F_m` and `K_m`, and so `T_b T_l = T_m T_b`.

## Main results

* `IsSl2WeightModule.braidElt_mul_eq_mul_braidElt`: a map intertwining two modules over quantum
  `sl₂` intertwines the braid elements.
* `Uq.prod_map_braidElt_append_singleton`: `T_b T_l = T_m T_b`.
* `Uq.prod_map_braidElt_alternating`: the braid relations of two indices.
* `Uq.isUnit_braidElt`: invertibility.
-/

namespace QuantumGroup

namespace IsSl2WeightModule

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] {v : kˣ}
  {E F K K' E₂ F₂ K₂ K₂' G : Module.End k V} {P P₂ : ℤ → Module.End k V}

/-- A linear map that intertwines two modules over quantum `sl₂` intertwines their braid
elements. -/
theorem braidElt_mul_eq_mul_braidElt (h : IsSl2WeightModule v E F K K' P)
    (h₂ : IsSl2WeightModule v E₂ F₂ K₂ K₂' P₂) (hE : G * E = E₂ * G) (hF : G * F = F₂ * G)
    (hK : G * K = K₂ * G) :
    G * braidElt v (dividedPowerB v E) (dividedPowerB v F) P =
      braidElt v (dividedPowerB v E₂) (dividedPowerB v F₂) P₂ * G := by
  refine h.ext_string fun N η hη hE0 j hj => ?_
  have hFj : ∀ t, G (dividedPowerB v F t η) = dividedPowerB v F₂ t (G η) := fun t =>
    LinearMap.congr_fun (mul_dividedPower_of_mul_eq_mul hF t) η
  have hK₂ : K₂ (G η) = (v : k) ^ (N : ℤ) • G η := by
    rw [← Module.End.mul_apply, ← hK, Module.End.mul_apply, hη, map_smul]
  have hE₂ : E₂ (G η) = 0 := by
    rw [← Module.End.mul_apply, ← hE, Module.End.mul_apply, hE0, map_zero]
  rw [Module.End.mul_apply, Module.End.mul_apply, h.braidElt_apply_string hη hE0 hj, map_smul,
    hFj, hFj, h₂.braidElt_apply_string hK₂ hE₂ hj]

/-- Lusztig's braid element of a module over quantum `sl₂` with finitely many weights is
invertible. -/
theorem isUnit_braidElt (h : IsSl2WeightModule v E F K K' P) :
    IsUnit (braidElt v (dividedPowerB v E) (dividedPowerB v F) P) :=
  ⟨⟨_, braidElt v⁻¹ (dividedPowerB v F) (dividedPowerB v E) fun n => P (-n),
    braidElt_mul_braidElt_inv h.not_root h.K_mul_K' h.K'_mul_K h.K_mul_E h.K_mul_F h.E_mul_F
      h.proj_mul h.proj_finite h.proj_sum h.K_mul_proj,
    braidElt_inv_mul_braidElt h.not_root h.K_mul_K' h.K'_mul_K h.K_mul_E h.K_mul_F h.E_mul_F
      h.proj_mul h.proj_finite h.proj_sum h.K_mul_proj⟩, rfl⟩

end IsSl2WeightModule

namespace Uq

open Finsupp

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {p : kˣ} {V : Type*} [AddCommGroup V] [Module k V]
  {ρ : Uq k p (RootDatum.rootLattice C) →ₐ[k] Module.End k V}
  {P : I → ℤ → Module.End k V} {T : I → Module.End k V}

/-- Operators that implement the braid automorphisms implement the braid automorphism of a
word. -/
theorem prod_map_mul_map_eq (hC : C.IsFiniteType) (hp : ∀ n : ℕ, n ≠ 0 → p ^ n ≠ 1)
    (hT : ∀ i x, T i * ρ x = ρ (braid k p hC hp i x) * T i) (w : List I)
    (x : Uq k p (RootDatum.rootLattice C)) :
    (w.map T).prod * ρ x = ρ (braidWord k p hC hp w x) * (w.map T).prod := by
  induction w with
  | nil => rw [List.map_nil, List.prod_nil, one_mul, mul_one, braidWord_nil]
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc, ih, ← mul_assoc, hT, braidWord_cons, mul_assoc]

/-- The braid element of an index implements the braid automorphism. -/
theorem braidElt_mul_map_eq_map_braid (hC : C.IsFiniteType) (hp : ∀ n : ℕ, n ≠ 0 → p ^ n ≠ 1)
    (i : I)
    (hP : IsSl2WeightModule (p ^ C.d i)
      (ρ (E k p (RootDatum.rootLattice C) i)) (ρ (F k p (RootDatum.rootLattice C) i))
      (ρ (K k p (RootDatum.rootLattice C) (single i 1)))
      (ρ (K k p (RootDatum.rootLattice C) (single i (-1)))) (P i))
    (x : Uq k p (RootDatum.rootLattice C)) :
    braidElt (p ^ C.d i) (dividedPowerB (p ^ C.d i) (ρ (E k p (RootDatum.rootLattice C) i)))
        (dividedPowerB (p ^ C.d i) (ρ (F k p (RootDatum.rootLattice C) i))) (P i) * ρ x =
      ρ (braid k p hC hp i x) *
        braidElt (p ^ C.d i) (dividedPowerB (p ^ C.d i) (ρ (E k p (RootDatum.rootLattice C) i)))
          (dividedPowerB (p ^ C.d i) (ρ (F k p (RootDatum.rootLattice C) i))) (P i) := by
  induction x using induction_on with
  | algebraMap c => rw [AlgEquiv.commutes, AlgHom.commutes]; exact (Algebra.commutes c _).symm
  | E j => rw [braid_E]; exact braidElt_mul_map_E_of_isSl2WeightModule hp hP j
  | F j => rw [braid_F]; exact braidElt_mul_map_F_of_isSl2WeightModule hp hP j
  | K μ => rw [braid_K]; exact braidElt_mul_map_K_of_isSl2WeightModule hP μ
  | add a b ha hb => rw [map_add, mul_add, ha, hb, map_add, map_add, add_mul]
  | mul a b ha hb =>
    rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, ← mul_assoc, map_mul, map_mul]

variable (hP : ∀ i, IsSl2WeightModule (p ^ C.d i)
    (ρ (E k p (RootDatum.rootLattice C) i)) (ρ (F k p (RootDatum.rootLattice C) i))
    (ρ (K k p (RootDatum.rootLattice C) (single i 1)))
    (ρ (K k p (RootDatum.rootLattice C) (single i (-1)))) (P i))
  (hT : ∀ i, T i = braidElt (p ^ C.d i)
    (dividedPowerB (p ^ C.d i) (ρ (E k p (RootDatum.rootLattice C) i)))
    (dividedPowerB (p ^ C.d i) (ρ (F k p (RootDatum.rootLattice C) i))) (P i))

include hP hT

omit [Fintype I] [DecidableEq I] in
/-- Lusztig's operators on a module are invertible. -/
theorem isUnit_braidElt (i : I) : IsUnit (T i) :=
  hT i ▸ (hP i).isUnit_braidElt

/-- If `b ++ [l]` is reduced and `b` sends `α_l` to `α_m`, then `T_b T_l = T_m T_b` on a module
at a parameter transcendental over `ℚ`. -/
theorem prod_map_braidElt_append_singleton (hC : C.IsFiniteType) {σ : RatFunc ℚ →+* k}
    (hσ : σ RatFunc.X = p) {b : List I} {l m : I} (hb : C.IsReducedWord (b ++ [l]))
    (h : C.wordProd b (single l 1) = single m 1) :
    ((b ++ [l]).map T).prod = ((m :: b).map T).prod := by
  have hp := pow_ne_one_of_map_X hσ
  have hT' : ∀ i x, T i * ρ x = ρ (braid k p hC hp i x) * T i := fun i x => by
    rw [hT]; exact braidElt_mul_map_eq_map_braid hC hp i (hP i) x
  obtain ⟨hE, hF⟩ := braidWord_E_F_eq_of_map_X hσ hC hp hb h
  have hd := C.d_eq_of_wordProd_single h
  have hwm := hP m
  rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, List.map_cons,
    List.prod_cons, hT l, hT m]
  rw [← hd] at hwm ⊢
  refine (hP l).braidElt_mul_eq_mul_braidElt hwm ?_ ?_ ?_
  · rw [prod_map_mul_map_eq hC hp hT', hE]
  · rw [prod_map_mul_map_eq hC hp hT', hF]
  · rw [prod_map_mul_map_eq hC hp hT', braidWord_K, h]

/-- The braid relations for two indices `i ≠ j` on a module at a parameter transcendental over
`ℚ`: the alternating products of length `m = 2, 3, 4, 6` for `a i j * a j i = 0, 1, 2, 3`
agree. -/
theorem prod_map_braidElt_alternating (hC : C.IsFiniteType) {σ : RatFunc ℚ →+* k}
    (hσ : σ RatFunc.X = p) {i j : I} (hij : i ≠ j) :
    (C.cartan i j * C.cartan j i = 0 → T i * T j = T j * T i) ∧
      (C.cartan i j * C.cartan j i = 1 → T i * T j * T i = T j * T i * T j) ∧
      (C.cartan i j * C.cartan j i = 2 → T i * T j * T i * T j = T j * T i * T j * T i) ∧
      (C.cartan i j * C.cartan j i = 3 →
        T i * T j * T i * T j * T i * T j = T j * T i * T j * T i * T j * T i) := by
  have key := fun {b : List I} {l m : I} (x : C.wordProd b (single l 1) = single m 1 ∧
    C.IsReducedWord (b ++ [l])) => prod_map_braidElt_append_singleton hP hT hC hσ x.2 x.1
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h0 : C.cartan i j = 0 := by
      rcases mul_eq_zero.mp h with h0 | h0
      exacts [h0, (C.cartan_eq_zero_iff j i).mp h0]
    simpa [mul_assoc] using key (b := [i]) (C.wordProd_alternating_two h0)
  · simpa [mul_assoc] using key (b := [i, j]) (C.wordProd_alternating_three hij h)
  · simpa [mul_assoc] using key (b := [i, j, i]) (C.wordProd_alternating_four hij h)
  · simpa [mul_assoc] using key (b := [i, j, i, j, i]) (C.wordProd_alternating_six hij h)

end Uq

end QuantumGroup
