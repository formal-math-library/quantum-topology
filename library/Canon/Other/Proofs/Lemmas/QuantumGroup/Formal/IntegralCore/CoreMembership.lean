import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CartanDegree
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreClosure
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Lattice
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.EvenMonomials
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.Core

/-!
# The generators of the integral core lie in the core subalgebra

A series in the Cartan elements of degree at most `p + e` at `ℏ ^ p` lies, times `t ^ e`, in the
core subalgebra. So do the `t ^ |κ|` multiples of the even Cartan monomials, and as the square
root of `(q; q)_J` is a unit times `t ^ ‖J‖`, the lattice of the even monomials.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Proposition 5.10 and Section 5.12.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.pbwScaleRoot_smul_rootLeg_evenMonomial_mem`: the
  generators.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w)

include h

omit [CharZero k] in
/-- The rescaled monomials of one leg lie in the core subalgebra in any larger scaling. -/
theorem IsStandardData.X_pow_smul_rootLeg_pbwMonomial_mem {J : PBWIndex w} {e : ℕ}
    (he : J.degree ≤ e) :
    (X : PowerSeries k) ^ e • rootLeg D.a d (0 : Fin 1) (pbwMonomial D d w J.1 J.2.1 J.2.2) ∈
      coreTensorPower D d w h 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le he
  have := Submodule.smul_mem (coreTensorPower D d w h 1) ((X : PowerSeries k) ^ m)
    (h.coreTensorBasis_mem_coreTensorPower fun _ : Fin 1 ↦ J)
  simpa [coreTensorBasis, smul_smul, ← pow_add, add_comm m] using this

omit [CharZero k] in
/-- A series of degree at most `p + e` at `ℏ ^ p` in the Cartan elements lies, times `t ^ e`, in
the core subalgebra. -/
theorem IsStandardData.X_pow_smul_rootLeg_mk_mem {e : ℕ} {u : PowerSeries (Free I k)}
    (hu : ∀ p, FormalQuantumGroup.mk D.a d (C (coeff p u)) ∈ degreeSpan k (cartanMonomial D.a d)
      (p + e)) :
    (X : PowerSeries k) ^ e • rootLeg D.a d (0 : Fin 1) (FormalQuantumGroup.mk D.a d u) ∈
      coreTensorPower D d w h 1 := by
  classical
  refine h.mem_coreTensorPower_of_hasAdicSum (c := fun p : ℕ ↦ (X : PowerSeries k) ^ p)
    (g := fun p : ℕ ↦ (X : PowerSeries k) ^ (p + e) •
      rootLeg D.a d (0 : Fin 1) (FormalQuantumGroup.mk D.a d (C (coeff p u))))
    (fun N ↦ (Set.finite_Iio N).subset fun p hp ↦ lt_of_not_ge fun hN ↦
      hp ⟨X ^ (p - N), by rw [smul_eq_mul, ← pow_add, Nat.add_sub_cancel' hN]⟩)
    (fun p ↦ ?_) fun N ↦ ⟨Finset.range N, fun s hs ↦ ?_⟩
  · have hp := hu p
    generalize FormalQuantumGroup.mk D.a d (C (coeff p u)) = y at hp ⊢
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨κ, hκ, rfl⟩ := hx
      simpa [pbwMonomial] using h.X_pow_smul_rootLeg_pbwMonomial_mem (J := (0, κ, 0)) (e := p + e)
        (by simpa [PBWIndex.degree] using hκ)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, smul_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [map_smul, smul_comm]
      exact Submodule.smul_of_tower_mem _ c hx
  · obtain ⟨v, hv⟩ := CoreClosure.exists_sub_sum_eq u N
    rw [sub_eq_iff_eq_add] at hv
    have hrest : ∀ p ∈ s \ Finset.range N, ∃ y,
        (X : PowerSeries k) ^ p • (X : PowerSeries k) ^ (p + e) •
          rootLeg D.a d (0 : Fin 1) (FormalQuantumGroup.mk D.a d (C (coeff p u))) =
            (X : PowerSeries k) ^ N • y := fun p hp ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hp
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp.2
      exact ⟨_, by rw [pow_add _ N q, mul_smul]⟩
    choose! y hy using hrest
    refine ⟨(X : PowerSeries k) ^ (N + e) • rootLeg D.a d (0 : Fin 1)
      (FormalQuantumGroup.mk D.a d v) -
      ∑ p ∈ s \ Finset.range N, y p, ?_⟩
    rw [← Finset.sum_sdiff hs, Finset.sum_congr rfl hy]
    conv_lhs => arg 1; rw [hv]
    simp only [map_add, map_sum, mk_X_pow_mul, rootLeg_smul, HAdic.squareParameter_X_pow,
      smul_add, smul_sub, Finset.smul_sum, smul_smul, ← pow_add]
    rw [show N + (N + e) = e + 2 * N by omega,
      Finset.sum_congr rfl fun p _ ↦ by rw [show e + 2 * p = p + (p + e) by omega]]
    abel

omit [DecidableEq I] [CharZero k] h in
/-- The coefficients of the exponential of a linear expression in the Cartan elements. -/
theorem constClass_coeff_expSeries_mem {x : Free I k}
    (hx : constClass D.a d x ∈ degreeSpan k (cartanMonomial D.a d) 1) (p : ℕ) :
    constClass D.a d (coeff p (expSeries (k := k) x)) ∈
      degreeSpan k (cartanMonomial D.a d) p := by
  rw [expSeries, coeff_mk, map_smul, map_pow]
  refine Submodule.smul_mem _ _ ?_
  simpa using pow_mem_degreeSpan cartanMonomial_add (cartanMonomial_zero D.a) hx p

omit [DecidableEq I] [CharZero k] h in
/-- The even Cartan series in a linear expression have bounded degree. -/
theorem constClass_coeff_evenCartanSeries_mem {x : Free I k}
    (hx : constClass D.a d x ∈ degreeSpan k (cartanMonomial D.a d) 1) (c : k) (n p : ℕ) :
    constClass D.a d (coeff p (evenCartanSeries c x n)) ∈
      degreeSpan k (cartanMonomial D.a d) (p + n) := by
  have hmul : ∀ {u v : PowerSeries (Free I k)} {a b : ℕ},
      (∀ p, constClass D.a d (coeff p u) ∈ degreeSpan k (cartanMonomial D.a d) (p + a)) →
      (∀ p, constClass D.a d (coeff p v) ∈ degreeSpan k (cartanMonomial D.a d) (p + b)) →
      ∀ p, constClass D.a d (coeff p (u * v)) ∈
        degreeSpan k (cartanMonomial D.a d) (p + (a + b)) := fun {u v a b} hu hv p ↦ by
    rw [coeff_mul, map_sum]
    refine Submodule.sum_mem _ fun q hq ↦ ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
    rw [map_mul, show p + (a + b) = (q.1 + a) + (q.2 + b) by omega]
    exact mul_mem_degreeSpan cartanMonomial_add (hu _) (hv _)
  have hscalar : ∀ (s : PowerSeries k) (p : ℕ), constClass D.a d (coeff p (scalarSeries s)) ∈
      degreeSpan k (cartanMonomial D.a d) (p + 0) := fun s p ↦ by
    rw [scalarSeries, coeff_map, Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    exact Submodule.smul_mem _ _ (one_mem_degreeSpan (cartanMonomial_zero D.a) _)
  have hlist : ∀ l : List (PowerSeries (Free I k)),
      (∀ u ∈ l, ∀ p, constClass D.a d (coeff p u) ∈
        degreeSpan k (cartanMonomial D.a d) (p + 1)) →
      ∀ p, constClass D.a d (coeff p l.prod) ∈
        degreeSpan k (cartanMonomial D.a d) (p + l.length) := by
    intro l
    induction l with
    | nil =>
      intro _ p
      rw [List.prod_nil, coeff_one]
      split_ifs
      · rw [map_one]; exact one_mem_degreeSpan (cartanMonomial_zero D.a) _
      · simp
    | cons u l ih =>
      intro hl p
      rw [List.prod_cons, List.length_cons, add_comm l.length 1]
      exact hmul (hl u List.mem_cons_self) (ih fun v hv ↦ hl v (List.mem_cons_of_mem _ hv)) p
  have h0 := hmul (hmul (hscalar (pochhammerQuotient c n)⁻¹)
    (fun p ↦ show _ ∈ degreeSpan k (cartanMonomial D.a d) (p + 0) from
      constClass_coeff_expSeries_mem (x := -((n / 2 : ℕ) : k) • x)
        (by rw [map_smul]; exact Submodule.smul_mem _ _ hx) p))
    (hlist (List.ofFn fun j : Fin n ↦ divX (expSeries (k := k)
      (x + (c * ((j : k) - ((n - 1) / 2 : ℕ))) • (1 : Free I k)))) fun u hu p ↦ ?_) p
  · simpa [evenCartanSeries] using h0
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hu
    rw [divX, coeff_mk]
    refine constClass_coeff_expSeries_mem ?_ (p + 1)
    rw [map_add, map_smul, map_one]
    exact Submodule.add_mem _ hx
      (Submodule.smul_mem _ _ (one_mem_degreeSpan (cartanMonomial_zero D.a) 1))

/-- The multiples `t ^ |κ|` of the even Cartan monomials lie in the core subalgebra. -/
theorem IsStandardData.X_pow_smul_evenCartanMonomial_mem (M : Matrix I I k) (κ : I → ℕ) :
    (X : PowerSeries k) ^ (∑ i, κ i) •
        rootLeg D.a d (0 : Fin 1) (evenCartanMonomial D.a d M κ) ∈
      coreTensorPower D d w h 1 := by
  classical
  have hrow : ∀ i, constClass D.a d (cartanRow M i) ∈ degreeSpan k (cartanMonomial D.a d) 1 :=
    fun i ↦ by
      simp only [cartanRow, map_sum, map_smul]
      refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
      rw [show constClass D.a d (freeH j) = ((d j)⁻¹ : kˣ) • ((d j : k) • H D.a d j) by
        rw [Units.smul_def, smul_smul, Units.inv_mul, one_smul]; simp [constClass, constSeries, H],
        Units.smul_def, ← cartanMonomial_single]
      exact Submodule.smul_mem _ _ (mem_degreeSpan_self _ (by simp [Pi.single_apply]))
  suffices ∀ (s : Finset I) hs, (X : PowerSeries k) ^ (∑ i ∈ s, κ i) •
      rootLeg D.a d (0 : Fin 1) (s.noncommProd
        (fun i ↦ FormalQuantumGroup.mk D.a d (evenCartanSeries (d i : k) (cartanRow M i) (κ i)))
          hs) ∈ coreTensorPower D d w h 1 from this _ _
  intro s
  induction s using Finset.induction with
  | empty =>
    intro hs
    simpa [pbwMonomial_zero] using
      h.X_pow_smul_rootLeg_pbwMonomial_mem (J := (0, 0, 0)) (e := 0) (by simp [PBWIndex.degree])
  | insert i s hi ih =>
    intro hs
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi, Finset.sum_insert hi, pow_add, map_mul,
      ← smul_mul_smul_comm]
    exact h.coreTensorPower_mul_mem (h.X_pow_smul_rootLeg_mk_mem fun p ↦ by
      simpa [constClass, constSeries] using
        constClass_coeff_evenCartanSeries_mem (hrow i) (d i : k) (κ i) p) (ih _)

end Canon.FormalQuantumGroup

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}
  (h : IsStandardData D d w)

include h

/-- The generators of the lattice lie in the core subalgebra. -/
theorem IsStandardData.pbwScaleRoot_smul_rootLeg_evenMonomial_mem (J : PBWIndex w) :
    pbwScaleRoot D J • rootLeg D.a d (0 : Fin 1) (evenMonomial D d w J) ∈
      coreTensorPower D d w h 1 := by
  obtain ⟨u, hu⟩ := exists_unit_pbwScaleRoot D J
  rw [hu, mul_comm, mul_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [evenMonomial, map_mul, map_mul, PBWIndex.degree, pow_add, pow_add, ← smul_mul_smul_comm,
    ← smul_mul_smul_comm]
  refine h.coreTensorPower_mul_mem (h.coreTensorPower_mul_mem ?_
    (h.X_pow_smul_evenCartanMonomial_mem _ _)) ?_
  · exact h.X_pow_smul_rootLeg_pbwMonomial_mem (J := (J.1, 0, 0)) (by simp [PBWIndex.degree])
  · exact h.X_pow_smul_rootLeg_pbwMonomial_mem (J := (0, 0, J.2.2)) (by simp [PBWIndex.degree])

end Canon.FormalQuantumGroup

end
