import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.SimpleVertex

/-!
# The coordinates of `N(k((t)))` along the simple roots

The simple root points give additive functions on the loops in `N`, one for each simple root, that
vanish on the points of the other positive roots.  Torus loops rescale them by the roots, and a
series whose products with large powers of invertible power series all have the same residue has no
polar part.

## Main definitions

* `HopfAlgebra.CellDatum.IsSimpleCoordinates`: coordinates along the simple roots.

## Main results

* `LaurentSeries.mem_degreeGE_zero_of_residue`: the criterion for no polar part.
* `HopfAlgebra.CellDatum.IsSimpleCoordinates.conj`: torus loops rescale the coordinates.
-/

noncomputable section

open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup ArcGroup)

universe u

namespace LaurentSeries

variable {k : Type*} [Field k] [CharZero k]

/-- **A series has no polar part if its residue stays the same after multiplication with the
`N`-th powers of invertible power series.** -/
theorem mem_degreeGE_zero_of_residue {a : LaurentSeries k} {N : ℕ} (hN : N ≠ 0)
    (h : ∀ v : (PowerSeries k)ˣ, PowerSeries.constantCoeff (v : PowerSeries k) ≠ 1 →
      (ofPowerSeriesAlgHom k k (v : PowerSeries k) ^ N * a).coeff (-1) = a.coeff (-1)) :
    a ∈ degreeGE (k := k) 0 := by
  have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  have key : ∀ m : ℕ, m ≠ 0 → a.coeff (-1) = 0 ∧ a.coeff (-1 - m) = 0 := by
    intro m hm
    let p : Polynomial k := ∑ i ∈ Finset.range (N + 1),
      Polynomial.monomial i ((N.choose i : k) * a.coeff (-1 - i * m))
    have hp : ∀ s : k, p.eval s =
        ((1 + HahnSeries.single (m : ℤ) s : LaurentSeries k) ^ N * a).coeff (-1) := by
      intro s
      rw [add_comm, add_pow, Finset.sum_mul, HahnSeries.coeff_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [one_pow, mul_one, HahnSeries.single_pow, Polynomial.eval_monomial,
        show ∀ x : LaurentSeries k, x * (N.choose i : LaurentSeries k) * a =
          N.choose i • (x * a) from fun x => by rw [nsmul_eq_mul]; ring, HahnSeries.coeff_smul,
        HahnSeries.coeff_single_mul, nsmul_eq_mul, nsmul_eq_mul]
      ring
    have h0 : ∀ s : k, p.eval s = 0 := by
      intro s
      have hc : ∀ c : k, c ≠ 0 → c ≠ 1 → c ^ N * p.eval s = a.coeff (-1) := by
        intro c hc hc1
        have h1 : PowerSeries.constantCoeff
            (PowerSeries.C c * (1 + PowerSeries.C s * PowerSeries.X ^ m)) = c := by
          simp [hm]
        have hu : IsUnit (PowerSeries.C c * (1 + PowerSeries.C s * PowerSeries.X ^ m)) := by
          rw [PowerSeries.isUnit_iff_constantCoeff, h1]
          exact hc.isUnit
        have h2 := h hu.unit (by rwa [IsUnit.unit_spec, h1])
        rw [IsUnit.unit_spec] at h2
        have h3 : ofPowerSeriesAlgHom k k
            (PowerSeries.C c * (1 + PowerSeries.C s * PowerSeries.X ^ m)) =
            HahnSeries.C c * (1 + HahnSeries.single (m : ℤ) s) := by
          change HahnSeries.ofPowerSeries ℤ k _ = _
          rw [map_mul, map_add, map_mul, map_one, HahnSeries.ofPowerSeries_C,
            HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X_pow, HahnSeries.C_apply,
            HahnSeries.C_apply, HahnSeries.single_mul_single]
          simp
        rw [h3, mul_pow, ← map_pow, mul_assoc, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
          ← hp] at h2
        exact h2
      have h2 := hc 2 two_ne_zero (by norm_num)
      have h3 := hc 3 (by norm_num) (by norm_num)
      have hne : (2 : k) ^ N ≠ 3 ^ N := by
        exact_mod_cast (Nat.pow_lt_pow_left (by norm_num : 2 < 3) hN).ne
      rw [← h3, ← sub_eq_zero, ← sub_mul] at h2
      exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hne)
    have hp0 : p = 0 := Polynomial.funext fun s => by rw [h0, Polynomial.eval_zero]
    have hcoeff : ∀ i ≤ N, (N.choose i : k) * a.coeff (-1 - i * m) = 0 := fun i hi => by
      have h1 := congrArg (Polynomial.coeff · i) hp0
      simpa [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Nat.lt_succ_iff, hi] using h1
    refine ⟨by simpa using hcoeff 0 (Nat.zero_le _), ?_⟩
    simpa [hN] using hcoeff 1 (Nat.one_le_iff_ne_zero.2 hN)
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -1 - m := ⟨(-1 - n).toNat, by omega⟩
  rcases eq_or_ne m 0 with rfl | hm
  · simpa using (key 1 one_ne_zero).1
  · exact (key m hm).2

end LaurentSeries

namespace HopfAlgebra.CellDatum

open LaurentSeries

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base)

/-- Functions on the loops in `N`, one for each simple root, that are additive, vanish on the
points of the other positive roots and are a non-zero multiple of the parameter on their own. -/
structure IsSimpleCoordinates (a : ι → LoopGroup k H k → LaurentSeries k) : Prop where
  /-- The coordinates are additive on `N`. -/
  map_mul : ∀ j ∈ b.support, ∀ g ∈ D.loopUnipotent b, ∀ h ∈ D.loopUnipotent b,
    a j (g * h) = a j g + a j h
  /-- They vanish on the other positive roots. -/
  map_x : ∀ j ∈ b.support, ∀ i, b.IsPos i → i ≠ j → ∀ r, a j (D.x i r) = 0
  /-- They are a multiple of the parameter on their own root. -/
  exists_map_x : ∀ j ∈ b.support, ∃ e : k, e ≠ 0 ∧ ∀ r, a j (D.x j r) = algebraMap k _ e * r

namespace IsSimpleCoordinates

variable {D b} {a : ι → LoopGroup k H k → LaurentSeries k} (ha : D.IsSimpleCoordinates b a)
  {j : ι} (hj : j ∈ b.support)
include ha hj

/-- The coordinate vanishes at the unit. -/
theorem map_one : a j 1 = 0 := by
  simpa using ha.map_mul j hj 1 (one_mem _) 1 (one_mem _)

/-- The coordinate of a root vanishes on the points of the other positive roots. -/
theorem map_unipotentRest {u : LoopGroup k H k} (hu : u ∈ D.unipotentRest b j) : a j u = 0 := by
  induction hu using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨i, hi, hij, r, rfl⟩ := hu
    exact ha.map_x j hj i hi hij r
  | one => exact ha.map_one hj
  | mul u v hu hv h h' =>
    rw [ha.map_mul j hj u (D.unipotentRest_le b j hu) v (D.unipotentRest_le b j hv), h, h',
      add_zero]
  | inv u hu h =>
    have h' := ha.map_mul j hj u (D.unipotentRest_le b j hu) u⁻¹
      (inv_mem (D.unipotentRest_le b j hu))
    rw [mul_inv_cancel, ha.map_one hj, h, zero_add] at h'
    exact h'.symm

/-- The coordinate of a loop written as a point of the other positive roots and a simple root
point. -/
theorem exists_map_mul_x : ∃ e : k, e ≠ 0 ∧ ∀ u ∈ D.unipotentRest b j, ∀ r,
    a j (u * D.x j r) = algebraMap k _ e * r := by
  obtain ⟨e, he, hx⟩ := ha.exists_map_x j hj
  refine ⟨e, he, fun u hu r => ?_⟩
  rw [ha.map_mul j hj u (D.unipotentRest_le b j hu) _
    (D.x_mem_loopUnipotent b (b.isPos_of_mem_support hj) r), ha.map_unipotentRest hj hu, hx,
    zero_add]

variable [Infinite k] [D.P.IsReduced]

/-- **Torus loops rescale the coordinates by the simple roots.** -/
theorem conj (t : Multiplicative X →* LaurentSeries k) {n : LoopGroup k H k}
    (hn : n ∈ D.loopUnipotent b) :
    a j (D.tor t * n * (D.tor t)⁻¹) = t (ofAdd (D.P.root j)) * a j n := by
  obtain ⟨u, hu, r, rfl⟩ := D.exists_mul_x_of_mem_loopUnipotent b hj hn
  obtain ⟨e, -, he⟩ := ha.exists_map_mul_x hj
  have hu' : D.tor t * u * (D.tor t)⁻¹ ∈ D.unipotentRest b j := by
    refine (Subgroup.closure_le ((D.unipotentRest b j).comap
      (MulAut.conj (D.tor t)).toMonoidHom)).2 ?_ hu
    rintro _ ⟨i, hi, hij, q, rfl⟩
    change D.tor t * D.x i q * (D.tor t)⁻¹ ∈ D.unipotentRest b j
    rw [D.tor_x]
    exact Subgroup.subset_closure ⟨i, hi, hij, _, rfl⟩
  have h : D.tor t * (u * D.x j r) * (D.tor t)⁻¹ =
      D.tor t * u * (D.tor t)⁻¹ * (D.tor t * D.x j r * (D.tor t)⁻¹) := by group
  rw [h, D.tor_x, he _ hu', he _ hu, mul_left_comm]

end IsSimpleCoordinates

end HopfAlgebra.CellDatum
