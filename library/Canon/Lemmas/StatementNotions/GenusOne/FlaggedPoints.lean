/-
Points of a Borel subgroup over an algebra and their matrices.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Triangular
import Canon.Lemmas.StatementNotions.GenusOne.TwoFlags

/-!
# Points of a Borel subgroup

Lemmas only.  The points of a split reductive group over an algebra that the torus and the positive
root points generate have triangular matrices in a weight basis, with the values of the weights at a
point of the torus on the diagonal.

## Main definitions

* `HopfAlgebra.CellDatum.borel`: the points of the Borel subgroup.
* `HopfAlgebra.WeightRep.IsFlagged`: the shape of their matrices.

## Main results

* `HopfAlgebra.WeightRep.exists_isFlagged`
-/

noncomputable section

open Multiplicative (ofAdd)
open StatementNotions.GenusOne

universe u

namespace HopfAlgebra

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y]

/-- The points over an algebra that the torus and the positive root points generate. -/
def CellDatum.borel (D : CellDatum k H ι X Y) (b : D.P.Base) (R : Type*) [CommRing R]
    [Algebra k R] : Subgroup (Points k H R) :=
  Subgroup.closure (Set.range (fun t : Multiplicative X →* R => D.tor t) ∪
    {g | ∃ i, b.IsPos i ∧ ∃ c : R, D.x i c = g})

namespace WeightRep

variable {D : CellDatum k H ι X Y} {n : ℕ} (V : WeightRep D.torus n) {r : Y}

/-- The matrix of a point keeps the flag of a cocharacter and has the diagonal of a torus point. -/
def IsFlagged (r : Y) {R : Type*} [CommRing R] [Algebra k R] (p : Points k H R)
    (t : Multiplicative X →* R) : Prop :=
  V.mat p ∈ flagAlgebra R (V.exps r) ∧ ∀ i, V.mat p i i = t (ofAdd (V.χ i))

variable {V} {R : Type u} [CommRing R] [Algebra k R]

/-- Products of flagged points are flagged. -/
theorem IsFlagged.mul {p q : Points k H R} {s t : Multiplicative X →* R} (hp : V.IsFlagged r p s)
    (hq : V.IsFlagged r q t) : V.IsFlagged r (p * q) (s * t) := by
  rw [IsFlagged, mat_mul]
  refine ⟨mul_mem hp.1 hq.1, fun i => ?_⟩
  rw [mul_apply_self_of_mem hp.1 hq.1, hp.2, hq.2, MonoidHom.mul_apply]

/-- Torus points are flagged. -/
theorem isFlagged_tor (t : Multiplicative X →* R) : V.IsFlagged r (D.tor t) t := by
  rw [IsFlagged, mat_tor]
  exact ⟨fun i j hij _ => Matrix.diagonal_apply_ne _ hij, fun i => Matrix.diagonal_apply_eq _ i⟩

variable [NeZero (2 : k)]

/-- The points of a root on which the cocharacter is positive are flagged. -/
theorem isFlagged_x_of_pos {i : ι} (hi : 0 < D.P.root' i r) (c : R) :
    V.IsFlagged r (D.x i c) 1 := by
  have h (l m : Fin n) (hlm : V.exps r l ≤ V.exps r m) :
      V.mat (D.x i c) l m = if l = m then 1 else 0 := by
    obtain ⟨P, hP, hsupp, h0⟩ := V.exists_mat_x i l m
    have hC : P = Polynomial.C (if l = m then 1 else 0) := by
      ext p
      rw [Polynomial.coeff_C]
      obtain rfl | hp := Nat.eq_zero_or_pos p
      · rw [if_pos rfl, h0]
      · rw [if_neg hp.ne']
        by_contra hne
        have h1 := V.exps_sub_eq (hsupp p hne) r
        have h2 : (0 : ℤ) < p * D.P.root' i r := mul_pos (by exact_mod_cast hp) hi
        omega
    rw [hP, hC, Polynomial.aeval_C]
    split_ifs
    exacts [map_one _, map_zero _]
  exact ⟨fun l m hlm h' => (h l m h').trans (if_neg hlm),
    fun l => (h l l le_rfl).trans (if_pos rfl)⟩

variable {b : D.P.Base} (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r)

include hr

/-- Positive root points are flagged. -/
theorem isFlagged_x {i : ι} (hi : b.IsPos i) (c : R) : V.IsFlagged r (D.x i c) 1 :=
  isFlagged_x_of_pos (hr i hi) c

/-- **The points of the Borel subgroup are flagged.** -/
theorem exists_isFlagged {p : Points k H R} (hp : p ∈ D.borel b R) : ∃ t, V.IsFlagged r p t := by
  induction hp using Subgroup.closure_induction'' with
  | mem p h =>
    obtain ⟨t, rfl⟩ | ⟨i, hi, c, rfl⟩ := h
    exacts [⟨t, isFlagged_tor t⟩, ⟨1, isFlagged_x hr hi c⟩]
  | inv_mem p h =>
    obtain ⟨t, rfl⟩ | ⟨i, hi, c, rfl⟩ := h
    · refine ⟨(Units.coeHom R).comp t.toHomUnits⁻¹, ?_⟩
      rw [show (D.tor t)⁻¹ = D.tor ((Units.coeHom R).comp t.toHomUnits⁻¹) from
        inv_eq_of_mul_eq_one_right ?_]
      · exact isFlagged_tor _
      · rw [CellDatum.tor, CellDatum.tor, ← torusPoint_mul, ← torusPoint_one D.torus]
        exact congrArg _ (MonoidHom.ext fun x => Units.mul_inv (t.toHomUnits x))
    · rw [D.x_inv]
      exact ⟨1, isFlagged_x hr hi _⟩
  | one =>
    have h : D.tor (1 : Multiplicative X →* R) = 1 := torusPoint_one D.torus
    exact ⟨1, h ▸ isFlagged_tor 1⟩
  | mul p q _ _ hp hq =>
    obtain ⟨s, hs⟩ := hp
    obtain ⟨t, ht⟩ := hq
    exact ⟨s * t, hs.mul ht⟩

end WeightRep

end HopfAlgebra

end
