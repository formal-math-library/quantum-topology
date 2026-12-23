/-
Points of parabolic subgroups of a split reductive group.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.BigCellOpen
import Canon.Lemmas.StatementNotions.GenusOne.FlagPoint
import Canon.Lemmas.StatementNotions.GenusOne.ParabolicCharacter

/-!
# Parabolic subgroups

Lemmas only.  The torus, the positive root points and those whose roots are orthogonal to a weight
generate a subgroup.  It keeps the line of a highest weight vector of this weight, and functions of
dominant weight that are orthogonal to the same roots are characters of it.

## Main definitions

* `HopfAlgebra.CellDatum.parabolic`: the subgroup.
* `HopfAlgebra.CellDatum.IsParabolicCharacter`: functions of dominant weight.
* `HopfAlgebra.WeightRep.lineStabilizer`: the points that keep the line of a basis vector.
* `HopfAlgebra.CellDatum.rootProd`: products of root points.

## Main results

* `HopfAlgebra.CellDatum.IsParabolicCharacter.apply_mul`: functions of dominant weight are
  multiplicative on the parabolic subgroup.
* `HopfAlgebra.CellDatum.parabolic_le_lineStabilizer`: the parabolic subgroup keeps the line of a
  highest weight vector.
-/

noncomputable section

open Multiplicative (ofAdd)
open RootPairing

universe u

namespace HopfAlgebra

/-- The points that keep the line of the basis vector `q`. -/
def WeightRep.lineStabilizer {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {X : Type*}
    [AddCommGroup X] {T : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ} (V : WeightRep T n) (q : Fin n)
    (A : Type*) [CommRing A] [Algebra k A] : Subgroup (Points k H A) where
  carrier := {g | ∀ p ≠ q, V.mat g p q = 0}
  one_mem' p hp := by rw [V.mat_one, Matrix.one_apply_ne hp]
  mul_mem' {g g'} hg hg' p hp := by
    rw [V.mat_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    obtain rfl | hr := eq_or_ne r q
    · rw [hg p hp, zero_mul]
    · rw [hg' r hr, mul_zero]
  inv_mem' {g} hg p hp := by
    have h (p : Fin n) : V.mat g⁻¹ p q * V.mat g q q = (1 : Matrix (Fin n) (Fin n) A) p q := by
      rw [← V.mat_inv_mul g, Matrix.mul_apply, Finset.sum_eq_single q
        (fun r _ hr => by rw [hg r hr, mul_zero]) fun h => absurd (Finset.mem_univ q) h]
    have h1 := h q
    rw [Matrix.one_apply_eq] at h1
    have h2 := h p
    rw [Matrix.one_apply_ne hp] at h2
    rw [← mul_one (V.mat g⁻¹ p q), ← h1, mul_left_comm, h2, mul_zero]

/-- Points that keep the line of a basis vector multiply its coordinates. -/
theorem WeightRep.mat_mul_of_mem_lineStabilizer {k H : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] {X : Type*} [AddCommGroup X] {T : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ}
    {V : WeightRep T n} {q : Fin n} {A : Type*} [CommRing A] [Algebra k A] (u : Points k H A)
    {v : Points k H A} (hv : v ∈ V.lineStabilizer q A) (p : Fin n) :
    V.mat (u * v) p q = V.mat u p q * V.mat v q q := by
  rw [V.mat_mul, Matrix.mul_apply, Finset.sum_eq_single q (fun r _ hr => by rw [hv r hr, mul_zero])
    fun h => absurd (Finset.mem_univ q) h]

namespace CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type u}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)

section Products

variable {A : Type*} [CommRing A] [Algebra k A]

/-- The product of the root points of a list of roots with the coordinates `a`. -/
def rootProd (l : List ι) (a : ι → A) : Points k H A :=
  (l.map fun i => D.x i (a i)).prod

/-- Products of root points are natural. -/
theorem map_rootProd {B : Type*} [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) (l : List ι)
    (a : ι → A) : pointsMap k H φ (D.rootProd l a) = D.rootProd l fun i => φ (a i) := by
  rw [rootProd, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ => D.map_x φ i (a i))

theorem rootProd_congr {l : List ι} {a a' : ι → A} (h : ∀ i ∈ l, a i = a' i) :
    D.rootProd l a = D.rootProd l a' :=
  congrArg List.prod (List.map_congr_left fun i hi => by rw [h i hi])

end Products

variable (b : D.P.Base) (μ : X)

/-- The subgroup of the points that the torus, the positive root points and those orthogonal to `μ`
generate. -/
def parabolic (A : Type*) [CommRing A] [Algebra k A] : Subgroup (Points k H A) :=
  Subgroup.closure (Set.range (fun t : Multiplicative X →* A => D.tor t) ∪
    {g | ∃ i, (b.IsPos i ∨ D.P.coroot' i μ = 0) ∧ ∃ c : A, D.x i c = g})

/-- The parabolic subgroup contains the Borel subgroup. -/
theorem borel_le_parabolic (A : Type*) [CommRing A] [Algebra k A] :
    D.borel b A ≤ D.parabolic b μ A :=
  Subgroup.closure_mono (Set.union_subset_union_right _ fun _ ⟨i, hi, h⟩ => ⟨i, .inl hi, h⟩)

/-- A function with the value one at the unit that the torus multiplies by `μ`, and that the
positive root points and those orthogonal to `μ` do not change. -/
def IsParabolicCharacter (d : H) : Prop :=
  Coalgebra.counit (R := k) d = 1 ∧ ∀ {A : Type u} [CommRing A] [Algebra k A] (g : Points k H A),
    (∀ t, (g * D.tor t).toAlgHom d = g.toAlgHom d * t (ofAdd μ)) ∧
    ∀ i c, b.IsPos i ∨ D.P.coroot' i μ = 0 → (g * D.x i c).toAlgHom d = g.toAlgHom d

variable {D b μ}

/-- Products of root points of the parabolic subgroup. -/
theorem rootProd_mem_parabolic {A : Type*} [CommRing A] [Algebra k A] {l : List ι}
    (hl : ∀ i ∈ l, b.IsPos i ∨ D.P.coroot' i μ = 0) (a : ι → A) :
    D.rootProd l a ∈ D.parabolic b μ A :=
  list_prod_mem fun g hg => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
    exact Subgroup.subset_closure (Or.inr ⟨i, hl i hi, a i, rfl⟩)

namespace IsParabolicCharacter

variable {d : H} (hd : D.IsParabolicCharacter b μ d) {A : Type u} [CommRing A] [Algebra k A]

include hd

theorem apply_one : (1 : Points k H A).toAlgHom d = 1 := by
  rw [Points.toAlgHom_one_apply, hd.1, map_one]

/-- A function of dominant weight is multiplicative on the parabolic subgroup. -/
theorem apply_mul (g : Points k H A) {p : Points k H A} (hp : p ∈ D.parabolic b μ A) :
    (g * p).toAlgHom d = g.toAlgHom d * p.toAlgHom d := by
  have h1 := hd.apply_one (A := A)
  induction hp using Subgroup.closure_induction generalizing g with
  | mem p hp =>
    obtain ⟨t, rfl⟩ | ⟨i, hi, c, rfl⟩ := hp
    · have h2 := (hd.2 1).1 t
      rw [one_mul, h1, one_mul] at h2
      rw [(hd.2 g).1 t, h2]
    · have h2 := (hd.2 1).2 i c hi
      rw [one_mul, h1] at h2
      rw [(hd.2 g).2 i c hi, h2, mul_one]
  | one => rw [mul_one, h1, mul_one]
  | mul p p' _ _ hp hp' => rw [← mul_assoc, hp', hp, hp' p, mul_assoc]
  | inv p _ hp =>
    have h2 := hp (g * p⁻¹)
    have h3 := hp p⁻¹
    rw [inv_mul_cancel, h1] at h3
    rw [inv_mul_cancel_right] at h2
    rw [h2, mul_assoc, mul_comm (p.toAlgHom d), ← h3, mul_one]

/-- Functions of dominant weight do not see conjugation in the parabolic subgroup. -/
theorem apply_conj {p y : Points k H A} (hp : p ∈ D.parabolic b μ A) (hy : y ∈ D.parabolic b μ A) :
    (p * y * p⁻¹).toAlgHom d = y.toAlgHom d := by
  have h1 := hd.apply_mul p (inv_mem hp)
  rw [mul_inv_cancel, hd.apply_one] at h1
  rw [hd.apply_mul _ (inv_mem hp), hd.apply_mul _ hy, mul_right_comm, ← h1, one_mul]

/-- Root points of the parabolic subgroup do not change a function of dominant weight. -/
theorem apply_mul_rootProd (g : Points k H A) {l : List ι}
    (hl : ∀ i ∈ l, b.IsPos i ∨ D.P.coroot' i μ = 0) (a : ι → A) :
    (g * D.rootProd l a).toAlgHom d = g.toAlgHom d := by
  induction l generalizing g with
  | nil => rw [rootProd, List.map_nil, List.prod_nil, mul_one]
  | cons i l ih =>
    rw [rootProd, List.map_cons, List.prod_cons, ← mul_assoc]
    exact (ih _ fun i hi => hl i (List.mem_cons_of_mem _ hi)).trans
      ((hd.2 g).2 i _ (hl i List.mem_cons_self))

end IsParabolicCharacter

variable [CharZero k] {F : RootDecomposition D.torus D.P} (hF : D.root = F.rootCurve) {n : ℕ}
  {V : WeightRep D.torus n} {q : Fin n} (hq : ∀ i, b.IsPos i → ∀ p, F.rootMat V i p q = 0)

include hF hq

/-- Positive root points fix a highest weight vector. -/
theorem mat_x_column {i : ι} (hi : b.IsPos i) {A : Type*} [CommRing A] [Algebra k A] (c : A)
    (p : Fin n) : V.mat (D.x i c) p q = if p = q then 1 else 0 := by
  have h : D.root i (V.c p q) = Polynomial.C (if p = q then 1 else 0) := by
    ext l
    rw [hF, F.coeff_rootCurve_c, Polynomial.coeff_C]
    obtain rfl | hl := l.eq_zero_or_pos
    · simp [Matrix.one_apply]
    · rw [if_neg hl.ne', ← Nat.sub_add_cancel hl, pow_succ, Matrix.mul_apply,
        Finset.sum_eq_zero fun r _ => by rw [hq i hi r, mul_zero], mul_zero]
  change Polynomial.aeval c (D.root i (V.c p q)) = _
  rw [h, Polynomial.aeval_C]
  split_ifs <;> simp

/-- Root points that are orthogonal to the weight fix a highest weight vector, too. -/
theorem mat_x_column_of_orthogonal {i : ι} (hi : b.IsPos i ∨ D.P.coroot' i (V.χ q) = 0) {A : Type u}
    [CommRing A] [Algebra k A] (c : A) (p : Fin n) :
    V.mat (D.x i c) p q = if p = q then 1 else 0 := by
  by_cases hp : b.IsPos i
  · exact mat_x_column hF hq hp c p
  have hopp : b.IsPos (D.opp i) := (Base.IsPos.neg_iff_not b i).2 hp
  have h := D.apply_mul_x_eq (d := V.c p q) (hi.resolve_left hp) (fun {A _ _} g => ⟨fun t => ?_,
    fun c => ?_⟩) 1 c
  · rw [one_mul] at h
    refine h.trans ?_
    have := congrFun (congrFun (V.mat_one (R := A)) p) q
    rw [Matrix.one_apply] at this
    exact this
  · have := congrFun (congrFun (V.mat_mul g (D.tor t)) p) q
    rw [V.mat_tor, Matrix.mul_diagonal] at this
    exact this
  · have := congrFun (congrFun (V.mat_mul g (D.x (D.opp i) c)) p) q
    rw [Matrix.mul_apply] at this
    simp only [mat_x_column hF hq hopp, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at this
    exact this

/-- The parabolic subgroup keeps the line of a highest weight vector. -/
theorem parabolic_le_lineStabilizer (A : Type u) [CommRing A] [Algebra k A] :
    D.parabolic b (V.χ q) A ≤ V.lineStabilizer q A := by
  rw [parabolic, Subgroup.closure_le]
  rintro _ (⟨t, rfl⟩ | ⟨i, hi, c, rfl⟩) p hp
  · rw [V.mat_tor, Matrix.diagonal_apply_ne _ hp]
  · rw [mat_x_column_of_orthogonal hF hq hi, if_neg hp]

end CellDatum

end HopfAlgebra

end
