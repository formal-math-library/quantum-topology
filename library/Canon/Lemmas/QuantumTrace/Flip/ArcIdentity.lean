/-
The exchange step of the naturality of the quantum trace on the vertical arcs of the square.
-/
import Canon.Lemmas.QuantumTrace.Flip.ArcClass
import Canon.Lemmas.QuantumTrace.Flip.ArcValues
import Canon.Lemmas.QuantumTrace.Flip.FlipFormula

/-!
# The exchange step of the naturality of the quantum trace: the arcs of the square

Let `lam` be a smooth ideal triangulation in which two different sides carry the same edge only
if they are the two sides of the diagonal `i` of the square of two faces `f₁ ≠ f₂`, with the
sides `i, a, b` and `i, c, d`, and let `lam'` be its straight diagonal exchange, with the faces
`(i, b, c)` and `(i, d, a)`.  A vertical arc from the edge `a` to one of the edges `b`, `c`, `d`
has one class for each pair of states
(`Surface.IdealTriangulation.IsSmooth.coarseStatedSkein_mk_eq_of_squareArc`), so the quantum
traces of `lam` and of `lam'` on it are their values on any arc of the same kind: an arc around
a corner of a face, with the value of the Elementary Cases
(`Skein.IsQuantumTrace.exists_isVerticalArc_coe_apply_eq_cornerValue`), or an arc which crosses
the diagonal once, with the value given by the State Sum Property
(`Skein.IsQuantumTrace.exists_isVerticalArc_coe_apply_eq_crossValue`).  This file compares these
values through the flip formula (`Skein.ChekhovFock.flipFormula`).

## Main statements

* `Skein.IsQuantumTrace.flipFormula_crossValue_eq_cornerValue`,
  `Skein.IsQuantumTrace.flipFormula_crossValue_eq_crossValue`,
  `Skein.IsQuantumTrace.flipFormula_cornerValue_eq_crossValue`: the flip formula sends the value
  after the exchange of an arc from `a` to `b`, to `c`, to `d` to its value before the exchange.
* `Skein.IsQuantumTrace.flipFormula_apply_mk_of_isVerticalArc`: the flip formula sends the
  quantum trace of `lam'` of a vertical arc from `a` to `b`, `c` or `d` to the quantum trace of
  `lam`.
-/

open scoped Manifold ContDiff
open MulOpposite

universe u v t

namespace Surface

variable {F E : Type*} {side : F → Fin 3 → E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- When two different sides carry the same edge only if they are the two sides of the diagonal
of a square, the diagonal is a side at two places only and the four other sides of the square
lie on four different edges. -/
theorem side_ne_of_forall_side_eq (hf : f₁ ≠ f₂)
    (hbase : ∀ p q : F × Fin 3, side p.1 p.2 = side q.1 q.2 → p = q ∨
      (p = (f₁, k₁) ∧ q = (f₂, k₂)) ∨ (p = (f₂, k₂) ∧ q = (f₁, k₁))) :
    (∀ f k, side f k = side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂)) ∧
      side f₁ (k₁ + 1) ≠ side f₁ (k₁ + 2) ∧ side f₁ (k₁ + 1) ≠ side f₂ (k₂ + 1) ∧
      side f₁ (k₁ + 1) ≠ side f₂ (k₂ + 2) ∧ side f₁ (k₁ + 2) ≠ side f₂ (k₂ + 1) ∧
      side f₁ (k₁ + 2) ≠ side f₂ (k₂ + 2) ∧ side f₂ (k₂ + 1) ≠ side f₂ (k₂ + 2) := by
  have key : ∀ p q : F × Fin 3, p ≠ q → p ≠ (f₁, k₁) → p ≠ (f₂, k₂) →
      side p.1 p.2 ≠ side q.1 q.2 := fun p q hpq h1 h2 e => by
    rcases hbase p q e with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact hpq h
    · exact h1 h
    · exact h2 h
  have hff : ∀ k l : Fin 3, ((f₁, k) : F × Fin 3) ≠ (f₂, l) := fun k l e =>
    hf (congrArg Prod.fst e)
  have hk : ∀ {f : F} {k l : Fin 3}, k ≠ l → ((f, k) : F × Fin 3) ≠ (f, l) := fun hkl e =>
    hkl (congrArg Prod.snd e)
  refine ⟨fun f k hfk => ?_,
    key (f₁, k₁ + 1) (f₁, k₁ + 2) (hk (fin_three_add_two_ne_add_one k₁).symm)
      (hk (fin_three_add_one_ne k₁)) (hff _ _),
    key (f₁, k₁ + 1) (f₂, k₂ + 1) (hff _ _) (hk (fin_three_add_one_ne k₁)) (hff _ _),
    key (f₁, k₁ + 1) (f₂, k₂ + 2) (hff _ _) (hk (fin_three_add_one_ne k₁)) (hff _ _),
    key (f₁, k₁ + 2) (f₂, k₂ + 1) (hff _ _) (hk (fin_three_add_two_ne k₁)) (hff _ _),
    key (f₁, k₁ + 2) (f₂, k₂ + 2) (hff _ _) (hk (fin_three_add_two_ne k₁)) (hff _ _),
    key (f₂, k₂ + 1) (f₂, k₂ + 2) (hk (fin_three_add_two_ne_add_one k₂).symm) (hff _ _).symm
      (hk (fin_three_add_one_ne k₂))⟩
  rcases hbase (f, k) (f₁, k₁) hfk with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl (Prod.mk.inj h)
  · exact Or.inl (Prod.mk.inj h)
  · exact Or.inr (Prod.mk.inj h)

/-- After the exchange of a diagonal, two different sides carry the same edge only if they are
the two sides of the diagonal, if this held before the exchange. -/
theorem flipSide_eq_imp_of_forall_side_eq [DecidableEq F] (hf : f₁ ≠ f₂)
    (hbase : ∀ p q : F × Fin 3, side p.1 p.2 = side q.1 q.2 → p = q ∨
      (p = (f₁, k₁) ∧ q = (f₂, k₂)) ∨ (p = (f₂, k₂) ∧ q = (f₁, k₁))) (p q : F × Fin 3)
    (h : flipSide side f₁ k₁ f₂ k₂ p.1 p.2 = flipSide side f₁ k₁ f₂ k₂ q.1 q.2) :
    p = q ∨ (p = (f₁, k₁) ∧ q = (f₂, k₂)) ∨ (p = (f₂, k₂) ∧ q = (f₁, k₁)) := by
  have hff : ∀ k l : Fin 3, ((f₁, k) : F × Fin 3) ≠ (f₂, l) := fun k l e =>
    hf (congrArg Prod.fst e)
  have hk : ∀ {f : F} {k l : Fin 3}, k ≠ l → ((f, k) : F × Fin 3) ≠ (f, l) := fun hkl e =>
    hkl (congrArg Prod.snd e)
  have p1 : DiagonalExchange.perm f₁ k₁ f₂ k₂ (f₁, k₁) = (f₁, k₁) :=
    DiagonalExchange.perm_of_ne k₁ k₂ (hk (fin_three_add_one_ne k₁).symm)
      (hk (fin_three_add_two_ne k₁).symm) (hff _ _) (hff _ _)
  have p2 : DiagonalExchange.perm f₁ k₁ f₂ k₂ (f₂, k₂) = (f₂, k₂) :=
    DiagonalExchange.perm_of_ne k₁ k₂ (hff _ _).symm (hff _ _).symm
      (hk (fin_three_add_one_ne k₂).symm) (hk (fin_three_add_two_ne k₂).symm)
  rw [DiagonalExchange.flipSide_eq k₁ k₂ side hf p, DiagonalExchange.flipSide_eq k₁ k₂ side hf q]
    at h
  rcases hbase _ _ h with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Or.inl ((DiagonalExchange.perm f₁ k₁ f₂ k₂).injective e)
  · exact Or.inr (Or.inl ⟨(DiagonalExchange.perm f₁ k₁ f₂ k₂).injective (e1.trans p1.symm),
      (DiagonalExchange.perm f₁ k₁ f₂ k₂).injective (e2.trans p2.symm)⟩)
  · exact Or.inr (Or.inr ⟨(DiagonalExchange.perm f₁ k₁ f₂ k₂).injective (e1.trans p2.symm),
      (DiagonalExchange.perm f₁ k₁ f₂ k₂).injective (e2.trans p1.symm)⟩)

end Surface

namespace Skein

namespace IsQuantumTrace

open ChekhovFock QuantumTorus Surface

section Algebra

variable {F E : Type*} [Fintype F] [DecidableEq F] [DecidableEq E] {R : Type*} [CommRing R]
  [IsDomain R] (w : Rˣ) {side : F → Fin 3 → E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}

variable (hf : f₁ ≠ f₂) (h₁₂ : side f₁ k₁ = side f₂ k₂)
  (hbase : ∀ p q : F × Fin 3, side p.1 p.2 = side q.1 q.2 → p = q ∨
    (p = (f₁, k₁) ∧ q = (f₂, k₂)) ∨ (p = (f₂, k₂) ∧ q = (f₁, k₁)))
include hf h₁₂ hbase

/-- **The flip formula on the arcs from `a` to `b`.**  In a square with diagonal `i`, whose
faces are `(i, a, b)` and `(i, c, d)` before the exchange of the diagonal and `(i, b, c)` and
`(i, d, a)` after it, the flip formula sends the value of an arc from `a` to `b` after the
exchange, where it crosses the diagonal, to its value before the exchange, where it goes around
a corner. -/
theorem flipFormula_crossValue_eq_cornerValue (ε₁ ε₂ : ℤˣ) :
    flipFormula w side (flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂
        (crossValue w (flipSide side f₁ k₁ f₂ k₂) f₂ k₂ false f₁ k₁ true ε₁ ε₂) =
      toFractionField w (edgeForm side) (cornerValue w side f₁ (k₁ + 1) ε₂ ε₁) := by
  obtain ⟨hi, hne⟩ := side_ne_of_forall_side_eq hf hbase
  have e1 : flipSide side f₁ k₁ f₂ k₂ f₂ (k₂ + 2) = side f₁ (k₁ + 1) :=
    flipSide_snd_add_two side f₁ k₁ f₂ k₂ hf
  have e2 : flipSide side f₁ k₁ f₂ k₂ f₂ k₂ = side f₁ k₁ :=
    (flipSide_snd side f₁ k₁ f₂ k₂ hf).trans h₁₂.symm
  have e3 : flipSide side f₁ k₁ f₂ k₂ f₁ (k₁ + 1) = side f₁ (k₁ + 2) :=
    flipSide_fst_add_one side f₁ k₁ f₂ k₂ hf
  have h1 : (1 : ℤˣ) ≠ -1 := by decide
  have h2 : (-1 : ℤˣ) ≠ 1 := by decide
  rw [crossValue_eq_add, cornerValue_eq_ite, fin_three_add_one_add_one]
  rcases Int.units_eq_one_or ε₁ with rfl | rfl <;> rcases Int.units_eq_one_or ε₂ with rfl | rfl
  · have h := flipFormula_arc_ab_pos_pos (R := R) w side (flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂
      hf hi rfl rfl rfl rfl rfl hne
    simpa [h1, h2, e1, e2, e3, add_comm] using h
  · simp [h1, h2]
  · have h := flipFormula_arc_ab_neg_pos (R := R) w side (flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂
      hf h₁₂ hi rfl rfl rfl rfl rfl hne
    simpa [h1, h2, e1, e2, e3, add_comm] using h
  · have h := flipFormula_arc_ab_neg_neg (R := R) w side (flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂
      hf hi rfl rfl rfl rfl rfl hne
    simpa [h1, h2, e1, e2, e3, add_comm] using h

/-- **The flip formula on the arcs from `a` to `c`.**  In a square with diagonal `i`, whose
faces are `(i, a, b)` and `(i, c, d)` before the exchange of the diagonal and `(i, b, c)` and
`(i, d, a)` after it, the flip formula sends the value of an arc from `a` to `c` after the
exchange to its value before the exchange; the arc crosses the diagonal in both. -/
theorem flipFormula_crossValue_eq_crossValue (ε₁ ε₂ : ℤˣ) :
    flipFormula w side (flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂
        (crossValue w (flipSide side f₁ k₁ f₂ k₂) f₂ k₂ false f₁ k₁ false ε₁ ε₂) =
      toFractionField w (edgeForm side) (crossValue w side f₁ k₁ true f₂ k₂ true ε₁ ε₂) := by
  obtain ⟨hi, hne⟩ := side_ne_of_forall_side_eq hf hbase
  have e1 : flipSide side f₁ k₁ f₂ k₂ f₂ (k₂ + 2) = side f₁ (k₁ + 1) :=
    flipSide_snd_add_two side f₁ k₁ f₂ k₂ hf
  have e2 : flipSide side f₁ k₁ f₂ k₂ f₂ k₂ = side f₁ k₁ :=
    (flipSide_snd side f₁ k₁ f₂ k₂ hf).trans h₁₂.symm
  have e3 : flipSide side f₁ k₁ f₂ k₂ f₁ (k₁ + 2) = side f₂ (k₂ + 1) :=
    flipSide_fst_add_two side f₁ k₁ f₂ k₂ hf
  have h1 : (1 : ℤˣ) ≠ -1 := by decide
  have h2 : (-1 : ℤˣ) ≠ 1 := by decide
  rw [crossValue_eq_add, crossValue_eq_add]
  rcases Int.units_eq_one_or ε₁ with rfl | rfl <;> rcases Int.units_eq_one_or ε₂ with rfl | rfl
  · have h := flipFormula_arc_ac_pos_pos (R := R) w side (flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂
      hf h₁₂ hi rfl rfl rfl rfl rfl hne
    simpa [h1, h2, e1, e2, e3] using h
  · have h := flipFormula_arc_ac_pos_neg (R := R) w side (flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂
      hf hi rfl rfl rfl rfl rfl hne
    simpa [h1, h2, e1, e2, e3] using h
  · have h := flipFormula_arc_ac_neg_pos (R := R) w side (flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂
      hf hi rfl rfl rfl rfl rfl hne
    simpa [h1, h2, e1, e2, e3] using h
  · have h := flipFormula_arc_ac_neg_neg (R := R) w side (flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂
      hf h₁₂ hi rfl rfl rfl rfl rfl hne
    simpa [h1, h2, e1, e2, e3] using h

/-- **The flip formula on the arcs from `a` to `d`.**  In a square with diagonal `i`, whose
faces are `(i, a, b)` and `(i, c, d)` before the exchange of the diagonal and `(i, b, c)` and
`(i, d, a)` after it, the flip formula sends the value of an arc from `a` to `d` after the
exchange, where it goes around a corner, to its value before the exchange, where it crosses the
diagonal. -/
theorem flipFormula_cornerValue_eq_crossValue (ε₁ ε₂ : ℤˣ) :
    flipFormula w side (flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂
        (cornerValue w (flipSide side f₁ k₁ f₂ k₂) f₂ (k₂ + 1) ε₁ ε₂) =
      toFractionField w (edgeForm side) (crossValue w side f₁ k₁ true f₂ k₂ false ε₁ ε₂) := by
  obtain ⟨hi, hne⟩ := side_ne_of_forall_side_eq hf hbase
  have e1 : flipSide side f₁ k₁ f₂ k₂ f₂ (k₂ + 2) = side f₁ (k₁ + 1) :=
    flipSide_snd_add_two side f₁ k₁ f₂ k₂ hf
  have e3 : flipSide side f₁ k₁ f₂ k₂ f₂ (k₂ + 1) = side f₂ (k₂ + 2) :=
    flipSide_snd_add_one side f₁ k₁ f₂ k₂ hf
  have h1 : (1 : ℤˣ) ≠ -1 := by decide
  have h2 : (-1 : ℤˣ) ≠ 1 := by decide
  rw [crossValue_eq_add, cornerValue_eq_ite, fin_three_add_one_add_one]
  rcases Int.units_eq_one_or ε₁ with rfl | rfl <;> rcases Int.units_eq_one_or ε₂ with rfl | rfl
  · have h := flipFormula_arc_ad_pos_pos (R := R) w side (flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂
      hf hi rfl rfl rfl rfl rfl hne
    simpa [h1, h2, e1, e3] using h
  · have h := flipFormula_arc_ad_pos_neg (R := R) w side (flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂
      hf h₁₂ hi rfl rfl rfl rfl rfl hne
    simpa [h1, h2, e1, e3] using h
  · simp [h1, h2]
  · have h := flipFormula_arc_ad_neg_neg (R := R) w side (flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂
      hf hi rfl rfl rfl rfl rfl hne
    simpa [h1, h2, e1, e3] using h

end Algebra

section Arcs

open Surface.IdealTriangulation

variable {R : Type*} [CommRing R] [IsDomain R] {w : Rˣ}
  {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))}
  {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} [Fintype F]
  [DecidableEq F] {E : Type t} [DecidableEq E] {lam : IdealTriangulation S F E} {f₁ f₂ : F}
  {k₁ k₂ : Fin 3}

/-- **The flip formula and the quantum traces on the arcs of the square.**  Let `lam` be a
smooth ideal triangulation in which two different sides carry the same edge only if they are the
two sides of the diagonal of the square of the faces `f₁ ≠ f₂`, and whose straight diagonal
exchange `lam'` in this square is smooth.  Then for every vertical arc `K` from the edge of the
side `k₁ + 1` of `f₁` to one of the three other outer edges of the square, the flip formula of
the square sends the quantum trace of `lam'` of the class of `K` to the quantum trace of `lam`
of that class, read as a fraction. -/
theorem flipFormula_apply_mk_of_isVerticalArc (hTr : IsQuantumTrace w Tr) (hf : f₁ ≠ f₂)
    (hd : lam.side f₁ k₁ = lam.side f₂ k₂) (h : lam.IsSmooth (𝓡∂ 2) o)
    (h' : (lam.diagonalExchange hf hd).IsSmooth (𝓡∂ 2) o)
    (hbase : ∀ p q : F × Fin 3, lam.side p.1 p.2 = lam.side q.1 q.2 → p = q ∨
      (p = (f₁, k₁) ∧ q = (f₂, k₂)) ∨ (p = (f₂, k₂) ∧ q = (f₁, k₁)))
    {K : StatedSurfaceTangle (𝓡∂ 2) S} {p₁ p₂ : S × ℝ} {ε₁ ε₂ : ℤˣ}
    (hK : K.IsVerticalArc p₁ p₂ ε₁ ε₂) (hp₁ : p₁.1 ∈ lam.edgeSet (lam.side f₁ (k₁ + 1)))
    (hp₂ : p₂.1 ∈ lam.edgeSet (lam.side f₁ (k₁ + 2)) ∨
      p₂.1 ∈ lam.edgeSet (lam.side f₂ (k₂ + 1)) ∨ p₂.1 ∈ lam.edgeSet (lam.side f₂ (k₂ + 2))) :
    flipFormula w lam.side (lam.diagonalExchange hf hd).side f₁ k₁ f₂ k₂
        (Tr S o F E (lam.diagonalExchange hf hd) h' (op (CoarseStatedSkein.mk o R _ K)) :
          ChekhovFock R w (lam.diagonalExchange hf hd).side) =
      toFractionField w (edgeForm lam.side)
        (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) := by
  obtain ⟨hi, -⟩ := side_ne_of_forall_side_eq hf hbase
  obtain ⟨hai, hbi, hci, hdi, -⟩ := side_ne_diag_of_only lam.side f₁ k₁ f₂ k₂ hf hi
  have hbase' : ∀ p q : F × Fin 3,
      (lam.diagonalExchange hf hd).side p.1 p.2 = (lam.diagonalExchange hf hd).side q.1 q.2 →
      p = q ∨ (p = (f₂, k₂) ∧ q = (f₁, k₁)) ∨ (p = (f₁, k₁) ∧ q = (f₂, k₂)) := fun p q e =>
    (flipSide_eq_imp_of_forall_side_eq hf hbase p q e).imp id Or.symm
  have hd' : (lam.diagonalExchange hf hd).side f₂ k₂ = (lam.diagonalExchange hf hd).side f₁ k₁ :=
    (flipSide_snd lam.side f₁ k₁ f₂ k₂ hf).trans
      (hd.symm.trans (flipSide_fst lam.side f₁ k₁ f₂ k₂ hf).symm)
  have hedge : ∀ e, e ≠ lam.side f₁ k₁ → (lam.diagonalExchange hf hd).edgeSet e = lam.edgeSet e :=
    (lam.isDiagonalExchange_diagonalExchange hf hd).2.2.2.1
  have s1 : (lam.diagonalExchange hf hd).side f₂ (k₂ + 2) = lam.side f₁ (k₁ + 1) :=
    flipSide_snd_add_two lam.side f₁ k₁ f₂ k₂ hf
  have s2 : (lam.diagonalExchange hf hd).side f₂ (k₂ + 1) = lam.side f₂ (k₂ + 2) :=
    flipSide_snd_add_one lam.side f₁ k₁ f₂ k₂ hf
  have s3 : (lam.diagonalExchange hf hd).side f₁ (k₁ + 1) = lam.side f₁ (k₁ + 2) :=
    flipSide_fst_add_one lam.side f₁ k₁ f₂ k₂ hf
  have s4 : (lam.diagonalExchange hf hd).side f₁ (k₁ + 2) = lam.side f₂ (k₂ + 1) :=
    flipSide_fst_add_two lam.side f₁ k₁ f₂ k₂ hf
  have hclass : ∀ {e : E}, (e = lam.side f₁ (k₁ + 2) ∨ e = lam.side f₂ (k₂ + 1) ∨
      e = lam.side f₂ (k₂ + 2)) → p₂.1 ∈ lam.edgeSet e →
      ∀ {K' : StatedSurfaceTangle (𝓡∂ 2) S} {q₁ q₂ : S × ℝ}, K'.IsVerticalArc q₁ q₂ ε₁ ε₂ →
      q₁.1 ∈ lam.edgeSet (lam.side f₁ (k₁ + 1)) → q₂.1 ∈ lam.edgeSet e →
      CoarseStatedSkein.mk o R (w⁻¹ ^ 2) K = CoarseStatedSkein.mk o R (w⁻¹ ^ 2) K' :=
    fun he hp₂ _ _ _ hK' hq₁ hq₂ =>
      h.coarseStatedSkein_mk_eq_of_squareArc hf hd hbase hK hK' hp₁ hq₁ hp₂ hq₂ he R _
  rcases hp₂ with hp₂ | hp₂ | hp₂
  · -- from `a` to `b`: around a corner before the exchange, across the diagonal after it
    obtain ⟨K₀, q₁, q₂, hK₀, hq₁, hq₂, hval⟩ :=
      hTr.exists_isVerticalArc_coe_apply_eq_cornerValue h hf hd hbase ε₂ ε₁
    obtain ⟨K₁, r₁, r₂, hK₁, hr₁, hr₂, hval'⟩ :=
      hTr.exists_isVerticalArc_coe_apply_eq_crossValue h' hf.symm hd' hbase' false true ε₁ ε₂
    simp only [Bool.false_eq_true, if_false, if_true] at hr₁ hr₂
    rw [s1, hedge _ hai] at hr₁
    rw [s3, hedge _ hbi] at hr₂
    rw [← hclass (Or.inl rfl) hp₂ hK₁ hr₁ hr₂] at hval'
    rw [← hclass (Or.inl rfl) hp₂ hK₀.symm hq₂ hq₁] at hval
    rw [hval', hval]
    exact flipFormula_crossValue_eq_cornerValue w hf hd hbase ε₁ ε₂
  · -- from `a` to `c`: across the diagonal before and after the exchange
    obtain ⟨K₀, q₁, q₂, hK₀, hq₁, hq₂, hval⟩ :=
      hTr.exists_isVerticalArc_coe_apply_eq_crossValue h hf hd hbase true true ε₁ ε₂
    obtain ⟨K₁, r₁, r₂, hK₁, hr₁, hr₂, hval'⟩ :=
      hTr.exists_isVerticalArc_coe_apply_eq_crossValue h' hf.symm hd' hbase' false false ε₁ ε₂
    simp only [Bool.false_eq_true, if_false, if_true] at hr₁ hr₂ hq₁ hq₂
    rw [s1, hedge _ hai] at hr₁
    rw [s4, hedge _ hci] at hr₂
    rw [← hclass (Or.inr (Or.inl rfl)) hp₂ hK₁ hr₁ hr₂] at hval'
    rw [← hclass (Or.inr (Or.inl rfl)) hp₂ hK₀ hq₁ hq₂] at hval
    rw [hval', hval]
    exact flipFormula_crossValue_eq_crossValue w hf hd hbase ε₁ ε₂
  · -- from `a` to `d`: across the diagonal before the exchange, around a corner after it
    obtain ⟨K₀, q₁, q₂, hK₀, hq₁, hq₂, hval⟩ :=
      hTr.exists_isVerticalArc_coe_apply_eq_crossValue h hf hd hbase true false ε₁ ε₂
    obtain ⟨K₁, r₁, r₂, hK₁, hr₁, hr₂, hval'⟩ :=
      hTr.exists_isVerticalArc_coe_apply_eq_cornerValue h' hf.symm hd' hbase' ε₁ ε₂
    simp only [Bool.false_eq_true, if_false, if_true] at hq₁ hq₂
    rw [s1, hedge _ hai] at hr₁
    rw [s2, hedge _ hdi] at hr₂
    rw [← hclass (Or.inr (Or.inr rfl)) hp₂ hK₁ hr₁ hr₂] at hval'
    rw [← hclass (Or.inr (Or.inr rfl)) hp₂ hK₀ hq₁ hq₂] at hval
    rw [hval', hval]
    exact flipFormula_cornerValue_eq_crossValue w hf hd hbase ε₁ ε₂

end Arcs

end IsQuantumTrace

end Skein
