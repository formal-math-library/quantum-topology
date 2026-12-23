import Canon.Lemmas.Hecke.Seminormal.PathEigen
import Canon.Lemmas.KazhdanWenzl.AlcoveWall
import Canon.Lemmas.VerlindeSL.PathIdemJucysMurphy
import Canon.Lemmas.VerlindeSL.WallElement
import Canon.Lemmas.VerlindeSL.WallSwap

/-!
# The wall remainders are negligible

Let `q ^ 2` have order `l > n ≥ 2`. The wall remainder of a path `s` of alcove diagrams to `μ`
is what is left of the summand of `s`, tensored with the vector comodule, when the summands of
the alcove continuations of `s` are taken away: it is zero unless `μ` lies on the wall of the
alcove, and then it is the summand of the tableau of `s` followed by the cell after the first
row (`VerlindeSL.wallIdem_eq_pathIdem`).

* `VerlindeSL.isNegligible_pathIdem_of_swap`: the exchange of the last two cells of a regular
  tableau carries negligibility of the summand of a tableau with one cell less, ending with the
  same cell, to the summand of the tableau.
* `VerlindeSL.isNegligible_wallIdem_of_iso_of_rows_eq`: all wall remainders are negligible,
  given that the summands of two paths to one diagram are isomorphic and that for every diagram
  whose rows `1, …, n - 1` are equal some path has a negligible wall remainder. The proof is an
  induction over the wall (`KazhdanWenzl.Alc.wall_induction`): a cell added in a middle row is
  exchanged with the cell after the first row.
-/

open HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram Polynomial CategoryTheory QuantumGroup
  KazhdanWenzl

namespace HeckeAlgebraB.ContentRep

/-- Powers of a unit of order `l` with different exponents that differ by less than `l` are
different. -/
theorem zp_ne_of_abs_sub_lt {k : Type*} [Field k] {t : kˣ} {l : ℕ} (hl : orderOf t = l)
    {a b : ℤ} (hne : a ≠ b) (hlt : |a - b| < l) : (zp t a : k) ≠ zp t b := by
  intro h
  have h1 : t ^ a = t ^ b := Units.ext h
  have h2 : t ^ (a - b) = 1 := by rw [zpow_sub, h1, mul_inv_cancel]
  have h3 : ((orderOf t : ℕ) : ℤ) ∣ a - b := orderOf_dvd_iff_zpow_eq_one.2 h2
  rw [hl] at h3
  exact sub_ne_zero.2 hne (Int.eq_zero_of_abs_lt_dvd h3 hlt)

end HeckeAlgebraB.ContentRep

namespace VerlindeSL

variable {q : ℂˣ} {n : ℕ}

/-- The summand of a tableau lies under the summand of its truncation tensored with the vector
comodule, when the truncation is regular. -/
theorem wordWhisker_pathIdem_comp_pathIdem (hn : n ≠ 0) (hq : (q : ℂ) ^ 2 ≠ 1) {m : ℕ}
    {U : Std (m + 1)} (hU : IsRegular (q ^ 2) n U.trunc) :
    wordWhisker q n m (OqSL.pathIdem q n m U.trunc) ≫ OqSL.pathIdem q n (m + 1) U =
      OqSL.pathIdem q n (m + 1) U := by
  rw [pathIdem_eq_wordWhisker_comp_heckeEnd hn hq U, ← Category.assoc, ← wordWhisker_comp,
    OqSL.pathIdem_comp_self q n hU]

/-- **Exchanging the last two cells of a regular tableau.** Let `S` be a regular tableau with
`k + 2` cells and `S'` a regular tableau with `k + 1` cells that has the same first `k` cells
and whose last cell has the content of the last cell of `S`. If the contents `c₁`, `c₂` of the
last two cells of `S` satisfy `t ^ (c₁ + 1) ≠ t ^ c₂` and `t ^ (c₂ + 1) ≠ t ^ c₁`, `t = q ^ 2`,
and the summand of `S'` is negligible, then the summand of `S` is negligible. -/
theorem isNegligible_pathIdem_of_swap (hn : n ≠ 0) (hq : (q : ℂ) ^ 2 ≠ 1) {k : ℕ}
    {S : Std (k + 2)} {S' : Std (k + 1)} (hS : IsRegular (q ^ 2) n S)
    (hS' : IsRegular (q ^ 2) n S') (htr : S'.trunc = S.trunc.trunc)
    (hc : S'.content (Fin.last k) = S.content (Fin.last (k + 1)))
    (h1 : zp (q ^ 2) (S.trunc.content (Fin.last k) + 1) ≠
      (zp (q ^ 2) (S.content (Fin.last (k + 1))) : ℂ))
    (h2 : zp (q ^ 2) (S.content (Fin.last (k + 1)) + 1) ≠
      (zp (q ^ 2) (S.trunc.content (Fin.last k)) : ℂ))
    (hneg : IsNegligible (OqSL.pathIdem q n (k + 1) S')) :
    IsNegligible (OqSL.pathIdem q n (k + 2) S) := by
  have ht0 : (q : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 q.ne_zero
  have hq1 : (q : ℂ) ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hq
  have hqk : ((q : ℂ) ^ 2) ^ k ≠ 0 := pow_ne_zero _ ht0
  have hzp1 : ∀ c : ℤ, (zp (q ^ 2) (c + 1) : ℂ) = (q : ℂ) ^ 2 * zp (q ^ 2) c := fun c => by
    rw [zp_add, zp_one, Units.val_pow_eq_pow_val, mul_comm]
  refine isNegligible_of_jmMul_swap hn k
    (e := OqSL.pathIdem q n k S.trunc.trunc)
    (P := (lagPoly (q ^ 2) n S'.trunc.shape (S'.content (Fin.last k))).comp
      (C (((q : ℂ) ^ 2 - 1)⁻¹) * (C ((((q : ℂ) ^ 2) ^ k)⁻¹) * X - 1)))
    (α := ((q : ℂ) ^ 2) ^ k * zp (q ^ 2) (S.trunc.content (Fin.last k)))
    (β := ((q : ℂ) ^ 2) ^ (k + 1) * zp (q ^ 2) (S.content (Fin.last (k + 1))))
    (β' := ((q : ℂ) ^ 2) ^ k * zp (q ^ 2) (S.content (Fin.last (k + 1)))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- under `(e ⊗ 1) ⊗ 1`
    have e1 := wordWhisker_pathIdem_comp_pathIdem hn hq (U := S) hS.1
    have e2 := wordWhisker_pathIdem_comp_pathIdem hn hq (U := S.trunc) hS.1.1
    rw [← e1, ← Category.assoc, ← wordWhisker_comp, e2]
  · -- the eigenvalue of the Jucys–Murphy element of the strand `k + 1`
    rw [heckeEnd_incl_eq_wordWhisker, pathIdem_eq_wordWhisker_comp_heckeEnd hn hq S,
      ← Category.assoc, ← wordWhisker_comp, heckeEnd_jmMul_comp_pathIdem hS.1, map_smul,
      Linear.smul_comp]
  · exact heckeEnd_jmMul_comp_pathIdem hS
  · rw [pow_succ]
    ring
  · rw [eval_comp, ← hc]
    have h := sub_one_mul_qnum (q ^ 2) (S'.content (Fin.last k))
    rw [Units.val_pow_eq_pow_val] at h
    have e : Polynomial.eval (((q : ℂ) ^ 2) ^ k * zp (q ^ 2) (S'.content (Fin.last k)))
        (C (((q : ℂ) ^ 2 - 1)⁻¹) * (C ((((q : ℂ) ^ 2) ^ k)⁻¹) * X - 1)) =
        qnum (q ^ 2) (S'.content (Fin.last k)) := by
      rw [eval_mul, eval_sub, eval_mul, eval_C, eval_C, eval_X, eval_one, ← mul_assoc,
        inv_mul_cancel₀ hqk, one_mul, ← h, ← mul_assoc, inv_mul_cancel₀ hq1, one_mul]
    rw [e]
    exact eval_lagPoly_self (q ^ 2) n _ _ hS'.2.2
  · intro h
    apply h1
    rw [hzp1]
    have h' : ((q : ℂ) ^ 2) ^ (k + 1) * ((q : ℂ) ^ 2 * zp (q ^ 2) (S.trunc.content (Fin.last k))) =
        ((q : ℂ) ^ 2) ^ (k + 1) * zp (q ^ 2) (S.content (Fin.last (k + 1))) := by
      rw [← h, pow_succ]
      ring
    exact mul_left_cancel₀ (pow_ne_zero _ ht0) h'
  · intro h
    apply h2
    rw [hzp1]
    have h' : ((q : ℂ) ^ 2) ^ k * ((q : ℂ) ^ 2 * zp (q ^ 2) (S.content (Fin.last (k + 1)))) =
        ((q : ℂ) ^ 2) ^ k * zp (q ^ 2) (S.trunc.content (Fin.last k)) := by
      rw [← h, pow_succ]
      ring
    exact mul_left_cancel₀ hqk h'
  · rw [aeval_comp, aeval_jmMul_eq_pathJm hq, ← htr,
      ← pathIdem_eq_wordWhisker_comp_heckeEnd hn hq S']
    exact hneg

variable {l : ℕ}

/-- The summand of the tableau of a path of alcove diagrams followed by the cell after the
first row: the summand of the path tensored with the vector comodule, cut by a polynomial in
the last Jucys–Murphy element that depends on the diagram only. -/
theorem pathIdem_wallStd (hn : n ≠ 0) (hq : (q : ℂ) ^ 2 ≠ 1) {m : ℕ} {μ : Alc n l m}
    (s : PieriPath (Alc.edge n l) m μ) :
    OqSL.pathIdem q n (m + 1) (Alc.wallStd n l s) =
      wordWhisker q n m (alcoveIdem q n l m μ s) ≫
        OqSL.heckeEnd q n (m + 1) (aeval (OqSL.pathJm q (m + 1) m)
          (lagPoly (q ^ 2) n μ.1.1 (μ.1.1.rowLen 0 : ℤ))) := by
  rw [pathIdem_eq_wordWhisker_comp_heckeEnd hn hq, Alc.trunc_wallStd, Alc.shape_pathStd,
    Alc.content_wallStd_last]
  rfl

/-- **The summands of the words that leave the alcove through the wall are negligible**, given
the isomorphisms between the summands of the paths to one alcove diagram and the case of the
diagrams whose rows `1, …, n - 1` are equal. Let `q ^ 2` have order `l > n ≥ 2`, and let `s` be
a path of alcove diagrams to a diagram on the wall. Then the summand of the tableau of `s`
followed by the cell after the first row is negligible. -/
theorem isNegligible_pathIdem_wallStd (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l) (hnl : n < l)
    (hiso : ∀ (m : ℕ) (μ : Alc n l m) (s s' : PieriPath (Alc.edge n l) m μ),
      ∃ u u' : End (OqSL.wordComodule q n m),
        alcoveIdem q n l m μ s ≫ u ≫ alcoveIdem q n l m μ s' ≫ u' ≫ alcoveIdem q n l m μ s =
          alcoveIdem q n l m μ s)
    (hbase : ∀ (m : ℕ) (μ : Alc n l m), μ.IsWall → μ.1.1.rowLen 1 = μ.1.1.rowLen (n - 1) →
      ∃ s : PieriPath (Alc.edge n l) m μ,
        IsNegligible (OqSL.pathIdem q n (m + 1) (Alc.wallStd n l s)))
    (m : ℕ) (μ : Alc n l m) (hμ : μ.IsWall) (s : PieriPath (Alc.edge n l) m μ) :
    IsNegligible (OqSL.pathIdem q n (m + 1) (Alc.wallStd n l s)) := by
  have hn0 : n ≠ 0 := by omega
  have hq : (q : ℂ) ^ 2 ≠ 1 := sq_ne_one_of_one_lt_orderOf (by omega)
  refine Alc.wall_induction hn hnl
    (P := fun m μ s => IsNegligible (OqSL.pathIdem q n (m + 1) (Alc.wallStd n l s)))
    ?_ (fun m μ hμ h => hbase m μ hμ (h 1 le_rfl (by omega))) ?_ m μ hμ s
  · -- the property does not depend on the path
    intro m μ s s' _ h
    rw [pathIdem_wallStd hn0 hq] at h ⊢
    obtain ⟨u, u', hu⟩ := hiso m μ s s'
    exact isNegligible_wordWhisker_comp_of_iso hn0 m hu
      (OqSL.aeval_pathJm_mem_adjoin q hq m _) h
  · -- the step: a cell added in a middle row
    intro m κ μ h s r hκ _ hr1 hr2 hrow h0 ih
    have hcell : (Alc.pathStd n l (μ := μ) ⟨⟨κ, h⟩, s⟩).box (Fin.last m) =
        (r, κ.1.1.rowLen r) := by
      refine (Alc.pathStd_box_last h s).trans (eq_newCell _ ?_ ?_).symm
      · rw [mem_iff_lt_rowLen]
        omega
      · rw [mem_iff_lt_rowLen]
        exact lt_irrefl _
    -- from here on the path `s` followed by `μ` is a path `s₁` to `μ`
    suffices H : ∀ s₁ : PieriPath (Alc.edge n l) (m + 1) μ,
        (Alc.pathStd n l s₁).trunc = Alc.pathStd n l s →
        (Alc.pathStd n l s₁).box (Fin.last m) = (r, κ.1.1.rowLen r) →
        IsNegligible (OqSL.pathIdem q n (m + 1 + 1) (Alc.wallStd n l s₁)) from
      H _ (Alc.trunc_pathStd n l h s) hcell
    intro s₁ htr hcell
    have hc1 : (Alc.wallStd n l s₁).trunc.content (Fin.last m) = (κ.1.1.rowLen r : ℤ) - r := by
      rw [Alc.trunc_wallStd, Std.content, hcell]
    have hc2 : (Alc.wallStd n l s₁).content (Fin.last (m + 1)) = (κ.1.1.rowLen 0 : ℤ) := by
      rw [Alc.content_wallStd_last, h0]
    have hκr : κ.1.1.rowLen r + 1 ≤ κ.1.1.rowLen 0 := by
      have := μ.1.1.rowLen_anti 0 r (Nat.zero_le r)
      omega
    have hκn : κ.1.1.rowLen (n - 1) ≤ κ.1.1.rowLen r :=
      κ.1.1.rowLen_anti r (n - 1) (by omega)
    have hκw : κ.1.1.rowLen 0 = κ.1.1.rowLen (n - 1) + (l - n) := hκ
    refine isNegligible_pathIdem_of_swap hn0 hq (S' := Alc.wallStd n l s)
      (Alc.isRegular_wallStd (by omega) hl hnl.le s₁)
      (Alc.isRegular_wallStd (by omega) hl hnl.le s) ?_ ?_ ?_ ?_ ih
    · rw [Alc.trunc_wallStd, Alc.trunc_wallStd, htr]
    · rw [Alc.content_wallStd_last, hc2]
    · rw [hc1, hc2]
      refine zp_ne_of_abs_sub_lt hl ?_ ?_
      · omega
      · rw [abs_lt]
        constructor <;> omega
    · rw [hc1, hc2]
      refine zp_ne_of_abs_sub_lt hl ?_ ?_
      · omega
      · rw [abs_lt]
        constructor <;> omega

/-- **The wall remainders are negligible**, given the isomorphisms between the summands of the
paths to one alcove diagram and, for every diagram whose rows `1, …, n - 1` are equal, one path
with a negligible wall remainder. -/
theorem isNegligible_wallIdem_of_iso_of_rows_eq (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l)
    (hnl : n < l)
    (hiso : ∀ (m : ℕ) (μ : Alc n l m) (s s' : PieriPath (Alc.edge n l) m μ),
      ∃ u u' : End (OqSL.wordComodule q n m),
        alcoveIdem q n l m μ s ≫ u ≫ alcoveIdem q n l m μ s' ≫ u' ≫ alcoveIdem q n l m μ s =
          alcoveIdem q n l m μ s)
    (hbase : ∀ (m : ℕ) (μ : Alc n l m), μ.1.1.rowLen 1 = μ.1.1.rowLen (n - 1) →
      ∃ s : PieriPath (Alc.edge n l) m μ, IsNegligible (wallIdem q n l m μ s))
    (m : ℕ) (μ : Alc n l m) (s : PieriPath (Alc.edge n l) m μ) :
    IsNegligible (wallIdem q n l m μ s) := by
  by_cases hμ : μ.1.1.rowLen 0 < μ.1.1.rowLen (n - 1) + (l - n)
  · rw [wallIdem_eq_zero hn hl hnl m μ s hμ]
    exact isNegligible_zero _
  · have hw : μ.IsWall := le_antisymm (Alc.isAlcove μ).2 (not_lt.1 hμ)
    rw [wallIdem_eq_pathIdem hn hl hnl m μ s hμ]
    refine isNegligible_pathIdem_wallStd hn hl hnl hiso (fun m μ hμ h => ?_) m μ hw s
    obtain ⟨s, hs⟩ := hbase m μ h
    rw [wallIdem_eq_pathIdem hn hl hnl m μ s (not_lt.2 hμ.ge)] at hs
    exact ⟨s, hs⟩

end VerlindeSL
