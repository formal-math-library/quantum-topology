import Canon.Lemmas.KazhdanWenzl.AlcoveLabels
import Canon.Lemmas.KazhdanWenzl.WordPathEigen
import Canon.Lemmas.KazhdanWenzl.WordPathIdempotent
import Canon.Lemmas.VerlindeSL.AlcoveRetract
import Canon.Lemmas.VerlindeSL.SymTrace
import Canon.Lemmas.VerlindeSL.WallNegligible
import Canon.Lemmas.VerlindeSL.WallRow
import Canon.Lemmas.VerlindeSL.WallShift

/-!
# The wall remainders are negligible

Let `q ^ 2` have order `l > n ≥ 2`. The wall remainder of a path `s` of alcove diagrams to `μ`
is what is left of the summand of `s`, tensored with the vector comodule, when the summands of
the alcove continuations of `s` are taken away.

* `VerlindeSL.isNegligible_pathIdem_wallStd_of_row`, `VerlindeSL.isNegligible_wallIdem_of_row`:
  the case of a row. The alcove diagram on the wall with no cells below its first row is the
  row of `l - n` cells; the tableau of a path to it followed by the cell after the first row is
  the row tableau with `l - n + 1` cells, whose summand of the words, the quantum symmetric
  power of degree `l - n + 1` of the vector comodule, is negligible.
* `VerlindeSL.isNegligible_wallIdem`: all wall remainders are negligible. The case of a row
  gives the diagrams whose rows `1, …, n - 1` are equal, by adding columns
  (`VerlindeSL.exists_isNegligible_wallIdem_of_rows_eq_of_row`); the induction over the wall
  (`VerlindeSL.isNegligible_wallIdem_of_iso_of_rows_eq`) gives the rest, the summands of two
  paths to one diagram being isomorphic (`VerlindeSL.exists_alcoveIdem_iso`).
-/

open HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram CategoryTheory QuantumGroup KazhdanWenzl

namespace VerlindeSL

variable {q : ℂˣ} {n l : ℕ}

/-- **The wall remainder of the row on the wall is negligible.** Let `q ^ 2` have order
`l > n ≥ 2`, and let `s` be a path of alcove diagrams to a diagram on the wall of the alcove
with no cells below its first row. Then the summand of the tableau of `s` followed by the cell
after the first row is negligible: it is an idempotent on the words of length `l - n + 1` that
absorbs the generators of the Hecke algebra with the eigenvalue `q ^ 2`. -/
theorem isNegligible_pathIdem_wallStd_of_row (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l)
    (hnl : n < l) (m : ℕ) (μ : Alc n l m) (hμ : μ.IsWall) (hrow : μ.1.1.rowLen 1 = 0)
    (s : PieriPath (Alc.edge n l) m μ) :
    IsNegligible (OqSL.pathIdem q n (m + 1) (Alc.wallStd n l s)) := by
  have hbox := Alc.box_wallStd_of_forall_fst (fun x hx => fst_eq_zero_of_rowLen_one hrow hx) s
  -- the diagram has `l - n` cells
  have hm : m = l - n := by
    have h1 := hbox (Fin.last m)
    rw [Alc.box_wallStd_last, Prod.mk.injEq] at h1
    have h2 : μ.1.1.rowLen 0 = μ.1.1.rowLen (n - 1) + (l - n) := hμ
    have h3 := μ.1.1.rowLen_anti 1 (n - 1) (by omega)
    have h4 : μ.1.1.rowLen 0 = m := h1.2
    omega
  subst hm
  have hreg : IsRegular (q ^ 2) n (Alc.wallStd n l s) :=
    Alc.isRegular_wallStd (by omega) hl hnl.le s
  refine isNegligible_of_forall_heckeEnd_T_comp hn (by rw [hl]; omega) (fun i => ?_)
    (OqSL.pathIdem_comp_self q n hreg)
  refine OqSL.heckeEnd_T_comp_pathIdem_of_right q n hreg i ?_
  rw [hbox, hbox]
  rfl

/-- **The wall remainders of a row are negligible**: for every path of alcove diagrams to a
diagram with no cells below its first row. -/
theorem isNegligible_wallIdem_of_row (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l) (hnl : n < l)
    (m : ℕ) (μ : Alc n l m) (hrow : μ.1.1.rowLen 1 = 0) (s : PieriPath (Alc.edge n l) m μ) :
    IsNegligible (wallIdem q n l m μ s) := by
  by_cases hμ : μ.1.1.rowLen 0 < μ.1.1.rowLen (n - 1) + (l - n)
  · rw [wallIdem_eq_zero hn hl hnl m μ s hμ]
    exact isNegligible_zero _
  · rw [wallIdem_eq_pathIdem hn hl hnl m μ s hμ]
    exact isNegligible_pathIdem_wallStd_of_row hn hl hnl m μ
      (le_antisymm (Alc.isAlcove μ).2 (not_lt.1 hμ)) hrow s

/-- **The wall remainders are negligible.** Let `q ^ 2` have order `l > n ≥ 2`. For every path
`s` of alcove diagrams, what is left of the summand of `s`, tensored with the vector comodule,
when the summands of the alcove continuations of `s` are taken away is a negligible
endomorphism of the words. -/
theorem isNegligible_wallIdem (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l) (hnl : n < l) (m : ℕ)
    (μ : Alc n l m) (s : PieriPath (Alc.edge n l) m μ) : IsNegligible (wallIdem q n l m μ s) :=
  isNegligible_wallIdem_of_iso_of_rows_eq hn hl hnl (exists_alcoveIdem_iso hn hl hnl)
    (exists_isNegligible_wallIdem_of_rows_eq_of_row hn hl hnl fun m μ h =>
      ⟨(Alc.nonempty_pieriPath n l hn hnl m μ).some,
        isNegligible_wallIdem_of_row hn hl hnl m μ h _⟩)
    m μ s

end VerlindeSL
