/-
The idempotents of the paths to the rectangles with `n` rows are retractions onto the unit
comodule.
-/
import Canon.Lemmas.VerlindeSL.WordShift
import Canon.Lemmas.KazhdanWenzl.AlcoveAddColumn

/-!
# The rectangles with `n` rows and the unit comodule

Let `q` be a complex unit with `q ^ 2` of order `l > n`. The rectangle with `n` rows and `a`
columns is the empty diagram with a column of `n` cells added `a` times. Adding a column to a
path of alcove diagrams conjugates its idempotent on words by the determinant functional and
the determinant vector (`VerlindeSL.exists_unit_retract_pathIdem_of_isColumnShift`), and the
idempotent of the empty path is the identity of the comodule of words of length `0`, which is
the unit comodule. Hence every rectangle with `n` rows has a path whose idempotent factors
through the unit comodule as a retraction
(`VerlindeSL.exists_unit_retract_alcoveIdem_of_rect`): the summand of the tensor power of the
vector comodule that it cuts out is a power of the determinant.
-/

open CategoryTheory MonoidalCategory QuantumGroup KazhdanWenzl YoungDiagram

namespace VerlindeSL

variable {q : ℂˣ} {n l : ℕ}

/-- **The rectangles with `n` rows give the unit comodule.** When `q ^ 2` has order `l > n`,
every rectangle with `n` rows has a path of alcove diagrams whose idempotent on words factors
through the unit comodule as a retraction: the determinant to the power of the number of
columns. -/
theorem exists_unit_retract_alcoveIdem_of_rect (hn : 0 < n) (hl : orderOf (q ^ 2) = l)
    (hnl : n < l) (m : ℕ) (μ : Alc n l m)
    (hμ : ∀ y : ℕ × ℕ, y ∈ μ.1.1 ↔ y.1 < n ∧ y.2 < μ.1.1.rowLen 0) :
    ∃ (s : PieriPath (Alc.edge n l) m μ)
      (ν : 𝟙_ (FDComod ℂ (OqSL ℂ q n).1) ⟶ OqSL.wordComodule q n m)
      (π : OqSL.wordComodule q n m ⟶ 𝟙_ (FDComod ℂ (OqSL ℂ q n).1)),
      ν ≫ π = 𝟙 _ ∧ π ≫ ν = alcoveIdem q n l m μ s := by
  obtain ⟨a, ha⟩ : ∃ a, μ.1.1.rowLen 0 = a := ⟨_, rfl⟩
  rw [ha] at hμ
  clear ha
  induction a generalizing m μ with
  | zero =>
    have hm : m = 0 := by
      rw [← μ.1.2.1, YoungDiagram.card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro y hy
      exact absurd ((hμ y).1 ((mem_cells _).1 hy)).2 (Nat.not_lt_zero _)
    subst hm
    exact ⟨(), (OqSL.wordZeroIso q n).inv, (OqSL.wordZeroIso q n).hom, Iso.inv_hom_id _,
      (Iso.hom_inv_id _).trans (alcoveIdem_zero q n l μ ()).symm⟩
  | succ a ih =>
    have hrow : 0 < μ.1.1.rowLen (n - 1) := by
      have h1 : (n - 1, 0) ∈ μ.1.1 := (hμ (n - 1, 0)).2 ⟨by simp only; omega, Nat.succ_pos a⟩
      exact mem_iff_lt_rowLen.1 h1
    obtain ⟨m', κ, rfl, hκ⟩ := Alc.exists_addCol_eq hn μ hrow
    obtain rfl : Alc.addCol κ = μ := Alc.ext hκ
    have hκa : ∀ y : ℕ × ℕ, y ∈ κ.1.1 ↔ y.1 < n ∧ y.2 < a := by
      intro y
      have h1 := Alc.mem_addCol κ (x := (y.1, y.2 + 1))
      have h2 := hμ (y.1, y.2 + 1)
      simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, false_or, Nat.add_lt_add_iff_right]
        at h1 h2
      constructor
      · intro hy
        exact h2.1 (h1.2 ⟨κ.fst_lt hy, hy⟩)
      · intro hy
        exact (h1.1 (h2.2 hy)).2
    obtain ⟨s', ν, π, h1, h2⟩ := ih m' κ hκa
    obtain ⟨ν', π', h1', h2'⟩ := exists_unit_retract_pathIdem_of_isColumnShift hn.ne'
      (hl ▸ hnl) (Alc.isColumnShift_pathStd hnl s') ν π h1 h2
    exact ⟨Alc.addColPath hnl s', ν', π', h1', h2'⟩

end VerlindeSL
