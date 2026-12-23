/-
The unit object of the Verlinde category is a retract of the `n`-th tensor power of the vector
object, through the class of the sign element of the Hecke algebra.
-/
import Canon.Lemmas.KazhdanWenzl.WordPathColumn
import Canon.Lemmas.VerlindeSL.AlcoveIdem
import Canon.Lemmas.VerlindeSL.WordEnd

/-!
# The determinant retraction in the Verlinde category

Let `q` be a complex unit such that the order of `q ^ 2` is larger than `n`. The determinant
vector and the determinant functional of the comodule of words of length `n` of `O_q(SL_n)` are
maps of comodules `detIn : 𝟙 ⟶ W_n` and `detOut : W_n ⟶ 𝟙` with `detIn ≫ detOut = 𝟙`, and
`detOut ≫ detIn` is the action of the sign element of the Hecke algebra on `n` strands. Their
classes exhibit the unit object of the Verlinde category as a retract of the `n`-th tensor power
of the vector object:

* `VerlindeSL.Ver.exists_unit_retract`: there are `ν : 𝟙 ⟶ lpow X n` and `ν' : lpow X n ⟶ 𝟙`
  with `ν ≫ ν' = 𝟙` and `ν' ≫ ν = Ver.wordEnd q n n (heckeEnd (signElt q n))`.
* `VerlindeSL.alcoveElt_colLabel`: the element of a path of alcove diagrams to the column with
  `n` cells is the sign element.
* `VerlindeSL.Ver.exists_unit_retract_colLabel`: the retraction with `ν' ≫ ν` the class of the
  idempotent of a path of alcove diagrams to the column with `n` cells.
* `VerlindeSL.alcoveIdem_col_two`: the idempotent of a path of alcove diagrams to the column
  with two cells is the action of the antisymmetrizer `(t - T) / (1 + t)`, `t = q ^ 2`.

As in `Canon.Lemmas.VerlindeSL.WordEnd`, the statements are for the class `vectorClass q n` of
the vector comodule in the quotient of the tilting comodules by the negligible morphisms.
-/

open CategoryTheory MonoidalCategory QuantumGroup KazhdanWenzl

namespace VerlindeSL

variable (q : ℂˣ) (n : ℕ)

/-- (MD1) **The unit object is a retract of the `n`-th tensor power of the vector object.** If
the order of `q ^ 2` is larger than `n`, the classes of the determinant vector and of the
determinant functional are morphisms `ν : 𝟙 ⟶ lpow X n` and `ν' : lpow X n ⟶ 𝟙` of the Verlinde
category with `ν ≫ ν' = 𝟙`, and `ν' ≫ ν` is the image of the sign element of the Hecke algebra
on `n` strands. -/
theorem Ver.exists_unit_retract (hnl : n < orderOf (q ^ 2)) :
    ∃ (ν : 𝟙_ (negligibleIdeal q n).Quotient ⟶ lpow (vectorClass q n) n)
      (ν' : lpow (vectorClass q n) n ⟶ 𝟙_ (negligibleIdeal q n).Quotient),
      ν ≫ ν' = 𝟙 _ ∧
        ν' ≫ ν = Ver.wordEnd q n n (OqSL.heckeEnd q n n (FRT.signElt q n)) := by
  let a : 𝟙_ (tilting q n).FullSubcategory ⟶ tiltingPow q n n :=
    ObjectProperty.homMk (OqSL.detIn q n ≫ (OqSL.wordLpowIso q n n).hom)
  let b : tiltingPow q n n ⟶ 𝟙_ (tilting q n).FullSubcategory :=
    ObjectProperty.homMk ((OqSL.wordLpowIso q n n).inv ≫ OqSL.detOut q n)
  have hab : a ≫ b = 𝟙 _ := by
    ext
    change (OqSL.detIn q n ≫ (OqSL.wordLpowIso q n n).hom) ≫
      (OqSL.wordLpowIso q n n).inv ≫ OqSL.detOut q n = 𝟙 _
    rw [Category.assoc, Iso.hom_inv_id_assoc, OqSL.detIn_detOut_of_lt_orderOf hnl]
  have hba : b ≫ a = ObjectProperty.homMk ((OqSL.wordLpowIso q n n).inv ≫
      OqSL.heckeEnd q n n (FRT.signElt q n) ≫ (OqSL.wordLpowIso q n n).hom) := by
    ext
    change ((OqSL.wordLpowIso q n n).inv ≫ OqSL.detOut q n) ≫
      OqSL.detIn q n ≫ (OqSL.wordLpowIso q n n).hom = _
    rw [Category.assoc, ← Category.assoc (OqSL.detOut q n), OqSL.detOut_detIn_eq]
    rfl
  have key : ∃ (ν : (negligibleIdeal q n).quotientFunctor.obj (𝟙_ (tilting q n).FullSubcategory) ⟶
        lpow (vectorClass q n) n)
      (ν' : lpow (vectorClass q n) n ⟶
        (negligibleIdeal q n).quotientFunctor.obj (𝟙_ (tilting q n).FullSubcategory)),
      ν ≫ ν' = 𝟙 _ ∧
        ν' ≫ ν = Ver.wordEnd q n n (OqSL.heckeEnd q n n (FRT.signElt q n)) := by
    refine ⟨(negligibleIdeal q n).quotientFunctor.map a ≫ (Ver.powIso q n n).hom,
      (Ver.powIso q n n).inv ≫ (negligibleIdeal q n).quotientFunctor.map b, ?_, ?_⟩
    · rw [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, hab,
        CategoryTheory.Functor.map_id]
    · rw [Category.assoc, ← Functor.map_comp_assoc, hba, Ver.wordEnd_apply, Ver.powEnd_apply]
  exact key

/-- If the order of `q ^ 2` is `l > n`, the element of the Hecke algebra of every path of alcove
diagrams to the column with `n` cells is the sign element. -/
theorem alcoveElt_colLabel {l : ℕ} (hl : orderOf (q ^ 2) = l) (hnl : n < l)
    (s : PieriPath (Alc.edge n l) n (Alc.colLabel n l hnl le_rfl)) :
    alcoveElt q n l n (Alc.colLabel n l hnl le_rfl) s = FRT.signElt q n := by
  rw [alcoveElt, Alc.pathStd_colLabel hnl le_rfl s, OqSL.pathElt_column (hl ▸ hnl)]

variable {q n} in
/-- The idempotent of every path of alcove diagrams to the column with two cells is the action
of the antisymmetrizer `(t - T) / (1 + t)` of the Hecke algebra on two strands, `t = q ^ 2`. -/
theorem alcoveIdem_col_two {l : ℕ} (hn : 2 ≤ n) (hnl : n < l)
    (s : PieriPath (Alc.edge n l) 2 (Alc.colLabel n l hnl hn)) :
    alcoveIdem q n l 2 (Alc.colLabel n l hnl hn) s =
      OqSL.heckeEnd q n 2 ((1 + (q : ℂ) ^ 2)⁻¹ • ((q : ℂ) ^ 2 • 1 -
        HeckeAlgebraB.T ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (n := 2) ⟨0, by omega⟩)) := by
  rw [alcoveIdem, alcoveElt, Alc.pathStd_colLabel hnl hn s, OqSL.pathElt_column_two q hn]

/-- (MD1, for the alcove paths) If the order of `q ^ 2` is `l > n`, the unit object of the
Verlinde category is a retract of the `n`-th tensor power of the vector object through the class
of the idempotent of every path of alcove diagrams to the column with `n` cells. -/
theorem Ver.exists_unit_retract_colLabel {l : ℕ} (hl : orderOf (q ^ 2) = l) (hnl : n < l)
    (s : PieriPath (Alc.edge n l) n (Alc.colLabel n l hnl le_rfl)) :
    ∃ (ν : 𝟙_ (negligibleIdeal q n).Quotient ⟶ lpow (vectorClass q n) n)
      (ν' : lpow (vectorClass q n) n ⟶ 𝟙_ (negligibleIdeal q n).Quotient),
      ν ≫ ν' = 𝟙 _ ∧
        ν' ≫ ν = Ver.wordEnd q n n (alcoveIdem q n l n (Alc.colLabel n l hnl le_rfl) s) := by
  have h := Ver.exists_unit_retract q n (hl ▸ hnl)
  rwa [← alcoveElt_colLabel q n hl hnl s] at h

end VerlindeSL
