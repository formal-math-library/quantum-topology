/-
Two versions of the simple comodules of quantum `SL_n` as summands of tensor powers.
-/
import Canon.Lemmas.Links5.Proofs.TableauSummand
import Canon.Published5.PieriSummand

/-!
# Two versions of the summands of the Pieri rule

Let `q²` be generic. In `Published5.OqSL.pieriIso` the comodules of `O_q(SL_n)` that obey the Pieri
rule are summands of the tensor powers of the vector comodule, in
`QuantumGroup.OqSL.wordPieriIsoSummand` the objects of the Pieri system of this comodule are
summands of the comodules of words.

## Main results

* `Links5.Hecke.exists_iso_wordPieri`: a comodule that the Pieri rule labels by a Young diagram is
  isomorphic to the object of this diagram in the Pieri system.
* `Links5.Hecke.exists_pieriIso_comp`: under such an isomorphism the two identifications with the
  summand of a standard tableau agree up to a nonzero scalar.
-/

universe u

namespace Links5.Hecke

open CategoryTheory QuantumGroup QuantumGroup.OqSL HeckeAlgebraB HeckeAlgebraB.Seminormal
  KazhdanWenzl Published5 Published5.OqSL

variable {k : Type u} [Field k] {q : kˣ} {n m : ℕ} (ht : ContentRep.Admissible (q ^ 2))
  (hq : IsGeneric ((q : k) ^ 2)) {X : YoungDiagram → FDComod k (OqSL k q n).1}
  (hX : IsPieriLabelling {μ | μ.colLen 0 ≤ n} (vectorComodule q n) X) (l : YDn n m)

include hq hX in
/-- The comodule with the label `l` is the object of `l` in the Pieri system. -/
theorem exists_iso_wordPieri : Nonempty (X l.1 ≅ (wordPieri q n ht).T m l) :=
  ⟨pieriIso n hq hX l.2.1 l.2.2 l.1.rowReadingTableau ≪≫
    (nonempty_tableauSummand_iso ht hq l.2.1 l.1.rowReadingTableau l rfl).some⟩

/-- **The identifications with the summand of a standard tableau agree**, up to a nonzero scalar. -/
theorem exists_pieriIso_comp (e : X l.1 ≅ (wordPieri q n ht).T m l)
    (T : StandardYoungTableau l.1) : ∃ c : k, c ≠ 0 ∧
      (pieriIso n hq hX l.2.1 l.2.2 T).hom ≫ (summandIso ht hq l.2.1 T).hom =
        c • e.hom ≫ (wordPieriIsoSummandOfShape q ht l (Tableau.shape_cellSeq l.2.1 T)).hom := by
  let f := e.symm ≪≫ pieriIso n hq hX l.2.1 l.2.2 T ≪≫ summandIso ht hq l.2.1 T ≪≫
    (wordPieriIsoSummandOfShape q ht l (Tableau.shape_cellSeq l.2.1 T)).symm
  obtain ⟨c, hc⟩ := (wordPieri q n ht).scalar m l f.hom
  refine ⟨c, fun h => (wordPieri q n ht).ne_zero m l ?_, ?_⟩
  · rw [← f.hom_inv_id, hc, h, zero_smul, Limits.zero_comp]
  · have h : (pieriIso n hq hX l.2.1 l.2.2 T).hom ≫ (summandIso ht hq l.2.1 T).hom =
        e.hom ≫ f.hom ≫
          (wordPieriIsoSummandOfShape q ht l (Tableau.shape_cellSeq l.2.1 T)).hom := by
      simp [f]
    rw [h, hc, Linear.smul_comp, Category.id_comp, Linear.comp_smul]

end Links5.Hecke
