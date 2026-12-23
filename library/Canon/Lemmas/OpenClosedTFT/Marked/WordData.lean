/-
The data of the morphisms of the category of words.
-/
import Canon.Bordism.OpenClosed.Word
import Canon.Lemmas.OpenClosedTFT.Marked.ExistsDatum
import Canon.Lemmas.OpenClosedTFT.Marked.Pieces

/-!
# The data of morphisms between words

A morphism of `2Cob^ext` from the word `l` to the word `m` has a datum on the places of the
letters of `l` and `m`: that of the marked surface of a representative, the incoming pieces read
along and the outgoing pieces against their orientation.

## Main definitions and results

* `OpenClosedWord.wordSurface W`: the marked surface of a cobordism between words.
* `OpenClosedWord.HasData f d`: the morphism `f` has the datum `d`.
* `OpenClosedWord.exists_hasData`: every morphism has a datum.
* `OpenClosedWord.HasData.iso`: the datum matters up to isomorphism.
-/

open CategoryTheory OpenClosedTFT

noncomputable section

namespace OpenClosedWord

/-- The boundary circles of a morphism from `l` to `m`. -/
abbrev HomCircles (l m : OpenClosedWord) : Type := Circles l.seq ⊕ Circles m.seq

/-- The boundary intervals of a morphism from `l` to `m`. -/
abbrev HomIntervals (l m : OpenClosedWord) : Type := Intervals l.seq ⊕ Intervals m.seq

variable {l m : OpenClosedWord}

/-- The marked surface of a cobordism between the one-manifolds of two words. -/
def wordSurface (W : OpenClosedBordism l.toCurve m.toCurve) :
    MarkedSurface (HomCircles l m) (HomIntervals l m) :=
  MarkedSurface.ofBordism W (CurvePieces.ofSeq l.seq) (CurvePieces.ofSeq m.seq).reverse

/-- The morphism `f` has the datum `d`: the marked surface of a representative has it. -/
def HasData (f : l ⟶ m) (d : SurfaceDatum.{0, 0, 0} (HomCircles l m) (HomIntervals l m)) : Prop :=
  ∃ W : OpenClosedBordism l.toCurve m.toCurve,
    forget.map f = OpenClosedBordism.Hom.mk W ∧ (wordSurface W).HasDatum d

/-- Every morphism has a datum. -/
theorem exists_hasData (f : l ⟶ m) : ∃ d, HasData f d := by
  obtain ⟨W, hW⟩ := OpenClosedBordism.Hom.exists_rep (forget.map f)
  obtain ⟨d, hd⟩ := (wordSurface W).exists_hasDatum
  exact ⟨d, W, hW.symm, hd⟩

/-- A datum of a morphism may be replaced by an isomorphic one. -/
theorem HasData.iso {f : l ⟶ m} {d d' : SurfaceDatum.{0, 0, 0} (HomCircles l m) (HomIntervals l m)}
    (h : HasData f d) (i : SurfaceDatum.Iso d d') : HasData f d' := by
  obtain ⟨W, hW, e, A, hs, hf, hA, hc, hi, hp⟩ := h
  refine ⟨W, hW, i.compEquiv.symm.trans e, A, hs, hf, hA.trans i.succ_eq, fun c z => ?_,
    fun a s => ?_, fun q => ?_⟩
  · rw [hc, ← i.circ_eq, Equiv.trans_apply, Equiv.symm_apply_apply]
  · rw [hi, ← i.intv_eq, Equiv.trans_apply, Equiv.symm_apply_apply]
  · obtain ⟨p, rfl⟩ := i.compEquiv.surjective q
    obtain ⟨hw, hχ⟩ := hp p
    have he : (i.compEquiv.symm.trans e) (i.compEquiv p) = e p :=
      congrArg e (i.compEquiv.symm_apply_apply p)
    refine ⟨(i.windows_eq p).trans (he.symm ▸ hw), ?_⟩
    rw [show (i.compEquiv.symm.trans e) (i.compEquiv p) = e p from he, hχ]
    unfold SurfaceDatum.eulerChar SurfaceDatum.boundaryCount
    rw [i.genus_eq, i.windows_eq, ← i.succ_eq,
      show d'.circ ⁻¹' {i.compEquiv p} = d.circ ⁻¹' {p} from Set.ext fun c => by
        simp [← i.circ_eq c],
      show d'.intv ⁻¹' {i.compEquiv p} = d.intv ⁻¹' {p} from Set.ext fun c => by
        simp [← i.intv_eq c]]

end OpenClosedWord
