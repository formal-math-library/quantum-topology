/-
The data of tensor products of morphisms between words.
-/
import Canon.Lemmas.OpenClosedTFT.Data.Word
import Canon.Lemmas.OpenClosedTFT.Marked.DatumSum
import Canon.Lemmas.OpenClosedTFT.Marked.PieceMaps
import Canon.Lemmas.OpenClosedTFT.Marked.WordData

/-!
# The data of tensor products of morphisms between words

The identification of the one-manifold of a concatenation with the disjoint union of those of the
two words is a diffeomorphism which carries pieces to pieces, so that the datum of a tensor
product of morphisms is the disjoint union of the data.

## Main results

* `OpenClosedWord.exists_tensorIso_eq`: the identification.
* `OpenClosedWord.exists_braiding_eq`: the braiding.
* `OpenClosedWord.HasData.tensor`: the datum of a tensor product.
-/

open CategoryTheory MonoidalCategory OpenClosedTFT
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedWord

/-- The comparison of a disjoint union of the one-manifolds of two sequences with that of their
concatenation is the class of a diffeomorphism which carries pieces to pieces. -/
theorem exists_ofSeqTensorIso_eq : ∀ a b : List (Fin 2),
    ∃ (φ : ((CompactOrientedCurve.ofSeq a).sum (CompactOrientedCurve.ofSeq b)).carrier
        ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ (CompactOrientedCurve.ofSeq (a ++ b)).carrier)
      (hφ : ((CompactOrientedCurve.ofSeq a).sum
          (CompactOrientedCurve.ofSeq b)).orientation.Preserves
        (CompactOrientedCurve.ofSeq (a ++ b)).orientation φ),
      (CompactOrientedCurve.ofSeqTensorIso a b).hom = OpenClosedBordism.Hom.ofDiffeo φ hφ ∧
      ((CurvePieces.ofSeq a).sum (CurvePieces.ofSeq b)).Carries (CurvePieces.ofSeq (a ++ b)) φ
        (Circles.append a b).symm (Intervals.append a b).symm
  | [], b => by
    refine ⟨CompactOrientedCurve.emptySum _, CompactOrientedCurve.preserves_emptySum _, rfl, ?_, ?_⟩
    · rintro (c | c) z
      · exact Empty.elim c
      · rfl
    · rintro (c | c) z
      · exact Empty.elim c
      · rfl
  | x :: a, b => by
    obtain ⟨φ, hφ, he, hc⟩ := exists_ofSeqTensorIso_eq a b
    refine ⟨(CompactOrientedCurve.sumAssoc _ _ _).trans
        (CompactOrientedCurve.sumCongr
          (Diffeomorph.refl (𝓡∂ 1) (CompactOrientedCurve.ofFin x).carrier ∞) φ),
      (CompactOrientedCurve.preserves_sumAssoc _ _ _).diffeomorph_trans
        (OpenClosedBordism.preserves_sumCongr
          (Manifold.Orientation.preserves_diffeomorph_refl _) hφ), ?_, ?_, ?_⟩
    · rw [CompactOrientedCurve.ofSeqTensorIso_cons, he]
      show (OpenClosedBordism.Hom.ofDiffeo _ (CompactOrientedCurve.preserves_sumAssoc _ _ _)).comp
        ((OpenClosedBordism.Hom.id _).tensor (OpenClosedBordism.Hom.ofDiffeo φ hφ)) = _
      rw [← OpenClosedBordism.Hom.ofDiffeo_refl, OpenClosedBordism.Hom.ofDiffeo_tensor_ofDiffeo,
        OpenClosedBordism.Hom.ofDiffeo_comp_ofDiffeo]
      rfl
    · rintro ((c | c) | c) z
      · rfl
      · exact congrArg Sum.inr (hc.circle (Sum.inl c) z)
      · exact congrArg Sum.inr (hc.circle (Sum.inr c) z)
    · rintro ((c | c) | c) z
      · rfl
      · exact congrArg Sum.inr (hc.interval (Sum.inl c) z)
      · exact congrArg Sum.inr (hc.interval (Sum.inr c) z)

/-- The comparison isomorphism of two words is the class of a diffeomorphism which carries pieces
to pieces. -/
theorem exists_tensorIso_eq (v w : OpenClosedWord) :
    ∃ (φ : (v.toCurve.sum w.toCurve).carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ (v ⊗ w).toCurve.carrier)
      (hφ : (v.toCurve.sum w.toCurve).orientation.Preserves (v ⊗ w).toCurve.orientation φ),
      tensorIso v w = CompactOrientedCurve.isoOfDiffeo φ hφ ∧
      ((CurvePieces.ofSeq v.seq).sum (CurvePieces.ofSeq w.seq)).Carries
        (CurvePieces.ofSeq (v ⊗ w).seq) φ (Circles.append v.seq w.seq).symm
        (Intervals.append v.seq w.seq).symm := by
  obtain ⟨φ, hφ, he, hc⟩ := exists_ofSeqTensorIso_eq v.seq w.seq
  exact ⟨φ, hφ, Iso.ext he, hc⟩

/-- The braiding of two words is the class of a diffeomorphism which carries pieces to pieces,
exchanging the two words. -/
theorem exists_braiding_eq (v w : OpenClosedWord) :
    ∃ (φ : (v ⊗ w).toCurve.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ (w ⊗ v).toCurve.carrier)
      (hφ : (v ⊗ w).toCurve.orientation.Preserves (w ⊗ v).toCurve.orientation φ),
      forget.map (β_ v w).hom = OpenClosedBordism.Hom.ofDiffeo φ hφ ∧
      (CurvePieces.ofSeq (v ⊗ w).seq).Carries (CurvePieces.ofSeq (w ⊗ v).seq) φ
        ((Circles.append v.seq w.seq).trans ((Equiv.sumComm _ _).trans
          (Circles.append w.seq v.seq).symm))
        ((Intervals.append v.seq w.seq).trans ((Equiv.sumComm _ _).trans
          (Intervals.append w.seq v.seq).symm)) := by
  obtain ⟨φ, hφ, he, hc⟩ := exists_tensorIso_eq v w
  obtain ⟨ψ, hψ, he', hc'⟩ := exists_tensorIso_eq w v
  refine ⟨φ.symm.trans ((CompactOrientedCurve.sumComm _ _).trans ψ),
    hφ.diffeomorph_symm.diffeomorph_trans
      ((CompactOrientedCurve.preserves_sumComm _ _).diffeomorph_trans hψ), ?_, ?_⟩
  · have h : forget.map (β_ v w).hom =
        Functor.OplaxMonoidal.δ forget v w ≫ (β_ v.toCurve w.toCurve).hom ≫
          Functor.LaxMonoidal.μ forget w v :=
      forget_exchange v w
    rw [h]
    show (tensorIso v w).inv ≫ (β_ v.toCurve w.toCurve).hom ≫ (tensorIso w v).hom = _
    rw [he, he']
    show (OpenClosedBordism.Hom.ofDiffeo φ.symm _).comp
      ((OpenClosedBordism.Hom.ofDiffeo _ _).comp (OpenClosedBordism.Hom.ofDiffeo ψ hψ)) = _
    rw [OpenClosedBordism.Hom.ofDiffeo_comp_ofDiffeo, OpenClosedBordism.Hom.ofDiffeo_comp_ofDiffeo]
  · have hs : ((CurvePieces.ofSeq v.seq).sum (CurvePieces.ofSeq w.seq)).Carries
        ((CurvePieces.ofSeq w.seq).sum (CurvePieces.ofSeq v.seq))
        (CompactOrientedCurve.sumComm v.toCurve w.toCurve) (Equiv.sumComm _ _)
        (Equiv.sumComm _ _) :=
      ⟨by rintro (c | c) z <;> rfl, by rintro (c | c) z <;> rfl⟩
    exact (hc.symm φ.symm_apply_apply).trans (hs.trans hc')

/-- **The datum of a tensor product** of morphisms is the disjoint union of the data, on the
places of the letters of the concatenations. -/
theorem HasData.tensor {v v' w w' : OpenClosedWord} {f : v ⟶ v'} {g : w ⟶ w'}
    {d : SurfaceDatum.{0, 0, 0} (HomCircles v v') (HomIntervals v v')}
    {e : SurfaceDatum.{0, 0, 0} (HomCircles w w') (HomIntervals w w')}
    (hf : HasData f d) (hg : HasData g e) :
    HasData (f ⊗ₘ g) ((d.disjointUnion e).relabel
      ((Equiv.sumSumSumComm _ _ _ _).trans
        ((Circles.append v.seq w.seq).symm.sumCongr (Circles.append v'.seq w'.seq).symm))
      ((Equiv.sumSumSumComm _ _ _ _).trans
        ((Intervals.append v.seq w.seq).symm.sumCongr (Intervals.append v'.seq w'.seq).symm))) := by
  obtain ⟨W, hW, hd⟩ := hf
  obtain ⟨W', hW', he⟩ := hg
  obtain ⟨φ, hφ, hi, hc⟩ := exists_tensorIso_eq v w
  obtain ⟨ψ, hψ, hi', hc'⟩ := exists_tensorIso_eq v' w'
  refine ⟨((W.sum W').relabelOut ψ hψ).relabelIn φ.symm hφ.diffeomorph_symm, ?_, ?_⟩
  · have h : forget.map (f ⊗ₘ g) =
        (tensorIso v w).inv ≫ (forget.map f ⊗ₘ forget.map g) ≫ (tensorIso v' w').hom :=
      fullyFaithfulForget.map_preimage _
    rw [h, hW, hW', hi, hi']
    show (OpenClosedBordism.Hom.ofDiffeo φ.symm _).comp
      ((OpenClosedBordism.Hom.mk (W.sum W')).comp (OpenClosedBordism.Hom.ofDiffeo ψ hψ)) = _
    rw [OpenClosedBordism.Hom.mk_comp_ofDiffeo, OpenClosedBordism.Hom.ofDiffeo_comp_mk]
  · refine (((MarkedSurface.HasDatum.ofBordism_sum hd he).relabelOut hψ hc'.reverse).relabelIn
      hφ.diffeomorph_symm (hc.symm φ.symm_apply_apply)).of_iso ?_
    exact
      { compEquiv := Equiv.refl _
        circ_eq := fun c => by
          rcases c with c | c <;>
            obtain ⟨x | x, rfl⟩ := (Circles.append _ _).symm.surjective c <;>
            simp [SurfaceDatum.relabel, SurfaceDatum.disjointUnion] <;> rfl
        intv_eq := fun a => by
          rcases a with a | a <;>
            obtain ⟨x | x, rfl⟩ := (Intervals.append _ _).symm.surjective a <;>
            simp [SurfaceDatum.relabel, SurfaceDatum.disjointUnion] <;> rfl
        succ_eq := Equiv.ext fun a => by
          rcases a with a | a <;>
            obtain ⟨x | x, rfl⟩ := (Intervals.append _ _).symm.surjective a <;>
            simp [SurfaceDatum.relabel, SurfaceDatum.disjointUnion, Equiv.permCongr_apply]
        windows_eq := fun _ => rfl
        genus_eq := fun _ => rfl }

end OpenClosedWord
