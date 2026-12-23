import Canon.Lemmas.ClassicalLanglands.Picard.StackSplit.LocallyIsoOverBase
import Canon.Lemmas.ClassicalLanglands.SquareRoot.FrameTensor
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Descent.ZariskiSheaf

/-!
# The rigidified class of a line bundle

Let `(X, x)` be a pointed scheme over `B` such that functions on opens of every `B`-scheme `S`
give all functions over their preimages in `X ×_B S`. A line bundle `L` on `X ×_B S` is locally on
`S` isomorphic to exactly one class of rigidified line bundles, the class of `L`. Two line bundles
with one class and one restriction along `x` are isomorphic, and every pair of a class and a line
bundle on `S` occurs.

## Main results

* `AlgebraicGeometry.existsUnique_class`, `AlgebraicGeometry.classOf`.
* `AlgebraicGeometry.exists_lineBundle_classOf_eq`: all pairs occur.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite TopologicalSpace

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry

open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules

variable {B : Scheme.{u}} {X : Over B} (x : 𝟙_ (Over B) ⟶ X)
  (hS : ∀ (S : Over B) (V : S.left.Opens), Function.Surjective ((snd X S).left.app V))

include hS

/-- Rigidified bundles isomorphic locally on the base have one class. -/
theorem mk_eq_mk {S : Over B} {M M' : RigidifiedLineBundle x S}
    (h : IsLocallyIsoOverBase M.bundle.1 M'.bundle.1) :
    (Quotient.mk'' M : (rigidifiedPicard x).obj (op S)) = Quotient.mk'' M' := by
  obtain ⟨e, he⟩ := exists_iso_map_eq x hS M.bundle.2 M'.bundle.2 h
    (M.rigidification ≪≫ M'.rigidification.symm)
  refine Quotient.sound ⟨e, (congrArg (· ≫ _) he).trans ?_⟩
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) M'.rigidification.inv_hom_id).trans (Category.comp_id _))

/-- Every line bundle on `X ×_B S` is locally on `S` isomorphic to exactly one rigidified class. -/
theorem existsUnique_class {S : Over B} (L : (X ⊗ S).left.Modules) (hL : L.IsInvertible) :
    ∃! c : (rigidifiedPicard x).obj (op S), ∃ M : RigidifiedLineBundle x S,
      Quotient.mk'' M = c ∧ IsLocallyIsoOverBase M.bundle.1 L := by
  choose V hqV hV using hL.pullback (sectionAlong x S).left
  let U (q : S.left) : Over B := Over.mk ((V q).ι ≫ S.hom)
  let j (q : S.left) : U q ⟶ S := Over.homMk (V q).ι
  have : ∀ q, IsOpenImmersion (j q).left := fun q ↦ inferInstanceAs (IsOpenImmersion (V q).ι)
  have hcov : ⨆ q, (j q).left.opensRange = ⊤ := eq_top_iff.2 fun q _ ↦
    Opens.mem_iSup.2 ⟨q, (Scheme.Opens.opensRange_ι (V q)).ge (hqV q)⟩
  let M (q : S.left) : RigidifiedLineBundle x (U q) :=
    { bundle := ⟨(Scheme.Modules.pullback (X ◁ j q).left).obj L, hL.pullback _⟩
      rigidification := squareIso (sectionAlong_naturality x (j q)) L ≪≫
        ((restrictFunctorIsoPullback (V q).ι).app _).symm ≪≫ (hV q).some }
  let c (q : S.left) : (rigidifiedPicard x).obj (op (U q)) := Quotient.mk'' (M q)
  have hc : Presieve.Arrows.Compatible (rigidifiedPicard x) j c := fun q r R a b h ↦ by
    change (Quotient.mk'' ((M q).pullback a) : (rigidifiedPicard x).obj (op R)) =
      Quotient.mk'' ((M r).pullback b)
    exact mk_eq_mk x hS (.of_iso (pullbackWhiskerIso a (j q) L ≪≫
      (pullbackCongr (by rw [h])).app L ≪≫ (pullbackWhiskerIso b (j r) L).symm))
  obtain ⟨t, ht, -⟩ := (Presieve.isSheafFor_arrows_iff _ _).1
    (isSheafFor_rigidifiedPicard x (hS S) j hcov) c hc
  obtain ⟨N, rfl⟩ := Quotient.exists_rep t
  refine ⟨Quotient.mk'' N, ⟨N, rfl, fun q ↦ ?_⟩, ?_⟩
  · obtain ⟨e, -⟩ : (N.pullback (j q)).Isomorphic (M q) :=
      Quotient.exact (s := RigidifiedLineBundle.setoid x (U q)) (ht q)
    exact ⟨U q, j q, inferInstance, ⟨⟨q, hqV q⟩, rfl⟩, ⟨e⟩⟩
  · rintro _ ⟨N', rfl, hN'⟩
    refine mk_eq_mk x hS (hN'.trans (IsLocallyIsoOverBase.symm fun q ↦ ?_))
    obtain ⟨e, -⟩ : (N.pullback (j q)).Isomorphic (M q) :=
      Quotient.exact (s := RigidifiedLineBundle.setoid x (U q)) (ht q)
    exact ⟨U q, j q, inferInstance, ⟨⟨q, hqV q⟩, rfl⟩, ⟨e⟩⟩

/-- The class of a line bundle on `X ×_B S`. -/
def classOf {S : Over B} (L : (X ⊗ S).left.LineBundle) : (rigidifiedPicard x).obj (op S) :=
  (existsUnique_class x hS L.1 L.2).exists.choose

lemma classOf_spec {S : Over B} (L : (X ⊗ S).left.LineBundle) :
    ∃ M : RigidifiedLineBundle x S, Quotient.mk'' M = classOf x hS L ∧
      IsLocallyIsoOverBase M.bundle.1 L.1 :=
  (existsUnique_class x hS L.1 L.2).exists.choose_spec

lemma classOf_eq {S : Over B} {L : (X ⊗ S).left.LineBundle} (M : RigidifiedLineBundle x S)
    (h : IsLocallyIsoOverBase M.bundle.1 L.1) : classOf x hS L = Quotient.mk'' M :=
  (existsUnique_class x hS L.1 L.2).unique (classOf_spec x hS L) ⟨M, rfl, h⟩

/-- The class is natural. -/
lemma classOf_pullback {S T : Over B} (f : T ⟶ S) (L : (X ⊗ S).left.LineBundle) :
    classOf x hS ((Scheme.LineBundle.pullback (X ◁ f).left).obj L) =
      (rigidifiedPicard x).map f.op (classOf x hS L) := by
  obtain ⟨M, hM, h⟩ := classOf_spec x hS L
  rw [← hM]
  exact classOf_eq x hS (M.pullback f) (h.pullback f)

/-- Line bundles have one class exactly when they are isomorphic locally on the base. -/
lemma classOf_eq_classOf_iff {S : Over B} (L L' : (X ⊗ S).left.LineBundle) :
    classOf x hS L = classOf x hS L' ↔ IsLocallyIsoOverBase L.1 L'.1 := by
  obtain ⟨M, hM, h⟩ := classOf_spec x hS L
  obtain ⟨M', hM', h'⟩ := classOf_spec x hS L'
  refine ⟨fun heq ↦ ?_, fun hiso ↦ (classOf_eq x hS M (h.trans hiso)).trans hM |>.symm⟩
  obtain ⟨e, -⟩ : M.Isomorphic M' :=
    Quotient.exact (s := RigidifiedLineBundle.setoid x S) (hM.trans (heq.trans hM'.symm))
  exact h.symm.trans ((IsLocallyIsoOverBase.of_iso e).trans h')

/-- Every pair of a rigidified class and a line bundle on the base comes from a line bundle. -/
theorem exists_lineBundle_classOf_eq {S : Over B} (c : (rigidifiedPicard x).obj (op S))
    (N : S.left.LineBundle) :
    ∃ L : (X ⊗ S).left.LineBundle, classOf x hS L = c ∧
      Nonempty ((Scheme.Modules.pullback (sectionAlong x S).left).obj L.1 ≅ N.1) := by
  obtain ⟨M, rfl⟩ := Quotient.exists_rep c
  let P : (X ⊗ S).left.Modules := (Scheme.Modules.pullback (snd X S).left).obj N.1
  have hP : P.IsInvertible := N.2.pullback _
  have hloc : IsLocallyIsoOverBase M.bundle.1 (Scheme.Modules.tensorObj M.bundle.1 P) := fun q ↦ by
    obtain ⟨V, hq, ⟨τ⟩⟩ := N.2 q
    let j : Over.mk (V.ι ≫ S.hom) ⟶ S := Over.homMk V.ι
    have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion V.ι)
    have := M.bundle.2.isVectorBundle.isIso_tensorPullback (X ◁ j).left hP.isVectorBundle
    let r := tensorSwap ((Scheme.Modules.pullback (X ◁ j).left).obj M.bundle.1)
      (structureModule (X ⊗ Over.mk (V.ι ≫ S.hom)).left) ≪≫ tensorUnitIso _
    exact ⟨_, j, inferInstance, ⟨⟨q, hq⟩, rfl⟩,
      ⟨r.symm ≪≫ tensorMapIso (Iso.refl _)
        ((squareIso (s' := (X ◁ j).left) (isPullback_whiskerLeft_left X j).w N.1 ≪≫
          (Scheme.Modules.pullback _).mapIso
            (((restrictFunctorIsoPullback V.ι).app N.1).symm ≪≫ τ) ≪≫
          pullbackUnitIso _).symm) ≪≫
        (asIso (tensorPullback (X ◁ j).left M.bundle.1 P)).symm⟩⟩
  let L : (X ⊗ S).left.LineBundle := ⟨_, hloc.symm.isInvertible M.bundle.2⟩
  refine ⟨L, classOf_eq x hS (L := L) M hloc, ⟨?_⟩⟩
  have := M.bundle.2.isVectorBundle.isIso_tensorPullback (sectionAlong x S).left hP.isVectorBundle
  exact asIso (tensorPullback (sectionAlong x S).left M.bundle.1 P) ≪≫
    tensorMapIso M.rigidification ((pullbackComp _ _).app N.1 ≪≫
      (pullbackCongr (sectionAlong_snd x S)).app N.1 ≪≫ (pullbackId S.left).app N.1) ≪≫
    tensorUnitIso N.1

end SatakeTheory.RankOne.AlgebraicGeometry

end
