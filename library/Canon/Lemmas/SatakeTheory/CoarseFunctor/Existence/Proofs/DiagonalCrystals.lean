import Canon.Lemmas.InfinityCat.RestrictionWhisker
import Canon.Lemmas.InfinityCat.SegalFibrationHomotopy
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.Products
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.DiagonalMorphisms
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.LabelChange
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TupleLabels

/-!
# Half-twisted crystals supported on diagonals

A map of labels places the points with a tuple on a diagonal as a base change of that diagonal.  So
morphisms of half-twisted crystals out of one supported there are those of its pullback along the
map of labels, and every sheaf over the diagonal is the restriction of a sheaf supported there.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.CoarseFunctor.isPullback_bundleRelabel`: the base change.
* `SatakeTheory.CoarseFunctor.exists_acyclicOver_sheafPullback_iso`: sheaves over a diagonal.
* `SatakeTheory.CoarseFunctor.bijective_map_labelPullback`: morphisms.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite DerivedGeometry InfinityCat
  LanglandsStatement SSet ClassicalLanglands LanglandsTheory DerivedGeometry.Prestack
  SatakeTheory.ModuleFibre SatakeTheory.Tori DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Bijectivity on morphisms between two objects, along a square of functors. -/
theorem bijective_map_along_square {A B A' B' : Type*} [Category* A] [Category* B] [Category* A']
    [Category* B'] {E : A ⥤ A'} {E' : B ⥤ B'} {R : A ⥤ B} {G : A' ⥤ B'} (θ : R ⋙ E' ≅ E ⋙ G)
    {z v : A} (hE : Function.Bijective fun t : z ⟶ v => E.map t)
    (hG : Function.Bijective fun t : E.obj z ⟶ E.obj v => G.map t)
    (hE' : Function.Bijective fun t : R.obj z ⟶ R.obj v => E'.map t) :
    Function.Bijective fun t : z ⟶ v => R.map t := by
  refine (Function.Bijective.of_comp_iff' hE' _).1 ?_
  have e : (fun t : R.obj z ⟶ R.obj v => E'.map t) ∘ (fun t : z ⟶ v => R.map t) =
      ((θ.symm.app z).homCongr (θ.symm.app v)) ∘ (fun t => G.map t) ∘ fun t => E.map t :=
    funext fun t => by
      have h : E'.map (R.map t) ≫ θ.hom.app v = θ.hom.app z ≫ G.map (E.map t) :=
        θ.hom.naturality t
      simp [Iso.homCongr, ← reassoc_of% h]
  exact e ▸ (Equiv.bijective _).comp (hG.comp hE)

section

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} (B : ClassicalPrestack k)
  {ι κ : Type u} (φ : ι → κ)

/-- **Points with a tuple on a diagonal.** -/
theorem isPullback_bundleRelabel :
    IsPullback (ClassicalPrestack.deRhamMap (bundleRelabel (X := X) B φ)).hom.left
      (Tori.tuplePart B κ).hom.left (Tori.tuplePart B ι).hom.left
        (tuplesDiagonal X φ).hom.left := by
  have hι := isIso_lift_bundlePart X B ι
  have hκ := isIso_lift_bundlePart X B κ
  let F : Prestack k ⥤ SSet.{u + 1} := ObjectProperty.ι _ ⋙ Over.forget _
  refine (isPullback_prodMap_id B.deRham (tuplesDiagonal X φ)).of_iso'
    (F.mapIso (asIso (prod.lift (bundlePart X B κ) (Tori.tuplePart B κ))))
    (F.mapIso (asIso (prod.lift (bundlePart X B ι) (Tori.tuplePart B ι))))
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · refine congrArg F.map (?_ : prod.lift (bundlePart X B κ) (Tori.tuplePart B κ) ≫
      prod.map (𝟙 _) (tuplesDiagonal X φ) = ClassicalPrestack.deRhamMap (bundleRelabel B φ) ≫
        prod.lift (bundlePart X B ι) (Tori.tuplePart B ι))
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, Prestack.prod.map_fst, Prestack.prod.lift_fst,
        bundleRelabel_bundlePart, Category.comp_id, Prestack.prod.lift_fst]
    · rw [Category.assoc, Category.assoc, Prestack.prod.map_snd, Prestack.prod.lift_snd,
        bundleRelabel_tuplePart, ← Category.assoc, Prestack.prod.lift_snd]
  · exact (congrArg F.map (Prestack.prod.lift_snd _ _)).trans (Category.comp_id _).symm
  · exact (congrArg F.map (Prestack.prod.lift_snd _ _)).trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

end

variable {k : Type u} [Field k] [CharZero k]

/-- Having no homology over a locus only depends on the isomorphism class. -/
theorem acyclicOver_of_iso {W : ClassicalPrestack k} {S O : Set W.obj} (h : CutOut W S O)
    {U : Prestack k} {t : U ⟶ deRham W} {N N' : qcohHo.obj (op U)} (i : N ≅ N')
    (hN : AcyclicOver t O N) : AcyclicOver t O N' :=
  have hA := subprestack.preimage_closed h.deRhamSet_open_closed t
  (isZero_sheafPullback_subprestackMap_iff hA _).1 (((sheafPullback _).mapIso i).isZero_iff.1
    ((isZero_sheafPullback_subprestackMap_iff hA _).2 hN))

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- **Sheaves over a diagonal** are restrictions of sheaves supported there. -/
theorem exists_acyclicOver_sheafPullback_iso {ι κ : Type u} [Fintype ι] {φ : ι → κ}
    (hφ : Function.Surjective φ) {U V : Prestack k} {p : U ⟶ tuplesDeRham X ι}
    {f : V ⟶ tuplesDeRham X κ} {b : V ⟶ U}
    (sq : IsPullback b.hom.left f.hom.left p.hom.left (tuplesDiagonal X φ).hom.left)
    (M : qcohHo.obj (op V)) :
    ∃ N : qcohHo.obj (op U), AcyclicOver (p ≫ tuplesToPower X ι)
      (avoiding _ (constantOn X (Setoid.ker φ))) N ∧ Nonempty ((sheafPullback b).obj N ≅ M) := by
  obtain ⟨e, he⟩ := exists_iso_constantOn (X := X) hφ
  obtain ⟨E, hE, h⟩ :=
    exists_sheafPullback_eq_of_isPullback (cutOut_constantOn (Setoid.ker φ)) e he sq
  obtain ⟨N, hN, ⟨i⟩⟩ := exists_acyclicOver_restrictTo_iso (p ≫ tuplesToPower X ι)
    (cutOut_constantOn (Setoid.ker φ)) (E.objPreimage M)
  refine ⟨N, hN, ?_⟩
  rw [h]
  exact ⟨E.mapIso i ≪≫ E.objObjPreimageIso M⟩

/-- **Morphisms of half-twisted crystals out of one supported on a diagonal** are those of its
restriction. -/
theorem bijective_map_labelPullback {H : Type u} [CommRing H] [HopfAlgebra k H]
    (L : StackLine (bunStack X (hopfGroup k H))) {m n : ℕ} {g : Fin m → Fin n}
    (hg : Function.Surjective fun i : ULift.{u} (Fin m) => ULift.up.{u} (g i.down))
    {N : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin m))) : SSet.{u + 1}) _⦋0⦌}
    (hN : AcyclicOver (Tori.tuplePart (squareRootGerbe L) _ ≫ tuplesToPower X _) (avoiding _
      (constantOn X (Setoid.ker fun i : ULift.{u} (Fin m) => ULift.up.{u} (g i.down))))
        (hoObj N.1)) (v) :
    Function.Bijective fun t : hoObj N ⟶ v => (mapHo (labelPullback L g)).map t := by
  obtain ⟨v, rfl⟩ := HomotopyCategory.mk_surjective v
  have := quasicategory_qcoh (rootedTuples L m).deRham
  have := quasicategory_qcoh (rootedTuples L n).deRham
  have e := congrArg mapHo (labelPullback_ι L g)
  rw [mapHo_comp, mapHo_comp] at e
  exact bijective_map_along_square (eqToIso e) (bijective_map_ι_fullSubcomplex _ _)
    (hN.bijective_map_sheafPullback hg (isPullback_bundleRelabel (squareRootGerbe L) _) _)
      (bijective_map_ι_fullSubcomplex _ _)

end SatakeTheory.CoarseFunctor

end
