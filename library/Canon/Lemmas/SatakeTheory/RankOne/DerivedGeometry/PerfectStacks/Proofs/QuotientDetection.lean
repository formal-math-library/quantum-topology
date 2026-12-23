import Canon.DerivedGeometry.QuotientStack
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.LocallyTrivial
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.IndProper.Proofs.SurjectionConservative
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.AffineProjection
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothDescent.CoveredVanishing

/-!
# Pullback to the atlas of a quotient stack detects zero sheaves

As torsors are étale locally trivial, every point of a quotient stack `X/G` comes from `X` over
an étale covering of its algebra.  So a sheaf on `X/G` is zero when its pullback to `X` is.

## Main results

* `DerivedGeometry.IsQuotientStack.exists_covering_point`: the covering.
* `DerivedGeometry.IsQuotientStack.isZero_hoObj_of_isZero_pullback`,
  `DerivedGeometry.IsQuotientStack.isZero_of_isZero_pullback`: detection.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne _root_.DerivedGeometry

variable {k : Type u}

/-- **Every point of a quotient stack lifts to the atlas over an étale covering of its
algebra.** -/
theorem IsQuotientStack.exists_covering_point [CommRing k] [Algebra ℚ k]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {H : Type u} [CommRing H] [HopfAlgebra k H]
    {X Z : Prestack k} {q : X ⟶ Z} (hq : IsQuotientStack k H q) (z : Z.points _⦋0⦌) :
    ∃ (c : X.points _⦋0⦌) (e : SSet.Edge z ((Prestack.Hom.points q).app _ c)),
      (e.map Z.proj).edge ∈ etaleCoverings k := by
  obtain ⟨-, BG, η, f, e, hη, he, hq⟩ := hq
  obtain ⟨hX, hY, g, -, hge⟩ := id he
  obtain ⟨h, h₀, h₁, hh⟩ := hge.symm
  have := animatedAlgebras.quasicategory k
  have : InnerFibration BG.obj.hom := BG.property.innerFibration
  have : Quasicategory BG.obj.left := quasicategory_of_innerFibration BG.obj.hom
  have : InnerFibration Z.obj.hom := Z.property.innerFibration
  have : Quasicategory Z.obj.left := quasicategory_of_innerFibration Z.obj.hom
  obtain ⟨y, ε, hε, ⟨a⟩⟩ := exists_covering_edge_trivialTorsor hT hη (f.left.app _ z)
  have hf : BG.obj.hom.app _ (f.left.app _ z) = Z.obj.hom.app _ z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w f) (op ⦋0⦌)) z
  obtain ⟨z₁, d, -, hd⟩ := SSet.leftFibrations.exists_edge_lift (q := Z.obj.hom) Z.property z
    ((ε.map BG.obj.hom).ofEq hf rfl)
  obtain ⟨l, -⟩ := BG.property.exists_edge_over_compStruct ε (d.map f.left)
    (Edge.CompStruct.compId (ε.map BG.obj.hom)) rfl
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w f) (op ⦋1⦌)) d.edge).trans hd)
  obtain ⟨b, -⟩ := InfinityCat.exists_compStruct a l
  let w : (basePointFibre f (η.left.app _ (trivialTorsor k H))).left _⦋0⦌ :=
    ⟨(z₁, altSlice.coconeVertexOf (snd _ _ ≫ SSet.yonedaEquiv.symm b.edge) _
      (by rw [InfinityCat.ι₀_snd_yonedaEquiv_symm, b.src_eq])
      (by rw [InfinityCat.ι₁_snd_yonedaEquiv_symm, b.tgt_eq])), by
        change f.left.app _ z₁ = _
        exact (SSet.yonedaEquiv_const _).symm⟩
  let m := MapEdge.component h h₀ h₁ w
  have hm : InfinityCat.IsInvertibleEdge m :=
    isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hh w)
  let m' : SSet.Edge z₁ ((Prestack.Hom.points q).app _ (g.app _ w)) :=
    (m.map (basePointFibre.fst f _).left).ofEq rfl
      (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun φ => φ.left) hq) (op ⦋0⦌))
        (g.app _ w))
  obtain ⟨n, ⟨s⟩⟩ := InfinityCat.exists_compStruct d m'
  have hi : InfinityCat.IsInvertibleEdge (m'.map Z.proj) :=
    isInvertibleEdge_of_edge_eq (f := (m.map (basePointFibre.fst f _).left).map Z.proj) rfl
      ((hm.map _).map _)
  exact ⟨g.app _ w, n, animatedAlgebras.IsEtale.comp (s.map Z.proj)
      ((congrArg animatedAlgebras.IsEtale hd).mpr hε.1)
      (animatedAlgebras.isEtale_of_isInvertibleEdge _ hi),
    animatedAlgebras.IsFaithfullyFlat.comp (s.map Z.proj)
      ((congrArg animatedAlgebras.IsFaithfullyFlat hd).mpr hε.2)
      (animatedAlgebras.isFaithfullyFlat_of_isInvertibleEdge _ hi)⟩

variable [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {X Z : Prestack k} {q : X ⟶ Z}

/-- **A sheaf on a quotient stack is zero if its pullback to the atlas is.** -/
theorem IsQuotientStack.isZero_hoObj_of_isZero_pullback (hq : IsQuotientStack k H q)
    (F : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌)
    (hF : IsZero (hoObj ((Prestack.underlyingPullback q).app _ F))) : IsZero (hoObj F) := by
  have hT := isEquivalence_toAnimated (k := k)
  have hdet := fun Y : Prestack k => (Prestack.qcoh_stable_cocomplete
    (isCoCartesianFibration_moduleFamilyProj k) exists_isPresentable_moduleCategory
    (fun R => isStableCategory_moduleCategory R) exists_adjunction_baseChange Y).2.2
  have hvan := (Prestack.isZero_hoObj_iff_forall_homologyVanishes
    (Prestack.isStableCategory_qcoh X) (hdet X) _).1 hF
  exact (Prestack.isZero_hoObj_iff_forall_homologyVanishes
    (Prestack.isStableCategory_qcoh Z) (hdet Z) F).2 fun y n =>
      Prestack.forall_homologyVanishes_of_covered hT q
        (fun z => let ⟨c, e, he⟩ := hq.exists_covering_point hT z; ⟨c, e, he.2⟩) F
        (fun x a => hvan x n a) y

/-- **Pullback to the atlas of a quotient stack detects zero objects** of the monoidal homotopy
category. -/
theorem IsQuotientStack.isZero_of_isZero_pullback (hm : IsCoCartesianFamily (moduleFamilyProj k))
    (hq : IsQuotientStack k H q)
    (M : Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm Z)))
    (hM : IsZero ((Prestack.pullbackColourMap hm q).obj M)) : IsZero M := by
  let hQ := Prestack.isSymMonFunctor_pullback hm q
  let LX := underlyingToColours (Prestack.qcohMonoidal hm X)
  let LZ := underlyingToColours (Prestack.qcohMonoidal hm Z)
  have := isEquivalence_underlyingToColours (Prestack.qcohMonoidal hm X)
  have := isEquivalence_underlyingToColours (Prestack.qcohMonoidal hm Z)
  let i := LZ.objObjPreimageIso M
  obtain ⟨F, hF⟩ := Truncated.HomotopyCategory.mk_surjective (LZ.objPreimage M)
  have h : IsZero (LX.obj ((HoCat.functor (underlyingFunctor (C := Prestack.qcohMonoidal hm Z)
      (D := Prestack.qcohMonoidal hm X) hQ)).obj (LZ.objPreimage M))) :=
    (hM.of_iso ((Prestack.pullbackColourMap hm q).mapIso i)).of_iso
      ((underlyingToColoursIso (C := Prestack.qcohMonoidal hm Z)
        (D := Prestack.qcohMonoidal hm X) hQ).app _).symm
  have hP : IsZero (LZ.objPreimage M) := by
    rw [← hF] at h ⊢
    exact hq.isZero_hoObj_of_isZero_pullback F (IsZero.of_full_of_faithful_of_isZero LX _ h)
  exact (IsZero.of_full_of_faithful_of_isZero LZ.inv _
    (hP.of_iso (LZ.asEquivalence.unitIso.app _).symm)).of_iso i.symm

end SatakeTheory.RankOne.DerivedGeometry
