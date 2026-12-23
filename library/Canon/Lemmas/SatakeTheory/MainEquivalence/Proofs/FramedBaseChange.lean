import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.FrameCover
import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.CoproductPoint
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.AffineSystems
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.FamilyEdges

/-!
# Families of local systems with a frame

A map of torsors with connection makes the families of local systems base changes along the same map
of algebras, up to isomorphisms.  So every family has a smooth and faithfully flat base change with
a frame at a point of the curve.

## Main results

* `SatakeTheory.MainEquivalence.AffineFamily.IsGivenBy.exists_isBaseChange_of_hom`
* `SatakeTheory.MainEquivalence.AffineFamily.IsGivenBy.exists_frameAt`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite ClassicalLanglands LanglandsStatement
  DerivedGeometry InfinityCat SSet DerivedGeometry.Prestack
open ClassicalLanglands.BunG (TwoChartTorsor)

namespace SatakeTheory.MainEquivalence

/-- Every edge between points over ordinary algebras lies over a map of algebras, up to homotopy. -/
theorem exists_classOver_eq {k : Type u} [Field k] {Y : Prestack k} {y y' : Y.points _⦋0⦌}
    {A A' : CommAlgCat.{u} k} (h : Y.proj.app _ y = DerivedGeometry.discreteVertex A)
    (h' : Y.proj.app _ y' = DerivedGeometry.discreteVertex A') (e : Edge y y') : ∃ m : A ⟶ A',
      classOver Y.proj h h' (edgeClass e) = edgeClass (discreteEdge m) ∧
        (IsInvertibleEdge e → IsIso m) := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Y
  obtain ⟨a, ha⟩ := TwoCells.exists_homMk_eq (classOver Y.proj h h' (edgeClass e))
  obtain ⟨m, hm⟩ := exists_homMk_eq_discreteEdge a
  have hm' := ha.symm.trans hm.symm
  refine ⟨m, hm', fun he => ?_⟩
  have hi : IsIso (classOver Y.proj h h' (edgeClass e)) :=
    have : IsIso (imageClass Y.proj (edgeClass e)) :=
      have := (isInvertibleEdge_iff_isIso_class e).1 he
      Functor.map_isIso (Truncated.mapHomotopyCategory ((truncation 2).map Y.proj))
        (Truncated.HomotopyCategory.homMk e.toTruncated)
    inferInstanceAs (IsIso (_ ≫ _ ≫ _))
  let G := nerveClasses (animatedAlgebras.ofAlgebraFunctor k)
  have : G.Full := full_nerveClasses (animatedAlgebras.isEquivalence_ofAlgebraToDiscrete k)
  have : G.Faithful := faithful_nerveClasses (animatedAlgebras.isEquivalence_ofAlgebraToDiscrete k)
  have : IsIso (G.map m) := (congrArg IsIso hm').mp hi
  exact isIso_of_fully_faithful G m

namespace AffineFamily

variable {k : Type u} [Field k] [CharZero k] {R R' : Type u} [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R']

/-- The functions on the spectrum of `R`, by their values. -/
private def valueEquiv {Y : Prestack k} (F : AffineFamily Y R) : R ≃ₐ[k] R :=
  F.functions.trans (AlgEquiv.ofBijective (ordinaryValue F.proj_point)
    (bijective_ordinaryValue F.proj_point F.isStronglyInitial_point))

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {BG : Prestack k} {φ : SystemMap H X BG}
  {F : AffineFamily (localSystems X BG) R}
  {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}

/-- **Maps of torsors with connection** make the families of local systems base changes, along the
same map of algebras up to isomorphisms. -/
theorem IsGivenBy.exists_isBaseChange_of_hom (h : F.IsGivenBy φ A)
    {F' : AffineFamily (localSystems X BG) R'}
    {A' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (h' : F'.IsGivenBy φ A')
    (m : A ⟶ A') : ∃ (f : R →ₐ[k] R') (σ : R ≃ₐ[k] A.toBunPoint.algebra)
      (σ' : R' ≃ₐ[k] A'.toBunPoint.algebra), (∀ r, σ' (f r) = m.toBunHom.map.hom (σ r)) ∧
        letI := f.toRingHom.toAlgebra
        F.IsBaseChange F' := by
  have := animatedAlgebras.quasicategory k
  have := (localSystems X BG).property.innerFibration
  have := pointSlice.quasicategory_base (localSystems X BG)
  obtain ⟨E, hE⟩ := h
  obtain ⟨D', hD'⟩ := h'
  obtain ⟨D, hD, -⟩ := exists_inverse_edge hD'
  let M := (nerve.edgeMk (ObjectProperty.homMk m : (⟨A, trivial⟩ :
    (⊤ : ObjectProperty (LocalSystemPoint X _)).FullSubcategory) ⟶ ⟨A', trivial⟩)).map φ.left
  have hF : (localSystems X BG).proj.app _ ((Hom.points F.map).app _ F.point) =
      DerivedGeometry.discreteVertex (.of k R) := (ConcreteCategory.congr_hom (NatTrans.congr_app
        (Hom.points_proj F.map) (op ⦋0⦌)) F.point).trans F.proj_point
  have hF' : (localSystems X BG).proj.app _ ((Hom.points F'.map).app _ F'.point) =
      DerivedGeometry.discreteVertex (.of k R') := (ConcreteCategory.congr_hom (NatTrans.congr_app
        (Hom.points_proj F'.map) (op ⦋0⦌)) F'.point).trans F'.proj_point
  have hA := proj_objectPoint φ ⟨A, trivial⟩
  have hA' := proj_objectPoint φ ⟨A', trivial⟩
  obtain ⟨a, ha, hi⟩ := exists_classOver_eq hF hA E
  obtain ⟨d, hd, hj⟩ := exists_classOver_eq hA' hF' D
  have := hi hE
  have := hj hD
  have hM : classOver (localSystems X BG).proj hA hA' (edgeClass M) =
      edgeClass (discreteEdge m.toBunHom.map) :=
    classOver_edgeClass _ _ _ _ _ (proj_edgeMk φ _)
  let G := nerveClasses (animatedAlgebras.ofAlgebraFunctor k)
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (edgeClass E ≫ edgeClass M ≫ edgeClass D)
  have he' : classOver (localSystems X BG).proj hF hF' (edgeClass e) =
      edgeClass (discreteEdge (a ≫ m.toBunHom.map ≫ d)) := by
    refine (congrArg (classOver _ hF hF') he).trans ((classOver_comp _ hF hA hF' _ _).trans ?_)
    refine ((congrArg (· ≫ _) ha).trans (congrArg (_ ≫ ·) ((classOver_comp _ hA hA' hF' _ _).trans
      ((congrArg (· ≫ _) hM).trans (congrArg (_ ≫ ·) hd))))).trans ?_
    exact ((G.map_comp _ _).trans (congrArg (G.map a ≫ ·) (G.map_comp _ _))).symm
  obtain ⟨e', he'⟩ := exists_edge_over_of_classOver _ hF hF' e he'
  let α := CommAlgCat.algEquivOfIso (asIso a)
  let δ := CommAlgCat.algEquivOfIso (asIso d)
  let f : R →ₐ[k] R' := (F'.valueEquiv.symm.toAlgHom.comp
    (a ≫ m.toBunHom.map ≫ d).hom).comp F.valueEquiv.toAlgHom
  have hf (r : R) : F'.valueEquiv (f r) = (a ≫ m.toBunHom.map ≫ d).hom (F.valueEquiv r) :=
    F'.valueEquiv.apply_symm_apply _
  refine ⟨f, F.valueEquiv.trans α, F'.valueEquiv.trans δ.symm,
    fun r => (congrArg δ.symm (hf r)).trans (δ.symm_apply_apply _), ?_⟩
  let := f.toRingHom.toAlgebra
  exact F.isBaseChange_of_edge F' he' hf

/-- **Every family has a base change with a frame** at a point of the curve, along a smooth and
faithfully flat map of algebras. -/
theorem IsGivenBy.exists_frameAt [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
    [Algebra.FinitePresentation k H] (hH : HopfAlgebra.IsReductive k H)
    {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
    {C : Picard.TwoChartCover X.hom} {E : C.toTwoChartCurve.CoordinateFields} (hE : E.IsDual)
    (w : C.toTwoChartCurve.A →ₐ[k] k) (h : F.IsGivenBy φ A) :
    ∃ (A' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))
      (T : TwoChartTorsor H C.toTwoChartCurve A'.toBunPoint.algebra) (D : T.Connection E)
      (F' : AffineFamily (localSystems X BG) A'.toBunPoint.algebra)
      (f : R →ₐ[k] A'.toBunPoint.algebra), A'.IsGivenBy D ∧ Nonempty (T.FrameAt w) ∧
        F'.IsGivenBy φ A' ∧ f.toRingHom.Smooth ∧ f.toRingHom.FaithfullyFlat ∧
          letI := f.toRingHom.toAlgebra
          F.IsBaseChange F' := by
  have := hH.1
  obtain ⟨T₀, D₀, hD₀⟩ := A.exists_isGivenBy (C := C) (F := E)
  obtain ⟨R', _, _, g, T, hg, hg', ⟨c⟩, hT⟩ := T₀.exists_frameCover w
  obtain ⟨D, hD⟩ := c.exists_carries D₀
  obtain ⟨P, κ, hA'⟩ := LocalSystemPoint.exists_isGivenBy_of_connection hE D
  let A' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨⟨.of k R', P⟩, κ⟩
  obtain ⟨m, hm⟩ := hD₀.exists_hom (A' := A') hE hA' hD
  obtain ⟨F', hF'⟩ := exists_affineFamily hH hη φ A'
  obtain ⟨f, σ, σ', hf, hb⟩ := h.exists_isBaseChange_of_hom hF' m
  have hf' : f.toRingHom = σ'.symm.toRingEquiv.toRingHom.comp
      (g.toRingHom.comp σ.toRingEquiv.toRingHom) := RingHom.ext fun r =>
    (σ'.symm_apply_apply (f r)).symm.trans (congrArg σ'.symm ((hf r).trans
      (congrArg (fun g => g (σ r)) hm)))
  refine ⟨A', T, D, F', f, hA', hT, hF', hf' ▸ ?_, hf' ▸ ?_, hb⟩
  · exact RingHom.Smooth.respectsIso.1 _ _ (RingHom.Smooth.respectsIso.2 _ _ hg)
  · exact RingHom.FaithfullyFlat.respectsIso.1 _ _ (RingHom.FaithfullyFlat.respectsIso.2 _ _ hg')

end AffineFamily

end SatakeTheory.MainEquivalence
