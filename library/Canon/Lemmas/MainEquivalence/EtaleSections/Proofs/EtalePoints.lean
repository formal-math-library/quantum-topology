import Canon.DerivedGeometry.SmoothPoints
import Canon.Lemmas.DerivedGeometry.AffineMorphism.With
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.EtaleLift.AnimatedLift
import Canon.Lemmas.DerivedGeometry.EtaleLift.CotangentEtale
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.DerivedGeometry.QCohTensorColimits
import Canon.Lemmas.InfinityCat.UniversalArrowEnds
import Canon.Lemmas.MainEquivalence.EtaleSections.FlatCriterion
import Canon.Lemmas.MainEquivalence.EtaleSections.Proofs.NilThickenings

/-!
# Étale universal points from injective transport

Let `f` be a map of prestacks that is a left fibration on points, with transports along
nil-thickenings injective.  A universal point of a fibre product of `f` with an affine scheme is
étale over it when it is of finite presentation on `π₀`.

## Main results

* `MainEquivalence.isEtale_edge_of_isTransportInjective`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open CommDGAlgCat DerivedGeometry DerivedGeometry.Prestack InfinityCat

noncomputable section

namespace MainEquivalence

section

variable {k : Type u} [CommRing k] {T : Prestack k} {A B : SemifreeObj k} {p : A.1 ⟶ B.1}
  {x : (dgPoints T : SSet.{u + 1}) _⦋1⦌}
  (hx : (dgPoints.algebra T).app _ x = (algebraEdge p).edge)

include hx

/-- The algebra of an edge of dg points. -/
theorem proj_point_eq :
    T.proj.app _ ((dgPoints.point T).app _ x) = ((algebraEdge p).map (toAnimated k)).edge := by
  have h : T.proj.app _ ((dgPoints.point T).app _ x) =
    (toAnimated k).app _ ((dgPoints.algebra T).app _ x) := x.2
  rw [h, hx]
  rfl

variable [Algebra ℚ k]

/-- A property of maps of rings on `π₀` of an edge of dg points. -/
theorem piZeroMap_point_iff {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : RingHom.RespectsIso P) :
    P (animatedAlgebras.piZeroMap (T.proj.app _ ((dgPoints.point T).app _ x))) ↔
      P (R := A.1.zeroHomology) (S := B.1.zeroHomology) (mapZeroHomology p).toRingHom := by
  refine Iff.trans (iff_of_eq ?_) (piZeroMap_algebraEdge_iff hP p)
  rw [proj_point_eq hx]

/-- An edge of dg points over a flat map that is étale on `H₀` lies over an étale map. -/
theorem isEtale_point (hp : IsFlatMap p) (he : (mapZeroHomology p).toRingHom.Etale) :
    animatedAlgebras.IsEtale (T.proj.app _ ((dgPoints.point T).app _ x)) := by
  rw [proj_point_eq hx]
  exact animatedAlgebras.isEtale_algebraEdge hp
    ((animatedAlgebras.homEquiv_map_piZero_iff RingHom.Etale.respectsIso _).2
      ((piZeroMap_algebraEdge_iff RingHom.Etale.respectsIso p).2 he))

end

open animatedAlgebras

variable {k : Type u} [CommRing k]

/-- Edges with equivalent classes are étale together, among those of finite presentation. -/
theorem isEtale_imp_of_homMk_eq {x y x' y' : (animatedAlgebras k) _⦋0⦌} {e : Edge x y}
    {e' : Edge x' y'} {i : Edge x' x} {j : Edge y y'} (hi : InfinityCat.IsInvertibleEdge i)
    (hj : InfinityCat.IsInvertibleEdge j)
    (h : edgeClass e' = edgeClass i ≫ edgeClass e ≫ edgeClass j)
    {z z' : (animatedAlgebras k) _⦋1⦌} (hz : z = e.edge) (hz' : z' = e'.edge)
    (he : (piZeroMap z).FinitePresentation → IsEtale z) (hfp : (piZeroMap z').FinitePresentation) :
    IsEtale z' := by
  subst hz hz'
  exact IsEtale.of_homMk_eq hi hj h
    (he ((piZeroMap_iff_of_homMk_eq RingHom.finitePresentation_respectsIso hi hj h).2 hfp))

variable [Algebra ℚ k]

section

variable {V T : Prestack k} {g : V ⟶ T} (hg : leftFibrations (Hom.points g))
  (hinj : ∀ a : T.points _⦋1⦌, IsNilThickening (piZeroMap (T.proj.app _ a)) →
    IsTransportInjective (Hom.points g) a)

include hg hinj

/-- An edge of dg points to a universal one is étale. -/
theorem isEtale_point_of_isTransportInjective {s' : (dgPoints T : SSet.{u + 1}) _⦋0⦌}
    {v' : (dgPoints V : SSet.{u + 1}) _⦋0⦌} (hs' : IsStronglyInitial s')
    (hv' : IsStronglyInitial v') (e : Edge s' ((dgPointsMap g).app _ v'))
    (hfp : (piZeroMap (T.proj.app _ ((dgPoints.point T).app _ e.edge))).FinitePresentation) :
    IsEtale (T.proj.app _ ((dgPoints.point T).app _ e.edge)) := by
  have he : IsStronglyInitial (underObjects.ofEdge e) :=
    (isStronglyInitial_app_iff_of_trivialFibration
      (underObjects.trivialFibrations_base_along (dgPointsMap g) hs') _).1
        (by rwa [underObjects.base_ofEdge])
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra T).app _ s')
  obtain ⟨C, hC⟩ := exists_algebraVertex_eq ((dgPoints.algebra V).app _ v')
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq ((e.map (dgPoints.algebra T)).ofEq hR.symm hC.symm)
  replace hφ : (dgPoints.algebra T).app _ e.edge = (algebraEdge φ).edge := hφ.symm
  obtain ⟨hflat, het⟩ := isFlatMap_and_etale_of_isTransportInjective
    (leftFibrations_dgPointsAlgebra T) (leftFibrations_dgPointsMap g hg)
    (fun A B p x hx hs hn => .of_isPullback (isPullback_dgPointsMap g) (hinj _
      ((piZeroMap_point_iff hx respectsIso_isNilThickening).2 ⟨hs, hn⟩))) he hφ
    ((piZeroMap_point_iff hφ RingHom.finitePresentation_respectsIso).1 hfp)
  exact isEtale_point hφ hflat het

/-- **A map of affine prestacks with injective transports along nil-thickenings is étale.** -/
theorem isEtale_of_isTransportInjective (hT : InfinityCat.IsEquivalence (toAnimated k))
    {s : T.points _⦋0⦌} (hs : IsStronglyInitial s) {v : V.points _⦋0⦌} (hv : IsStronglyInitial v)
    (e : Edge s ((Hom.points g).app _ v))
    (hfp : (piZeroMap (T.proj.app _ e.edge)).FinitePresentation) :
    IsEtale (T.proj.app _ e.edge) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨s', hs'⟩ := (exists_isStronglyInitial_iff_of_isEquivalence
    (isEquivalence_dgPoints_fst hT T)).2 ⟨s, hs⟩
  obtain ⟨v', hv'⟩ := (exists_isStronglyInitial_iff_of_isEquivalence
    (isEquivalence_dgPoints_fst hT V)).2 ⟨v, hv⟩
  obtain ⟨e'⟩ := hs'.nonempty_edge ((dgPointsMap g).app _ v')
  have ha : IsStronglyInitial ((dgPoints.point T).app _ s') :=
    (isEquivalence_dgPoints_fst hT T).isStronglyInitial_app hs'
  have hb : IsStronglyInitial ((dgPoints.point V).app _ v') :=
    (isEquivalence_dgPoints_fst hT V).isStronglyInitial_app hv'
  let ε : Edge ((dgPoints.point T).app _ s') ((Hom.points g).app _ ((dgPoints.point V).app _ v')) :=
    e'.map (dgPoints.point T)
  obtain ⟨i⟩ := hs.nonempty_edge ((dgPoints.point T).app _ s')
  obtain ⟨j⟩ := hb.nonempty_edge v
  obtain ⟨r⟩ := hs.nonempty_edge ((Hom.points g).app _ ((dgPoints.point V).app _ v'))
  obtain ⟨t⟩ := hs.nonempty_compStruct i ε r
  obtain ⟨t'⟩ := hs.nonempty_compStruct r (j.map (Hom.points g)) e
  have hi := (hs.isInvertibleEdge ha i).map T.proj
  have hj := ((hb.isInvertibleEdge hv j).map (Hom.points g)).map T.proj
  have h := ((congrArg (· ≫ _) ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t.map T.proj⟩)).trans
    ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t'.map T.proj⟩)).symm.trans (Category.assoc _ _ _)
  exact isEtale_imp_of_homMk_eq hi hj h (z := T.proj.app _ ((dgPoints.point T).app _ e'.edge))
    (z' := T.proj.app _ e.edge) rfl rfl
    (isEtale_point_of_isTransportInjective hg hinj hs' hv' e') hfp

end

/-- **Universal points of a map with injective transports along nil-thickenings are étale.** -/
theorem isEtale_edge_of_isTransportInjective (hT : InfinityCat.IsEquivalence (toAnimated k))
    {X Y : Prestack k} {f : X ⟶ Y} (hf : leftFibrations (Hom.points f))
    (hinj : ∀ a : Y.points _⦋1⦌, IsNilThickening (piZeroMap (Y.proj.app _ a)) →
      IsTransportInjective (Hom.points f) a) {y : Y.points _⦋0⦌}
    {c : (pointFibreProduct (Hom.points f) y : SSet.{u + 1}) _⦋0⦌} (hc : IsStronglyInitial c)
    (hfp : (piZeroMap (Y.proj.app _ (pointFibreProduct.edge c))).FinitePresentation) :
    IsEtale (Y.proj.app _ (pointFibreProduct.edge c)) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  let τ := altSlice.forget (SSet.const y : Δ[0] ⟶ Y.points)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  have sq := isPullback_fibreProduct (Hom.points f) τ
  let p := (fibreProduct (Hom.points f) τ).ι ≫ snd _ _
  have hp : leftFibrations p := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq hf
  have hτY : leftFibrations (τ ≫ Y.proj) := leftHornInclusions.rlp.comp_mem _ _ hτ Y.property
  let T : Prestack k := ⟨Over.mk (τ ≫ Y.proj), hτY⟩
  let V : Prestack k := ⟨Over.mk (p ≫ τ ≫ Y.proj), leftHornInclusions.rlp.comp_mem _ _ hp hτY⟩
  let g : V ⟶ T := ObjectProperty.homMk (Over.homMk p rfl)
  have hs : IsStronglyInitial (sliceIdentity y) := HomInitial.isStronglyInitial_identity y
  obtain ⟨e⟩ := hs.nonempty_edge c.1.2
  let e' : Edge y (τ.app _ c.1.2) := (e.map τ).ofEq (SSet.yonedaEquiv_const y) rfl
  have hcls : edgeClass (slicePointEdge c.1.2) = edgeClass e' := homMk_slicePointEdge e e' rfl
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff e' (Edge.id _) (slicePointEdge c.1.2)).2
    ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
      ((Category.comp_id _).trans hcls.symm))
  have h := ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t.map Y.proj⟩).symm.trans
    ((Category.id_comp _).symm.trans (congrArg (· ≫ _)
      (Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj (animatedAlgebras k)) _).symm))
  have hi := isInvertibleEdge_id (Y.proj.app _ y)
  have hj := (isInvertibleEdge_id (τ.app _ c.1.2)).map Y.proj
  exact isEtale_imp_of_homMk_eq hi hj h (z := T.proj.app _ e.edge)
    (z' := Y.proj.app _ (pointFibreProduct.edge c)) rfl rfl
    (isEtale_of_isTransportInjective (V := V) (T := T) (g := g) hp
      (fun a ha => .of_isPullback sq (hinj _ ha)) hT hs hc e) hfp

end MainEquivalence
