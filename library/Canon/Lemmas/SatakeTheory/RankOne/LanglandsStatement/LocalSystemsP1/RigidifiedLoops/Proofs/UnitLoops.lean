import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.InfinityCat.FibreTransportComponents
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartLoopsConnected.GroundPoints
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.RigidifiedLoops.Proofs.PointLoops
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.RigidifiedLoops.Transport

/-!
# Loops of an affine prestack at the value of a section

When dg algebras model animated algebras, the value of a section of the affine prestack of `H`
over the algebra `A` is the composite of a point of `H` over the ground field with the structure
map of `A`, since both are transports of one point along that map.  So for `H` smooth the loops
at the value over `C ⊕ N[j]`, `j ≥ 2`, are connected.

## Main results

* `DerivedGeometry.exists_familyModel`: the fibres as families of maps out of the resolution.
* `DerivedGeometry.subsingleton_π₀_loops_spec_section`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits
open SimplicialCategory InfinityCat InfinityCat.mappingFibration
  SatakeTheory.RankOne.InfinityCat.mappingFibration

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry
open CommDGAlgCat CoherentNerve

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **The fibres of the affine prestack as families of maps out of the resolution**: weak
equivalences carrying composition with a map to transport along its edge. -/
theorem exists_familyModel (hT : InfinityCat.IsEquivalence (toAnimated k))
    (H : Type u) [CommRing H] [Algebra k H] :
    ∃ φ : ∀ D : CommDGAlgCat.{u} k,
        liftedHom (resolvedAlgebra (ofAlgebra k H)) (resolvedAlgebra D) ⟶
          algebraFibre (Prestack.Spec (resolvedPoint (ofAlgebra k H))).obj D,
      (∀ D, HigherCat.IsWeakEquivalence (φ D)) ∧
      ∀ (D D' : CommDGAlgCat.{u} k) (g : resolvedAlgebra (ofAlgebra k H) ⟶ resolvedAlgebra D)
        (ι : resolvedAlgebra D ⟶ resolvedAlgebra D'),
        ∃ (x y : (Prestack.Spec (resolvedPoint (ofAlgebra k H))).obj.left _⦋0⦌)
          (E : SSet.Edge x y),
          (Prestack.Spec (resolvedPoint (ofAlgebra k H))).obj.hom.app _ E.edge =
              (toAnimated k).app _ (morphismEdge ι).edge ∧
            SSet.const (CoherentNerve.mapVertex g) ≫ φ D ≫ pullback.fst _ _ =
              (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ _) ∧
            SSet.const (CoherentNerve.mapVertex (g ≫ ι)) ≫ φ D' ≫ pullback.fst _ _ =
              (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ _) := by
  have := animatedAlgebras.quasicategory k
  have : SSet.Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  have : ∀ A B : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom A B) :=
    fun A B => kanComplex_mapsUnderForms B.1 A.2
  let W := Prestack.Spec (resolvedPoint (ofAlgebra k H))
  let P : (semifreeAlgebras k).Obj := resolvedAlgebra (ofAlgebra k H)
  obtain ⟨θ, hθ, -, hw⟩ := exists_sliceComparison (X := P) (i := Prestack.Spec.identityPoint _) hT
    W.2 (AffineOpenPoints.isStronglyInitial_identityPoint _) (Prestack.Spec.proj_identityPoint _)
  have model : ∀ D : CommDGAlgCat.{u} k, ∃ φ : liftedHom P (resolvedAlgebra D) ⟶
      algebraFibre W.obj D, HigherCat.IsWeakEquivalence φ ∧ ∀ g : P ⟶ resolvedAlgebra D,
        SSet.const (CoherentNerve.mapVertex g) ≫ φ ≫ pullback.fst _ _ =
          (SSet.const (θ.app _ ((familyInSlice P (resolvedAlgebra D)).app (op ⦋0⦌)
            (CoherentNerve.mapVertex g))) :
            (Δ[0] : SSet.{u + 1}) ⟶ W.obj.left) := fun D => by
    let s : (Δ[0] : SSet.{u + 1}) ⟶ SimplicialNerve (semifreeAlgebras k).Obj :=
      SSet.const (CoherentNerve.vertexOf (resolvedAlgebra D))
    let sq := (IsPullback.of_hasPullback (pullback.snd W.obj.hom (toAnimated k)) s).paste_horiz
      (IsPullback.of_hasPullback W.obj.hom (toAnimated k))
    have hsq : IsPullback (pullback.fst (pullback.snd W.obj.hom (toAnimated k)) s ≫
        pullback.fst _ _) (pullback.snd _ s) W.obj.hom
        (SSet.const (X := Δ[0]) (resolvedPoint D)) :=
      SSet.const_comp (X := Δ[0]) (CoherentNerve.vertexOf (resolvedAlgebra D)) (toAnimated k) ▸ sq
    have : IsIso hsq.isoPullback.hom := hsq.isoPullback.isIso_hom
    refine ⟨familyInFibre P (resolvedAlgebra D) ≫
      SSet.leftFibrations.onFibre (pullback.lift θ _ hθ) (pullback.lift_snd _ _ hθ) s ≫
        hsq.isoPullback.hom, (isWeakEquivalence_familyInFibre P _).comp
      ((hw s).comp (HigherCat.isWeakEquivalence_of_isIso hsq.isoPullback.hom)), fun g => ?_⟩
    refine (congrArg (SSet.const (CoherentNerve.mapVertex g) ≫ ·) (Category.assoc _ _ _)).trans ?_
    refine (congrArg (fun F => SSet.const (CoherentNerve.mapVertex g) ≫ familyInFibre P _ ≫ F)
      ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (IsPullback.isoPullback_hom_fst hsq)))).trans ?_
    have h₁ : SSet.leftFibrations.onFibre (pullback.lift θ _ hθ) (pullback.lift_snd _ _ hθ) s ≫
        pullback.fst (pullback.snd W.obj.hom (toAnimated k)) s ≫ pullback.fst _ _ =
          pullback.fst _ _ ≫ θ := by
      refine (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
      exact congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)
    refine (congrArg (fun F => SSet.const (CoherentNerve.mapVertex g) ≫ familyInFibre P _ ≫ F)
      h₁).trans ?_
    refine (congrArg (SSet.const (CoherentNerve.mapVertex g) ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ θ) (pullback.lift_fst _ _ _)))).trans ?_
    rw [SSet.const_comp]
    rfl
  choose φ hφ hφv using model
  refine ⟨φ, hφ, fun D D' g ι => ?_⟩
  obtain ⟨e, he⟩ := exists_edge_mapVertex g ι
  refine ⟨_, _, e.map θ, ?_, hφv D g, hφv D' (g ≫ ι)⟩
  refine (congrArg (fun F => F.app (op ⦋1⦌) e.edge) hθ).trans ?_
  exact congrArg ((toAnimated k).app (op ⦋1⦌)) he

end SatakeTheory.RankOne.DerivedGeometry

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry
open CommDGAlgCat CoherentNerve

variable {k : Type u} [Field k] [Algebra ℚ k] {H : Type u} [CommRing H] [Algebra k H]

/-- A map of resolutions through the ground field projects to a point. -/
theorem exists_mapsPostcomp_eq_point
    (g : resolvedAlgebra (ofAlgebra k H) ⟶ resolvedAlgebra (groundAlgebra k)) :
    ∃ ε : H →ₐ[k] k, ∀ (A : CommDGAlgCat.{u} k) (str : groundAlgebra k ⟶ A),
      (mapsPostcomp (resolvedAlgebra (ofAlgebra k H)).1 (DerivedGeometry.resolutionProj A)).app
      (op ⦋0⦌)
          (homEquiv' _ _ (g ≫ homOfMap (X := resolvedAlgebra (groundAlgebra k))
            (Y := resolvedAlgebra A) (resolutionMap str))) =
        homVertex (resolutionPointMap ε A) := by
  let P := resolvedAlgebra (ofAlgebra k H)
  let G := resolvedAlgebra (groundAlgebra k)
  obtain ⟨g₀, hg₀⟩ := exists_comp_constants_eq
    (mapsUnderFormsEquiv P.1 G.1 (op ⦋0⦌) (homEquiv' P G g))
  obtain rfl : homOfMap (X := P) (Y := G) g₀ = g := (homEquiv' P G).injective
    ((mapsUnderFormsEquiv P.1 G.1 (op ⦋0⦌)).injective
      ((mapsUnderFormsEquiv_homOfMap g₀).trans hg₀))
  obtain ⟨ε, hε⟩ := exists_eq_resolutionPointMap (g₀ ≫ DerivedGeometry.resolutionProj _)
  refine ⟨ε, fun A str => (mapsUnderFormsEquiv P.1 A _).injective ?_⟩
  refine (mapsUnderFormsEquiv_postcomp (R := P.1) (DerivedGeometry.resolutionProj A) _ _).trans ?_
  refine (congrArg (fun h => mapsUnderFormsEquiv P.1 (resolvedAlgebra A).1 _ (homEquiv' P _ h) ≫ _)
    (homOfMap_comp (X := P) (Y := G) (Z := resolvedAlgebra A) _ _).symm).trans ?_
  refine (congrArg (· ≫ _) (mapsUnderFormsEquiv_homOfMap _)).trans ?_
  refine Eq.trans ?_ ((mapsUnderFormsEquiv P.1 A _).apply_symm_apply _).symm
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (constants_tensorFormsHom _ _)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ constants A _) ?_)
  rw [Category.assoc, resolutionMap_proj, ← Category.assoc, hε]
  exact LanglandsStatement.FormalLine.resolutionPointMap_comp _ _

/-- **Loops of an affine smooth prestack at the value of a section over `C ⊕ N[j]` are
connected.** -/
theorem subsingleton_π₀_loops_spec_section [Algebra.Smooth k H]
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (c : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶
      (Prestack.Spec (resolvedPoint (ofAlgebra k H))).obj)
    (C N : Type u) [CommRing C] [Algebra k C] [AddCommGroup N] [Module k N] [Module C N]
    [Module Cᵐᵒᵖ N] [IsCentralScalar C N] [IsScalarTower k C N] {j : ℤ} (hj : 2 ≤ j) :
    Subsingleton (SSet.π₀ (HigherCat.hoPullback
      (sectionFibrePoint c (resolvedPoint (squareZeroShift k C N j)))
      (sectionFibrePoint c (resolvedPoint (squareZeroShift k C N j))))) := by
  have := animatedAlgebras.quasicategory k
  let P : (semifreeAlgebras k).Obj := resolvedAlgebra (ofAlgebra k H)
  let A := squareZeroShift k C N j
  let str : groundAlgebra k ⟶ A := fromGround A
  let ι : resolvedAlgebra (groundAlgebra k) ⟶ resolvedAlgebra A := homOfMap (resolutionMap str)
  obtain ⟨φ, hφ, hedge⟩ := exists_familyModel hT H
  obtain ⟨v, hv⟩ := (hφ (groundAlgebra k)).bijective_mapπ₀.2
    (SSet.π₀.mk (SSet.yonedaEquiv (sectionFibrePoint c (resolvedPoint (groundAlgebra k)))))
  obtain ⟨⟨v⟩, rfl⟩ := SSet.π₀.mk_surjective v
  obtain ⟨g, rfl⟩ := (homEquiv' P _).surjective v
  obtain ⟨ε, hε⟩ := exists_mapsPostcomp_eq_point g
  obtain ⟨x₁, y₁, E, hE, hx₁, hy₁⟩ := hedge _ A g ι
  let x : (Δ[0] : SSet.{u + 1}) ⟶ liftedHom P (resolvedAlgebra A) :=
    SSet.const (CoherentNerve.mapVertex (g ≫ ι))
  let me : SSet.Edge (resolvedPoint (groundAlgebra k)) (resolvedPoint A) :=
    (morphismEdge ι).map (toAnimated k)
  have hclass : SSet.π₀.mk (SSet.yonedaEquiv (x ≫ φ A)) =
      SSet.π₀.mk (SSet.yonedaEquiv (sectionFibrePoint c (resolvedPoint A))) := by
    refine π₀_mk_eq_of_edges (Prestack.Spec _).2 me E (me.map c.left) hE ?_
      (SSet.const (CoherentNerve.mapVertex g) ≫ φ _) (sectionFibrePoint c _) _ _ ?_ ?_ ?_ ?_ ?_
    · exact congrArg (fun F => F.app (op ⦋1⦌) me.edge) (Over.w c)
    · exact (Category.assoc _ _ _).trans hx₁
    · rw [sectionFibrePoint, pullback.lift_fst, SSet.const_comp]
    · exact (Category.assoc _ _ _).trans hy₁
    · rw [sectionFibrePoint, pullback.lift_fst, SSet.const_comp]
    · rw [← hv, SSet.yonedaEquiv_comp, ← SSet.mapπ₀_mk, SSet.yonedaEquiv_const]
  have := kanComplex_fibre_of_leftFibration
    (Prestack.Spec (resolvedPoint (ofAlgebra k H))).2 (resolvedPoint A)
  have := HigherCat.kanComplex_stdSimplex_zero.{u + 1}
  refine HigherCat.subsingleton_π₀_loops_congr hclass ?_
  let M : SSet.{u} := (mapsUnderForms P.1 A : SSet.{u})
  let ψ : SSet.uliftFunctor.{u + 1, u}.obj (sHom P (resolvedAlgebra A)) ⟶
      SSet.uliftFunctor.{u + 1, u}.obj M :=
    SSet.uliftFunctor.{u + 1, u}.map (mapsPostcomp P.1 (DerivedGeometry.resolutionProj A))
  have hψ : HigherCat.IsWeakEquivalence ψ :=
    (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
      ((SSet.Ulift.isWeakEquivalence_map_iff _).2
        ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2
          (isWeakEquivalence_mapsPostcomp_resolutionProj P.2
            (squareZeroShift_connective k C N (by omega)))))
  let y : (Δ[0] : SSet.{u + 1}) ⟶ SSet.uliftFunctor.{u + 1, u}.obj M :=
    SSet.const ⟨homVertex (resolutionPointMap ε A)⟩
  have hy : Subsingleton (SSet.π₀ (HigherCat.hoPullback y y)) :=
    subsingleton_π₀_loops_resolutionPointMap ε C N hj
  have hx : x ≫ ψ = y :=
    (SSet.const_comp _ _).trans (congrArg SSet.const (ULift.ext _ _ (hε A str)))
  have : SSet.KanComplex (liftedHom P (resolvedAlgebra A)) :=
    (SSet.Ulift.kanComplex_iff _).2 (kanComplex_mapsUnderForms _ P.2)
  have : SSet.KanComplex (SSet.uliftFunctor.{u + 1, u}.obj M) :=
    (SSet.Ulift.kanComplex_iff _).2 (kanComplex_mapsUnderForms _ P.2)
  have : Subsingleton (SSet.π₀ (HigherCat.hoPullback x x)) :=
    (HigherCat.isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
      (HigherCat.isWeakEquivalence_id Δ[0]) (HigherCat.isWeakEquivalence_id Δ[0]) hψ
      (hx.trans (Category.id_comp y).symm)
      (hx.trans (Category.id_comp y).symm)).bijective_mapπ₀.1.subsingleton
  exact (HigherCat.isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (HigherCat.isWeakEquivalence_id Δ[0]) (HigherCat.isWeakEquivalence_id Δ[0]) (hφ A)
    (Category.id_comp (x ≫ φ A)).symm
    (Category.id_comp (x ≫ φ A)).symm).bijective_mapπ₀.2.subsingleton

end SatakeTheory.RankOne.DerivedGeometry

end
