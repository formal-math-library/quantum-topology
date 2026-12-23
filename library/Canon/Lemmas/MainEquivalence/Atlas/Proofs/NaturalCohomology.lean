import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AtlasDualisable
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.CoefficientCorepresented
import Canon.Lemmas.MainEquivalence.Atlas.CorepresentedValues
import Canon.Lemmas.MainEquivalence.Atlas.Proofs.StructureComplex
import Canon.Lemmas.MainEquivalence.Atlas.Proofs.StructureMaps
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.LinearCrystals
import Canon.Lemmas.MainEquivalence.Exponential.Proofs.TensorTwist
import Canon.Lemmas.MainEquivalence.ProjectiveLine.DerivedGenerator
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.CorepresentingEdge
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.CompactMaps

/-!
# Twisted cohomology on a free atlas, naturally

The cohomology of crystals on a prestack, twisted by the exponential of a function, is corepresented
by a twist of the structure sheaf. On a free atlas this twist corepresents the cohomology of the
twisted complexes. So the two agree, naturally in the crystal.

## Main results

* `LanglandsStatement.IsRightAdjointOn.exists_equiv`: values of a right adjoint.
* `SatakeTheory.CoarseFunctor.Joint.exists_bijective_directImage`: maps out of twists of functions.
* `SatakeTheory.CoarseFunctor.Joint.exists_twistedCohomology_equiv`: twisted cohomology.
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry InfinityCat Opposite Simplicial LanglandsStatement SSet
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap)

namespace LanglandsStatement

open SatakeTheory SatakeTheory.CoarseFunctor

/-- **Values of a right adjoint** corepresent maps of triangulated categories, naturally. -/
theorem IsRightAdjointOn.exists_equiv {C D Z : SSet.{u + 1}}
    {hC : IsStableCategory C} {hD : IsStableCategory D} {hZ : IsStableCategory Z} {Ψ : C ⟶ D}
    (hΨ : SSet.PreservesSmallColimits.{u} Ψ) {Q : Z ⟶ D} {c : Z ⟶ C} (h : IsRightAdjointOn Ψ Q c)
    (O : StableHomotopy hC) :
    ∃ θ : ∀ N : StableHomotopy hZ, (O ⟶ (StableHomotopy.map hZ hC c).obj N) ≃+
        ((StableHomotopy.map hC hD Ψ).obj O ⟶ (StableHomotopy.map hZ hD Q).obj N),
      ∀ {N N' : StableHomotopy hZ} (f : N ⟶ N') (x), θ N' (x ≫
        (StableHomotopy.map hZ hC c).map f) = θ N x ≫ (StableHomotopy.map hZ hD Q).map f := by
  have := hC.quasicategory
  have := hD.quasicategory
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := hC) (hD := hD) hΨ
  obtain ⟨ε, hε⟩ := exists_bijective_of_isRightAdjointOn h
  let P := StableHomotopy.map hC hD Ψ
  let ε' : StableHomotopy.map hZ hC c ⋙ P ⟶ StableHomotopy.map hZ hD Q := ε
  refine ⟨fun N => AddEquiv.ofBijective ((Preadditive.rightComp _ (ε'.app N)).comp P.mapAddHom)
    (hε O N), fun {N N'} f x => ?_⟩
  change P.map (x ≫ _) ≫ ε'.app N' = (P.map x ≫ ε'.app N) ≫ _
  rw [P.map_comp, Category.assoc, Category.assoc]
  exact congrArg (P.map x ≫ ·) (ε'.naturality f)

end LanglandsStatement

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Maps out of a complex** that is a twist of the functions are the cohomology of the other
twist. -/
theorem exists_bijective_directImage {A : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A]
    (ψ : A) {n : ℤ} {Y : DerivedCategory (ModuleCat.{u} (differentialOperators k A))}
    (i : (exponentialTwist (k := k) ψ).obj (Y⟦n⟧) ≅ (derivedPullback (Algebra.ofId k A)).obj
      ((DerivedCategory.singleFunctor _ 0).obj
        (ModuleCat.of (differentialOperators k k) (differentialOperators k k)))) :
    ∃ u : (DerivedCategory.homologyFunctor (ModuleCat.{u} (differentialOperators k k)) n).obj
        ((directImage (Algebra.ofId k A)).obj ((exponentialTwist ψ).obj Y)),
      ∀ K, Function.Bijective fun f : Y ⟶ K => (DerivedCategory.homologyFunctor _ n).map
        ((directImage (Algebra.ofId k A)).map ((exponentialTwist ψ).map f)) u := by
  have hp := DerivedCategory.isFreeGenerator_freeSection (differentialOperators k k)
  let H (n : ℤ) := DerivedCategory.homologyFunctor (ModuleCat.{u} (differentialOperators k k)) n
  let G := exponentialTwist (k := k) ψ ⋙ directImage (Algebra.ofId k A)
  let e : shiftFunctor _ n ⋙ G ⋙ H 0 ≅ G ⋙ H n :=
    Functor.isoWhiskerRight (G.commShiftIso n) (H 0) ≪≫ Functor.isoWhiskerLeft G
      ((DerivedCategory.homologyFunctor _ 0).shiftIso n 0 n (add_zero n))
  exact (directImageAdjunction (Algebra.ofId k A)).exists_bijective_map
    (H := H 0 ⋙ forget _) (H' := H n ⋙ forget _) (Functor.isoWhiskerRight e (forget _))
    (fun M => Function.bijective_iff_existsUnique _ |>.2 fun y => hp.existsUnique y) i

open DerivedGeometry.Prestack (QCoh underlyingPullback structureSheaf point toPoint)

variable {Y : ClassicalPrestack k} {χ : Y.toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory}
  {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)
  {a₀ : Y.obj} [Algebra.Smooth k (Y.p.obj a₀)]
  (ha : MainEquivalence.IsFreeAtlas Y.p a₀)
  (hN : ∀ R : CommAlgCat.{u} k, EssentiallySmall.{u} (Y.p.Fiber R))
  (hpath : ∀ (S : (DGAlgebra k) _⦋0⦌) (y : (nerve Y.obj : SSet.{u + 1}) _⦋0⦌),
    Y.pointsProjection.app _ y = nerveEquiv.symm (ReducedPoints.sliceTarget S) →
      IsContractible (Eventual.conePoints Y.pointsProjection
        (nerveCocone (ReducedPoints.indexForgetCocone (ReducedPoints.sliceTarget S))) y))
  {Z : SSet.{u + 1}} (hZ : IsStableCategory Z) {Q : Z ⟶ QCoh Y.deRham} {c : Z ⟶ QCoh (point k)}
  {n : ℤ} (hc : IsTwistedCohomology Q ((underlyingPullback (deRhamMap χ)).app _ e) n c)

include he ha in
/-- The sheaf that corepresents twisted cohomology. -/
theorem exists_untwistedSheaf {x' y : (QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌}
    (hx : IsTensorWith x' (SSet.const ((underlyingPullback (deRhamMap χ)).app _ e) :
      Δ[0] ⟶ QCoh Y.deRham) (SSet.const (structureSheaf Y.deRham)))
    {w : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌}
    (hw : IsShift (QCoh (point k) : SSet.{u + 1}) (-n) (structureSheaf (point k)) w)
    (hy : IsTensorWith x' (SSet.const ((underlyingPullback (toPoint Y.deRham)).app _ w) :
      Δ[0] ⟶ QCoh Y.deRham) (SSet.const y)) :
    (∀ M, Function.Bijective ((chartComplex a₀).map :
      ((hoObj y : StableHomotopy (isStableCategory_qcoh Y.deRham)) ⟶ M) → _)) ∧
    Nonempty ((exponentialTwist (k := k) (lineValue χ a₀)).obj
      (((chartComplex a₀).obj (hoObj y))⟦n⟧) ≅ (derivedPullback (Algebra.ofId k _)).obj
      ((DerivedCategory.singleFunctor _ 0).obj
        (ModuleCat.of (differentialOperators k k) (differentialOperators k k)))) := by
  have := quasicategory_dgAlgebra k
  have hY := isStableCategory_qcoh Y.deRham
  have := hY.quasicategory
  refine ⟨fun M => ?_, ?_⟩
  · have := (isStableCategory_qcoh
      (LanglandsStatement.schemeDeRham (ClassicalPrestack.pointSpec a₀))).quasicategory
    obtain ⟨G, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective M
    have h := MappingClass.bijective_map_of_isHomotopyEquivalence _
      (Prestack.isHomotopyEquivalence_mapSpaceMap_of_isDualisable _
        (isHomotopyEquivalence_pointRestriction_structureSheaf ha)
        (isDualisable_untwist hx hw hy) G)
    exact ((Functor.FullyFaithful.ofFullyFaithful (toComplex a₀)).map_bijective _ _).comp h
  · obtain ⟨a⟩ := StableHomotopy.nonempty_shift_iso (hC := hY) (isShift_of_isTensorWith hw hy hx)
    obtain ⟨b⟩ := nonempty_chartComplex_shift_iso a₀ (hoObj x') (-n)
    have h := (hx.comm (Prestack.isSymmetricMonoidal_qcohProj
      (isCoCartesianFamily_moduleFamilyProj k) _)).nonempty_chartComplex_iso he χ a₀
        (SSet.stdSimplex.obj₀Equiv.symm 0)
    rw [SSet.const_app_vertex, SSet.const_app_vertex] at h
    obtain ⟨d⟩ := h
    obtain ⟨f⟩ := nonempty_chartComplex_structureSheaf_iso a₀
    exact ⟨(exponentialTwist (k := k) (lineValue χ a₀)).mapIso ((shiftFunctor _ n).mapIso
      ((chartComplex a₀).mapIso a.symm ≪≫ b) ≪≫ shiftNegShift _ n) ≪≫ d.symm ≪≫ f⟩

include he ha hN hpath hc in
/-- **Twisted cohomology is computed on an atlas**, naturally. -/
theorem exists_twistedCohomology_equiv :
    ∃ φ : ∀ N : StableHomotopy hZ, (unitObject (point k) ⟶
        (StableHomotopy.map hZ (isStableCategory_qcoh (point k)) c).obj N) ≃+
      (DerivedCategory.homologyFunctor (ModuleCat.{u} (differentialOperators k k)) n).obj
        ((coefficient a₀ (Algebra.ofId k _) (lineValue χ a₀)).obj
          ((StableHomotopy.map hZ (isStableCategory_qcoh Y.deRham) Q).obj N)),
      ∀ {N N' : StableHomotopy hZ} (f : N ⟶ N') (x), φ N' (x ≫
        (StableHomotopy.map hZ (isStableCategory_qcoh (point k)) c).map f) =
          (DerivedCategory.homologyFunctor _ n).map
            ((coefficient a₀ (Algebra.ofId k _) (lineValue χ a₀)).map
              ((StableHomotopy.map hZ (isStableCategory_qcoh Y.deRham) Q).map f)) (φ N x) := by
  have := quasicategory_dgAlgebra k
  have h1 := he.1.exists_isTensorWith_pullback (Z := Y.deRham) (deRhamMap χ)
  obtain ⟨x', hx⟩ := h1
  obtain ⟨w, y, Ψ, hw, hy, hT, hR⟩ := hc.exists_untwist_deRham_field hN hpath hx
  have hY := isStableCategory_qcoh Y.deRham
  have hpt := isStableCategory_qcoh (point k)
  have := hY.quasicategory
  have := hpt.quasicategory
  have hΨ : SSet.PreservesSmallColimits.{u} Ψ := preservesSmallColimits_of_isTensorWith_pullback
    (Y.isPresentablySymmetricMonoidal_qcoh_deRham hN hpath _) hT
  obtain ⟨θ, hθ⟩ := hR.exists_equiv (hC := hpt) (hD := hY) (hZ := hZ) hΨ (unitObject (point k))
  obtain ⟨hb, ⟨i⟩⟩ := exists_untwistedSheaf he ha hx hw hy
  obtain ⟨u, hu⟩ := exists_bijective_directImage (lineValue χ a₀) i
  let V : StableHomotopy hY := hoObj y
  obtain ⟨j⟩ : Nonempty ((StableHomotopy.map hpt hY Ψ).obj (unitObject (point k)) ≅ V) := by
    obtain ⟨e, he⟩ := exists_invertibleEdge_of_isTensorWith hT
    have : IsIso (SSet.Truncated.HomotopyCategory.homMk e.toTruncated) :=
      (isInvertibleEdge_iff_isIso_class e).1 he
    let i := asIso (SSet.Truncated.HomotopyCategory.homMk e.toTruncated)
    exact ⟨i⟩
  have : (exponentialTwist (k := k) (lineValue χ a₀)).IsTriangulated := by
    delta exponentialTwist
    infer_instance
  have : (coefficient a₀ (Algebra.ofId k _) (lineValue χ a₀)).Additive := by
    delta coefficient
    infer_instance
  exact exists_natural_addEquiv hθ j (G := coefficient a₀ (Algebra.ofId k _) (lineValue χ a₀) ⋙
    DerivedCategory.homologyFunctor (ModuleCat.{u} (differentialOperators k k)) n)
    fun M => (hu _).comp (hb M)

end SatakeTheory.CoarseFunctor.Joint

end
