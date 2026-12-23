import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.LineInfinity
import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.ReductionPoints

/-!
# Local systems over the ground field as points of the stack

The points over the ground field of the stack of local systems are the bundles with connection over
algebras that are the ground field, and equivalent points come from isomorphic bundles.

## Main results

* `SatakeTheory.MainEquivalence.exists_section_localSystemPoint`: points of bundles with connection.
* `SatakeTheory.MainEquivalence.exists_localSystemPoint_iso`: all points come from such bundles.
* `SatakeTheory.MainEquivalence.nonempty_hom_of_iso_localSystemPoint`: equivalent points.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsSpectral
  SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k]

/-- Algebras that are the ground field are initial. -/
theorem isStronglyInitial_discreteVertex {R : CommAlgCat.{u} k}
    (hR : Function.Bijective (algebraMap k R)) : IsStronglyInitial (discreteVertex R) := by
  have := animatedAlgebras.quasicategory k
  let e : CommAlgCat.of k k ≅ R := CommAlgCat.isoMk (AlgEquiv.ofBijective (Algebra.ofId k R) hR)
  obtain ⟨I⟩ := nerve.nonempty_invStruct_edgeMk e.hom
  exact (isStronglyInitial_ofAlgebraFunctor_ground k).of_invStruct (I.map _)

/-- A point of a prestack has one value at all initial algebras. -/
theorem nonempty_iso_of_isStronglyInitial {Y : Prestack k} (y : point k ⟶ Y)
    {o o' : (point k).points _⦋0⦌} (ho : IsStronglyInitial o) (ho' : IsStronglyInitial o') :
    Nonempty (hoObj ((Hom.points y).app _ o) ≅ hoObj ((Hom.points y).app _ o')) := by
  obtain ⟨e, ⟨I⟩⟩ := ho.exists_invStruct ho'
  exact ⟨@asIso _ _ _ _ _ (isIso_homMk_of_invStruct (I.map (Hom.points y)))⟩

variable {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {BG : Prestack k}
  {f : Over.mk (nerveMap (localSystemAlgebras X H) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X BG).obj}

/-- Local systems over the ground field are points of the stack. -/
theorem exists_section_localSystemPoint
    {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (hA : Function.Bijective (algebraMap k A.toBunPoint.algebra)) {o : (point k).points _⦋0⦌}
    (ho : IsStronglyInitial o) : ∃ y : point k ⟶ localSystems X BG,
      Nonempty (hoObj (localSystemPoint f A).pt ≅ hoObj ((Hom.points y).app _ o)) := by
  have h := isStronglyInitial_discreteVertex hA
  obtain ⟨y, hy⟩ := exists_section_point _ h _ (localSystemPoint f A).over
  obtain ⟨i⟩ := nonempty_iso_of_isStronglyInitial y h ho
  exact ⟨y, ⟨eqToIso (congrArg hoObj hy.symm) ≪≫ i⟩⟩

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
  {η : classifyingPoints k H ⟶ BG.obj} (hf : IsLocalSystemDictionary η f)

include hf

/-- Local systems with equivalent points are isomorphic. -/
theorem nonempty_hom_of_iso_localSystemPoint
    {A B : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (i : hoObj (localSystemPoint f A).pt ≅ hoObj (localSystemPoint f B).pt) : Nonempty (A ⟶ B) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (localSystems X BG).points :=
    quasicategory_of_leftFibrations (localSystems X BG).property
  obtain ⟨v, -⟩ := TwoCells.exists_homMk_eq i.hom
  let F := discreteImage (P := classicalLocalSystems X H) f
  have : IsIso (DiscretePoint.hom (x := F ⟨B, trivial⟩) (y := F ⟨B, trivial⟩) (Edge.id _)) := by
    rw [DiscretePoint.hom_id (F ⟨B, trivial⟩)]
    infer_instance
  obtain ⟨m, -⟩ := _root_.MainEquivalence.exists_hom_of_edges (P := classicalLocalSystems X H) f
    (fun R => isWeakEquivalence_fibre_of_fibreFamily (P := classicalLocalSystems X H) f R (hf.2 R))
    (c := F ⟨A, trivial⟩) (b := F ⟨B, trivial⟩) (Edge.id _) (Edge.id _) v
  exact ⟨m.hom⟩

/-- Points of the stack are local systems over the ground field. -/
theorem exists_localSystemPoint_iso (y : point k ⟶ localSystems X BG)
    {o : (point k).points _⦋0⦌} (ho : IsStronglyInitial o) :
    ∃ A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))),
      Function.Bijective (algebraMap k A.toBunPoint.algebra) ∧
        Nonempty (hoObj (localSystemPoint f A).pt ≅ hoObj ((Hom.points y).app _ o)) := by
  have h : Function.Bijective (algebraMap k (CommAlgCat.of k k)) := Function.bijective_id
  have h' := isStronglyInitial_discreteVertex h
  obtain ⟨A, e, ⟨j⟩, he⟩ := exists_edge_localSystemPoint hf
    ⟨(Hom.points y).app _ (discreteVertex (CommAlgCat.of k k)), CommAlgCat.of k k,
      ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj y) _) _⟩
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (localSystems X BG).points := Prestack.quasicategory_points _
  obtain ⟨i⟩ := nonempty_iso_of_isStronglyInitial y h' ho
  refine ⟨A, ?_, ⟨@asIso _ _ _ _ _
    ((CoreKan.isInvertibleEdge_iff_isIso e).1 ((isInvertibleEdge_iff_edge e).2 he)) ≪≫ i⟩⟩
  have hj : algebraMap k A.toBunPoint.algebra = (CommAlgCat.algEquivOfIso j).symm :=
    RingHom.ext fun c => ((CommAlgCat.algEquivOfIso j).symm.commutes c).symm
  exact (congrArg Function.Bijective (funext fun c => RingHom.congr_fun hj c)).mpr
    (CommAlgCat.algEquivOfIso j).symm.bijective

end SatakeTheory.MainEquivalence

end
