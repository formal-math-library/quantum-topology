import Canon.Lemmas.MainEquivalence.AffineMaps.Equivalences
import Canon.Lemmas.MainEquivalence.EtaleSections.Proofs.EtaleGroups
import Canon.Lemmas.MainEquivalence.EtaleSections.Proofs.FramedSystems
import Canon.Lemmas.MainEquivalence.Isogeny.KernelScheme

/-!
# Torsors of an étale group with a frame at a point

Let `F` be the stack of the local systems of an étale group on a curve with a frame at a point.  Its
points over the ground field are open and closed, at points over noetherian algebras.  They are
closed since an isomorphism of local systems is determined by its value at the point.  They are
étale over the stack of all local systems, as `F` is, so they are étale over `F`.

## Main results

* `MainEquivalence.isAffineMorphismWith_isEtale_frame`: the theorem.
* `SatakeTheory.MainEquivalence.isAffineMorphismWith_framedTorsor`: finite diagonalisable groups.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat AlgebraicGeometry
open DerivedGeometry DerivedGeometry.Prestack LanglandsStatement SatakeTheory SatakeTheory.CoarseFunctor

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [GeometricallyConnected X.hom] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
  [Nonempty X.left] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Etale k H]
  {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}

/-- **Local systems of an étale group with a frame at a point** are open and closed. -/
theorem isAffineMorphismWith_isEtale_frame (hη : IsClassifyingStack k H η)
    (x : point k ⟶ schemeDeRham X) {u : point k ⟶ Z}
    (t : point k ⟶ fibreProduct (evaluationAt x Z) u) :
    IsAffineMorphismWith (fibreProduct (evaluationAt x Z) u).proj
      {e | Function.Surjective (animatedAlgebras.piZeroMap e) ∧
        (IsNoetherianRing ((animatedAlgebras.piZeroChain e).obj (0 : Fin 2)) →
          animatedAlgebras.IsEtale e)} (Hom.points t) := by
  have := animatedAlgebras.quasicategory k
  let F := fibreProduct (evaluationAt x Z) u
  let b : F ⟶ localSystems X Z := fibreProduct.fst (evaluationAt x Z) u
  let a : F ⟶ pathReplacement u := fibreProduct.toPathReplacement (evaluationAt x Z) u
  have sq := isPullback_points_toPathReplacement (evaluationAt x Z) u
  have he := pathReplacement.leftFibrations_points u
  have hb : leftFibrations (Hom.points b) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq he
  -- the given point
  let s : (point k).points _⦋0⦌ := discreteVertex (CommAlgCat.of k k)
  have hs : IsStronglyInitial s := animatedAlgebras.isStronglyInitial_ofAlgebra
  let w := (Hom.points t).app _ s
  have hw : IsStronglyInitial (F.proj.app _ w) :=
    (congrArg (fun m => IsStronglyInitial (m.app _ s)) (Hom.points_proj t)).mpr hs
  have ha : IsStronglyInitial ((Hom.points a).app _ w) := by
    refine (isStronglyInitial_app_iff_of_trivialFibration
      (InfinityCat.pathFibreProduct.trivialFibrations_snd_id u.hom Z.property) _).1 ?_
    exact (congrArg (fun m => IsStronglyInitial (m.app _ w))
      (Hom.points_proj (a ≫ fibreProduct.snd (𝟙 Z) u))).mpr hw
  have haw : IsStronglyInitial ((pathReplacement u).proj.app _ ((Hom.points a).app _ w)) :=
    (congrArg (fun m => IsStronglyInitial (m.app _ w)) (Hom.points_proj a)).mpr hw
  let δ := pointSlice.toBase F w
  have hδ : leftFibrations (Hom.points δ) := pointSlice.leftFibrations_points F w
  have hi := HomInitial.isStronglyInitial_identity w
  have hiw : IsStronglyInitial ((pointSlice F w).proj.app _ (pointSlice.identityPoint F w)) :=
    (congrArg (fun v => IsStronglyInitial (F.proj.app _ v))
      (pointSlice.toBase_identityPoint F w)).mpr hw
  -- it is closed
  have hc := isAffineMorphismWith_surjective_toBase (fun y =>
    ((isAffineMorphismWith_isEtale_ends hη).exists_initial y).imp fun _ h => h.1) x he sq ha hw
  have hcomp := piZeroMap_δ_one (k := k) (P := fun f => Function.Surjective f)
    RingHom.surjective_respectsIso RingHom.surjective_stableUnderComposition
  have hinv {a b : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge a b) (he : IsInvertibleEdge e) :=
    piZeroMap_of_isInvertibleEdge (k := k) (P := fun f => Function.Surjective f)
      RingHom.surjective_respectsIso (fun _ _ => Function.surjective_id) e he
  -- it is étale
  let S : Set ((animatedAlgebras k) _⦋1⦌) := {e | IsNoetherianRing
    ((animatedAlgebras.piZeroChain e).obj (0 : Fin 2)) → animatedAlgebras.IsEtale e}
  have hcomp' (t : (animatedAlgebras k) _⦋2⦌) := isEtale_δ_one_of_isNoetherianRing t
  have hinv' {a b : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge a b) (he : IsInvertibleEdge e) :
      e.edge ∈ S := fun _ => animatedAlgebras.isEtale_of_isInvertibleEdge e he
  have hn := isAffineMorphismWith_isEtale_of_comp (localSystems X Z).property hδ
    (fun y => (hc.exists_initial y).imp fun _ h => h.1) hb
    (isAffineMorphismWith_of_isPullback (S := S) hcomp' hinv' he
      (isAffineMorphismWith_isEtale_torsor hη he ha haw) sq)
    (isAffineMorphismWith_isEtale_localSystem hη (e := δ ≫ b)
      (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hδ hb) hi hiw)
  obtain ⟨g, hg, hgs⟩ := exists_hom_app_eq hδ t hs (pointSlice.identityPoint F w)
    (pointSlice.toBase_identityPoint F w)
  rw [← hg]
  exact IsAffineMorphismWith.comp_isEquivalence
    (S := {e | Function.Surjective (animatedAlgebras.piZeroMap e)} ∩ S)
    (fun t h₂ h₀ => ⟨hcomp t h₂.1 h₀.1, hcomp' t h₂.2 h₀.2⟩) (fun e he => ⟨hinv e he, hinv' e he⟩)
    F.property (leftFibrations.isEquivalence_of_isStronglyInitial (point k).property
      (pointSlice F w).property _ (Hom.points_proj g) hs (hgs.symm ▸ hi))
    (show leftFibrations (Hom.points (g ≫ δ) ≫ F.proj) by
      rw [Hom.points_proj]
      exact (point k).property)
    (hc.inter hcomp hinv hcomp' hinv' F.property hn)

end MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {A : Type u} [AddCommGroup A] [Finite A] {BA : Prestack k}
  {η : classifyingPoints k (AddMonoidAlgebra k A) ⟶ BA.obj}

/-- **Torsors of a finite diagonalisable group with a frame at a point** are open and closed. -/
theorem isAffineMorphismWith_framedTorsor
    (hη : IsClassifyingStack k (AddMonoidAlgebra k A) η) (x : point k ⟶ schemeDeRham X)
    {u : point k ⟶ BA} (t : point k ⟶ fibreProduct (evaluationAt x BA) u) :
    IsAffineMorphismWith (fibreProduct (evaluationAt x BA) u).proj
      {e | Function.Surjective (animatedAlgebras.piZeroMap e) ∧
        (IsNoetherianRing ((animatedAlgebras.piZeroChain e).obj (0 : Fin 2)) →
          animatedAlgebras.IsEtale e)} (Hom.points t) := by
  have : ConnectedSpace X.left := IsSmoothProjectiveCurve.connectedSpace X.hom
  have : GeometricallyConnected X.hom :=
    LanglandsSpectral.geometricallyConnected_of_isAlgClosed X.hom
  have : Algebra.Etale k (AddMonoidAlgebra k A) := AddMonoidAlgebra.etale_of_finite k A
  exact _root_.MainEquivalence.isAffineMorphismWith_isEtale_frame hη x t

end SatakeTheory.MainEquivalence
