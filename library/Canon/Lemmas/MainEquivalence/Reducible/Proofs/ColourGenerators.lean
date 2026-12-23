import Canon.Lemmas.LanglandsSpectral.SL.Proofs.EvaluationPerfect
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.Colours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.RanColimits
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ThickColours
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.TransformUnit

/-!
# Colours generate the sheaves on the local systems

Let `X` be a smooth projective curve and `G` a connected reductive group.  The colours of the
universal local system in irreducible representations of `G` and compact crystals on the tuples of
points of `X` are compact, and they generate the sheaves on the local systems.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `SatakeTheory.MainEquivalence.isZero_of_colours`: colours detect zero.
* `SatakeTheory.MainEquivalence.exists_colourGenerators`: compact generators.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite SSet InfinityCat MonoidalCategory
open DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral
open SatakeTheory.CoarseFunctor SatakeTheory.Tori
open LanglandsTheory.RanTuples (Labels)
open Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Let `F` be a left adjoint whose values at generators have universal arrows to a functor `G`.
An object without maps from their targets has no maps in `G` from any value of `F`. -/
theorem subsingleton_hom_of_generators {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {F : A ⥤ B} {R : B ⥤ A} (adj : F ⊣ R) {G : C ⥤ B} {J : Type*} {N : J → A}
    (hN : ∀ M, (∀ j, Subsingleton (N j ⟶ M)) → IsZero M) {E : J → C}
    {ξ : ∀ j, F.obj (N j) ⟶ G.obj (E j)} (hξ : ∀ j, G.IsUniversalArrowTo (ξ j)) {Z : C}
    (h : ∀ j, Subsingleton (E j ⟶ Z)) (M : A) : Subsingleton (F.obj M ⟶ G.obj Z) :=
  (adj.homEquiv M _).subsingleton_congr.2 ⟨fun _ _ => (hN _ fun j =>
    (adj.homEquiv (N j) _).subsingleton_congr.1 (hξ j Z).2.subsingleton).eq_of_tgt _ _⟩

variable {k : Type u} [Field k] [CharZero k]

/-- **A sheaf over the Ran space is zero** if its restrictions to tuples of points are. -/
theorem isZero_of_spreadRange {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
    {M : qcohHo.obj (op (ranSpread X W))}
    (hM : ∀ m, IsZero ((sheafPullback (spreadRange X W (Labels.{u} m))).obj M)) : IsZero M := by
  have hR := isStableCategory_qcoh (ranSpread X W)
  have := hR.quasicategory
  let R (m : ℕ) := StableHomotopy.map hR (isStableCategory_qcoh _)
    (underlyingPullback (spreadRange X W (Labels.{u} m)))
  have h : JointlyReflectIsomorphisms R := ⟨fun f hf =>
    have (m : ℕ) := (isStableCategory_qcoh (spreadPrestack X W (Labels.{u} m))).quasicategory
    isIso_of_forall_isIso_hoFunctor isInvertibleEdge_of_spreadRange f hf⟩
  have (m : ℕ) : (R m).PreservesZeroMorphisms := by
    obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hR)
      (hD := isStableCategory_qcoh _)
      (preservesSmallColimits_underlyingPullback_field (spreadRange X W (Labels.{u} m)))
    infer_instance
  exact h.isZero_iff.2 hM

/-- Crystals on the tuples of points have compact generators. -/
theorem exists_crystalGenerators (X : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve X.hom] (m : ℕ) : ∃ (J : Type u)
      (N : J → StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} m)))),
        (∀ j, factorsFiniteSums.{u} _ (N j)) ∧ ∀ M, (∀ j, Subsingleton (N j ⟶ M)) → IsZero M := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  obtain ⟨Y, q, hq, Q, Q', ⟨_⟩, hQ⟩ := exists_dualityCover_tuplesDeRham X hm (Labels.{u} m)
  obtain ⟨J, N, hN, hdet, -⟩ := hQ.exists_generators hq (E := Q')
  exact ⟨J, fun j => hoObj (N j), fun j => (StableHomotopy.isCardinalCompact_iff.{u, u + 1}
    (hC := isStableCategory_qcoh _) (isCocomplete_qcoh _) (N j)).1 (hN j), fun M hM => hdet M hM⟩

variable [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}

/-- The fibres of restriction to tuples of points are affine over the local systems. -/
theorem isAffineMorphism_restrictToTuple [Algebra.Smooth k H] (hη : IsClassifyingStack k H η)
    (I : SurjectionIndex.{u}) (U : Prestack k)
    (u₀ : U ⟶ spreadPrestack X BG (ULift.down I).carrier)
    (_ : ∃ y : (dgPoints U : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y) :
    IsAffineMorphism (dgPointsMap (pathReplacement.proj (fibreToProd
      (forgetTuple X BG (ULift.down I).carrier) u₀
        (restrictToTuple X BG (ULift.down I).carrier)))) :=
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have := geometricallyConnected_of_isAlgClosed X.hom
  isAffineMorphism_fibreToProd_classifyingStack X BG η hη (ULift.down I).carrier U u₀

variable {L : Type u} {c : L → SheafClasses BG} {l₀ : L}

/-- **Colours detect sheaves on the local systems.** -/
theorem isZero_of_colours [Algebra.Smooth k H] (hη : IsClassifyingStack k H η)
    (hL : IsPerfectArtinStack (localSystems X BG)) (hc : HasWeights BG c) (h₀ : c l₀ = 1)
    {Z : qcohHo.obj (op (localSystems X BG))} (hZ : ∀ (m : ℕ) (l : Labels.{u} m → L) N, Subsingleton
      ((valuesFunctor (universalMap X BG) (c ∘ l)).obj N ⟶ (sheafPullback (prod.fst _ _)).obj Z)) :
    IsZero Z := by
  have := quasicategory_dgAlgebra k
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have := geometricallyConnected_of_isAlgClosed X.hom
  have haff := isAffineMorphism_restrictToTuple X hη
  obtain ⟨g, θ, hθ, hu⟩ := exists_universal_ranEvaluation X BG hL haff
    (isCoCartesianFamily_moduleFamilyProj k) (fun adjr _ adjb _ adjΔ =>
      nonempty_ranKernel_iso_of_dictionary X BG _ (hasAffineDiagonal_of_isClassifyingStack hη)
        hL.1.2.1 haff (fun _ hB => exists_affine_of_connective hB)
        (connectiveHo_of_isUniversalArrowTo_prodFst_ranSpace X) adjr adjb adjΔ) Z
  have hev := qcoh_perfect_fibres_of_affine (prod.fst (localSystems X BG) (ranSpace X))
    (ranEvaluation X BG) hL (isAffineMorphism_points_fibreToProd_ranEvaluation X BG haff)
  have hg : IsZero g := isZero_of_spreadRange fun m => by
    refine isZero_of_distinctFunctor X h₀ (fun K _ G => isZero_of_distinctWeights X hη.2.1 hc)
      fun l N => ?_
    have h := isUniversalArrowTo_op_of_isPullback (ranEvaluation X BG) hev
      (spreadRange X BG (Labels.{u} m)) (leftFibrations_spreadRange X BG _)
      (restrictToTuple X BG (Labels.{u} m)) (withTuplesRange X BG (Labels.{u} m))
      (isPullback_restrictToTuple_spreadRange X BG _) (restrictToTuple_spreadRange X BG _) θ hθ
      (sheafPullback_square (restrictToTuple_spreadRange X BG _).symm)
    have hf : sheafPullback (forgetTuple X BG (Labels.{u} m)) =
        sheafPullback (prod.fst _ _) ⋙ sheafPullback (withTuplesRange X BG (Labels.{u} m)) := by
      rw [← sheafPullback_comp, withTuplesRange_fst]
    have i := (nonempty_restrictToTuple_iso (X := X) (c ∘ l)).some
    have hZ' : Subsingleton ((sheafPullback (restrictToTuple X BG _)).obj
        ((spreadFunctor X (c ∘ l)).obj N) ⟶
          (sheafPullback (forgetTuple X BG (Labels.{u} m))).obj Z) :=
      (i.app N).homFromEquiv.subsingleton_congr.2 (hZ m l N)
    rw [hf] at hZ'
    exact ⟨fun a b => Quiver.Hom.op_inj ((h _).1 (Quiver.Hom.unop_inj (hZ'.elim _ _)))⟩
  have hR := isStableCategory_qcoh (localSystems X BG)
  have h₀ : IsZero ((sheafPullback (ranEvaluation X BG)).obj g) := isZero_sheafPullback _ hg
  exact (IsZero.iff_id_eq_zero (C := StableHomotopy hR) Z).2 ((hu Z).1 (h₀.eq_of_src _ _))

variable [ConnectedSpace (PrimeSpectrum H)]

/-- The values of the universal local system at the points of a tuple have a right adjoint that
preserves coproducts. -/
theorem exists_adjunction_colour (hη : IsClassifyingStack k H η) (hH : HopfAlgebra.IsReductive k H)
    (hL : IsPerfectArtinStack (localSystems X BG)) {m : ℕ} {v : Labels.{u} m → SheafClasses BG}
    (hv : ∀ i, v i ∈ dualisableClasses BG) :
    ∃ R, Nonempty (valuesFunctor (universalMap X BG) v ⊣ R) ∧
      ∀ J : Type u, PreservesColimitsOfShape (Discrete J) R := by
  have := quasicategory_dgAlgebra k
  have : Algebra.Smooth k H := hH.1
  obtain ⟨c', ⟨adjT⟩⟩ := exists_adjunction_tensorClass (spreadClass_mem_dualisableClasses X hv)
  obtain ⟨S, a, hS, -⟩ := exists_cocontinuous_pushforward_reductive (X := X) (J := Labels.{u} m) hη
    hH hL (isCoCartesianFamily_moduleFamilyProj k)
  obtain ⟨r, ⟨b⟩, hr⟩ := exists_cocontinuous_adjoint_evaluation_of_affine X BG
    (ULift.up ⟨Labels.{u} m⟩) hL (isAffineMorphism_restrictToTuple X hη _)
  let S' : qcohHo.obj (op (spreadPrestack X BG (Labels.{u} m))) ⥤
      qcohHo.obj (op (tuplesDeRham X (Labels.{u} m))) := (hoFunctor.map S.hom).toFunctor
  let r' : qcohHo.obj (op (localSystemsWithTuples X BG (Labels.{u} m))) ⥤
      qcohHo.obj (op (spreadPrestack X BG (Labels.{u} m))) := (hoFunctor.map r.hom).toFunctor
  have a' : sheafPullback (spreadProj X BG (Labels.{u} m)) ⊣ S' := a.homotopyCategoryAdjunction
  have b' : sheafPullback (restrictToTuple X BG (Labels.{u} m)) ⊣ r' := b.homotopyCategoryAdjunction
  have i := (nonempty_restrictToTuple_iso (X := X) v).some
  refine ⟨r' ⋙ tensorClass c' ⋙ S', ⟨((a'.comp adjT).comp b').ofNatIsoLeft i⟩, fun J => ?_⟩
  have h₁ : PreservesColimitsOfShape (Discrete J) r' :=
    FurtherTheory.StableHomotopy.preservesCoproducts.{u, u + 1} (hC := isStableCategory_qcoh _)
      (hD := isStableCategory_qcoh _) (isCocomplete_qcoh _) hr J
  have h₂ : PreservesColimitsOfShape (Discrete J) S' :=
    FurtherTheory.StableHomotopy.preservesCoproducts.{u, u + 1} (hC := isStableCategory_qcoh _)
      (hD := isStableCategory_qcoh _) (isCocomplete_qcoh _) hS J
  have h₃ := preservesCoproducts_tensorClass c' J
  exact comp_preservesColimitsOfShape r' (tensorClass c' ⋙ S')

/-- The colour of a compact crystal is compact. -/
theorem IsColour.factorsFiniteSums (hη : IsClassifyingStack k H η)
    (hH : HopfAlgebra.IsReductive k H) (hL : IsPerfectArtinStack (localSystems X BG)) {m : ℕ}
    {v : Labels.{u} m → SheafClasses BG} (hv : ∀ i, v i ∈ dualisableClasses BG)
    {N : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} m)))}
    {E : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (h : IsColour (universalMap X BG) v N E) (hN : factorsFiniteSums.{u} _ N) :
    factorsFiniteSums.{u} _ E := by
  obtain ⟨R, ⟨a⟩, hR⟩ := exists_adjunction_colour X hη hH hL hv
  obtain ⟨θ, hθ⟩ := h
  let Q := StableHomotopy.map (isStableCategory_qcoh (localSystems X BG)) (isStableCategory_qcoh _)
    (underlyingPullback (prod.fst (localSystems X BG) (tuplesDeRham X (Labels.{u} m))))
  let F : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} m))) ⥤
    StableHomotopy (isStableCategory_qcoh (prod (localSystems X BG) _)) :=
    valuesFunctor (universalMap X BG) v
  let R' : StableHomotopy (isStableCategory_qcoh (prod (localSystems X BG) _)) ⥤
    StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} m))) := R
  have a' : F ⊣ R' := a
  have hR' (J : Type u) : PreservesColimitsOfShape (Discrete J) R' := hR J
  have hθ' : Q.IsUniversalArrowTo (M := F.obj N) (N := E) θ := hθ
  have hp := preservesSmallColimits_underlyingPullback_field
    (prod.fst (localSystems X BG) (tuplesDeRham X (Labels.{u} m)))
  have (J : Type u) : PreservesColimitsOfShape (Discrete J) Q :=
    FurtherTheory.StableHomotopy.preservesCoproducts.{u, u + 1} (isCocomplete_qcoh _) hp J
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map
    (hC := isStableCategory_qcoh (localSystems X BG)) (hD := isStableCategory_qcoh _) hp
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh (localSystems X BG)) (isCocomplete_qcoh _)
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh (prod (localSystems X BG) (tuplesDeRham X (Labels.{u} m))))
    (isCocomplete_qcoh _)
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh (tuplesDeRham X (Labels.{u} m))) (isCocomplete_qcoh _)
  have := a'.rightAdjoint_preservesLimits
  have := a'.isRightAdjoint
  have : R'.Additive := Functor.additive_of_preserves_binary_products R'
  exact hθ'.factorsFiniteSums (Triangulated.factorsFiniteSums_obj a' hN)

/-- An object without maps from the colours of generators has no maps from any colour. -/
theorem subsingleton_hom_of_colours (hη : IsClassifyingStack k H η)
    (hH : HopfAlgebra.IsReductive k H) (hL : IsPerfectArtinStack (localSystems X BG)) {m : ℕ}
    {v : Labels.{u} m → SheafClasses BG} (hv : ∀ i, v i ∈ dualisableClasses BG) {J : Type u}
    {N : J → qcohHo.obj (op (tuplesDeRham X (Labels.{u} m)))}
    (hN : ∀ M, (∀ j, Subsingleton (N j ⟶ M)) → IsZero M)
    {E : J → qcohHo.obj (op (localSystems X BG))}
    (hE : ∀ j, IsColour (universalMap X BG) v (N j) (E j)) {Z : qcohHo.obj (op (localSystems X BG))}
    (h : ∀ j, Subsingleton (E j ⟶ Z)) (M) : Subsingleton
      ((valuesFunctor (universalMap X BG) v).obj M ⟶ (sheafPullback (prod.fst _ _)).obj Z) := by
  obtain ⟨R, ⟨a⟩, -⟩ := exists_adjunction_colour X hη hH hL hv
  choose ξ hξ using hE
  exact subsingleton_hom_of_generators a hN hξ h M

/-- **Compact generators of the sheaves on the local systems**: the colours of the irreducible
representations of a connected reductive group and compact crystals. -/
theorem exists_colourGenerators (hη : IsClassifyingStack k H η) (hH : HopfAlgebra.IsReductive k H)
    (hL : IsPerfectArtinStack (localSystems X BG)) (hc : HasWeights BG c) (h₀ : c l₀ = 1)
    (hd : ∀ l, c l ∈ dualisableClasses BG) :
    ∃ (I : Type u) (E : I → StableHomotopy (isStableCategory_qcoh (localSystems X BG))),
      (∀ i, factorsFiniteSums.{u} _ (E i)) ∧ (∀ Z, (∀ i, Subsingleton (E i ⟶ Z)) → IsZero Z) ∧
      ∀ i, ∃ (m : ℕ) (l : Labels.{u} m → L) (N : _),
        IsColour (universalMap X BG) (c ∘ l) N (E i) := by
  have : Algebra.Smooth k H := hH.1
  choose J N hN hdet using exists_crystalGenerators X
  choose E hE using fun i : Σ m, (Labels.{u} m → L) × J m =>
    exists_isColour (universalMap X BG) (c ∘ i.2.1) (N i.1 i.2.2)
  refine ⟨_, E, fun i => (hE i).factorsFiniteSums X hη hH hL (fun _ => hd _) (hN _ _),
    fun Z hZ => isZero_of_colours X hη hL hc h₀ fun m l M => ?_, fun i => ⟨_, i.2.1, _, hE i⟩⟩
  exact subsingleton_hom_of_colours X hη hH hL (fun i => hd (l i)) (fun M hM => hdet m M hM)
    (fun j => hE ⟨m, l, j⟩) (fun j => hZ ⟨m, l, j⟩) M

end SatakeTheory.MainEquivalence
