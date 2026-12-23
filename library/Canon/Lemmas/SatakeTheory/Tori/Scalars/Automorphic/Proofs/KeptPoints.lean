import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.ColourPoints
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.ForgottenColours
import Canon.Lemmas.SatakeTheory.Tori.Scalars.GlueTransports
import Canon.Lemmas.SatakeTheory.Tori.Scalars.OldOperation
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SpanHomotopy

/-!
# The colours of sheaves when scalars are colours

The colours of a sheaf over an operator with a further label of the module are those of the sheaf
over the operator whose scalars are colours, where the colours that stand for scalars are forgotten.

## Main results

* `SatakeTheory.isTransportOf_keepColours`: the colours are transported when others are forgotten.
* `SatakeTheory.pointsJoined_compositePoints`: the homotopy of the maps of spaces.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsTheory LanglandsTheory.Hecke LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

open OldOperation

/-- Nerves of a commutative triangle of functors. -/
lemma nerveMap_triangle {A B C : Type u} [Category.{0} A] [Category.{0} B] [Category.{0} C]
    {F : A ⥤ B} {G : B ⥤ C} {T : A ⥤ C} (h : F ⋙ G = T) : nerveMap F ≫ nerveMap G = nerveMap T :=
  congrArg nerveMap h

/-- Nerves of a commutative square of functors. -/
lemma nerveMap_square {A B B' C : Type u} [Category.{0} A] [Category.{0} B] [Category.{0} B']
    [Category.{0} C] {F : A ⥤ B} {G : B ⥤ C} {F' : A ⥤ B'} {G' : B' ⥤ C} (h : F ⋙ G = F' ⋙ G') :
    nerveMap F ≫ nerveMap G = nerveMap F' ≫ nerveMap G' :=
  congrArg nerveMap h

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H)

include hH in
/-- Points over the operations of the colours that are kept come from the middle operations, from
where they are also carried to the points of all colours. -/
theorem exists_pointsCarried_middle (c : ForgottenPoints k H X) {C : SSet.{u + 1}}
    {j : C ⟶ nerve OldOperation.{u}}
    {x : C ⟶ pullback (nerveMap (KeptOperation.toKept ColourPart.positions))
      (localOperations k H X)}
    (hx : x ≫ pullback.fst _ _ = j ≫ nerveMap forgotten) :
    ∃ m : C ⟶ pullback (nerveMap (KeptOperation.toKept algebraEmbedding)) (localOperations k H X),
      m ≫ pullback.fst _ _ = j ≫ nerveMap middleOutputs.operations ∧
      PointsCarried (localOperations k H X) (localAlgebras k H X) j
        (x ≫ pullback.snd _ _ ≫ localAlgebras k H X)
          (Functor.whiskerRight toLabelOutputs (KeptOperation.toKept algebraEmbedding))
            (m ≫ pullback.snd _ _) (x ≫ pullback.snd _ _) ∧
      PointsCarried (localOperations k H X) (localAlgebras k H X) j
        (x ≫ pullback.snd _ _ ≫ localAlgebras k H X)
          (Functor.whiskerRight toColourOutputs (KeptOperation.toKept algebraEmbedding))
            (m ≫ pullback.snd _ _) (x ≫ c.map) := by
  have hW := leftFibrations_localOperations (leftFibrations_chains (X := X) hH).1
  have hω : (x ≫ pullback.snd _ _) ≫ localOperations k H X =
      j ≫ nerveMap (KeptOperation.toKept oldPositions) := by
    rw [Category.assoc, ← pullback.condition, reassoc_of% hx]
    exact j ≫= nerveMap_triangle rfl
  have r : PointsCarried (localOperations k H X) (localAlgebras k H X) j
      (x ≫ pullback.snd _ _ ≫ localAlgebras k H X) (𝟙 _) (x ≫ pullback.snd _ _)
        (x ≫ pullback.snd _ _) := .refl hω (Category.assoc _ _ _)
  obtain ⟨y, hy, hy'⟩ := c.exists_pointsCarried forgotten (fun _ => trivial) hx
  obtain ⟨z, hz⟩ := exists_pointsCarried hW addColours hω (Category.assoc _ _ _)
  have hj := PointsCarried.joined_start
    (τ := Functor.whiskerLeft forgotten ColourPart.middleToPart) hW
    (liftsBackwardsAlong_keepsColours hH) (fun _ => ⟨keepsColours_id _, keepsColours_id _⟩)
    (fun κ => ⟨(forgotten.obj κ).src.keepsColours, keepsColours_id _⟩)
    (hz.cancel hW (by rw [addColours_comp_middleToPart]; exact r)) hy
  obtain ⟨m, hm⟩ := exists_pointsCarried hW addMiddle hω (Category.assoc _ _ _)
  have hmω : (j ≫ nerveMap middleOutputs.operations) ≫
      nerveMap (KeptOperation.toKept algebraEmbedding) = m ≫ localOperations k H X :=
    (Category.assoc _ _ _).trans ((j ≫= nerveMap_triangle rfl).trans (hm.end_operation hW).symm)
  have hm' : pullback.lift (j ≫ nerveMap middleOutputs.operations) m hmω ≫ pullback.snd _ _ = m :=
    pullback.lift_snd _ _ _
  refine ⟨pullback.lift _ m hmω, pullback.lift_fst _ _ _, ?_, ?_⟩
  · rw [hm']
    exact hm.cancel hW (by rw [addMiddle_comp_toLabelOutputs]; exact r)
  · rw [hm']
    refine hm.cancel hW ?_
    rw [addMiddle_comp_toColourOutputs]
    exact (hz.of_end hW hj).comp hW hy'

variable {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  {hχ : IsDetRatio χ}

include hH in
/-- **Objects correspond where only base colours and scalars are new**, for a reductive group. -/
theorem IsBaseExtension.objectsCorrespond_of_isReductive
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {ρ ρ' : HeckeOperation.{u}}
    {f : ρ ⟶ ρ'} (hpre : IsBaseExtension f.pre) (hpost : IsBaseExtension f.post)
    (hs : ∀ i, f.post.scalars i ≠ some (.inl ())) : ObjectsCorrespond χ hχ hG f :=
  have hL := (leftFibrations_chains (X := X) hH).1
  hpre.objectsCorrespond χ hχ (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) (invertible_runDet_chainPoint hH)
    (fun f _ _ h => exists_runPushMap hH f h)
    (fun P _ _ _ h => RunMul.exists_runCompositeMap hH P h)
    (fun f _ _ _ _ _ _ h₁ h₂ h₃ h h' _ _ _ _ _ _ =>
      isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ h h') hG hpost hs

include hH in
/-- A point of the colours, seen among all colours and in the operator with a further label, is
homotopic to the point itself in this operator. -/
theorem pointsJoined_keepColours (c : ForgottenPoints k H X) (d : ColourPoints χ hχ)
    {C : SSet.{u + 1}} {j : C ⟶ nerve OldOperation.{u}}
    {x : C ⟶ pullback (nerveMap (KeptOperation.toKept ColourPart.positions))
      (localOperations k H X)}
    (hx : x ≫ pullback.fst _ _ = j ≫ nerveMap forgotten)
    {y z : C ⟶ pullback (nerveMap (KeptOperation.toKept algebraEmbedding)) (localOperations k H X)}
    (hy : y ≫ pullback.fst _ _ = j ≫ nerveMap labelOutputs.operations)
    (hy' : y ≫ pullback.snd _ _ = x ≫ pullback.snd _ _)
    (hz : z ≫ pullback.fst _ _ = j ≫ nerveMap colourOutputs.operations)
    (hz' : z ≫ pullback.snd _ _ = x ≫ c.map)
    {w : C ⟶ pullback (nerveMap (KeptOperation.toKept labelPositions)) (globalOperations χ hχ)}
    (hw : w ≫ pullback.fst _ _ = j ≫ nerveMap withColours)
    (hw' : w ≫ pullback.snd _ _ = z ≫ keptColourDgPoints χ hχ) :
    PointsJoined (globalOperations χ hχ) (globalAlgebras χ hχ) (withColours ⋙
      KeptOperation.toWhole labelPositions ⋙ Operation.along furtherLabel toFinPtd) j
        (x ≫ pullback.snd _ _ ≫ localAlgebras k H X) (w ≫ d.map) (y ≫ keptColourDgPoints χ hχ) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hG := (leftFibrations_chains (X := X) hH).2 L χ hχ
  have hW := leftFibrations_localOperations hL
  have hW' := leftFibrations_globalOperations χ hχ hG
  obtain ⟨m, hm, hmy, hmz⟩ := exists_pointsCarried_middle hH c hx
  rw [← hy'] at hmy
  rw [← hz'] at hmz
  have g := hmy.kept (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ)
    (pullback.lift_snd _ _ _) hW hm hy
  have g' := hmz.kept (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ)
    (pullback.lift_snd _ _ _) hW hm hz
  obtain ⟨n, hn, hn'⟩ := d.exists_pointsCarried withColours isNoScalar_withColours hw
  have hb : w ≫ pullback.snd _ _ ≫ globalAlgebras χ hχ =
      x ≫ pullback.snd _ _ ≫ localAlgebras k H X := by
    have h : keptColourDgPoints χ hχ ≫ globalAlgebras χ hχ =
      pullback.snd _ _ ≫ localAlgebras k H X := pullback.lift_snd _ _ _
    rw [reassoc_of% hw', h, reassoc_of% hz', c.map_base]
  rw [hb, hw'] at hn
  rw [hb] at hn'
  have hj := PointsCarried.joined_start (τ := Functor.whiskerLeft withColours middleToColours) hW'
    (liftsBackwardsAlong_objectsCorrespond χ hχ hG) (fun _ => objectsCorrespond_id χ hχ hG _)
    (fun κ => (isBaseExtension_middleToColours _).1.objectsCorrespond_of_isReductive hH hG
      (isBaseExtension_middleToColours _).2 fun i => Fin.elim0 i) hn g'
  exact hn'.unique hW' (g.of_start hW' hj)

include hH in
/-- So the map of spaces that goes through all colours is homotopic to the one that does not. -/
theorem pointsJoined_compositePoints (c : ForgottenPoints k H X) (d : ColourPoints χ hχ) :
    PointsJoined (globalOperations χ hχ) (globalAlgebras χ hχ)
      (KeptOperation.toWhole oldPositions ⋙ Operation.along furtherLabel toFinPtd)
      (pullback.fst (nerveMap (KeptOperation.toKept oldPositions.{u})) (localOperations k H X))
      (pullback.snd _ _ ≫ localAlgebras k H X)
      (compositePoints isCompositeEmbedding_oldPositions (compositePoints
        isCompositeEmbedding_colourPositions d.map (keptColourDgPoints χ hχ)
          (keptColourDgPoints_operations χ hχ)) c.map c.map_operation)
      (comapPoints (keptColourDgPoints χ hχ) furtherLabel) := by
  let α := keptColourDgPoints χ hχ
  have αω := keptColourDgPoints_operations χ hχ
  let N := pullback (nerveMap (KeptOperation.toKept oldPositions.{u})) (localOperations k H X)
  let j : N ⟶ nerve OldOperation := pullback.fst _ _
  let x : N ⟶ pullback (nerveMap (KeptOperation.toKept ColourPart.positions))
      (localOperations k H X) := pullback.lift (j ≫ nerveMap forgotten) (pullback.snd _ _)
      ((Category.assoc _ _ _).trans ((j ≫= nerveMap_triangle rfl).trans pullback.condition))
  have hx : x ≫ pullback.fst _ _ = j ≫ nerveMap forgotten := pullback.lift_fst _ _ _
  have hx' : x ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  let g : N ⟶ pullback (nerveMap (KeptOperation.toKept colourPositions)) (localOperations k H X) :=
    pullback.lift (j ≫ nerveMap toColours) (x ≫ c.map) (by
      rw [Category.assoc, Category.assoc, c.map_operation, reassoc_of% hx]
      exact j ≫= nerveMap_square rfl)
  have hg : g ≫ pullback.fst _ _ = j ≫ nerveMap toColours := pullback.lift_fst _ _ _
  have hg' : g ≫ pullback.snd _ _ = x ≫ c.map := pullback.lift_snd _ _ _
  let u : pullback (nerveMap (KeptOperation.toKept colourPositions.{u})) (localOperations k H X) ⟶
      pullback (nerveMap (KeptOperation.toKept algebraEmbedding)) (localOperations k H X) :=
    pullback.lift (pullback.fst _ _ ≫ nerveMap isCompositeEmbedding_colourPositions.second)
      (pullback.snd _ _)
      ((Category.assoc _ _ _).trans ((_ ≫= nerveMap_triangle rfl).trans pullback.condition))
  have hu : u ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ nerveMap isCompositeEmbedding_colourPositions.second :=
    pullback.lift_fst _ _ _
  have hu' : u ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  let v : pullback (nerveMap (KeptOperation.toKept colourPositions.{u})) (localOperations k H X) ⟶
      pullback (nerveMap (KeptOperation.toKept labelPositions)) (globalOperations χ hχ) :=
    pullback.lift (pullback.fst _ _ ≫ nerveMap isCompositeEmbedding_colourPositions.first)
      (u ≫ α) (by
        rw [Category.assoc, Category.assoc, αω, reassoc_of% hu]
        exact _ ≫= nerveMap_square rfl)
  have hv : v ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ nerveMap isCompositeEmbedding_colourPositions.first :=
    pullback.lift_fst _ _ _
  have hv' : v ≫ pullback.snd _ _ = u ≫ α := pullback.lift_snd _ _ _
  have := pointsJoined_keepColours hH c d hx
    (y := pullback.lift (j ≫ nerveMap (comapOperation algebraEmbedding furtherLabel))
      (pullback.snd _ _)
      ((Category.assoc _ _ _).trans ((j ≫= nerveMap_triangle rfl).trans pullback.condition)))
    (pullback.lift_fst _ _ _) ((pullback.lift_snd _ _ _).trans hx'.symm) (z := g ≫ u)
    (by rw [Category.assoc, hu, reassoc_of% hg]; exact j ≫= nerveMap_triangle rfl)
    (by rw [Category.assoc, hu', hg'])
    (w := g ≫ v) (by rw [Category.assoc, hv, reassoc_of% hg]; exact j ≫= nerveMap_triangle rfl)
    (by rw [Category.assoc, hv', Category.assoc])
  rw [← labelOutputs.operations_toWhole, reassoc_of% hx', Category.assoc] at this
  exact this

include hH in
/-- **The colours of a sheaf over an operator with a further label** are those of the sheaf over the
operator whose scalars are colours, without these. -/
theorem isTransportOf_keepColours (d : ColourPoints χ hχ) : IsTransportOf (localHeckeProj k H X)
    (Functor.whiskerLeft oldColours ColourPart.forget) (pullback.fst (nerveMap furtherLabel)
      (correspondenceFamily.proj (globalOperations χ hχ) (globalAlgebras χ hχ)
        (moduleFamilyProj k)))
    (d.family ≫ globalHeckeSheaves.keepColours χ hχ)
    (pullback.snd _ _ ≫ globalHeckeSheaves.keepColours χ hχ) := by
  obtain ⟨c, h⟩ := exists_forgottenPoints (X := X) hH
  let p := moduleFamilyProj k
  let α := keptColourDgPoints χ hχ
  have αω := keptColourDgPoints_operations χ hχ
  have αβ : α ≫ globalAlgebras χ hχ = pullback.snd _ _ ≫ localAlgebras k H X :=
    pullback.lift_snd _ _ _
  have hW := leftFibrations_globalOperations χ hχ ((leftFibrations_chains (X := X) hH).2 L χ hχ)
  have h₁ := compositePoints_operation isCompositeEmbedding_colourPositions d.map d.map_operation α
    αω
  have h₂ := compositePoints_base isCompositeEmbedding_colourPositions d.map d.map_base α αω αβ
  have e : d.family ≫ globalHeckeSheaves.keepColours χ hχ =
      correspondenceFamily.span colourPositions p _ h₁ h₂ :=
    span_keep isCompositeEmbedding_colourPositions p d.map d.map_operation d.map_base α αω αβ
  have e' : pullback.snd _ _ ≫ globalHeckeSheaves.keepColours χ hχ = _ :=
    snd_keep (ι₂ := algebraEmbedding) p α αω αβ furtherLabel
  rw [e, e']
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  refine (c.isTransportOf h oldColours
    (correspondenceFamily.span_proj colourPositions p _ h₁ h₂).symm).congr_right hq ?_
  have e₂ := span_span isCompositeEmbedding_oldPositions p _ h₁ h₂ c.map c.map_operation c.map_base
  refine Eq.mpr (congrArg (AreNaturallyEquivalentOver (localHeckeProj k H X) · _) e₂) ?_
  obtain ⟨l, l₀, l₁, hl⟩ := pointsJoined_compositePoints hH c d
  have : InnerFibration
    (correspondenceFamily.proj (localOperations k H X) (localAlgebras k H X) p) := hq.1
  have := quasicategory_dgAlgebra k
  exact areNaturallyEquivalentOver_span oldPositions p hW l (by simpa using hl =≫ fst _ _)
    (by simpa using hl =≫ snd _ _) l₀ l₁ _ _ _ _

end SatakeTheory

end
