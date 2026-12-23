import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.PushedColours
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.PushedTuples
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Operators

/-!
# Direct images of coCartesian edges of sheaves with a point of affine space

Push-forward of sheaves on the chains of Hecke actions with a point of affine space keeps the
coCartesian edges over operators without scalars out of sheaves with pulled back colours: at most
one of the sheaves at the inputs of each output, that of the module, is not pulled back.

## Main results

* `MainEquivalence.isCoCartesianEdge_push`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SatakeTheory CartesianMonoidalCategory ClassicalLanglands
  LanglandsTheory LanglandsSpectral

noncomputable section

namespace MainEquivalence

/-- An operator without scalars has one input that is not a colour. -/
theorem eq_of_forall_algebraEmbedding_ne {S : PlainOperator.{u}}
    {i j : Fin (HeckeActionOperad.toFinPtd.obj (PlainOperator.toHecke.obj S)).card}
    (hi : ∀ c, HeckeActionOperad.algebraEmbedding.toFun _ c ≠ i)
    (hj : ∀ c, HeckeActionOperad.algebraEmbedding.toFun _ c ≠ j) : i = j := by
  have key : ∀ l : Fin (HeckeActionOperad.toFinPtd.obj (PlainOperator.toHecke.obj S)).card,
      (∀ c, HeckeActionOperad.algebraEmbedding.toFun _ c ≠ l) → l.1 = S.points.index.card :=
    fun l hl => le_antisymm (Nat.lt_succ_iff.1 l.2)
      (not_lt.1 fun h => hl ⟨l.1, h⟩ (Fin.ext rfl))
  exact Fin.ext ((key i hi).trans (key j hj).symm)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {n : ℕ} {F : CommAlgCat.{u} k ⥤ Type u}
  (α : affineCoordinates k n ≅ F ⋙ CategoryTheory.uliftFunctor.{u + 1})
  [hE : SSet.Quasicategory (globalHeckeSheaves χ hχ)]
  [hE' : SSet.Quasicategory (coordinateFamily χ hχ n)]
  {G : (⟨coordinateFamily χ hχ n, hE'⟩ : SSet.QCat.{u + 1}) ⟶ ⟨globalHeckeSheaves χ hχ, hE⟩}
  (adj : InfinityCat.Adjunction (ObjectProperty.homMk
    (globalDatumSheaves.fromChains (globalCoordinateSpace χ hχ n).hom)) G)
  (hadj : adj.IsOver (correspondenceFamily.proj (globalOperations χ hχ) (pullback.snd _ _)
    (moduleFamilyProj k)) (globalDatumSheaves.proj (globalCoordinateSpace χ hχ n).hom))

include hH α hadj

/-- **Push-forward keeps the coCartesian edges** over operators without scalars out of sheaves with
pulled back colours. -/
theorem isCoCartesianEdge_push {S T : PlainOperator.{u + 1}} (f : S ⟶ T)
    {x y : (coordinateFamily χ hχ n) _⦋0⦌} (hx : HasPulledBackColours χ hχ n x) (e : SSet.Edge x y)
    (he : IsCoCartesianEdge (globalDatumSheaves.proj (globalCoordinateSpace χ hχ n).hom) e.edge)
    (hf : (globalDatumSheaves.proj (globalCoordinateSpace χ hχ n).hom).app _ e.edge =
      ComposableArrows.mk₁ (PlainOperator.toHecke.map f)) :
    IsCoCartesianEdge (correspondenceFamily.proj (globalOperations χ hχ) (pullback.snd _ _)
      (moduleFamilyProj k)) (G.hom.app _ e.edge) := by
  have hg := isAlgebraDatum_globalCoordinateSpace χ hχ n
  obtain ⟨_, sq⟩ := exists_isPullback_coordinatePoint χ hχ α
  obtain ⟨_, _, hd⟩ := exists_isPerfectCover_affineCoordinates α
  have := quasicategory_dgAlgebra k
  have hx₀ : (globalDatumSheaves.proj (globalCoordinateSpace χ hχ n).hom).app _ x =
      ComposableArrows.mk₀ (PlainOperator.toHecke.obj S) :=
    (e.map (globalDatumSheaves.proj _)).src_eq.symm.trans
      ((congrArg ((nerve HeckeActionOperad.{u + 1}).δ 1) hf).trans (ComposableArrows.ext₀ rfl))
  obtain ⟨v, hv⟩ := exists_toFibre_eq (⟨x, (vertex_mem_fibre_iff _ _ _).2 hx₀⟩ :
    (tupleFibre _ _ _ (ComposableArrows.mk₀ (PlainOperator.toHecke.obj S))) _⦋0⦌)
  obtain rfl : (toFamily _ _ _ _).app _ v = x := congrArg Subtype.val hv
  have hU : ∀ c, HasAdjointablePush (leftFibrations_globalPoints hH χ hχ)
      (toOutputPosition (PlainOperator.toHecke.map f) c) :=
    hasAdjointablePush_globalPoints hH χ hχ (ComposableArrows.mk₁ (PlainOperator.toHecke.map f))
  refine isCoCartesianEdge_rightAdjoint_pullback hd (hasCompactUnits_affineCoordinates α) rfl rfl
    (leftFibrations_globalPoints hH χ hχ) (hg.leftFibrations_lift hH) sq
    (full_and_faithful_colourPullback_of_isPullback α) hg adj hadj
    (isCoCartesianFibration_globalHeckeSheaves hH χ hχ) (hg.isCoCartesianFibration hH)
    (fun _ he => hg.isCoCartesianEdge_fromChains hH he)
    (fun _ he => hg.isCoCartesianEdge_of_isUniversalEdge hH he) hU he hf fun i j c _ _ hi hj => ?_
  refine eq_of_forall_algebraEmbedding_ne (S := S) ?_ ?_
  · rintro c rfl
    exact hi (hx.essImage_positionSheaf hH rfl c _ _)
  · rintro c rfl
    exact hj (hx.essImage_positionSheaf hH rfl c _ _)

end MainEquivalence

end
