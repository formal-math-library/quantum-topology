import Canon.Lemmas.MainEquivalence.Families.Proofs.BijectiveReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.FixedReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.IdentifiedPoints
import Canon.Lemmas.MainEquivalence.Families.Proofs.LocalReadings

/-!
# Permutations that fix a point of a cover act trivially on colours

Permutations of labelled points of a curve over a cover fix a point of pairs of bundles over it.  A
colour with these labels is read at this point as the colour where the labels that they exchange are
identified.  They act trivially on the latter, so they act trivially on the reading of the colour.

## Main result

* `SatakeTheory.MainEquivalence.IdentifiedChains.exists_map_move_eq`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  SSet ClassicalLanglands LanglandsStatement LanglandsSpectral InfinityCat DerivedGeometry
  LanglandsTheory LanglandsStatement.HeckeActionOperad SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre
  LanglandsTheory.Hecke
open CategoryTheory.Functor (BaseChange)
open DerivedGeometry.ClassicalPrestack (fiberProduct deRhamMap)
open InfinityCat.SegalFibration (mapHo)

namespace SatakeTheory.MainEquivalence

variable {n r : ℕ} {l : Fin (n + 1) → Fin (r + 1)} {hl : Function.Surjective l}
  {G : Subgroup (Equiv.Perm (Fin (n + 1)))} {hG : ∀ σ ∈ G, ∀ i, l (σ i) = l i}
  {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S R : CommAlgCat.{u} k} {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X} [Mono (lift v p)]
  {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
  {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  {hq : IsPullback q p' p ((algSpec (.of k)).map (affineMap φ).op)}
  {z : Fin (n + 1) → ((algSpec (.of k)).obj (op R) ⟶ X)}
  {d : graphsComplement (fun i : ULift.{u} (Fin (n + 1)) => z i.down) ⟶ U'}
  {hd : d ≫ lift (q ≫ v) p' = graphsComplementι _}
  {b : Equiv.Perm (Fin (n + 1)) →
    ((affineBase R).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory)}
  {hb : ∀ σ τ, (b σ).comp (b τ) = b (σ * τ)} {hφ : ∀ σ, (b σ).comp φ = φ}
  {hz : ∀ σ j, (algSpec (.of k)).map (affineMap (b σ)).op ≫ z j = z (σ j)}
  {D : ClassicalPrestack k}
  {x : D.toBasedCategory ⥤ᵇ (fiberProduct φ (pairsToBase (p := p) (v := v) L)).toBasedCategory}
  (c : IdentifiedChains hl hG χ hχ hq d hd hb hφ hz x)
  (E : Deck.BaseImages (coverChains χ hχ hq d hd hb hφ hz))
  (hlift : ∀ (a : HeckeChain χ hχ) {d} (f : (HeckeChain.toBase χ hχ).obj a ⟶ d),
    ∃ (b : HeckeChain χ hχ) (φ : a ⟶ b), (HeckeChain.toBase χ hχ).IsHomLift f φ)
  (hp : ∀ {a b : HeckeChain χ hχ} (φ : a ⟶ b),
    (HeckeChain.toBase χ hχ).IsStronglyCocartesian ((HeckeChain.toBase χ hχ).map φ) φ)
  (hα : IsCoCartesianFibration (automorphicFamily.proj k H X))
  (hx : ∀ σ ∈ G, x.comp (moveFirst (pairsToBase L) (hφ σ)) = x)
  {a' : nerve (Operation ((Deck.functor (labelsAction.{u + 1} n) ⋙ algebraPart) ⋙
    FactorisationOperad.toFinPtd)) ⊗ (Prestack.dgPoints (fiberProduct φ
      (pairsToBase (p := p) (v := v) L)).deRham : SSet.{u + 1}) ⟶
        dgPointsOver (automorphicPoints.toAlgebras k H X)}
  {hω' : a' ≫ pullback.fst _ _ ≫ automorphicPoints.toOperation k H X =
    fst _ _ ≫ nerveMap (Operation.along (Deck.functor (labelsAction.{u + 1} n) ⋙ algebraPart)
      FactorisationOperad.toFinPtd)}
  (h : IsKeptPoints (κ := algebraEmbedding.{u + 1}) (α := keptColourDgPoints χ hχ)
    (a := Deck.actedPoints (isPullback_globalChains χ hχ) hp E) hω')
  {Z : Deck.ActedOver (indexFunctor (automorphicFamily.proj k H X)) fun σ =>
    (((labelsAction n).comp algebraPart).act σ).app (⟨0⟩ : Ends.{u + 1})}
  {y : ((SSet.truncation 2).obj (automorphicFamily k H X : SSet.{u + 1})).HomotopyCategory}
  {θ : Z.obj ⟶ y} (hθ : (indexFunctor (automorphicFamily.proj k H X)).IsStronglyCocartesian
    (Hom.points (colourDiagonal l hl)) θ)

include hH c hlift hx hθ in
/-- **Permutations that fix a point act trivially on the colours there.** -/
theorem IdentifiedChains.exists_map_move_eq (σ : G) (hm : (Z.move σ.1).hom ≫ θ = θ) :
    ∃ e, (readLocal (chainPoints_algebra _ _) h hα ⋙ mapHo (pullValues (deRhamMap x))).map
      ((Deck.ActedOver.lift (h := (labelsAction n).comp algebraPart) Z).move σ.1).hom =
        eqToHom e := by
  obtain ⟨I, hI₀, hI₁⟩ := c.exists_images E hlift
  obtain ⟨_, ⟨_, hk⟩, -⟩ := existsUnique_colourPoints χ hχ (chainPoints_operation
    (isPullback_globalChains χ hχ) (I.acted.functor_comp hp c.acted.chain_comp))
  have e₀ := moveBase_readLocal_square (chainPoints_operation _ _) (chainPoints_algebra _ _) hk hα
    (chainPoints_operation _ _) (chainPoints_algebra _ _) h
    (T := Prod.sectL (Deck.{u + 1} G) (⟨0⟩ : Stages.{u + 1}))
    (T₀ := Deck.inclusionAt.{u + 1} G (⟨0⟩ : Ends.{u + 1})) rfl rfl HEq.rfl HEq.rfl
    (c.along_given E hp hI₀ hx)
  have e₁ := (moveBase_readLocal_square (chainPoints_operation _ _) (chainPoints_algebra _ _) hk hα
    (chainPoints_operation _ _) (chainPoints_algebra _ _) hk
    (T := Prod.sectL (Deck.{u + 1} G) (⟨1⟩ : Stages.{u + 1}))
    (T₀ := Deck.unitAt.{u + 1} G (⟨1⟩ : Stages.{u + 1})) rfl rfl HEq.rfl HEq.rfl (t := 𝟙 _)
    ((c.along_identified hp hI₁).trans ((congrArg (· ≫ _) ((congrArg (_ ◁ ·)
      (Prestack.dgPointsMap_id _)).trans (MonoidalCategory.whiskerLeft_id _ _))).trans
        (Category.id_comp _)).symm)).trans (congrArg (_ ⋙ _ ⋙ ·) (mapHo_pullValues_of_eq rfl))
  have e₂ := moveBase_readLocal_of_eq (chainPoints_operation _ _) (chainPoints_algebra _ _) hk hα
    ((Deck.translate σ).prod (𝟭 Stages.{u + 1})) (chainPoints_algebra _ _) hk
      (c.translate_identified hp σ)
  let A := (identifyAction.{u + 1} hl hG).comp algebraPart
  let g : (⟨0⟩ : Stages.{u + 1}) ⟶ ⟨1⟩ := Stages.isInitial.to _
  have hg : (Deck.functor A).map (Prod.mkHom (𝟙 (⟨1⟩ : Deck.{u + 1} G)) g) =
      Hom.points (colourDiagonal l hl) :=
    (congrArg (fun t => NatTrans.app t (⟨0⟩ : Stages.{u + 1}) ≫ _) A.act_one).trans
      (Category.id_comp _)
  have hθ' := hθ.toIsHomLift
  have hy : (indexFunctor (automorphicFamily.proj k H X)).obj y = (heckeObject.{u + 1} r).points :=
    IsHomLift.codomain_eq _ (Hom.points (colourDiagonal.{u + 1} l hl)) θ
  let f : (⟨(⟨1⟩, ⟨0⟩), Z.obj, Z.obj_eq⟩ : BaseChange (Deck.functor A)
      (indexFunctor (automorphicFamily.proj k H X))) ⟶ ⟨(⟨1⟩, ⟨1⟩), y, hy⟩ :=
    ⟨Prod.mkHom (𝟙 _) g, θ, (congrArg (fun t => Functor.IsHomLift _ t θ) hg).mpr hθ'⟩
  have : IsIso ((readLocal (chainPoints_algebra _ _) hk hα).map f) := by
    refine isIso_readFamily_of_isBijectivePart hH _ _ hα
      ((congrArg (fun t => Functor.IsStronglyCocartesian _ t θ) hg).mpr hθ) ?_ ?_
    · refine (congrArg (fun t => ∀ r, IsBijectivePart (toOutputPosition
        (π := FactorisationOperad.toFinPtd.{u + 1}) t r)) hg).mpr ?_
      exact isBijectivePart_colourDiagonal hl
    · refine (congrArg (fun t => IsIso (FactorisationOperad.toFinPtd.{u + 1}.map t)) hg).mpr ?_
      have e : FactorisationOperad.toFinPtd.{u + 1}.map (Hom.points (colourDiagonal.{u + 1} l hl)) =
          𝟙 (FinPtd.of.{u + 1} 1) :=
        funext fun (i : Fin 1) => congrArg some (Subsingleton.elim (α := Fin 1) _ _)
      exact e ▸ IsIso.id (FinPtd.of.{u + 1} 1)
  exact Deck.exists_map_lift_move_eq (h := A) (h₀ := (labelsAction.{u + 1} n).comp algebraPart)
    (x := ⟨0⟩) (y := ⟨1⟩) (x₀ := ⟨0⟩) (hx := rfl) (hy := rfl) e₀ e₂ e₁ Z f hm

end SatakeTheory.MainEquivalence

end
