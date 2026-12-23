import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CastValues
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.ChangeRing
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FormalChains
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Tautological
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.SeamReduction
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.UndottedFunctor
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.FormalComparison
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.InducedMaps

/-!
# Khovanov chains as disoriented chains

A labelling of circles stands for discs on them, so for seamless surfaces from the empty diagram.
Through a comparison with the formal bracket this sends the Khovanov chains of a height to the
disoriented ones, and the matrices that formal matrices over the integers give on either side
correspond; so do the differentials.

## Main definitions

* `ClarkMorrisonWalker.plainDiscs`: labellings as combinations of seamless discs;
* `ClarkMorrisonWalker.FormalComparison.chainsOfLabels`: Khovanov chains as disoriented chains.

## Main results

* `ClarkMorrisonWalker.plainDiscs_comp_plainFunctor`;
* `ClarkMorrisonWalker.FormalComparison.khAct_chainsOfLabels`,
  `ClarkMorrisonWalker.FormalComparison.khDifferential_chainsOfLabels`.
-/

noncomputable section

open CategoryTheory

namespace Canon.ClarkMorrisonWalker

open BarNatan LinkHomology DisorientedSurface UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable (R : Type) [CommRing R] (ω : Rˣ)

/-- A combination of labellings of circles as the combination of the seamless discs it names. -/
def plainDiscs (C : Type) [Fintype C] [DecidableEq C] :
    ((C → KhovanovLabel) → R) →ₗ[R] TautologicalModule R ω (DisorientedSmoothing.ofCircles C) :=
  plainHom (S := DisorientedSmoothing.empty) (T := DisorientedSmoothing.ofCircles C) R ω ∘ₗ
    discMap R (LocalCob.mk (Smoothing.ofCircles C))

variable {R ω}

/-- A labelling goes to its discs. -/
theorem plainDiscs_single {C : Type} [Fintype C] [DecidableEq C] (l : C → KhovanovLabel) :
    plainDiscs R ω C (Pi.single l 1) = DisorientedLocalCob.ofSurface (plainSurface
      (S := DisorientedSmoothing.empty) (T := DisorientedSmoothing.ofCircles C)
      (Cobordism.labelledDiscs (Smoothing.ofCircles C) l)) := by
  rw [plainDiscs, LinearMap.comp_apply, discMap, Fintype.linearCombination_apply_single, one_smul]
  exact plainHom_localClass _

/-- Discs followed by the surface of a formal cobordism are the discs of Khovanov's image. -/
theorem plainDiscs_comp_plainFunctor {X Y : UndottedCob R 0} (x : X ⟶ Y)
    (v : (X.smoothing.Circle → KhovanovLabel) → R) :
    plainDiscs R ω X.smoothing.Circle v ≫ dottedMap ((plainFunctor R ω).map x) =
      plainDiscs R ω Y.smoothing.Circle
        (dottedHomMap R X.smoothing Y.smoothing (localToDotted _ _ x.1) v) := by
  let P : (DisorientedLocalCob.of DisorientedSmoothing.empty : DottedSurfaceCob R ω) ⟶
      DisorientedLocalCob.of (DisorientedSmoothing.ofCircles X.smoothing.Circle) :=
    plainDiscs R ω X.smoothing.Circle v
  have h : Linear.leftComp R
        (DisorientedLocalCob.of (DisorientedSmoothing.ofCircles Y.smoothing.Circle) :
          DottedSurfaceCob R ω) P ∘ₗ
        (DisorientedLocalCob.toDottedRelations R ω).mapLinearMap R
          (X := DisorientedLocalCob.of (DisorientedSmoothing.ofCircles X.smoothing.Circle))
          (Y := DisorientedLocalCob.of (DisorientedSmoothing.ofCircles Y.smoothing.Circle)) ∘ₗ
          plainLocalHom R ω X.smoothing Y.smoothing =
      plainDiscs R ω Y.smoothing.Circle ∘ₗ
        (dottedHomMap R X.smoothing Y.smoothing ∘ₗ localToDotted _ _).flip v := by
    refine localHom_ext fun f => ?_
    show P ≫ (DisorientedLocalCob.toDottedRelations R ω).map
        (plainLocalHom R ω X.smoothing Y.smoothing (localClass (localRelations R) f)) =
      plainDiscs R ω Y.smoothing.Circle (dottedHomMap R X.smoothing Y.smoothing
        (localToDotted _ _ (localClass (localRelations R) f)) v)
    rw [plainLocalHom_localClass, localToDotted_localClass, dottedHomMap_localClass]
    have key := congrArg
      (plainHom (S := DisorientedSmoothing.empty)
        (T := DisorientedSmoothing.ofCircles Y.smoothing.Circle) R ω)
      (discMap_naturality (S := LocalCob.mk (Smoothing.ofCircles X.smoothing.Circle))
        (T := LocalCob.mk (Smoothing.ofCircles Y.smoothing.Circle))
        (localClass (dottedRelations R) (circlesCobordism f)) v)
    refine Eq.trans ?_ ((key.trans ?_).trans rfl)
    · refine Eq.trans ?_ (plainHom_localComp (S := DisorientedSmoothing.empty)
        (T := DisorientedSmoothing.ofCircles X.smoothing.Circle)
        (U := DisorientedSmoothing.ofCircles Y.smoothing.Circle) _ _).symm
      exact congrArg (P ≫ ·) (plainHom_localClass
        (S := DisorientedSmoothing.ofCircles X.smoothing.Circle)
        (T := DisorientedSmoothing.ofCircles Y.smoothing.Circle) (circlesCobordism f)).symm
    · show plainDiscs R ω Y.smoothing.Circle _ = _
      rw [dottedHomMap_localClass]
      rfl
  exact LinearMap.congr_fun h x.1

namespace FormalComparison

variable {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar}
  (κ : FormalComparison (plainFunctor R ω) hD) (κ' : FormalComparison (plainFunctor R ω) hD')

/-- The values of a chain at a state, with the sign of the height, on the circles of its code. -/
def stateLabels (hD : (ofLinkDiagram D).IsPlanar) (B : Finset (Fin D.numCrossings)) :
    (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (((stateSmoothing hD B).Circle → KhovanovLabel) → R) :=
  ((-1 : R) ^ B.card.choose 2) •
    LinearMap.funLeft R R fun l => ⟨B, (codeLabels hD B).symm l⟩

/-- Khovanov chains as disoriented chains of height `r`: at each state the discs of the labels,
carried over by the comparison. -/
def chainsOfLabels (r : ℤ) :
    (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R] KhChains R ω D r :=
  LinearMap.pi fun B =>
    Linear.rightComp R _ (dottedMap (κ.iso B.1).hom) ∘ₗ
      plainDiscs R ω (stateSmoothing hD B.1).Circle ∘ₗ stateLabels hD B.1

/-- The chain at a state. -/
theorem chainsOfLabels_apply (r : ℤ) (v : KhovanovGenerator D.toUnorientedDiagram → R)
    (B : StateLayer D r) :
    κ.chainsOfLabels r v B = plainDiscs R ω (stateSmoothing hD B.1).Circle
      (stateLabels hD B.1 v) ≫ dottedMap (κ.iso B.1).hom :=
  rfl

/-- Formal matrices over the integers act on disoriented chains as on Khovanov chains. -/
theorem khAct_chainsOfLabels (f : FormalFamily hD hD') {r r' : ℤ}
    (hf : ∀ r₀, r₀ ≠ r → f r₀ r' = 0) (v : KhovanovGenerator D.toUnorientedDiagram → R) :
    khAct (fun B B' => κ.entry κ'
        ((UndottedCob.changeRing (Int.castRingHom R) 0).map (f r r' B B')))
        (κ.chainsOfLabels r v) =
      κ'.chainsOfLabels r' (familyChains R f v) := by
  classical
  funext B'
  rw [khAct_apply, chainsOfLabels_apply]
  simp only [chainsOfLabels_apply]
  have cancel : ∀ {C : Type 1} [Category C] {Z U U' V W : C} (p : Z ⟶ U) (a : U ⟶ U')
      (a' : U' ⟶ U) (g : U ⟶ V) (b : V ⟶ W), a ≫ a' = 𝟙 U →
      (p ≫ a) ≫ a' ≫ g ≫ b = (p ≫ g) ≫ b := fun p a a' g b h => by
    rw [Category.assoc, ← Category.assoc a, h, Category.id_comp, Category.assoc]
  have step : ∀ B : StateLayer D r, (plainDiscs R ω (stateSmoothing hD B.1).Circle
      (stateLabels hD B.1 v) ≫ dottedMap (κ.iso B.1).hom) ≫ dottedMap (κ.entry κ'
        ((UndottedCob.changeRing (Int.castRingHom R) 0).map (f r r' B B'))) =
      plainDiscs R ω (stateSmoothing hD' B'.1).Circle (dottedHomMap R _ _ (localToDotted _ _
        (changeLocalHom (Int.castRingHom R) _ _ (f r r' B B').1)) (stateLabels hD B.1 v)) ≫
          dottedMap (κ'.iso B'.1).hom := fun B => by
    refine (congrArg (_ ≫ ·) ((dottedMap_comp (κ.iso B.1).inv _).trans
      (congrArg (_ ≫ ·) (dottedMap_comp _ _)))).trans ((cancel _ _ _ _ _ ?_).trans ?_)
    · exact (dottedMap_comp _ _).symm.trans ((congrArg dottedMap (κ.iso B.1).hom_inv_id).trans
        (CategoryTheory.Functor.map_id (UndottedDisorientedCob.toDotted R ω) _))
    · exact congrArg (· ≫ dottedMap (κ'.iso B'.1).hom) (plainDiscs_comp_plainFunctor
        ((UndottedCob.changeRing (Int.castRingHom R) 0).map (f r r' B B')) (stateLabels hD B.1 v))
  refine (Finset.sum_congr rfl fun B _ => step B).trans ((Preadditive.sum_comp _ _ _).symm.trans
    (congrArg (· ≫ _) ((map_sum _ _ _).symm.trans (congrArg _ ?_))))
  funext l
  obtain ⟨y, rfl⟩ := (codeLabels hD' B'.1).surjective l
  refine (Finset.sum_apply _ _ _).trans
    ((Finset.sum_congr rfl fun B _ => dottedHomMap_changeLocalHom _ _ _).trans ?_)
  obtain ⟨B', rfl⟩ := B'
  show _ = (-1 : R) ^ B'.card.choose 2 * ∑ g, (familyCoeff f g
    ⟨B', (codeLabels hD' B').symm (codeLabels hD' B' y)⟩ : R) * v g
  rw [Equiv.symm_apply_apply, sum_generators_layer r _ fun g hg => by
    rw [familyCoeff_eq_zero f (hf _ hg), Int.cast_zero, zero_mul], Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  refine (Equiv.sum_comp (codeLabels hD B.1) _).symm.trans
    ((Finset.sum_congr rfl fun x _ => ?_).trans (Finset.mul_sum _ _ _).symm)
  refine Eq.trans ?_ (congrArg (fun n : ℤ => (-1 : R) ^ B'.card.choose 2 * ((n : R) * v ⟨B.1, x⟩))
    (familyCoeff_layer f B ⟨B', rfl⟩ x y)).symm
  show _ * ((-1 : R) ^ B.1.card.choose 2 * v ⟨B.1, (codeLabels hD B.1).symm
    (codeLabels hD B.1 x)⟩) = _
  rw [Equiv.symm_apply_apply]
  have alg : ∀ (n : ℤ) (a b : ℕ) (u : R), (n : R) * ((-1) ^ a * u) =
      (-1) ^ b * ((((-1) ^ (a + b) * n : ℤ) : R) * u) := fun n a b u => by
    have h : ((-1 : R) ^ b) * (-1) ^ b = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    push_cast
    rw [pow_add]
    linear_combination (-((n : R) * (-1) ^ a * u)) * h
  exact alg _ _ _ _

/-- The differentials correspond. -/
theorem khDifferential_chainsOfLabels (hP : D.IsPlanar) {r r' : ℤ} (hr : r + 1 = r')
    (v : KhovanovGenerator D.toUnorientedDiagram → R) :
    khDifferential R ω D r r' (κ.chainsOfLabels r v) =
      κ.chainsOfLabels r' (khovanovDifferential R D v) := by
  subst hr
  rw [← familyChains_differential (R := R) (hD := hD) hP]
  refine Eq.trans ?_ (κ.khAct_chainsOfLabels κ ((ofLinkDiagram D).bracket ℤ hD).d
    (fun r₀ h => HomologicalComplex.shape _ _ _ fun e => h (add_right_cancel e)) v)
  rw [khDifferential]
  refine congrArg (fun x => khAct x (κ.chainsOfLabels r v)) (funext fun B => funext fun C => ?_)
  refine (κ.entry_edgeMatrix B.1 C.1).symm.trans (congrArg (κ.entry κ) ?_)
  exact ((congrArg (UndottedCob.changeRing (Int.castRingHom R) 0).map
    ((ofLinkDiagram D).bracket_d_apply ℤ hD r B C)).trans
      (changeRing_edgeEntry (Int.castRingHom R) hD B.1 C.1)).symm

/-- The chain map lifted from a formal one over the integers acts as on Khovanov chains. -/
theorem khChainsMap_lift_chainsOfLabels {h : IsSquareZero R ω D} {h' : IsSquareZero R ω D'}
    (φ : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD') (r : ℤ)
    (v : KhovanovGenerator D.toUnorientedDiagram → R) :
    khChainsMap (κ.lift κ' (h := h) (h' := h')
        (VirtualTangleDiagram.changeRingHom (Int.castRingHom R) φ)) r (κ.chainsOfLabels r v) =
      κ'.chainsOfLabels r (formalChains R φ v) := by
  refine Eq.trans ?_ (κ.khAct_chainsOfLabels κ' (chainFamily φ)
    (fun r₀ h => chainFamily_of_ne φ h) v)
  rw [khChainsMap]
  refine congrArg (fun x => khAct x (κ.chainsOfLabels r v)) (funext fun B => funext fun C => ?_)
  refine (κ.lift_f_apply κ' _ r B C).trans (congrArg (κ.entry κ') ?_)
  exact (VirtualTangleDiagram.changeRingHom_apply (Int.castRingHom R) φ r B C).trans
    (congrArg (UndottedCob.changeRing (Int.castRingHom R) 0).map
      (congrFun (congrFun (chainFamily_self φ r) B) C).symm)

end FormalComparison

end Canon.ClarkMorrisonWalker

end
