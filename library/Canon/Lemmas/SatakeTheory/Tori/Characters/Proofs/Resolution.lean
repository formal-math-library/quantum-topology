import Canon.Lemmas.DerivedGeometry.BaseChange.StrictPullback
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.CharacterClass
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Diagonals
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.LineBaseChange
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.LineFunctor
import Canon.Lemmas.SatakeTheory.Tori.Characters.Representatives

/-!
# Pushforwards to the spread prestack are sums of their parts on strata

Over the tuples in a diagonal of `X^J` whose points are otherwise distinct, a pushforward to the
spread prestack `B_{X^J}` is the sum of its parts for the families of characters supported on
representatives of the points.

## Main results

* `SatakeTheory.Tori.isPullback_distinct_diagonal`: the strata as base changes;
* `SatakeTheory.Tori.isIso_restrict_sigmaDesc`: pushforwards on strata.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry
  InfinityCat LanglandsStatement

noncomputable section

namespace SatakeTheory.Tori

/-- A functor that preserves coproducts carries the map out of a coproduct to an isomorphism when
its values on the terms are, up to isomorphism and reindexing, the terms of a coproduct. -/
theorem isIso_map_sigmaDesc {C D : Type*} [Category* C] [Category* D] [HasCoproducts.{u} C]
    [HasCoproducts.{u} D] (G : C ⥤ D) {I M : Type u} [PreservesColimitsOfShape (Discrete I) G]
    {A : I → C} {V : C} (a : ∀ i, A i ⟶ V) (e : I ≃ M) {A' : M → D} {a' : ∀ m, A' m ⟶ G.obj V}
    (w : ∀ i, A' (e i) ≅ G.obj (A i)) (hw : ∀ i, (w i).hom ≫ G.map (a i) = a' (e i))
    (h : IsIso (Sigma.desc a')) : IsIso (G.map (Sigma.desc a)) := by
  have h₁ : sigmaComparison G A ≫ G.map (Sigma.desc a) =
      (Sigma.whiskerEquiv (f := fun i => G.obj (A i)) e w).hom ≫ Sigma.desc a' := by
    refine Sigma.hom_ext _ _ fun i => ?_
    simp [← hw]
  have h₂ : IsIso (sigmaComparison G A ≫ G.map (Sigma.desc a)) := h₁ ▸ inferInstance
  exact IsIso.of_isIso_comp_left (sigmaComparison G A) _

open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {B : Prestack k} {J : Type u}

/-- The part over distinct points of the base change of the spread prestack to a diagonal. -/
theorem isPullback_distinct_diagonal (r : Setoid J) :
    IsPullback (distinctSpreadProj X B (Quotient r)).hom.left
      (distinctSpreadInclusion X B (Quotient r) ≫
        spreadDiagonal X B (Quotient.mk r : J → Quotient r)).hom.left
      (distinctInclusion X (Quotient r) ≫
        tuplesDiagonal X (Quotient.mk r : J → Quotient r)).hom.left
      (spreadProj X B J).hom.left :=
  (subprestack.isPullback_map distinctPoints_closed (spreadProj X B (Quotient r))).paste_vert
    (isPullback_spreadDiagonal X B Quotient.mk_surjective).flip

variable [CharZero k] {Λ : Type u} [AddCommGroup Λ] (χ : Multiplicative Λ →* (SheafClasses B)ˣ)
  [Fintype J] [LinearOrder J] [∀ T : Prestack k, HasCoproducts.{u} (qcohHo.obj (op T))]
  [∀ {S T : Prestack k} (φ : S ⟶ T) (I : Type u),
    PreservesColimitsOfShape (Discrete I) (sheafPullback φ)]

/-- **A pushforward is on every stratum the sum of its parts** for the characters supported on
representatives of the classes, when sheaves over distinct points are sums of their parts. -/
theorem isIso_restrict_sigmaDesc
    (hsum : ∀ (K : Type u) [Fintype K] {V : qcohHo.obj (op (distinctSpread X B K))}
      (E : (K → Λ) → qcohHo.obj (op (distinctTuples X K)))
      (a : ∀ m, (distinctCharacterFunctor X χ m).obj (E m) ⟶ V),
      (∀ m N, Function.Bijective fun f : N ⟶ E m => (distinctCharacterFunctor X χ m).map f ≫ a m) →
        IsIso (Sigma.desc a))
    {T : Prestack k} {σ : T ⟶ spreadPrestack X B J} (hσ : HasPerfectFibres σ)
    (hq : HasPerfectFibres (σ ≫ spreadProj X B J)) {V : qcohHo.obj (op (spreadPrestack X B J))}
    {L : qcohHo.obj (op T)} (v : (sheafPullback σ).obj V ⟶ L)
    (hv : ∀ Z, Function.Bijective fun f : Z ⟶ V => (sheafPullback σ).map f ≫ v)
    {E : (J → Λ) → qcohHo.obj (op (tuplesDeRham X J))}
    (a : ∀ l, (characterFunctor X χ l).obj (E l) ⟶ V)
    (ha : ∀ l N, Function.Bijective fun f : N ⟶ E l => (characterFunctor X χ l).map f ≫ a l)
    (r : Setoid J) :
    IsIso ((sheafPullback (distinctSpreadInclusion X B (Quotient r) ≫
      spreadDiagonal X B (Quotient.mk r : J → Quotient r))).map
        (Sigma.desc fun l : (leastSupported r : Set (J → Λ)) => a l)) := by
  classical
  let K := Quotient r
  let t := distinctSpreadInclusion X B K ≫ spreadDiagonal X B (Quotient.mk r : J → K)
  let s := distinctInclusion X K ≫ tuplesDiagonal X (Quotient.mk r : J → K)
  have hY := isPullback_distinct_diagonal (B := B) X r
  have hs : SSet.leftFibrations s.hom.left :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _
      (leftFibrations_fullSubcomplex_ι _ distinctPoints_closed)
      (isDiscreteLeftFibration_tuplesDiagonal X _).leftFibrations
  have ht : SSet.leftFibrations t.hom.left :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) hY hs
  have hT := (strictPullback.isPullback_points σ t ht).flip
  have wY : distinctSpreadProj X B K ≫ s = t ≫ spreadProj X B J :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext hY.w)
  let e : (leastSupported r : Set (J → Λ)) ≃ (K → Λ) := Equiv.ofBijective _ (bijective_sum_class r)
  -- restricted couniversal arrows
  have key : ∀ l : (leastSupported r : Set (J → Λ)), ∃ (E' : qcohHo.obj (op (distinctTuples X K)))
      (a' : (distinctCharacterFunctor X χ (e l)).obj E' ⟶ (sheafPullback t).obj V)
      (w : (distinctCharacterFunctor X χ (e l)).obj E' ≅
        (sheafPullback t).obj ((characterFunctor X χ l.1).obj (E l))),
      (∀ N, Function.Bijective fun f : N ⟶ E' =>
        (distinctCharacterFunctor X χ (e l)).map f ≫ a') ∧
        w.hom ≫ (sheafPullback t).map (a l) = a' := by
    intro l
    have hc : pullbackClass t (characterClass X χ J (.ofAdd l.1) : SheafClasses _) =
        pullbackClass (distinctSpreadInclusion X B K)
          (characterClass X χ K (.ofAdd (e l)) : SheafClasses _) :=
      (pullbackClass_pullbackClass _ _ _).symm.trans (congrArg (pullbackClass _)
        (congrArg Units.val (pullbackClass_spreadDiagonal X χ (Quotient.mk r) l.1)))
    obtain ⟨θ, hθ⟩ := exists_iso_couniversal_restrict hs hY hT wY
      (strictPullback.condition σ t ht).symm hσ hq (characterClass X χ J (.ofAdd l.1))
    have h : ∀ c', pullbackClass t (characterClass X χ J (.ofAdd l.1) : SheafClasses _) = c' →
        ∃ (E' : qcohHo.obj (op (distinctTuples X K)))
          (a' : (sheafPullback (distinctSpreadProj X B K) ⋙ tensorClass c').obj E' ⟶
            (sheafPullback t).obj V)
          (w : (sheafPullback (distinctSpreadProj X B K) ⋙ tensorClass c').obj E' ≅
            (sheafPullback t).obj ((characterFunctor X χ l.1).obj (E l))),
          (∀ N, Function.Bijective fun f : N ⟶ E' =>
            (sheafPullback (distinctSpreadProj X B K) ⋙ tensorClass c').map f ≫ a') ∧
            w.hom ≫ (sheafPullback t).map (a l) = a' := by
      rintro _ rfl
      exact ⟨_, _, θ.symm.app (E l), hθ v hv (a l) (ha l), rfl⟩
    exact h _ hc
  have hm : ∀ m : K → Λ, ∃ (E' : qcohHo.obj (op (distinctTuples X K)))
      (a' : (distinctCharacterFunctor X χ m).obj E' ⟶ (sheafPullback t).obj V),
      (∀ N, Function.Bijective fun f : N ⟶ E' => (distinctCharacterFunctor X χ m).map f ≫ a') ∧
        ∀ l, e l = m → ∃ w : (distinctCharacterFunctor X χ m).obj E' ≅
          (sheafPullback t).obj ((characterFunctor X χ l.1).obj (E l)),
          w.hom ≫ (sheafPullback t).map (a l) = a' := by
    intro m
    obtain ⟨l, rfl⟩ := e.surjective m
    obtain ⟨E', a', w, ha', hw⟩ := key l
    refine ⟨E', a', ha', fun l' hl' => ?_⟩
    obtain rfl := e.injective hl'
    exact ⟨w, hw⟩
  choose E' a' ha' hw using hm
  choose w hw using fun l => hw (e l) l rfl
  exact isIso_map_sigmaDesc (sheafPullback t) (fun l : (leastSupported r : Set (J → Λ)) => a l) e
    w hw (hsum K E' a' ha')

end SatakeTheory.Tori

end
