import Canon.Lemmas.MainEquivalence.Families.ColourPoints
import Canon.Lemmas.MainEquivalence.Families.KeptPositions
import Canon.Lemmas.MainEquivalence.Families.Proofs.PointActions
import Canon.Lemmas.MainEquivalence.Families.Proofs.ReadFamilies
import Canon.Lemmas.MainEquivalence.Families.Proofs.RestrictedFamilies

/-!
# The colours of a reading

The sheaves on the spaces of chains on the curve over operators of Hecke actions are read at the
points of a prestack.  If all colours of the operators are read and nothing else, this is a reading
of the local sheaves at the local points, also when a group acts.

## Main results

* `SatakeTheory.MainEquivalence.readPositions_eq_restrictBase`: readings of all colours.
* `SatakeTheory.MainEquivalence.moveBase_read_eq_restrictBase`: when a group acts.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators DerivedGeometry LanglandsSpectral SatakeTheory.CoarseFunctor
  AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.HeckeActionOperad
  LanglandsTheory
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo mapHo_comp)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Points

variable {k : Type u} [Field k] [CharZero k] {O D D' : Type (u + 1)} [Category.{0} O]
  [Category.{0} D] [Category.{0} D'] {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k} {𝒳 : SSet.{u + 1}} {q : 𝒳 ⟶ nerve O}
  {j : 𝒳 ⟶ correspondenceFamily ω β (moduleFamilyProj k)}
  (hj : j ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) = q)
  (hq : IsCoCartesianFibration q) {Y : Prestack k} {κ : D ⥤ O} (T : D' ⥤ D)

/-- Readings between the values of a functor. -/
theorem moveBase_readFamily_self
    {a : nerve (Operation (κ ⋙ π)) ⊗ (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ W}
    (hω : a ≫ ω = fst _ _ ≫ nerveMap (Operation.along κ π))
    (hβ : a ≫ β = snd _ _ ≫ Prestack.dgPoints.algebra Y)
    {a' : nerve (Operation ((T ⋙ κ) ⋙ π)) ⊗ (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ W}
    (hω' : a' ≫ ω = fst _ _ ≫ nerveMap (Operation.along (T ⋙ κ) π))
    (hβ' : a' ≫ β = snd _ _ ≫ Prestack.dgPoints.algebra Y)
    (h : nerveMap (Operation.along T (κ ⋙ π)) ▷ _ ≫ a = a') :
    moveBase (κ := κ) (κ' := T ⋙ κ) (indexFunctor q) T rfl ⋙ readFamily hj hω hβ hq =
      readFamily hj hω' hβ' hq := by
  refine (moveBase_readFamily hj hω hβ hq T hω' hβ' (t := 𝟙 Y) (h.trans ?_)).trans
    ((congrArg (_ ⋙ ·) (mapHo_pullValues_of_eq rfl)).trans (Functor.comp_id _))
  rw [Prestack.dgPointsMap_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Readings at some positions between the values of a functor. -/
theorem moveBase_readPositions_self {Φ : D ⥤ FinPtd.{u + 1}}
    (ι : PositionEmbedding Φ (κ ⋙ π) (𝟭 FinPtd.{u + 1}))
    {a : nerve (KeptOperation ι) ⊗ (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ W}
    (hω : a ≫ ω = fst _ _ ≫ nerveMap (KeptOperation.toWhole ι ⋙ Operation.along κ π))
    (hβ : a ≫ β = snd _ _ ≫ Prestack.dgPoints.algebra Y)
    {a' : nerve (KeptOperation (ι.along T)) ⊗ (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ W}
    (hω' : a' ≫ ω = fst _ _ ≫
      nerveMap (KeptOperation.toWhole (ι.along T) ⋙ Operation.along (T ⋙ κ) π))
    (hβ' : a' ≫ β = snd _ _ ≫ Prestack.dgPoints.algebra Y)
    (h : nerveMap (KeptOperation.along ι T) ▷ _ ≫ a = a') :
    moveBase (κ := κ) (κ' := T ⋙ κ) (indexFunctor q) T rfl ⋙ readPositions hj ι hω hβ hq =
      readPositions hj (ι.along T) hω' hβ' hq := by
  refine (moveBase_readPositions hj ι hω hβ hq T hω' hβ' (t := 𝟙 Y) (h.trans ?_)).trans
    ((congrArg (_ ⋙ ·) (mapHo_pullValues_of_eq rfl)).trans (Functor.comp_id _))
  rw [Prestack.dgPointsMap_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

end Points

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {Y : Prestack k}

section Colours

variable {D : Type (u + 1)} [Category.{0} D] {Ψ : D ⥤ HeckeActionOperad.{u + 1}}
  {a : nerve (Operation (Ψ ⋙ toFinPtd)) ⊗ (Prestack.dgPoints Y : SSet.{u + 1}) ⟶
    dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)}
  (hω : a ≫ globalOperations χ hχ = fst _ _ ≫ nerveMap (Operation.along Ψ toFinPtd))
  (hβ : a ≫ pullback.snd _ _ = snd _ _ ≫ Prestack.dgPoints.algebra Y)
  {a' : nerve (Operation ((Ψ ⋙ algebraPart) ⋙ FactorisationOperad.toFinPtd)) ⊗
    (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ dgPointsOver (automorphicPoints.toAlgebras k H X)}
  {hω' : a' ≫ pullback.fst _ _ ≫ automorphicPoints.toOperation k H X =
    fst _ _ ≫ nerveMap (Operation.along (Ψ ⋙ algebraPart) FactorisationOperad.toFinPtd)}
  (hk : IsKeptPoints (κ := algebraEmbedding.{u + 1}) (α := keptColourDgPoints χ hχ) (a := a) hω')
  (hα : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  (hα' : IsCoCartesianFibration (automorphicFamily.proj k H X)) {Φ : D ⥤ FinPtd.{u + 1}}
  (ι : PositionEmbedding Φ (Ψ ⋙ toFinPtd) (𝟭 FinPtd.{u + 1}))
  {a₁ : nerve (KeptOperation ι) ⊗ (Prestack.dgPoints Y : SSet.{u + 1}) ⟶
    dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)}
  (hω₁ : a₁ ≫ globalOperations χ hχ =
    fst _ _ ≫ nerveMap (KeptOperation.toWhole ι ⋙ Operation.along Ψ toFinPtd))
  (hβ₁ : a₁ ≫ pullback.snd _ _ = snd _ _ ≫ Prestack.dgPoints.algebra Y)

include hω in
/-- **Readings of all colours** are readings of the local sheaves at the local points. -/
theorem readPositions_eq_restrictBase (ha : nerveMap (KeptOperation.toWhole ι) ▷ _ ≫ a = a₁)
    (hι : ∀ x, Set.range (ι.toFun x) = Set.range (algebraEmbedding.toFun (Ψ.obj x))) :
    readPositions (j := (globalAutomorphicFamily χ hχ).ι) rfl ι hω₁ hβ₁ hα =
      restrictBase (globalAutomorphicFamily.keepColours_proj χ hχ) Ψ ⋙
        readFamily (j := (automorphicFamily k H X).ι) rfl hω' (hk.base (pullback.lift_snd _ _ _) hβ)
          hα' := by
  subst ha
  have h₁ := (selectedReading_eq_partialReading ι (moduleFamilyProj k) hω hβ).symm.trans
    (selectedReading_of_range (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _) hω hβ
      hω' (hk.base (pullback.lift_snd _ _ _) hβ) ι hι hk)
  have h₂ := restrictBase_baseChangeHo (globalAutomorphicFamily.keepColours_proj χ hχ) Ψ hα hα'
  refine Eq.trans ?_ ((congrArg (· ⋙ mapHo _) h₂.symm).trans (Functor.assoc _ _ _))
  refine Eq.trans ?_ (congrArg (baseChangeHo Ψ hα ⋙ ·) (mapHo_comp _ _))
  refine congrArg (baseChangeHo Ψ hα ⋙ mapHo ·) ?_
  refine (congrArg (_ ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _)))
  exact pullbackLift_comp_lift _ _ _ _ _ _ _ _ (Subcomplex.lift_ι _ _).symm

end Colours

variable {G : Type} [Group G] {S S' : Type (u + 1)} [Category.{0} S] [Category.{0} S']
  {F : S ⥤ HeckeActionOperad.{u + 1}} {h : Deck.Action G F} {s : G → (Y ⟶ Y)}
  {a : nerve (Operation (Deck.functor h ⋙ toFinPtd)) ⊗ (Prestack.dgPoints Y : SSet.{u + 1}) ⟶
    dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)}
  (hω : a ≫ globalOperations χ hχ =
    fst _ _ ≫ nerveMap (Operation.along (Deck.functor h) toFinPtd))
  (hβ : a ≫ pullback.snd _ _ = snd _ _ ≫ Prestack.dgPoints.algebra Y)
  (ha : ∀ σ, nerveMap (Deck.translateOperation h toFinPtd σ) ▷ _ ≫ a =
    _ ◁ Prestack.dgPointsMap (s σ) ≫ a)
  (hπ : ∀ σ e, toFinPtd.map ((h.act σ).app e) = 𝟙 _) (T : S' ⥤ S) {Φ' : S' ⥤ FinPtd.{u + 1}}
  (ι : PositionEmbedding Φ' ((T ⋙ F) ⋙ toFinPtd) (𝟭 FinPtd.{u + 1}))
  {a' : nerve (Operation ((Deck.functor h ⋙ algebraPart) ⋙ FactorisationOperad.toFinPtd)) ⊗
    (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ dgPointsOver (automorphicPoints.toAlgebras k H X)}
  {hω' : a' ≫ pullback.fst _ _ ≫ automorphicPoints.toOperation k H X = fst _ _ ≫
    nerveMap (Operation.along (Deck.functor h ⋙ algebraPart) FactorisationOperad.toFinPtd)}
  (hk : IsKeptPoints (κ := algebraEmbedding.{u + 1}) (α := keptColourDgPoints χ hχ) (a := a) hω')
  (hα : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  (hα' : IsCoCartesianFibration (automorphicFamily.proj k H X))
  {e : S'} (he : Set.range (ι.toFun e) = Set.range (algebraEmbedding.toFun (F.obj (T.obj e))))

include he in
/-- **The colours of a reading with an action** are read at the local points. -/
theorem moveBase_read_eq_restrictBase :
    moveBase (κ' := Prod.sectL (Deck.{u + 1} G) e ⋙ Deck.functor (h.along T))
        (indexFunctor (globalAutomorphicFamily.proj χ hχ)) (Prod.sectL (Deck.{u + 1} G) e) rfl ⋙
      (Deck.PointAction.ofPoints hω hβ ha hπ T ι).read (j := (globalAutomorphicFamily χ hχ).ι)
        rfl hα =
      restrictBase (globalAutomorphicFamily.keepColours_proj χ hχ) _ ⋙
        moveBase (κ := Deck.functor h ⋙ algebraPart) (indexFunctor (automorphicFamily.proj k H X))
          (Prod.sectL (Deck.{u + 1} G) e ⋙ (𝟭 _).prod T) rfl ⋙
        readFamily (j := (automorphicFamily k H X).ι) rfl hω' (hk.base (pullback.lift_snd _ _ _) hβ)
          hα' := by
  let V := Prod.sectL (Deck.{u + 1} G) e
  let U := V ⋙ (𝟭 (Deck.{u + 1} G)).prod T
  let Z := (Prestack.dgPoints Y).toSSet
  let R := Deck.PointAction.ofPoints hω hβ ha hπ T ι
  let J := Deck.actedPositions (h.along T) ι R.act_positions
  let b := nerveMap (KeptOperation.along J V) ▷ Z ≫ R.points
  have hω₂ : b ≫ globalOperations χ hχ = fst _ _ ≫
      nerveMap (KeptOperation.toWhole (J.along V) ⋙ Operation.along _ toFinPtd) := by
    rw [Category.assoc, R.points_operation, whiskerRight_fst_assoc]
    rfl
  have hβ₂ : b ≫ pullback.snd _ _ = snd _ _ ≫ Prestack.dgPoints.algebra Y := by
    rw [Category.assoc, R.points_base, whiskerRight_snd_assoc]
  have hω₁ : (nerveMap (Operation.along U (Deck.functor h ⋙ toFinPtd)) ▷ Z ≫ a) ≫
      globalOperations χ hχ = fst _ _ ≫
        nerveMap (Operation.along (U ⋙ Deck.functor h) toFinPtd) := by
    rw [Category.assoc, hω, whiskerRight_fst_assoc]
    rfl
  have hβ₁ : (nerveMap (Operation.along U (Deck.functor h ⋙ toFinPtd)) ▷ Z ≫ a) ≫
      pullback.snd _ _ = snd _ _ ≫ Prestack.dgPoints.algebra Y := by
    rw [Category.assoc, hβ, whiskerRight_snd_assoc]
  have hb : nerveMap (KeptOperation.toWhole (J.along V)) ▷ Z ≫
      nerveMap (Operation.along U (Deck.functor h ⋙ toFinPtd)) ▷ Z ≫ a = b := by
    have h' : nerveMap (KeptOperation.toWhole (J.along V)) ≫
        nerveMap (Operation.along U (Deck.functor h ⋙ toFinPtd)) =
      nerveMap (KeptOperation.along J V) ≫ nerveMap (KeptOperation.toWhole J ⋙
        Operation.along ((𝟭 (Deck.{u + 1} G)).prod T) (Deck.functor h ⋙ toFinPtd)) := rfl
    exact (comp_whiskerRight_assoc _ _ _ _).symm.trans ((congrArg (· ▷ _ ≫ a) h').trans
      (comp_whiskerRight_assoc _ _ _ _))
  have h₁ := readPositions_eq_restrictBase (Ψ := U ⋙ Deck.functor h) hω₁ hβ₁ (hk.along U) hα hα'
    (J.along V) hω₂ hβ₂ hb fun _ => he
  let b' : nerve (Operation ((U ⋙ Deck.functor h ⋙ algebraPart) ⋙
      FactorisationOperad.toFinPtd)) ⊗ Z ⟶ dgPointsOver (automorphicPoints.toAlgebras k H X) :=
    nerveMap (Operation.along U ((Deck.functor h ⋙ algebraPart) ⋙
      FactorisationOperad.toFinPtd)) ▷ Z ≫ a'
  have hω₁' : b' ≫ pullback.fst _ _ ≫ automorphicPoints.toOperation k H X = fst _ _ ≫
      nerveMap (Operation.along (U ⋙ Deck.functor h ⋙ algebraPart)
        FactorisationOperad.toFinPtd) := by
    rw [Category.assoc, hω', whiskerRight_fst_assoc]
    rfl
  have hβ' := hk.base (pullback.lift_snd _ _ _) hβ
  have hβ₁' : b' ≫ pullback.snd _ _ = snd _ _ ≫ Prestack.dgPoints.algebra Y := by
    rw [Category.assoc, hβ', whiskerRight_snd_assoc]
    rfl
  have hR := moveBase_readFamily_self (κ := Deck.functor h ⋙ algebraPart)
    (j := (automorphicFamily k H X).ι) rfl hα' U hω' hβ' hω₁' hβ₁' rfl
  have hL := moveBase_readPositions_self (j := (globalAutomorphicFamily χ hχ).ι) rfl hα V J
    R.points_operation R.points_base hω₂ hβ₂ rfl
  exact hL.trans (h₁.trans (congrArg (restrictBase _ _ ⋙ ·) hR.symm))

end SatakeTheory.MainEquivalence

end
