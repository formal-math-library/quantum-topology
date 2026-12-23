import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.ComparedFunctions
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.MarkedEvaluation

/-!
# Functions near finite subsets with marks

For a map `W' ⟶ W`, a symmetric arrow to the functions near tuples of points gives one to the
functions near finite subsets with marks.  At local systems it is invariant, and over distinct
points it is the restriction of the given one.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main definitions and results

* `MainEquivalence.symmetricValues`: the values of a symmetric sheaf at local systems.
* `MainEquivalence.exists_isInvariant_changePull`: the arrow near finite subsets.
* `MainEquivalence.exists_pullArrow_distinctMarked`: its restriction to distinct points.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack SatakeTheory
  SatakeTheory.Tori SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence LanglandsStatement
  LanglandsSpectral FurtherNotions
open SatakeTheory.CoarseFunctor.SubsetFamily (relabelMarked)

noncomputable section

namespace MainEquivalence

section

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k) {ι : Type u}

/-- Permutations of the marks compose. -/
theorem spreads_map_relabelMarked (σ τ : Equiv.Perm ι) :
    (spreads X W).map (relabelMarked σ) ≫ (spreads X W).map (relabelMarked τ) =
      (spreads X W).map (relabelMarked (σ * τ : Equiv.Perm ι)) :=
  ((spreads X W).map_comp _ _).symm

/-- Permutations of the marks keep the finite subset. -/
theorem spreads_map_relabelMarked_toRan (σ : Equiv.Perm ι) :
    (spreads X W).map (relabelMarked σ) ≫ spreadOver.toRan X W _ = spreadOver.toRan X W _ :=
  spreads_map_toRan X W _ rfl

variable (κ : Type u) [Finite κ] [Nonempty κ]

/-- The prestack over the Ran space restricts to those over distinct points. -/
theorem isPullback_distinctSpread_spreadRange :
    IsPullback (distinctSpreadProj X W κ).hom.left
      (distinctSpreadInclusion X W κ ≫ spreadRange X W κ).hom.left (distinctRange X κ).hom.left
      (ranSpreadProj X W).hom.left :=
  (Prestack.subprestack.isPullback_map distinctPoints_closed (spreadProj X W κ)).paste_vert
    (isPullback_spreadRange X W κ).flip

/-- It is a left fibration over the one over the Ran space. -/
theorem leftFibrations_distinctSpread_spreadRange :
    SSet.leftFibrations (distinctSpreadInclusion X W κ ≫ spreadRange X W κ).hom.left :=
  MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
    (isPullback_distinctSpread_spreadRange X W κ) (MorphismProperty.comp_mem
      SSet.leftHornInclusions.{u + 1}.rlp _ _
        (InfinityCat.leftFibrations_fullSubcomplex_ι _ distinctPoints_closed)
          (isDiscreteLeftFibration_tupleRange X κ).leftFibrations)

variable {W} {W' : Prestack k} (f : W' ⟶ W)

/-- The square of a map of targets and the range of distinct points. -/
theorem distinctSpread_ranSpreadMap :
    (distinctSpreadInclusion X W' κ ≫ spreadRange X W' κ) ≫ ranSpreadMap X f =
      distinctSpreadMap X f κ ≫ distinctSpreadInclusion X W κ ≫ spreadRange X W κ := by
  refine (Category.assoc _ _ _).trans ((congrArg (distinctSpreadInclusion X W' κ ≫ ·)
    (spreadRange_ranSpreadMap X f κ)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ spreadRange X W κ)
    (distinctSpreadMap_inclusion X f κ)).symm.trans (Category.assoc _ _ _))

/-- **Over distinct points** maps of targets are base changes of those over the Ran space. -/
theorem isPullback_distinctSpread_ranSpreadMap :
    IsPullback (distinctSpreadMap X f κ).hom.left
      (distinctSpreadInclusion X W' κ ≫ spreadRange X W' κ).hom.left
      (distinctSpreadInclusion X W κ ≫ spreadRange X W κ).hom.left (ranSpreadMap X f).hom.left := by
  have h := isPullback_distinctSpread_spreadRange X W' κ
  have h₁ : (ranSpreadMap X f).hom.left ≫ (ranSpreadProj X W).hom.left =
    (ranSpreadProj X W').hom.left := congrArg Hom.points (ranSpreadMap_proj X f)
  have h₂ : (distinctSpreadMap X f κ).hom.left ≫ (distinctSpreadProj X W κ).hom.left =
    (distinctSpreadProj X W' κ).hom.left := congrArg Hom.points (distinctSpreadMap_proj X f κ)
  rw [← h₁, ← h₂] at h
  exact .of_right h (congrArg Hom.points (distinctSpread_ranSpreadMap X κ f)).symm
    (isPullback_distinctSpread_spreadRange X W κ)

end

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  {W' W : Prestack k} {f : W' ⟶ W} {ι : Type u} {b : qcohHo.obj (op (ranSpread X W))}
  {β : (sheafPullback (ranSpreadMap X f)).obj b ⟶ Tori.unitSheaf (ranSpread X W')}

variable {P' P : Prestack k} {g : P' ⟶ P} {r' : (spreads X W').obj (.markedSubsets X ι) ⟶ P'}
  {r : (spreads X W).obj (.markedSubsets X ι) ⟶ P}
  (sr : r' ≫ g = spreadOverMap X f (.markedSubsets X ι) ≫ r)
  {α : Equiv.Perm ι → (P ⟶ P)} {α' : Equiv.Perm ι → (P' ⟶ P')}
  (hα : ∀ σ τ, α σ ≫ α τ = α (σ * τ))
  (hr : ∀ σ : Equiv.Perm ι, (spreads X W).map (relabelMarked σ) ≫ r = r ≫ α σ)
  (hr' : ∀ σ : Equiv.Perm ι, (spreads X W').map (relabelMarked σ) ≫ r' = r' ≫ α' σ)
  (sg : ∀ σ, α' σ ≫ g = g ≫ α σ)
  (c : ActedObject (fun σ => sheafPullback (α σ)) fun σ τ => sheafPullback_of_comp (hα σ τ))
  {w : (sheafPullback g).obj c.obj ⟶ Tori.unitSheaf P'}
  (hc : ∀ σ, (sheafPullback g).map (c.move σ).hom ≫ pullFunctions (sg σ) w = w)
  {a : prod (localSystems X W) (tuplesDeRham X ι) ⟶ P}
  (ha : ∀ σ : Equiv.Perm ι, prod.map (𝟙 _) (tuplesDiagonal X σ) ≫ a = a ≫ α σ)
  (sq : familyEvaluation X W (.markedSubsets X ι) ≫ r = prod.map (𝟙 _) (markedRan.tuple X ι) ≫ a)

/-- The values of a symmetric sheaf near tuples of points at local systems. -/
def symmetricValues : SymmetricSheaf (localSystems X W) X ι :=
  c.map (sheafPullback a) fun σ => sheafPullback_square (ha σ).symm

include hr hr' hc in
/-- **The arrow to the functions near finite subsets** that an arrow to those near tuples gives. -/
theorem exists_isInvariant_changePull (hp : HasPerfectFibres (ranSpreadMap X f))
    (hβ : ∀ N, Function.Bijective fun x : N ⟶ b => (sheafPullback (ranSpreadMap X f)).map x ≫ β) :
    ∃ ω : (sheafPullback r).obj c.obj ⟶ (sheafPullback (spreadOver.toRan X W _)).obj b,
      (sheafPullback (spreadOverMap X f (.markedSubsets X ι))).map ω ≫
        pullFunctions (spreadOverMap_toRan X f (.markedSubsets X ι)).symm β = pullFunctions sr w ∧
      (symmetricValues X hα c ha).onMarkedArrows.IsInvariant
        (changePull sq (familyEvaluation_marked_toRan X W) ω) := by
  have hl : SSet.leftFibrations (spreadOver.toRan X W
      (familyMap X (SubsetFamily.markedSubsets X ι).subset)).hom.left :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
      (spreadOver.isPullback X W _).flip (isDiscreteLeftFibration_familyMap X _).leftFibrations
  have h := bijective_pullFunctions hp hl (isPullback_spreadOverMap X f (.markedSubsets X ι))
    (spreadOverMap_toRan X f (.markedSubsets X ι)).symm hβ
  obtain ⟨ω, hω⟩ := (h _).2 (pullFunctions sr w)
  refine ⟨ω, hω, ?_⟩
  have h' := isInvariant_of_map_comp_pullFunctions _ sr hα (spreads_map_relabelMarked X W) hr hr' sg
    (fun σ => (spreadsMap X f).naturality (relabelMarked σ)) (spreads_map_relabelMarked_toRan X W)
    (spreads_map_relabelMarked_toRan X W') c hc hω (h _).1
  exact isInvariant_changePull (hα := hα) sq (familyEvaluation_marked_toRan X W)
    (spreads_map_relabelMarked X W)
    hr (spreads_map_relabelMarked_toRan X W) h'
    (fun σ τ => prodMap_of_comp _ (tuplesDiagonal_comp X τ σ).symm) ha
    (fun σ τ => prodMap_of_comp _ (relabelMarks_comp X τ σ))
    (fun σ => (prodMap_of_comp _ (relabelMarks_tuple X σ)).trans (prodMap_of_comp _ rfl).symm)
    (fun σ => map_relabelMarks_familyEvaluation X W σ)
    (fun σ => prodMap_of_comp _ (relabelMarks_subset X σ))

/-- **Near distinct points** the arrow is the restriction of the one near tuples. -/
theorem exists_pullArrow_distinctMarked
    {ω : (sheafPullback r).obj c.obj ⟶ (sheafPullback (spreadOver.toRan X W _)).obj b}
    (hω : (sheafPullback (spreadOverMap X f (.markedSubsets X ι))).map ω ≫
      pullFunctions (spreadOverMap_toRan X f (.markedSubsets X ι)).symm β = pullFunctions sr w)
    {κ : Type u} [Finite κ] [Nonempty κ] (v : ι → κ)
    {e : prod (localSystems X W) (distinctTuples X κ) ⟶ distinctSpread X W κ}
    (he : e ≫ distinctChosen X W v =
      prod.map (𝟙 _) (distinctMarked X κ v) ≫ familyEvaluation X W (.markedSubsets X ι))
    {γ : distinctSpread X W κ ⟶ P} (hγ : distinctChosen X W v ≫ r = γ)
    {γ' : distinctSpread X W' κ ⟶ P'} (hγ' : distinctChosen X W' v ≫ r' = γ')
    (sγ : γ' ≫ g = distinctSpreadMap X f κ ≫ γ) :
    ∃ (y : (sheafPullback γ).obj c.obj ⟶
        (sheafPullback (distinctSpreadInclusion X W κ ≫ spreadRange X W κ)).obj b) (h : _) (h' : _),
      pullArrow (prod.map (𝟙 _) (distinctMarked X κ v))
        (prodMap_of_comp _ (distinctMarked_subset v))
        (changePull sq (familyEvaluation_marked_toRan X W) ω) =
          eqToHom h ≫ (sheafPullback e).map y ≫ eqToHom h' ∧
      (sheafPullback (distinctSpreadMap X f κ)).map y ≫
        pullFunctions (distinctSpread_ranSpreadMap X κ f) β = pullFunctions sγ w := by
  have hs := prodMap_of_comp (localSystems X W) (distinctMarked_subset (X := X) v)
  obtain ⟨h, h', H⟩ := pullArrow_changePull sq (familyEvaluation_marked_toRan X W) ω hγ
    (distinctChosen_toRan X W v) he.symm hs ((congrArg (e ≫ ·)
      (distinctChosen_toRan X W v)).symm.trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ spreadOver.toRan X W _) he).trans ((Category.assoc _ _ _).trans
          ((congrArg (prod.map (𝟙 _) (distinctMarked X κ v) ≫ ·)
            (familyEvaluation_marked_toRan X W)).trans ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ ranEvaluation X W) hs)))))))
  exact ⟨_, h, h', H, map_comp_pullFunctions _ sr (distinctSpreadMap_distinctChosen X v f).symm hω
    (distinctChosen_toRan X W v) (distinctChosen_toRan X W' v) _ hγ hγ' sγ⟩

end MainEquivalence
