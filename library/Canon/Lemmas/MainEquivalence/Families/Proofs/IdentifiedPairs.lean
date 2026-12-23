import Canon.Lemmas.MainEquivalence.Families.Proofs.IdentifiedChains

/-!
# The chains at points that permutations fix

Pairs of bundles over the cover at which permutations of the ordered zeros do nothing have equal
zeros at the labels that these permutations identify.  So a colour acts at the identified labels.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_identifiedChains`: the chains over the identified labels.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence LanglandsSpectral InfinityCat
open LanglandsStatement.HeckeActionOperad
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd)
open SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre LanglandsTheory.Hecke

namespace SatakeTheory.MainEquivalence

section Operations

variable {n r : ℕ} {l : Fin (n + 1) → Fin (r + 1)} (hl : Function.Surjective l)

variable (l) in
/-- The labels of a colour as identified labels. -/
@[reducible] def identifiedLabels : ULift.{u} (Fin (n + 1)) → Fin (r + 1) :=
  fun i => l i.down

theorem isStep_identifiedOperation :
    IsStep (ρ := identifiedOperation.{u} hl) (identifiedLabels l) where
  exists_actingInputs := by
    refine ⟨(0 : Fin 1), Set.ext fun a => ⟨fun _ => Subsingleton.elim (α := Fin 1) a 0, ?_⟩,
      fun j => ⟨?_, ?_⟩⟩
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨l, hl, i, rfl⟩
      obtain rfl := Option.some_injective _ hl
      exact ⟨ULift.up i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨l, rfl, i.down, rfl⟩

include hl in
theorem isStep_identifiedAction :
    IsStep (ρ := mapOperation (colourAction.{u + 1} r id)) (identifiedLabels l) where
  exists_actingInputs := by
    have h : Set.range (identifiedLabels.{u} l) = Set.range (actionLabels.{u} (n := r) id) :=
      (hl.comp ULift.down_surjective).range_eq.trans ULift.down_surjective.range_eq.symm
    rw [h]
    exact (isStep_colourAction id).exists_actingInputs

theorem keepsStep_toGiven : KeepsStep (identifiedLabels l) (actionLabels id) (toGiven.{u} hl) :=
  .of_range (fun _ => rfl) (fun b => Fin.elim0 b) rfl

theorem keepsStep_toIdentified :
    KeepsStep (identifiedLabels l) (identifiedLabels l) (toIdentified.{u} hl) :=
  .of_range (fun _ => rfl) (fun b => Fin.elim0 b) rfl

variable {G : Subgroup (Equiv.Perm (Fin (n + 1)))} (hG : ∀ σ ∈ G, ∀ i, l (σ i) = l i) (σ : G)

/-- The map of the operation of a permutation of labels that are identified. -/
@[reducible] def identifiedStep : identifiedOperation.{u} hl ⟶ identifiedOperation hl :=
  moduleMove (identifyAction hl hG) Stages.isInitial Stages.isTerminal
    (positionMap_identifyAction hl hG) σ

theorem keepsStep_identifiedStep :
    KeepsStep (identifiedLabels l) (identifiedLabels l) (identifiedStep.{u} hl hG σ) :=
  .of_range (fun _ => rfl) (fun b => Fin.elim0 b) rfl

theorem identifiedStep_comp_toGiven :
    identifiedStep.{u} hl hG σ ≫ toGiven hl = toGiven hl ≫ permuteStep σ.1 := by
  refine Operation.Hom.ext ((Category.comp_id (permuteBeside σ.1⁻¹)).trans
    (Category.id_comp (permuteBeside σ.1⁻¹)).symm)
    (LanglandsTheory.hom_moduleObject_ext rfl (fun a => Fin.elim0 a) (funext fun i => ?_)
      fun a => Fin.elim0 a)
  exact (hG σ σ.2 i).symm

theorem identifiedStep_comp_toIdentified :
    identifiedStep.{u} hl hG σ ≫ toIdentified hl = toIdentified hl :=
  Operation.Hom.ext (permuteBeside_comp_identifyBeside hl (hG _ (G.inv_mem σ.2)))
    (Category.id_comp (𝟙 (moduleObject.{u + 1} (r + 1))))

end Operations

variable {n r : ℕ} {l : Fin (n + 1) → Fin (r + 1)} (hl : Function.Surjective l)
  {G : Subgroup (Equiv.Perm (Fin (n + 1)))} (hG : ∀ σ ∈ G, ∀ i, l (σ i) = l i)
  {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  {S R : CommAlgCat.{u} k} {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X}
  {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
  {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  (hq : IsPullback q p' p ((algSpec (.of k)).map (affineMap φ).op))
  {z : Fin (n + 1) → ((algSpec (.of k)).obj (op R) ⟶ X)}
  (d : graphsComplement (fun i : ULift.{u} (Fin (n + 1)) => z i.down) ⟶ U')
  (hd : d ≫ lift (q ≫ v) p' = graphsComplementι _)
  {b : Equiv.Perm (Fin (n + 1)) →
    ((affineBase R).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory)}
  (hb : ∀ σ τ, (b σ).comp (b τ) = b (σ * τ)) (hφ : ∀ σ, (b σ).comp φ = φ)
  (hz : ∀ σ j, (algSpec (.of k)).map (affineMap (b σ)).op ≫ z j = z (σ j))
  {D : ClassicalPrestack k}
  (x : D.toBasedCategory ⥤ᵇ (fiberProduct φ (pairsToBase (p := p) (v := v) L)).toBasedCategory)

section Points

variable {x} (hl' : ∀ i j, l i = l j → ∃ σ ∈ G, σ i = j)
  (hx : ∀ σ ∈ G, x.comp (moveFirst (pairsToBase L) (hφ σ)) = x)

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
include hz hx hl' in
/-- Points at labels that are identified are equal where the permutations do nothing. -/
theorem coverLabels_point_eq (a : D.obj) {i j : Fin (n + 1)} (h : l i = l j) :
    (coverLabels L hq d hd).point (x.obj a) i = (coverLabels L hq d hd).point (x.obj a) j := by
  obtain ⟨σ, hσ, rfl⟩ := hl' i j h
  have e : (moveFirst (pairsToBase L) (hφ σ)).obj (x.obj a) = x.obj a :=
    CategoryTheory.Functor.congr_obj (congrArg BasedFunctor.toFunctor (hx σ hσ)) a
  have key (y) (e : y = x.obj a) (c : (fiberProductSnd φ (pairsToBase L)).obj (x.obj a) =
      (fiberProductSnd φ (pairsToBase L)).obj y)
      (h : (coverLabels L hq d hd).point y i = testHom (BunPoint.Hom.map
        (eqToHom c).fst.point.fst) ≫ (coverLabels L hq d hd).point (x.obj a) (σ i)) :
      (coverLabels L hq d hd).point (x.obj a) i =
        (coverLabels L hq d hd).point (x.obj a) (σ i) := by
    subst e
    refine h.trans ?_
    change testHom (𝟙 _) ≫ _ = _
    simp [testHom]
  exact key _ e _ ((coverMove L hq d hd hφ hz σ).point_eq (x.obj a) i)

include hl hz hx hl' in
/-- The points at identified labels. -/
def identifiedPoints {A : HeckeActionOperad.{u + 1}} (f : A ⟶ moduleObject (r + 1)) :
    PairLabels (ρ := mapOperation f) (x.comp (fiberProductSnd φ (pairsToBase L)))
      (identifiedLabels l) where
  point a j := (coverLabels L hq d hd).point (x.obj a) (Function.surjInv hl j)
  point_map m _ := (coverLabels L hq d hd).point_map (x.map m) _
  off a := by
    have e : (fun i : ULift.{u} (Fin (n + 1)) =>
        (coverLabels L hq d hd).point (x.obj a) (Function.surjInv hl (l i.down))) =
          fun i => (coverLabels L hq d hd).point (x.obj a) (actionLabels id i) :=
      funext fun i => coverLabels_point_eq hq d hd hφ hz hl' hx a (Function.surjInv_eq hl _)
    exact e ▸ (coverLabels L hq d hd).off (x.obj a)

variable {A B : HeckeActionOperad.{u + 1}} {f : A ⟶ moduleObject (r + 1)}

/-- They do not see the operation. -/
def identifiedMove {g : B ⟶ moduleObject (r + 1)} {w : mapOperation f ⟶ mapOperation g}
    (hw : ∀ j, ModuleOperation.labelMap w j = j) :
    (identifiedPoints hl hq d hd hφ hz hl' hx f).Move
      (identifiedPoints hl hq d hd hφ hz hl' hx g) w :=
  .ofPoints fun a j => congrArg (fun i => (coverLabels L hq d hd).point (x.obj a)
    (Function.surjInv hl i)) (hw j).symm

/-- They are the points at the given labels. -/
def givenMove {w : mapOperation f ⟶ mapOperation (colourAction n id)}
    (hw : ∀ j, ModuleOperation.labelMap w j = l j) :
    (identifiedPoints hl hq d hd hφ hz hl' hx f).Move (coverLabels L hq d hd) w :=
  .ofComp fun a j => coverLabels_point_eq hq d hd hφ hz hl' hx a
    ((hw j).symm.trans (Function.surjInv_eq hl _).symm)

end Points

variable [Mono (lift v p)]

/-- **The chains at points that permutations fix**: a colour acts at the identified labels. -/
theorem nonempty_identifiedChains (hl' : ∀ i j, l i = l j → ∃ σ ∈ G, σ i = j)
    (hx : ∀ σ ∈ G, x.comp (moveFirst (pairsToBase L) (hφ σ)) = x) :
    Nonempty (IdentifiedChains hl hG χ hχ hq d hd hb hφ hz x) := by
  have h₁ := isStep_identifiedOperation.{u} hl
  have h₂ := isStep_identifiedAction.{u} hl
  let m (σ : G) := identifiedMove (f := (identifiedOperation.{u} hl).hom)
    (g := (identifiedOperation.{u} hl).hom) (w := identifiedStep hl hG σ) hl hq d hd hφ hz hl' hx
      fun _ => rfl
  let mG := givenMove (w := toGiven hl) hl hq d hd hφ hz hl' hx fun _ => rfl
  let mR := identifiedMove (w := toIdentified hl) hl hq d hd hφ hz hl' hx fun _ => rfl
  refine ⟨{
    acted := actedPairs χ hχ (identifyAction hl hG) Stages.isInitial Stages.isTerminal
      (positionMap_identifyAction hl hG) h₁ (keepsStep_identifiedStep hl hG) m fun _ _ => rfl
    point_eq σ := rfl
    given := mG.chainHom χ hχ h₁ (isStep_colourAction id) (keepsStep_toGiven hl)
    isHomLift_given a := mG.isHomLift_chainHom χ hχ h₁ (isStep_colourAction id)
      (keepsStep_toGiven hl) a
    move_given σ a := ?_
    chain := pairChains χ hχ _ h₂
    chain_comp := pairChains_comp χ hχ _ h₂
    identified := mR.chainHom χ hχ h₁ h₂ (keepsStep_toIdentified hl)
    isHomLift_identified a := mR.isHomLift_chainHom χ hχ h₁ h₂ (keepsStep_toIdentified hl) a
    move_identified σ a := ?_ }⟩
  · have e : (moveFirst (pairsToBase L) (hφ σ)).obj (x.obj a) = x.obj a :=
      CategoryTheory.Functor.congr_obj (congrArg BasedFunctor.toFunctor (hx σ σ.2)) a
    let m' := givenMove (w := identifiedStep hl hG σ ≫ toGiven hl) hl hq d hd hφ hz hl' hx
      fun _ => rfl
    have hk := (keepsStep_identifiedStep.{u} hl hG σ).comp (keepsStep_toGiven hl)
    have h₃ := (m σ).chainHom_comp χ hχ h₁ h₁ (keepsStep_identifiedStep hl hG σ)
      (isStep_colourAction id) rfl mG m' (keepsStep_toGiven hl) hk a rfl
    have h₄ := mG.chainHom_comp χ hχ h₁ (isStep_colourAction id) (keepsStep_toGiven hl)
      (isStep_colourAction id) (identifiedStep_comp_toGiven hl hG σ).symm
      (coverMove L hq d hd hφ hz σ) m' (keepsStep_permuteStep.{u} σ.1) hk a e
    exact ⟨congrArg (coverChains χ hχ hq d hd hb hφ hz).chain.obj e, (congrArg (_ ≫ ·)
      ((Category.id_comp _).trans (Category.comp_id _).symm)).trans (h₃.symm.trans h₄)⟩
  · exact (congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
      ((m σ).chainHom_comp χ hχ h₁ h₁ (keepsStep_identifiedStep hl hG σ) h₂
        (identifiedStep_comp_toIdentified hl hG σ) mR mR (keepsStep_toIdentified hl)
          (keepsStep_toIdentified hl) a rfl).symm

end SatakeTheory.MainEquivalence

end
