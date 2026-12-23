import Canon.Lemmas.HigherCat.Suspension
import Canon.Lemmas.InfinityCat.CartesianEquivalenceOver
import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.InfinityCat.Segal.UnderlyingCriterion
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.ConstantTuples
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.FamilyReading
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.TupleColours

/-!
# Families on correspondences with one space for all operations

Let `π : O ⥤ Fin_*` be a category of operators.  When the space over every operation of `π` is the
same space `Z`, an operation enters the family on correspondences only through its map of positions.
So the family is the symmetric monoidal infinity-category of coCartesian sections over `Z`, pulled
back along `π`.

See more: Lurie, *Higher algebra*, Example 4.2.1.16 and Remark 4.8.2.22.

## Main definitions and results

* `MainEquivalence.toConstantFamily`: tuples of sections over the operators, at their positions.
* `MainEquivalence.isPullback_toConstantFamily`: they are the tuples at the positions.
* `MainEquivalence.exists_isEquivalenceOver_sections`: the equivalence with the pullback.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsSpectral SatakeTheory.CoarseFunctor

noncomputable section

namespace MainEquivalence

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ}

/-- The parts of a chain of operators as parts of its chain of positions. -/
def onPositions (σ : ComposableArrows O n) :
    SubOperation π σ ⥤ SubOperation (𝟭 FinPtd.{w}) (σ ⋙ π) where
  obj x := ⟨x.first, x.level, x.last, x.first_le, x.le_last, x.root⟩
  map f := ⟨f.first_le, f.level_le, f.last_le, f.map_root⟩
  map_id _ := Subsingleton.elim (α := SubOperation.Hom _ _) _ _
  map_comp _ _ := Subsingleton.elim (α := SubOperation.Hom _ _) _ _

/-- Points over the parts of equal chains, with their levels. -/
theorem eqToHom_partPoints {W : SSet.{w}} (ω : W ⟶ nerve (Operation π))
    {σ τ : ComposableArrows O n} (h : σ = τ) :
    eqToHom (congrArg (partPoints ω) h) ≫ pullback.snd _ _ = pullback.snd _ _ ∧
      eqToHom (congrArg (partPoints ω) h) ≫ pullback.fst _ _ ≫ SubOperation.levelMap τ =
        pullback.fst _ _ ≫ SubOperation.levelMap σ := by
  subst h
  exact ⟨Category.id_comp _, Category.id_comp _⟩

section Points

variable {W Z : SSet.{w}} (ω : W ⟶ nerve (Operation π)) (ζ : W ⟶ Z) [IsIso (lift ω ζ)]

/-- An operation and a point of `Z` as a point over the operation. -/
def fromPositions :
    pullback (nerveMap (KeptOperation.toKept (allPositions π))) (constantOperations Z) ⟶ W :=
  lift (pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole (allPositions π)))
    (pullback.snd _ _ ≫ snd _ _) ≫ inv (lift ω ζ)

theorem fromPositions_operations : fromPositions ω ζ ≫ ω =
    pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole (allPositions π)) := by
  have : inv (lift ω ζ) ≫ ω = fst _ _ := by
    rw [IsIso.inv_comp_eq, lift_fst]
  rw [fromPositions, Category.assoc, this, lift_fst]

theorem fromPositions_points : fromPositions ω ζ ≫ ζ = pullback.snd _ _ ≫ snd _ _ := by
  have : inv (lift ω ζ) ≫ ζ = snd _ _ := by
    rw [IsIso.inv_comp_eq, lift_snd]
  rw [fromPositions, Category.assoc, this, lift_snd]

/-- The points over the parts of a chain of operators have the points of `Z` of those over the parts
of its chain of positions. -/
theorem keep_allPositions_points (σ : ComposableArrows O n) :
    partPoints.keep (ω' := constantOperations Z) (allPositions π) (fromPositions ω ζ)
        (fromPositions_operations ω ζ) σ ≫ pullback.snd _ _ ≫ ζ = pullback.snd _ _ ≫ snd _ _ := by
  rw [← Category.assoc, partPoints.keep_snd, Category.assoc, fromPositions_points,
    partPoints.toKept, pullback.lift_snd_assoc]

/-- The points over the parts of a chain of operators are those over the parts of its chain of
positions. -/
theorem isIso_keep_allPositions (σ : ComposableArrows O n) :
    IsIso (partPoints.keep (ω' := constantOperations Z) (allPositions π) (fromPositions ω ζ)
      (fromPositions_operations ω ζ) σ) := by
  let N := nerveMap (SubOperation.toOperation (π := 𝟭 FinPtd.{w}) (σ ⋙ π))
  have hN : pullback.fst N (constantOperations Z) ≫ N =
    pullback.snd N (constantOperations Z) ≫ constantOperations Z := pullback.condition
  let M := nerveMap (SubOperation.toOperation (π := π) σ)
  have hM : pullback.fst M ω ≫ M = pullback.snd M ω ≫ ω := pullback.condition
  let κ := partPoints.keep (ω' := constantOperations Z) (allPositions π) (fromPositions ω ζ)
    (fromPositions_operations ω ζ) σ
  have hκ : κ ≫ pullback.fst M ω =
      pullback.fst _ _ ≫ nerveMap (SubOperation.keep (allPositions π) σ) :=
    partPoints.keep_fst _ _ _ _
  have hκ' : κ ≫ pullback.snd M ω ≫ ζ = pullback.snd N _ ≫ snd _ _ :=
    keep_allPositions_points ω ζ σ
  let l : partPoints ω σ ⟶ nerve (SubOperation (𝟭 FinPtd.{w}) (σ ⋙ π)) :=
    pullback.fst _ _ ≫ nerveMap (onPositions σ)
  let m : partPoints ω σ ⟶ partPoints (constantOperations Z) (σ ⋙ π) :=
    pullback.lift l (lift (l ≫ N) (pullback.snd _ _ ≫ ζ)) (lift_fst _ _).symm
  have hm : m ≫ pullback.fst N _ = l := pullback.lift_fst _ _ _
  have hm' : m ≫ pullback.snd N _ ≫ snd _ _ = pullback.snd M ω ≫ ζ :=
    (pullback.lift_snd_assoc _ _ _ _).trans (lift_snd _ _)
  have h₁ : (κ ≫ m) ≫ pullback.fst N _ = pullback.fst N _ := by
    rw [Category.assoc, hm]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hκ)).trans (Category.assoc _ _ _)
  have h₂ : (m ≫ κ) ≫ pullback.fst M ω = pullback.fst M ω := by
    rw [Category.assoc, hκ, ← Category.assoc, hm]
    exact Category.assoc _ _ _
  refine ⟨m, pullback.hom_ext (h₁.trans (Category.id_comp _).symm)
    (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_), pullback.hom_ext
      (h₂.trans (Category.id_comp _).symm) ((cancel_mono (lift ω ζ)).1 ?_)⟩
  · rw [Category.id_comp, Category.assoc, ← hN, ← Category.assoc, h₁]
  · rw [Category.id_comp, Category.assoc, Category.assoc, hm', hκ']
  · rw [comp_lift, comp_lift, Category.id_comp]
    refine congrArg₂ lift ?_ ?_
    · rw [Category.assoc, ← hM, ← Category.assoc, h₂]
    · rw [Category.assoc, Category.assoc, hκ', hm']

end Points

variable {B E W Z : SSet.{w}} {b : Z ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {ω : W ⟶ nerve (Operation π)}
  {β : W ⟶ B} {ζ : W ⟶ Z} [IsIso (lift ω ζ)] (h : ζ ≫ b = β)

variable (p) in
/-- Tuples of sections over the operators, as tuples of sections at their positions. -/
def toConstantFamily : correspondenceFamily ω β p ⟶ constantFamily b p :=
  correspondenceFamily.keep (allPositions π) p (fromPositions ω ζ) (fromPositions_operations ω ζ)
    (by rw [← h, ← Category.assoc, fromPositions_points, Category.assoc])

/-- **Tuples of sections over the operators are those at their positions.** -/
theorem isPullback_toConstantFamily : IsPullback (toConstantFamily p h)
    (correspondenceFamily.proj ω β p) (constantFamily.proj b p) (nerveMap π) := by
  have hβ : fromPositions ω ζ ≫ β = pullback.snd _ _ ≫ snd _ _ ≫ b := by
    rw [← h, ← Category.assoc, fromPositions_points, Category.assoc]
  refine HigherCat.isPullback_of_forall_app (correspondenceFamily.keep_proj _ _ _ _ _)
    (fun j ⟨σ, s, hs⟩ ⟨σ', t, ht⟩ h h' => ?_) fun j ⟨τ, t, ht⟩ σ h => ?_
  · obtain rfl : σ = σ' := h'
    have := isIso_keep_allPositions ω ζ σ
    have e := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)
    exact congrArg (Sigma.mk σ) (Subtype.ext ((cancel_epi _).1 e))
  · obtain rfl : τ = σ ⋙ π := h
    have := isIso_keep_allPositions ω ζ σ
    let κ := partPoints.keep (ω' := constantOperations Z) (allPositions π) (fromPositions ω ζ)
      (fromPositions_operations ω ζ) σ
    refine ⟨⟨σ, inv κ ≫ t, ?_, fun e he => ?_⟩, ?_, rfl⟩
    · rw [Category.assoc, ht.1, IsIso.inv_comp_eq]
      exact (partPoints.keep_base _ _ _ hβ σ).symm
    · have h := ConcreteCategory.congr_hom (NatTrans.congr_app
        ((IsIso.inv_hom_id_assoc κ (pullback.fst _ _)).symm.trans (congrArg (inv κ ≫ ·)
          (partPoints.keep_fst (allPositions π) _ (fromPositions_operations ω ζ) σ))) (op ⦋1⦌)) e
      exact ht.2 _ ((congrArg SubOperation.IsLevelEdge h).mp he)
    · exact CorrespondenceSimplex.mk_congr (IsIso.hom_inv_id_assoc _ _) _ _

/-- **A section over a colour is itself at its position.** -/
theorem ofSections_toConstantFamily {X : O} {r : Fin (π.obj X).card} (hr : ∀ s, s = r)
    {j : pullback (SSet.const (nerveEquiv.symm (Operation.identity X r)) :
      Δ[0] ⟶ nerve (Operation π)) ω ⟶ Z} (hj : j ≫ b = pullback.snd _ _ ≫ β)
    (hζ : j = pullback.snd _ _ ≫ ζ) :
    correspondenceFamily.ofSections hr ω β p b j hj ≫ toConstantFamily p h =
      constantFamily.ofSections b p := by
  have hX : π.obj X = FinPtd.of 1 := by
    have : Unique (Fin (π.obj X).card) := ⟨⟨r⟩, hr⟩
    exact ULift.ext _ _ ((Fintype.card_fin _).symm.trans Fintype.card_unique)
  ext d x
  have hσ : constChain X d.unop.len ⋙ π = constChain (FinPtd.of 1) d.unop.len :=
    congrArg (fun τ : ComposableArrows FinPtd.{w} 0 =>
      τ.whiskerLeft (d.unop.const ⦋0⦌ 0).toOrderHom.monotone.functor)
      (ComposableArrows.ext₀ hX : ComposableArrows.mk₀ X ⋙ π = ComposableArrows.mk₀ (FinPtd.of 1))
  refine CorrespondenceSimplex.ext _ _ _ hσ ?_
  obtain ⟨h₁, h₂⟩ := eqToHom_partPoints (constantOperations Z) hσ
  refine Eq.trans (b := (_ ≫ partPoints.toSpace _ _ _ _) ≫ _) ?_ (Category.assoc _ _ _)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine (comp_lift _ _ _).trans (Eq.trans (congrArg₂ lift ?_ ?_) (comp_lift _ _ _).symm)
  · subst hζ
    refine ((congrArg (_ ≫ ·) (pullback.lift_snd_assoc _ _ _ _)).trans
      (keep_allPositions_points ω ζ _)).trans
        (Eq.trans ?_ (congrArg (_ ≫ ·) (pullback.lift_snd_assoc _ _ _ _)).symm)
    exact (congrArg (· ≫ snd _ _) h₁).symm.trans (Category.assoc _ _ _)
  · refine Eq.trans ?_ h₂.symm
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ SubOperation.levelMap _)
      (partPoints.keep_fst _ _ _ _)).trans (Category.assoc _ _ _))

variable [Quasicategory B]

/-- **Tuples of sections over one space are its sections with their tensor product**, and a section
is itself as a tuple. -/
theorem exists_isEquivalenceOver_constantFamily (hb : leftFibrations b)
    (hp : IsCoCartesianFibration p) (hpart : HasPartitionExtensions p)
    (hs : IsSymmetricMonoidal (coCartesianSectionsProj p (b ▷ NFin.{w}))) :
    ∃ e : sectionsOn p b ⟶ constantFamily b p,
      IsEquivalenceOver (coCartesianSectionsProj p (b ▷ NFin.{w})) (constantFamily.proj b p) e ∧
      (underlying (coCartesianSectionsProj p (b ▷ NFin.{w}))).ι ≫ e =
        constantFamily.ofSections b p := by
  obtain ⟨e, he, hc, -, h⟩ := exists_constantTuples hp hpart
  have : Quasicategory NFin.{w} := inferInstanceAs (Quasicategory (nerve FinPtd.{w}))
  have hq := isSymmetricMonoidal_constantFamily hb hp hpart
  exact ⟨e b, (IsSymMonFunctor.isEquivalence_of_underlying ⟨he b, hc b hb⟩ hs hq
    (isEquivalence_underlyingMap_of_ofSections hb hp hpart (he b) (h b))).isEquivalenceOver
    hs.isCoCartesianFibration hq.isCoCartesianFibration (he b), h b⟩

include h in
/-- **The family is the symmetric monoidal infinity-category of sections over the operators**: its
pullback along their functor to pointed finite sets is equivalent to the family over them, and a
section over a colour stays itself. -/
theorem exists_isEquivalenceOver_sections (hb : leftFibrations b)
    (hp : IsCoCartesianFibration p) (hpart : HasPartitionExtensions p)
    (hs : IsSymmetricMonoidal (coCartesianSectionsProj p (b ▷ NFin.{w}))) :
    ∃ e : pullback (coCartesianSectionsProj p (b ▷ NFin.{w})) (nerveMap π) ⟶
        correspondenceFamily ω β p,
      IsEquivalenceOver (pullback.snd _ _) (correspondenceFamily.proj ω β p) e ∧
      ∀ {X : O} {r : Fin (π.obj X).card} (hr : ∀ s, s = r)
        {j : pullback (SSet.const (nerveEquiv.symm (Operation.identity X r)) :
          Δ[0] ⟶ nerve (Operation π)) ω ⟶ Z} (hj : j ≫ b = pullback.snd _ _ ≫ β),
        j = pullback.snd _ _ ≫ ζ → ∀ s, s ≫ pullback.fst _ _ = Subcomplex.ι _ →
          s ≫ pullback.snd _ _ = SSet.const (nerveEquiv.symm X) →
            s ≫ e = correspondenceFamily.sectionsToFibre hr ω β p b j hj ≫ (fibre _ _).ι := by
  obtain ⟨e, he, hone⟩ := exists_isEquivalenceOver_constantFamily hb hp hpart hs
  have sq := isPullback_toConstantFamily (p := p) (ω := ω) h
  obtain ⟨e', hee, he'⟩ := he.exists_baseChange hs.isCoCartesianFibration
    (isSymmetricMonoidal_constantFamily hb hp hpart).isCoCartesianFibration
    (IsPullback.of_hasPullback _ _) sq
  refine ⟨e', he', fun {X r} hr {j} hj hζ s h₁ h₂ => sq.hom_ext ?_ ?_⟩
  · rw [Category.assoc, hee, ← Category.assoc, h₁, hone]
    exact (ofSections_toConstantFamily h hr hj hζ).symm.trans
      (congrArg (· ≫ toConstantFamily p h) (Subcomplex.lift_ι _ _).symm)
  · rw [Category.assoc, he'.1, h₂, Category.assoc]
    exact ((congrArg (_ ≫ ·) (fibre_ι_comp _ _)).trans (SSet.comp_const _ _)).symm

end MainEquivalence

end
