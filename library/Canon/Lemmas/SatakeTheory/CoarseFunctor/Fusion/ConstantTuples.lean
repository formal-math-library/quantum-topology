import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.LanglandsSpectral.HK.Family.SectionsPullback
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.ConstantMonoidal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.KeptPositions
import Canon.Lemmas.SatakeTheory.Existence.Representations.EvaluatedEdges

/-!
# Tuples of sections as values at the points of their space

The sections over a space `Z` with their tensor product map to the family of tuples of sections
over `Z`: over a chain of maps of pointed sets, the value at a point of `Z` is that of the tuple at
its level, restricted to the positions under the output.  This is natural in `Z`, keeps universal
edges, and is the identity on single sections.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.sectionTuples`: the map, for a choice of the restriction.
* `SatakeTheory.CoarseFunctor.exists_constantTuples`: the maps for all spaces, strictly natural.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsSpectral LanglandsTheory.FamilyTransform

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {B E Z Z' : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}} {b : Z ⟶ B} {b' : Z' ⟶ B} {n : ℕ}

/-- The values of pulled-back sections. -/
theorem lift_sectionsPullback_familiesMap (g : Z' ⟶ Z) (h : g ≫ b = b') {T : SSet.{w}} (u : T ⟶ Z')
    (v : T ⟶ sectionsOn p b) :
    lift u (v ≫ sectionsPullback p g h) ≫ familiesMap p (b' ▷ NFin.{w}) =
      lift (u ≫ g) v ≫ familiesMap p (b ▷ NFin.{w}) := by
  rw [← lift_whiskerLeft_assoc, ← uncurry_eq_familiesMap, reassoc_of% (sectionsPullback_ι p g h),
    whiskerRight_fst, ← Category.assoc (Subcomplex.ι _), ← lift_whiskerRight_assoc]
  exact congrArg (lift u v ≫ ·) (MonoidalClosed.uncurry_pre_app _ _ _)

/-- The parts of a constant chain in one position. -/
theorem partToPositions_constChain (n : ℕ) :
    partToPositions (π := 𝟭 FinPtd.{w}) (constChain (FinPtd.of.{w} 1) n) =
      (Functor.const _).obj onePositionPart := by
  have hx : ∀ x : SubOperation (𝟭 FinPtd.{w}) (constChain (FinPtd.of.{w} 1) n),
      (partToPositions (constChain (FinPtd.of.{w} 1) n)).obj x = onePositionPart := fun x =>
    congrArg (fun s : Fin 1 => (⟨FinPtd.of 1, FinPtd.of 1, FinPtd.of 1, 𝟙 _, 𝟙 _, s⟩ :
      PositionPart.{w})) (Subsingleton.elim (α := Fin 1) x.root 0)
  refine CategoryTheory.Functor.hext hx fun x y f => ?_
  have key : ∀ {A A' : PositionPart.{w}} (_ : A = onePositionPart)
      (_ : A' = onePositionPart) (g : A ⟶ A'), HEq g.pre (𝟙 (FinPtd.of.{w} 1)) →
      HEq g.middle (𝟙 (FinPtd.of.{w} 1)) → HEq g.post (𝟙 (FinPtd.of.{w} 1)) →
        HEq g (𝟙 onePositionPart.{w}) := by
    rintro _ _ rfl rfl g h h' h''
    exact heq_of_eq (UniversalPart.Hom.ext (eq_of_heq h) (eq_of_heq h') (eq_of_heq h''))
  exact key (hx x) (hx y) _ HEq.rfl HEq.rfl HEq.rfl

variable (p b) in
/-- Sections with tuples in between operations, at the points of their space. -/
def atPoints : Z ⊗ middleObjects (coCartesianSectionsProj p (b ▷ NFin.{w})) ⟶
    middleObjects (p ≫ snd _ _) :=
  pullback.lift (snd _ _ ≫ pullback.fst _ _) (Z ◁ pullback.snd _ _ ≫ familiesMap p (b ▷ NFin.{w}))
    (by
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc (familiesMap p _),
        familiesMap_comp, Category.assoc, whiskerRight_snd, whiskerLeft_snd, whiskerLeft_snd_assoc])

/-- The objects of such sections are their values. -/
theorem atPoints_snd : atPoints p b ≫ pullback.snd _ _ =
    Z ◁ pullback.snd _ _ ≫ familiesMap p (b ▷ NFin.{w}) :=
  pullback.lift_snd _ _ _

/-- The operations of such sections. -/
theorem atPoints_fst : atPoints p b ≫ pullback.fst _ _ = snd _ _ ≫ pullback.fst _ _ :=
  pullback.lift_fst _ _ _

/-- The objects of such sections are coCartesian where the values are. -/
theorem isCoCartesianEdge_atPoints
    (x : (Z ⊗ middleObjects (coCartesianSectionsProj p (b ▷ NFin.{w})) : SSet.{w}) _⦋1⦌)
    (h : IsCoCartesianEdge p ((familiesMap p (b ▷ NFin.{w})).app (op ⦋1⦌) (x.1,
      (pullback.snd middleNerve.{w} (coCartesianSectionsProj p (b ▷ NFin.{w}))).app _ x.2))) :
    IsCoCartesianEdge p ((pullback.snd middleNerve.{w} (p ≫ snd _ _)).app _
      ((atPoints p b).app (op ⦋1⦌) x)) := by
  have e : (pullback.snd middleNerve.{w} (p ≫ snd _ _)).app _ ((atPoints p b).app (op ⦋1⦌) x) =
      (familiesMap p (b ▷ NFin.{w})).app (op ⦋1⦌) (x.1,
        (pullback.snd middleNerve.{w} (coCartesianSectionsProj p (b ▷ NFin.{w}))).app _ x.2) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app atPoints_snd (op ⦋1⦌)) x
  rwa [e]

section Restriction

variable {ρ : middleObjects (p ≫ snd _ _) ⟶ E}
  (hρ : ρ ≫ p = lift (pullback.snd _ _ ≫ p ≫ fst _ _) (pullback.fst _ _ ≫ leafNerve))
  (hρc : ∀ e : (middleObjects (p ≫ snd _ _)) _⦋1⦌,
    IsCoCartesianEdge p ((pullback.snd _ _ : _ ⟶ E).app _ e) → IsCoCartesianEdge p (ρ.app _ e))

include hρ hρc in
variable (b) in
/-- **Restriction of tuples of sections** to the positions under an output, pointwise. -/
theorem exists_sectionsRestriction :
    ∃ r : middleObjects (coCartesianSectionsProj p (b ▷ NFin.{w})) ⟶
        (coCartesianSections p (b ▷ NFin.{w}) : SSet.{w}),
      Z ◁ r ≫ familiesMap p (b ▷ NFin.{w}) = atPoints p b ≫ ρ ∧
        r ≫ coCartesianSectionsProj p (b ▷ NFin.{w}) = pullback.fst _ _ ≫ leafNerve := by
  have h : (atPoints p b ≫ ρ) ≫ p = Z ◁ (pullback.fst _ _ ≫ leafNerve) ≫ b ▷ NFin.{w} := by
    rw [Category.assoc, hρ, comp_lift, ← Category.assoc (atPoints p b), atPoints_snd,
      Category.assoc, ← Category.assoc (familiesMap p _), familiesMap_comp, atPoints,
      pullback.lift_fst_assoc]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, whiskerRight_fst, whiskerLeft_fst_assoc]
    · simp only [Category.assoc, lift_snd, whiskerRight_snd, whiskerLeft_snd]
  obtain ⟨r, hr, hr'⟩ := exists_hom_coCartesianFamilies (q := p) (g := b ▷ NFin.{w})
    (atPoints p b ≫ ρ) (pullback.fst _ _ ≫ leafNerve) h fun e y => hρc _
      (isCoCartesianEdge_atPoints (e, SimplicialObject.σ (middleObjects _) 0 y) (by
        rw [σ_naturality_apply]
        exact isCoCartesianEdge_familiesMap e _))
  exact ⟨r, (uncurry_eq_familiesMap r).symm.trans hr, hr'⟩

include hρc in
/-- The restriction keeps universal edges. -/
theorem isCoCartesianEdge_sectionsRestriction [Quasicategory (B ⊗ NFin.{w})]
    (hp : IsCoCartesianFibration p)
    {r : middleObjects (coCartesianSectionsProj p (b ▷ NFin.{w})) ⟶
      (coCartesianSections p (b ▷ NFin.{w}) : SSet.{w})}
    (hr : Z ◁ r ≫ familiesMap p (b ▷ NFin.{w}) = atPoints p b ≫ ρ)
    (e : (middleObjects (coCartesianSectionsProj p (b ▷ NFin.{w}))) _⦋1⦌)
    (he : IsCoCartesianEdge (coCartesianSectionsProj p (b ▷ NFin.{w}))
      ((pullback.snd middleNerve.{w} (coCartesianSectionsProj p (b ▷ NFin.{w}))).app _ e)) :
    IsCoCartesianEdge (coCartesianSectionsProj p (b ▷ NFin.{w})) (r.app _ e) := by
  have h : ∀ t : (Z ⊗ middleObjects (coCartesianSectionsProj p (b ▷ NFin.{w})) : SSet.{w}) _⦋1⦌,
      (familiesMap p (b ▷ NFin.{w})).app (op ⦋1⦌) (t.1, r.app _ t.2) =
        ρ.app _ ((atPoints p b).app (op ⦋1⦌) t) :=
    fun t => ConcreteCategory.congr_hom (NatTrans.congr_app hr (op ⦋1⦌)) t
  refine (hp.isCoCartesianEdge_familiesProj_iff _).2 fun z => ?_
  rw [h (Z.σ 0 z, e)]
  exact hρc _ (isCoCartesianEdge_atPoints _ ((hp.isCoCartesianEdge_familiesProj_iff _).1 he z))

end Restriction

variable (Z) in
/-- All chains are chains into the whole space. -/
theorem mem_chainsInto_top (σ : ComposableArrows FinPtd.{w} n) :
    σ ∈ (chainsInto (constantOperations Z) ⊤).obj (op ⦋n⦌) :=
  (le_top : Subcomplex.range (pullback.snd (nerveMap
    (SubOperation.toOperation (π := 𝟭 FinPtd.{w}) σ)) (constantOperations Z)) ≤ ⊤)

variable (p b) in
/-- Tuples of sections, over their chains of pointed sets. -/
def sectionsChains : sectionsOn p b ⟶
    chainObjects (constantOperations Z) ⊤ (coCartesianSectionsProj p (b ▷ NFin.{w})) :=
  pullback.lift (Subcomplex.lift (X := sectionsOn p b) (Y := nerve FinPtd.{w})
    (coCartesianSectionsProj p (b ▷ NFin.{w})) fun _ _ _ => mem_chainsInto_top Z _) (𝟙 _) rfl

section Tuples

variable {ρ : middleObjects (p ≫ snd _ _) ⟶ E}
  {r : middleObjects (coCartesianSectionsProj p (b ▷ NFin.{w})) ⟶
    (coCartesianSections p (b ▷ NFin.{w}) : SSet.{w})}

/-- The values of a tuple of sections at the points of the space. -/
theorem evaluatedSection_eq_atPoints
    (hr : Z ◁ r ≫ familiesMap p (b ▷ NFin.{w}) = atPoints p b ≫ ρ)
    {σ : ComposableArrows FinPtd.{w} n}
    (hσ : σ ∈ (chainsInto (constantOperations Z) ⊤).obj (op ⦋n⦌))
    (y : Δ[n] ⟶ (coCartesianSections p (b ▷ NFin.{w}) : SSet.{w}))
    (hy : y ≫ coCartesianSectionsProj p (b ▷ NFin.{w}) =
      SSet.yonedaEquiv.symm ((nerveMap (𝟭 FinPtd.{w})).app (op ⦋n⦌) σ)) :
    evaluatedSection ((⊤ : Subcomplex _).ι ≫ snd _ _) r hσ y hy =
      lift (pullback.snd _ _ ≫ snd _ _) (pullback.fst _ _ ≫ partObjects σ y hy) ≫
        atPoints p b ≫ ρ := by
  rw [evaluatedSection, partPoints.toPart_ι_assoc, ← hr, lift_whiskerLeft_assoc, Category.assoc]

/-- The values are natural in the space. -/
theorem map_evaluatedSection (g : Z' ⟶ Z) (h : g ≫ b = b')
    {r' : middleObjects (coCartesianSectionsProj p (b' ▷ NFin.{w})) ⟶
      (coCartesianSections p (b' ▷ NFin.{w}) : SSet.{w})}
    (hr : Z ◁ r ≫ familiesMap p (b ▷ NFin.{w}) = atPoints p b ≫ ρ)
    (hr' : Z' ◁ r' ≫ familiesMap p (b' ▷ NFin.{w}) = atPoints p b' ≫ ρ)
    {σ : ComposableArrows FinPtd.{w} n}
    (y : Δ[n] ⟶ (coCartesianSections p (b ▷ NFin.{w}) : SSet.{w}))
    (hy : y ≫ coCartesianSectionsProj p (b ▷ NFin.{w}) =
      SSet.yonedaEquiv.symm ((nerveMap (𝟭 FinPtd.{w})).app (op ⦋n⦌) σ))
    (hy' : (y ≫ sectionsPullback p g h) ≫ coCartesianSectionsProj p (b' ▷ NFin.{w}) =
      SSet.yonedaEquiv.symm ((nerveMap (𝟭 FinPtd.{w})).app (op ⦋n⦌) σ)) :
    partPoints.map (ω := constantOperations Z) (_ ◁ g) (whiskerLeft_fst _ _) σ ≫
        evaluatedSection ((⊤ : Subcomplex _).ι ≫ snd _ _) r (mem_chainsInto_top Z σ) y hy =
      evaluatedSection ((⊤ : Subcomplex _).ι ≫ snd _ _) r' (mem_chainsInto_top Z' σ)
        (y ≫ sectionsPullback p g h) hy' := by
  rw [evaluatedSection_eq_atPoints hr, evaluatedSection_eq_atPoints hr',
    ← Category.assoc (lift _ _), ← Category.assoc (lift _ _), ← Category.assoc]
  refine congrArg (· ≫ ρ) (pullback.hom_ext ?_ ?_)
  · rw [Category.assoc, Category.assoc, Category.assoc, atPoints_fst, atPoints_fst, lift_snd_assoc,
      lift_snd_assoc, Category.assoc, Category.assoc, partObjects, partObjects, pullback.lift_fst,
      pullback.lift_fst, partPoints.map, pullback.lift_fst_assoc]
  · rw [Category.assoc, Category.assoc, Category.assoc, atPoints_snd, atPoints_snd,
      lift_whiskerLeft_assoc, lift_whiskerLeft_assoc, Category.assoc, Category.assoc, partObjects,
      partObjects, pullback.lift_snd, pullback.lift_snd, comp_lift_assoc, partPoints.map,
      pullback.lift_snd_assoc, pullback.lift_fst_assoc, Category.assoc, whiskerLeft_snd]
    have e := lift_sectionsPullback_familiesMap (p := p) g h
      (pullback.snd (nerveMap (SubOperation.toOperation σ)) (constantOperations Z') ≫ snd _ _)
      (pullback.fst _ _ ≫ SubOperation.levelMap σ ≫ y)
    simp only [Category.assoc] at e
    exact e.symm

/-- The values of a tuple in one position are those of its section. -/
theorem evaluatedSection_constChain (hone : atOnePosition p ≫ ρ = (fibre _ _).ι)
    (hr : Z ◁ r ≫ familiesMap p (b ▷ NFin.{w}) = atPoints p b ≫ ρ)
    (y : Δ[n] ⟶ (underlying (coCartesianSectionsProj p (b ▷ NFin.{w})) : SSet.{w}))
    (hy : (y ≫ (underlying _).ι) ≫ coCartesianSectionsProj p (b ▷ NFin.{w}) =
      SSet.yonedaEquiv.symm ((nerveMap (𝟭 FinPtd.{w})).app (op ⦋n⦌) (constChain (FinPtd.of 1) n))) :
    evaluatedSection ((⊤ : Subcomplex _).ι ≫ snd _ _) r (mem_chainsInto_top Z _)
        (y ≫ (underlying _).ι) hy =
      lift (pullback.snd _ _ ≫ snd _ _) (pullback.fst _ _ ≫ SubOperation.levelMap _) ≫
        Z ◁ y ≫ sectionsEvaluation p b := by
  have hs : sectionsEvaluation p b = Z ◁ (underlying _).ι ≫ familiesMap p (b ▷ NFin.{w}) :=
    MonoidalClosed.uncurry_natural_left _ _
  let v := lift (pullback.snd (nerveMap (SubOperation.toOperation (π := 𝟭 FinPtd.{w})
    (constChain (FinPtd.of 1) n))) (constantOperations Z) ≫ snd _ _)
      (pullback.fst _ _ ≫ SubOperation.levelMap _) ≫ Z ◁ y ≫ sectionsEvaluation p b
  have hv : v ≫ p ≫ snd _ _ = SSet.const (NFin.pt.{w} 1) := by
    simp only [v, Category.assoc]
    rw [← Category.assoc (sectionsEvaluation p b), sectionsEvaluation_comp, lift_snd,
      SSet.comp_const, SSet.comp_const]
  have hw := Subcomplex.lift_ι v (range_le_fibre _ _ _ hv)
  refine (evaluatedSection_eq_atPoints hr _ _ _).trans (Eq.trans ?_ hw)
  rw [← hone, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ ρ) (pullback.hom_ext ?_ ?_)
  · rw [Category.assoc, Category.assoc, atPoints_fst, lift_snd_assoc, Category.assoc, partObjects,
      pullback.lift_fst, atOnePosition, pullback.lift_fst, SSet.comp_const]
    exact (congrArg (pullback.fst _ _ ≫ nerveMap ·) (partToPositions_constChain n)).trans rfl
  · rw [Category.assoc, Category.assoc, atPoints_snd, lift_whiskerLeft_assoc, Category.assoc,
      partObjects, pullback.lift_snd, atOnePosition, pullback.lift_snd, hw]
    change _ = lift _ _ ≫ Z ◁ y ≫ sectionsEvaluation p b
    rw [hs, ← whiskerLeft_comp_assoc, lift_whiskerLeft_assoc, Category.assoc]

variable [Quasicategory (B ⊗ NFin.{w})] (hp : IsCoCartesianFibration p)
  (hr : r ≫ coCartesianSectionsProj p (b ▷ NFin.{w}) = pullback.fst _ _ ≫ leafNerve)
  (hrc : ∀ e, IsCoCartesianEdge (coCartesianSectionsProj p (b ▷ NFin.{w}))
    ((pullback.snd middleNerve.{w} (coCartesianSectionsProj p (b ▷ NFin.{w}))).app _ e) →
      IsCoCartesianEdge (coCartesianSectionsProj p (b ▷ NFin.{w})) (r.app _ e))

/-- Tuples of sections as values at the points of the space. -/
def sectionTuples : sectionsOn p b ⟶ constantFamily b p :=
  sectionsChains p b ≫ evaluatedFamily ((⊤ : Subcomplex _).ι ≫ snd _ _) r hp
    (Category.assoc _ _ _) hr hrc

/-- These tuples lie over their pointed sets. -/
theorem sectionTuples_proj :
    sectionTuples hp hr hrc ≫ constantFamily.proj b p = coCartesianSectionsProj p _ :=
  (congrArg (· ≫ (chainsInto (constantOperations Z) ⊤).ι) (pullback.lift_fst _ _ _ :
    sectionsChains p b ≫ chainObjects.toChain _ = _)).trans (Subcomplex.lift_ι _ _)

/-- Universal edges of tuples of sections go to universal edges. -/
theorem isCoCartesianEdge_sectionTuples [Quasicategory B] (hpart : HasPartitionExtensions p)
    (hb : leftFibrations b) {x : (sectionsOn p b) _⦋1⦌}
    (hx : IsCoCartesianEdge (coCartesianSectionsProj p (b ▷ NFin.{w})) x) :
    IsCoCartesianEdge (constantFamily.proj b p) ((sectionTuples hp hr hrc).app _ x) :=
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ _ :
    sectionsChains p b ≫ chainObjects.toObject _ = _) (op ⦋1⦌)) x
  isCoCartesianEdge_evaluatedFamily _ r hp (Category.assoc _ _ _) hr hrc
    (leftFibrations_constantOperations hb)
    (fun _ θ _ => liftsBackwardsAlong_constantOperations (fun _ => True) θ fun _ => trivial) hpart
    ((sectionsChains p b).app _ x) ((congrArg (IsCoCartesianEdge _) h).mpr hx)

/-- The simplices of these tuples. -/
theorem sectionTuples_app {d : SimplexCategoryᵒᵖ} (x : (sectionsOn p b).obj d)
    {σ : ComposableArrows FinPtd.{w} d.unop.len}
    (hσ : (coCartesianSectionsProj p (b ▷ NFin.{w})).app d x = σ)
    {y : Δ[d.unop.len] ⟶ sectionsOn p b} (hy : SSet.yonedaEquiv.symm x = y)
    (h : y ≫ coCartesianSectionsProj p (b ▷ NFin.{w}) =
      SSet.yonedaEquiv.symm ((nerveMap (𝟭 FinPtd.{w})).app (op ⦋d.unop.len⦌) σ)) :
    (sectionTuples hp hr hrc).app d x = ⟨σ, evaluatedSection ((⊤ : Subcomplex _).ι ≫ snd _ _) r
      (mem_chainsInto_top Z σ) y h, isCorrespondenceSection_evaluatedSection _ r hp
        (Category.assoc _ _ _) hr hrc _ _ _⟩ := by
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _ :
    sectionsChains p b ≫ chainObjects.toChain _ = _) d) x
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ _ :
    sectionsChains p b ≫ chainObjects.toObject _ = _) d) x
  exact CorrespondenceSimplex.ext _ _ p ((congrArg Subtype.val h₁).trans hσ)
    (evaluatedSection_congr _ r ((congrArg Subtype.val h₁).trans hσ)
      ((congrArg SSet.yonedaEquiv.symm h₂).trans hy) _ _ _ h)

/-- These tuples are natural in the space. -/
theorem sectionTuples_pullback (g : Z' ⟶ Z) (h : g ≫ b = b')
    {r' : middleObjects (coCartesianSectionsProj p (b' ▷ NFin.{w})) ⟶
      (coCartesianSections p (b' ▷ NFin.{w}) : SSet.{w})}
    (hr' : r' ≫ coCartesianSectionsProj p (b' ▷ NFin.{w}) = pullback.fst _ _ ≫ leafNerve)
    (hrc' : ∀ e, IsCoCartesianEdge (coCartesianSectionsProj p (b' ▷ NFin.{w}))
      ((pullback.snd middleNerve.{w} (coCartesianSectionsProj p (b' ▷ NFin.{w}))).app _ e) →
        IsCoCartesianEdge (coCartesianSectionsProj p (b' ▷ NFin.{w})) (r'.app _ e))
    (hm : Z ◁ r ≫ familiesMap p (b ▷ NFin.{w}) = atPoints p b ≫ ρ)
    (hm' : Z' ◁ r' ≫ familiesMap p (b' ▷ NFin.{w}) = atPoints p b' ≫ ρ) :
    sectionTuples hp hr hrc ≫ constantFamily.pullback b p g h =
      sectionsPullback p g h ≫ sectionTuples hp hr' hrc' := by
  ext d x
  have h₁ := sectionTuples_app hp hr hrc x rfl rfl (SSet.yonedaEquiv_symm_comp _ _)
  have h₂ := sectionTuples_app hp hr' hrc' ((sectionsPullback p g h).app d x)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (sectionsPullback_proj p g h) d) x)
    (SSet.yonedaEquiv_symm_comp x (sectionsPullback p g h)).symm (by
      rw [Category.assoc, sectionsPullback_proj]
      exact SSet.yonedaEquiv_symm_comp _ _)
  refine (congrArg ((constantFamily.pullback b p g h).app d) h₁).trans (Eq.trans ?_ h₂.symm)
  exact CorrespondenceSimplex.mk_congr (map_evaluatedSection g h hm hm' _ _ _) _ _

/-- In one position these tuples are the sections. -/
theorem underlying_ι_sectionTuples (hone : atOnePosition p ≫ ρ = (fibre _ _).ι)
    (hm : Z ◁ r ≫ familiesMap p (b ▷ NFin.{w}) = atPoints p b ≫ ρ) :
    (underlying (coCartesianSectionsProj p (b ▷ NFin.{w}))).ι ≫ sectionTuples hp hr hrc =
      constantFamily.ofSections b p := by
  ext d x
  have hσ : (coCartesianSectionsProj p (b ▷ NFin.{w})).app d x.1 =
      constChain (FinPtd.of 1) d.unop.len :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (fibre_ι_comp (coCartesianSectionsProj p (b ▷ NFin.{w})) (NFin.pt.{w} 1)) d) x
  have h := sectionTuples_app hp hr hrc x.1 hσ
    (SSet.yonedaEquiv_symm_comp x (underlying _).ι).symm (by
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      exact congrArg SSet.yonedaEquiv.symm hσ)
  refine h.trans (CorrespondenceSimplex.mk_congr
    ((evaluatedSection_constChain hone hm _ _).trans ?_) _ _)
  refine congrArg (lift · _ ≫ _) ?_
  rw [partPoints.toIdentity, pullback.lift_snd_assoc]

end Tuples

/-- **Tuples of sections as values at the points of the space**, naturally in the space. -/
theorem exists_constantTuples [Quasicategory B] (hp : IsCoCartesianFibration p)
    (hpart : HasPartitionExtensions p) :
    ∃ e : ∀ {Z : SSet.{w}} (b : Z ⟶ B), sectionsOn p b ⟶ constantFamily b p,
      (∀ {Z : SSet.{w}} (b : Z ⟶ B),
        e b ≫ constantFamily.proj b p = coCartesianSectionsProj p (b ▷ NFin.{w})) ∧
      (∀ {Z : SSet.{w}} (b : Z ⟶ B), leftFibrations b → ∀ x,
        IsCoCartesianEdge (coCartesianSectionsProj p (b ▷ NFin.{w})) x →
          IsCoCartesianEdge (constantFamily.proj b p) ((e b).app _ x)) ∧
      (∀ {Z Z' : SSet.{w}} (b : Z ⟶ B) (b' : Z' ⟶ B) (g : Z' ⟶ Z) (h : g ≫ b = b'),
        e b ≫ constantFamily.pullback b p g h = sectionsPullback p g h ≫ e b') ∧
      ∀ {Z : SSet.{w}} (b : Z ⟶ B),
        (underlying (coCartesianSectionsProj p (b ▷ NFin.{w}))).ι ≫ e b =
          constantFamily.ofSections b p := by
  have := quasicategory_tensor_NFin B
  obtain ⟨ρ, hρ, hρc, hone⟩ := exists_keptPositions hp
  choose r hm hr using fun (Z : SSet.{w}) (b : Z ⟶ B) => exists_sectionsRestriction b hρ hρc
  have hrc := fun (Z : SSet.{w}) (b : Z ⟶ B) =>
    isCoCartesianEdge_sectionsRestriction hρc hp (hm Z b)
  exact ⟨fun {Z} b => sectionTuples hp (hr Z b) (hrc Z b), fun {Z} b => sectionTuples_proj _ _ _,
    fun {Z} b hb x hx => isCoCartesianEdge_sectionTuples hp _ _ hpart hb hx,
    fun {Z Z'} b b' g h => sectionTuples_pullback hp _ _ g h _ _ (hm Z b) (hm Z' b'),
    fun {Z} b => underlying_ι_sectionTuples hp _ _ hone (hm Z b)⟩

end SatakeTheory.CoarseFunctor

end
