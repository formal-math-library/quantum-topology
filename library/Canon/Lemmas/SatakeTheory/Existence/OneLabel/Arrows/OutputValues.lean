import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.LanglandsTheory.Family.PartValueFamilies
import Canon.Lemmas.LanglandsTheory.Family.RaisedValues
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.LevelMaps
import Canon.Lemmas.SatakeTheory.Existence.Scalars.TensorScalars

/-!
# The end of an arrow over an operator with one output

The coCartesian sections along the space of the output of an operator with one output are the
objects over the target of the operator.  The end of an arrow over the operator is the object of its
value at the output.

## Main definitions and results

* `SatakeTheory.outputSections`: the sections along the space of the output, as tuples:
  `SatakeTheory.outputFunctor`.
* `SatakeTheory.outputValue`: the value of a section there.
* `SatakeTheory.ofOutputSections`: the objects of sections, with
  `SatakeTheory.ofOutputSections_outputValue`.
* `SatakeTheory.existsUnique_ofOutputSections_map`: arrows between them.
-/

noncomputable section

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral LanglandsTheory LanglandsTheory.Sections
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace SatakeTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}

section Criterion

variable {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {K : SSet.{w}}
  {X : O} {r : Fin (π.obj X).card} (hr : ∀ i, i = r) {a : K ⟶ B}
  {j : operationPoints ω (Operation.identity X r) ⟶ K} (hj : j ≫ a = pullback.snd _ _ ≫ β)
  {x : (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}) _⦋0⦌}

/-- The values of a vertex of sections. -/
theorem sectionsToSimplex_eq_familyAt :
    sectionsToSimplex hr ω p a j x = (partPoints.toIdentity hr ω 0 ≫ j) ≫ familyAt x.1 := by
  have h : K ◁ SSet.yonedaEquiv.symm x ≫ sectionsEvaluation p a = fst _ _ ≫ familyAt x.1 := by
    rw [← whiskerLeft_yonedaEquiv_symm]
    refine (congrArg (_ ≫ ·) (MonoidalClosed.uncurry_natural_left _ _)).trans ?_
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ familiesMap p (a ▷ NFin.{w})) ?_)
    refine (MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans (congrArg (K ◁ ·) ?_)
    exact SSet.yonedaEquiv_symm_comp x _
  rw [sectionsToSimplex, h, partPoints.toSpace, lift_fst_assoc]

/-- Objects of sections with the same values on the points over the identity are equal. -/
theorem ofSections_app_eq {K' : SSet.{w}} {a' : K' ⟶ B}
    {j' : operationPoints ω (Operation.identity X r) ⟶ K'} (hj' : j' ≫ a' = pullback.snd _ _ ≫ β)
    {x' : (underlying (coCartesianSectionsProj p (a' ▷ NFin.{w})) : SSet.{w}) _⦋0⦌}
    (h : j ≫ familyAt x.1 = j' ≫ familyAt x'.1) :
    (correspondenceFamily.ofSections hr ω β p a j hj).app _ x =
      (correspondenceFamily.ofSections hr ω β p a' j' hj').app _ x' := by
  refine CorrespondenceSimplex.mk_congr ?_ _ _
  refine (sectionsToSimplex_eq_familyAt hr).trans (Eq.trans ?_
    (sectionsToSimplex_eq_familyAt hr).symm)
  rw [Category.assoc, h, Category.assoc]

/-- An object over a tuple with one position is that of sections with its values. -/
theorem ofSections_eq_of_familyAt {τ : ComposableArrows O 0} (hτ : τ = constChain X 0)
    {t : partPoints ω τ ⟶ E} (ht : IsCorrespondenceSection ω β p τ t)
    {c : operationPoints ω (Operation.identity X r) ⟶ partPoints ω τ}
    (hc : c ≫ pullback.snd _ _ = pullback.snd _ _) (hx : j ≫ familyAt x.1 = c ≫ t) :
    (correspondenceFamily.ofSections hr ω β p a j hj).app _ x = ⟨τ, t, ht⟩ := by
  subst hτ
  refine CorrespondenceSimplex.mk_congr ?_ _ _
  refine (sectionsToSimplex_eq_familyAt hr).trans ?_
  have := LanglandsTheory.SpectralFibre.isIso_toIdentity_zero hr ω
  have h : c ≫ partPoints.toIdentity hr ω 0 = 𝟙 _ := by
    refine pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    rw [Category.assoc, partPoints.toIdentity, pullback.lift_snd, hc, Category.id_comp]
  rw [Category.assoc, hx, ← IsIso.inv_eq_of_inv_hom_id h]
  exact IsIso.hom_inv_id_assoc _ _

end Criterion

variable (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (p : E ⟶ B ⊗ NFin.{w}) {σ : ComposableArrows O 1}
  (r : Fin (π.obj (σ.obj 1)).card)

/-- The coCartesian sections along the space of an output. -/
abbrev outputSections : SSet.{w} :=
  underlying (coCartesianSectionsProj p (partSpace.base ω β (endPart (π := π) r) ▷ NFin.{w}))

/-- Sections along the space of an output as tuples of one section. -/
def outputFunctor : ((truncation 2).obj (outputSections ω β p r)).HomotopyCategory ⥤
    SectionsHo p (partSpace.base ω β (endPart (π := π) r)) :=
  mapHomotopyCategory ((truncation 2).map (Subfunctor.ι _))

/-- The operation of an output is the identity. -/
theorem toOperation_endPart : (SubOperation.toOperation σ).obj (endPart (π := π) r) =
    Operation.identity (σ.obj 1) r :=
  congrArg (fun f => (⟨σ.obj 1, σ.obj 1, f, r⟩ : Operation π)) (σ.map_id 1)

/-- The points over the identity of the target of an operator are those over its output. -/
def toOutputSpace : operationPoints ω (Operation.identity (σ.obj 1) r) ⟶
    partSpace ω (endPart (π := π) r) :=
  pullback.lift (stdSimplex.isTerminalObj₀.from _) (pullback.snd _ _) (by
    rw [← pullback.condition, toOperation_endPart]
    exact (SSet.comp_const _ _).trans (SSet.comp_const _ _).symm)

theorem toOutputSpace_base :
    toOutputSpace ω r ≫ partSpace.base ω β (endPart (π := π) r) = pullback.snd _ _ ≫ β :=
  pullback.lift_snd_assoc _ _ _ _

instance : IsIso (toOutputSpace (σ := σ) ω r) := by
  refine ⟨pullback.lift (stdSimplex.isTerminalObj₀.from _) (pullback.snd _ _) ?_,
    pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_,
    pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_⟩
  · exact ((SSet.comp_const _ _).trans ((congrArg SSet.const (congrArg nerveEquiv.symm
      (toOperation_endPart r).symm)).trans (SSet.comp_const _ _).symm)).trans pullback.condition
  · rw [Category.assoc, pullback.lift_snd, toOutputSpace, pullback.lift_snd, Category.id_comp]
  · rw [Category.assoc, toOutputSpace, pullback.lift_snd, pullback.lift_snd, Category.id_comp]

variable {r} (hr : ∀ i, i = r)

/-- **The objects of sections** along the space of the only output. -/
def ofOutputSections : outputSections ω β p r ⟶ correspondenceFamily ω β p :=
  correspondenceFamily.ofSections hr ω β p _ (toOutputSpace ω r) (toOutputSpace_base ω β r)

variable {ω β p} {s : partPoints ω σ ⟶ E} (hs : IsCorrespondenceSection ω β p σ s)

variable (r) in
/-- **The value of a section at an output.** -/
def outputValue : (outputSections ω β p r : SSet.{w}) _⦋0⦌ :=
  ⟨SSet.yonedaEquiv (partValue (endPart (π := π) r) hs), by
    refine (vertex_mem_fibre_iff _ _ _).2 ((pointedSetAt_partValue hs (endPart r)).trans ?_)
    refine (positionsVertex_eq _).trans (congrArg (fun n => nerveEquiv.symm (FinPtd.of n)) ?_)
    exact PartValues.card_leaves_position 1 r⟩

/-- **The end of an arrow** over an operator with one output is the object of its value there. -/
theorem ofOutputSections_outputValue : (ofOutputSections ω β p hr).app _ (outputValue r hs) =
    (correspondenceFamily ω β p).δ 0 ⟨σ, s, hs⟩ := by
  let τ : ComposableArrows O 0 := σ.whiskerLeft (SimplexCategory.δ 0).toOrderHom.monotone.functor
  let x : SubOperation π τ := ⟨0, 0, 0, le_rfl, le_rfl, r⟩
  refine ofSections_eq_of_familyAt hr _ (τ := τ) (ComposableArrows.ext₀ rfl)
    (hs.restrict ω β p (SimplexCategory.δ 0).toOrderHom)
    (c := toOutputSpace ω r ≫ toPoints ω τ x) ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (toOutputSpace ω r ≫ ·) (toPoints_snd x)).trans
      (pullback.lift_snd _ _ _))
  · refine (congrArg (toOutputSpace ω r ≫ ·) ((familyAt_partValue hs (endPart r)).trans ?_)).trans
      (Category.assoc _ _ _).symm
    refine (congrArg (· ≫ s) ?_).trans (Category.assoc _ _ _)
    refine pullback.hom_ext ?_ ?_
    · refine (pullback.lift_fst _ _ _).trans (Eq.symm ?_)
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans ?_
      exact (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
    · refine (toPoints_snd _).trans (Eq.symm ?_)
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
      exact toPoints_snd _

/-- Every object over the target is the object of a section. -/
theorem exists_ofOutputSections_eq {z : (correspondenceFamily ω β p) _⦋0⦌}
    (hz : z.1.obj 0 = σ.obj 1) : ∃ y, (ofOutputSections ω β p hr).app _ y = z :=
  exists_ofSections_eq hr ω β _ (toOutputSpace ω r) (toOutputSpace_base ω β r)
    (ComposableArrows.ext₀ hz)

/-- Arrows of a fibre are those over the identity. -/
theorem existsUnique_map_of_fiber {𝒞 𝒟 𝒮 : Type*} [Category* 𝒞] [Category* 𝒟] [Category* 𝒮]
    {q : 𝒟 ⥤ 𝒮} {S : 𝒮} (G : 𝒞 ⥤ q.Fiber S) [G.Full] [G.Faithful] {F : 𝒞 ⥤ 𝒟}
    (hF : G ⋙ Functor.Fiber.fiberInclusion = F) {x y : 𝒞} {φ : F.obj x ⟶ F.obj y}
    (hφ : q.IsHomLift (𝟙 S) φ) : ∃! ψ : x ⟶ y, F.map ψ = φ := by
  subst hF
  obtain ⟨ψ, hψ⟩ := G.map_surjective (⟨φ, hφ⟩ : G.obj x ⟶ G.obj y)
  exact ⟨ψ, congrArg Subtype.val hψ, fun ψ' h => G.map_injective ((Subtype.ext h).trans hψ.symm)⟩

/-- **Arrows over the identity** of the target are those of sections. -/
theorem existsUnique_ofOutputSections_map [Quasicategory (B ⊗ NFin.{w})]
    [Quasicategory (outputSections ω β p r)] [InnerFibration (correspondenceFamily.proj ω β p)]
    (hp : IsCoCartesianFibration p)
    {x y : ((truncation 2).obj (outputSections ω β p r)).HomotopyCategory}
    {φ : (mapHomotopyCategory ((truncation 2).map (ofOutputSections ω β p hr))).obj x ⟶
      (mapHomotopyCategory ((truncation 2).map (ofOutputSections ω β p hr))).obj y}
    (hφ : (indexFunctor (correspondenceFamily.proj ω β p)).IsHomLift (𝟙 (σ.obj 1)) φ) :
    ∃! ψ : x ⟶ y,
      (mapHomotopyCategory ((truncation 2).map (ofOutputSections ω β p hr))).map ψ = φ := by
  let q := correspondenceFamily.proj ω β p
  let X : (nerve O) _⦋0⦌ := nerveEquiv.symm (σ.obj 1)
  have := quasicategory_of_innerFibration q
  have : Quasicategory (fibre q X : SSet.{w}) := quasicategory_fibre q X
  let c := correspondenceFamily.sectionsToFibre hr ω β p _ (toOutputSpace (σ := σ) ω r)
    (toOutputSpace_base ω β r)
  have h₁ : (mapHomotopyCategory ((truncation 2).map c)).IsEquivalence :=
    isEquivalence_hoFunctor_map (LanglandsTheory.SpectralFibre.isEquivalence_sectionsToFibre hr _ _
      _ _ _ _ hp fun _ => inferInstance)
  have h₂ := isEquivalence_fibreToFiber q X
  have h : (mapHomotopyCategory ((truncation 2).map c) ⋙ fibreToFiber q X).IsEquivalence :=
    @CategoryTheory.Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h₁ h₂
  refine existsUnique_map_of_fiber (mapHomotopyCategory ((truncation 2).map c) ⋙ fibreToFiber q X)
    ?_ hφ
  exact (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp c (fibre q X).ι)).symm

end SatakeTheory

end
