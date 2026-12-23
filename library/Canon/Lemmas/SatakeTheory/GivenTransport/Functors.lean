import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.SatakeTheory.GivenTransport.PowerArrows
import Canon.Lemmas.SatakeTheory.GivenTransport.Section
import Canon.Lemmas.SatakeTheory.GivenTransport.TupleFunctors
import Canon.Lemmas.SatakeTheory.PowerFamily.Monoidal

/-!
# Families of sections over an operator with given tuples and arrows

A functor from `L` to the objects of a family on correspondences over the start of an operator and
one to those over its end are the ends of a functor to the arrows over the operator whose values are
given natural transformations from the tuples of the values at the inputs.

## Main results

* `SatakeTheory.exists_family_of_tuples`
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsSpectral LanglandsTheory InfinityCat.Operators
open LanglandsTheory.Hecke (leafPart leafHom leafHom_rho card_leaves_eq_one)
open LanglandsTheory.Sections (positionPart positionPoints toParts toParts_bijective)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W L : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {σ : ComposableArrows O 1}
  [Quasicategory B]

attribute [local instance] quasicategory_tensor_NFin

/-- **Families of sections over an operator with given tuples and arrows.** -/
theorem exists_family_of_tuples (hW : leftFibrations (lift ω β)) (hq : IsCoCartesianFamily p)
    {a : L ⟶ (vertexSections ω β p (startTuple σ) : SSet.{w})}
    {b : L ⟶ (vertexSections ω β p (endTuple σ) : SSet.{w})}
    {v : ∀ c i, L ⟶ sectionsOn p (partSpace.base ω β (leafPart (ρ := σ) c i))}
    (hv₁ : ∀ c i, v c i ≫ coCartesianSectionsProj p _ = SSet.const (positionsVertex (leafPart c i)))
    (hv : ∀ c i, partSpace ω (leafPart c i) ◁ v c i ≫ familiesMap p _ =
      toParts ω (startTuple σ) ((startPart (π := π) c).leaves.orderEmbOfFin rfl i) ▷ L ≫
        _ ◁ a ≫ vertexFamily ω β p _)
    {x : ∀ c, L ⟶ sectionsOn p (partSpace.base ω β (startPart (σ := σ) c))}
    (t : ∀ c i, PartTransport ω β (leafHom (ρ := σ) c i))
    (ϖ : ∀ c _, L ⊗ Δ[1] ⟶ sectionsOn p (partSpace.base ω β (startPart (σ := σ) c)))
    (hϖ : ∀ c i, ϖ c i ≫ coCartesianSectionsProj p _ =
      snd _ _ ≫ partsPositions (partEdge (leafHom c i)))
    (hϖc : ∀ c i (l : L _⦋0⦌), IsCoCartesianEdge (coCartesianSectionsProj p _)
      (SSet.yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1]) ≫ ϖ c i)))
    (hϖ₀ : ∀ c i, ι₀ ≫ ϖ c i = x c) (hϖ₁ : ∀ c i, ι₁ ≫ ϖ c i = v c i ≫ (t c i).restrict p)
    {y : ∀ c, L ⟶ sectionsOn p (partSpace.base ω β (endPart (σ := σ) c))}
    (hy₁ : ∀ c, y c ≫ coCartesianSectionsProj p _ = SSet.const (positionsVertex (endPart c)))
    (hy : ∀ c, partSpace ω (endPart c) ◁ y c ≫ familiesMap p _ =
      toParts ω (endTuple σ) c ▷ L ≫ _ ◁ b ≫ vertexFamily ω β p _)
    (h : ∀ c, PartTransport ω β (pushHom (σ := σ) c))
    (θ : ∀ c, L ⊗ Δ[1] ⟶ sectionsOn p (partSpace.base ω β (startPart (σ := σ) c)))
    (hθ : ∀ c, θ c ≫ coCartesianSectionsProj p _ = snd _ _ ≫ partsPositions (partEdge (pushHom c)))
    (hθ₀ : ∀ c, ι₀ ≫ θ c = x c) (hθ₁ : ∀ c, ι₁ ≫ θ c = y c ≫ (h c).restrict p) :
    ∃ F : L ⊗ Δ[1] ⟶ correspondenceFamily ω β p,
      F ≫ correspondenceFamily.proj ω β p = snd _ _ ≫ SSet.yonedaEquiv.symm σ ∧
      ι₀ ≫ F = a ≫ toFamily ω β p _ ∧ ι₁ ≫ F = b ≫ toFamily ω β p _ ∧
      ∀ l : L _⦋0⦌, ∃ (s : partPoints ω σ ⟶ E) (hs : IsCorrespondenceSection ω β p σ s),
        SSet.yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1]) ≫ F) = ⟨σ, s, hs⟩ ∧
        ∀ c, valueObj hs (endPart c) = HomotopyCategory.mk ((y c).app _ l) ∧
          ∃ ξ : valueObj hs (startPart c) ≅ HomotopyCategory.mk ((x c).app _ l),
            (∃ e, (PartSections.index ω β p (startPart c)).map ξ.hom = eqToHom e) ∧
            (h c).valueHom hs ≍ ξ.hom ≫ HomotopyCategory.homMk
              (MapEdge.component (θ c) (hθ₀ c) (hθ₁ c) l).toTruncated := by
  have hp := hq.1
  have hq' : IsCoCartesianFamily (powerProj p L) := isCoCartesianFamily_power hq
  -- the objects
  obtain ⟨va, hva⟩ := exists_tupleObject hp a
  obtain ⟨vb, hvb⟩ := exists_tupleObject hp b
  obtain ⟨s₀, hs₀, hs₀v, hs₀r⟩ := exists_toFamily_app_eq va
  choose v' hv' hv'₁ using fun c i => exists_functorAt_eq hp (v c i) _ (hv₁ c i)
  choose y' hy' hy'₁ using fun c => exists_functorAt_eq hp (y c) _ (hy₁ c)
  choose x' hx' hx'₁ using fun c => exists_functorAt_eq hp (x c) (positionsVertex (startPart c)) (by
    rw [← hθ₀, Category.assoc, hθ, ι₀_snd_assoc, SSet.const_comp, partsPositions_zero])
  -- the arrows
  choose eϖ heϖ heϖl using fun c i => exists_powerArrow hp (t c i) (hx'₁ c) (hv'₁ c i) (ϖ c i)
    (hϖ c i) ((hϖ₀ c i).trans (hx' c).symm) (by rw [hv', hϖ₁])
  choose eθ heθ heθl using fun c => exists_powerArrow hp (h c) (hx'₁ c) (hy'₁ c) (θ c)
    (hθ c) ((hθ₀ c).trans (hx' c).symm) (by rw [hy', hθ₁])
  have hva' : ∀ c i, familyAt (v' c i) = toParts ω (startTuple σ)
      ((startPart (π := π) c).leaves.orderEmbOfFin rfl i) ≫ vertexValues va := fun c i => by
    have e := (congrArg (partSpace ω (leafPart c i) ◁ · ≫ familiesMap p _) (hv' c i)).trans (hv c i)
    rw [← hva] at e
    exact familyAt_eq_vertexValues hp va _ (hv'₁ c i) e
  have hvb' : ∀ c, familyAt (y' c) = toParts ω (endTuple σ) c ≫ vertexValues vb := fun c => by
    have e := (congrArg (partSpace ω (endPart c) ◁ · ≫ familiesMap p _) (hy' c)).trans (hy c)
    rw [← hvb] at e
    exact familyAt_eq_vertexValues hp vb _ (hy'₁ c) e
  obtain ⟨s, hs, hs₁, hsc⟩ := exists_section_of_tuples hW hq' hs₀ hv'₁
    (fun c i => (hva' c i).trans (hs₀r _).symm) t
    (fun c i => HomotopyCategory.homMk (eϖ c i).toTruncated) heϖ (fun c i =>
      isUniversalArrow_edgeClass (sectionsCategory hq' (partSpace.base ω β (startPart c)))
        (e := eϖ c i) ((isCoCartesianEdge_sectionsAtObject_iff hp _).2 fun l => by
          rw [heϖl]
          exact hϖc c i l)) hy'₁ h (fun c => HomotopyCategory.homMk (eθ c).toTruncated) heθ
  let e : (correspondenceFamily ω β (powerProj p L)) _⦋1⦌ := ⟨σ, s, hs⟩
  have he₁ : (correspondenceFamily ω β (powerProj p L)).δ 1 e = (toFamily ω β _ _).app _ va := by
    rw [hs₀v]
    exact congrArg (Sigma.mk _) (Subtype.ext hs₁)
  have he₀ : (correspondenceFamily ω β (powerProj p L)).δ 0 e = (toFamily ω β _ _).app _ vb := by
    refine (toFamily_app_eq (hs.restrict ω β _ (SimplexCategory.δ 0).toOrderHom) vb
      fun r => ?_).symm
    refine (hvb' r).symm.trans ((congrArg familyAt (hsc r).1).symm.trans
      ((familyAt_partValue hs _).trans ?_))
    exact (congrArg (· ≫ s) (toPoints_restrict _ (tuplePart r))).symm.trans (Category.assoc _ _ _)
  have hend : ∀ {σ₀ : ComposableArrows O 0} (u : (vertexSections ω β (powerProj p L) σ₀) _⦋0⦌),
      lift (𝟙 L) (SSet.const ((toFamily ω β _ _).app _ u)) ≫ evalFamily hp =
        (lift (𝟙 L) (SSet.const u) ≫ evalSectionsAt L _ hp _) ≫ toFamily ω β p σ₀ := fun u => by
    rw [Category.assoc, ← toFamily_evalFamily, lift_whiskerLeft_assoc, SSet.const_comp]
  refine ⟨L ◁ SSet.yonedaEquiv.symm e ≫ evalFamily hp, ?_, ?_, ?_, fun l => ?_⟩
  · rw [Category.assoc, evalFamily_proj, whiskerLeft_snd_assoc, SSet.yonedaEquiv_symm_comp]
    rfl
  · rw [← hva, ← hend, ← he₁, ι₀, lift_whiskerLeft_assoc, SSet.const_comp,
      yonedaEquiv_symm_app_zero]
  · rw [← hvb, ← hend, ← he₀, ι₁, lift_whiskerLeft_assoc, SSet.const_comp,
      yonedaEquiv_symm_app_one]
  · have hl := isCorrespondenceSection_powerValue hp hs l
    refine ⟨s ≫ powerValue p l, hl, ?_, fun c => ?_⟩
    · have hpair : SSet.yonedaEquiv (lift (SSet.const l) (SSet.yonedaEquiv.symm e)) =
          ((SSet.yonedaEquiv (SSet.const l), e) : (L ⊗ _ : SSet.{w}) _⦋1⦌) := by
        refine (Equiv.eq_symm_apply _).1 ?_
        rw [yonedaEquiv_symm_pair, Equiv.symm_apply_apply]
      rw [lift_whiskerLeft_assoc, Category.id_comp, SSet.yonedaEquiv_comp, hpair]
      refine congrArg (Sigma.mk σ) (Subtype.ext ?_)
      exact (congrArg (evalSection s) (Equiv.symm_apply_apply _ _)).trans (evalSection_const s l)
    obtain ⟨hend, hξ⟩ := hsc c
    have hxl : (x c).app _ l = (sectionsAtObject _ hp l).app _ (x' c) := by
      rw [← functorAt_app, hx']
    have hyl : (y c).app _ l = (sectionsAtObject _ hp l).app _ (y' c) := by
      rw [← functorAt_app, hy']
    exact exists_iso_valueHom_powerValue hp hs l hl (h c) hend (eθ c) hξ hxl hyl
      (MapEdge.component (θ c) (hθ₀ c) (hθ₁ c) l) (heθl c l)

end SatakeTheory

end
