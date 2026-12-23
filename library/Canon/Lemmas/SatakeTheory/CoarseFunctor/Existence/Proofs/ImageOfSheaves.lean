import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.RanSheaves
import Canon.Lemmas.SatakeTheory.Tori.Fibres.EquivalenceCancel
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.ColourSquare
import Canon.Lemmas.SatakeTheory.Tori.Orbit.AdjointValues

/-!
# Sheaves over the Ran space that have the sections of colours of modules

Let a family of modules be embedded in the sections of colours.  The sections of colours of a module
without labels are those of a sheaf over the Ran space.  On the prestack over the tuples of points
it is the image of the module under the right adjoint of the action of colours.  If this sheaf is
the pushforward along evaluation of one that comes from the local systems, the sections come from
the spectral family.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main definitions and results

* `SatakeTheory.ColourEmbedding.HasColourSections`: sheaves with given sections of colours.
* `SatakeTheory.ColourEmbedding.exists_ranSheaves`: the sheaves over the Ran space.
* `SatakeTheory.ColourEmbedding.areNaturallyEquivalent_spreadRange`,
  `SatakeTheory.ColourEmbedding.exists_adjoint_ranSheaves`: their restrictions to tuples.

-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
open DerivedGeometry.Prestack (QCoh underlyingPullback)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.ColourEmbedding

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {BG : Prestack k}
  {t : newColours (representationFamily.proj X BG) ⟶ representationFamily X BG}
  (ht : t ≫ representationFamily.proj X BG =
    pullback.snd _ _ ≫ nerveMap LabelledOperator.coloursLast)
  (ht' : IsTransportOf (representationFamily.proj X BG) LabelledOperator.coloursIso.hom
    (pullback.snd _ _) (pullback.fst _ _) t)
  {A : SSet.{u + 1}} {q : A ⟶ nerve PlainOperator.{u + 1}} [InnerFibration q]
  {col : A ⟶ representationFamily X BG}
  (Y : ColourEmbedding q (representationFamily.proj X BG) col) {N : SSet.{u + 1}}
  (i : N ⟶ fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0)))

/-- `μ` gives sheaves over the Ran space with the sections of colours of the modules `i`. -/
def HasColourSections (μ : N ⟶ QCoh (ranSpread X BG)) : Prop :=
  AreNaturallyEquivalent
    (μ ≫ underlyingPullback (markedSpread.toSpread X BG (ULift.{u} (Fin 0))) ≫ markedColours X BG 0)
    (i ≫ fibreMap Y.map Y.map_proj _ ≫ fibreMap (SectionFamily.map (toLast ht)
      (pullback.lift_fst _ _ _)) (SectionFamily.map_proj _ _) _)

include ht' in
/-- **Sheaves over the Ran space with the sections of colours of modules** exist, if the universal
colours keep coCartesian edges that identify new labels. -/
theorem exists_ranSheaves
    (hlab : ∀ {b b' : NewLabels.{u + 1} 0} (f : b ⟶ b') (e : (relabelled q) _⦋1⦌),
      (pullback.snd q (nerveMap LabelledOperator.relabel)).app _ e =
        ComposableArrows.mk₁ ((NewLabels.over (PlainOperator.moduleObject 0)).map f) →
      IsCoCartesianEdge (pullback.snd _ _) e →
        IsCoCartesianEdge (pullback.snd _ _) (Y.adjoint.app _ e)) :
    ∃ μ, Y.HasColourSections ht i μ := by
  have hr := isCoCartesianFibration_representationFamily X BG
  obtain ⟨μ, h⟩ := exists_ranSheaves_of_colours ht ht' (V := i ≫ fibreMap Y.map Y.map_proj _)
    fun x a => by
      obtain ⟨b, b', f, rfl⟩ := ComposableArrows.mk₁_surjective a
      have h := Y.isCoCartesianEdge_fibreMap_map hr f (hlab f) i x
      exact h
  exact ⟨μ, (congrArg (AreNaturallyEquivalent _) (Category.assoc _ _ _)).mp h⟩

/-- The module without labels with `m + 1` new ones. -/
abbrev newLabelVertex (m : ℕ) : (fibre (nerveMap LabelledOperator.proj.{u + 1})
    (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{u + 1}) _⦋0⦌ :=
  SectionFamily.fiberVertex (aloneFiber.{u} (Fin.elim0 : Fin 0 → Fin (m + 1)))

section

variable {μ : N ⟶ QCoh (ranSpread X BG)} (hμ : Y.HasColourSections ht i μ) {m : ℕ}
  {V : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (pullback.snd (representationFamily.proj X BG) (nerveMap LabelledOperator.colours))
      ((fibre _ _).ι.app _ (newLabelVertex m))} (hV : InfinityCat.IsEquivalence V)
  (hV' : V ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι)

include ht' hμ hV hV'

omit [InnerFibration q] in
/-- **Restrictions to tuples of points** of the sheaves with the sections of colours of modules are
the values of these sections. -/
theorem areNaturallyEquivalent_spreadRange :
    AreNaturallyEquivalent ((μ ≫ underlyingPullback (spreadRange X BG (Labels.{u} m))) ≫ V)
      (i ≫ fibreMap Y.map Y.map_proj _ ≫ SectionFamily.fibreValue (newLabelVertex m)) := by
  have hr := isCoCartesianFibration_representationFamily X BG
  have := hr.1
  let l : Fin 0 → Fin (m + 1) := Fin.elim0
  obtain ⟨E, hE, hE'⟩ := exists_isEquivalence_labelColours l X BG
  have hL : toLast ht ≫ pullback.fst _ _ = pullback.snd _ _ := pullback.lift_fst _ _ _
  let F := InfinityCat.fibreMap (toLast ht) hL ((fibre _ _).ι.app _ (newLabelVertex m))
  -- the new colour first and last
  have hVE : AreNaturallyEquivalent E (V ≫ F) := by
    have h₀ := areNaturallyEquivalentOver_labelColours ht ht' l (v := V ≫ (fibre _ _).ι)
      ((Category.assoc _ _ _).trans ((congrArg (V ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _)))
      ((Category.assoc _ _ _).trans hV')
    have e : (V ≫ F) ≫ (fibre _ _).ι = (V ≫ (fibre _ _).ι) ≫ toLast ht :=
      (Category.assoc _ _ _).trans ((congrArg (V ≫ ·) (Straightening.fibreMap_ι _ _ _)).trans
        (Category.assoc _ _ _).symm)
    exact areNaturallyEquivalent_of_fibre ((congrArg₂ (AreNaturallyEquivalentOver _) hE' e).mpr h₀)
  have e₁ : (μ ≫ underlyingPullback (markedSpread.toSpread X BG (ULift.{u} (Fin 0))) ≫
      markedColours X BG 0) ≫ SectionFamily.fibreValue (newLabelVertex m) =
        (μ ≫ underlyingPullback (spreadRange X BG (Labels.{u} m))) ≫ E := by
    have w : spreadMarked X BG (labelsUnder l) ≫ markedSpread.toSpread X BG (ULift.{u} (Fin 0)) =
        spreadRange X BG (Labels.{u} m) := markedSpread.lift_toSpread _ _ _
    refine (Category.assoc _ _ _).trans ((congrArg (μ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (markedColours_value l hE')).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ E)
        ((underlyingPullback_comp _ _).symm.trans (congrArg underlyingPullback w)))))
  have e₂ : (i ≫ fibreMap Y.map Y.map_proj _ ≫ fibreMap (SectionFamily.map (toLast ht) hL)
      (SectionFamily.map_proj _ _) _) ≫ SectionFamily.fibreValue (newLabelVertex m) =
        (i ≫ fibreMap Y.map Y.map_proj _ ≫ SectionFamily.fibreValue (newLabelVertex m)) ≫ F := by
    refine (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (SectionFamily.fibreMap_map_fibreValue hL _)).trans (Category.assoc _ _ _).symm)
  have := hE.1
  have hQ := hE.2.1
  have : Quasicategory (fibre (pullback.fst (nerveMap LabelledOperator.coloursLast.{u + 1})
    (representationFamily.proj X BG)) ((fibre _ _).ι.app _ (newLabelVertex.{u} m)) :
      SSet.{u + 1}) := hQ
  have := hV.2.1
  have hF : IsEquivalence F := .of_comp_left hV (hE.of_areNaturallyEquivalent hVE)
  have h₁ := hμ.comp_right (SectionFamily.fibreValue (newLabelVertex m))
  rw [e₁, e₂] at h₁
  have h₂ := hVE.comp_left (μ ≫ underlyingPullback (spreadRange X BG (Labels.{u} m)))
  exact hF.cancel_right ((congrArg (AreNaturallyEquivalent · _) (Category.assoc _ _ _)).mpr
    (h₂.symm.trans h₁))

/-- **The right adjoint to the action of colours** gives the restrictions to tuples of points of the
sheaves with the sections of colours of modules. -/
theorem exists_adjoint_ranSheaves :
    ∃ R : (fibre (pullback.snd q (nerveMap LabelledOperator.relabel))
        ((fibre _ _).ι.app _ (newLabelVertex m)) : SSet.{u + 1}) ⟶
          QCoh (spreadPrestack X BG (Labels.{u} m)),
      Nonempty ((hoFunctor.map (V ≫ InfinityCat.fibreMap Y.orbit Y.orbit_comp _)).toFunctor ⊣
        (hoFunctor.map R).toFunctor) ∧
      AreNaturallyEquivalent (μ ≫ underlyingPullback (spreadRange X BG (Labels.{u} m)))
        (i ≫ SectionFamily.pairValue (newLabelVertex m) Y.restrict Y.restrict_comp ≫ R) := by
  have := (isCoCartesianFibration_representationFamily X BG).1
  have := hV.1
  have := hV.2.1
  obtain ⟨R, a, h⟩ := Y.exists_adjoint_fibreValue (newLabelVertex m) hV
  exact ⟨R, a, hV.cancel_right ((areNaturallyEquivalent_spreadRange ht ht' Y i hμ hV hV').trans
    (h.comp_left i).symm)⟩

end

end SatakeTheory.ColourEmbedding

end
