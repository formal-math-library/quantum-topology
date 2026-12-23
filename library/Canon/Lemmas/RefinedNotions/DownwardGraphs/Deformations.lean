/-
Deformations and presentations of ribbon graphs whose downward bands stand for their colours.
-/
import Canon.CGP.SurgeryInvariant.Downward
import Canon.Lemmas.RefinedNotions.DownwardGraphs.Reversed

/-!
# Deformations of ribbon graphs and of the reversed graphs

When all bands of the ribbon graphs of the cube are reversed, deformations become deformations.  So
an expression in elementary graphs presents a graph whose downward bands stand for their colours
exactly when it presents the reversed graph, and the two graphs have one renormalised invariant.

## Main results

* `RefinedNotions.DownwardDiagram.isDeformableTo_reversed_iff`: deformations.
* `RefinedNotions.isDownwardPresentation_iff`: presentations.
* `RefinedNotions.isDownwardRenormalizedValue_iff`: the renormalised invariant.
-/

universe v u v' u'

open CategoryTheory MonoidalCategory Set RibbonGraphB CGP.ReversedRibbons QuantumGroup UnrolledSl2
open scoped ContDiff

noncomputable section

namespace RefinedNotions

section ReverseWith

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [RightRigidCategory K]
  {L : Type u'} [Category.{v'} L] [MonoidalCategory L] [RightRigidCategory L]
  {T T' : Diagram (Boundary.empty : Boundary K) Boundary.empty}

/-- The data of a reversed diagram with new colours. -/
theorem data_reverseWith {x : Σ Γ : RibbonGraphB, Γ.Colouring K ×
      (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) × (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) ×
        (Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ)} (h : T.data = x)
    {k : (reverseGraph T.graph).Colouring L} {k' : (reverseGraph x.1).Colouring L}
    (hk : (⟨T.graph, k⟩ : Σ Γ, (reverseGraph Γ).Colouring L) = ⟨x.1, k'⟩) :
    (reverseWith T k).data = ⟨reverseGraph x.1, k',
      fun r s => x.2.2.1 r (flipParam (x.1.annular r) s),
      fun r s => x.2.2.2.1 r (flipParam (x.1.annular r) s), x.2.2.2.2⟩ := by
  subst h
  obtain rfl := eq_of_heq (Sigma.mk.inj hk).2
  rfl

/-- A deformation step, with all bands reversed and with new colours. -/
theorem isDeformationStep_reverseWith (h : T.IsDeformationStep T')
    {k : (reverseGraph T.graph).Colouring L} {k' : (reverseGraph T'.graph).Colouring L}
    (hk : (⟨T.graph, k⟩ : Σ Γ, (reverseGraph Γ).Colouring L) = ⟨T'.graph, k'⟩) :
    (reverseWith T k).IsDeformationStep (reverseWith T' k') := by
  obtain ⟨γ, ν, κ, hγ, hν, hκ, hS, h0, h1⟩ := h
  have hs (f : Bool) : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, flipParam f p.2) :=
    contDiff_fst.prodMk ((contDiff_flipParam f).comp contDiff_snd)
  have hm (f : Bool) : MapsTo (fun p : ℝ × ℝ => (p.1, flipParam f p.2)) (Icc (0 : ℝ) 1 ×ˢ univ)
      (Icc (0 : ℝ) 1 ×ˢ univ) := fun p hp => ⟨hp.1, mem_univ _⟩
  refine ⟨fun r p => γ r (p.1, flipParam (T.graph.annular r) p.2),
    fun r p => ν r (p.1, flipParam (T.graph.annular r) p.2), κ,
    fun r => (hγ r).comp (hs _).contDiffOn (hm _), fun r => (hν r).comp (hs _).contDiffOn (hm _),
    hκ, fun t ht => ?_, data_reverseWith h0 rfl, data_reverseWith h1 hk.symm⟩
  obtain ⟨S, hSt⟩ := hS t ht
  obtain ⟨kS, hkS⟩ : ∃ kS : (reverseGraph S.graph).Colouring L,
      (⟨S.graph, kS⟩ : Σ Γ, (reverseGraph Γ).Colouring L) = ⟨T.graph, k⟩ := by
    have hg : S.graph = T.graph := congrArg Sigma.fst hSt
    rw [hg]
    exact ⟨k, rfl⟩
  exact ⟨reverseWith S kS, data_reverseWith hSt hkS⟩

end ReverseWith

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace DownwardDiagram

variable {Λ Λ' : DownwardDiagram C} {D D' : Diagram (Boundary.empty : Boundary C) Boundary.empty}

/-- Reversing all bands twice. -/
theorem figure_ofReversed_reversed : (ofReversed Λ.reversed).figure = Λ.figure := by
  rw [figure_ofReversed, figure_reversed]
  exact Prod.ext (by simp [image_image]) rfl

/-- A deformation, with all bands reversed. -/
theorem IsDeformableTo.reversed (h : Λ.IsDeformableTo Λ') :
    Λ.reversed.IsDeformableTo Λ'.reversed := by
  induction h with
  | rel Λ Λ' h =>
    exact .rel _ _ (h.imp (fun h => by rw [figure_reversed, figure_reversed, h]) fun h =>
      isDeformationStep_reverseWith h.1 (congrArg
        (fun x : Σ Γ, DownwardColouring C Γ => (⟨x.1, x.2.reversed⟩ :
          Σ Γ, (reverseGraph Γ).Colouring C)) h.2))
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A deformation, with all bands reversed back. -/
theorem isDeformableTo_ofReversed (h : D.IsDeformableTo D') :
    (ofReversed D).IsDeformableTo (ofReversed D') := by
  induction h with
  | rel D D' h =>
    refine .rel _ _ (h.imp (fun h => by rw [figure_ofReversed, figure_ofReversed, h]) fun h => ?_)
    have e : (⟨D.graph, D.colouring⟩ : Σ Γ : RibbonGraphB, Γ.Colouring C) =
        ⟨D'.graph, D'.colouring⟩ := by
      obtain ⟨γ, ν, κ, -, -, -, -, -, h1⟩ := h
      exact (congrArg (fun x : Σ Γ : RibbonGraphB, Γ.Colouring C ×
        (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) × (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) ×
          (Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ) => (⟨x.1, x.2.1⟩ :
            Σ Γ : RibbonGraphB, Γ.Colouring C)) h1).symm
    exact ⟨isDeformationStep_reverseWith h (congrArg
      (fun x : Σ Γ : RibbonGraphB, Γ.Colouring C => (⟨x.1, ⟨fun _ => default, fun _ => default⟩⟩ :
        Σ Γ, (reverseGraph Γ).Colouring Blank)) e), congrArg
      (fun x : Σ Γ : RibbonGraphB, Γ.Colouring C => (⟨reverseGraph x.1, ⟨x.2.ribbon, fun k =>
        eqToHom (tensorList_reversed x.1 x.2.ribbon k false) ≫ x.2.coupon k ≫
          eqToHom (tensorList_reversed x.1 x.2.ribbon k true).symm⟩⟩ :
            Σ Γ, DownwardColouring C Γ)) e⟩
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- **Deformations.**  A graph can be deformed into another exactly when the reversed graphs can. -/
theorem isDeformableTo_reversed_iff :
    Λ.reversed.IsDeformableTo Λ'.reversed ↔ Λ.IsDeformableTo Λ' :=
  ⟨fun h => .trans _ _ _ (.rel _ _ (Or.inl figure_ofReversed_reversed.symm))
    (.trans _ _ _ (isDeformableTo_ofReversed h) (.rel _ _ (Or.inl figure_ofReversed_reversed))),
    IsDeformableTo.reversed⟩

end DownwardDiagram

open DownwardDiagram

/-- **Presentations.**  An expression presents a graph, with downward strands for the colours,
exactly when it presents the reversed graph. -/
theorem isDownwardPresentation_iff {Λ : DownwardDiagram C}
    {E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit} :
    IsDownwardPresentation Λ E ↔ Λ.reversed.IsPresentedBy E := by
  constructor
  · rintro ⟨D, hD, h⟩
    refine ⟨D.reversed, ?_, h.reversed⟩
    rw [figure_reversed, hD]
    exact Prod.ext (by simp [image_image]) rfl
  · rintro ⟨D, hD, h⟩
    exact ⟨ofReversed D, by rw [figure_ofReversed, hD],
      .trans _ _ _ (isDeformableTo_ofReversed h) (.rel _ _ (Or.inl figure_ofReversed_reversed))⟩

/-- **The renormalised invariant** of a graph whose downward bands stand for their colours is that
of the reversed graph. -/
theorem isDownwardRenormalizedValue_iff {r : ℕ} [NeZero r] {Λ : DownwardDiagram (WeightModuleB r)}
    {x : ℂ} : IsDownwardRenormalizedValue r Λ x ↔ CGP.IsRenormalizedValue r Λ.reversed x := by
  simp only [IsDownwardRenormalizedValue, CGP.IsRenormalizedValue, isDownwardPresentation_iff]

end RefinedNotions
