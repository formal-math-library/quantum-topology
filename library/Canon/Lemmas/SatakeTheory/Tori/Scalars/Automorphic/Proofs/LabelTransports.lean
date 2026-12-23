import Canon.Lemmas.LanglandsTheory.Tori.ColourInverse
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.KeptScalars
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.ScalarEdges
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SelfTransport

/-!
# Colours and scalars of objects with a further label

Objects of the automorphic family have transports to the operators with a further label of the
module.  Over the operators whose scalars are colours these have the colours of the given objects,
and on the further base colours the constant sheaves of their scalars.

## Main results

* `SatakeTheory.IsTransportOf.back`: transports along a transformation with a retraction.
* `SatakeTheory.isTransportOf_forgetBase`: the colours stay.
* `SatakeTheory.isTransportOf_dropColours`: the scalars become constant sheaves.
-/

universe w u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsTheory LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

/-- Nothing happens when further base colours are added and forgotten. -/
lemma WithBase.add_forget (P : FactorisationOperad.{w}) (s : ℕ) : add P s ≫ forget P s = 𝟙 P := by
  refine factorisation_hom_ext (funext fun a => kept_left a) (fun a b h h' i => ?_)
    fun b j a a' _ _ hlt => ?_
  · obtain rfl : a = b := Option.some_injective _ h'
    exact (FactorisationOperad.compLabel_eq (add P s) (forget P s) rfl (kept_left a) i).trans
      (castLabel_castLabel (colour_left a).symm (colour_left a) i)
  · obtain ⟨-, -, ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩⟩ := hlt
    · exact h.elim
    · exact h.elim

/-- An operator with a further label has the same colours. -/
def sameColours : furtherLabel.{w} ⋙ algebraPart ⟶ algebraPart where
  app X := WithBase.forget X.points 0
  naturality _ _ f := WithBase.comp_forget (Hom.points f) _

lemma toFurtherLabel_comp_sameColours :
    Functor.whiskerRight toFurtherLabel.{w} algebraPart ≫ sameColours = 𝟙 _ :=
  NatTrans.ext (funext fun X => WithBase.add_forget X.points 0)

lemma oldColours_comp_sameColours :
    Functor.whiskerLeft oldColours.{w} ColourPart.forget ≫ sameColours = forgetBase :=
  NatTrans.ext (funext fun X => (Category.assoc _ _ _).trans
    ((_ ≫= WithBase.add_forget X.points 0).trans (Category.comp_id _)))

/-- **A transport along a transformation with a retraction** goes back. -/
theorem IsTransportOf.back {O D : Type w} [Category.{0} O] [Category.{0} D] {K Y : SSet.{w}}
    {q : Y ⟶ nerve O} {F G : D ⥤ O} {t : K ⟶ nerve D} {s e : K ⟶ Y}
    (hq : IsCoCartesianFibration q) {α : F ⟶ G} {β : G ⟶ F} (h : IsTransportOf q α t s e)
    (hαβ : α ≫ β = 𝟙 F) : IsTransportOf q β t e s := by
  obtain ⟨s', hs⟩ := exists_isTransportOf hq β e t h.comp_eq
  have h' := h.comp hq.1 hs
  rw [hαβ] at h'
  exact hs.congr_right hq (CatTransfer.areNaturallyEquivalentOver_symm hq (h'.equivalent_of_id hq))

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}

include hH in
/-- The colours of coCartesian edges of the automorphic family are such edges of all crystals. -/
theorem isCoCartesianEdge_keepColours_ι {e : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) _⦋1⦌}
    (he : IsCoCartesianEdge (globalAutomorphicFamily.proj χ hχ) e) :
    IsCoCartesianEdge (localHeckeProj k H X) ((globalAutomorphicFamily.keepColours χ hχ ≫
      (automorphicFamily k H X).ι).app _ e) :=
  (isCoCartesianEdge_iff_isLocallyCoCartesianEdge (isCoCartesianFibration_localHeckeSheaves hH)
    _).2 (isLocallyCoCartesianEdge_of_fillsHornsOverEdge (fillsHornsOverEdge_of_isUniversalEdge
      (leftFibrations_localOperations (leftFibrations_chains (X := X) hH).1)
        (isUniversalEdge_of_isLocallyCoCartesianEdge_of_reductive hH
          (isLocallyCoCartesianEdge_keepColours χ hχ e he))))

variable (d : ColourPoints χ hχ)
  {T : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) ⟶ (globalAutomorphicFamily χ hχ : SSet)}
  (hT : IsTransportOf (globalAutomorphicFamily.proj χ hχ) toFurtherLabel
    (globalAutomorphicFamily.proj χ hχ) (𝟙 _) T)
  {f : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) ⟶
    pullback (nerveMap furtherLabel) (correspondenceFamily.proj (globalOperations χ hχ)
      (globalAlgebras χ hχ) (moduleFamilyProj k))}
  (hf : f ≫ pullback.fst _ _ = globalAutomorphicFamily.proj χ hχ)
  (hf' : f ≫ pullback.snd _ _ = T ≫ (globalAutomorphicFamily χ hχ).ι)

include hH hT hf hf'

/-- **The colours stay** when scalars become further base colours. -/
theorem isTransportOf_forgetBase : IsTransportOf (localHeckeProj k H X) forgetBase
    (globalAutomorphicFamily.proj χ hχ) ((f ≫ d.family) ≫ globalHeckeSheaves.keepColours χ hχ)
    (globalAutomorphicFamily.keepColours χ hχ ≫ (automorphicFamily k H X).ι) := by
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have h₁ := (isTransportOf_keepColours hH d).comp_left f
  rw [hf, reassoc_of% hf'] at h₁
  have h₂ := hT.comp_right (A := algebraPart) (q' := localHeckeProj k H X)
    (g := globalAutomorphicFamily.keepColours χ hχ ≫ (automorphicFamily k H X).ι) rfl
    fun _ => isCoCartesianEdge_keepColours_ι hH
  have h₃ := h₁.comp hq.1 (h₂.back hq toFurtherLabel_comp_sameColours)
  rw [oldColours_comp_sameColours] at h₃
  exact h₃

/-- **The scalars become constant sheaves** on the further base colours. -/
theorem isTransportOf_dropColours : IsTransportOf (localHeckeProj k H X) dropColours
    (globalAutomorphicFamily.proj χ hχ) ((f ≫ d.family) ≫ globalHeckeSheaves.keepColours χ hχ)
    (globalAutomorphicFamily.keepScalars χ hχ ≫ constantTuples X ≫ automorphicPullback H X) := by
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have h₁ := (isTransportOf_keepScalars hH d).comp_left f
  rw [hf, reassoc_of% hf'] at h₁
  have h₂ := hT.comp_right (A := scalarPart) (q' := scalarFamily.proj k)
    (g := globalAutomorphicFamily.keepScalars χ hχ) rfl
    fun _ => isCoCartesianEdge_keepScalars hH χ hχ
  have e : Functor.whiskerRight toFurtherLabel.{u + 1} scalarPart = 𝟙 scalarPart :=
    NatTrans.ext (funext fun X => MarkedFin.collapse.map_id X.scalars)
  have h₃ : IsTransportOf (scalarFamily.proj k) (𝟙 scalarPart) _ _ _ := e ▸ h₂
  have := hq.1
  exact h₁.congr_right hq (CatTransfer.areNaturallyEquivalentOver_symm hq
    (areNaturallyEquivalentOver_comp_base (r := localHeckeProj k H X)
      (m := nerveMap constantColours) (constantTuples X ≫ automorphicPullback H X) rfl
        (h₃.equivalent_of_id (isCoCartesianFibration_scalarFamily k))))

end SatakeTheory

end
