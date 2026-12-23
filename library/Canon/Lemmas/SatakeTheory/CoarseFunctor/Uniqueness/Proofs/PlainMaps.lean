import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.FamilyMap
import Canon.Lemmas.SatakeTheory.Tori.Scalars.FullTransports

/-!
# The part without scalars of a map of families

A map of families over the operators of Hecke actions that keeps the values of operations and
colimits restricts to such a map of the parts without scalars.

See more: Lurie, *Higher topos theory*, Proposition 2.4.1.3.

## Main results

* `SatakeTheory.CoarseFunctor.exists_plainMap`: the map of the parts without scalars.
* `SatakeTheory.CoarseFunctor.areNaturallyEquivalent_of_isFullyFaithful`: fully faithful functors
  reflect natural equivalences.
-/

universe v w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory Limits InfinityCat LanglandsStatement

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- **The part without scalars of a map of families.** -/
theorem exists_plainMap {A B : SSet.{w}} {QA : A ⟶ nerve HeckeActionOperad.{w}}
    {QB : B ⟶ nerve HeckeActionOperad.{w}} (hA : IsCoCartesianFibration QA)
    (hB : IsCoCartesianFibration QB) {Φ : A ⟶ B} (h : Φ ≫ QB = QA)
    (hl : PreservesLocallyCoCartesianEdges QA QB Φ)
    (hc : ∀ s, SSet.PreservesSmallColimits.{v} (InfinityCat.fibreMap Φ h s)) :
    ∃ (Ψ : plainPart QA ⟶ plainPart QB) (hΨ : Ψ ≫ plainProj QB = plainProj QA),
      Ψ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ Φ ∧
      (∀ e, IsCoCartesianEdge (plainProj QA) e → IsCoCartesianEdge (plainProj QB) (Ψ.app _ e)) ∧
      ∀ s, SSet.PreservesSmallColimits.{v} (InfinityCat.fibreMap Ψ hΨ s) := by
  have sA := IsPullback.of_hasPullback QA (nerveMap PlainOperator.toHecke)
  have sB := IsPullback.of_hasPullback QB (nerveMap PlainOperator.toHecke)
  let Ψ : plainPart QA ⟶ plainPart QB := sB.lift (pullback.fst _ _ ≫ Φ) (pullback.snd _ _)
    (by rw [Category.assoc, h, pullback.condition])
  have hΨ : Ψ ≫ plainProj QB = plainProj QA := sB.lift_snd _ _ _
  have hΨ' : Ψ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ Φ := sB.lift_fst _ _ _
  refine ⟨Ψ, hΨ, hΨ', fun e he => ?_, fun s => ?_⟩
  · refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback hB sB _).1 ?_
    have h₁ := hl _ ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge hA _).1
      ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hA sA e).2 he))
    have h₂ : (pullback.fst QB (nerveMap PlainOperator.toHecke)).app _ (Ψ.app _ e) =
        Φ.app _ ((pullback.fst QA (nerveMap PlainOperator.toHecke)).app _ e) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hΨ' (op ⦋1⦌)) e
    exact h₂ ▸ (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hB _).2 h₁
  · obtain ⟨a, ha⟩ := exists_fibre_iso_of_isPullback sA (s := s) rfl
    obtain ⟨b, hb⟩ := exists_fibre_iso_of_isPullback sB (s := s) rfl
    have := hA.1
    have := hB.1
    have := quasicategory_fibre QA ((nerveMap PlainOperator.toHecke).app _ s)
    have := quasicategory_fibre QB ((nerveMap PlainOperator.toHecke).app _ s)
    have := quasicategory_of_iso a.symm
    have := quasicategory_of_iso b.symm
    have e : InfinityCat.fibreMap Ψ hΨ s = a.hom ≫ InfinityCat.fibreMap Φ h _ ≫ b.inv := by
      rw [← Category.assoc, Iso.eq_comp_inv, ← cancel_mono (fibre QB _).ι]
      have h₁ : InfinityCat.fibreMap Ψ hΨ s ≫ (fibre _ s).ι = (fibre _ s).ι ≫ Ψ :=
        Subcomplex.lift_ι _ _
      have h₂ : InfinityCat.fibreMap Φ h ((nerveMap PlainOperator.toHecke).app _ s) ≫
        (fibre QB _).ι = (fibre QA _).ι ≫ Φ := Subcomplex.lift_ι _ _
      rw [Category.assoc, hb, reassoc_of% h₁, hΨ', Category.assoc, h₂, reassoc_of% ha]
    rw [e]
    exact PresentableObj.preservesSmallColimits_comp
      (isEquivalence_of_isIso a.hom).preservesSmallColimits
      (PresentableObj.preservesSmallColimits_comp (hc _)
        (isEquivalence_of_isIso b.inv).preservesSmallColimits)

/-- **Fully faithful functors reflect natural equivalences.** -/
theorem areNaturallyEquivalent_of_isFullyFaithful {A B K : SSet.{w}} [Quasicategory A]
    [Quasicategory B] {F : A ⟶ B} (hF : InfinityCat.IsFullyFaithful F) {f g : K ⟶ A}
    (h : AreNaturallyEquivalent (f ≫ F) (g ≫ F)) : AreNaturallyEquivalent f g := by
  let P : Set (B _⦋0⦌) := {b | ∃ a, ∃ e : Edge (F.app _ a) b, InfinityCat.IsInvertibleEdge e}
  let F' : A ⟶ (InfinityCat.fullSubcomplex B P : SSet.{w}) := Subcomplex.lift F
    (InfinityCat.range_le_fullSubcomplex F fun a => ⟨a, Edge.id _, isInvertibleEdge_id _⟩)
  have hι : F' ≫ (InfinityCat.fullSubcomplex B P).ι = F := Subcomplex.lift_ι _ _
  have := InfinityCat.quasicategory_fullSubcomplex P
  obtain ⟨-, -, r, hr, -⟩ := isEquivalence_of_isFullyFaithful_of_essSurj (F := F')
    (isFullyFaithful_of_comp_fullInclusion (isFullInclusion_infinityCat_fullSubcomplex P)
      (hι.symm ▸ ((FoundationalLemmas.FullyFaithful.isFullyFaithful_iff_infinityCat _).2
        hF))).toInfinityCat fun v => by
      obtain ⟨a, e, he⟩ := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 v.2
      let e' : Edge (X := (InfinityCat.fullSubcomplex B P : SSet.{w})) (F'.app _ a) v :=
        Edge.mk ⟨e.edge, mem_fullSubcomplex_of_edge e ⟨a, Edge.id _, isInvertibleEdge_id _⟩
          ⟨a, e, he⟩⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
      exact ⟨a, e', isInvertibleEdge_of_edge_eq (f := Edge.mk' e'.edge) rfl
        (isInvertibleEdge_fullSubcomplex _ (isInvertibleEdge_of_edge_eq (f := e) rfl he))⟩
  obtain ⟨H, h₀, h₁, hH⟩ := h
  obtain ⟨G, rfl, g₀, g₁⟩ := exists_lift_fullSubcomplex (s := f ≫ F') (e := g ≫ F')
    (h₀.trans (by rw [Category.assoc, hι])) (h₁.trans (by rw [Category.assoc, hι]))
  have e : AreNaturallyEquivalent (f ≫ F') (g ≫ F') :=
    ⟨G, g₀, g₁, fun k => isInvertibleEdge_fullSubcomplex _ (hH k)⟩
  have h₂ := hr.comp_left f
  have h₃ := hr.comp_left g
  have h₄ := e.comp_right r
  simp only [Category.assoc, Category.comp_id] at h₂ h₃ h₄
  exact h₂.trans (h₄.trans h₃.symm)

end SatakeTheory.CoarseFunctor

end
