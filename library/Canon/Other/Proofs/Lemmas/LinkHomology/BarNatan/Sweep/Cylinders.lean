import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.SpannedSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.Identification
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.ExtendedSpanned

/-!
# Surfaces carried along cylinders

Cylinders along maps of points that keep the circles carry a surface of linked points to that of
the corresponding links.

## Main results

* `LinkHomology.pointSurface_comp_eq_comp`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory
open VirtualTangleDiagram (ofLinkDiagram)

variable (k : Type*) [CommRing k] {D D' E E' : LinkDiagram}
  (hD : (ofLinkDiagram D).IsPlanar) (hD' : (ofLinkDiagram D').IsPlanar)
  (hE : (ofLinkDiagram E).IsPlanar) (hE' : (ofLinkDiagram E').IsPlanar)
  {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
  {C : Finset (Fin E.numCrossings)} {C' : Finset (Fin E'.numCrossings)}
  {φ : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram}
  {ψ : MarkedPoint E.toUnorientedDiagram → MarkedPoint E'.toUnorientedDiagram}
  {R : MarkedPoint D.toUnorientedDiagram → MarkedPoint E.toUnorientedDiagram → Prop}
  {R' : MarkedPoint D'.toUnorientedDiagram → MarkedPoint E'.toUnorientedDiagram → Prop}

/-- If cylinders carry the links of one surface to those of another, they commute with the two
surfaces. -/
theorem pointSurface_comp_eq_comp (hφ : CirclesAgree φ B B') (hφs : φ.Surjective)
    (hψ : CirclesAgree ψ C C') (hψs : ψ.Surjective)
    (h : ∀ p q, R p q → ∃ p' q', R' p' q' ∧ markedCircle p' B' = markedCircle (φ p) B' ∧
      markedCircle q' C' = markedCircle (ψ q) C')
    (h' : ∀ p' q', R' p' q' → ∃ p q, R p q ∧ markedCircle (φ p) B' = markedCircle p' B' ∧
      markedCircle (ψ q) C' = markedCircle q' C') :
    pointSurface k hD hD' B B' (fun p q => q = φ p) ≫ pointSurface k hD' hE' B' C' R' =
      pointSurface k hD hE B C R ≫ pointSurface k hE hE' C C' fun p q => q = ψ p := by
  obtain ⟨e, he⟩ := exists_circleEquiv_of_agree hD hD' hφ fun q =>
    ⟨_, congrArg (markedCircle · B') (Function.surjInv_eq hφs q).symm⟩
  obtain ⟨f, hf⟩ := exists_circleEquiv_of_agree hE hE' hψ fun q =>
    ⟨_, congrArg (markedCircle · C') (Function.surjInv_eq hψs q).symm⟩
  have hm : ∀ S T : Smoothing 0, S.matching = T.matching := fun S T =>
    PlanarMatching.ext (funext fun x => x.elim (fun i => i.elim0) fun i => i.elim0)
  rw [pointSurface_eq_relabel k hD hD' φ e (hm _ _) he,
    pointSurface_eq_relabel k hE hE' ψ f (hm _ _) hf]
  unfold pointSurface
  refine (UndottedCob.ofCobordism_comp _ _ _ _).trans
    (Eq.trans ?_ (UndottedCob.ofCobordism_comp _ _ _ _).symm)
  congr 1
  refine Cobordism.relabel_comp_eq e _ f _ _ _
    (Cobordism.spanned_components_map _ _ e f (fun X Y => ⟨?_, ?_⟩) _ _ fun a => ?_)
  · rintro ⟨p', q', hR, hp', hq'⟩
    obtain ⟨p, q, hpq, hp, hq⟩ := h' p' q' hR
    refine ⟨p, q, hpq, e.injective ((he p).trans ?_), f.injective ((hf q).trans ?_)⟩
    · exact ((closedCircleOf_eq_iff_markedCircle hD' _ _).2 hp).trans hp'
    · exact ((closedCircleOf_eq_iff_markedCircle hE' _ _).2 hq).trans hq'
  · rintro ⟨p, q, hR, rfl, rfl⟩
    obtain ⟨p', q', hpq, hp, hq⟩ := h p q hR
    exact ⟨p', q', hpq, ((closedCircleOf_eq_iff_markedCircle hD' _ _).2 hp).trans (he p).symm,
      ((closedCircleOf_eq_iff_markedCircle hE' _ _).2 hq).trans (hf q).symm⟩
  · rcases a with X | X | i
    · rfl
    · simp only [atomMap, Sum.map_inr, Sum.map_inl, Sum.elim_inr, Sum.elim_inl]
      refine (Finset.card_eq_zero.2 ?_).trans (Finset.card_eq_zero.2 ?_).symm <;>
        exact Finset.eq_empty_of_forall_notMem fun q hq =>
          Finset.notMem_empty q (Finset.mem_filter.1 hq).1
    · exact i.elim0

end Canon.LinkHomology

end
