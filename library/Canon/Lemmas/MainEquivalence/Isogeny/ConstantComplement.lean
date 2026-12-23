import Canon.Lemmas.MainEquivalence.Isogeny.AdjointRetraction
import Canon.Lemmas.MainEquivalence.Isogeny.DetLinePullback
import Canon.Lemmas.MainEquivalence.Isogeny.DetTransfer
import Canon.Lemmas.MainEquivalence.Isogeny.SectionsRetraction

/-!
# Relative determinants along a map of groups with a constant complement

If the Lie algebra of the second group is the sum of that of the first and of a complement on which
the first group acts trivially, the relative determinants of the runs of chains of modifications are
those of the induced chains.

## Main definitions

* `MainEquivalence.InducedBundles.sectionsRetraction`: the projections of the adjoint sections of
  induced bundles.
* `MainEquivalence.LieRetraction.detTransfer`: the isomorphisms of relative determinants.

## Main results

* `MainEquivalence.HasConstantComplement.nonempty_detTransfer`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral FactorisationOperation

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}

/-- A constant complement of the Lie algebra gives an equivariant retraction with fixed kernel. -/
theorem HasConstantComplement.nonempty_lieRetraction (h : HasConstantComplement φ) :
    Nonempty (LieRetraction φ) := by
  obtain ⟨C, hC, hfix⟩ := h.exists_isCompl
  let e := LinearEquiv.ofInjective (lieMap φ) h.injective
  let q := Submodule.projectionOnto _ C hC
  refine ⟨e.symm.toLinearMap ∘ₗ q, fun ξ => ?_, fun v hv => hfix v ?_⟩
  · have h := Submodule.projectionOnto_apply_left hC (e ξ)
    exact (congrArg e.symm h).trans (e.symm_apply_apply ξ)
  · have h : q v = 0 := e.symm.injective (hv.trans (map_zero _).symm)
    exact (Submodule.projectionOnto_apply_eq_zero_iff hC).1 h

variable (p : LieRetraction φ) {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

namespace InducedBundles

variable {A B : ChainPoint.{u, w} X (hopfGroup k H₁)} (T : InducedBundles φ A)
  (S : InducedBundles φ B)

/-- The induced bundles, without the maps to them. -/
@[reducible] def nodeBundles : NodeBundles H₂ A :=
  ⟨T.torsor, T.restrict, T.restrict_refl, T.restrict_trans⟩

/-- The maps of induced bundles over a map of points. -/
@[reducible] def homOver (f : ChainPoint.Hom A B) :
    NodeBundles.HomOver T.nodeBundles S.nodeBundles f :=
  ⟨mapTorsor T S f, mapTorsor_natural T S f⟩

/-- **The retractions of the adjoint sections of induced bundles.** -/
def sectionsRetraction : SectionsRetraction T.nodeBundles where
  map L n := retractSections (D := A.discOn L) p (T.along (n.around L))
  surjective_map L n := surjective_retractSections p (T.along (n.around L))
  sectionsRestrict_map {L L' n n'} hL h s := pullback_retractSections p (f := A.discOnHom hL)
    (T.along (n.around L)) (T.along (n'.around L')) (A.restrict h) (T.restrict h)
    (T.restrict_along h) s
  mem_agreeing {L n n'} h q hq := by
    have h₁ := pullback_retractSections p
      (f := (ChainNode.discHom A.disjoint (n'.around_le_offPoints L) :
        A.discOn L ⟶ (n'.offPoints L).disc A.points)) (T.along (n.around L))
      (T.along (n'.offPoints L)) (A.restrict h.around_le) (T.restrict h.around_le)
      (T.restrict_along h.around_le) q.1
    have h₂ := pullback_retractSections p
      (f := (ChainNode.discHom A.disjoint (n'.around_le_offPoints L) :
        A.discOn L ⟶ (n'.offPoints L).disc A.points)) (T.along (n'.around L))
      (T.along (n'.offPoints L)) (A.restrict (n'.around_le_offPoints L))
      (T.restrict (n'.around_le_offPoints L)) (T.restrict_along (n'.around_le_offPoints L)) q.2
    exact h₁.trans ((congrArg _ hq).trans h₂.symm)
  exists_snd {L n n'} h s t e := exists_pullback_eq p
      (f := (ChainNode.discHom A.disjoint (n'.around_le_offPoints L) :
        A.discOn L ⟶ (n'.offPoints L).disc A.points)) (T.along (n.around L))
      (T.along (n'.offPoints L)) (A.restrict h.around_le) (T.restrict h.around_le)
      (T.restrict_along h.around_le) (T.along (n'.around L))
      (A.restrict (n'.around_le_offPoints L))
      (T.restrict (n'.around_le_offPoints L)) (T.restrict_along (n'.around_le_offPoints L)) s t e
  exists_fst {L n n'} h t s e :=
    have ⟨t', ht, h⟩ := exists_pullback_eq p
      (f := (ChainNode.discHom A.disjoint (n'.around_le_offPoints L) :
        A.discOn L ⟶ (n'.offPoints L).disc A.points)) (T.along (n'.around L))
      (T.along (n'.offPoints L)) (A.restrict (n'.around_le_offPoints L))
      (T.restrict (n'.around_le_offPoints L)) (T.restrict_along (n'.around_le_offPoints L))
      (T.along (n.around L)) (A.restrict h.around_le) (T.restrict h.around_le)
      (T.restrict_along h.around_le) t s e.symm
    ⟨t', ht, h.symm⟩

/-- Morphisms map the retractions compatibly. -/
theorem pushSections_sectionsRetraction (f : ChainPoint.Hom A B) {L : Set (Label A.operation)}
    {L' : Set (Label B.operation)} {n : ChainNode A.operation} {n' : ChainNode B.operation}
    (h : n.around L ≤ (n'.around L').lift f.operation) (s : T.nodeBundles.chain.SectionsOn L n) :
    ChainPoint.pushSections f h ((sectionsRetraction p T).map L n s) =
      (sectionsRetraction p S).map L' n' (ChainPoint.pushSections (homOver T S f).hom h s) :=
  pullback_retractSections p (T.along (n.around L)) (S.along (n'.around L'))
    (ChainPoint.pushTorsor f h) (ChainPoint.pushTorsor (homOver T S f).hom h)
    ((CommSq.mk (along_mapTorsor T S f _).symm).horiz_comp ⟨T.restrict_along h⟩).w s

end InducedBundles

open InducedBundles

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H₁)]
  [ConnectedSpace (PrimeSpectrum H₂)]

/-- The relative determinants of a chain are those of the induced chain. -/
def LieRetraction.runDet (p : LieRetraction φ) (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {A : ChainPoint.{u, w} X (hopfGroup k H₁)} (T : InducedBundles φ A) (D : RootSet A.operation) :
    A.RunDet D ≃ₗ[A.algebra] T.chain.RunDet D := by
  with_reducible exact (sectionsRetraction p T).runDet hH₁ hH₂ D

/-- **Relative determinants along a map of groups whose Lie algebra has an equivariant
retraction.** -/
def LieRetraction.detTransfer (p : LieRetraction φ) (hH₁ : IsReductive k H₁)
    (hH₂ : IsReductive k H₂) : DetTransfer.{u, w} φ where
  runDet T D := p.runDet hH₁ hH₂ T D
  isRunPushed_iff T S f D D' h ω ω' := by
    delta InducedBundles.map LieRetraction.runDet
    with_reducible_and_instances
      exact (sectionsRetraction p T).isRunPushed_runDet_iff (sectionsRetraction p S) hH₁ hH₂
        (homOver T S f) (pushSections_sectionsRetraction p T S f) h
  isRunComposite_iff T D₁ D₂ D₃ h ω₁ ω₂ ω₃ := by
    delta LieRetraction.runDet
    with_reducible_and_instances
      exact (sectionsRetraction p T).isRunComposite_runDet_iff hH₁ hH₂ h
  isDetLine_pullback := p.isDetLine_pullback

/-- **Relative determinants along a map of groups with a constant complement.** -/
theorem HasConstantComplement.nonempty_detTransfer (h : HasConstantComplement φ)
    (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂) : Nonempty (DetTransfer.{u, w} φ) :=
  h.nonempty_lieRetraction.map fun p => p.detTransfer hH₁ hH₂

end MainEquivalence

end
