import Canon.Lemmas.SatakeTheory.Existence.Proofs.ColourPullback

/-!
# The half twist along an operator with one input

The chains over an operation with one input change their signs at this input, and transport to the
input and to the output takes this change to the changes of sign there.  So when these transports
are equivalences, a sheaf is half-twisted at the output exactly when it is at the input.

## Main definitions and results

* `SatakeTheory.LocalHecke.inputCentre`: the change of signs at an input.
* `SatakeTheory.LocalHecke.isHalfTwistedAt_iff_of_pullbacks`: the half twist at the input and at the
  output.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke InfinityCat.MarkedPair
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq dmodPullback)
open LanglandsTheory.Sections (positionPoints)

namespace SatakeTheory.LocalHecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

section Centre

variable {ρ σ : FactorisationOperation.{u + 1}} {a : Fin ρ.src.index.card}
  (ha : (ρ.src.colour a).isHecke = true)

/-- The change of the signs of the roots at an input of an operation. -/
def inputCentre : (localFibre hL ρ).baseCenter :=
  fibreSign (RootedChainPoint.toBase k H X) (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) (fun b => markNeg b.1 a)
    (fun b => toBase_map_markNeg b.1 a) fun φ => markNeg_fibre_naturality a ha φ

theorem inputCentre_mul_self : inputCentre hL ha * inputCentre hL ha = 1 :=
  Subtype.ext (NatTrans.ext (funext fun b => Functor.Fiber.hom_ext (markNeg_comp_self b.1 a)))

/-- Transport takes it to the change of the signs at the image of the input. -/
theorem localTransport_map_inputCentre (o : ρ ⟶ σ) {b : Fin σ.src.index.card}
    (hb : (σ.src.colour b).isHecke = true) (h : o.pre.index a = some b)
    (P : (localFibre hL ρ).obj) : (localTransport hL o).map ((inputCentre hL ha).1.app P) =
      (inputCentre hL hb).1.app ((localTransport hL o).obj P) :=
  Functor.Fiber.hom_ext (transport_map_fibreEnd (hfac := existsUnique_factor_of_leftFibrations hL) o
    P _ (toBase_map_markNeg P.1 a) _ (toBase_map_markNeg _ b) (markNeg_transportHom hL o ha h P))

/-- **Crystals negated at an input** pull back to such crystals and to no others, when transport of
chains is an equivalence. -/
theorem forall_isNegatedBy_dmodPullback_iff [CharZero k] {o : ρ ⟶ σ}
    (ho : ∀ R : CommAlgCat.{u} k, IsReduced R → (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (localTransport hL o) R)).IsEquivalence)
    {b : Fin σ.src.index.card} (hb : (σ.src.colour b).isHecke = true) (h : o.pre.index a = some b)
    (N : (Prestack.QCoh (localFibre hL σ).deRham : SSet.{u + 1}) _⦋0⦌) :
    (∀ e ∈ automorphismLoops (inputCentre hL ha).1.app, Prestack.IsNegatedBy _
        ((dmodPullback (localTransport hL o)).app _ N) e) ↔
      ∀ e ∈ automorphismLoops (inputCentre hL hb).1.app, Prestack.IsNegatedBy _ N e :=
  ModuleFibre.isNegatedBy_underlyingPullback_iff ho _ _ (inputCentre_mul_self hL ha)
    (inputCentre_mul_self hL hb) (localTransport_map_inputCentre hL ha o hb h) N

end Centre

/-- Equivalent crystals are negated together by the loops of an involution. -/
theorem forall_isNegatedBy_of_isInvertibleEdge [CharZero k] {Z : ClassicalPrestack k}
    {β : Z.baseCenter} (hβ : β * β = 1) {F G : (Prestack.QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌}
    (h : ∃ e : Edge F G, IsInvertibleEdge e)
    (hF : ∀ l ∈ automorphismLoops β.1.app, Prestack.IsNegatedBy Z.deRham F l) :
    ∀ l ∈ automorphismLoops β.1.app, Prestack.IsNegatedBy Z.deRham G l := fun l hl => by
  have := (Prestack.isStableCategory_qcoh Z.deRham).quasicategory
  obtain ⟨e, he⟩ := h
  refine Prestack.IsNegatedBy.of_isInvertibleEdge e ((isInvertibleEdge_iff_edge _).1 he) ?_
    (hF l hl)
  exact (congrArg ((Prestack.dgPoints Z.deRham : SSet.{u + 1}).δ 0)
    (exists_eq_pointLoop _ _ hβ hl)).trans
      (MonoidAction.actEdge _ (lift_basePoint_centrePoints _) _ _).tgt_eq

/-- A loop that changes the sign of a root lies over an operation with output of Hecke kind. -/
theorem isHecke_of_isNegationLoop {ρ : FactorisationOperation.{u + 1}} [CharZero k]
    {e : (operationPoints (localOperations k H X) ρ) _⦋1⦌}
    (he : IsNegationLoop ((pullback.snd _ (localOperations k H X)).app _ e)) :
    (FactorisationOperation.colour ρ).isHecke = true := by
  obtain ⟨-, -, A, f, ⟨⟨D⟩, -⟩, hA⟩ := he
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := reducedChains (k := k)) (g := nerveMap (RootedChainPoint.toBase k H X))) (op ⦋1⦌))
      ((pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _
        ((pullback.snd _ (localOperations k H X)).app _ e))
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := (SSet.const (nerveEquiv.symm ρ) : Δ[0] ⟶ nerve FactorisationOperation.{u + 1}))
    (g := localOperations k H X)) (op ⦋1⦌)) e
  have hop : A.chain.operation = ρ := by
    refine ((congrArg (fun F : ComposableArrows (RootedChainPoint.{u, u + 1} k H X) 1 =>
      ((RootedChainPoint.toBase k H X).obj (F.obj 0)).1) hA).symm.trans ?_).trans
        (congrArg (fun F : ComposableArrows FactorisationOperation.{u + 1} 1 => F.obj 0) h₂).symm
    exact (congrArg (fun F : ComposableArrows (OperationWithAlgebra k) 1 => (F.obj 0).1) h₁).symm
  exact hop ▸ D.isHecke

variable [CharZero k] {Y W : FactorisationOperad.{u + 1}} {f : Y ⟶ W} {r : Fin Y.index.card}
  {s : Fin W.index.card}

/-- **The half twist at the input and at the output** of an operator agree, when transports of
chains to both are equivalences. -/
theorem isHalfTwistedAt_iff_of_pullbacks
    (hf : positionMap FactorisationOperad.toFinPtd f r = some s)
    (hk : (Y.colour r).isHecke = (W.colour s).isHecke)
    (hI : ∀ R : CommAlgCat.{u} k, IsReduced R → (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (localTransport hL (toInputIdentity hf)) R)).IsEquivalence)
    (hO : ∀ R : CommAlgCat.{u} k, IsReduced R → (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (localTransport hL (toOutputIdentity s f)) R)).IsEquivalence)
    {K : SSet.{u + 1}}
    {N : K ⟶ (Prestack.QCoh (localFibre hL (colourIdentity Y r)).deRham : SSet.{u + 1})}
    {M : K ⟶ (Prestack.QCoh (localFibre hL (colourIdentity W s)).deRham : SSet.{u + 1})}
    (h : AreNaturallyEquivalent (N ≫ dmodPullback (localTransport hL (toInputIdentity hf)))
      (M ≫ dmodPullback (localTransport hL (toOutputIdentity s f)))) (x : K _⦋0⦌)
    {v : (vertexSections (localOperations k H X) (localAlgebras k H X) (moduleFamilyProj k)
      (ComposableArrows.mk₀ Y)) _⦋0⦌}
    (hv : (valueAt _ _ _ _ r).app _ v = (crystalSections hL Y r).app _ (N.app _ x))
    {v' : (vertexSections (localOperations k H X) (localAlgebras k H X) (moduleFamilyProj k)
      (ComposableArrows.mk₀ W)) _⦋0⦌}
    (hv' : (valueAt _ _ _ _ s).app _ v' = (crystalSections hL W s).app _ (M.app _ x)) :
    IsHalfTwistedAt v r ↔ IsHalfTwistedAt v' s := by
  rcases hr : (Y.colour r).isHecke with _ | _
  · exact ⟨fun _ _ he => absurd ((isHecke_of_isNegationLoop he).symm.trans (hk.symm.trans hr))
        (by decide),
      fun _ _ he => absurd ((isHecke_of_isNegationLoop he).symm.trans hr) (by decide)⟩
  have hs := hk.symm.trans hr
  rw [isHalfTwistedAt_iff_isNegatedBy hL (fun R _ => isEquivalence_fiber_id hL _ R) hr
      (colourCentre hL hr) (colourCentre_mul_self hL hr) (fun _ => rfl) v _ hv,
    isHalfTwistedAt_iff_isNegatedBy hL (fun R _ => isEquivalence_fiber_id hL _ R) hs
      (colourCentre hL hs) (colourCentre_mul_self hL hs) (fun _ => rfl) v' _ hv']
  have h₁ := forall_isNegatedBy_dmodPullback_iff hL (ρ := ⟨Y, W, f, s⟩) hr hI hr rfl (N.app _ x)
  have h₂ := forall_isNegatedBy_dmodPullback_iff hL (ρ := ⟨Y, W, f, s⟩) hr hO hs hf (M.app _ x)
  have := (Prestack.isStableCategory_qcoh (localFibre hL ⟨Y, W, f, s⟩).deRham).quasicategory
  refine h₁.symm.trans (Iff.trans ?_ h₂)
  exact ⟨forall_isNegatedBy_of_isInvertibleEdge (inputCentre_mul_self hL _) (h.exists_edge x),
    forall_isNegatedBy_of_isInvertibleEdge (inputCentre_mul_self hL _) (h.symm.exists_edge x)⟩

end SatakeTheory.LocalHecke

end
