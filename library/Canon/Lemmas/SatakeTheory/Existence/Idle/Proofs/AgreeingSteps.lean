import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.AgreeingTransport

/-!
# Chains of two steps with an idle one

The bundles of a chain of two steps before and after an idle step agree, so it is enough that those
of an image do in which this step is seen.

## Main results

* `SatakeTheory.cutsExtend_of_two`, `SatakeTheory.cutsExtend_of_transport`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory
  LanglandsTheory.Hecke LanglandsSpectral SatakeTheory.LocalHecke SSet LanglandsTheory.LoopFamilies
open LanglandsTheory.UnitLocus (CutsExtend)
open LanglandsStatement.FactorisationOperation

namespace SatakeTheory

section Cuts

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {A : ChainPoint.{u, w} X (hopfGroup k H)} {a b : Fin A.operation.src.index.card}

/-- **The bundles of a chain of two steps agree** before and after an idle one. -/
theorem cutsExtend_of_two (hab : Precedes A.operation a b ∨ Precedes A.operation b a)
    (hh : ∀ x ∈ heckeInputs A.operation, x = a ∨ x = b) {D : RootSet A.operation}
    (hD : D.carrier = {b}) (hi : IsIdleRun A D) {n n' : ChainNode A.operation}
    (e : a ∈ n.inputs ↔ a ∈ n'.inputs) : CutsExtend A n n' := by
  have hext {n n' : ChainNode A.operation} (ha : a ∈ n.inputs ↔ a ∈ n'.inputs)
      (hb : b ∈ n.inputs ↔ b ∈ n'.inputs) : CutsExtend A n n' := by
    have key {n n' : ChainNode A.operation} (ha : a ∈ n.inputs → a ∈ n'.inputs)
        (hb : b ∈ n.inputs → b ∈ n'.inputs) : n.inputs ⊆ n'.inputs := fun x hx => by
      obtain rfl | rfl := hh x (n.inputs_subset hx)
      exacts [ha hx, hb hx]
    exact .of_inputs_eq ((key ha.1 hb.1).antisymm (key ha.2 hb.2))
  have hb : b ∈ D.carrier := hD ▸ Set.mem_singleton b
  have hclosed {n : ChainNode A.operation} {x} (h : Relation.TransGen (Precedes A.operation) x b)
      (hn : b ∈ n.inputs) : x ∈ n.inputs := by
    induction h using Relation.TransGen.head_induction_on with
    | single h => exact n.mem_of_precedes _ _ h hn
    | head h _ ih => exact n.mem_of_precedes _ _ h ih
  have key {n n' : ChainNode A.operation} (e : a ∈ n.inputs ↔ a ∈ n'.inputs) (hn : b ∉ n.inputs)
      (hn' : b ∈ n'.inputs) : CutsExtend A n n' := by
    have hmem : a ∈ D.before.inputs ↔ a ∈ n.inputs := by
      refine ⟨fun ⟨_, d, hd, had⟩ => e.2 ?_, fun ha => ⟨fun h => hn ?_, b, hb, .single ?_⟩⟩
      · rw [hD] at hd
        exact hclosed ((show d = b from hd) ▸ had) hn'
      · rw [hD] at h
        exact (show a = b from h) ▸ ha
      · exact hab.resolve_right fun h => hn (n.mem_of_precedes _ _ h ha)
    refine (hext hmem.symm (iff_of_false hn fun h => h.1 hb)).trans
      (((isIdleRun_iff_cutsExtend D).1 hi).trans (hext ⟨fun h => e.1 ?_, fun h =>
        Or.inl (hmem.2 (e.2 h))⟩ (iff_of_true (Or.inr hb) hn')))
    refine h.elim hmem.1 fun h => ?_
    rw [hD] at h
    obtain rfl : a = b := h
    exact e.2 hn'
  by_cases hn : b ∈ n.inputs <;> by_cases hn' : b ∈ n'.inputs
  · exact hext e (iff_of_true hn hn')
  · exact (key e.symm hn' hn).symm
  · exact key e hn hn'
  · exact hext e (iff_of_false hn hn')

end Cuts

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [IsAlgClosed k]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ σ : FactorisationOperation.{u + 1}} {a b : Fin ρ.src.index.card}

/-- **The bundles of a chain of two steps agree** when those of an image do in which the idle step
is seen. -/
theorem cutsExtend_of_transport (hab : Precedes ρ a b ∨ Precedes ρ b a)
    (hh : ∀ x ∈ heckeInputs ρ, x = a ∨ x = b) {D : RootSet ρ} (hD : D.carrier = {b}) {o : ρ ⟶ σ}
    (hD' : ∃ D', RootSet.IsComap o D D') {w : (localFibre hL ρ).obj}
    (hw : (localTransport hL o).obj w ∈ agreeing hL Set.univ) {n n' : ChainNode ρ}
    (e : a ∈ n.inputs ↔ a ∈ n'.inputs) :
    CutsExtend w.1.chain (nodeAt w.2.symm n) (nodeAt w.2.symm n') := by
  obtain ⟨A, rfl⟩ := w
  let t := transportHom (RootedChainPoint.toBase k H X) (exists_isHomLift_of_leftFibrations hL) o
    ⟨A, rfl⟩
  obtain ⟨_, h₂, h₃, e'⟩ := isMapOver_transportHom (exists_isHomLift_of_leftFibrations hL) o
    ⟨A, rfl⟩
  obtain ⟨D', hD'⟩ := exists_isComap_comp_eqToHom hD' h₂.symm (g := t.chain.operation)
    ((congrArg Prod.fst e').trans (Category.id_comp _))
  have hinj : Function.Injective t.chain.map.hom := by
    rw [show t.chain.map = eqToHom h₃ from congrArg Prod.snd e']
    exact (CommAlgCat.algEquivOfIso (eqToIso h₃)).injective
  exact cutsExtend_of_two hab hh hD
    ((isIdleRun_iff_of_injective t.chain hD' hinj).2 ((mem_agreeing_univ_iff hL).1 hw D')) e

end SatakeTheory

end
