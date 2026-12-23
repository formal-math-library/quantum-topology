import Canon.Lemmas.LanglandsTheory.SegalLocal.InputRuns
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.AgreeingCuts
import Canon.Lemmas.SatakeTheory.Existence.Idle.Splits
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.ColourTransport

/-!
# Transport of chains whose bundles agree

The bundles of a chain at all cuts agree exactly when its runs are idle, and as soon as those of
single steps are.  So transport of chains along maps of operations keeps agreement, and the bundles
of a chain agree when those of its images do in which each single step is seen.

## Main results

* `SatakeTheory.isIdleRun_iff_cutsExtend`, `SatakeTheory.cutsExtend_of_forall_isIdleRun`: idle runs;
* `SatakeTheory.transport_mem_agreeing`: transport keeps agreement;
* `SatakeTheory.mem_agreeing_of_forall_isComap`: agreement from that of images;
* `SatakeTheory.mem_agreeing_of_inputs`, `SatakeTheory.mem_agreeing_of_output`: those at the inputs and
  at the output of an operation with one input.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory
  LanglandsTheory.Hecke LanglandsSpectral SatakeTheory.LocalHecke SSet
open LanglandsTheory.UnitLocus (CutsExtend NodesAgree)
open LanglandsStatement.FactorisationOperation

namespace LanglandsTheory.UnitLocus.CutsExtend

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {A : ChainPoint.{u, w} X (hopfGroup k H)}
  {n n' n'' : ChainNode A.operation}

/-- Agreement at cuts is symmetric. -/
theorem symm (h : CutsExtend A n n') : CutsExtend A n' n := by
  obtain ⟨d, hd, h⟩ := h
  obtain ⟨d', hd'⟩ := UnitLocus.exists_discHom A.points (n₀ := aroundAll n' ∅)
    (n₁ := aroundAll n ∅) rfl rfl
  exact ⟨d', hd', h.symm hd d' hd'⟩

/-- Agreement at cuts is transitive. -/
theorem trans (h : CutsExtend A n n') (h' : CutsExtend A n' n'') : CutsExtend A n n'' := by
  obtain ⟨d, hd, h⟩ := h
  obtain ⟨d', hd', h'⟩ := h'
  exact ⟨d' ≫ d, (congrArg₂ (· ≫ ·) hd' hd :).trans (Category.comp_id _), h.trans h' _ rfl⟩

/-- Cuts after the same steps agree. -/
theorem of_inputs_eq (e : n.inputs = n'.inputs) : CutsExtend A n n' :=
  have h : aroundAll n' ∅ ≤ aroundAll n ∅ := le_of_eq (ChainNode.ext rfl rfl e.symm)
  ⟨ChainNode.discHom A.disjoint h, rfl, A.restrict h, A.restrict_trans _ _⟩

/-- Agreement at cuts is agreement around all labels. -/
theorem iff_nodesAgree (h : ChainNode.AgreesOff n n' Set.univ) : CutsExtend A n n' ↔
    NodesAgree A h.around_le (n'.around_le_offPoints Set.univ)
      (𝟙 ((n.around Set.univ).disc A.points)) := by
  refine ⟨fun ⟨d, hd, h'⟩ => h'.mono hd le_rfl le_rfl ?_ _ _ _ rfl, fun h' =>
    ⟨𝟙 _, rfl, h'.mono rfl le_rfl le_rfl ?_ _ _ _ rfl⟩⟩
  all_goals exact ⟨subset_rfl, fun j _ _ => Set.mem_univ j, fun _ _ j _ _ => Set.mem_univ j⟩

end LanglandsTheory.UnitLocus.CutsExtend

namespace SatakeTheory

section Runs

variable {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z} {r : Fin Y.index.card}
  {s : Fin Z.index.card} (hr : InfinityCat.positionMap FactorisationOperad.toFinPtd f r = some s)

/-- The run of an input is the run of its colour. -/
theorem exists_isComap_toInputIdentity
    {D : RootSet (⟨Y, Z, f, s⟩ : FactorisationOperation)} (hD : D.carrier = {r}) :
    ∃ D' : RootSet (colourIdentity Y r), RootSet.IsComap (toInputIdentity hr) D D' := by
  have h := D.subset_heckeInputs (hD ▸ Set.mem_singleton r)
  exact ⟨inputRun (x := r) ⟨h.1, rfl⟩, hD.trans (Set.ext fun a =>
    ⟨fun ha => ⟨ha ▸ h.1, a, ha, rfl, congrArg some ha⟩, fun ⟨_, _, hb, hab, _⟩ =>
      (Option.some_injective _ hab).trans hb⟩)⟩

/-- The run of a single input is the run of the output. -/
theorem exists_isComap_toOutputIdentity (hf : ∀ a, f.index a = some s → a = r)
    (D : RootSet (⟨Y, Z, f, s⟩ : FactorisationOperation)) :
    ∃ D' : RootSet (colourIdentity Z s), RootSet.IsComap (toOutputIdentity s f) D D' := by
  obtain ⟨a, ha⟩ := D.nonempty
  have h := D.subset_heckeInputs ha
  refine ⟨inputRun (x := s) ⟨f.hecke_of_meets h.2 h.1, rfl⟩, Set.ext fun b => ⟨fun hb => ?_,
    fun ⟨_, _, hb, hab, _⟩ => ?_⟩⟩
  · have h' := D.subset_heckeInputs hb
    exact ⟨h'.1, s, rfl, h'.2, rfl⟩
  · exact (hf b (hab.trans (congrArg some hb))).trans (hf a h.2).symm ▸ ha

/-- Runs of a part are runs of an equal one. -/
theorem exists_isComap_comp_eqToHom {ρ σ σ' : FactorisationOperation.{w}} {o : ρ ⟶ σ}
    {D : RootSet ρ} (h : ∃ D' : RootSet σ, RootSet.IsComap o D D') (e : σ = σ') {g : ρ ⟶ σ'}
    (hg : g = o ≫ eqToHom e) : ∃ D' : RootSet σ', RootSet.IsComap g D D' := by
  subst e
  rwa [hg, eqToHom_refl, Category.comp_id]

end Runs

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

section Chains

variable {A : ChainPoint.{u, w} X (hopfGroup k H)}

/-- **A run is idle** when the bundles at the cuts before and after it agree. -/
theorem isIdleRun_iff_cutsExtend (D : RootSet A.operation) :
    IsIdleRun A D ↔ CutsExtend A D.before D.after := by
  have h : ChainNode.AgreesOff D.before D.after Set.univ := fun _ _ j _ _ => Set.mem_univ j
  refine (isIdleRun_iff_nodesAgree (Set.subset_univ _) h ?_ ?_ fun a ha j hj => ⟨a, by_contra
    fun h' => ha ⟨Or.inl, fun h => h.resolve_right h'⟩, hj⟩).trans
      (CutsExtend.iff_nodesAgree h).symm
  all_goals exact ⟨Set.subset_univ _, fun _ hj => hj.elim, fun _ ha => absurd Iff.rfl ha⟩

/-- **The bundles at all cuts agree** when all runs are idle. -/
theorem cutsExtend_of_forall_isIdleRun (h : ∀ D : RootSet A.operation, IsIdleRun A D)
    (n n' : ChainNode A.operation) : CutsExtend A n n' := by
  have key (m : ChainNode A.operation) : CutsExtend A (topNode n.isHecke) m := by
    obtain hm | hm := m.inputs.eq_empty_or_nonempty
    · exact .of_inputs_eq hm.symm
    have hbetween {a b : Fin A.operation.src.index.card}
        (h : Relation.TransGen (Precedes A.operation) a b) (hb : b ∈ m.inputs) : a ∈ m.inputs := by
      induction h using Relation.TransGen.head_induction_on with
      | single h => exact m.mem_of_precedes _ _ h hb
      | head h _ ih => exact m.mem_of_precedes _ _ h ih
    let D : RootSet A.operation := ⟨m.inputs, m.inputs_subset, hm, fun _ hb _ h => hbetween h hb⟩
    have hD : D.before.inputs = ∅ :=
      Set.eq_empty_of_forall_notMem fun a ⟨ha, b, hb, hab⟩ => ha (hbetween hab hb)
    exact (CutsExtend.of_inputs_eq hD.symm).trans (((isIdleRun_iff_cutsExtend D).1 (h D)).trans
      (.of_inputs_eq ((congrArg (· ∪ m.inputs) hD).trans (Set.empty_union _))))
  exact (key n).symm.trans (key n')

/-- **All runs are idle** when those of single steps are. -/
theorem isIdleRun_of_subsingleton
    (h : ∀ D : RootSet A.operation, D.carrier.Subsingleton → IsIdleRun A D)
    (D : RootSet A.operation) : IsIdleRun A D := by
  induction D using runs_induction with
  | h₁ D hD => exact h D hD
  | h₂ h h₁ h₂ => exact h₁.of_isSplit h h₂

end Chains

variable [Algebra.FiniteType k H] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ : FactorisationOperation.{u + 1}} {w : (localFibre hL ρ).obj}

omit [IsAlgClosed k] in
/-- The bundles of a chain in the locus where they agree. -/
theorem cutsExtend_of_mem_agreeing (hw : w ∈ agreeing hL Set.univ)
    (n n' : ChainNode w.1.chain.operation) : CutsExtend w.1.chain n n' := by
  obtain ⟨A, rfl⟩ := w
  exact hw (n, n') trivial

/-- **The bundles of a chain all agree** exactly when its runs are idle. -/
theorem mem_agreeing_univ_iff :
    w ∈ agreeing hL Set.univ ↔ ∀ D : RootSet w.1.chain.operation, IsIdleRun w.1.chain D :=
  ⟨fun hw D => (isIdleRun_iff_cutsExtend D).2 (cutsExtend_of_mem_agreeing hL hw _ _),
    fun h _ _ => cutsExtend_of_forall_isIdleRun h _ _⟩

/-- **Transport of chains keeps agreement.** -/
theorem transport_mem_agreeing {σ : FactorisationOperation.{u + 1}} (o : ρ ⟶ σ)
    (hw : w ∈ agreeing hL Set.univ) : (localTransport hL o).obj w ∈ agreeing hL Set.univ :=
  (mem_agreeing_univ_iff hL).2 fun D => ((mem_agreeing_univ_iff hL).1 hw _).map
    (transportHom (RootedChainPoint.toBase k H X) (exists_isHomLift_of_leftFibrations hL) o w).chain
      (RootSet.isComap_comap _ D)

/-- **The bundles of a chain all agree** when those of its images do in which a single step is
seen. -/
theorem mem_agreeing_of_forall_isComap (h : ∀ D : RootSet ρ, D.carrier.Subsingleton →
    ∃ (σ : FactorisationOperation.{u + 1}) (o : ρ ⟶ σ), (∃ D', RootSet.IsComap o D D') ∧
      (localTransport hL o).obj w ∈ agreeing hL Set.univ) : w ∈ agreeing hL Set.univ := by
  obtain ⟨A, rfl⟩ := w
  refine (mem_agreeing_univ_iff hL).2 (isIdleRun_of_subsingleton fun D hD => ?_)
  obtain ⟨σ, o, hD', hw⟩ := h D hD
  let t := transportHom (RootedChainPoint.toBase k H X) (exists_isHomLift_of_leftFibrations hL) o
    ⟨A, rfl⟩
  obtain ⟨_, h₂, h₃, e⟩ := isMapOver_transportHom (exists_isHomLift_of_leftFibrations hL) o
    ⟨A, rfl⟩
  obtain ⟨D', hD'⟩ := exists_isComap_comp_eqToHom hD' h₂.symm (g := t.chain.operation)
    ((congrArg Prod.fst e).trans (Category.id_comp _))
  have hinj : Function.Injective t.chain.map.hom := by
    rw [show t.chain.map = eqToHom h₃ from congrArg Prod.snd e]
    exact (CommAlgCat.algEquivOfIso (eqToIso h₃)).injective
  exact (isIdleRun_iff_of_injective t.chain hD' hinj).2 ((mem_agreeing_univ_iff hL).1 hw D')

variable {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z} {s : Fin Z.index.card}
  {w : (localFibre hL ⟨Y, Z, f, s⟩).obj}

/-- The bundles of a chain agree when those of the chains at its inputs do. -/
theorem mem_agreeing_of_inputs (h : ∀ {r : Fin Y.index.card}
    (hr : InfinityCat.positionMap FactorisationOperad.toFinPtd f r = some s),
      (localTransport hL (toInputIdentity hr)).obj w ∈ agreeing hL Set.univ) :
    w ∈ agreeing hL Set.univ := by
  refine mem_agreeing_of_forall_isComap hL fun D hD => ?_
  obtain ⟨a, ha⟩ := D.nonempty
  have hr := (D.subset_heckeInputs ha).2
  exact ⟨_, _, exists_isComap_toInputIdentity hr
    (Set.eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb => hD hb ha⟩), h hr⟩

/-- The bundles of a chain with one input agree when those at its output do. -/
theorem mem_agreeing_of_output {r : Fin Y.index.card} (hf : ∀ a, f.index a = some s → a = r)
    (h : (localTransport hL (toOutputIdentity s f)).obj w ∈ agreeing hL Set.univ) :
    w ∈ agreeing hL Set.univ :=
  mem_agreeing_of_forall_isComap hL fun D _ => ⟨_, _, exists_isComap_toOutputIdentity hf D, h⟩

end SatakeTheory

end
