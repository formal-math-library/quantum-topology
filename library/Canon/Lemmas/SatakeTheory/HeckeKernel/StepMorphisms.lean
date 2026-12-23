import Canon.Lemmas.LanglandsTheory.Hecke.NodeExtension
import Canon.Lemmas.SatakeTheory.HeckeKernel.ChainModification
import Canon.Lemmas.LanglandsSpectral.HK.Segal.MorphismsFromCuts
import Canon.Lemmas.SatakeTheory.ModuleFibre.IdleChains

/-!
# Chains by which one Hecke colour acts: their morphisms

When one Hecke colour acts, a chain has two cuts, before and after its modification.  Maps of the
bundles there that agree off the labels of the colour are those of a morphism of chains.

## Main definitions

* `SatakeTheory.HeckeKernel.IsStep`: one Hecke colour acts, at given labels.

## Main results

* `SatakeTheory.HeckeKernel.chainHom_ext_cut`: a morphism of chains is determined at one cut.
* `SatakeTheory.HeckeKernel.exists_chainHom_of_step`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace SatakeTheory.HeckeKernel

section Nodes

variable {ρ : ModuleOperation.{u + 1}} {ι : Type u}

/-- The cut with all modifications made. -/
def finish (ρ : ModuleOperation.{u + 1}) : GlobalCut ρ :=
  ⟨{ inputs := ModuleOperation.actingInputs ρ
     punctured := ∅
     inputs_subset := subset_rfl
     mem_of_before := fun a b h _ => (ρ.hom.acting_of_before a b h).1 }, rfl⟩

/-- The node without modifications off some labels. -/
def offNode (l : ι → Fin ρ.tgt.size) : GlobalNode ρ where
  inputs := ∅
  punctured := Set.range l
  inputs_subset := Set.empty_subset _
  mem_of_before _ _ _ h := h.elim

/-- The start restricts to it. -/
theorem start_le_offNode (l : ι → Fin ρ.tgt.size) : (GlobalCut.start ρ).1 ≤ offNode l :=
  start_le_of_inputs_eq_empty rfl

/-- One Hecke colour acts, at the given labels. -/
structure IsStep (l : ι → Fin ρ.tgt.size) : Prop where
  exists_actingInputs : ∃ a, ModuleOperation.actingInputs ρ = {a} ∧
    ∀ j, ModuleOperation.Reaches ρ a j ↔ j ∈ Set.range l

namespace IsStep

variable {l : ι → Fin ρ.tgt.size} (h : IsStep l)
include h

/-- The end restricts to the node off the labels. -/
theorem finish_le_offNode : (finish ρ).1 ≤ offNode l := by
  obtain ⟨a, ha, hl⟩ := h.exists_actingInputs
  refine ⟨Set.empty_subset _, fun b hb j hj => ?_⟩
  by_cases hab : b ∈ ModuleOperation.actingInputs ρ
  · obtain rfl : b = a := by rwa [ha] at hab
    exact (hl j).1 hj
  · exact absurd (iff_of_false hab fun h' => h'.elim) hb

/-- There are two cuts. -/
theorem eq_start_or_eq_finish (c : GlobalCut ρ) : c = GlobalCut.start ρ ∨ c = finish ρ := by
  obtain ⟨a, ha, -⟩ := h.exists_actingInputs
  rcases Set.subset_singleton_iff_eq.1 (c.1.inputs_subset.trans ha.le) with h' | h'
  · exact Or.inl (eq_start_of_inputs_eq_empty c h')
  · exact Or.inr (Subtype.ext (GlobalNode.ext (h'.trans ha.symm) c.2))

end IsStep

end Nodes

section Morphisms

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A B : GlobalChain.{u, u + 1} X (hopfGroup k H)}

/-- **A morphism of chains is determined at one cut.** -/
theorem chainHom_ext_cut {f g : GlobalChain.Hom A B} (ho : f.operation = g.operation)
    {D : GlobalCut A.operation} {c : GlobalCut B.operation} (h : D.1 ≤ c.1.lift f.operation)
    (h' : D.1 ≤ c.1.lift g.operation)
    (e : GlobalChain.cutMap f h = GlobalChain.cutMap g h') : f = g := by
  have hm : f.map = g.map := congrArg BunPoint.Hom.map e
  obtain ⟨o, φ, hp, t, hn⟩ := f
  obtain ⟨o', φ', hp', t', hn'⟩ := g
  dsimp only at ho hm h h'
  subst ho hm
  have h₀ : t c.1 = t' c.1 := by
    have := LanglandsTheory.PlainChain.isIso_pullbackFst_wholeCurve B c.1 c.2
    refine MapOver.hom_ext_of_comp (A.restrict h) ((cancel_epi
      ((B.torsor c.1).pullbackFst (c.1.wholeCurve B.points c.2))).1 ?_)
    exact (GlobalChain.cutMap_pullbackFst (⟨o, φ, hp, t, hn⟩ : GlobalChain.Hom A B) h).symm.trans
      ((congrArg (fun x => (BunPoint.Hom.torsor x).hom ≫ _) e).trans
        (GlobalChain.cutMap_pullbackFst (⟨o, φ, hp, t', hn'⟩ : GlobalChain.Hom A B) h'))
  have h₁ : t (wholeNode B.operation) = t' (wholeNode B.operation) :=
    MapOver.hom_ext_of_comp (A.restrict (GlobalNode.lift_monotone o (le_wholeNode c.1)))
      ((hn (le_wholeNode c.1)).symm.trans ((congrArg (fun x => _ ≫ MapOver.hom x) h₀).trans
        (hn' (le_wholeNode c.1))))
  exact globalHom_ext rfl rfl ((GlobalChain.comp_restrict_self _ _).trans
    (congrArg MapOver.hom h₁))

/-- Maps of bundles at the cuts compatible with one off all labels are those of a morphism. -/
theorem exists_chainHom_of_cuts (o : A.operation ⟶ B.operation) (φ : A.algebra ⟶ B.algebra)
    (hp : ∀ i, B.points i = testHom φ ≫ A.points (ModuleOperation.labelMap o i))
    (top : MapOver (GlobalChain.liftDomain o φ hp (wholeNode B.operation))
      (B.torsor (wholeNode B.operation)) (A.torsor ((wholeNode B.operation).lift o)))
    (t : ∀ c : GlobalCut B.operation,
      MapOver (GlobalChain.liftDomain o φ hp c.1) (B.torsor c.1) (A.torsor (c.1.lift o)))
    (ht : ∀ c, (B.restrict (le_wholeNode c.1)).hom ≫ (t c).hom =
      top.hom ≫ (A.restrict (GlobalNode.lift_monotone o (le_wholeNode c.1))).hom) :
    ∃ f : GlobalChain.Hom A B, f.operation = o ∧ f.map = φ ∧
      ∀ (c : GlobalCut B.operation) {D : GlobalCut A.operation} (h : D.1 ≤ c.1.lift f.operation)
        (h' : D.1 ≤ c.1.lift o),
        (f.torsor c.1).hom ≫ (A.restrict h).hom = (t c).hom ≫ (A.restrict h').hom := by
  obtain ⟨f, rfl, rfl, htop⟩ := exists_torsor_of_cuts o φ hp top fun c hc => ⟨t ⟨c, hc⟩, ht ⟨c, hc⟩⟩
  refine ⟨f, rfl, rfl, fun c D h h' => congrArg (· ≫ (A.restrict h').hom) (congrArg MapOver.hom
    (mapOver_eq_of_restrictDomain B.points (le_wholeNode c.1) (B.restrict (le_wholeNode c.1)) ?_))⟩
  rw [f.naturality, ht c, ← htop]
  exact congrArg (· ≫ _) (GlobalChain.comp_restrict_self _ _).symm

omit [IsAlgClosed k] in
/-- A map of bundles on the whole curve at a cut and its lift is one of the bundles there. -/
theorem exists_torsor_of_whole (o : A.operation ⟶ B.operation) {φ : A.algebra ⟶ B.algebra}
    (hp : ∀ i, B.points i = testHom φ ≫ A.points (ModuleOperation.labelMap o i))
    (c : GlobalCut B.operation)
    (s : MapOver (X ◁ testHom φ) (cutWhole B c) (cutWhole A (c.lift o))) :
    ∃ t : MapOver (GlobalChain.liftDomain o φ hp c.1) (B.torsor c.1) (A.torsor (c.1.lift o)),
      (B.torsor c.1).pullbackFst (c.1.wholeCurve B.points c.2) ≫ t.hom =
        s.hom ≫ (A.torsor (c.lift o).1).pullbackFst
          ((c.lift o).1.wholeCurve A.points (c.lift o).2) := by
  obtain ⟨t, ht⟩ := LanglandsTheory.PlainChain.exists_across s
    (LanglandsTheory.PlainChain.fromWhole B c.1 c.2)
    (LanglandsTheory.PlainChain.pullbackFst_fromWhole B c.1 c.2)
  exact ⟨{
    hom := t.hom
    isPullback := GlobalChain.isPullback_of_eq (ModuleFibre.wholeCurve_liftDomain o φ hp c)
      t.isPullback
    act_hom := t.act_hom }, ht⟩

omit [IsAlgClosed k] in
/-- Maps that commute with those from a node to the whole curve commute with restriction. -/
theorem restrict_comp_of_nodeToCut {e' : GlobalCut B.operation} {e : GlobalCut A.operation}
    {N' : GlobalNode B.operation} {N : GlobalNode A.operation} (he' : e'.1 ≤ N') (he : e.1 ≤ N)
    {s : (cutWhole B e').tot ⟶ (cutWhole A e).tot} {t : (B.torsor e'.1).tot ⟶ (A.torsor e.1).tot}
    (ht : (B.torsor e'.1).pullbackFst (e'.1.wholeCurve B.points e'.2) ≫ t =
      s ≫ (A.torsor e.1).pullbackFst (e.1.wholeCurve A.points e.2))
    {n : (B.torsor N').tot ⟶ (A.torsor N).tot}
    (hn : (nodeToCut he').hom ≫ s = n ≫ (nodeToCut he).hom) :
    (B.restrict he').hom ≫ t = n ≫ (A.restrict he).hom := by
  rw [← nodeToCut_fst he', Category.assoc, ht, ← Category.assoc, hn, Category.assoc, nodeToCut_fst]

omit [IsAlgClosed k] in
/-- The map of bundles of a cut from that of the chain. -/
theorem cutTorsor_hom_eq (f : GlobalChain.Hom A B) {D : GlobalCut A.operation}
    {c : GlobalCut B.operation} (h : D.1 ≤ c.1.lift f.operation)
    {s : (cutWhole B c).tot ⟶ (cutWhole A D).tot}
    (e : (B.torsor c.1).pullbackFst (c.1.wholeCurve B.points c.2) ≫ (f.torsor c.1).hom ≫
        (A.restrict h).hom = s ≫ (A.torsor D.1).pullbackFst (D.1.wholeCurve A.points D.2)) :
    (cutTorsor f h).hom = s := by
  have := LanglandsTheory.PlainChain.isIso_pullbackFst_wholeCurve A D.1 D.2
  rw [← cancel_mono ((A.torsor D.1).pullbackFst (D.1.wholeCurve A.points D.2)), cutTorsor_fst, e]

variable {ι : Type u} {l : ι → Fin B.operation.tgt.size}

/-- Maps of the bundles before and after a step that agree off its labels are those of a
morphism. -/
theorem exists_chainHom_of_step (h : IsStep l) (o : A.operation ⟶ B.operation)
    {φ : A.algebra ⟶ B.algebra}
    (hp : ∀ i, B.points i = testHom φ ≫ A.points (ModuleOperation.labelMap o i))
    (s : MapOver (X ◁ testHom φ) (cutWhole B (GlobalCut.start B.operation))
      (cutWhole A ((GlobalCut.start B.operation).lift o)))
    (q : MapOver (X ◁ testHom φ) (cutWhole B (finish B.operation))
      (cutWhole A ((finish B.operation).lift o)))
    (n : MapOver (GlobalChain.liftDomain o φ hp (offNode l)) (B.torsor (offNode l))
      (A.torsor ((offNode l).lift o)))
    (hs : (nodeToCut (start_le_offNode l)).hom ≫ s.hom =
      n.hom ≫ (nodeToCut (d := (GlobalCut.start B.operation).lift o)
        (GlobalNode.lift_monotone o (start_le_offNode l))).hom)
    (hq : (nodeToCut h.finish_le_offNode).hom ≫ q.hom =
      n.hom ≫ (nodeToCut (d := (finish B.operation).lift o)
        (GlobalNode.lift_monotone o h.finish_le_offNode)).hom) :
    ∃ f : GlobalChain.Hom A B, f.operation = o ∧ f.map = φ ∧
      ∀ (h₀ : ((GlobalCut.start B.operation).lift o).1 ≤
          (GlobalCut.start B.operation).1.lift f.operation)
        (h₁ : ((finish B.operation).lift o).1 ≤ (finish B.operation).1.lift f.operation),
        (cutTorsor f h₀).hom = s.hom ∧ (cutTorsor f h₁).hom = q.hom := by
  obtain ⟨ts, hts⟩ := exists_torsor_of_whole o hp _ s
  obtain ⟨tq, htq⟩ := exists_torsor_of_whole o hp _ q
  let r := A.restrict (GlobalNode.lift_monotone o (le_wholeNode (offNode l)))
  let top := r.lift ((B.restrict (le_wholeNode (offNode l))).compOver n
    (restrictDomain_liftDomain o φ hp (le_wholeNode (offNode l)))) _ rfl
  have htop : top.hom ≫ r.hom = (B.restrict (le_wholeNode (offNode l))).hom ≫ n.hom :=
    MapOver.lift_hom_fst _ _ _ _
  -- off all labels the maps at the two cuts agree with the common one
  have hcut : ∀ (c : GlobalCut B.operation) (hc : c.1 ≤ offNode l)
      (t : MapOver (GlobalChain.liftDomain o φ hp c.1) (B.torsor c.1) (A.torsor (c.1.lift o))),
      (B.restrict hc).hom ≫ t.hom = n.hom ≫ (A.restrict (GlobalNode.lift_monotone o hc)).hom →
      (B.restrict (le_wholeNode c.1)).hom ≫ t.hom =
        top.hom ≫ (A.restrict (GlobalNode.lift_monotone o (le_wholeNode c.1))).hom := by
    intro c hc t ht
    rw [← A.restrict_trans (GlobalNode.lift_monotone o hc)
      (GlobalNode.lift_monotone o (le_wholeNode (offNode l))), ← Category.assoc, htop,
      Category.assoc, ← ht, ← Category.assoc, B.restrict_trans]
  have h₁ := hcut _ _ ts (restrict_comp_of_nodeToCut (e := (GlobalCut.start B.operation).lift o)
    (start_le_offNode l) (GlobalNode.lift_monotone o (start_le_offNode l)) hts hs)
  have h₂ := hcut _ _ tq (restrict_comp_of_nodeToCut (e := (finish B.operation).lift o)
    h.finish_le_offNode (GlobalNode.lift_monotone o h.finish_le_offNode) htq hq)
  have key : ∀ c : GlobalCut B.operation,
      ∃ t : MapOver (GlobalChain.liftDomain o φ hp c.1) (B.torsor c.1) (A.torsor (c.1.lift o)),
        (B.restrict (le_wholeNode c.1)).hom ≫ t.hom =
          top.hom ≫ (A.restrict (GlobalNode.lift_monotone o (le_wholeNode c.1))).hom := fun c => by
    rcases h.eq_start_or_eq_finish c with rfl | rfl
    exacts [⟨ts, h₁⟩, ⟨tq, h₂⟩]
  choose t ht using key
  obtain ⟨f, rfl, rfl, hf⟩ := exists_chainHom_of_cuts o φ hp top t ht
  have hu : ∀ (c : GlobalCut B.operation) (t' : MapOver (GlobalChain.liftDomain _ _ hp c.1)
      (B.torsor c.1) (A.torsor (c.1.lift f.operation))),
      (B.restrict (le_wholeNode c.1)).hom ≫ t'.hom =
        top.hom ≫ (A.restrict (GlobalNode.lift_monotone _ (le_wholeNode c.1))).hom → t c = t' :=
    fun c t' ht' => mapOver_eq_of_restrictDomain B.points (le_wholeNode c.1)
      (B.restrict (le_wholeNode c.1)) ((ht c).trans ht'.symm)
  refine ⟨f, rfl, rfl, fun _ _ => ⟨cutTorsor_hom_eq f _ ?_, cutTorsor_hom_eq f _ ?_⟩⟩
  · rw [hf (GlobalCut.start B.operation) (D := (GlobalCut.start B.operation).lift f.operation)
      le_rfl le_rfl, hu _ ts h₁]
    exact (congrArg (_ ≫ ·) (GlobalChain.comp_restrict_self ts.hom le_rfl)).trans hts
  · rw [hf (finish B.operation) (D := (finish B.operation).lift f.operation)
      le_rfl le_rfl, hu _ tq h₂]
    exact (congrArg (_ ≫ ·) (GlobalChain.comp_restrict_self tq.hom le_rfl)).trans htq

end Morphisms

end SatakeTheory.HeckeKernel

end
