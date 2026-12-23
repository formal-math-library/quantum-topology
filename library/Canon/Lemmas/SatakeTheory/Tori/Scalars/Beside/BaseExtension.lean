import Canon.Lemmas.LanglandsTheory.Hecke.KeptParts.BijectiveParts
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.NodeBijective
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Beside.MiddleOperation

/-!
# Operations before and after which only base colours are new

Where nothing acts, no colour is forgotten and all labels stay, only base colours and scalars are
new.  Parts of an operation with such maps before and after them have the same nodes, so they have
the same chains of modifications.  This applies to the operations of scalars that stay and of
scalars that become base colours.

## Main definitions and results

* `SatakeTheory.IsBaseExtension`: only base colours and scalars are new.
* `SatakeTheory.IsBaseExtension.isNodeBijective`: the nodes over the module are the same.
* `SatakeTheory.IsBaseExtension.isBijectivePart`: the nodes and runs over a colour are the same.
* `SatakeTheory.isBaseExtension_middleToColours`, `SatakeTheory.isBaseExtension_middleToLabel`: the
  parts of the operation between scalars and their base colours.
-/

universe w u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
open LanglandsStatement.ModuleOperation LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {A B C : HeckeActionOperad.{w}}

/-- An operation where nothing acts, every colour is kept with its labels, and the labels of the
modules correspond: so only base colours and scalars are new. -/
structure IsBaseExtension (g : A ⟶ B) : Prop where
  /-- Nothing acts. -/
  act_eq_none : ∀ a, g.act a = none
  /-- No colour is forgotten. -/
  exists_index : ∀ a, ∃ b, g.points.index a = some b
  /-- No two colours go to one place. -/
  injective_index : ∀ {a a' b}, g.points.index a = some b → g.points.index a' = some b → a = a'
  /-- The labels of a colour stay. -/
  bijective_colourLabel : ∀ {a b} (h : g.points.index a = some b),
    Function.Bijective (g.points.label a b h)
  /-- Their clusters stay. -/
  cluster : ∀ {a b} (h : g.points.index a = some b) {i j}, (A.points.colour a).cluster i j →
    (B.points.colour b).cluster (g.points.label a b h i) (g.points.label a b h j)
  /-- The labels of the module stay. -/
  bijective_label : Function.Bijective g.label

namespace IsBaseExtension

/-- A colour of Hecke kind is not new. -/
lemma isHecke {g : A ⟶ B} (hg : IsBaseExtension g) {a b} (h : g.points.index a = some b)
    (hb : (B.points.colour b).isHecke = true) : (A.points.colour a).isHecke = true := by
  obtain ⟨a', h', -, hk, -⟩ := g.points.exists_eq_label b hb 0
  rwa [hg.injective_index h h']

/-- The scalars do not matter. -/
lemma withScalars {g : A ⟶ B} (hg : IsBaseExtension g) {s t : MarkedFin.{w} Unit} (σ : s ⟶ t) :
    IsBaseExtension (SatakeTheory.withScalars g σ) :=
  ⟨hg.act_eq_none, hg.exists_index, hg.injective_index, hg.bijective_colourLabel, hg.cluster,
    hg.bijective_label⟩

section Module

variable {ρ ρ' : ModuleOperation.{w}} {o : ρ ⟶ ρ'} (hpre : IsBaseExtension o.pre)

include hpre

lemma mem_actingInputs {p x} (h : o.pre.points.index p = some x)
    (hx : IsActingHecke ρ'.hom.act x) : p ∈ actingInputs ρ :=
  mem_actingInputs_of_pre o h (hpre.isHecke h hx.2) hx.1

lemma reaches {p x} (h : o.pre.points.index p = some x) {j} (hj : Reaches ρ' x j) :
    Reaches ρ p (labelMap o j) := by
  obtain ⟨l, hl, i, rfl⟩ := hj
  obtain ⟨i', rfl⟩ := (hpre.bijective_colourLabel h).2 i
  refine ⟨fun i => labelMap o (l (o.pre.points.label p x h i)), ?_, i', rfl⟩
  rw [fac_hom o]
  refine (compAct_of_index o.pre (ρ'.hom.comp o.post) h).trans ?_
  have e := compAct_of_none ρ'.hom o.post (ρ'.hom.index_of_act x (hl ▸ rfl))
  rw [hl] at e
  exact congrArg (fun k : Option _ => k.map _) e

variable (hpost : IsBaseExtension o.post)

include hpost

lemma exists_of_mem_actingInputs {p} (hp : p ∈ actingInputs ρ) :
    ∃ x, o.pre.points.index p = some x ∧ IsActingHecke ρ'.hom.act x := by
  obtain ⟨hp, hk⟩ := hp
  rw [fac_hom o] at hp
  obtain h | ⟨x, hx, h⟩ := (isSome_compAct o.pre (ρ'.hom.comp o.post) p).1 hp
  · rw [hpre.act_eq_none] at h
    exact nomatch h
  · obtain h | ⟨y, -, h⟩ := (isSome_compAct ρ'.hom o.post x).1 h
    · exact ⟨x, hx, h, o.pre.points.hecke_of_meets hx hk⟩
    · rw [hpost.act_eq_none] at h
      exact nomatch h

/-- **The nodes over the module are the same** when only base colours and scalars are new. -/
theorem isNodeBijective : IsNodeBijective o := by
  have hl : Function.Bijective (labelMap o) := hpost.bijective_label
  have under : ∀ x, IsActingHecke ρ'.hom.act x → ∃ p, o.pre.points.index p = some x := fun x hx =>
    (o.pre.points.exists_eq_label x hx.2 0).imp fun _ h => h.1
  have mem : ∀ (n : GlobalNode ρ') {p x}, o.pre.points.index p = some x → p ∈ actingInputs ρ →
      (p ∈ (n.lift o).inputs ↔ x ∈ n.inputs) := fun n {p x} hpx hp => by
    refine ⟨fun ⟨_, h⟩ => ?_, fun h => ⟨hp, Or.inr ⟨x, hpx, h⟩⟩⟩
    obtain h | ⟨x', hx', h⟩ := h
    · rw [hpre.act_eq_none] at h
      exact nomatch h
    · exact Option.some_injective _ (hpx.symm.trans hx') ▸ h
  have iff : ∀ (n m : GlobalNode ρ') {p x}, o.pre.points.index p = some x →
      IsActingHecke ρ'.hom.act x → ((p ∈ (n.lift o).inputs ↔ p ∈ (m.lift o).inputs) ↔
        (x ∈ n.inputs ↔ x ∈ m.inputs)) := fun n m {p x} hpx hx => by
    have hp := hpre.mem_actingInputs hpx hx
    rw [mem n hpx hp, mem m hpx hp]
  refine ⟨⟨fun n m e => GlobalNode.ext (Set.ext fun x => ?_)
    (hl.1.image_injective (congrArg GlobalNode.punctured e)), fun n => ?_⟩,
    fun {n m} hnm => ⟨(Set.image_subset_image_iff hl.1).1 hnm.1, fun x hx j hj => ?_⟩, hl⟩
  · by_cases hx : IsActingHecke ρ'.hom.act x
    · obtain ⟨p, hp⟩ := under x hx
      exact (iff n m hp hx).1 (by rw [e])
    · exact iff_of_false (fun h => hx (n.inputs_subset h)) fun h => hx (m.inputs_subset h)
  · let n' : GlobalNode ρ' :=
      { inputs := {x | IsActingHecke ρ'.hom.act x ∧ ∃ p ∈ n.inputs, o.pre.points.index p = some x}
        punctured := labelMap o ⁻¹' n.punctured
        inputs_subset := fun _ h => h.1
        mem_of_before := fun x y hxy ⟨hy, q, hq, hqy⟩ => by
          have hx := (ρ'.hom.acting_of_before x y hxy).1
          obtain ⟨p, hp⟩ := under x hx
          have h₁ := hpre.mem_actingInputs hp hx
          have h₂ := n.inputs_subset hq
          have hmid : ∀ {z}, IsActingHecke ρ'.hom.act z → IsActingHecke (compAct ρ'.hom o.post) z :=
            fun hz => ⟨(isSome_compAct ρ'.hom o.post _).2 (Or.inl hz.1), hz.2⟩
          refine ⟨hx, p, n.mem_of_before p q ?_ hq, hp⟩
          rw [actingInputs, Set.mem_ofPred_eq, fac_hom o] at h₁ h₂
          rw [fac_hom o]
          exact ⟨h₁, h₂, Or.inr (Or.inr ⟨x, y, hp, hqy,
            Or.inl ⟨hmid hx, hmid hy, Or.inl ⟨hx.1, hy.1, hxy⟩⟩⟩)⟩ }
    refine ⟨n', GlobalNode.ext (Set.ext fun p => ⟨fun h => ?_, fun h => ?_⟩)
      (Set.image_preimage_eq _ hl.2)⟩
    · have hp := (n'.lift o).inputs_subset h
      obtain ⟨x, hpx, -⟩ := hpre.exists_of_mem_actingInputs hpost hp
      obtain ⟨-, q, hq, hqx⟩ := (mem n' hpx hp).1 h
      rwa [hpre.injective_index hpx hqx]
    · obtain ⟨x, hpx, hx⟩ := hpre.exists_of_mem_actingInputs hpost (n.inputs_subset h)
      exact (mem n' hpx (n.inputs_subset h)).2 ⟨hx, p, h, hpx⟩
  · by_cases hk : IsActingHecke ρ'.hom.act x
    · obtain ⟨p, hp⟩ := under x hk
      exact hl.1.mem_set_image.1
        (hnm.2 p (fun h => hx ((iff n m hp hk).1 h)) _ (hpre.reaches hp hj))
    · exact absurd (iff_of_false (fun h => hk (n.inputs_subset h))
        fun h => hk (m.inputs_subset h)) hx

end Module

/-- **The nodes and runs over a colour are the same** when only base colours and scalars are new. -/
theorem isBijectivePart {τ τ' : ColourOperation.{w}} {o : τ ⟶ τ'} (hpre : IsBaseExtension o.pre)
    (hpost : IsBaseExtension o.post) :
    Hecke.IsBijectivePart (ColourOperation.toFactorisation.map o) := by
  let f := ColourOperation.toFactorisation.map o
  have hr : o.post.points.index τ'.root = some τ.root := f.map_root
  refine Hecke.isBijectivePart_of_inputs (fun _ _ h h' => hpre.injective_index h h')
    (fun i j h => hpost.cluster hr h) (hpost.bijective_colourLabel hr)
    (fun h => hpost.isHecke hr h) (Set.Subset.antisymm FactorisationOperation.inputsBelow_subset ?_)
  rintro a ⟨hk, ha⟩
  rw [FactorisationOperation.fac_hom (f := f)] at ha
  obtain ⟨x, hx, h⟩ := FactorisationOperad.exists_of_comp_eq_some ha
  obtain ⟨y, hy, h⟩ := FactorisationOperad.exists_of_comp_eq_some h
  exact ⟨hk, x, trivial, hx, hy.trans (congrArg some (hpost.injective_index h hr))⟩

end IsBaseExtension

section Instances

variable (X : HeckeActionOperad.{w})

/-- Scalars are new. -/
lemma isBaseExtension_besideAdd (F : HeckeActionOperad.{w} ⥤ PlainOperator.{w}) :
    IsBaseExtension ((besideAdd F).app X) where
  act_eq_none _ := rfl
  exists_index a := ⟨a, rfl⟩
  injective_index h h' := Option.some_injective _ (h.trans h'.symm)
  bijective_colourLabel h := by
    obtain rfl := Option.some_injective _ h
    exact Function.bijective_id
  cluster h _ _ hc := by
    obtain rfl := Option.some_injective _ h
    exact hc
  bijective_label := Function.bijective_id

lemma exists_castLabel_dropped {a b}
    (h : (asColours.map (dropped.app X)).points.index a = some b) :
    a.val = b.val ∧ ∃ e, ∀ i, (asColours.map (dropped.app X)).points.label a b h i =
      WithBase.castLabel e i := by
  induction a using Fin.addCases with
  | left a =>
    obtain rfl := Option.some_injective _ ((WithBase.index_left a).symm.trans h)
    refine ⟨rfl, (WithBase.colour_left a).trans (WithBase.colour_left a).symm, fun i => ?_⟩
    exact WithBase.label_left h i
  | right i => exact Fin.elim0 i

/-- The base colours of the scalars are new. -/
lemma isBaseExtension_asColours : IsBaseExtension (asColours.map (dropped.app X)) where
  act_eq_none a := by
    induction a using Fin.addCases with
    | left a => exact ScalarsAsColours.act_left (dropped.app X) a
    | right i => exact Fin.elim0 i
  exists_index a := by
    induction a using Fin.addCases with
    | left a => exact ⟨_, WithBase.index_left a⟩
    | right i => exact Fin.elim0 i
  injective_index h h' := Fin.ext
    ((exists_castLabel_dropped X h).1.trans (exists_castLabel_dropped X h').1.symm)
  bijective_colourLabel h := by
    obtain ⟨-, e, he⟩ := exists_castLabel_dropped X h
    rw [funext he]
    exact (finCongr (congrArg (fun c : FactorisationColour.{w} => c.size + 1) e)).bijective
  cluster h i j hc := by
    obtain ⟨-, e, he⟩ := exists_castLabel_dropped X h
    rw [he, he]
    exact (WithBase.cluster_castLabel e i j).2 hc
  bijective_label := by
    have h : ∀ i, (asColours.map (dropped.app X)).label i = i := fun i => by
      induction i using Fin.cases with
      | zero => rfl
      | succ i => rfl
    rw [funext h]
    exact Function.bijective_id

/-- The base colours of the scalars are new. -/
lemma isBaseExtension_labelToBoth : IsBaseExtension (labelToBoth.app X) :=
  (isBaseExtension_asColours X).withScalars _

end Instances

section Middle

variable (κ : ColourScalarOperation.{u})

lemma isBaseExtension_middleToColours : IsBaseExtension (middleToColours.app κ).pre ∧
    IsBaseExtension (middleToColours.app κ).post :=
  ⟨isBaseExtension_asColours κ.src, isBaseExtension_besideAdd κ.tgt _⟩

lemma isBaseExtension_middleToLabel (h : κ.IsNoScalar) :
    IsBaseExtension (ColourScalarOperation.middleToLabel h).pre ∧
      IsBaseExtension (ColourScalarOperation.middleToLabel h).post :=
  ⟨isBaseExtension_besideAdd κ.src _, isBaseExtension_labelToBoth κ.tgt⟩

/-- The output as a position, where the scalars are colours. -/
lemma root_eq : κ.root = slotPosition (ScalarReading.slot κ.rootSlot) :=
  (slotPosition_slot (X := ScalarReading.withColours κ.tgt) κ.root).symm.trans
    (congrArg slotPosition (ScalarReading.slot_eq κ.root))

/-- The output as a position of the middle operation. -/
lemma root_middleOperation : (middleOperation.obj κ).root =
    slotPosition (besideSlot (F := scalarsAsColours) (ScalarReading.slot κ.rootSlot)) :=
  congrArg (fun s => slotPosition (besideSlot (F := scalarsAsColours) s))
    (ScalarReading.slot_eq κ.root)

/-- The output as a position, with a further label. -/
lemma labelPositions_root : labelPositions.toFun κ.tgt κ.root =
    slotPosition (FurtherLabel.slot κ.rootSlot) :=
  (slotPosition_slot (X := furtherLabel.obj κ.tgt) _).symm.trans
    (congrArg slotPosition (FurtherLabel.slot_eq _))

end Middle

end SatakeTheory
