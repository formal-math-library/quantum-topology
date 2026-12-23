import Canon.LanglandsStatement.SatakeFunctor.GrassmannianPoint.Gerbe

/-!
# Chains with a trivialised first bundle

Over an operation whose output is of Hecke kind with one cluster a chain may carry a frame: a
section of its first bundle on the disc around all points.  A map to a part of the operation keeps
the frame when the part has steps and no step comes before all of them, and loses it otherwise.

## Main definitions

* `SatakeTheory.KeepsStart f`: the part has the first bundle of the whole.
* `SatakeTheory.StartFrame A`: the frames of a chain.
* `SatakeTheory.startFrames k H X`: the functor of frames, with one more element for no frame.
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
open FactorisationOperation ChainPoint

noncomputable section

namespace SatakeTheory

/-- The output is of Hecke kind and its labels form one cluster. -/
structure IsConnectedHecke (ρ : FactorisationOperation.{u + 1}) : Prop where
  isHecke : (colour ρ).isHecke = true
  cluster (i j : Label ρ) : (colour ρ).cluster i j

/-- The part has steps, and every step before one of them is among them. -/
structure KeepsStart {ρ ρ' : FactorisationOperation.{u + 1}} (f : ρ ⟶ ρ') : Prop where
  isHecke : (colour ρ').isHecke = true
  mem_of_precedes {a b : Fin ρ.src.index.card} : Precedes ρ a b → b ∈ inputsBelow f →
    a ∈ inputsBelow f

variable {ρ ρ' ρ'' : FactorisationOperation.{u + 1}} {f : ρ ⟶ ρ'} {g : ρ' ⟶ ρ''}

theorem IsConnectedHecke.of_hom (hρ : IsConnectedHecke ρ) (f : ρ ⟶ ρ')
    (h : (colour ρ').isHecke = true) : IsConnectedHecke ρ' :=
  ⟨h, fun _ _ => f.post.reflects _ _ f.map_root _ _ (hρ.cluster _ _)⟩

/-- Two steps of an operation with one cluster are comparable. -/
theorem IsConnectedHecke.precedes_or (hρ : IsConnectedHecke ρ) {a b : Fin ρ.src.index.card}
    (ha : a ∈ heckeInputs ρ) (hb : b ∈ heckeInputs ρ) (hab : a ≠ b) :
    Precedes ρ a b ∨ Precedes ρ b a :=
  (ρ.hom.before_total ρ.root (0 : Fin ((colour ρ).size + 1)) a b
    ⟨ha.1, ha.2, (0 : Fin ((ρ.src.colour a).size + 1)), hρ.cluster _ _⟩
    ⟨hb.1, hb.2, (0 : Fin ((ρ.src.colour b).size + 1)), hρ.cluster _ _⟩ hab).imp
      (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩

theorem not_precedes_of_precedes {a b : Fin ρ.src.index.card} (h : Precedes ρ a b) :
    ¬ Precedes ρ b a := fun ⟨j, h'⟩ =>
  ρ.hom.acyclic a (.tail (.single (let ⟨i, h⟩ := h; ⟨ρ.root, i, h⟩)) ⟨ρ.root, j, h'⟩)

theorem mem_inputsBelow_comp {a : Fin ρ.src.index.card} :
    a ∈ inputsBelow (f ≫ g) ↔ a ∈ inputsOver f (inputsBelow g) :=
  mem_inputsOver_comp

/-- Steps over a step of a part. -/
theorem exists_mem_inputsOver {U : Set (Fin ρ'.src.index.card)} {a' : Fin ρ'.src.index.card}
    (ha : a' ∈ heckeInputs ρ') (hU : a' ∈ U) :
    ∃ a ∈ inputsOver f U, f.pre.index a = some a' := by
  obtain ⟨a, h, -, hk, -⟩ := f.pre.exists_eq_label a' ha.1 0
  exact ⟨a, ⟨hk, a', hU, h, ha.2⟩, h⟩

/-- **A composite keeps the start when both maps do.** -/
theorem keepsStart_comp_iff (hρ : IsConnectedHecke ρ) :
    KeepsStart (f ≫ g) ↔ KeepsStart f ∧ KeepsStart g := by
  refine ⟨fun h => ?_, fun ⟨hf, hg⟩ => ⟨hg.isHecke, fun {a b} hab hb => ?_⟩⟩
  · have hk : (colour ρ').isHecke = true := g.post.hecke_of_meets g.map_root h.isHecke
    refine ⟨⟨hk, fun {a b} hab hb => ?_⟩, h.isHecke, fun {a' b'} hab hb => ?_⟩
    · obtain ⟨c, -, hc, -⟩ := exists_mem_inputsBelow_reaches (f := f ≫ g) h.isHecke 0
      have hc' : c ∈ inputsBelow f := mem_inputsBelow (mem_inputsBelow_comp.1 hc)
      by_cases hac : a = c
      · exact hac ▸ hc'
      obtain hac | hca := hρ.precedes_or (mem_heckeInputs_of_precedes hab).1
        (inputsBelow_subset hc) hac
      · exact mem_inputsBelow (mem_inputsBelow_comp.1 (h.mem_of_precedes hac hc))
      · exact mem_inputsBelow_of_between hc' hb (.single hca) (.single hab)
    · obtain ⟨ha', hb'⟩ := mem_heckeInputs_of_precedes hab
      obtain ⟨a, ha, hfa⟩ := exists_mem_inputsOver (f := f) ha' (Set.mem_univ _)
      obtain ⟨b, hb, hfb⟩ := exists_mem_inputsOver (f := f) hb' hb
      have hne : a' ≠ b' := fun e => not_precedes_of_precedes hab (e ▸ e ▸ hab)
      obtain hab' | hba := hρ.precedes_or (inputsBelow_subset ha)
        (inputsBelow_subset (mem_inputsBelow hb))
          fun e => hne (Option.some_injective _ (hfa.symm.trans (e ▸ hfb)))
      · obtain ⟨-, x, hx, hfx, -⟩ := mem_inputsBelow_comp.1
          (h.mem_of_precedes hab' (mem_inputsBelow_comp.2 hb))
        exact Option.some_injective _ (hfa.symm.trans hfx) ▸ hx
      · exact absurd (precedes_of_below hfb hb'.2 hfa ha'.2 hne.symm hba)
          (not_precedes_of_precedes hab)
  · obtain ⟨hbk, b', hb', hfb, hgb⟩ := mem_inputsBelow_comp.1 hb
    obtain ⟨hak, a', -, hfa, hga⟩ :=
      hf.mem_of_precedes hab (mem_inputsBelow (mem_inputsBelow_comp.1 hb))
    refine mem_inputsBelow_comp.2 ⟨hak, a', ?_, hfa, hga⟩
    by_cases e : a' = b'
    · exact e ▸ hb'
    · exact hg.mem_of_precedes (precedes_of_below hfa hga hfb hgb e hab) hb'

theorem KeepsStart.start_le_lift (hf : KeepsStart f) (h : (colour ρ).isHecke = true) :
    (startNode h).around Set.univ ≤ ((startNode hf.isHecke).around Set.univ).lift f := by
  refine ⟨Set.subset_univ _, fun _ hj _ => hj.elim, fun a ha j _ _ => absurd ?_ ha⟩
  refine iff_of_false (fun ha => ha.elim) ?_
  rintro (⟨-, _, hx, -⟩ | ⟨ha, b, hb, hab⟩)
  · exact hx.elim
  · exact ha (hab.head_induction_on (fun h => hf.mem_of_precedes h hb)
      fun h _ ih => hf.mem_of_precedes h ih)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {A B C : ChainPoint.{u, u + 1} X (hopfGroup k H)}

variable (A) in
/-- A frame of a chain over an operation with one cluster: a section of its first bundle on the
disc. -/
@[ext]
structure StartFrame where
  /-- The output is of Hecke kind with one cluster. -/
  isConnected : IsConnectedHecke A.operation
  /-- The section. -/
  hom : testScheme (PuncturedDiscData.functionsFunctor.obj (A.discOn Set.univ)) ⟶
    (A.torsor ((startNode isConnected.isHecke).around Set.univ)).tot
  hom_proj : hom ≫ (A.torsor ((startNode isConnected.isHecke).around Set.univ)).proj = 𝟙 _

namespace StartFrame

/-- The frame of a part that keeps the start. -/
def push (s : StartFrame A) (f : ChainPoint.Hom A B) (hf : KeepsStart f.operation) :
    StartFrame B where
  isConnected := s.isConnected.of_hom f.operation hf.isHecke
  hom := (pushTorsor f (hf.start_le_lift s.isConnected.isHecke)).isPullback.lift
    (functionsTestHom X (pushDiscHom f (Set.subset_univ _)) ≫ s.hom) (𝟙 _) (by
      rw [Category.assoc, s.hom_proj, Category.comp_id, Category.id_comp])
  hom_proj := IsPullback.lift_snd _ _ _ _

theorem push_hom (s : StartFrame A) (f : ChainPoint.Hom A B) (hf : KeepsStart f.operation) :
    (s.push f hf).hom ≫ (pushTorsor f (hf.start_le_lift s.isConnected.isHecke)).hom =
      functionsTestHom X (pushDiscHom f (Set.subset_univ _)) ≫ s.hom :=
  IsPullback.lift_fst _ _ _ _

/-- The frame of a part is the one that goes to the frame of the whole. -/
theorem eq_push {s : StartFrame A} {f : ChainPoint.Hom A B} {hf : KeepsStart f.operation}
    {t : StartFrame B} (h : t.hom ≫ (pushTorsor f (hf.start_le_lift s.isConnected.isHecke)).hom =
      functionsTestHom X (pushDiscHom f (Set.subset_univ _)) ≫ s.hom) : t = s.push f hf :=
  StartFrame.ext ((pushTorsor f (hf.start_le_lift s.isConnected.isHecke)).isPullback.hom_ext
    (h.trans (push_hom s f hf).symm) (t.hom_proj.trans (s.push f hf).hom_proj.symm))

end StartFrame

variable [Algebra.FiniteType k H]

namespace StartFrame

theorem push_id (s : StartFrame A) (h : KeepsStart (ChainPoint.Hom.id A).operation) :
    s.push (ChainPoint.Hom.id A) h = s := by
  refine (eq_push ?_).symm
  rw [pushTorsor_id, Category.comp_id]
  refine ((congrArg (· ≫ s.hom) ?_).trans (Category.id_comp _)).symm
  refine (functionsTestHom_congr (g := 𝟙 _) rfl).trans ?_
  rw [functionsTestHom, CategoryTheory.Functor.map_id]
  exact PuncturedDiscData.testHom_id _

theorem push_push (s : StartFrame A) (f : ChainPoint.Hom A B) (g : ChainPoint.Hom B C)
    (hf : KeepsStart f.operation) (hg : KeepsStart g.operation)
    (h : KeepsStart (ChainPoint.Hom.comp f g).operation) :
    (s.push f hf).push g hg = s.push (ChainPoint.Hom.comp f g) h := by
  refine eq_push ?_
  rw [← pushTorsor_comp f g (hf.start_le_lift s.isConnected.isHecke)
    (hg.start_le_lift (s.push f hf).isConnected.isHecke), ← Category.assoc, push_hom,
    Category.assoc, push_hom, ← Category.assoc]
  exact congrArg (· ≫ s.hom) (functionsTestHom_comp _ _ _ rfl)

end StartFrame

/-- The identity keeps the start. -/
theorem keepsStart_id (h : (colour ρ).isHecke = true) : KeepsStart (𝟙 ρ) :=
  ⟨h, fun hab _ => by
    obtain ⟨ha, -⟩ := mem_heckeInputs_of_precedes hab
    exact ⟨ha.1, _, trivial, rfl, ha.2⟩⟩

open Classical in
/-- The frame of a part, if it keeps the start. -/
def pushFrame (f : ChainPoint.Hom A B) (s : Option (StartFrame A)) : Option (StartFrame B) :=
  s.bind fun s => if hf : KeepsStart f.operation then some (s.push f hf) else none

theorem pushFrame_id (s : Option (StartFrame A)) : pushFrame (ChainPoint.Hom.id A) s = s := by
  obtain _ | s := s
  · rfl
  · have h : KeepsStart (ChainPoint.Hom.id A).operation := keepsStart_id s.isConnected.isHecke
    simp [pushFrame, h, s.push_id h]

theorem pushFrame_comp (f : ChainPoint.Hom A B) (g : ChainPoint.Hom B C)
    (s : Option (StartFrame A)) :
    pushFrame (ChainPoint.Hom.comp f g) s = pushFrame g (pushFrame f s) := by
  obtain _ | s := s
  · rfl
  have key : KeepsStart (ChainPoint.Hom.comp f g).operation ↔
      KeepsStart f.operation ∧ KeepsStart g.operation := keepsStart_comp_iff s.isConnected
  by_cases hf : KeepsStart f.operation
  · by_cases hg : KeepsStart g.operation
    · simp [pushFrame, hf, hg, key.2 ⟨hf, hg⟩, s.push_push f g hf hg (key.2 ⟨hf, hg⟩)]
    · simp [pushFrame, hf, hg, key]
  · simp [pushFrame, hf, key]

variable (k H X) in
/-- **The functor of frames** on chains with roots, with one more element for no frame. -/
def startFrames : RootedChainPoint.{u, u + 1} k H X ⥤ Type (u + 1) where
  obj A := ULift.{u + 1} (Option (StartFrame A.chain))
  map f := ↾fun s => ULift.up (pushFrame f.chain s.down)
  map_id A := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    exact congrArg ULift.up (pushFrame_id _)
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    exact congrArg ULift.up (pushFrame_comp f.chain g.chain _)

end SatakeTheory
