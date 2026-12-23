import Canon.Lemmas.LanglandsSpectral.HK.Segal.DiscLifts
import Canon.Lemmas.SatakeTheory.Existence.Framed.StartFrames
import Canon.Lemmas.SatakeTheory.Existence.RepresentationSpaces.ColourLifts

/-!
# Frames along maps that keep the output

A map to a part of an operation with the same output is a bijection of the frames of chains over one
algebra.

## Main results

* `SatakeTheory.bijective_pushFrame`
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
open FactorisationOperation ChainPoint

noncomputable section

namespace SatakeTheory

variable {ρ ρ' : FactorisationOperation.{u + 1}} {f : ρ ⟶ ρ'}

/-- The part has all steps of the whole, and the same labels. -/
structure KeepsFrames (f : ρ ⟶ ρ') : Prop where
  keepsLabels : KeepsLabelsAt f.post f.map_root
  mem_inputsBelow {a : Fin ρ.src.index.card} : a ∈ heckeInputs ρ → a ∈ inputsBelow f

/-- A map to a part with the same output keeps the steps. -/
theorem keepsFrames_of_post_eq_id {s s' t : FactorisationOperad.{u + 1}} {h : s ⟶ t} {h' : s' ⟶ t}
    {r r' : Fin (FactorisationOperad.toFinPtd.obj t).card}
    (f : (⟨s, t, h, r⟩ : FactorisationOperation.{u + 1}) ⟶ ⟨s', t, h', r'⟩) (hf : f.post = 𝟙 t) :
    KeepsFrames f := by
  obtain ⟨g, p, e, m⟩ := f
  obtain rfl : p = 𝟙 t := hf
  obtain rfl : r' = r := Option.some_injective _ ((congrFun (positionMap_id _ _) r').symm.trans m)
  refine ⟨keepsLabelsAt_id t _, fun {a} ha => ?_⟩
  have hg : g ≫ h' = h := by simpa using e
  obtain ⟨a', h₁, h₂⟩ := FactorisationOperad.exists_of_comp_eq_some
    ((congrArg (fun q : s ⟶ t => q.index a) hg).trans ha.2)
  exact ⟨ha.1, a', trivial, h₁, h₂⟩

/-- Maps of operations that keep the colours keep the steps and the labels. -/
theorem keepsFrames_of_keepsColours (h : KeepsColours f.pre) (h' : KeepsColours f.post) :
    KeepsFrames f :=
  ⟨h'.keepsLabelsAt f.map_root, fun ha => (keepsSteps_of_keepsColours h h').subset_inputsBelow ha⟩

theorem KeepsFrames.keepsStart (hf : KeepsFrames f) (h : (colour ρ').isHecke = true) :
    KeepsStart f :=
  ⟨h, fun hab _ => hf.mem_inputsBelow (mem_heckeInputs_of_precedes hab).1⟩

theorem KeepsFrames.isConnectedHecke (hf : KeepsFrames f) (h : IsConnectedHecke ρ') :
    IsConnectedHecke ρ := by
  refine ⟨f.post.hecke_of_meets f.map_root h.isHecke, fun i j => ?_⟩
  obtain ⟨i, rfl⟩ := hf.keepsLabels.bijective.2 i
  obtain ⟨j, rfl⟩ := hf.keepsLabels.bijective.2 j
  exact hf.keepsLabels.cluster i j (h.cluster i j)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)}

/-- The discs of a part with all labels and of the whole agree, over an isomorphism of algebras. -/
theorem isIso_pushDiscHom (f : ChainPoint.Hom A B) [IsIso f.map]
    (hf : Function.Surjective (labelMap f.operation)) :
    IsIso (functionsTestHom X (pushDiscHom f (L := Set.univ) (L' := Set.univ)
      (Set.subset_univ _))) := by
  have : IsIso (pushDiscHom f (L := Set.univ) (L' := Set.univ) (Set.subset_univ _)) := by
    refine ⟨⟨inv f.map, fun q hq => ?_, fun p hp => ?_⟩, ?_, ?_⟩
    · obtain ⟨j, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
      obtain ⟨i, rfl⟩ := hf j
      exact ⟨_, (ChainNode.mem_pointsAt _).2 ⟨i, Set.mem_univ i, rfl⟩,
        (congrArg (testHom (inv f.map) ≫ ·) (f.points_eq i)).trans
          (LanglandsSpectral.testHom_inv_comp f.map _)⟩
    · obtain ⟨_, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hp
      exact hi.elim
    · exact PuncturedDiscData.Hom.ext (IsIso.hom_inv_id f.map)
    · exact PuncturedDiscData.Hom.ext (IsIso.inv_hom_id f.map)
  exact inferInstanceAs (IsIso ((algSpec (CommRingCat.of k)).map
    ((PuncturedDiscData.functionsFunctor.map _).op)))

/-- The frames of a part with all steps are those of the whole, over an isomorphism of algebras. -/
theorem bijective_push (f : ChainPoint.Hom A B) [IsIso f.map] (hf : KeepsFrames f.operation)
    (h : KeepsStart f.operation) : Function.Bijective fun s : StartFrame A => s.push f h := by
  have hd := isIso_pushDiscHom f hf.keepsLabels.bijective.2
  refine ⟨fun s s' e => ?_, fun t => ?_⟩
  · refine StartFrame.ext ((cancel_epi (functionsTestHom X (pushDiscHom f (L := Set.univ)
      (L' := Set.univ) (Set.subset_univ _)))).1 ((s.push_hom f h).symm.trans ?_))
    exact (congrArg (fun t => StartFrame.hom t ≫ _) e).trans (s'.push_hom f h)
  · have hA := hf.isConnectedHecke t.isConnected
    let e := pushTorsor f (h.start_le_lift hA.isHecke)
    refine ⟨⟨hA, inv (functionsTestHom X (pushDiscHom f (L := Set.univ)
      (L' := Set.univ) (Set.subset_univ _))) ≫ t.hom ≫ e.hom, ?_⟩, ?_⟩
    · rw [Category.assoc, Category.assoc, e.isPullback.w, ← Category.assoc t.hom, t.hom_proj,
        Category.id_comp, IsIso.inv_hom_id]
    · refine (StartFrame.eq_push ?_).symm
      rw [IsIso.hom_inv_id_assoc]

theorem bijective_pushFrame (f : ChainPoint.Hom A B) [IsIso f.map] (hf : KeepsFrames f.operation) :
    Function.Bijective (pushFrame f) := by
  have key : ∀ s : StartFrame A, ∃ h : KeepsStart f.operation, pushFrame f (some s) =
      some (s.push f h) := fun s => by
    have h := hf.keepsStart (hf.keepsLabels.isHecke s.isConnected.isHecke)
    exact ⟨h, by simp [pushFrame, h]⟩
  refine ⟨?_, ?_⟩
  · rintro (_ | s) (_ | s') e
    · rfl
    · obtain ⟨h, hs⟩ := key s'
      exact absurd (e.trans hs) (Option.some_ne_none _).symm
    · obtain ⟨h, hs⟩ := key s
      exact absurd (hs.symm.trans e) (Option.some_ne_none _)
    · obtain ⟨h, hs⟩ := key s
      obtain ⟨_, hs'⟩ := key s'
      exact congrArg some ((bijective_push f hf h).1 (Option.some_injective _
        (hs.symm.trans (e.trans hs'))))
  · rintro (_ | t)
    · exact ⟨none, rfl⟩
    · obtain ⟨s, hs⟩ := (bijective_push f hf (hf.keepsStart t.isConnected.isHecke)).2 t
      obtain ⟨h, hs'⟩ := key s
      exact ⟨some s, hs'.trans (congrArg some hs)⟩

end SatakeTheory
