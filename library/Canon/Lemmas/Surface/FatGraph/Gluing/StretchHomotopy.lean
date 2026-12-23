/-
The stretched map of the glued surface is homotopic to the map of the fat graph.
-/
import Canon.Lemmas.Surface.FatGraph.BlowUpVertices
import Canon.Lemmas.Surface.FatGraph.Gluing.StretchEdges
import Canon.Lemmas.Surface.FatGraph.Gluing.StretchVertices

/-!
# The stretched map on the graph

Read on the thickening, the stretched homeomorphism restricts to the graph as a map homotopic to
the blown up map of the fat graph: the tail paths join the images of the vertices, they agree at
one vertex, and they carry every dart into its image.

These are auxiliary results for the proof of the classification of mapping classes.

* `Surface.FatGraph.FatMap.Folding.exists_identification_homotopic`.
-/

noncomputable section

open Set unitInterval OnePoint
open scoped Topology Classical

namespace Surface

namespace FatGraph

variable {G : FatGraph}

/-- A dart of the blown up graph is at the vertex of the chosen dart of its tail. -/
theorem blowUp_sameVertex_inl_rep (x : G.blowUp.Dart) :
    G.blowUp.SameVertex x (.inl (FatMap.rep G (tailDart G x))) := by
  have h : G.blowUp.SameVertex x (.inl (tailDart G x)) := by
    rcases x with d | ⟨d, _ | _⟩
    · exact SameVertex.refl _ _
    · exact blowUp_sameVertex_inr_inl d
    · exact (blowUp_sameVertex_inl_inr d.2).symm
  by_cases hm : tailDart G x ∈ G.marked
  · rwa [FatMap.rep_of_mem hm]
  · exact h.trans (blowUp_sameVertex_inl (FatMap.sameVertex_rep _).symm hm)

theorem rep_tailDart_σ (x : G.blowUp.Dart) :
    FatMap.rep G (tailDart G (G.blowUp.σ x)) = FatMap.rep G (tailDart G x) := by
  have h : G.blowUp.SameVertex x (G.blowUp.σ x) := sameVertex_σ x
  by_cases hm : tailDart G x ∈ G.marked
  · rw [tailDart_eq_of_mem h hm]
  · exact (FatMap.rep_eq_rep (sameVertex_tailDart h) hm).symm

namespace FatMap

theorem blowUpBase_eq (g : FatMap G G) (x : G.blowUp.Dart) :
    g.blowUpBase x = .inl (g.first (rep G (tailDart G x))).over := by
  rw [g.over_first]
  rcases x with d | ⟨d, _ | _⟩
  · rfl
  · simp only [blowUpBase, tailDart, rep_of_mem ((G.σ_mem_marked _).2 d.2)]
    rfl
  · simp only [blowUpBase, tailDart, rep_of_mem d.2]
    rfl

namespace Folding

open Rectangles

variable {g : FatMap G G} {R : g.Folding}

/-- A walk is the path between the roots of its ends. -/
theorem sameClass_map_toPath {u v : G.blowUp.Dart} {a b : G.Dart} {l m : List G.blowUp.Dart}
    (h : G.blowUp.IsWalk u l v) (h' : G.blowUp.IsWalk (.inl a) m (.inl b)) (hu : u = .inl a)
    (hv : v = .inl b) (hl : l = m) :
    (h.toPath.map G.blowUp.toThickening.continuous).SameClass (rootWalk h') := by
  subst hu hv hl
  exact (sameClass_rootWalk h').symm

namespace Identification

variable (J : R.Identification) [T2Space G.blowUp.Thickening]
  [LocallyCompactSpace G.blowUp.Thickening]

theorem tailPath_congr {a b : G.Dart} (h : a = b) :
    (J.tailPath a).SameClass (J.tailPath b) := by
  subst h
  exact Path.SameClass.refl _

/-- Along the junction from the chosen dart of a vertex. -/
theorem sameClass_tailPath_rep {d e : G.Dart} (h : G.SameVertex d e)
    (hde : d ∉ G.marked ∨ d = e) :
    ((J.tailPath d).trans
        (rootWalk (g.isWalk_junction (g.sameVertex_over (g.sameVertex_first h))))).SameClass
      (J.tailPath e) := by
  by_cases hd : d ∉ G.marked
  · exact J.sameClass_tailPath_junction h hd
  · obtain rfl := hde.resolve_left hd
    exact ((Path.SameClass.refl _).comp (rootWalk_nil _ (g.junction_self _))).trans
      (Path.sameClass_trans_refl _)

/-- **The stretched map of the surface acts on the graph as the map of the graph.** -/
theorem homotopic_push {gb : WalkMap G.blowUp G.blowUp}
    {F : C(G.blowUp.Space, G.blowUp.Space)} (hw : gb.word = g.blowUpWord)
    (hb : gb.base = g.blowUpBase) (hF : gb.IsSpaceMap F) :
    (J.push.comp G.blowUp.toThickening).Homotopic (G.blowUp.toThickening.comp F) := by
  let τ' := G.blowUp.τ
  let rp : G.blowUp.Dart → G.Dart := fun x => rep G (tailDart G x)
  have hbase : ∀ x, gb.base x = .inl (g.first (rp x)).over := fun x => by
    rw [hb]
    exact g.blowUpBase_eq x
  have hsrc : ∀ x, (J.push.comp G.blowUp.toThickening) (Space.mk x 0) =
      J.push (G.cover (rp x) (rootPt (rp x) 0)) := fun x => by
    rw [cover_rootPt_zero, ← (blowUp_sameVertex_inl_rep x).mk_zero_eq]
    rfl
  have htgt : ∀ x, (G.blowUp.toThickening.comp F) (Space.mk x 0) =
      G.cover (g.first (rp x)).over (rootPt (g.first (rp x)).over 0) := fun x => by
    rw [cover_rootPt_zero, ← hbase, ContinuousMap.comp_apply, hF.map_vertex]
  let c : ∀ x, Path ((J.push.comp G.blowUp.toThickening) (Space.mk x 0))
      ((G.blowUp.toThickening.comp F) (Space.mk x 0)) :=
    fun x => (J.tailPath (rp x)).cast (hsrc x) (htgt x)
  have hc : ∀ x, (c x).SameClass (J.tailPath (rp x)) := fun x => Path.sameClass_cast _ _ _
  refine homotopic_of_paths c (fun x => (hc _).trans
    ((J.tailPath_congr (rep_tailDart_σ x)).trans (hc x).symm)) ?_
  let P : ∀ x : G.blowUp.Dart, Path _ _ := fun x => (isWalk_singleton (G := G.blowUp) x).toPath
  -- the image of a dart is its word
  have himg : ∀ x {a b : G.Dart} {m : List G.blowUp.Dart}
      (h' : G.blowUp.IsWalk (.inl a) m (.inl b)), a = (g.first (rp x)).over →
      b = (g.first (rp (τ' x))).over → g.blowUpWord x = m →
      ((P x).map (G.blowUp.toThickening.comp F).continuous).SameClass (rootWalk h') := by
    intro x a b m h' ha hb' hm
    refine (Path.sameClass_of_forall
      (q := ((P x).map F.continuous).map G.blowUp.toThickening.continuous) fun _ => rfl).trans
      (((Path.sameClass_of_homotopic ((isWalk_singleton x).homotopic_map_toPath hF)).trans
        (Path.sameClass_cast _ _ _)).image _ |>.trans
          (sameClass_map_toPath _ h' (by rw [hbase, ha]) (by rw [hbase, hb']) ?_))
    simp [WalkMap.wordImage, hw, hm]
  -- it is enough to do it for one dart of each pair
  suffices key : ∀ d, (((P (.inl d)).map (J.push.comp G.blowUp.toThickening).continuous).trans
        (c (τ' (.inl d)))).SameClass ((c (.inl d)).trans
          ((P (.inl d)).map (G.blowUp.toThickening.comp F).continuous)) ∧
      ∀ hd : d ∈ G.marked,
        (((P (.inr (⟨d, hd⟩, true))).map (J.push.comp G.blowUp.toThickening).continuous).trans
          (c (τ' (.inr (⟨d, hd⟩, true))))).SameClass ((c (.inr (⟨d, hd⟩, true))).trans
            ((P (.inr (⟨d, hd⟩, true))).map (G.blowUp.toThickening.comp F).continuous)) by
    rintro (d | ⟨d, _ | _⟩)
    · exact (key d).1
    · -- backwards
      set y : G.blowUp.Dart := .inr (d, true)
      have hy : τ' y = .inr (d, false) := rfl
      have hrev : ∀ (f : C(G.blowUp.Space, G.blowUp.Thickening)),
          ((P (τ' y)).map f.continuous).SameClass ((P y).map f.continuous).symm := fun f =>
        Path.sameClass_of_forall fun t => by
          show f ((isWalk_singleton (G := G.blowUp) y).revWalk.toPath t) = _
          rw [(isWalk_singleton (G := G.blowUp) y).toPath_revWalk]
          rfl
      refine ((hrev _).comp (Path.sameClass_of_forall
        (q := (c y).cast ((key d.1).2 d.2).left_eq rfl) fun _ => rfl)).trans
          (((key d.1).2 d.2).swap.trans ?_)
      exact (Path.sameClass_of_forall (q := c (τ' y)) fun _ => rfl).comp
        ((Path.sameClass_cast _ _ _).trans (hrev _).symm)
    · exact (key d.1).2 d.2
  refine fun d => ⟨?_, fun hd => ?_⟩
  · -- an edge
    set e := rep G d
    set e' := rep G (G.τ d)
    have hv : G.SameVertex e d := sameVertex_rep d
    have hv' : G.SameVertex (G.τ d) e' := (sameVertex_rep _).symm
    have hor : ∀ a, rep G a ∉ G.marked ∨ rep G a = a := fun a =>
      if h : a ∈ G.marked then .inr (rep_of_mem h) else .inl fun h' => h (rep_mem_marked.1 h')
    have hJ := g.isWalk_junction (g.sameVertex_over (g.sameVertex_first hv))
    have hJ' := g.isWalk_junction (g.sameVertex_over (g.sameVertex_first hv'))
    have hW := isWalk_innerWord_length (g := g) d
    have hword : g.blowUpWord (.inl d) = g.junction (g.first e) (g.first d) ++
        g.innerWord d (g.word d).length ++ g.junction (g.first (G.τ d)) (g.first e') :=
      g.edgeWord_eq d
    have hedge : ((P (.inl d)).map (J.push.comp G.blowUp.toThickening).continuous).SameClass
        ((edgePath d).map J.push.continuous) :=
      (Path.sameClass_of_forall
        (q := ((P (.inl d)).map G.blowUp.toThickening.continuous).map J.push.continuous)
        fun _ => rfl).trans ((sameClass_edge d).image J.push)
    have hend : ((J.tailPath (G.τ d)).trans (rootWalk hJ')).SameClass (J.tailPath e') :=
      J.sameClass_tailPath_rep hv' ((hor (G.τ d)).imp
        (fun h h' => h (rep_mem_marked.2 h')) Eq.symm)
    refine (hedge.comp ((hc (τ' (.inl d))).trans hend.symm)).trans
      (Path.SameClass.trans ?_ ((hc (.inl d)).symm.comp
        (himg _ ((hJ.append hW).append hJ') rfl rfl hword).symm))
    refine (Path.sameClass_assoc _ _ _).symm.trans
      (((J.sameClass_edge_tailPath d).comp (Path.SameClass.refl _)).trans
        ((((J.sameClass_tailPath_rep hv (hor d)).symm.comp (Path.SameClass.refl _)).comp
          (Path.SameClass.refl _)).trans ?_))
    exact (((Path.sameClass_assoc _ _ _).trans
      ((Path.SameClass.refl _).comp (rootWalk_append hJ hW).symm)).comp
        (Path.SameClass.refl _)).trans ((Path.sameClass_assoc _ _ _).trans
          ((Path.SameClass.refl _).comp (rootWalk_append (hJ.append hW) hJ').symm))
  · -- a dart of a circle
    set y : G.blowUp.Dart := .inr (⟨d, hd⟩, true)
    have hσ : G.σ d ∈ G.marked := (G.σ_mem_marked d).2 hd
    have e1 : rp y = d := rep_of_mem hd
    have e2 : rp (τ' y) = G.σ d := rep_of_mem hσ
    have hcirc : ((P y).map (J.push.comp G.blowUp.toThickening).continuous).SameClass
        ((rootPath d 0 1).map J.push.continuous) :=
      (Path.sameClass_of_forall
        (q := ((P y).map G.blowUp.toThickening.continuous).map J.push.continuous)
        fun _ => rfl).trans ((sameClass_circle hd).image J.push)
    refine (hcirc.comp (((hc _).trans (J.tailPath_congr e2)).trans
      (Path.sameClass_cast _ _ _).symm)).trans ((J.sameClass_tailPath_circle hd).trans
        (((J.tailPath_congr e1).symm.trans (hc y).symm).comp
          (himg y _ (by rw [e1]) (by rw [e2]) rfl).symm))

end Identification

/-- **An identification in which the stretched map is homotopic to the map of the graph.** -/
theorem exists_identification_homotopic (R : g.Folding) [T2Space G.blowUp.Thickening]
    [LocallyCompactSpace G.blowUp.Thickening]
    (hchart : ∀ z : G.blowUp.Thickening,
      ∃ c : OpenPartialHomeomorph G.blowUp.Thickening ℂ, z ∈ c.source)
    {gb : WalkMap G.blowUp G.blowUp} {F : C(G.blowUp.Space, G.blowUp.Space)}
    (hw : gb.word = g.blowUpWord) (hb : gb.base = g.blowUpBase) (hF : gb.IsSpaceMap F) :
    ∃ (Fr : R.Frame) (tube : G.Dart → ℝ × ℝ → OnePoint G.blowUp.Thickening),
      Fr.IsStemTubes tube ∧ ∃ (Ψ : ↥(R.puncturesᶜ) ≃ₜ G.blowUp.Thickening)
        (Φ : ↥(R.puncturesᶜ) ≃ₜ ↥(R.puncturesᶜ)),
        (∀ x : ↥(R.puncturesᶜ), (Ψ x : OnePoint G.blowUp.Thickening) = Fr.foldMap tube x) ∧
        (∀ x, (Φ x : R.panels.Space) = R.stretch x) ∧
        (((Ψ : C(_, _)).comp ((Φ : C(↥(R.puncturesᶜ), ↥(R.puncturesᶜ))).comp
          (Ψ.symm : C(_, _)))).comp G.blowUp.toThickening).Homotopic
          (G.blowUp.toThickening.comp F) := by
  obtain ⟨Fr, tube, hT, Ψ, hΨ⟩ := R.exists_identification hchart
  exact ⟨Fr, tube, hT, Ψ, R.stretchOff, hΨ, R.coe_stretchOff,
    Identification.homotopic_push ⟨Fr, tube, hT, Ψ, hΨ⟩ hw hb hF⟩

end Folding

end FatMap

end FatGraph

end Surface

end
