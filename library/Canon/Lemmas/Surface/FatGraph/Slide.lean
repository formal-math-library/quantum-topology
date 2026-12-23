/-
Sliding the vertex of a bundle across the dart under it.
-/
import Canon.Lemmas.Surface.FatGraph.Contract.Forest
import Canon.Lemmas.Surface.FatGraph.SlideClosure
import Canon.Lemmas.Surface.FatGraph.SubdivideGrowth

/-!
# The slide of a bundle

A map with a bundle lifts to the graph in which the bundle runs over a leaf edge of its own.  When
this edge is collapsed the strands at the vertex of the bundle disappear from the images.

* `Surface.FatGraph.FatMap.IsBundle.liftMap`: the lift of the map.
* `Surface.FatGraph.FatMap.IsBundle.slide`: a map read on the slid vertex, after a map into the
  source whose images keep a letter.
* `Surface.FatGraph.FatMap.IsBundle.slide_word`: its images.
* `Surface.FatGraph.FatMap.IsBundle.homotopic_slide`: its map of blown up spaces.
-/

noncomputable section

open scoped Classical

namespace Surface

namespace FatGraph

variable {G H K : FatGraph}

/-- The middle copy spans an edge which can be collapsed. -/
theorem isCollapsibleEdge_mid (H : FatGraph) (h : H.Dart) :
    (splitGraph H h).IsCollapsibleEdge (SplitDart.mid H h) := by
  have hne : ∀ p, (splitGraph H h).SameVertex (SplitDart.mid H h) p → p = SplitDart.mid H h :=
    fun _ e => eq_mid_of_sameVertex e
  refine ⟨fun e => (splitGraph H h).τ_ne _ (hne _ e), fun e => e.2 rfl, Or.inr fun e => ?_⟩
  let r : SplitDart H h := ⟨(H.τ h, 0), fun _ k => absurd rfl k⟩
  have n₁ : r ≠ SplitDart.mid H h := fun k => H.τ_ne h (congrArg (fun p => p.1.1) k)
  have n₂ : (SplitDart.mid H h).rev ≠ SplitDart.mid H h := (splitGraph H h).τ_ne _
  have hv : (splitGraph H h).SameVertex ((SplitDart.mid H h).rev) r :=
    (splitGraph_sameVertex _ _).2 ((splitSameVertex_of_ne n₂ n₁).2 (SameVertex.refl H (H.τ h)))
  exact absurd (congrArg (fun p => p.1.2) (hv.eq_of_left e))
    (show ¬ ((1 : Fin 3) = 0) by decide)

/-- Filtering a concatenation forgets the pieces which vanish. -/
theorem flatMap_eq_flatMap_filter {α β : Type*} (F : α → List β) (keep : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, keep x = false → F x = []) →
      l.flatMap F = (l.filter keep).flatMap F
  | [], _ => rfl
  | a :: l, h => by
    have ih := flatMap_eq_flatMap_filter F keep l fun x hx => h x (List.mem_cons_of_mem _ hx)
    by_cases ha : keep a = true
    · simp [ha, ih]
    · simp only [Bool.not_eq_true] at ha
      simp [ha, ih, h a List.mem_cons_self ha]

namespace FatMap

namespace IsBundle

variable {g : FatMap G H} {h : H.Dart} {s₀ : g.Strands} (hB : g.IsBundle h s₀)

/-- The lift of the map to the split graph. -/
def liftMap : FatMap G (splitGraph H h) :=
  hB.lift.comp g.split

/-- The map is its lift followed by the projection. -/
theorem comp_liftMap : (splitProj H h).comp hB.liftMap = g := by
  rw [liftMap, ← FatMap.comp_assoc, hB.comp_lift, g.unit_comp_split]

/-- The images under the lift. -/
theorem liftMap_word (d : G.Dart) :
    hB.liftMap.word d = (g.split.word d).map (g.bundleDart h s₀) := by
  rw [liftMap, comp_word]
  exact List.map_eq_flatMap.symm

include hB in
/-- The strands with an end at the vertex are those over the middle edge. -/
theorem onEdge_bundleDart_iff (s : g.Strands) :
    (splitGraph H h).OnEdge (SplitDart.mid H h) (g.bundleDart h s₀ s) ↔ g.Touches s₀ s := by
  refine or_congr hB.bundleDart_eq_mid_iff ?_
  rw [← hB.bundleDart_eq_mid_iff, bundleDart_rev]
  exact ⟨fun e => by rw [e]; exact SplitDart.rev_rev _,
    fun e => (SplitDart.rev_rev (g.bundleDart h s₀ s)).symm.trans (congrArg SplitDart.rev e)⟩

include hB in
/-- The kept image is the lifted image without the middle edge, projected. -/
theorem keptImage_eq (d : G.Dart) :
    g.keptImage s₀ d = ((hB.liftMap.word d).filter
      fun x => ¬ (splitGraph H h).OnEdge (SplitDart.mid H h) x).map fun x => x.1.1 := by
  rw [hB.liftMap_word, List.filter_map, List.map_map, keptImage]
  refine congrArg₂ List.map rfl (List.filter_congr fun s _ => ?_)
  exact decide_eq_decide.2 (not_congr (hB.onEdge_bundleDart_iff s).symm)

variable (q : FatMap K G) (hq : ∀ z, ∃ d ∈ q.word z, g.keptImage s₀ d ≠ [])

include hq in
/-- Every image under the lift keeps a dart off the middle edge. -/
theorem exists_not_onEdge (z : K.Dart) : ∃ x ∈ (hB.liftMap.comp q).word z,
    ¬ (splitGraph H h).OnEdge (SplitDart.mid H h) x := by
  obtain ⟨d, hd, hne⟩ := hq z
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
  rw [hB.keptImage_eq, List.mem_map] at he
  obtain ⟨x, hx, -⟩ := he
  simp only [List.mem_filter, decide_eq_true_eq] at hx
  exact ⟨x, List.mem_flatMap.2 ⟨d, hd, hx.1⟩, hx.2⟩

/-- **The slide**, read after a map into the source whose images keep a letter. -/
def slide : FatMap K H :=
  ((splitProj H h).comp (collapseInsert (isCollapsibleEdge_mid H h))).comp
    ((hB.liftMap.comp q).collapseEdge (isCollapsibleEdge_mid H h) (hB.exists_not_onEdge q hq))

/-- **The images of the slide** are the kept images. -/
theorem slide_word (z : K.Dart) :
    (hB.slide q hq).word z = (q.word z).flatMap (g.keptImage s₀) := by
  have hins : ∀ x : ((splitGraph H h).collapseEdge (isCollapsibleEdge_mid H h)).Dart,
      ((splitProj H h).comp (collapseInsert (isCollapsibleEdge_mid H h))).word x =
        [x.1.1.1] := by
    intro x
    have hleaf : ∀ y, ¬ (splitGraph H h).OnEdge (SplitDart.mid H h) y →
        ¬ (splitGraph H h).SameVertex (SplitDart.mid H h) y :=
      fun y hy e => hy (Or.inl (eq_mid_of_sameVertex e))
    rw [comp_word]
    show ((splitGraph H h).insertWord (SplitDart.mid H h) x.1).flatMap _ = _
    rw [insertWord, insertPre, insertPre, if_neg (hleaf _ x.2),
      if_neg (hleaf _ fun e => x.2 (onEdge_τ_iff.1 e))]
    rfl
  rw [slide, comp_word, show ((splitProj H h).comp
      (collapseInsert (isCollapsibleEdge_mid H h))).word
    = fun x => [x.1.1.1] from funext hins, ← List.map_eq_flatMap]
  rw [show (fun x : ((splitGraph H h).collapseEdge (isCollapsibleEdge_mid H h)).Dart => x.1.1.1)
    = (fun y : SplitDart H h => y.1.1) ∘ Subtype.val from rfl, ← List.map_map,
    map_val_collapseEdge_word, comp_word, List.filter_flatMap, List.map_flatMap]
  exact congrArg (List.flatMap · (q.word z)) (funext fun d => (hB.keptImage_eq d).symm)

/-- **The slide is homotopic to the given map.** -/
theorem homotopic_slide {P : C(K.blowUp.Space, G.blowUp.Space)}
    {Q : C(G.blowUp.Space, H.blowUp.Space)} {M : C(K.blowUp.Space, H.blowUp.Space)}
    (hP : q.IsBlowUpSpaceMap P) (hQ : g.IsBlowUpSpaceMap Q)
    (hM : (hB.slide q hq).IsBlowUpSpaceMap M) : M.Homotopic (Q.comp P) := by
  set he := isCollapsibleEdge_mid H h
  set k := hB.liftMap.comp q
  obtain ⟨C, hC⟩ := (k.collapseEdge he (hB.exists_not_onEdge q hq)).exists_isBlowUpSpaceMap
  obtain ⟨I, hI⟩ := (collapseInsert he).exists_isBlowUpSpaceMap
  obtain ⟨R, hR⟩ := (splitProj H h).exists_isBlowUpSpaceMap
  obtain ⟨RI, hRI⟩ := ((splitProj H h).comp (collapseInsert he)).exists_isBlowUpSpaceMap
  obtain ⟨L, hL⟩ := hB.liftMap.exists_isBlowUpSpaceMap
  obtain ⟨N, hN⟩ := k.exists_isBlowUpSpaceMap
  have hdel : N.Homotopic (I.comp C) :=
    FatMap.IsBlowUpSpaceMap.homotopic_collapseEdge he _ hI hC hN
  open ContinuousMap in
  have h₁ : M.Homotopic (R.comp (I.comp C)) :=
    (hC.homotopic_comp hRI hM).trans (Homotopic.comp (hI.homotopic_comp hR hRI) (.refl C))
  have h₂ : (R.comp N).Homotopic ((R.comp L).comp P) :=
    Homotopic.comp (.refl R) (hP.homotopic_comp hL hN)
  have h₃ : Q.Homotopic (R.comp L) :=
    hL.homotopic_comp hR (by rw [hB.comp_liftMap]; exact hQ)
  exact ((h₁.trans (ContinuousMap.Homotopic.comp (.refl R) hdel.symm)).trans h₂).trans
    (ContinuousMap.Homotopic.comp h₃.symm (.refl P))

end IsBundle

end FatMap

end FatGraph

end Surface

end
