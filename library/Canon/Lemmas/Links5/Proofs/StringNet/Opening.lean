/-
Graphs with legs without the vertices at the ends of the legs.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.SameGraph
import Canon.Lemmas.Links5.Proofs.StringNet.ClosePart
import Canon.Lemmas.Links5.Proofs.StringNet.Frozen
import Canon.Lemmas.Links5.Proofs.StringNet.MarkMove
import Canon.Lemmas.Published5.StringNet.StrandPieces

/-!
# Graphs with legs without the vertices at their ends

Near the boundary a graph with legs consists of the legs, up to vertices with the colour zero at
their ends. Without these vertices it is a graph whose legs end at boundary points, and an isotopy
that rests near the boundary is one of that graph.

## Main results

* `Links5.StringNet.exists_of_close`: a graph without the vertices at the ends of its legs.
* `Links5.StringNet.exists_isIsotopic_of_close`: isotopies of it.
* `Links5.StringNet.exists_open`: graphs with legs are such graphs.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Function
open scoped Manifold

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNet (SurfaceOrientation ColouredGraph lineObj)
open BordismPresentation.StringNets (squareCentre squareCentre_mem isPiece_unitSquare
  openUnitSquare_subset IsStar.shrink occursOutside_of_reparam edge_mem_support AgreeOutside.trans
  AgreeOutside.of_support)
open Canon.StringNet (BoundaryValue GraphData IsEmbeddedSquare SlicedNet unitSquare)
open Published5.StringNet (LegFamily GraphWithLegs vertex_strandEnd halfEdges_strandEnd
  exists_of_mem_support_strands mem_support_of_occurs)

universe s v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S]

section Close

variable {B : BoundaryValue S C} {D : GraphData B}

/-- The part of a graph in a disc away from the boundary points does not change when the vertices at
the ends of the legs are taken out. -/
theorem presents_of_close {h : ℂ → S} {L : List (C × Bool)} {N : SlicedNet C L}
    (hN : (topData (closeData D)).Presents h N)
    (hB : ∀ b, ∀ w ∈ N.vertices, B.point b ≠ h w.point) : D.Presents h N := by
  refine ⟨hN.segment, hN.edge_mem, fun w hw => ?_, fun v hv => ?_⟩
  · obtain ⟨v, hv, he, hc, hl⟩ := hN.vertex w hw
    induction v using Fin.addCases with
    | left v =>
      obtain ⟨he', hc'⟩ := closeData_vertexColour_left D v
      refine ⟨v, (Fin.append_left _ _ v).symm.trans hv, he'.trans he, ?_, fun i => ?_⟩
      · rw [← hc, ← hc', Category.assoc, eqToHom_trans]
      · obtain ⟨a, φ, ha, h1⟩ := hl i
        exact ⟨a, φ, closeData_halfEdges_left D v ▸ ha, h1⟩
    | right b => exact absurd ((Fin.append_right _ _ b).symm.trans hv) (hB b w hw)
  · have e := Fin.append_left D.vertex B.point v
    obtain ⟨w, hw, hwe⟩ := hN.vertex_mem (Fin.castAdd _ v) (mem_of_eq_of_mem e hv)
    exact ⟨w, hw, e.symm.trans hwe⟩

variable {o : Canon.SurfaceOrientation S} {U R F : Set S}

/-- Around a vertex away from the boundary points the graph is that vertex. -/
theorem exists_star_of_close (hD : Injective (topData (closeData D)).vertex) {v : Fin D.numVertices}
    (hR : R ∈ 𝓝 (D.vertex v)) (hB : ∀ b, B.point b ∉ R) {h : ℂ → S} (hh : IsEmbeddedSquare o U h)
    (hv : (topData (closeData D)).vertex (Fin.castAdd _ v) ∈ h '' unitSquare)
    (hp : (topData (closeData D)).Presents h (.vertex [] [] .empty
      ((topData (closeData D)).ends (Fin.castAdd _ v))
      ((topData (closeData D)).vertexColour (Fin.castAdd _ v)))) :
    ∃ h : ℂ → S, IsEmbeddedSquare o (R \ range B.point) h ∧ D.vertex v ∈ h '' unitSquare ∧
      D.Presents h (.vertex [] [] .empty (D.ends v) (D.vertexColour v)) := by
  have hs := isStar_of_presents hD hv hp
  have hh' := isEmbeddedSquare_halve hh
  have hc : D.vertex v = (h ∘ halve) squareCentre := (Fin.append_left _ _ v).symm.trans hs.2.2.2.1
  obtain ⟨r, hr, hg⟩ := exists_isEmbeddedSquare_homothety hh' (hc ▸ hR)
  have hs' := IsStar.shrink hh'.injOn hs
    (fun z hz => isPiece_unitSquare.frontier_subset (hs.2.1 z hz)) ⟨hr.1, hr.2.le⟩
  have hk := isEmbeddedSquare_comp hg continuous_raise injective_raise
    (image_subset_iff.1 image_raise.subset) (fun z hz => ⟨hz.1, lt_min (by linarith [hz.2.1])
      (by linarith [hz.2.1]), (min_le_right _ _).trans_lt (by linarith [hz.2.2])⟩)
    isPlaneOrientationPreservingAt_raise
  obtain ⟨he, hc'⟩ := closeData_vertexColour_left D v
  refine ⟨_, ⟨hk.isEmbedding, fun z hz => ⟨(hk.mapsTo hz).1, fun ⟨b, hb⟩ =>
    hB b (hb ▸ (hk.mapsTo hz).1)⟩, hk.positive⟩, ?_, GraphData.presents_vertex_congr he.symm
      (by simp [← hc']) (presents_of_close (presents_of_isStar _ hs') fun b w hw hb => hB b ?_)⟩
  · obtain ⟨z, hz, e⟩ : squareCentre ∈ raise '' unitSquare :=
      image_raise.symm ▸ openUnitSquare_subset squareCentre_mem
    exact ⟨z, hz, by simp [e, hc]⟩
  · obtain rfl := List.mem_singleton.1 (show w ∈ [_] from hw)
    refine hb ▸ (hk.mapsTo ?_).1
    refine (Canon.StringNet.eventPoint_single _).symm ▸ ?_
    exact ⟨by norm_num, by norm_num⟩

/-- **A graph without the vertices at the ends of its legs.** -/
theorem exists_of_close (hR : IsOpen R) (hB : ∀ b, B.point b ∉ R) (hv : ∀ v, D.vertex v ∈ R)
    (he : ∀ e, ∀ t ∈ Ioo (0 : ℝ) 1, D.edge e t ∈ R) (hleg : ∀ b, ∃! e, D.target e = .inr b)
    (hc : ∀ e b, D.target e = .inr b → D.colour e = B.colour b)
    (H : Canon.StringNet.ColouredGraph o U (∅ : BoundaryValue S C))
    (hH : H.toGraphData = topData (closeData D)) :
    ∃ G : Canon.StringNet.ColouredGraph o R B, G.toGraphData = D := by
  obtain ⟨H, h1, h2, h3, h4, h5, h6, h7, _, _, h10, h11, h12⟩ := H
  subst hH
  refine ⟨{ toGraphData := D
            vertex_injective := fun v w e => Fin.castAdd_injective _ _
              (h1 ((Fin.append_left _ _ v).trans (e.trans (Fin.append_left _ _ w).symm)))
            continuousOn_edge := h2
            edge_zero := fun e => (h3 e).trans (Fin.append_left _ _ _)
            edge_one := fun e => (h4 e).trans ?_
            edge_injOn := h5
            edge_mem := fun e t ht =>
              ⟨⟨he e t ht, (h6 e t ht).1.2⟩, fun h => (h6 e t ht).2 (.inl ?_)⟩
            edge_disjoint := h7
            existsUnique_leg := hleg
            leg_colour := hc
            nodup_halfEdges := fun v => closeData_halfEdges_left D v ▸ h10 (Fin.castAdd _ v)
            mem_halfEdges := fun v a => ?_
            star := fun v => ?_ }, rfl⟩
  · show Sum.elim _ _ (Sum.inl (finSumFinEquiv (D.target e))) = _
    rcases D.target e with v | b
    exacts [Fin.append_left _ _ v, Fin.append_right _ _ b]
  · rcases h with ⟨v, hv⟩ | ⟨b, hb⟩
    exacts [⟨_, (Fin.append_left _ _ v).trans hv⟩, ⟨_, (Fin.append_right _ _ b).trans hb⟩]
  · rw [← closeData_halfEdges_left D v]
    refine (h11 (Fin.castAdd _ v) a).trans ?_
    obtain ⟨e, _ | _⟩ := a
    · exact Sum.inl_injective.eq_iff.trans (finSumFinEquiv.injective.eq_iff (b := .inl v))
    · exact (Fin.castAdd_injective _ _).eq_iff
  · obtain ⟨h, hh, hv', hp⟩ := h12 (Fin.castAdd _ v)
    exact exists_star_of_close h1 (hR.mem_nhds (hv v)) hB hh hv' hp

/-- **Isotopies that keep the ends of the legs** are isotopies of the graph without the vertices
there. -/
theorem exists_isIsotopic_of_close (hR : IsOpen R) (hF : Rᶜ ⊆ F) (hB : ∀ b, B.point b ∉ R)
    {G : Canon.StringNet.ColouredGraph o R B}
    {Γ Γ' : Canon.StringNet.ColouredGraph o U (∅ : BoundaryValue S C)}
    (hΓ : Γ.toGraphData = topData (closeData G.toGraphData)) (hi : IsIsotopicRel F Γ Γ') :
    ∃ H : Canon.StringNet.ColouredGraph o R B,
      Γ'.toGraphData = topData (closeData H.toGraphData) ∧ G.IsIsotopic H := by
  obtain ⟨Γ, _, _, _, _, _, _, _, _, _, _, _, _⟩ := Γ
  subst hΓ
  obtain ⟨p, γ, hp, hγ, ⟨hp0, hγ0⟩, hpγ, h1⟩ := hi
  let D (t : ℝ) : GraphData B :=
    { G.toGraphData with vertex := p t ∘ Fin.castAdd _, edge := γ t }
  have hD : ∀ t ∈ Icc (0 : ℝ) 1, { topData (closeData G.toGraphData) with
      vertex := p t, edge := γ t } = topData (closeData (D t)) := fun t ht => by
    have hpt : p t = Fin.append (p t ∘ Fin.castAdd _) B.point := funext fun v => by
      induction v using Fin.addCases with
      | left v => exact (Fin.append_left (p t ∘ Fin.castAdd _) _ v).symm
      | right b =>
        have hb := Fin.append_right G.vertex B.point b
        exact ((hpγ t ht).1.1 _ (.inl (hF fun h => hB b (hb ▸ h)))).trans
          (hb.trans (Fin.append_right _ _ b).symm)
    exact congrArg (fun q => { topData (closeData G.toGraphData) with
      vertex := q, edge := γ t }) hpt
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∃ H : Canon.StringNet.ColouredGraph o R B,
      H.toGraphData = D t := fun t ht => by
    obtain ⟨⟨hv, he⟩, H, hH⟩ := hpγ t ht
    refine exists_of_close hR hB (fun v => ?_) (fun e s hs => ?_) G.existsUnique_leg G.leg_colour H
      (hH.trans (hD t ht))
    · by_contra h
      obtain ⟨g, hg, ⟨z, hz, hzv⟩, -⟩ := G.star v
      exact h (mem_of_eq_of_mem ((hv _ (.inr (hF h))).trans (Fin.append_left _ _ v))
        (hzv ▸ (hg.mapsTo hz).1))
    · by_contra h
      exact h (mem_of_eq_of_mem (he e s (Ioo_subset_Icc_self hs) (.inr (hF h)))
        (G.edge_mem e s hs).1.1)
  have hI := right_mem_Icc.2 (zero_le_one (α := ℝ))
  obtain ⟨H, hH⟩ := key 1 hI
  exact ⟨H, h1.trans ((hD 1 hI).trans (hH ▸ rfl)), fun t => p t ∘ Fin.castAdd _, γ, fun v => hp _,
    hγ, ⟨funext fun v => (congrFun hp0 _).trans (Fin.append_left _ _ v), hγ0⟩, key, hH⟩

end Close

section Open

/-- Numbers can be changed so that the last ones are given ones. -/
theorem exists_equiv_natAdd {n N : ℕ} {w : Fin n → Fin N} (hw : Function.Injective w) :
    ∃ (m : ℕ) (e : Fin (m + n) ≃ Fin N), ∀ i, e (Fin.natAdd m i) = w i := by
  classical
  exact ⟨_, finSumFinEquiv.symm.trans (((Fintype.equivFin ↥(range w)ᶜ).symm.sumCongr
    (Equiv.ofInjective w hw)).trans ((Equiv.sumComm _ _).trans (Equiv.Set.sumCompl (range w)))),
    fun i => by simp⟩

variable [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {U R F F' O : Set S} {φ : ℝ → S → S} {V : LegFamily C U}

omit [Preadditive C] in
/-- **A graph with its vertices numbered anew.** -/
theorem exists_renumber (Γ : ColouredGraph C σ U) {n : ℕ} (e : Fin n ≃ Fin Γ.numVertices)
    {vertex : Fin n → S} {source target : Fin Γ.numEdges → Fin n}
    {halfEdges : Fin n → List (Fin Γ.numEdges × Bool)}
    {c : ∀ v, 𝟙_ C ⟶ lineObj ((halfEdges v).map fun a => (Γ.colour a.1, a.2))}
    (hv : ∀ v, vertex v = Γ.vertex (e v)) (hs : ∀ j, e (source j) = Γ.source j)
    (ht : ∀ j, e (target j) = Γ.target j) (hh : ∀ v, halfEdges v = Γ.halfEdges (e v))
    (hc : ∀ v, c v ≫ eqToHom (by rw [hh]) = Γ.vertexColour (e v)) :
    ∃ G : ColouredGraph C σ U, G.toGraphData =
      ⟨n, Γ.numEdges, vertex, Γ.edge, source, target, Γ.colour, halfEdges, c⟩ ∧
      G.AgreeOutside Γ.toGraphData ∅ := by
  obtain rfl : vertex = Γ.vertex ∘ e := funext hv
  obtain rfl : source = e.symm ∘ Γ.source := funext fun j => e.eq_symm_apply.2 (hs j)
  obtain rfl : target = e.symm ∘ Γ.target := funext fun j => e.eq_symm_apply.2 (ht j)
  obtain rfl : halfEdges = Γ.halfEdges ∘ e := funext hh
  refine ⟨{ numVertices := n
            numEdges := Γ.numEdges
            vertex := Γ.vertex ∘ e
            edge := Γ.edge
            source := e.symm ∘ Γ.source
            target := e.symm ∘ Γ.target
            colour := Γ.colour
            halfEdges := Γ.halfEdges ∘ e
            vertexColour := c
            vertex_injective := Γ.vertex_injective.comp e.injective
            vertex_mem := fun v => Γ.vertex_mem _
            isPLPath := Γ.isPLPath
            edge_zero := fun j => by simpa using Γ.edge_zero j
            edge_one := fun j => by simpa using Γ.edge_one j
            edge_injOn := Γ.edge_injOn
            edge_mem := fun j t ht => ⟨(Γ.edge_mem j t ht).1, fun ⟨v, hv⟩ =>
              (Γ.edge_mem j t ht).2 ⟨e v, hv⟩⟩
            edge_disjoint := Γ.edge_disjoint
            nodup_halfEdges := fun v => Γ.nodup_halfEdges _
            mem_halfEdges := fun v a => (Γ.mem_halfEdges _ a).trans (by simp [Equiv.symm_apply_eq])
            star := fun v => ?_ }, rfl, ?_⟩
  · obtain ⟨h, hh, h1, h2, h3, h4, h5, h6, h7⟩ := Γ.star (e v)
    exact ⟨h, hh, h1, h2, h3, h4, h5, fun w hw => e.injective (h6 _ hw), h7⟩
  · have hid : ∀ j, StrictMonoOn (id : ℝ → ℝ) (Icc 0 1) ∧ ContinuousOn (id : ℝ → ℝ) (Icc 0 1) ∧
        (id 0 : ℝ) = 0 ∧ (id 1 : ℝ) = 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, Γ.edge j (id t) = Γ.edge j t :=
      fun j => ⟨strictMonoOn_id, continuousOn_id, rfl, rfl, fun _ _ => rfl⟩
    refine ⟨occursOutside_of_reparam _ _ _ e id (fun _ => id) (fun _ => rfl) hid fun v =>
      ⟨rfl, (List.map_id _).symm, rfl, hc v⟩,
      occursOutside_of_reparam _ _ _ e.symm id (fun _ => id) (fun _ => rfl) hid fun v => ?_⟩
    obtain ⟨v, rfl⟩ := e.surjective v
    rw [e.symm_apply_apply]
    exact ⟨rfl, (List.map_id _).symm, rfl, by simpa using (hc v).symm⟩

/-- At the end of a leg there is a vertex of the colour zero with one half-edge. -/
theorem exists_vertex_end (Γ : GraphWithLegs σ U V) (i : Fin V.1.length) (hi : V.1[i].1 1 ∉ U) :
    ∃ w a, Γ.vertex w = V.1[i].1 1 ∧ Γ.vertexColour w = 0 ∧ Γ.halfEdges w = [(a, false)] ∧
      Γ.colour a = V.1[i].2 := by
  obtain ⟨K, hKU, -, -, -, ha⟩ := Γ.agree
  have hx := vertex_strandEnd V.1 i false
  obtain ⟨w, hw, he, hc, -⟩ := ha _ fun h => hi (hKU (hx ▸ h))
  rw [BordismPresentation.StringNet.GraphData.ends, halfEdges_strandEnd] at he
  obtain ⟨⟨a, b⟩, h1, h2⟩ := List.map_eq_singleton_iff.1 he.symm
  obtain ⟨h3, rfl⟩ := Prod.ext_iff.1 h2
  exact ⟨w, a, hw.trans hx, hc.symm.trans Limits.zero_comp, h1, h3⟩

/-- **A graph with legs has vertices at the ends of its legs** and is without them a graph whose
legs end at boundary points. -/
theorem exists_open [T2Space S] (h : IsSqueeze σ V R F F' O φ) (Γ : GraphWithLegs σ U V) :
    ∃ (G : Canon.StringNet.ColouredGraph (topOrientation σ) R (endValue V))
      (Γ' : GraphWithLegs σ U V),
      Γ'.toGraphData = closeData G.toGraphData ∧ Γ'.AgreeOutside Γ.toGraphData ∅ := by
  have hend : ∀ i : Fin V.1.length, V.1[i].1 1 ∉ R := fun i => h.end_notMem _ (List.getElem_mem _)
  choose w a hw hw0 hwa hwc using fun i => exists_vertex_end Γ i fun hi => hend i (h.subset hi)
  obtain ⟨m, e, he⟩ := exists_equiv_natAdd (w := w) fun i j e =>
    (endValue V).point_injective ((hw i).symm.trans (e ▸ hw j))
  obtain rfl : w = fun i => e (Fin.natAdd m i) := funext fun i => (he i).symm
  beta_reduce at hw hw0 hwa
  -- no edge starts at the end of a leg
  have hsrc : ∀ j, ∃ v, e (Fin.castAdd _ v) = Γ.source j := fun j => by
    obtain ⟨v, hv⟩ := e.surjective (Γ.source j)
    induction v using Fin.addCases with
    | left v => exact ⟨v, hv⟩
    | right i => simpa [hwa i] using (Γ.mem_halfEdges _ (j, true)).2 hv.symm
  choose src hsrc using hsrc
  let D : GraphData (endValue V) :=
    { numVertices := m
      numEdges := Γ.numEdges
      vertex := fun v => Γ.vertex (e (Fin.castAdd _ v))
      edge := Γ.edge
      source := src
      target := fun j => finSumFinEquiv.symm (e.symm (Γ.target j))
      colour := Γ.colour
      halfEdges := fun v => Γ.halfEdges (e (Fin.castAdd _ v))
      vertexColour := fun v => Γ.vertexColour (e (Fin.castAdd _ v)) ≫ toEnds _ }
  have htar : ∀ j i, D.target j = .inr i ↔ j = a i := fun j i => by
    refine finSumFinEquiv.symm_apply_eq.trans (e.symm_apply_eq.trans
      ((Γ.mem_halfEdges (e (Fin.natAdd m i)) (j, false)).symm.trans ?_))
    simp [hwa i]
  have hvx : ∀ v, (closeData D).vertex v = Γ.vertex (e v) := fun v => by
    induction v using Fin.addCases with
    | left v => exact Fin.append_left _ _ v
    | right i => exact (Fin.append_right _ _ i).trans (hw i).symm
  have hhe : ∀ v, (closeData D).halfEdges v = Γ.halfEdges (e v) := fun v => by
    induction v using Fin.addCases with
    | left v => exact closeData_halfEdges_left D v
    | right i =>
      refine (closeData_halfEdges_right D i).trans (Eq.trans ?_ (hwa i).symm)
      simp_rw [htar]
      rw [List.filter_eq, List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange _)]
      rfl
  have hen : ∀ v, (closeData D).ends v = Γ.ends (e v) := fun v =>
    congrArg (List.map fun j : Fin Γ.numEdges × Bool => (Γ.colour j.1, j.2)) (hhe v)
  have hcol : ∀ v, (closeData D).vertexColour v ≫ eqToHom (congrArg lineObj (hen v)) =
      Γ.vertexColour (e v) := fun v => by
    induction v using Fin.addCases with
    | left v =>
      simp only [closeData, D, toEnds, Fin.addCases_left, Category.assoc]
      erw [eqToHom_trans, eqToHom_trans]
      exact Category.comp_id _
    | right i =>
      simp only [closeData, Fin.addCases_right, Limits.zero_comp]
      exact (hw0 i).symm
  obtain ⟨Γ', hΓ', hag⟩ := exists_renumber Γ.toColouredGraph e hvx hsrc (fun j =>
    (congrArg e (finSumFinEquiv.apply_symm_apply _)).trans (e.apply_symm_apply _)) hhe hcol
  -- outside `K` there are only the legs, which leave `R` at their ends
  obtain ⟨K, hKU, hK, ha⟩ := Γ.agree
  have hR : ∀ x ∈ Γ.support, x ∈ R ∨ ∃ i : Fin V.1.length, x = Γ.vertex (e (Fin.natAdd m i)) := by
    intro x hx
    by_cases hxK : x ∈ K
    · exact .inl (h.subset (hKU hxK))
    obtain ⟨p, hp, t, ht, rfl⟩ := exists_of_mem_support_strands
      (mem_support_of_occurs Γ.toColouredGraph hK.isClosed ha.1 hx hxK)
    rcases ht.2.lt_or_eq with h1 | rfl
    · exact .inl (h.leg_mem p hp ⟨ht.1, h1⟩)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      exact .inr ⟨⟨i, hi⟩, (hw ⟨i, hi⟩).symm⟩
  have hv : ∀ v, D.vertex v ∈ R := fun v => by
    refine (hR _ (.inl (mem_range_self (e (Fin.castAdd _ v))))).resolve_right ?_
    rintro ⟨i, hi⟩
    have := congrArg Fin.val (e.injective (Γ.vertex_injective hi))
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  have hE : ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, D.edge j t ∈ R := fun j t ht => by
    refine (hR _ (edge_mem_support _ j (Ioo_subset_Icc_self ht))).resolve_right ?_
    rintro ⟨i, hi⟩
    exact (Γ.edge_mem j t ht).2 ⟨_, hi.symm⟩
  obtain ⟨G, hG⟩ := exists_of_close h.isOpen hend hv hE
    (fun i => ⟨a i, (htar _ i).2 rfl, fun j hj => (htar j i).1 hj⟩)
    (fun j i hj => (htar j i).1 hj ▸ hwc i) (topGraph Γ') (congrArg topData hΓ')
  exact ⟨G, { Γ' with agree := ⟨K, hKU, hK, AgreeOutside.trans
    (AgreeOutside.of_support hag (by simp) (by simp)) ha⟩ },
    hΓ'.trans (congrArg closeData hG).symm, hag⟩

end Open

end Links5.StringNet

end
