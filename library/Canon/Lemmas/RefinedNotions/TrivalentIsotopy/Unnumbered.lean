/-
Trivalent tangles with other numbers and their Gauss diagrams.
-/
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.ReadRenamed
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.Renamed
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.SpaceIsotopy
import Canon.Lemmas.WFoam.Numbering.Permute
import Mathlib.Data.List.GetD

/-!
# The numbers of the vertices and of the closed components

The vertices and the closed components of trivalent tangles and of their Gauss diagrams are
numbered. The numbers serve as names only: when a tangle gets other numbers, so does its Gauss
diagram. So tangles are isotopic apart from their numbers exactly when their Gauss diagrams are.

## Main definitions

The names are in the namespace `RefinedNotions.TrivalentIsotopy`.

* `renumbered`: a Gauss diagram with other numbers.

## Main results

* `IsDiagramOf.rename`: the Gauss diagram of a tangle with other numbers.
* `IsDiagramOf.exists_isotopic_renumbered_iff`: isotopy of tangles without numbers.
-/

open Published3 Diagram.Layered WFoamB WFoamB.Diagram WFoamB.SKTG
open Function (Injective)

namespace RefinedNotions.TrivalentIsotopy

variable {t : List (TangleEnd Label)} {ρ : Renaming} {σ τ : Equiv.Perm ℕ} {d d' : Diagram Bool}

/-! ### Other numbers -/

/-- The exchange of the numbers of the vertices by `σ` and of those of the closed components by
`τ`. -/
def Renaming.perm (σ τ : Equiv.Perm ℕ) : Renaming where
  loop k := .loop (τ k)
  number := σ

/-- The list `L` with its entry `k` at the place `σ k`, when there is such a place. -/
def permuted {α : Type*} (σ : Equiv.Perm ℕ) (x : α) (L : List α) : List α :=
  (List.range L.length).map fun k => L.getD (σ.symm k) x

theorem map_permuted {α β : Type*} (f : α → β) (σ : Equiv.Perm ℕ) (x : α) (L : List α) :
    (permuted σ x L).map f = permuted σ (f x) (L.map f) := by
  simp only [permuted, List.map_map, List.length_map, List.getD_map]
  rfl

/-- The Gauss diagram `d` with other numbers: the vertex `k` gets the number `σ k`, and the closed
component `k` gets the number `τ k`. -/
def renumbered (σ τ : Equiv.Perm ℕ) (d : Diagram Bool) : Diagram Bool :=
  (d.permute σ 1).setLoops (permuted τ [] d.loops)

theorem lookup_map {α β γ : Type*} [DecidableEq α] [DecidableEq β] {f : α → β} (hf : Injective f)
    (L : List (α × γ)) (a : α) : (L.map (Prod.map f id)).lookup (f a) = L.lookup a := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    obtain ⟨b, c⟩ := b
    simp only [List.map_cons, Prod.map_apply, List.lookup_cons, ih, id]
    by_cases h : a = b
    · simp [h]
    · simp [beq_eq_false_iff_ne.2 h, beq_eq_false_iff_ne.2 (hf.ne h)]

theorem Renaming.injective_label_perm (σ τ : Equiv.Perm ℕ) :
    Injective (Renaming.perm σ τ).label := by
  rintro (_ | i) (_ | j) h
  · rfl
  · cases h
  · cases h
  · exact congrArg Label.loop (τ.injective (Label.loop.inj h))

/-- The Gauss diagram of a picture with other numbers. -/
theorem gauss_rename (ht : ∀ a ∈ t, a.1 = .edge) {w : Picture [] t}
    (hσ : ∀ k, σ k < (gauss w).vertices.length ↔ k < (gauss w).vertices.length)
    (hτ : ∀ k, τ k < (gauss w).loops.length ↔ k < (gauss w).loops.length) :
    gauss ((Renaming.perm σ τ).picture (List.forall_mem_nil _) ht w) =
      renumbered σ τ (gauss w) := by
  set ρ := Renaming.perm σ τ
  have hr : read [] (ρ.picture (List.forall_mem_nil _) ht w).1 = ρ.reading (read [] w.1) :=
    ρ.read_map_layer σ.injective w.1
  have hv : couponsOf (ρ.picture (List.forall_mem_nil _) ht w).1 = (couponsOf w.1).map ρ.vertex :=
    ρ.couponsOf_map_layer w.1
  have h1 : ((List.range ((couponsOf w.1).map ρ.vertex).length).map fun n =>
      (((couponsOf w.1).map ρ.vertex).find? fun v => v.number = n).elim true Vertex.sign) =
        (renumbered σ τ (gauss w)).vertices := by
    change _ = (List.range (gauss w).vertices.length).map fun k =>
      (gauss w).vertices.getD (σ.symm k) true
    rw [List.length_map, ← length_vertices_gauss]
    refine List.map_congr_left fun k hk => ?_
    obtain ⟨k, rfl⟩ := σ.surjective k
    have hk := (hσ k).1 (List.mem_range.1 hk)
    rw [Equiv.symm_apply_apply, List.getD_eq_getElem?_getD, gauss]
    change _ = (((List.range _).map _)[k]?).getD true
    rw [List.getElem?_map, List.getElem?_range (length_vertices_gauss w ▸ hk), List.find?_map,
      Option.map_some, Option.getD_some]
    have h : (fun v => decide (v.number = σ k)) ∘ ρ.vertex = fun v => decide (v.number = k) :=
      funext fun v => decide_eq_decide.2 σ.injective.eq_iff
    rw [h]
    cases (couponsOf w.1).find? fun v => v.number = k <;> rfl
  have h2 : ((List.range (ρ.reading (read [] w.1)).2.length).map fun k =>
      ((ρ.reading (read [] w.1)).2.lookup (.loop k)).getD []) =
        (renumbered σ τ (gauss w)).loops := by
    change (List.range ((read [] w.1).2.map _).length).map _ =
      (List.range (gauss w).loops.length).map fun k => (gauss w).loops.getD (τ.symm k) []
    rw [List.length_map, ← length_loops_gauss]
    refine List.map_congr_left fun k hk => ?_
    obtain ⟨k, rfl⟩ := τ.surjective k
    have hk := (hτ k).1 (List.mem_range.1 hk)
    rw [Equiv.symm_apply_apply, List.getD_eq_getElem?_getD, gauss]
    change _ = (((List.range _).map _)[k]?).getD []
    rw [List.getElem?_map, List.getElem?_range (length_loops_gauss w ▸ hk), Option.map_some,
      Option.getD_some]
    exact congrArg (Option.getD · [])
      (lookup_map (Renaming.injective_label_perm σ τ) (read [] w.1).2 (.loop k))
  rw [gauss, hr, hv, h1, h2]
  rfl

theorem map_range_perm_iff {n : ℕ} :
    ((List.range n).map σ).Perm (List.range n) ↔ ∀ k, σ k < n ↔ k < n :=
  (List.perm_ext_iff_of_nodup (List.nodup_range.map σ.injective) List.nodup_range).trans
    (σ.surjective.forall.trans (forall_congr' fun k => by
      rw [List.mem_map_of_injective σ.injective, List.mem_range, List.mem_range]
      exact iff_comm))

/-- The numbers of a picture still begin at zero after an exchange. -/
theorem IsNumbered.rename (ht : ∀ a ∈ t, a.1 = .edge) {w : Picture [] t} (hw : IsNumbered w)
    (hσ : ∀ k, σ k < (gauss w).vertices.length ↔ k < (gauss w).vertices.length)
    (hτ : ∀ k, τ k < (gauss w).loops.length ↔ k < (gauss w).loops.length) :
    IsNumbered ((Renaming.perm σ τ).picture (List.forall_mem_nil _) ht w) := by
  set ρ := Renaming.perm σ τ
  have hr : read [] (ρ.picture (List.forall_mem_nil _) ht w).1 = ρ.reading (read [] w.1) :=
    ρ.read_map_layer σ.injective w.1
  have hv : couponsOf (ρ.picture (List.forall_mem_nil _) ht w).1 =
      (couponsOf w.1).map ρ.vertex := ρ.couponsOf_map_layer w.1
  constructor
  · rw [hv, List.length_map, List.map_map]
    have h := (hw.vertices.map σ).trans (map_range_perm_iff.2 (length_vertices_gauss w ▸ hσ))
    rwa [List.map_map] at h
  · rw [hr]
    have h := (hw.components.map ρ.label).trans
      ((List.Perm.of_eq (by rw [List.map_map, List.map_map]; rfl)).trans
        ((map_range_perm_iff.2 (length_loops_gauss w ▸ hτ)).map Label.loop))
    change ((List.map _ (read [] w.1).2).map _).Perm ((List.range (List.map _ _).length).map _)
    rw [List.map_map] at h ⊢
    rwa [List.length_map]

theorem renumbered_of_relisted (h : Relisted d d') :
    Relisted (renumbered σ τ d) (renumbered σ τ d') := by
  obtain ⟨he, hv, hc, hx, hs, hl⟩ := h
  refine ⟨he, congrArg (renumberTypes σ.symm) hv, hc, hx, hs.map _, ?_⟩
  simp only [bind_pure_comp, List.map_eq_map, List.map_map] at hl ⊢
  exact (map_permuted _ τ [] d'.loops).trans
    ((congrArg (permuted τ _) hl).trans (map_permuted _ τ [] d.loops).symm)

theorem renumbered_of_renumber (h : WFoamB.Renumber d d') :
    WFoamB.Renumber (renumbered σ τ d) (renumbered σ τ d') := by
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  refine ⟨a, ha, b, hb, ?_⟩
  have h1 := map_permuted (List.map (Mark.map fun c => if c = a then b else if c = b then a else c))
    τ [] d.loops
  have h2 : ((d.swapChords a b).mapEnds (End.map id σ id)).strands =
      ((d.mapEnds (End.map id σ id)).swapChords a b).strands := by
    change List.map _ (List.map _ _) = List.map _ (List.map _ _)
    rw [List.map_map, List.map_map]
    rfl
  exact congrArg₂ (fun S L => Diagram.mk d.ends (renumberTypes σ.symm d.vertices) d.caps S L
    (d.swapChords a b).chords) h2 h1.symm

/-- Diagrams that describe the same diagram in the plane have as many vertices and closed
components. -/
theorem IsRewritten.length_eq (h : IsRewritten d d') :
    d'.vertices.length = d.vertices.length ∧ d'.loops.length = d.loops.length := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | tail _ h ih =>
    obtain ⟨_, hv, -, -, -, hl⟩ | ⟨a, -, b, -, rfl⟩ := h
    · refine ⟨(congrArg List.length hv).trans ih.1, Eq.trans ?_ ih.2⟩
      simpa using congrArg List.length hl
    · exact ⟨ih.1, (List.length_map _).trans ih.2⟩

/-- **The Gauss diagram of a tangle with other numbers.** -/
theorem IsDiagramOf.rename (ht : ∀ a ∈ t, a.1 = .edge)
    {G : FramedGraph (RibbonDiagramB.boundary (row [])) (RibbonDiagramB.boundary (row t))}
    (h : IsDiagramOf d G) (hσ : ∀ k, σ k < d.vertices.length ↔ k < d.vertices.length)
    (hτ : ∀ k, τ k < d.loops.length ↔ k < d.loops.length) :
    IsDiagramOf (renumbered σ τ d)
      ((Renaming.perm σ τ).framedGraph (List.forall_mem_nil _) ht G) := by
  obtain ⟨D, w, hG, hD, hw, hr⟩ := h
  obtain ⟨hv, hl⟩ := hr.length_eq
  rw [hv] at hσ
  rw [hl] at hτ
  refine ⟨_, _, hG.rename _ ht _, (hD.parts _ ht).2.2 _, hw.rename ht hσ hτ, ?_⟩
  rw [gauss_rename ht hσ hτ]
  exact Relation.ReflTransGen.lift (renumbered σ τ)
    (fun _ _ h => h.imp renumbered_of_relisted renumbered_of_renumber) _ _ hr

/-! ### Isotopy without numbers -/

/-- An exchange after which the numbers still begin at zero keeps the numbers in use. -/
theorem IsNumbered.lt_iff (ht : ∀ a ∈ t, a.1 = .edge) {w : Picture [] t} (hw : IsNumbered w)
    (h : IsNumbered ((Renaming.perm σ τ).picture (List.forall_mem_nil _) ht w)) :
    (∀ k, σ k < (gauss w).vertices.length ↔ k < (gauss w).vertices.length) ∧
      ∀ k, τ k < (gauss w).loops.length ↔ k < (gauss w).loops.length := by
  set ρ := Renaming.perm σ τ
  have hr : read [] (ρ.picture (List.forall_mem_nil _) ht w).1 = ρ.reading (read [] w.1) :=
    ρ.read_map_layer σ.injective w.1
  have hv : couponsOf (ρ.picture (List.forall_mem_nil _) ht w).1 =
      (couponsOf w.1).map ρ.vertex := ρ.couponsOf_map_layer w.1
  obtain ⟨h1, h2⟩ := h
  rw [hv, List.length_map, List.map_map] at h1
  rw [hr] at h2
  rw [length_loops_gauss, length_vertices_gauss]
  refine ⟨map_range_perm_iff.1 ((hw.vertices.map σ).symm.trans ?_), map_range_perm_iff.1 ?_⟩
  · rwa [List.map_map]
  · have h3 := (hw.components.map ρ.label).symm.trans ((List.Perm.of_eq ?_).trans h2)
    · change (((List.range _).map Label.loop).map ρ.label).Perm
        ((List.range (List.map _ _).length).map _) at h3
      rw [List.length_map, List.map_map] at h3
      refine (List.map_perm_map_iff (f := Label.loop) fun _ _ => Label.loop.inj).1 ?_
      rwa [List.map_map]
    · change _ = (List.map _ _).map _
      rw [List.map_map, List.map_map]
      rfl

/-- **Isotopy of trivalent tangles without numbers**: two tangles are isotopic after an exchange of
numbers exactly when their Gauss diagrams are. -/
theorem IsDiagramOf.exists_isotopic_renumbered_iff
    {G G' : FramedGraph (RibbonDiagramB.boundary (row [])) (RibbonDiagramB.boundary (row t))}
    (h : IsDiagramOf d G) (h' : IsDiagramOf d' G') (ht : IsEnds t) :
    (∃ σ τ : Equiv.Perm ℕ, (∀ k, σ k < d.vertices.length ↔ k < d.vertices.length) ∧
      (∀ k, τ k < d.loops.length ↔ k < d.loops.length) ∧ Isotopic (renumbered σ τ d) d') ↔
      ∃ σ τ, ((Renaming.perm σ τ).framedGraph (List.forall_mem_nil _) ht.2 G).IsIsotopic G' := by
  refine exists₂_congr fun σ τ => ⟨fun ⟨hσ, hτ, e⟩ =>
    ((h.rename ht.2 hσ hτ).isotopic_iff h' ht).1 e, fun e => ?_⟩
  obtain ⟨D, w, hG, hD, hw, hr⟩ := id h
  obtain ⟨D', w', hG', hD', hw', -⟩ := id h'
  have e₁ : w'.Isotopic ((Renaming.perm σ τ).picture (List.forall_mem_nil _) ht.2 w) :=
    (hD'.isDeformableTo_iff ((hD.parts _ ht.2).2.2 _)).1 (FramedGraph.isIsotopic_ofDiagram_iff.1
      ((hG'.symm.trans _ _ _ (e.symm)).trans _ _ _ (hG.rename _ ht.2 _)))
  obtain ⟨hσ, hτ⟩ := hw.lt_iff ht.2 (hw'.of_isotopic ht.2 e₁)
  obtain ⟨hv, hl⟩ := hr.length_eq
  rw [← hv] at hσ
  rw [← hl] at hτ
  exact ⟨hσ, hτ, ((h.rename ht.2 hσ hτ).isotopic_iff h' ht).2 e⟩

end RefinedNotions.TrivalentIsotopy
