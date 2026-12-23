/-
Hexagons of cut systems in place of the pentagons.
-/
import Canon.Lemmas.Surface.CutSystem.Hexagons
import Canon.Lemmas.Surface.CutSystem.Proofs.PentagonCurves
import Canon.Surface.CutSystem.Proofs

/-!
# Hexagons in place of pentagons

The complex of cut systems with cells along triangles, squares and hexagons, as Harer has it, and
the one with pentagons in place of the hexagons have the same null-homotopic closed paths.

## Main results

* `Surface.CutSystem.walkHomotopic_hexagonCells_iff`
* `Surface.CutSystem.isSimplyConnectedWith_hexagonCells`
-/

open Set SimpleGraph

/-- Walks homotopic across some cells are homotopic across others which fill the boundaries of the
first. -/
theorem SimpleGraph.WalkHomotopic.of_forall_nil {V : Type*} {G : SimpleGraph V}
    {F K : ∀ u, Set (G.Walk u u)} (hF : ∀ u, ∀ c ∈ F u, WalkHomotopic K c .nil) {u v : V}
    {p q : G.Walk u v} (h : WalkHomotopic F p q) : WalkHomotopic K p q := by
  induction h with
  | refl p => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | backtrack p h q => exact .backtrack p h q
  | cell p hc q => exact .append_left p ((hF _ _ hc).append_right q)

namespace Surface.CutSystem

variable {X : Type*} [TopologicalSpace X] {g : ℕ}

/-- A path round a pentagon is null-homotopic across triangles, squares and hexagons. -/
theorem IsPentagon.walkHomotopic_hexagonCells {w : Fin 5 → CutSystem X g} (h : IsPentagon w)
    {p : (moveGraph X g).Walk (w 0) (w 0)} (hp : p.support = List.ofFn w ++ [w 0]) :
    WalkHomotopic (hexagonCells X g) p .nil := by
  obtain ⟨A, x, hA, k₀, k₁, k₂, k₃, k₄, h1, h0⟩ := h
  obtain ⟨e⟩ := (w 0).isOfType.nonempty_homeomorph_standardCollar
  obtain ⟨v⟩ := Canon.StandardSurface.nonempty_cutVertex g
  have : ConnectedSpace (Canon.StandardCollar.surface g).carrier :=
    inferInstanceAs (ConnectedSpace (Canon.HandlebodyProfile.Surface g))
  have hmap : ∀ {s : CutSystem X g} {a c : CurveClass X}, s.curves = insert a (insert c A) →
      (s.map e.symm).curves = insert (CurveClass.map e.symm a)
        (insert (CurveClass.map e.symm c) (CurveClass.map e.symm '' A)) := fun h => by
    simp [CutSystem.map, h, image_insert_eq]
  obtain ⟨b, f, S, hb, hf, hbf, l₀, l₁, l₂, l₃⟩ :=
    Canon.CutVertex.exists_curves_beside_pentagon (Canon.StandardCollar.surface g).orientation v
      (w := fun k => (w k).map e.symm) (A := CurveClass.map e.symm '' A)
      (y := fun k => CurveClass.map e.symm (x k))
      (by rw [ncard_image_of_injective _ (CurveClass.map_injective _), hA]) (hmap k₀) (hmap k₁)
      (hmap k₂) (hmap k₃) (fun k => by rw [CurveClass.intersection_map, h1])
      fun k => by rw [CurveClass.intersection_map, h0]
  have hinv : ∀ a, CurveClass.map e (CurveClass.map e.symm a) = a := fun a => by
    rw [← CurveClass.map_trans, e.symm_trans_self, CurveClass.map_refl]
  have hback : ∀ {T : CutSystem (Canon.StandardCollar.surface g).carrier g} {a : CurveClass X}
      {c : CurveClass (Canon.StandardCollar.surface g).carrier},
      T.curves = insert (CurveClass.map e.symm a) (insert c (CurveClass.map e.symm '' A)) →
      (T.map e).curves = insert a (insert (CurveClass.map e c) A) := fun h => by
    simp [CutSystem.map, h, image_insert_eq, image_image, hinv]
  refine walkHomotopic_pentagon (S := fun k => (S k).map e) (b := CurveClass.map e b)
    (f := CurveClass.map e f) hA k₀ k₁ k₂ k₃ k₄ h1 h0 (fun k => ?_) (fun k => ?_) ?_ (hback l₀)
    (hback l₁) (hback l₂) (hback l₃) hp
  · rw [← hinv (x k), CurveClass.intersection_map, hb]
  · rw [← hinv (x k), CurveClass.intersection_map, hf]
  · rw [CurveClass.intersection_map, hbf]

/-- **Hexagons in place of pentagons.**  Two paths of simple moves are homotopic across triangles,
squares and hexagons exactly when they are homotopic across triangles, squares and pentagons. -/
theorem walkHomotopic_hexagonCells_iff {s t : CutSystem X g} {p q : (moveGraph X g).Walk s t} :
    WalkHomotopic (hexagonCells X g) p q ↔ WalkHomotopic (cells X g) p q := by
  refine ⟨.of_forall_nil fun u c hc => ?_, .of_forall_nil fun u c hc => ?_⟩
  · obtain hc | hc | ⟨w, ⟨A, -, hA, -⟩, -⟩ := hc
    · exact .of_mem (.inl hc)
    · exact .of_mem (.inr (.inl hc))
    · exact (isSimplyConnectedWith_cells_proved u.isOfType (by omega)).2 u c
  · obtain hc | hc | ⟨w, hw, rfl, hp⟩ := hc
    · exact .of_mem (.inl hc)
    · exact .of_mem (.inr (.inl hc))
    · exact hw.walkHomotopic_hexagonCells hp

/-- On a closed connected orientable surface of genus at least one the complex of cut systems with
cells along the triangles, squares and hexagons is simply connected. -/
theorem isSimplyConnectedWith_hexagonCells (hX : IsOfType X g 0 0) (hg : 1 ≤ g) :
    IsSimplyConnectedWith (hexagonCells X g) :=
  have h := isSimplyConnectedWith_cells_proved hX hg
  ⟨h.1, fun u p => walkHomotopic_hexagonCells_iff.2 (h.2 u p)⟩

end Surface.CutSystem
