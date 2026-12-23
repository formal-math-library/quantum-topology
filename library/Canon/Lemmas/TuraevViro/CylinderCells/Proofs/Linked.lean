/-
Decomposed cylinders along linked complexes.
-/
import Canon.Bridge.Proofs.Stellar.CloseUp
import Canon.Bridge.Proofs.Stellar.LinkedOrientation
import Canon.Lemmas.TuraevViro.CellMoves.OrientedComplex
import Canon.Lemmas.TuraevViro.CylinderCells.Starring
import Canon.Lemmas.TuraevViro.CylinderCells.VertexNames

/-!
# Decomposed cylinders along linked complexes

The complexes on the way from one triangulation of a cylinder to another one are closed up by a cone
over their boundary.  A predicate of decomposed cylinders that is kept by the moves of Balsam and
Kirillov holds for one of them exactly when it holds for all.

## Main definitions

* `TuraevViro.HasCylinder`: a complex that consists of the cells of a decomposed cylinder and of a
  cone over its ends.

## Main results

* `TuraevViro.hasCylinder_iff_of_linked`: linked complexes share their decomposed cylinders.
-/

universe s

namespace TuraevViro

open BordismPresentation.StringNet Canon.Stellar DecomposedCylinder Function
  PreAbstractSimplicialComplex Set
open scoped Manifold

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {T : TriangulationB (S × Icc (0 : ℝ) 1)}

/-- The 2-cells of the ends in terms of their darts. -/
theorem IsPositiveOrder.isOver_iff_isCarried {V : Type} {P : V → V → V → V → Prop}
    (h : IsPositiveOrder P) {p : V} {car : V → Finset (Fin T.numVertices)}
    {X : DecomposedCylinder σ} : X.IsOver (h.darts p)
      (fun t => T.simplex (car t.1.1 ∪ car t.1.2.1 ∪ car t.1.2.2)) ↔
    ∃ (κ : (Σ p, X.cobordism.manifold.Dart p) → _) (out : X.D ⊕ X.D' → _),
      X.cobordism.HasDarts (h.darts p) κ out ∧ X.IsCarried T car fun y => (out y).1 := by
  refine exists_congr fun κ => exists_congr fun out => and_congr_right fun hX => ?_
  have hf (x) : (h.darts p).flip (out (.inl x)) = out (.inl (X.M.flip x)) := hX.flip_out (.inl x)
  simp only [image_image, hf]
  refine ⟨fun hc => ⟨fun x => ?_, hc.2⟩, fun hc => ⟨fun x => ?_, hc.target_cell⟩⟩
  · simpa only [X.M.flip_flip] using hc.1 (X.M.flip x)
  · simpa only [X.M.flip_flip] using hc.source_cell (X.M.flip x)

section

variable {V V' : Type} [DecidableEq V] [DecidableEq V'] {p : V} {p' : V'}
  {car : V → Finset (Fin T.numVertices)} {car' : V' → Finset (Fin T.numVertices)}
  {q : DecomposedCylinder σ → Prop} {L : PreAbstractSimplicialComplex V}

variable (T car q L p) in
/-- The complex `L` is an oriented singular 3-manifold.  Its simplices without the vertex `p` are
the cells of a decomposed cylinder with the property `q`, and the 2-cells of the ends are carried by
`T`. -/
def HasCylinder : Prop :=
  ∃ (P : Set (Fin 4 → V)) (hL : L.IsSingularManifold) (hP : L.IsOrientation P)
    (X : DecomposedCylinder σ) (κ : (Σ p, X.cobordism.manifold.Dart p) → _) (out : X.D ⊕ X.D' → _),
    X.cobordism.HasDarts ((hP.isPositiveOrder hL).darts p) κ out ∧
      X.IsCarried T car (fun y => (out y).1) ∧ q X

theorem hasCylinder_iff : HasCylinder T p car q L ↔ ∃ (P : Set (Fin 4 → V))
    (hL : L.IsSingularManifold) (hP : L.IsOrientation P), ∃ X : DecomposedCylinder σ,
      X.IsOver ((hP.isPositiveOrder hL).darts p)
        (fun t => T.simplex (car t.1.1 ∪ car t.1.2.1 ∪ car t.1.2.2)) ∧ q X := by
  simp only [IsPositiveOrder.isOver_iff_isCarried, ← exists_and_right, and_assoc, HasCylinder]

omit [DecidableEq V] [DecidableEq V'] in
theorem vec_mem_image_iff {e : V → V'} {P : Set (Fin 4 → V)} {a b c d : V'} :
    ![a, b, c, d] ∈ (fun t => e ∘ t) '' P ↔
      ∃ a' b' c' d', ![a', b', c', d'] ∈ P ∧ e a' = a ∧ e b' = b ∧ e c' = c ∧ e d' = d := by
  constructor
  · rintro ⟨t, ht, e⟩
    refine ⟨t 0, t 1, t 2, t 3, ?_, congrFun e 0, congrFun e 1, congrFun e 2, congrFun e 3⟩
    convert ht using 1
    funext i
    fin_cases i <;> rfl
  · rintro ⟨a, b, c, d, ht, rfl, rfl, rfl, rfl⟩
    refine ⟨_, ht, ?_⟩
    funext i
    fin_cases i <;> rfl

/-- Renaming the vertices. -/
theorem hasCylinder_map_iff {e : V → V'} (he : InjOn e L.vertices) (hp : ∀ x, e x = p' ↔ x = p)
    (hcar : ∀ x ∈ L.vertices, car' (e x) = car x) :
    HasCylinder T p' car' q (L.map e) ↔ HasCylinder T p car q L := by
  rw [hasCylinder_iff, hasCylinder_iff]
  have key {P : Set (Fin 4 → V)} (hL : L.IsSingularManifold) (hP : L.IsOrientation P)
      (hL' : (L.map e).IsSingularManifold)
      (hP' : (L.map e).IsOrientation ((fun t => e ∘ t) '' P)) (X : DecomposedCylinder σ) :=
    have hv {t : Fin 4 → V} (h : t ∈ P) (i : Fin 4) : t i ∈ L.vertices :=
      subset_vertices_of_mem (hP.1 _ h).2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    (hP.isPositiveOrder hL).isOver_iff_of_map (hP'.isPositiveOrder hL') (X := X) hp
      (fun h h' => he (hv h 0) (hv h' 0)) vec_mem_image_iff
      (G := fun t => T.simplex (car t.1 ∪ car t.2.1 ∪ car t.2.2))
      (G' := fun t => T.simplex (car' t.1 ∪ car' t.2.1 ∪ car' t.2.2)) fun h =>
        congrArg T.simplex (congrArg₂ _ (congrArg₂ _ (hcar _ (hv h 0)) (hcar _ (hv h 1)))
          (hcar _ (hv h 2)))
  constructor
  · rintro ⟨P', hL', hP', hX⟩
    have hL := IsSingularManifold.of_map he hL'
    obtain ⟨P, hP, rfl⟩ := hP'.exists_image_eq he
    exact ⟨P, hL, hP, hX.imp fun X => And.imp_left (key hL hP hL' hP' X).2⟩
  · rintro ⟨P, hL, hP, hX⟩
    have hL' := hL.map_of_injOn he
    have hP' := hP.map_of_injOn he
    exact ⟨_, hL', hP', hX.imp fun X => And.imp_left (key hL hP hL' hP' X).1⟩

/-- Starring an edge. -/
theorem hasCylinder_stellarSubdivision_iff [T2Space S] (hq : ∀ X Y, Erases X Y → (q X ↔ q Y))
    {u v w : V} (huv : u ≠ v) (he : {u, v} ∈ L.faces) (hw : w ∉ L.vertices) (hp : p ∉ s(u, v))
    (hwp : w ≠ p) (hcar : car w = car u ∪ car v) :
    HasCylinder T p car q (L.stellarSubdivisionB {u, v} w) ↔ HasCylinder T p car q L := by
  rw [hasCylinder_iff, hasCylinder_iff]
  have key {P : Set (Fin 4 → V)} (hL : L.IsSingularManifold) (hP : L.IsOrientation P)
      (hL' : (L.stellarSubdivisionB {u, v} w).IsSingularManifold)
      (hP' : (L.stellarSubdivisionB {u, v} w).IsOrientation
        (PreAbstractSimplicialComplex.stellarOrientation P {u, v} w)) :=
    have := hP'.finite_orderedTriangle hL' p
    (hP.isStarring huv he hw).exists_isOver_iff (hP.isPositiveOrder hL) (hP'.isPositiveOrder hL')
      hp hwp hcar hq T.simplex (hP.exists_vec_mem hL huv he)
  constructor
  · rintro ⟨P', hL', hP', hX⟩
    have hL := IsSingularManifold.of_stellarSubdivision he hw hL'
    obtain ⟨P, hP, rfl⟩ := hP'.exists_stellarOrientation_eq hL.2.1 he hw
    exact ⟨P, hL, hP, (key hL hP hL' hP').1 hX⟩
  · rintro ⟨P, hL, hP, hX⟩
    have hL' := hL.stellarSubdivisionB he hw
    have hP' := hP.stellarOrientation hL he hw
    exact ⟨_, hL', hP', (key hL hP hL' hP').2 hX⟩

end

/-- **Linked complexes share their decomposed cylinders.** -/
theorem hasCylinder_iff_of_linked [T2Space S] {U : Type} [DecidableEq U]
    {car : U → Finset (Fin T.numVertices)} {q : DecomposedCylinder σ → Prop}
    (hq : ∀ X Y, Erases X Y → (q X ↔ q Y)) {B K : Set (Finset (Fin T.numVertices))}
    (hB : IsLowerSet B) (h₀ : ∅ ∈ B) {A A' : Set (Finset U)} (h : Linked car K A A') :
    HasCylinder T none (fun x => x.elim ∅ car) q (generated (closeUp car B A)) ↔
      HasCylinder T none (fun x => x.elim ∅ car) q (generated (closeUp car B A')) := by
  induction h with
  | rel A A' h =>
    cases h with
    | edge u v w hA huv hwu hwv hw hcw =>
      have hC : IsComplex (closeUp car B A) := hA.closeUp hB h₀
      have hw' : some w ∉ verts (closeUp car B A) := fun h => hw (mem_verts_of_some_mem h)
      rw [closeUp_starEdge hcw]
      by_cases he : {some u, some v} ∈ closeUp car B A
      · rw [generated_starEdge hC (by simpa) (by simpa) hw',
          hasCylinder_stellarSubdivision_iff hq (by simpa)
            ((mem_generated hC).2 ⟨Finset.insert_nonempty _ _, he⟩)
            (fun h => hw' (vertices_generated_subset h)) (by simp) (by simp) hcw]
      · rw [starEdge_eq_self (fun s hs hsub => he (hC.mono hs hsub)) hw']
    | rename e hA he hcar =>
      have hC : IsComplex (closeUp car B A) := hA.closeUp hB h₀
      rw [closeUp_image hcar, generated_image hC, hasCylinder_map_iff
          ((injOn_map_verts_closeUp he).mono vertices_generated_subset)
          fun _ => Option.map_eq_none_iff]
      rintro (_ | x) hx
      exacts [rfl, hcar x (mem_verts_of_some_mem (vertices_generated_subset hx))]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end TuraevViro
