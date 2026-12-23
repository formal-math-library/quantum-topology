/-
The regions of the first stage meet each edge once.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.EmbeddedRegions
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.Invariants

/-!
# The edges at a hexagon of the first stage

An edge of the first stage is one of the tetrahedra, known by its two vertices, or it cuts off a
vertex in a face, and then it is known by the vertex and the face. A hexagon has one edge of each
kind for each pair and each vertex of its face, as the four vertices of a tetrahedron differ.

## Main results

* `IsStageData.hasEmbeddedRegions_start`.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles PatternedComplex TruncatedTetrahedron Stage

variable {V : Type*} [DecidableEq V] {n : ℕ} {v : Fin n → Fin 4 → V}

namespace TruncatedTetrahedron

/-- The flip of a short edge stays at its vertex, and one side of it is a triangle there. -/
theorem flip_of_short : ∀ x : Dart, x.2.1 ≠ x.2.2 → (flip x).2.1 ≠ (flip x).2.2 ∧
    (flip x).1 = x.1 ∧ ∃ a, (region x = .hexagon a ∧ region (flip x) = .triangle x.1) ∨
      (region (flip x) = .hexagon a ∧ region x = .triangle x.1) := by
  decide +kernel

/-- A long edge of a hexagon is known by its two ends. -/
theorem eq_of_long_hexagon : ∀ x y : Dart, x.2.1 = x.2.2 → y.2.1 = y.2.2 →
    region x = region y →
    ({x.1, farEnd x} : Finset (Fin 4)) = {y.1, farEnd y} → x = y := by
  decide +kernel

/-- A short edge of a hexagon is known by its vertex. -/
theorem eq_of_short_hexagon : ∀ (x y : Dart) (a : Fin 4), x.2.1 ≠ x.2.2 → y.2.1 ≠ y.2.2 →
    region x = .hexagon a → region y = .hexagon a → x.1 = y.1 → x = y := by
  decide +kernel

end TruncatedTetrahedron

namespace Stage

variable (v) in
/-- The name of the edge of a dart: its two vertices, or its vertex and face. -/
def edgeName (d : Fin n × Dart) : Finset V ⊕ (V × Finset V) :=
  if d.2.2.1 = d.2.2.2 then .inl (({d.2.1, farEnd d.2} : Finset (Fin 4)).image (v d.1))
  else .inr (v d.1 d.2.1, match region d.2, region (TruncatedTetrahedron.flip d.2) with
    | .hexagon a, _ => faceSet v (d.1, a)
    | _, .hexagon a => faceSet v (d.1, a)
    | _, _ => ∅)

/-- The two sides of an edge have one name. -/
theorem edgeName_flip (d : Fin n × Dart) :
    edgeName v (d.1, TruncatedTetrahedron.flip d.2) = edgeName v d := by
  by_cases hl : d.2.2.1 = d.2.2.2
  · obtain ⟨f₁, f₂, f₃⟩ := flip_of_long _ hl
    simp only [edgeName, if_pos hl, if_pos f₃, f₁, f₂, Finset.pair_comm]
  · obtain ⟨f₁, f₂, a, ⟨r₁, r₂⟩ | ⟨r₁, r₂⟩⟩ := flip_of_short _ hl <;>
      have hff : TruncatedTetrahedron.flip (TruncatedTetrahedron.flip d.2) = d.2 :=
        flipFun_flipFun _ <;>
      simp only [edgeName, if_neg hl, if_neg f₁, f₂, hff, r₁, r₂]

/-- Glued darts lie on edges with one name. -/
theorem edgeName_glueFun (h : IsStageData v) (d : Fin n × Dart) :
    edgeName v (glueFun v d) = edgeName v d := by
  by_cases hd : kindOf v d = .glued
  swap
  · rw [glueFun_eq_self hd]
  obtain ⟨a, q, hr, e⟩ := exists_matched_of_kind h hd
  obtain ⟨-, h₂, h₃⟩ := glueFun_of_matched h hr e
  obtain ⟨hx, hy, -⟩ := ne_of_region_eq_hexagon _ _ hr
  obtain ⟨hl₁, hl₂⟩ := long_glueFun h hd
  by_cases hl : d.2.2.1 = d.2.2.2
  · obtain ⟨f₁, f₂, -⟩ := flip_of_long _ hl
    obtain ⟨g₁, g₂, -⟩ := ends_mapDart (matchPerm h e) (TruncatedTetrahedron.flip d.2)
    simp only [edgeName, if_pos hl, if_pos (hl₁.2 hl)]
    rw [h₂, g₁, g₂, f₁, f₂, Finset.image_insert, Finset.image_singleton, Finset.image_insert,
      Finset.image_singleton, show v q.1 (matchPerm h e (farEnd d.2)) = v d.1 (farEnd d.2) from
        (matchFun_spec h e hy).2, show v q.1 (matchPerm h e d.2.1) = v d.1 d.2.1 from
        (matchFun_spec h e hx).2, Finset.pair_comm]
  · simp only [edgeName, if_neg hl, if_neg (mt hl₁.1 hl), hl₂ hl]
    rw [h₂]
    simp only [h₃, hr, e.2]

end Stage

/-- **The glued regions of the first stage meet each edge once.** -/
theorem IsStageData.hasEmbeddedRegions_start (h : IsStageData v) :
    h.start.HasEmbeddedRegions := by
  refine HasEmbeddedRegions.truncateSeamed ?_ (isTruncatable_boundaryBridge h)
  intro (d : Fin (n * 36)) (e : Fin (n * 36)) hd hr hc
  obtain ⟨h₁, h₂⟩ := region_of_sameRegion h hr
  have hstep : ∀ x : Fin (n * 36),
      edgeName v (dartEquiv n (reverse n x)) = edgeName v (dartEquiv n x) ∧
      edgeName v (dartEquiv n (gluePerm h x)) = edgeName v (dartEquiv n x) := fun x => by
    rw [dartEquiv_lift, dartEquiv_gluePerm]
    exact ⟨edgeName_flip _, edgeName_glueFun h _⟩
  have hname : edgeName v (dartEquiv n d) = edgeName v (dartEquiv n e) :=
    circleSetoid_le (α := reverse n) (τ := gluePerm h)
      (r := Setoid.ker fun x => edgeName v (dartEquiv n x))
      (fun x => (hstep x).1.symm) (fun x => (hstep x).2.symm) hc
  obtain ⟨a, q, hreg, -⟩ := exists_matched_of_kind h hd
  refine (dartEquiv n).injective (Prod.ext h₁.symm ?_)
  unfold edgeName at hname
  rw [h₁] at hname
  split_ifs at hname with g₁ g₂ g₂
  · refine eq_of_long_hexagon _ _ g₁ g₂ h₂.symm ?_
    exact Finset.image_injective (h.injective _) (Sum.inl.inj hname)
  · refine eq_of_short_hexagon _ _ a g₁ g₂ hreg (h₂.trans hreg) ?_
    exact h.injective _ (congrArg Prod.fst (Sum.inr.inj hname))

end NormalSurfaces.Knottedness
