/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SimplicialComplex.FlipOrientation
import Canon.Lemmas.SimplicialComplex.PLHomeomorphic
import Canon.Lemmas.SimplicialComplex.Examples
import Canon.Lemmas.SimplicialComplex.Deletion
import Mathlib.GroupTheory.Perm.Fin

/-!
# The sphere that closes one side of a five-vertex pattern

Some facets of the simplex on the vertices `0`, …, `4`, named by the missing vertices `A`, form
one side of a move.  Coned over its boundary from the point `5` this side is a triangulated
sphere, the subdivision of the boundary of the simplex on the vertices in `A`.  The flip that
exchanges `Aᶜ` for `A` puts the other side in the place of the first.

## Main results

* `StateSum.isSingularManifold_patternSphere`, `StateSum.isOrientation_patternSphere`.
* `StateSum.flippable_patternSphere`: the flip between the two sides.
* `StateSum.mem_patternSphere_deletion`, `StateSum.mem_patternFlip_deletion`: the two sides.
* `StateSum.comp_succAbove_mem_patternOrientation`,
  `StateSum.comp_succAbove_mem_flipOrientation`: the signs of their facets.
-/

open PreAbstractSimplicialComplex Equiv

namespace StateSum

/-- A set of the five vertices as natural numbers. -/
abbrev vertexSet (A : Finset (Fin 5)) : Finset ℕ :=
  A.map Fin.valEmbedding

/-- The boundary of the simplex on `0`, …, `4`, subdivided on the vertices in `A` with the new
point `5`. -/
def patternSphere (A : Finset (Fin 5)) : PreAbstractSimplicialComplex ℕ :=
  ((skeleton (Fin 5) 3).map Fin.val).stellarSubdivisionB (vertexSet A) 5

/-- The orientation of the sphere of a pattern that comes from the standard one of the boundary
of the simplex. -/
def patternOrientation (A : Finset (Fin 5)) : Set (Fin 4 → ℕ) :=
  stellarOrientation ((fun v => Fin.val ∘ v) '' simplexBoundaryOrientation 4) (vertexSet A) 5

variable {A : Finset (Fin 5)}

/-- A set of vertices as numbers has as many elements. -/
theorem card_vertexSet (A : Finset (Fin 5)) : (vertexSet A).card = A.card :=
  Finset.card_map _

/-- The five vertices are the numbers below five. -/
theorem vertexSet_subset_range (A : Finset (Fin 5)) : vertexSet A ⊆ Finset.range 5 := by
  intro x hx
  obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
  exact Finset.mem_range.2 a.isLt

/-- The new point is none of the five vertices. -/
theorem five_notMem_vertexSet (A : Finset (Fin 5)) : 5 ∉ vertexSet A :=
  fun h => absurd (Finset.mem_range.1 (vertexSet_subset_range A h)) (lt_irrefl 5)

/-- A set of vertices and the others are the five numbers. -/
theorem vertexSet_union_compl (A : Finset (Fin 5)) :
    vertexSet Aᶜ ∪ vertexSet A = Finset.range 5 := by
  rw [vertexSet, vertexSet, ← Finset.map_union, Finset.union_comm, Finset.union_compl]
  decide

/-- A set of vertices and the others are disjoint. -/
theorem disjoint_vertexSet_compl (A : Finset (Fin 5)) :
    Disjoint (vertexSet Aᶜ) (vertexSet A) :=
  (Finset.disjoint_map _).2 disjoint_compl_left

/-- The faces of the boundary of the simplex on `0`, …, `4`. -/
theorem mem_faces_simplexBoundary {t : Finset ℕ} :
    t ∈ ((skeleton (Fin 5) 3).map Fin.val).faces ↔
      t.Nonempty ∧ t ⊆ Finset.range 5 ∧ t ≠ Finset.range 5 := by
  rw [mem_faces_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_faces_skeleton] at hu
    refine ⟨hu.1.image _, fun x hx => ?_, fun h => ?_⟩
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 a.isLt
    · have h5 := congrArg Finset.card h
      rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at h5
      omega
  · rintro ⟨hne, hsub, hne5⟩
    refine ⟨Finset.univ.filter fun a : Fin 5 => (a : ℕ) ∈ t, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hne
      refine mem_faces_skeleton.2 ⟨⟨⟨x, Finset.mem_range.1 (hsub hx)⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩, ?_⟩
      by_contra hcard
      refine hne5 (hsub.antisymm fun y hy => ?_)
      have huniv : (Finset.univ.filter fun a : Fin 5 => (a : ℕ) ∈ t) = Finset.univ :=
        Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _)
          (by rw [Fintype.card_fin]; omega))
      exact Finset.filter_eq_self.1 huniv (x := (⟨y, Finset.mem_range.1 hy⟩ : Fin 5))
        (Finset.mem_univ _)
    · ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨a, ha, h⟩ => h ▸ ha,
        fun hx => ⟨⟨x, Finset.mem_range.1 (hsub hx)⟩, hx, rfl⟩⟩

/-- The faces of the sphere of a pattern: nonempty sets of the six points that contain neither
the vertices in `A` nor the other vertices with the new point. -/
theorem mem_patternSphere (hA : A.Nonempty) {t : Finset ℕ} :
    t ∈ (patternSphere A).faces ↔ t.Nonempty ∧ t ⊆ Finset.range 6 ∧ ¬ vertexSet A ⊆ t ∧
      ¬ insert 5 (vertexSet Aᶜ) ⊆ t := by
  change (t ∈ ((skeleton (Fin 5) 3).map Fin.val).faces ∧ ¬ vertexSet A ⊆ t) ∨
    (5 ∈ t ∧ ¬ vertexSet A ⊆ t.erase 5 ∧
      t.erase 5 ∪ vertexSet A ∈ ((skeleton (Fin 5) 3).map Fin.val).faces) ↔ _
  have h56 : Finset.range 5 ⊆ Finset.range 6 := Finset.range_mono (by norm_num)
  have hiff : ∀ u : Finset ℕ, vertexSet A ⊆ u.erase 5 ↔ vertexSet A ⊆ u := fun u => by
    rw [Finset.subset_erase]
    exact ⟨And.left, fun h => ⟨h, five_notMem_vertexSet A⟩⟩
  rw [mem_faces_simplexBoundary, mem_faces_simplexBoundary, hiff]
  constructor
  · rintro (⟨⟨hne, hsub, -⟩, hA'⟩ | ⟨h5, hA', -, hsub, hne5⟩)
    · exact ⟨hne, hsub.trans h56, hA', fun h => absurd
        (Finset.mem_range.1 (hsub (h (Finset.mem_insert_self _ _)))) (lt_irrefl 5)⟩
    · refine ⟨⟨5, h5⟩, fun x hx => ?_, hA', fun h => hne5 (hsub.antisymm fun x hx => ?_)⟩
      · rcases eq_or_ne x 5 with rfl | hx5
        · simp
        · exact h56 (hsub (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hx5, hx⟩)))
      · rw [← vertexSet_union_compl A] at hx
        rcases Finset.mem_union.1 hx with hx | hx
        · exact Finset.mem_union_left _ (Finset.mem_erase.2
            ⟨fun h' => five_notMem_vertexSet Aᶜ (h' ▸ hx), h (Finset.mem_insert_of_mem hx)⟩)
        · exact Finset.mem_union_right _ hx
  · rintro ⟨hne, hsub, hA', hB⟩
    by_cases h5 : 5 ∈ t
    · refine Or.inr ⟨h5, hA', ?_, ?_, fun h => hB fun x hx => ?_⟩
      · exact (hA.map (f := Fin.valEmbedding)).mono Finset.subset_union_right
      · refine Finset.union_subset (fun x hx => ?_) (vertexSet_subset_range A)
        obtain ⟨hx5, hx⟩ := Finset.mem_erase.1 hx
        exact Finset.mem_range.2 (by have := Finset.mem_range.1 (hsub hx); omega)
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · exact h5
        · rcases Finset.mem_union.1 (h.symm ▸ vertexSet_subset_range Aᶜ hx :
            x ∈ t.erase 5 ∪ vertexSet A) with h' | h'
          · exact Finset.mem_of_mem_erase h'
          · exact absurd h' (Finset.disjoint_left.1 (disjoint_vertexSet_compl A) hx)
    · have hsub5 : t ⊆ Finset.range 5 := fun x hx => by
        have := Finset.mem_range.1 (hsub hx)
        have : x ≠ 5 := fun h => h5 (h ▸ hx)
        exact Finset.mem_range.2 (by omega)
      exact Or.inl ⟨⟨hne, hsub5, fun h => hA' (h ▸ vertexSet_subset_range A)⟩, hA'⟩

/-- The hypotheses of the subdivision that defines the sphere of a pattern. -/
theorem patternSphere_data (hA : A.Nonempty) (hA' : Aᶜ.Nonempty) :
    vertexSet A ∈ ((skeleton (Fin 5) 3).map Fin.val).faces ∧
      5 ∉ ((skeleton (Fin 5) 3).map Fin.val).vertices := by
  refine ⟨mem_faces_simplexBoundary.2 ⟨hA.map, vertexSet_subset_range A, fun h => ?_⟩,
    fun h => ?_⟩
  · obtain ⟨b, hb⟩ := hA'
    exact Finset.disjoint_left.1 (disjoint_vertexSet_compl A) (Finset.mem_map_of_mem _ hb)
      (h.symm ▸ vertexSet_subset_range Aᶜ (Finset.mem_map_of_mem _ hb))
  · exact absurd (Finset.mem_range.1
      ((mem_faces_simplexBoundary.1 h).2.1 (Finset.mem_singleton_self 5))) (lt_irrefl 5)

/-- The sphere of a pattern is a singular 3-manifold. -/
theorem isSingularManifold_patternSphere (hA : A.Nonempty) (hA' : Aᶜ.Nonempty) :
    (patternSphere A).IsSingularManifold :=
  ((isSingularManifold_skeleton (by simp)).map Fin.val_injective).stellarSubdivisionB
    (patternSphere_data hA hA').1 (patternSphere_data hA hA').2

/-- The orientation of the sphere of a pattern is an orientation. -/
theorem isOrientation_patternSphere (hA : A.Nonempty) (hA' : Aᶜ.Nonempty) :
    (patternSphere A).IsOrientation (patternOrientation A) :=
  (isOrientation_skeleton.map Fin.val_injective).stellarOrientation
    ((isSingularManifold_skeleton (by simp)).map Fin.val_injective)
    (patternSphere_data hA hA').1 (patternSphere_data hA hA').2

/-- **The flip between the two sides of a pattern.** -/
theorem flippable_patternSphere (hA : A.Nonempty) (hA' : Aᶜ.Nonempty) :
    (patternSphere A).Flippable (vertexSet Aᶜ) (vertexSet A) := by
  have h56 : Finset.range 5 ⊆ Finset.range 6 := Finset.range_mono (by norm_num)
  have hdis := Finset.disjoint_left.1 (disjoint_vertexSet_compl A)
  have hB : ∀ {t : Finset ℕ}, t ⊆ Finset.range 5 → ¬ insert 5 (vertexSet Aᶜ) ⊆ t := fun h h' =>
    absurd (Finset.mem_range.1 (h (h' (Finset.mem_insert_self _ _)))) (lt_irrefl 5)
  refine ⟨(mem_patternSphere hA).2 ⟨hA'.map, (vertexSet_subset_range _).trans h56, ?_,
    hB (vertexSet_subset_range _)⟩, fun h => ((mem_patternSphere hA).1 h).2.2.1 subset_rfl,
    hA.map, disjoint_vertexSet_compl A, fun g hg => ?_⟩
  · intro h
    obtain ⟨a, ha⟩ := hA
    exact hdis (h (Finset.mem_map_of_mem _ ha)) (Finset.mem_map_of_mem _ ha)
  constructor
  · rintro ⟨hdg, hmem⟩
    obtain ⟨-, hsub, hA1, hB1⟩ := (mem_patternSphere hA).1 hmem
    refine ⟨fun x hx => ?_, fun h => hA1 (h.trans Finset.subset_union_left)⟩
    have h5 : x ≠ 5 := fun h => hB1 (Finset.insert_subset
      (Finset.mem_union_left _ (h ▸ hx)) Finset.subset_union_right)
    have hx6 := Finset.mem_range.1 (hsub (Finset.mem_union_left _ hx))
    have hx5 : x ∈ vertexSet Aᶜ ∪ vertexSet A := by
      rw [vertexSet_union_compl]
      exact Finset.mem_range.2 (by omega)
    exact (Finset.mem_union.1 hx5).resolve_left (Finset.disjoint_left.1 hdg hx)
  · intro hgA
    have hsub : g ∪ vertexSet Aᶜ ⊆ Finset.range 5 :=
      Finset.union_subset (hgA.1.trans (vertexSet_subset_range A)) (vertexSet_subset_range _)
    refine ⟨Finset.disjoint_of_subset_left hgA.1 (disjoint_vertexSet_compl A).symm,
      (mem_patternSphere hA).2 ⟨hg.mono Finset.subset_union_left, hsub.trans h56,
        fun h => hgA.2 fun x hx => (Finset.mem_union.1 (h hx)).resolve_right fun h' => hdis h' hx,
        hB hsub⟩⟩

/-- The first side of a pattern. -/
theorem mem_patternSphere_deletion (hA : A.Nonempty) {t : Finset ℕ} :
    t ∈ ((patternSphere A).deletion 5).faces ↔
      t.Nonempty ∧ t ⊆ Finset.range 5 ∧ ¬ vertexSet A ⊆ t := by
  rw [mem_deletion, mem_patternSphere hA]
  constructor
  · rintro ⟨⟨hne, hsub, hA', -⟩, h5⟩
    refine ⟨hne, fun x hx => ?_, hA'⟩
    have := Finset.mem_range.1 (hsub hx)
    have : x ≠ 5 := fun h => h5 (h ▸ hx)
    exact Finset.mem_range.2 (by omega)
  · rintro ⟨hne, hsub, hA'⟩
    have h5 : 5 ∉ t := fun h => absurd (Finset.mem_range.1 (hsub h)) (lt_irrefl 5)
    exact ⟨⟨hne, hsub.trans (Finset.range_mono (by norm_num)), hA',
      fun h => h5 (h (Finset.mem_insert_self _ _))⟩, h5⟩

/-- The second side of a pattern. -/
theorem mem_patternFlip_deletion (hA : A.Nonempty) {t : Finset ℕ} :
    t ∈ (((patternSphere A).flip (vertexSet Aᶜ) (vertexSet A)).deletion 5).faces ↔
      t.Nonempty ∧ t ⊆ Finset.range 5 ∧ ¬ vertexSet Aᶜ ⊆ t := by
  rw [mem_deletion]
  refine ⟨?_, fun ⟨hne, hsub, hB⟩ => ⟨mem_flip.2 ⟨hB, Or.inr ⟨hne, by
    rwa [vertexSet_union_compl]⟩⟩, fun h => absurd (Finset.mem_range.1 (hsub h)) (lt_irrefl 5)⟩⟩
  rintro ⟨hflip, h5⟩
  obtain ⟨hB, hK | ⟨hne, hsub⟩⟩ := mem_flip.1 hflip
  · obtain ⟨hne, hsub, -⟩ := (mem_patternSphere_deletion hA).1 (mem_deletion.2 ⟨hK, h5⟩)
    exact ⟨hne, hsub, hB⟩
  · exact ⟨hne, (vertexSet_union_compl A) ▸ hsub, hB⟩

/-- A facet of the boundary of the simplex, in increasing order, is positive in the standard
orientation exactly when it misses an even vertex. -/
theorem succAbove_mem_simplexBoundaryOrientation (p : Fin 5) :
    p.succAbove ∈ simplexBoundaryOrientation 4 ↔ Even (p : ℕ) := by
  have h : (p.succAbove : Fin 4 → Fin 5) = (Fin.cycleRange p).symm ∘ Fin.succ :=
    funext fun j => (Fin.cycleRange_symm_succ p j).symm
  rw [h, comp_succ_mem_simplexBoundaryOrientation, Perm.sign_symm, Fin.sign_cycleRange]
  revert p
  decide

/-- An ordering of a facet of the first side keeps its sign. -/
theorem comp_mem_patternOrientation_iff {v : Fin 4 → Fin 5}
    (hv : ¬ vertexSet A ⊆ Finset.univ.image (Fin.val ∘ v)) :
    Fin.val ∘ v ∈ patternOrientation A ↔ v ∈ simplexBoundaryOrientation 4 := by
  constructor
  · rintro (⟨⟨w, hw, hwv⟩, -⟩ | ⟨w, -, i, -, -, h⟩)
    · rwa [← Fin.val_injective.comp_left hwv]
    · have h5 := congrFun h i
      rw [Function.update_self] at h5
      simp only [Function.comp_apply] at h5
      have := (v i).isLt
      omega
  · exact fun h => Or.inl ⟨⟨v, h, rfl⟩, hv⟩

/-- A facet contains every vertex but the missing one. -/
theorem vertexSet_subset_image_succAbove {p : Fin 5} {A : Finset (Fin 5)} (hp : p ∉ A) :
    vertexSet A ⊆ Finset.univ.image (Fin.val ∘ p.succAbove) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (fun h => hp (h ▸ ha) : a ≠ p)
  exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, by simp [hi]⟩

/-- An ordering that misses a vertex does not contain a set with this vertex. -/
theorem not_vertexSet_subset_image {p : Fin 5} {A : Finset (Fin 5)} (hp : p ∈ A)
    {v : Fin 4 → Fin 5} (hv : ∀ i, v i ≠ p) :
    ¬ vertexSet A ⊆ Finset.univ.image (Fin.val ∘ v) := by
  intro h
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (h (Finset.mem_map_of_mem _ hp))
  exact hv i (Fin.val_injective hi)

/-- The signs of the facets of the first side. -/
theorem comp_succAbove_mem_patternOrientation {p : Fin 5} (hp : p ∈ A) :
    Fin.val ∘ p.succAbove ∈ patternOrientation A ↔ Even (p : ℕ) := by
  rw [comp_mem_patternOrientation_iff (not_vertexSet_subset_image hp fun i => p.succAbove_ne i),
    succAbove_mem_simplexBoundaryOrientation]

/-- The signs of the facets of the second side. -/
theorem comp_succAbove_mem_flipOrientation (hA : A.Nonempty) {p : Fin 5} (hp : p ∉ A) :
    Fin.val ∘ p.succAbove ∈ flipOrientation (patternOrientation A) (vertexSet Aᶜ) (vertexSet A) ↔
      ¬ Even (p : ℕ) := by
  have hswap : ∀ (x y z : Fin 5), swap (x : ℕ) y z = (swap x y z : Fin 5) := fun x y z =>
    (Fin.val_injective.swap_apply x y z)
  constructor
  · rintro (⟨hw, -⟩ | ⟨v, hv, x, hx, y, hy, hs, hyv, hw⟩)
    · rcases hw with ⟨-, hns⟩ | ⟨u, -, i, -, -, h⟩
      · exact absurd (vertexSet_subset_image_succAbove hp) hns
      · have h5 := congrFun h i
        rw [Function.update_self] at h5
        simp only [Function.comp_apply] at h5
        have := (p.succAbove i).isLt
        omega
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hy
      have hab : a ≠ b := fun h => Finset.mem_compl.1 ha (h ▸ hb)
      simp only [Fin.valEmbedding_apply] at hw hyv hs
      have hv' : v = Fin.val ∘ (swap a b ∘ p.succAbove) := funext fun i => by
        have h := congrFun hw i
        simp only [Function.comp_apply] at h ⊢
        rw [← hswap, h, Equiv.swap_apply_self]
      have hne : ∀ i, swap a b (p.succAbove i) ≠ b := fun i h => hyv (Finset.mem_image.2
        ⟨i, Finset.mem_univ _, by rw [hv']; exact congrArg Fin.val h⟩)
      rw [hv', comp_mem_patternOrientation_iff (v := swap a b ∘ p.succAbove)
          (not_vertexSet_subset_image hb hne),
        perm_comp_mem_simplexBoundaryOrientation p.succAbove_right_injective, Perm.sign_swap hab,
        succAbove_mem_simplexBoundaryOrientation] at hv
      simpa using hv
  · intro hodd
    obtain ⟨b, hb⟩ := hA
    have hpb : p ≠ b := fun h => hp (h ▸ hb)
    have hne : ∀ i, swap p b (p.succAbove i) ≠ b := fun i h =>
      p.succAbove_ne i ((swap p b).injective (h.trans (swap_apply_left p b).symm))
    refine Or.inr ⟨Fin.val ∘ (swap p b ∘ p.succAbove),
      (comp_mem_patternOrientation_iff (v := swap p b ∘ p.succAbove)
        (not_vertexSet_subset_image hb hne)).2
        (by
          rw [perm_comp_mem_simplexBoundaryOrientation p.succAbove_right_injective,
            succAbove_mem_simplexBoundaryOrientation, Perm.sign_swap hpb]
          simpa using hodd),
      p, Finset.mem_map_of_mem _ (Finset.mem_compl.2 hp), b, Finset.mem_map_of_mem _ hb, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 hx
      have hcb : c ≠ b := fun h => Finset.mem_compl.1 hc (h ▸ hb)
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (fun h => hcb ((swap p b).injective
        (h.trans (swap_apply_right p b).symm)) : swap p b c ≠ p)
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, by simp [hi]⟩
    · rw [Finset.mem_image]
      rintro ⟨i, -, hi⟩
      exact hne i (Fin.val_injective hi)
    · funext i
      simp only [Function.comp_apply, hswap, Equiv.swap_apply_self]

/-- The sphere of a pattern has six vertices, or five when its first side is one facet. -/
theorem ncard_vertices_patternSphere (hA : A.Nonempty) (hA' : Aᶜ.Nonempty) :
    (patternSphere A).vertices.ncard = if A.card = 1 then 5 else 6 := by
  have hv : (patternSphere A).vertices =
      (↑(if A.card = 1 then Finset.range 6 \ vertexSet A else Finset.range 6) : Set ℕ) := by
    ext x
    change {x} ∈ (patternSphere A).faces ↔ _
    rw [mem_patternSphere hA, Finset.singleton_subset_iff]
    have hB : ¬ insert 5 (vertexSet Aᶜ) ⊆ ({x} : Finset ℕ) := fun h => by
      have h1 := Finset.card_le_card h
      rw [Finset.card_insert_of_notMem (five_notMem_vertexSet _), card_vertexSet,
        Finset.card_singleton] at h1
      exact absurd hA'.card_pos (by omega)
    have hsub : vertexSet A ⊆ {x} ↔ A.card = 1 ∧ x ∈ vertexSet A := by
      constructor
      · intro h
        rcases (Finset.subset_singleton_iff.1 h) with h0 | h1
        · exact absurd (hA.map (f := Fin.valEmbedding)) (by simp [h0])
        · exact ⟨by rw [← card_vertexSet, h1, Finset.card_singleton], by simp [h1]⟩
      · rintro ⟨h1, hx⟩
        obtain ⟨y, hy⟩ := Finset.card_eq_one.1 ((card_vertexSet A).trans h1)
        rw [hy] at hx ⊢
        rw [Finset.mem_singleton.1 hx]
    simp only [hB, hsub, Finset.singleton_nonempty, true_and, not_false_eq_true, and_true]
    split_ifs with h <;> simp [h]
  rw [hv, Set.ncard_coe_finset]
  split_ifs with h
  · rw [Finset.card_sdiff_of_subset ((vertexSet_subset_range A).trans
      (Finset.range_mono (by norm_num))), card_vertexSet, Finset.card_range, h]
  · exact Finset.card_range 6

end StateSum
