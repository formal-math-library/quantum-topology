/-
Regular cells of a part of a space: products and images.
-/
import Canon.Lemmas.Topology.RegularCells.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Cells partitioning a part of a space

Injective images of closed cubes in a set whose open parts partition it, the boundary of a cell
consisting of open cells of smaller dimension.  They pass to products and to images under
injective continuous maps, and on the whole space they are regular cells.

* `Topology.IsCellPartition`: the cells.
* `Topology.IsCellPartition.prod`, `Topology.IsCellPartition.image`: products and images.
* `Topology.IsCellPartition.image_ball_prod_subset_left`,
  `Topology.IsCellPartition.image_ball_prod_subset_right`: boundaries of products.
* `Topology.IsCellPartition.image_ball_subset`: one point of an open cell on the boundary of
  another puts the whole open cell there.
-/

open Metric Set

noncomputable section

namespace Topology

/-- Injective images of closed cubes in a set whose open parts partition it, the boundary of
each cell consisting of open cells of smaller dimension. -/
structure IsCellPartition {X : Type*} [TopologicalSpace X] {C : Type*} (S : Set X) (dim : C → ℕ)
    (cell : ∀ c, (Fin (dim c) → ℝ) → X) : Prop where
  continuousOn : ∀ c, ContinuousOn (cell c) (closedBall 0 1)
  injOn : ∀ c, InjOn (cell c) (closedBall 0 1)
  mapsTo : ∀ c, MapsTo (cell c) (closedBall 0 1) S
  existsUnique_open : ∀ x ∈ S, ∃! c, x ∈ cell c '' ball 0 1
  exists_of_mem_sphere : ∀ c, ∀ v ∈ sphere (0 : Fin (dim c) → ℝ) 1,
    ∃ f, dim f < dim c ∧ cell c v ∈ cell f '' ball 0 1 ∧
      cell f '' ball 0 1 ⊆ cell c '' sphere 0 1

/-- The parts of a cube in a product of cubes. -/
theorem mem_cube_append {m k : ℕ} {v : Fin (m + k) → ℝ} :
    (v ∈ closedBall (0 : Fin (m + k) → ℝ) 1 ↔
        v ∘ Fin.castAdd k ∈ closedBall (0 : Fin m → ℝ) 1 ∧
          v ∘ Fin.natAdd m ∈ closedBall (0 : Fin k → ℝ) 1) ∧
      (v ∈ ball (0 : Fin (m + k) → ℝ) 1 ↔
        v ∘ Fin.castAdd k ∈ ball (0 : Fin m → ℝ) 1 ∧
          v ∘ Fin.natAdd m ∈ ball (0 : Fin k → ℝ) 1) := by
  simp only [mem_closedBall_zero_iff, mem_ball_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one,
    pi_norm_lt_iff one_pos, Function.comp_apply]
  constructor <;> refine ⟨fun h => ⟨fun a => h _, fun b => h _⟩, fun h i => ?_⟩ <;>
    induction i using Fin.addCases <;> first | exact h.1 _ | exact h.2 _

/-- A point of a sphere in a product of cubes is on the sphere in one of them. -/
theorem mem_sphere_append {m k : ℕ} {v : Fin (m + k) → ℝ} :
    v ∈ sphere (0 : Fin (m + k) → ℝ) 1 ↔
      (v ∘ Fin.castAdd k ∈ closedBall (0 : Fin m → ℝ) 1 ∧
          v ∘ Fin.natAdd m ∈ closedBall (0 : Fin k → ℝ) 1) ∧
        (v ∘ Fin.castAdd k ∈ sphere (0 : Fin m → ℝ) 1 ∨
          v ∘ Fin.natAdd m ∈ sphere (0 : Fin k → ℝ) 1) := by
  simp only [← closedBall_sdiff_ball, mem_sdiff, mem_cube_append.1, mem_cube_append.2]
  tauto

namespace IsCellPartition

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {C D : Type*} {S : Set X}
  {T : Set Y} {dim : C → ℕ} {cell : ∀ c, (Fin (dim c) → ℝ) → X}
  {dim' : D → ℕ} {cell' : ∀ d, (Fin (dim' d) → ℝ) → Y}

/-- One point of an open cell on the boundary of another puts the whole open cell there. -/
theorem image_ball_subset (h : IsCellPartition S dim cell) {f c : C} {x : X}
    (hf : x ∈ cell f '' ball 0 1) (hc : x ∈ cell c '' sphere 0 1) :
    cell f '' ball 0 1 ⊆ cell c '' sphere 0 1 := by
  obtain ⟨v, hv, rfl⟩ := hc
  obtain ⟨e, -, he, hsub⟩ := h.exists_of_mem_sphere c v hv
  rwa [(h.existsUnique_open _ (h.mapsTo c (sphere_subset_closedBall hv))).unique hf he]

/-- A point of a closed cell lies in an open cell of its boundary or in its own open part. -/
theorem exists_carrier (h : IsCellPartition S dim cell) {e : C} {w : Fin (dim e) → ℝ}
    (hw : w ∈ closedBall (0 : Fin (dim e) → ℝ) 1) :
    ∃ f, cell e w ∈ cell f '' ball 0 1 ∧
      ((w ∈ ball (0 : Fin (dim e) → ℝ) 1 ∧ f = e) ∨
        (w ∈ sphere (0 : Fin (dim e) → ℝ) 1 ∧ dim f < dim e ∧
          cell f '' ball 0 1 ⊆ cell e '' sphere 0 1)) := by
  by_cases hb : w ∈ ball (0 : Fin (dim e) → ℝ) 1
  · exact ⟨e, mem_image_of_mem _ hb, .inl ⟨hb, rfl⟩⟩
  · have hw' : w ∈ sphere (0 : Fin (dim e) → ℝ) 1 := by
      rw [← closedBall_sdiff_ball]
      exact ⟨hw, hb⟩
    obtain ⟨f, h1, h2, h3⟩ := h.exists_of_mem_sphere e w hw'
    exact ⟨f, h2, .inr ⟨hw', h1, h3⟩⟩

omit [TopologicalSpace X] in
/-- A point of such an open cell is the image of a point on the same side. -/
theorem exists_preimage {e f : C} {w : Fin (dim e) → ℝ} {z : X} (hz : z ∈ cell f '' ball 0 1)
    (hh : (w ∈ ball (0 : Fin (dim e) → ℝ) 1 ∧ f = e) ∨
      (w ∈ sphere (0 : Fin (dim e) → ℝ) 1 ∧ dim f < dim e ∧
        cell f '' ball 0 1 ⊆ cell e '' sphere 0 1)) :
    ∃ u ∈ closedBall (0 : Fin (dim e) → ℝ) 1, cell e u = z ∧
      (w ∈ sphere (0 : Fin (dim e) → ℝ) 1 → u ∈ sphere (0 : Fin (dim e) → ℝ) 1) := by
  rcases hh with ⟨hw, rfl⟩ | ⟨-, -, hsub⟩
  · obtain ⟨u, hu, rfl⟩ := hz
    exact ⟨u, ball_subset_closedBall hu, rfl, fun hs => absurd hs (ne_of_lt (mem_ball.1 hw))⟩
  · obtain ⟨u, hu, rfl⟩ := hsub hz
    exact ⟨u, sphere_subset_closedBall hu, rfl, fun _ => hu⟩

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- The open cells of a product are the products of the open cells. -/
theorem image_ball_prod (cd : C × D) :
    (fun v : Fin (dim cd.1 + dim' cd.2) → ℝ =>
        (cell cd.1 (v ∘ Fin.castAdd _), cell' cd.2 (v ∘ Fin.natAdd _))) '' ball 0 1 =
      (cell cd.1 '' ball 0 1) ×ˢ (cell' cd.2 '' ball 0 1) := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨v, hv, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    exact ⟨mem_image_of_mem _ (mem_cube_append.2.1 hv).1,
      mem_image_of_mem _ (mem_cube_append.2.1 hv).2⟩
  · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
    have h1 : Fin.append a b ∘ Fin.castAdd _ = a := funext (Fin.append_left a b)
    have h2 : Fin.append a b ∘ Fin.natAdd _ = b := funext (Fin.append_right a b)
    exact ⟨Fin.append a b, mem_cube_append.2.2 ⟨h1.symm ▸ ha, h2.symm ▸ hb⟩, by simp [h1, h2]⟩

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- An open cell on the boundary of another gives, times a third, one on the boundary of the
product with the third. -/
theorem image_ball_prod_subset_left {f c : C} {d : D}
    (hfc : cell f '' ball 0 1 ⊆ cell c '' sphere 0 1) :
    (fun v : Fin (dim f + dim' d) → ℝ =>
        (cell f (v ∘ Fin.castAdd _), cell' d (v ∘ Fin.natAdd _))) '' ball 0 1 ⊆
      (fun v : Fin (dim c + dim' d) → ℝ =>
        (cell c (v ∘ Fin.castAdd _), cell' d (v ∘ Fin.natAdd _))) '' sphere 0 1 := by
  rw [image_ball_prod (f, d)]
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  obtain ⟨a, ha, rfl⟩ := hfc hx
  obtain ⟨b, hb, rfl⟩ := hy
  have h1 : Fin.append a b ∘ Fin.castAdd _ = a := funext (Fin.append_left a b)
  have h2 : Fin.append a b ∘ Fin.natAdd _ = b := funext (Fin.append_right a b)
  exact ⟨Fin.append a b, mem_sphere_append.2 ⟨⟨h1.symm ▸ sphere_subset_closedBall ha,
    h2.symm ▸ ball_subset_closedBall hb⟩, .inl (h1.symm ▸ ha)⟩, by simp [h1, h2]⟩

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- A cell times an open cell on the boundary of another is on the boundary of the product. -/
theorem image_ball_prod_subset_right {c : C} {g d : D}
    (hgd : cell' g '' ball 0 1 ⊆ cell' d '' sphere 0 1) :
    (fun v : Fin (dim c + dim' g) → ℝ =>
        (cell c (v ∘ Fin.castAdd _), cell' g (v ∘ Fin.natAdd _))) '' ball 0 1 ⊆
      (fun v : Fin (dim c + dim' d) → ℝ =>
        (cell c (v ∘ Fin.castAdd _), cell' d (v ∘ Fin.natAdd _))) '' sphere 0 1 := by
  rw [image_ball_prod (c, g)]
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hgd hy
  have h1 : Fin.append a b ∘ Fin.castAdd _ = a := funext (Fin.append_left a b)
  have h2 : Fin.append a b ∘ Fin.natAdd _ = b := funext (Fin.append_right a b)
  exact ⟨Fin.append a b, mem_sphere_append.2 ⟨⟨h1.symm ▸ ball_subset_closedBall ha,
    h2.symm ▸ sphere_subset_closedBall hb⟩, .inr (h2.symm ▸ hb)⟩, by simp [h1, h2]⟩

/-- A product of cells. -/
theorem prod (h : IsCellPartition S dim cell) (h' : IsCellPartition T dim' cell') :
    IsCellPartition (S ×ˢ T) (fun cd : C × D => dim cd.1 + dim' cd.2)
      fun cd v => (cell cd.1 (v ∘ Fin.castAdd _), cell' cd.2 (v ∘ Fin.natAdd _)) where
  continuousOn cd := by
    refine ContinuousOn.prodMk ((h.continuousOn _).comp (by fun_prop) fun v hv => ?_)
      ((h'.continuousOn _).comp (by fun_prop) fun v hv => ?_)
    · exact (mem_cube_append.1.1 hv).1
    · exact (mem_cube_append.1.1 hv).2
  injOn cd v hv w hw e := by
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    have h1 := h.injOn _ (mem_cube_append.1.1 hv).1 (mem_cube_append.1.1 hw).1 e1
    have h2 := h'.injOn _ (mem_cube_append.1.1 hv).2 (mem_cube_append.1.1 hw).2 e2
    funext i
    induction i using Fin.addCases with
    | left a => exact congrFun h1 a
    | right b => exact congrFun h2 b
  mapsTo cd v hv := ⟨h.mapsTo _ (mem_cube_append.1.1 hv).1, h'.mapsTo _ (mem_cube_append.1.1 hv).2⟩
  existsUnique_open := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨c, hc, hcu⟩ := h.existsUnique_open x hx
    obtain ⟨d, hd, hdu⟩ := h'.existsUnique_open y hy
    refine ⟨(c, d), ?_, fun cd hcd => ?_⟩
    · beta_reduce
      rw [image_ball_prod]
      exact ⟨hc, hd⟩
    · beta_reduce at hcd
      rw [image_ball_prod] at hcd
      exact Prod.ext (hcu _ hcd.1) (hdu _ hcd.2)
  exists_of_mem_sphere := by
    rintro ⟨c, d⟩ v hv
    obtain ⟨⟨hv1, hv2⟩, hs⟩ := mem_sphere_append.1 hv
    obtain ⟨f, hf, hf'⟩ := h.exists_carrier hv1
    obtain ⟨g, hg, hg'⟩ := h'.exists_carrier hv2
    refine ⟨(f, g), ?_, ?_, ?_⟩
    · rcases hf' with ⟨hb, rfl⟩ | ⟨-, hd1, -⟩ <;> rcases hg' with ⟨hb', rfl⟩ | ⟨-, hd2, -⟩
      · rcases hs with hs | hs
        · exact absurd hs (ne_of_lt (mem_ball.1 hb))
        · exact absurd hs (ne_of_lt (mem_ball.1 hb'))
      all_goals simp only at *; omega
    · rw [image_ball_prod]
      exact ⟨hf, hg⟩
    · rw [image_ball_prod]
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      obtain ⟨a, ha, rfl, ha'⟩ := exists_preimage hx hf'
      obtain ⟨b, hb, rfl, hb'⟩ := exists_preimage hy hg'
      have h1 : Fin.append a b ∘ Fin.castAdd _ = a := funext (Fin.append_left a b)
      have h2 : Fin.append a b ∘ Fin.natAdd _ = b := funext (Fin.append_right a b)
      refine ⟨Fin.append a b, mem_sphere_append.2 ⟨⟨h1.symm ▸ ha, h2.symm ▸ hb⟩, ?_⟩,
        by simp [h1, h2]⟩
      rw [h1, h2]
      exact hs.imp ha' hb'

/-- The image of cells under an injective continuous map. -/
theorem image (h : IsCellPartition S dim cell) {g : X → Y} (hg : ContinuousOn g S)
    (hi : InjOn g S) : IsCellPartition (g '' S) dim fun c => g ∘ cell c where
  continuousOn c := hg.comp (h.continuousOn c) (h.mapsTo c)
  injOn c := hi.comp (h.injOn c) (h.mapsTo c)
  mapsTo c _ hv := mem_image_of_mem g (h.mapsTo c hv)
  existsUnique_open := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, hc, hcu⟩ := h.existsUnique_open x hx
    refine ⟨c, by beta_reduce; rw [image_comp]; exact mem_image_of_mem g hc, ?_⟩
    rintro d ⟨u, hu, e⟩
    exact hcu d ⟨u, hu, hi (h.mapsTo d (ball_subset_closedBall hu)) hx e⟩
  exists_of_mem_sphere c v hv := by
    obtain ⟨f, h1, h2, h3⟩ := h.exists_of_mem_sphere c v hv
    refine ⟨f, h1, by rw [image_comp]; exact mem_image_of_mem g h2, ?_⟩
    rw [image_comp, image_comp]
    exact image_mono h3

end IsCellPartition

end Topology
