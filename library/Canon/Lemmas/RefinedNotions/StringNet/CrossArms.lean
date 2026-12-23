import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowPieces
import Canon.Lemmas.FurtherTheorems.AnnularNets.HeightMap
import Canon.Lemmas.RefinedNotions.StringNet.Node

/-!
# Vertices on a vertical line of an annulus

At a vertex on the vertical line of an annulus the half-edges run along this line and the horizontal
circle. The vertex is then the value of a rectangle in which there is nothing else.

## Main definitions

* `RefinedNotions.StringNet.crossArm`: the four directions.

## Main results

* `RefinedNotions.StringNet.HasNode.heightMap`: changes of the height.
* `RefinedNotions.StringNet.HasNode.hasValue_box`: the value in a rectangle.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory Set Filter Topology
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Published5.StringNet
open scoped Manifold

universe t v u

/-- The points of the cylinder from the point at the angle `1 / 2` and the height `y` on upwards, to
the left, downwards and to the right. -/
def crossArm (y : ℝ) : Fin 4 → Set Cylinder
  | 0 => proj '' {z | z.re = 1 / 2 ∧ y ≤ z.im}
  | 1 => proj '' {z | z.re ∈ Icc 0 (1 / 2) ∧ z.im = y}
  | 2 => proj '' {z | z.re = 1 / 2 ∧ z.im ≤ y}
  | 3 => proj '' {z | z.re ∈ Icc (1 / 2) 1 ∧ z.im = y}

/-- A change of the height carries the four directions to the four directions. -/
theorem heightMap_mem_crossArm (g : ℝ ≃o ℝ) {y : ℝ} {i : Fin 4} {x : Cylinder}
    (hx : x ∈ crossArm y i) : heightMap g x ∈ crossArm (g y) i := by
  match i with
  | 0 =>
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨⟨z.re, g z.im⟩, ⟨hz.1, g.monotone hz.2⟩, rfl⟩
  | 1 =>
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨⟨z.re, g z.im⟩, ⟨hz.1, congrArg g hz.2⟩, rfl⟩
  | 2 =>
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨⟨z.re, g z.im⟩, ⟨hz.1, g.monotone hz.2⟩, rfl⟩
  | 3 =>
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨⟨z.re, g z.im⟩, ⟨hz.1, congrArg g hz.2⟩, rfl⟩

/-- The end of a direction in a rectangle between the heights `c` and `e`. -/
noncomputable def armEnd (c e y : ℝ) : Fin 4 → ℂ
  | 0 => ⟨1 / 2, e⟩
  | 1 => ⟨0, y⟩
  | 2 => ⟨1 / 2, c⟩
  | 3 => ⟨1, y⟩

theorem armEnd_mem_frontier {c e y : ℝ} (hy : y ∈ Icc c e) (i : Fin 4) :
    armEnd c e y i ∈ frontier (Icc (0 : ℝ) 1 ×ℂ Icc c e) := by
  have h1 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h2 : c ≤ e := hy.1.trans hy.2
  match i with
  | 0 => exact mem_frontier_box h1 ⟨h2, le_rfl⟩ (.inr (.inr (.inr rfl)))
  | 1 => exact mem_frontier_box ⟨le_rfl, zero_le_one⟩ hy (.inl rfl)
  | 2 => exact mem_frontier_box h1 ⟨le_rfl, h2⟩ (.inr (.inr (.inl rfl)))
  | 3 => exact mem_frontier_box ⟨zero_le_one, le_rfl⟩ hy (.inr (.inl rfl))

/-- In a rectangle the four directions are segments. -/
theorem mem_segment_of_mem_crossArm {a b c e y : ℝ} (hab : a < b) {i : Fin 4} {z : ℂ}
    (hz : z ∈ Icc (0 : ℝ) 1 ×ℂ Icc c e)
    (h : patch (1 / 4) (3 / 4) a b z ∈ crossArm (a + (b - a) * y) i) :
    z ∈ segment ℝ (⟨1 / 2, y⟩ : ℂ) (armEnd c e y i) := by
  have hba := sub_pos.2 hab
  obtain ⟨hz1, hz2⟩ := hz
  have hz1 : z.re ∈ Icc (0 : ℝ) 1 := hz1
  have hz2 : z.im ∈ Icc c e := hz2
  rw [patch_apply] at h
  have hv : ∀ {d : ℝ}, z.im ∈ uIcc y d → z.re = 1 / 2 →
      z ∈ segment ℝ (⟨1 / 2, y⟩ : ℂ) ⟨1 / 2, d⟩ := fun hd hr => by
    rw [← segment_eq_uIcc] at hd
    obtain ⟨p, q, hp, hq, hpq, e⟩ := hd
    refine ⟨p, q, hp, hq, hpq, Complex.ext ?_ (by simpa using e)⟩
    rw [hr]
    simp [← add_mul, hpq]
  have hh : ∀ {d : ℝ}, z.re ∈ uIcc (1 / 2) d → z.im = y →
      z ∈ segment ℝ (⟨1 / 2, y⟩ : ℂ) ⟨d, y⟩ := fun hd hr => by
    rw [← segment_eq_uIcc] at hd
    obtain ⟨p, q, hp, hq, hpq, e⟩ := hd
    refine ⟨p, q, hp, hq, hpq, Complex.ext (by simpa using e) ?_⟩
    rw [hr]
    simp [← add_mul, hpq]
  have key : ∀ {w : ℂ}, w.re ∈ Icc (0 : ℝ) 1 →
      proj w = proj ⟨1 / 4 + (3 / 4 - 1 / 4) * z.re, a + (b - a) * z.im⟩ →
        z.re = 2 * w.re - 1 / 2 ∧ w.im = a + (b - a) * z.im := fun {w} hw e => by
    obtain ⟨⟨m, hm⟩, h⟩ := proj_eq_iff.1 e
    simp only at hm h
    have h1 : (-1 : ℝ) < m := by linarith [hw.1, hz1.2]
    have h2 : (m : ℝ) < 1 := by linarith [hw.2, hz1.1]
    norm_cast at h1 h2
    obtain rfl : m = 0 := by omega
    rw [Int.cast_zero] at hm
    exact ⟨by linarith, h⟩
  match i with
  | 0 =>
    obtain ⟨w, ⟨hw1, hw2⟩, e⟩ := h
    obtain ⟨h1, h2⟩ := key (by rw [hw1]; norm_num) e
    have h3 : y ≤ z.im := by nlinarith
    exact hv (by rw [uIcc_of_le (h3.trans hz2.2)]; exact ⟨h3, hz2.2⟩) (by rw [h1, hw1]; norm_num)
  | 1 =>
    obtain ⟨w, ⟨hw1, hw2⟩, e⟩ := h
    obtain ⟨h1, h2⟩ := key ⟨hw1.1, hw1.2.trans (by norm_num)⟩ e
    refine hh (by rw [uIcc_of_ge (by norm_num)]; exact ⟨hz1.1, by linarith [hw1.2]⟩) ?_
    exact mul_left_cancel₀ hba.ne' (add_left_cancel (h2.symm.trans hw2))
  | 2 =>
    obtain ⟨w, ⟨hw1, hw2⟩, e⟩ := h
    obtain ⟨h1, h2⟩ := key (by rw [hw1]; norm_num) e
    have h3 : z.im ≤ y := by nlinarith
    exact hv (by rw [uIcc_of_ge (hz2.1.trans h3)]; exact ⟨hz2.1, h3⟩) (by rw [h1, hw1]; norm_num)
  | 3 =>
    obtain ⟨w, ⟨hw1, hw2⟩, e⟩ := h
    obtain ⟨h1, h2⟩ := key ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hw1.1, hw1.2⟩ e
    refine hh (by rw [uIcc_of_le (by norm_num)]; exact ⟨by linarith [hw1.1], hz1.2⟩) ?_
    exact mul_left_cancel₀ hba.ne' (add_left_cancel (h2.symm.trans hw2))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {T : Type t}
  {φ : Cylinder → T} {l : List (Fin 4)} {L : List (C × Bool)} {x : 𝟙_ C ⟶ lineObj L}

/-- **A vertex on the vertical line after a change of the height.** -/
theorem HasNode.heightMap {G : GraphData C T} {y : ℝ}
    (H : HasNode G (φ (proj ⟨1 / 2, y⟩)) (l.map fun i => φ '' crossArm y i) L x) {ψ : T → T}
    {g : ℝ ≃o ℝ} (h : ∀ x, ψ (φ x) = φ (heightMap g x)) :
    HasNode (mapData ψ G) (φ (proj ⟨1 / 2, g y⟩)) (l.map fun i => φ '' crossArm (g y) i) L x := by
  have key := H.image ψ
  rw [h] at key
  refine key.mono ?_
  rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  rintro i - _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact h x ▸ mem_image_of_mem φ (heightMap_mem_crossArm g hx)

variable [PivotalCategoryB C] [TopologicalSpace T] [ChartedSpace ℂ T]
  [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] {τ : SurfaceOrientation T}

/-- **The value of a vertex on the vertical line** in a rectangle in which there is nothing else. -/
theorem HasNode.hasValue_box (hφ : IsSurfaceEmbedding orientation τ φ) (G : ColouredGraph C τ univ)
    {a b c e y : ℝ} (hab : a < b) (hc : 0 ≤ c) (hcy : c < y) (hye : y < e) (he : e ≤ 1)
    {q : List (Leg C)} {x : 𝟙_ C ⟶ legsObj q} (hq : q.map Leg.point = l.map (armEnd c e y))
    (H : HasNode G.toGraphData (φ (proj ⟨1 / 2, a + (b - a) * y⟩))
      (l.map fun i => φ '' crossArm (a + (b - a) * y) i) (q.map Leg.colour) x)
    (hone : ∀ w, ∀ z ∈ Icc (0 : ℝ) 1 ×ℂ Icc c e,
      G.vertex w = φ (patch (1 / 4) (3 / 4) a b z) → z = ⟨1 / 2, y⟩)
    (hsup : ∀ z ∈ Icc (0 : ℝ) 1 ×ℂ Icc c e, φ (patch (1 / 4) (3 / 4) a b z) ∈ G.support →
      ∃ i ∈ l, patch (1 / 4) (3 / 4) a b z ∈ crossArm (a + (b - a) * y) i) :
    HasValue G.toGraphData (φ ∘ patch (1 / 4) (3 / 4) a b) (Icc (0 : ℝ) 1 ×ℂ Icc c e) q x := by
  have hd : IsEmbeddedDisc τ (φ '' univ) (φ ∘ patch (1 / 4) (3 / 4) a b) :=
    hφ.disc (isEmbeddedDisc_patch (by norm_num) (by norm_num) hab fun _ _ _ _ => trivial)
  have hm : (φ ∘ patch (1 / 4) (3 / 4) a b) ⟨1 / 2, y⟩ = φ (proj ⟨1 / 2, a + (b - a) * y⟩) := by
    rw [Function.comp_apply, patch_apply]
    norm_num
  refine HasNode.hasValue G hd (isPiece_box le_rfl le_rfl hc he) (hm ▸ H) ?_ (fun z hz => ?_) ?_
    hone fun z hz hs => ?_
  · rw [interior_box]
    exact ⟨⟨by norm_num, by norm_num⟩, hcy, hye⟩
  · have hz : z.point ∈ l.map (armEnd c e y) := hq ▸ List.mem_map_of_mem hz
    obtain ⟨i, -, hi⟩ := List.mem_map.1 hz
    exact hi ▸ armEnd_mem_frontier ⟨hcy.le, hye.le⟩ i
  · have key : List.Forall₂ (fun K p => ∀ z ∈ Icc (0 : ℝ) 1 ×ℂ Icc c e,
        (φ ∘ patch (1 / 4) (3 / 4) a b) z ∈ K → z ∈ segment ℝ (⟨1 / 2, y⟩ : ℂ) p)
        (l.map fun i => φ '' crossArm (a + (b - a) * y) i) (q.map Leg.point) := by
      rw [hq, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      rintro i - z hz ⟨w, hw, e⟩
      obtain rfl := hφ.injective e
      exact mem_segment_of_mem_crossArm hab hz hw
    exact List.forall₂_map_right_iff.1 key
  · obtain ⟨i, hi, h⟩ := hsup z hz hs
    have hi : armEnd c e y i ∈ q.map Leg.point := hq ▸ List.mem_map_of_mem hi
    obtain ⟨p, hp, e⟩ := List.mem_map.1 hi
    exact ⟨p, hp, e ▸ mem_segment_of_mem_crossArm hab hz h⟩

end RefinedNotions.StringNet
