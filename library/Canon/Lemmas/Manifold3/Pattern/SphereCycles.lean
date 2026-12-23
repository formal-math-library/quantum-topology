/-
The short cycles of a halved pattern on a combinatorial sphere.
-/
import Canon.Lemmas.Geometry.CirclePattern.RectangleRadii
import Canon.Lemmas.Manifold3.Pattern.SphereTriangles

/-!
# Short cycles in the sphere of a halved pattern

On a combinatorial sphere made of the triangles of a halved pattern the pairs of adjacent faces are
the darts off the diagonals.  A cycle of three edges with at most one diagonal bounds a triangle, as
the opposite faces at an ideal vertex have no common neighbour but the other two, and a cycle of
four edges off the diagonals bounds two.  No triangle has two diagonals.

## Main definitions and results

* `Manifold3.Pattern.Halving.diags`: the chosen diagonals.
* `Manifold3.Pattern.Halving.adj_iff`, `Manifold3.Pattern.Halving.triangle_cycle`,
  `Manifold3.Pattern.Halving.square_cycle`, `Manifold3.Pattern.Halving.next_notMem_diags`.
-/

noncomputable section

open Finset CirclePattern

namespace Manifold3.Pattern.Halving

variable {G F : Type} [Group G] [MulAction G F] {D : SimpleGraph F} (hS : IsSurfacePattern G D)
  [DecidableEq F] [Fintype F] (H : Halving D) {S : Sphere F H.triangles}
  (hS' : ∀ t, univ.image (S.corner t) = t.1)

open Classical in
/-- The chosen diagonals. -/
def diags : Finset (Sym2 F) := univ.image H.diag

/-- Membership among the diagonals. -/
theorem mem_diags {p : Sym2 F} : p ∈ H.diags ↔ ∃ s, H.diag s = p := by
  classical
  simp [diags]

include hS'

/-- The corners of a face are its elements. -/
theorem corner_mem (t : H.triangles) (i : Fin 3) : S.corner t i ∈ t.1 := by
  rw [← hS' t]
  exact mem_image_of_mem _ (mem_univ _)

/-- Two elements of a triangle are the ends of a dart. -/
theorem exists_dart {t : Finset F} (ht : t ∈ H.triangles) {u v : F} (hu : u ∈ t) (hv : v ∈ t)
    (huv : u ≠ v) : ∃ e, S.tail e = u ∧ S.head e = v := by
  have e := hS' ⟨t, ht⟩
  obtain ⟨i, -, hi⟩ := mem_image.1 (show u ∈ univ.image (S.corner ⟨t, ht⟩) by rw [e]; exact hu)
  obtain ⟨j, -, hj⟩ := mem_image.1 (show v ∈ univ.image (S.corner ⟨t, ht⟩) by rw [e]; exact hv)
  have h3 : ∀ p q : Fin 3, p = q ∨ q = p + 1 ∨ p = q + 1 := by decide
  rcases h3 i j with rfl | rfl | rfl
  · exact absurd (hi.symm.trans hj) huv
  · exact ⟨(⟨t, ht⟩, i), hi, hj⟩
  · exact ⟨S.mate (⟨t, ht⟩, j), (S.tail_mate _).trans hi, (S.head_mate _).trans hj⟩

/-- A dart is a diagonal exactly when its ends are not adjacent. -/
theorem dart_mem_diags (e : H.triangles × Fin 3) :
    s(S.tail e, S.head e) ∈ H.diags ↔ ¬D.Adj (S.tail e) (S.head e) := by
  rw [H.mem_diags]
  constructor
  · rintro ⟨s, hs⟩ hadj
    rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (H.isSquare s).2.2.2.2.2.2.1 (by rw [h1, h2]; exact hadj)
    · exact (H.isSquare s).2.2.2.2.2.2.1 (by rw [h1, h2]; exact hadj.symm)
  · intro hn
    have hne : S.tail e ≠ S.head e := Sphere.tail_ne_head e
    have hu := H.corner_mem hS' e.1 e.2
    have hv := H.corner_mem hS' e.1 (e.2 + 1)
    rcases H.mem_triangles.1 e.1.2 with h | ⟨s, h⟩
    · exact absurd (h.1 hu hv hne) hn
    · exact ⟨s, (H.eq_diag h hu hv hne hn).symm⟩

include hS in
/-- The adjacent faces are the ends of the darts off the diagonals. -/
theorem adj_iff (u v : F) :
    D.Adj u v ↔ ∃ e, S.tail e = u ∧ S.head e = v ∧ s(u, v) ∉ H.diags := by
  refine ⟨fun huv => ?_, ?_⟩
  · obtain ⟨t, ht, hu, hv⟩ := H.exists_triangle hS huv
    obtain ⟨e, rfl, rfl⟩ := H.exists_dart hS' ht hu hv huv.ne
    exact ⟨e, rfl, rfl, fun h => (H.dart_mem_diags hS' e).1 h huv⟩
  · rintro ⟨e, rfl, rfl, he⟩
    exact not_not.1 fun h => he ((H.dart_mem_diags hS' e).2 h)

/-- An edge of the triangulation off the diagonals joins adjacent faces. -/
theorem adj_of_mem_edgeSet {u v : F} (huv : s(u, v) ∈ edgeSet S.triangles)
    (h : s(u, v) ∉ H.diags) : D.Adj u v := by
  obtain ⟨e, rfl, rfl⟩ := S.mem_edgeSet.1 huv
  exact not_not.1 fun hn => h ((H.dart_mem_diags hS' e).2 hn)

/-- Every triangle is a face of the sphere. -/
theorem exists_vertices {t : Finset F} (ht : t ∈ H.triangles) :
    ∃ u ∈ S.triangles, vertices u = t := by
  refine ⟨S.triangle ⟨t, ht⟩, mem_image_of_mem _ (mem_univ _), ?_⟩
  refine Eq.trans ?_ (hS' ⟨t, ht⟩)
  ext x
  simp [S.mem_vertices_triangle]

omit hS' in
include hS in
/-- A common neighbour of the ends of a diagonal makes a triangle with it. -/
theorem mem_triangles_of_diag {x y z : F} (hxz : s(x, z) ∈ H.diags) (hxy : D.Adj x y)
    (hyz : D.Adj y z) : ({x, y, z} : Finset F) ∈ H.triangles := by
  obtain ⟨s, hs⟩ := H.mem_diags.1 hxz
  have hset : ({x, y, z} : Finset F) = {(H.cycle s).1, y, (H.cycle s).2.2.1} := by
    rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    ext; simp only [mem_insert, mem_singleton]; tauto
  have hy : D.Adj (H.cycle s).1 y ∧ D.Adj (H.cycle s).2.2.1 y := by
    rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ hxy, h2 ▸ hyz.symm⟩
    · exact ⟨h1 ▸ hyz.symm, h2 ▸ hxy⟩
  refine H.mem_triangles.2 (Or.inr ⟨s, ?_⟩)
  rw [hset]
  rcases hS.eq_or_eq_of_adj _ _ _ _ (H.isSquare s) y hy.1 hy.2 with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (by simp only [right]; rw [pair_comm])

include hS in
/-- A cycle of three edges with at most one diagonal bounds a triangle. -/
theorem triangle_cycle (x y z : F) (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (hsub : ({s(x, y), s(y, z), s(z, x)} : Finset _) ⊆ edgeSet S.triangles)
    (hcard : (({s(x, y), s(y, z), s(z, x)} : Finset _) ∩ H.diags).card ≤ 1) :
    ∃ t ∈ S.triangles, vertices t = {x, y, z} := by
  simp only [insert_subset_iff, singleton_subset_iff] at hsub
  obtain ⟨e1, e2, e3⟩ := hsub
  refine H.exists_vertices hS' ?_
  have adj : ∀ {u v : F}, s(u, v) ∈ edgeSet S.triangles → s(u, v) ∉ H.diags → D.Adj u v :=
    H.adj_of_mem_edgeSet hS'
  have htwo : ∀ {p q : Sym2 F}, p ≠ q → p ∈ H.diags → q ∈ H.diags →
      p ∈ ({s(x, y), s(y, z), s(z, x)} : Finset _) →
      q ∈ ({s(x, y), s(y, z), s(z, x)} : Finset _) → False := fun hpq hp hq hp' hq' => by
    have := card_le_card (insert_subset (mem_inter.2 ⟨hp', hp⟩)
      (singleton_subset_iff.2 (mem_inter.2 ⟨hq', hq⟩)))
    rw [card_pair hpq] at this
    omega
  have d12 : s(x, y) ≠ s(y, z) := by simp [hxy, hzx.symm]
  have d23 : s(y, z) ≠ s(z, x) := by simp [hyz, hxy.symm]
  have d31 : s(z, x) ≠ s(x, y) := by simp [hzx, hyz.symm]
  by_cases z1 : s(x, y) ∈ H.diags
  · rw [show ({x, y, z} : Finset F) = {x, z, y} by rw [pair_comm]]
    exact H.mem_triangles_of_diag hS z1 (adj e3 fun h => htwo d31 h z1 (by simp) (by simp)).symm
      (adj e2 fun h => htwo d12 z1 h (by simp) (by simp)).symm
  by_cases z2 : s(y, z) ∈ H.diags
  · rw [show ({x, y, z} : Finset F) = {y, x, z} from insert_comm x y {z}]
    exact H.mem_triangles_of_diag hS z2 (adj e1 z1).symm
      (adj e3 fun h => htwo d23 z2 h (by simp) (by simp)).symm
  by_cases z3 : s(z, x) ∈ H.diags
  · exact H.mem_triangles_of_diag hS (by rwa [Sym2.eq_swap]) (adj e1 z1) (adj e2 z2)
  · exact H.mem_triangles_of_adj (adj e1 z1) (adj e2 z2) (adj e3 z3)

include hS in
/-- A cycle of four edges off the diagonals bounds two triangles. -/
theorem square_cycle (x y z w : F) (_ : x ≠ y) (hxz : x ≠ z) (_ : x ≠ w) (_ : y ≠ z) (hyw : y ≠ w)
    (_ : z ≠ w) (hsub : ({s(x, y), s(y, z), s(z, w), s(w, x)} : Finset _) ⊆ edgeSet S.triangles)
    (hdisj : Disjoint ({s(x, y), s(y, z), s(z, w), s(w, x)} : Finset _) H.diags) :
    (∃ t ∈ S.triangles, ∃ s ∈ S.triangles, vertices t = {x, y, z} ∧ vertices s = {x, z, w}) ∨
      ∃ t ∈ S.triangles, ∃ s ∈ S.triangles, vertices t = {w, x, y} ∧ vertices s = {w, y, z} := by
  simp only [insert_subset_iff, singleton_subset_iff] at hsub
  simp only [disjoint_insert_left, disjoint_singleton_left] at hdisj
  have adj : ∀ {u v : F}, s(u, v) ∈ edgeSet S.triangles → s(u, v) ∉ H.diags → D.Adj u v :=
    H.adj_of_mem_edgeSet hS'
  have a1 := adj hsub.1 hdisj.1
  have a2 := adj hsub.2.1 hdisj.2.1
  have a3 := adj hsub.2.2.1 hdisj.2.2.1
  have a4 := adj hsub.2.2.2 hdisj.2.2.2
  by_cases hxz' : D.Adj x z
  · left
    obtain ⟨t, ht, ht'⟩ := H.exists_vertices hS' (H.mem_triangles_of_adj a1 a2 hxz'.symm)
    obtain ⟨u, hu, hu'⟩ := H.exists_vertices hS' (H.mem_triangles_of_adj hxz' a3 a4)
    exact ⟨t, ht, u, hu, ht', hu'⟩
  by_cases hyw' : D.Adj y w
  · right
    obtain ⟨t, ht, ht'⟩ := H.exists_vertices hS' (H.mem_triangles_of_adj a4 a1 hyw')
    obtain ⟨u, hu, hu'⟩ := H.exists_vertices hS' (H.mem_triangles_of_adj hyw'.symm a2 a3)
    exact ⟨t, ht, u, hu, ht', hu'⟩
  have hsq : IsSquare D x y z w := ⟨a1, a2, a3, a4, hxz, hyw, hxz', hyw'⟩
  let s : {s // IsSquareSet D s} := ⟨_, hsq.isSquareSet⟩
  have hset : ({x, y, z, w} : Finset F) =
      {(H.cycle s).1, (H.cycle s).2.1, (H.cycle s).2.2.1, (H.cycle s).2.2.2} := H.set_eq s
  have hd1 : (H.cycle s).1 ∈ ({x, y, z, w} : Finset F) := by rw [hset]; simp
  have hd2 : (H.cycle s).2.2.1 ∈ ({x, y, z, w} : Finset F) := by rw [hset]; simp
  have hdiag : s(x, z) ∈ H.diags ∨ s(w, y) ∈ H.diags := by
    have hd := H.mem_diags.2 ⟨s, rfl⟩
    rw [diag] at hd
    rcases hsq.eq_or_opposite hd1 hd2 (H.isSquare s).2.2.2.2.2.2.1 with
      e | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩
    · exact absurd e (H.isSquare s).2.2.2.2.1
    all_goals rw [g1, g2] at hd
    · exact Or.inl hd
    · exact Or.inl (by rwa [Sym2.eq_swap])
    · exact Or.inr (by rwa [Sym2.eq_swap])
    · exact Or.inr hd
  rcases hdiag with hd | hd
  · left
    obtain ⟨t, ht, ht'⟩ := H.exists_vertices hS' (H.mem_triangles_of_diag hS hd a1 a2)
    obtain ⟨u, hu, hu'⟩ := H.exists_vertices hS' (H.mem_triangles_of_diag hS hd a4.symm a3.symm)
    exact ⟨t, ht, u, hu, ht', hu'.trans (by rw [pair_comm])⟩
  · right
    obtain ⟨t, ht, ht'⟩ := H.exists_vertices hS' (H.mem_triangles_of_diag hS hd a4 a1)
    obtain ⟨u, hu, hu'⟩ := H.exists_vertices hS' (H.mem_triangles_of_diag hS hd a3.symm a2.symm)
    exact ⟨t, ht, u, hu, ht', hu'.trans (by rw [pair_comm])⟩

/-- No triangle has two diagonals. -/
theorem next_notMem_diags (e : H.triangles × Fin 3) (h1 : s(S.tail e, S.head e) ∈ H.diags) :
    s(S.tail (Sphere.next e), S.head (Sphere.next e)) ∉ H.diags := fun h2 => by
  have n1 := (H.dart_mem_diags hS' e).1 h1
  have n2 := (H.dart_mem_diags hS' (Sphere.next e)).1 h2
  have hne1 : S.tail e ≠ S.head e := Sphere.tail_ne_head e
  have hne2 : S.head e ≠ S.third e := (Sphere.third_ne_head (S := S) e).symm
  have hu := H.corner_mem hS' e.1 e.2
  have hv := H.corner_mem hS' e.1 (e.2 + 1)
  rcases H.mem_triangles.1 e.1.2 with h | ⟨s, h⟩
  · exact n1 (h.1 hu hv hne1)
  · have d1 := H.eq_diag h hu hv hne1 n1
    have d2 := H.eq_diag h hv (H.corner_mem hS' e.1 (e.2 + 1 + 1)) hne2 n2
    rcases Sym2.eq_iff.1 (d1.trans d2.symm) with ⟨h', -⟩ | ⟨h', -⟩
    exacts [hne1 h', Sphere.third_ne_tail (S := S) e h'.symm]

end Manifold3.Pattern.Halving
