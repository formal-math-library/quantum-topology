/-
Labelled surfaces that triangulate smooth surfaces.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.SphereSurface
import Canon.Lemmas.FurtherTheory.RTDefect.Category.Pieces
import Canon.Lemmas.FurtherTheory.RTDefect.StarRealisation
import Canon.Lemmas.FurtherNotions.RTDefect.Triangles

/-!
# Labelled surfaces that triangulate smooth surfaces

Whether a labelled surface triangulates a closed oriented surface depends on its triangles and their
orientations alone.  The boundary of a tetrahedron does, and so do the surfaces that arise from it
when edges are cut.  So do the double cones on circles.

## Main definitions

* `Supplements.IsRealisable K`: the complex `K` triangulates a closed oriented surface.
* `Supplements.HasTriangles K A`: the ordered triangles in `A` are those of `K`.
* `Supplements.doubleCone a b u n`: the triangles of the double cone on a circle.

## Main results

* `Supplements.IsRealisable.starEdge`: surfaces with a cut edge.
* `Supplements.isRealisable_of_doubleCone`: double cones.
-/

open Finset BordismB DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect
open FurtherTheory.RTDefect FurtherNotions.RTDefect

universe u v

namespace Supplements

variable {L : Fin 4 → Type u} {L' : Fin 4 → Type v} {K : StratifiedComplex L 1}
  {K' : StratifiedComplex L' 1}

/-- The complex triangulates a closed oriented surface, with a Lagrangian subspace. -/
def IsRealisable (K : StratifiedComplex L 1) : Prop :=
  ∃ (F : ExtendedSurface) (T : TriangulationB F.surface.carrier) (v : Fin T.numVertices → ℕ),
    IsRealisation K T v F.surface.orientation 2

/-- Only the simplices and the orientations of the triangles matter. -/
theorem IsRealisable.congr (h : IsRealisable K) (hf : K'.faces = K.faces)
    (ho : ∀ s ∈ K.faces, s.card = 3 → K'.orient s = K.orient s) : IsRealisable K' := by
  obtain ⟨F, T, v, h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨F, T, v, h₁, h₂, fun s => hf ▸ h₃ s, hf ▸ h₄, fun a ha hs => ?_⟩
  rw [ho _ (by rw [← image_image]; exact (h₃ _).1 hs)
    (by rw [card_image_of_injective _ ha.injective, card_univ, Fintype.card_fin])]
  exact h₅ a ha hs

/-- An edge can be cut. -/
theorem IsRealisable.starEdge (h : IsRealisable K) {p q w : ℕ} (hpq : p ≠ q) (hw : w ∉ K.vertices)
    (he : {p, q} ∈ K.faces) : IsRealisable (K.starEdge p q w) := by
  obtain ⟨F, T, v, h⟩ := h
  obtain ⟨T', v', h', -⟩ := exists_isRealisation_starEdge h hpq hw he
  exact ⟨F, T', v', h'⟩

/-- The vertices can have other names. -/
theorem IsRealisable.map (h : IsRealisable K) {f : ℕ → ℕ} (hf : Set.InjOn f K.vertices) :
    IsRealisable (K.map f) := by
  obtain ⟨F, T, v, h⟩ := h
  obtain ⟨T', v', h', -⟩ := exists_isRealisation_map h rfl hf
  exact ⟨F, T', v', h'⟩

/-- The boundary of a tetrahedron is realised by the round sphere. -/
theorem isRealisable_tetrahedron {D : DefectData.{u} 3} (r : D.Label 3) :
    IsRealisable (tetrahedronComplex r) :=
  ⟨_, _, _, (sphereDefectSurface r).isRealisation⟩

/-- The triples in `A` are triangles of the surface `K` with a positive order of their vertices, and
every simplex lies in one of them. -/
structure HasTriangles (K : StratifiedComplex L 1) (A : Set (ℕ × ℕ × ℕ)) : Prop where
  isTri : ∀ t ∈ A, IsTri K 1 t.1 t.2.1 t.2.2
  exists_subset : ∀ s ∈ K.faces, ∃ t ∈ A, s ⊆ {t.1, t.2.1, t.2.2}

variable {A B : Set (ℕ × ℕ × ℕ)} {a b c p q w z z' : ℕ}

/-- The simplices are determined by the triangles. -/
theorem HasTriangles.mem_faces_iff (h : HasTriangles K A) (s : Finset ℕ) :
    s ∈ K.faces ↔ s.Nonempty ∧ ∃ t ∈ A, s ⊆ {t.1, t.2.1, t.2.2} :=
  ⟨fun hs => ⟨nonempty_of_mem_faces hs, h.exists_subset s hs⟩, fun ⟨hs, t, ht, hst⟩ =>
    K.isSome_of_subset (h.isTri t ht).2.1 hst hs⟩

/-- Of two surfaces with the same triangles one is realised if the other one is. -/
theorem HasTriangles.isRealisable (h' : HasTriangles K' A) (h : HasTriangles K A)
    (hK : IsRealisable K) : IsRealisable K' := by
  refine hK.congr (Set.ext fun s => (h'.mem_faces_iff s).trans (h.mem_faces_iff s).symm)
    fun s hs h3 => ?_
  obtain ⟨t, ht, hst⟩ := h.exists_subset s hs
  obtain rfl := eq_of_subset_of_card_le hst (card_le_three.trans h3.ge)
  exact mul_right_cancel (mul_right_cancel ((h'.isTri t ht).2.2.trans (h.isTri t ht).2.2.symm))

/-- Other orders of the vertices of the triangles. -/
theorem HasTriangles.of_subset (h : HasTriangles K A) (hB : ∀ t ∈ B, IsTri K 1 t.1 t.2.1 t.2.2)
    (hA : ∀ t ∈ A, ∃ t' ∈ B, ({t.1, t.2.1, t.2.2} : Finset ℕ) ⊆ {t'.1, t'.2.1, t'.2.2}) :
    HasTriangles K B where
  isTri := hB
  exists_subset s hs := by
    obtain ⟨t, ht, hst⟩ := h.exists_subset s hs
    obtain ⟨t', ht', h'⟩ := hA t ht
    exact ⟨t', ht', hst.trans h'⟩

/-- The triangles of a surface with other names of the vertices. -/
theorem HasTriangles.map (h : HasTriangles K A) {f : ℕ → ℕ} (hf : Set.InjOn f K.vertices) :
    HasTriangles (K.map f) ((fun t => (f t.1, f t.2.1, f t.2.2)) '' A) where
  isTri := by
    rintro _ ⟨t, ht, rfl⟩
    have ht := h.isTri t ht
    have hi := orient_map_image hf ht.isTop
    simp only [image_insert, image_singleton] at hi
    exact ht.image (hf.mono (coe_subset_vertices ht.2.1)) hi.1.mem_faces hi.2
  exists_subset s hs := by
    obtain ⟨s, hs', rfl⟩ := exists_of_mem_faces_map hs
    obtain ⟨t, ht, hst⟩ := h.exists_subset s hs'
    exact ⟨_, ⟨t, ht, rfl⟩, (image_subset_image hst).trans (by simp)⟩

/-- A triangle of a surface with a cut edge has the order of the one from which it is cut off. -/
theorem isTri_starEdge {x y z : ℕ} {δ : ℤˣ} (hn : [x, y, z].Nodup)
    (hf : {x, y, z} ∈ (K.starEdge p q w).faces)
    (h : let f := starRenaming p q w {x, y, z}
      IsTri K δ (f x) (f y) (f z)) : IsTri (K.starEdge p q w) δ x y z := by
  have h' : IsTri (K.starEdge p q w) _ x y z := ⟨hn, hf, rfl⟩
  exact ⟨hn, hf, h'.starRenaming.2.2.symm.trans h.2.2⟩

/-- The simplices that the triangle `{p, q, z}` contains after the edge `{p, q}` is cut. -/
theorem starParent_subset_iff (hn : [w, p, q, z].Nodup) {s : Finset ℕ} :
    ¬ {p, q} ⊆ s ∧ starParent p q w s ⊆ {p, q, z} ↔ s ⊆ {p, w, z} ∨ s ⊆ {w, q, z} := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  have hs : starParent p q w s ⊆ {p, q, z} ↔ ∀ x ∈ s, x = w ∨ x = p ∨ x = q ∨ x = z := by
    unfold starParent
    split_ifs with hw
    · rw [union_subset_iff]
      simp only [subset_iff, mem_erase, mem_insert, mem_singleton]
      refine ⟨fun h x hx => ?_, fun h => ⟨fun x hx => (h x hx.2).resolve_left hx.1, by tauto⟩⟩
      by_cases hxw : x = w
      exacts [.inl hxw, .inr (h.1 ⟨hxw, hx⟩)]
    · simp only [subset_iff, mem_insert, mem_singleton]
      exact forall₂_congr fun x hx => by simp [ne_of_mem_of_not_mem hx hw]
  rw [hs, insert_subset_iff, singleton_subset_iff, subset_iff, subset_iff]
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro ⟨h, hs⟩
    by_cases hp : p ∈ s
    · exact .inl fun x hx => by have := hs x hx; have : x ≠ q := fun e => h ⟨hp, e ▸ hx⟩; tauto
    · exact .inr fun x hx => by have := hs x hx; have : x ≠ p := fun e => hp (e ▸ hx); tauto
  · rintro (h | h)
    · exact ⟨fun hs => by have := h hs.2; tauto, fun x hx => by have := h hx; tauto⟩
    · exact ⟨fun hs => by have := h hs.1; tauto, fun x hx => by have := h hx; tauto⟩

/-- The triangles of a surface in which an edge is cut: each of the two triangles at this edge is
divided into two. -/
theorem HasTriangles.starEdge (h : HasTriangles K (insert (p, q, z) (insert (q, p, z') A)))
    (hA : ∀ t ∈ A, ¬ {p, q} ⊆ ({t.1, t.2.1, t.2.2} : Finset ℕ)) (hw : w ∉ K.vertices) :
    HasTriangles (K.starEdge p q w)
      (insert (p, w, z) (insert (w, q, z) (insert (q, w, z') (insert (w, p, z') A)))) := by
  have h₁ := h.isTri (p, q, z) (by simp)
  have h₂ := h.isTri (q, p, z') (by simp)
  have hne {t : Finset ℕ} (ht : t ∈ K.faces) : w ∉ t := fun h => hw (mem_vertices_of_mem ht h)
  have hn₁ : [w, p, q, z].Nodup := List.nodup_cons.2 ⟨by simpa using hne h₁.2.1, h₁.1⟩
  have hn₂ : [w, q, p, z'].Nodup := List.nodup_cons.2 ⟨by simpa using hne h₂.2.1, h₂.1⟩
  have k₁ (s : Finset ℕ) := starParent_subset_iff hn₁ (s := s)
  have k₂ (s : Finset ℕ) : ¬ {p, q} ⊆ s ∧ starParent p q w s ⊆ {q, p, z'} ↔
      s ⊆ {q, w, z'} ∨ s ⊆ {w, p, z'} := by
    rw [← starParent_subset_iff hn₂, starParent, starParent, pair_comm]
  have hf {s t : Finset ℕ} (ht : t ∈ K.faces) (hs : s.Nonempty)
      (h : ¬ {p, q} ⊆ s ∧ starParent p q w s ⊆ t) : s ∈ (K.starEdge p q w).faces :=
    mem_faces_starEdge.2 ⟨h.1, K.isSome_of_subset ht h.2 (starParent_nonempty hs)⟩
  constructor
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn₁ hn₂
    rintro t (rfl | rfl | rfl | rfl | ht)
    · refine isTri_starEdge (by simp; tauto)
        (hf h₁.2.1 (insert_nonempty _ _) ((k₁ _).2 (.inl subset_rfl))) ?_
      simpa [starRenaming, Ne.symm hn₁.1.1, Ne.symm hn₁.1.2.2] using h₁
    · refine isTri_starEdge (by simp; tauto)
        (hf h₁.2.1 (insert_nonempty _ _) ((k₁ _).2 (.inr subset_rfl))) ?_
      simpa [starRenaming, Ne.symm hn₁.1.2.1, Ne.symm hn₁.1.2.2, Ne.symm hn₁.1.1, hn₁.2.1] using h₁
    · refine isTri_starEdge (by simp; tauto)
        (hf h₂.2.1 (insert_nonempty _ _) ((k₂ _).2 (.inl subset_rfl))) ?_
      simpa [starRenaming, Ne.symm hn₂.1.1, Ne.symm hn₂.1.2.2, Ne.symm hn₂.1.2.1, hn₁.2.1.1,
        hn₂.2.2.1] using h₂
    · refine isTri_starEdge (by simp; tauto)
        (hf h₂.2.1 (insert_nonempty _ _) ((k₂ _).2 (.inr subset_rfl))) ?_
      simpa [starRenaming, Ne.symm hn₁.1.1, Ne.symm hn₂.1.2.2] using h₂
    · have hA := hA t ht
      have ht := h.isTri t (by simp [ht])
      have hw := hne ht.2.1
      refine isTri_starEdge ht.1
        (hf ht.2.1 (insert_nonempty _ _) ⟨hA, (starParent_of_notMem hw).subset⟩) ?_
      simp only [mem_insert, mem_singleton, not_or] at hw
      simpa [starRenaming, Ne.symm hw.1, Ne.symm hw.2.1, Ne.symm hw.2.2] using ht
  · intro s hs
    obtain ⟨hs, hs'⟩ := mem_faces_starEdge.1 hs
    simp only [Set.exists_mem_insert]
    obtain ⟨t, rfl | rfl | ht, hst⟩ := h.exists_subset _ hs'
    · exact ((k₁ s).1 ⟨hs, hst⟩).imp_right .inl
    · exact .inr (.inr (((k₂ s).1 ⟨hs, hst⟩).imp_right .inl))
    · by_cases hws : w ∈ s
      · exact absurd (subset_union_right.trans ((if_pos hws).symm.subset.trans hst)) (hA t ht)
      · exact .inr (.inr (.inr (.inr ⟨t, ht, starParent_of_notMem hws ▸ hst⟩)))

/-- The triangles of the boundary of a tetrahedron. -/
theorem hasTriangles_tetrahedron {D : DefectData.{u} 3} (r : D.Label 3) :
    HasTriangles (tetrahedronComplex r) {(0, 2, 6), (2, 0, 4), (2, 4, 6), (0, 6, 4)} := by
  have hf (s : Finset ℕ) : s ∈ (tetrahedronComplex r).faces ↔
      s.Nonempty ∧ s ⊂ ({0, 2, 4, 6} : Finset ℕ) := by
    rw [mem_faces, label_tetrahedron, isSome_ite_none]
  refine ⟨fun t ht => ?_, fun s hs => ?_⟩
  · have ho {s : Finset ℕ} (hs : s.Nonempty ∧ s ⊂ evenVertices 4) (h3 : s.card + 1 = 4) :=
      orient_joinSphere_empty r (c := 1) (by norm_num) hs h3
    rcases ht with rfl | rfl | rfl | rfl
    all_goals refine ⟨by decide, (hf _).2 (by decide), ?_⟩
    all_goals
      rw [tetrahedronComplex, ho (by decide) (by decide)]
      decide
  · have hs := ((hf s).1 hs).2
    rw [ssubset_iff_exists_subset_erase] at hs
    simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left] at hs
    rcases hs with hs | hs | hs | hs
    · exact ⟨(2, 4, 6), by simp, hs.trans (by decide)⟩
    · exact ⟨(0, 6, 4), by simp, hs.trans (by decide)⟩
    · exact ⟨(0, 2, 6), by simp, hs.trans (by decide)⟩
    · exact ⟨(2, 0, 4), by simp, hs.trans (by decide)⟩

/-- The triangles between two apices `a` and `b` and the path `u 0, …, u m`. -/
def pathTriangles (a b : ℕ) (u : ℕ → ℕ) (m : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {t | ∃ i < m, t = (u i, u (i + 1), a) ∨ t = (u (i + 1), u i, b)}

theorem pathTriangles_succ (u : ℕ → ℕ) (m : ℕ) : pathTriangles a b u (m + 1) =
    insert (u m, u (m + 1), a) (insert (u (m + 1), u m, b) (pathTriangles a b u m)) := by
  ext t
  simp only [pathTriangles, Nat.lt_succ_iff_lt_or_eq, Set.mem_ofPred_eq, Set.mem_insert_iff,
    or_and_right, exists_or, exists_eq_left]
  rw [or_comm, or_assoc]

/-- The triangles of the double cone with the apices `a` and `b` on the circle with the vertices
`u 0, …, u m`. -/
def doubleCone (a b : ℕ) (u : ℕ → ℕ) (m : ℕ) : Set (ℕ × ℕ × ℕ) :=
  insert (u m, u 0, a) (insert (u 0, u m, b) (pathTriangles a b u m))

/-- There are double cones that are realised. -/
theorem exists_doubleCone : ∀ {m : ℕ}, 2 ≤ m → ∃ K : StratifiedComplex (bulkLabels.{0} 3) 1,
    IsRealisable K ∧ HasTriangles K (doubleCone 0 1 (· + 2) m)
  | 0, h | 1, h => absurd h (by norm_num)
  | 2, _ => by
    let K : StratifiedComplex (bulkLabels.{0} 3) 1 :=
      tetrahedronComplex (D := DefectData.closed.{0} 3) ⟨⟨⟩, rfl⟩
    have hK : HasTriangles K _ := hasTriangles_tetrahedron (D := DefectData.closed.{0} 3) _
    let f (x : ℕ) : ℕ := if x = 0 then 1 else if x = 2 then 0 else x / 2
    have hf : Set.InjOn f K.vertices := fun x hx y hy h => by
      have hv {v : ℕ} (hv : v ∈ K.vertices) : v ∈ ({0, 2, 4, 6} : Finset ℕ) := by
        obtain ⟨t, ht, hvt⟩ := hK.exists_subset _ hv
        refine singleton_subset_iff.1 (hvt.trans ?_)
        rcases ht with rfl | rfl | rfl | rfl <;> decide
      have key : ∀ x ∈ ({0, 2, 4, 6} : Finset ℕ), ∀ y ∈ ({0, 2, 4, 6} : Finset ℕ), f x = f y →
        x = y := by decide
      exact key x (hv hx) y (hv hy) h
    have h := hK.map hf
    simp only [Set.image_insert_eq, Set.image_singleton] at h
    change HasTriangles _ {(1, 0, 3), (0, 1, 2), (0, 2, 3), (1, 3, 2)} at h
    have hw : 4 ∉ (K.map f).vertices := fun hw => by
      obtain ⟨t, ht, hvt⟩ := h.exists_subset _ hw
      rcases ht with rfl | rfl | rfl | rfl <;> exact absurd hvt (by decide)
    have h' := h.starEdge (w := 4) (by simp [insert_subset_iff]) hw
    refine ⟨_, ((isRealisable_tetrahedron (D := DefectData.closed.{0} 3) _).map hf).starEdge
      one_ne_zero hw ((h.mem_faces_iff _).2 ⟨insert_nonempty _ _, _, Set.mem_insert _ _, by simp⟩),
      h'.of_subset ?_ ?_⟩
    · have h₁ := h'.isTri
      simp only [Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq] at h₁
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h₁
      rintro t (rfl | rfl | ⟨i, hi, rfl | rfl⟩)
      · exact h₃.rotate.rotate
      · exact h₄.rotate
      all_goals interval_cases i
      exacts [h₅.rotate.rotate, h₂.rotate, h₆.rotate.rotate, h₁.rotate.rotate]
    · rintro t (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨_, .inr (.inr ⟨1, by norm_num, .inr rfl⟩), by decide⟩
      · exact ⟨_, .inr (.inr ⟨1, by norm_num, .inl rfl⟩), by decide⟩
      · exact ⟨_, .inl rfl, by decide⟩
      · exact ⟨_, .inr (.inl rfl), by decide⟩
      · exact ⟨_, .inr (.inr ⟨0, by norm_num, .inl rfl⟩), by decide⟩
      · exact ⟨_, .inr (.inr ⟨0, by norm_num, .inr rfl⟩), by decide⟩
  | m + 3, _ => by
    obtain ⟨K, hK, h⟩ := exists_doubleCone (m := m + 2) (by omega)
    have he : {m + 2 + 2, 0 + 2} ∈ K.faces := (h.mem_faces_iff _).2
      ⟨insert_nonempty _ _, _, Set.mem_insert _ _, by simp [insert_subset_iff]⟩
    have hw : m + 5 ∉ K.vertices := fun hw => by
      obtain ⟨t, ht, hw⟩ := h.exists_subset _ hw
      rw [singleton_subset_iff] at hw
      rcases ht with rfl | rfl | ⟨i, hi, rfl | rfl⟩ <;>
        simp only [mem_insert, mem_singleton] at hw <;> omega
    have h' := h.starEdge ?_ hw
    · refine ⟨_, hK.starEdge (by omega) hw he, ?_⟩
      rw [doubleCone, pathTriangles_succ]
      convert h' using 1
      ext t
      simp only [Set.mem_insert_iff]
      tauto
    · rintro t ⟨i, hi, rfl | rfl⟩ hs
      all_goals
        simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton] at hs
        omega

/-- Double cones on circles are realised. -/
theorem isRealisable_of_doubleCone {u : ℕ → ℕ} {m : ℕ} (hm : 2 ≤ m)
    (hn : (a :: b :: (List.range (m + 1)).map u).Nodup)
    (h : ∀ i ≤ m, IsTri K 1 a (u i) (u ((i + 1) % (m + 1))) ∧
      IsTri K (-1) b (u i) (u ((i + 1) % (m + 1))))
    (hs : ∀ s ∈ K.faces, ∃ i ≤ m, ∃ x ∈ [a, b], s ⊆ {x, u i, u ((i + 1) % (m + 1))}) :
    IsRealisable K := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_map, List.mem_range, not_or, not_exists,
    not_and] at hn
  obtain ⟨⟨hab, ha⟩, hb, hu⟩ := hn
  have hmod {i : ℕ} (hi : i < m) : (i + 1) % (m + 1) = i + 1 := Nat.mod_eq_of_lt (by omega)
  have hK : HasTriangles K (doubleCone a b u m) := by
    refine ⟨?_, fun s hs' => ?_⟩
    · have hb {x y : ℕ} (h : IsTri K (-1) b x y) : IsTri K 1 y x b :=
        (neg_neg (1 : ℤˣ) ▸ h.swap).rotate.rotate
      rintro t (rfl | rfl | ⟨i, hi, rfl | rfl⟩)
      · simpa using (h m le_rfl).1.rotate.rotate
      · simpa using hb (h m le_rfl).2
      · simpa [hmod hi] using (h i hi.le).1.rotate.rotate
      · simpa [hmod hi] using hb (h i hi.le).2
    · obtain ⟨i, hi, x, hx, hsx⟩ := hs s hs'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hi.lt_or_eq with hi | rfl
      · rw [hmod hi] at hsx
        rcases hx with rfl | rfl
        · exact ⟨_, .inr (.inr ⟨i, hi, .inl rfl⟩), hsx.trans (by simp [insert_subset_iff])⟩
        · exact ⟨_, .inr (.inr ⟨i, hi, .inr rfl⟩), hsx.trans (by simp [insert_subset_iff])⟩
      · rw [Nat.mod_self] at hsx
        rcases hx with rfl | rfl
        · exact ⟨_, .inl rfl, hsx.trans (by simp [insert_subset_iff])⟩
        · exact ⟨_, .inr (.inl rfl), hsx.trans (by simp [insert_subset_iff])⟩
  obtain ⟨K₀, hK₀, h₀⟩ := exists_doubleCone hm
  let f (x : ℕ) : ℕ := if x = 0 then a else if x = 1 then b else u (x - 2)
  have hf : Set.InjOn f K₀.vertices := fun x hx y hy h => by
    have hv {v : ℕ} (hv : v ∈ K₀.vertices) : v ≤ m + 2 := by
      obtain ⟨t, ht, hvt⟩ := h₀.exists_subset _ hv
      rw [singleton_subset_iff] at hvt
      rcases ht with rfl | rfl | ⟨i, hi, rfl | rfl⟩ <;>
        simp only [mem_insert, mem_singleton] at hvt <;> omega
    have hx := hv hx
    have hy := hv hy
    rcases x with _ | _ | x <;> rcases y with _ | _ | y
    exacts [rfl, absurd h hab, absurd h.symm (ha y (by omega)), absurd h.symm hab, rfl,
      absurd h.symm (hb y (by omega)), absurd h (ha x (by omega)), absurd h (hb x (by omega)),
      congrArg (· + 2) (List.inj_on_of_nodup_map hu (by simp; omega) (by simp; omega) h)]
  refine hK.isRealisable ?_ (hK₀.map hf)
  convert h₀.map hf using 1
  rw [doubleCone, doubleCone, Set.image_insert_eq, Set.image_insert_eq]
  congr 2
  ext t
  constructor
  · rintro ⟨i, hi, rfl | rfl⟩
    exacts [⟨_, ⟨i, hi, .inl rfl⟩, rfl⟩, ⟨_, ⟨i, hi, .inr rfl⟩, rfl⟩]
  · rintro ⟨_, ⟨i, hi, rfl | rfl⟩, rfl⟩
    exacts [⟨i, hi, .inl rfl⟩, ⟨i, hi, .inr rfl⟩]

end Supplements
