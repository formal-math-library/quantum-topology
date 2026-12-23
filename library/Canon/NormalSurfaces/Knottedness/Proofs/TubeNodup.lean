import Canon.Other.Proofs.Lemmas.Manifold.RunTube.Prisms

/-!
# The tetrahedra of the exterior of a tube are listed once each

A tetrahedron of the exterior of a tube of runs tells its kind, its triangle or segment and its
levels, so the list of these tetrahedra has no repetition.

## Main results

* `NormalSurfaces.RunTubeList.nodup_tetrahedra`.
-/

namespace NormalSurfaces.RunTubeList

open Canon.RunTube

variable {R : List Run}

/-- Lists of members that determine their source are listed once each. -/
theorem nodup_flatMap_of_source {α β : Type*} {l : List α} {f : α → List β} (hl : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup)
    (hd : ∀ a ∈ l, ∀ a' ∈ l, ∀ b ∈ f a, b ∈ f a' → a = a') : (l.flatMap f).Nodup :=
  List.nodup_flatMap.2 ⟨hf, hl.imp_of_mem fun ha ha' hne => List.disjoint_left.2
    fun b hb hb' => hne (hd _ ha _ ha' b hb hb')⟩

/-- The segments round a rectangle with four sides are listed once each. -/
theorem nodup_rimSegments {B : Block} (h₁ : B.1 < B.2.1) (h₂ : B.2.2.1 < B.2.2.2) :
    (rimSegments R B).Nodup := by
  simp only [rimSegments, List.nodup_append', nodup_sideSegments, true_and, List.disjoint_left,
    List.mem_append, or_imp, forall_and, mem_sideSegments]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    rintro s ⟨x, x', hx, rfl⟩ ⟨y, y', hy, e⟩ <;>
    simp [linePoint] at e <;> have := hx.lt <;> have := hy.lt <;> omega

/-- Numbers of corners are different. -/
theorem cornerNumber_inj {p q : ℤ × ℤ} (hp : p ∈ corners R)
    (e : cornerNumber R p = cornerNumber R q) : p = q :=
  (List.idxOf_inj hp).1 (Nat.add_left_cancel e)

/-- The ends of a segment on a rim are corners. -/
theorem mem_corners_of_rimSegment {B : Block} {s : (ℤ × ℤ) × (ℤ × ℤ)}
    (hs : s ∈ rimSegments R B) : s.1 ∈ corners R ∧ s.2 ∈ corners R ∧
      (blocks R).length ≤ cornerNumber R s.1 ∧ cornerNumber R s.1 < cornerNumber R s.2 := by
  obtain ⟨S, -, hs⟩ := mem_rimSegments.1 hs
  obtain ⟨x, x', hx, rfl⟩ := mem_sideSegments.1 hs
  obtain ⟨h₁, h₂, -⟩ := cornerNumber_lt_of_segment hx
  exact ⟨hx.left_mem, hx.right_mem, h₁, h₂⟩

/-- The triangles of a block are listed once each. -/
theorem nodup_blockTriangles {B : Block} (hB : B ∈ blocks R) : (blockTriangles R B).Nodup := by
  obtain ⟨-, h₁, -, -, h₂, -⟩ := block_bounds hB
  refine (nodup_rimSegments h₁ h₂).map_on fun s hs t _ e => ?_
  obtain ⟨hs₁, hs₂, -⟩ := mem_corners_of_rimSegment hs
  obtain ⟨-, e₁, e₂⟩ := Prod.mk.injEq .. ▸ e |>.imp_right fun h => Prod.mk.inj h
  exact Prod.ext (cornerNumber_inj hs₁ e₁) (cornerNumber_inj hs₂ e₂)

/-- The first number of a triangle is that of its block. -/
theorem fst_of_mem_blockTriangles {B : Block} {t : ℕ × ℕ × ℕ} (ht : t ∈ blockTriangles R B) :
    t.1 = (blocks R).idxOf B := by
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 ht
  rfl

/-- The three tetrahedra of a prism are different. -/
theorem nodup_prism (t : ℕ × ℕ × ℕ) (k : ℕ) :
    (prism t k).Nodup := by
  simp [prism, levelVertex]
  omega

/-- A prism tetrahedron starts over the first vertex of its triangle at the lower level. -/
theorem head_of_mem_prism {t : ℕ × ℕ × ℕ} {k : ℕ} {s : List ℕ} (hs : s ∈ prism t k) :
    s.getD 0 0 = levelVertex t.1 k := by
  simp only [prism, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> rfl

/-- A tetrahedron is in the prism of one triangle only. -/
theorem eq_of_mem_prism {t t' : ℕ × ℕ × ℕ} (h₁ : t.1 < t.2.1) (h₂ : t.2.1 < t.2.2)
    (h₁' : t'.1 < t'.2.1) (h₂' : t'.2.1 < t'.2.2) {k : ℕ} {s : List ℕ} (hs : s ∈ prism t k)
    (hs' : s ∈ prism t' k) : t = t' := by
  obtain ⟨a, b, c⟩ := t
  obtain ⟨a', b', c'⟩ := t'
  simp only [prism, List.mem_cons, List.not_mem_nil, or_false] at hs hs'
  simp only [Prod.mk.injEq]
  rcases hs with rfl | rfl | rfl <;> rcases hs' with e | e | e <;>
    simp [levelVertex] at e h₁ h₂ h₁' h₂' <;> omega

/-- The tetrahedra of the prisms are listed once each. -/
theorem nodup_prismTetrahedra (R : List Run) : (prismTetrahedra R).Nodup := by
  refine nodup_flatMap_of_source (nodup_blocks R) (fun B hB => nodup_flatMap_of_source
    (List.nodup_range.filter _) (fun k _ => nodup_flatMap_of_source (nodup_blockTriangles hB)
      (fun t _ => nodup_prism t k)
      fun t ht t' ht' s hs hs' => ?_) fun k hk k' hk' s hs hs' => ?_) fun B hB B' hB' s hs hs' => ?_
  · exact eq_of_mem_prism (blockTriangle_lt hB ht).1 (blockTriangle_lt hB ht).2.1
      (blockTriangle_lt hB ht').1 (blockTriangle_lt hB ht').2.1 hs hs'
  · obtain ⟨t, ht, hs⟩ := List.mem_flatMap.1 hs
    obtain ⟨t', ht', hs'⟩ := List.mem_flatMap.1 hs'
    have := (head_of_mem_prism hs).symm.trans (head_of_mem_prism hs')
    simp only [levelVertex, fst_of_mem_blockTriangles ht, fst_of_mem_blockTriangles ht'] at this
    omega
  · simp only [List.mem_flatMap, List.mem_filter, List.mem_range] at hs hs'
    obtain ⟨k, ⟨hk, -⟩, t, ht, hs⟩ := hs
    obtain ⟨k', ⟨hk', -⟩, t', ht', hs'⟩ := hs'
    have := (head_of_mem_prism hs).symm.trans (head_of_mem_prism hs')
    simp only [levelVertex, fst_of_mem_blockTriangles ht, fst_of_mem_blockTriangles ht'] at this
    exact (List.idxOf_inj hB).1 (by omega)

/-- The caps are listed once each. -/
theorem nodup_capCone (R : List Run) : (capCone R).Nodup := by
  refine nodup_flatMap_of_source (nodup_blocks R) (fun B hB => nodup_flatMap_of_source
    (nodup_blockTriangles hB) (fun t _ => by simp [levelVertex]) fun t ht t' ht' s hs hs' => ?_)
    fun B hB B' hB' s hs hs' => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs hs'
    obtain ⟨a, b, c⟩ := t
    obtain ⟨a', b', c'⟩ := t'
    simp only [Prod.mk.injEq]
    rcases hs with rfl | rfl <;> rcases hs' with e | e <;> simp [levelVertex] at e <;> omega
  · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hs hs'
    obtain ⟨t, ht, hs⟩ := hs
    obtain ⟨t', ht', hs'⟩ := hs'
    refine (List.idxOf_inj hB).1 ?_
    rw [← fst_of_mem_blockTriangles ht, ← fst_of_mem_blockTriangles ht']
    rcases hs with rfl | rfl <;> rcases hs' with e | e <;> simp [levelVertex] at e <;> omega

/-- The sides are listed once each. -/
theorem nodup_sideCone (R : List Run) : (sideCone R).Nodup := by
  refine nodup_flatMap_of_source (nodup_rimSegments ?_ ?_) (fun g hg => nodup_flatMap_of_source
    List.nodup_range (fun k _ => ?_) fun k hk k' hk' s hs hs' => ?_) fun g hg g' hg' s hs hs' => ?_
  · simp [boxRadius]; omega
  · simp [boxRadius]; omega
  · have := (mem_corners_of_rimSegment hg).2.2.2
    simp [levelVertex]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs hs'
    rcases hs with rfl | rfl <;> rcases hs' with e | e <;> simp [levelVertex] at e <;> omega
  · obtain ⟨hg₁, hg₂, -, hlt⟩ := mem_corners_of_rimSegment hg
    have hlt' := (mem_corners_of_rimSegment hg').2.2.2
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
      at hs hs'
    obtain ⟨k, hk, hs⟩ := hs
    obtain ⟨k', hk', hs'⟩ := hs'
    suffices cornerNumber R g.1 = cornerNumber R g'.1 ∧ cornerNumber R g.2 = cornerNumber R g'.2
      from Prod.ext (cornerNumber_inj hg₁ this.1) (cornerNumber_inj hg₂ this.2)
    rcases hs with rfl | rfl <;> rcases hs' with e | e <;> simp [levelVertex] at e <;> omega

/-- **The tetrahedra of the exterior are listed once each.** -/
theorem nodup_tetrahedra (R : List Run) : (tetrahedra R).Nodup := by
  simp only [tetrahedra, List.nodup_append', nodup_prismTetrahedra, nodup_capCone,
    nodup_sideCone, true_and, List.disjoint_left, List.mem_append, or_imp, forall_and]
  refine ⟨fun s hs hs' => pole_notMem_prism hs ?_, fun s hs hs' => pole_notMem_prism hs ?_,
    fun s hs hs' => ?_⟩
  · simp only [capCone, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hs'
    obtain ⟨B, -, t, -, rfl | rfl⟩ := hs' <;> simp
  · simp only [sideCone, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hs'
    obtain ⟨g, -, k, -, rfl | rfl⟩ := hs' <;> simp
  · simp only [capCone, sideCone, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hs hs'
    obtain ⟨B, hB, t, ht, hs⟩ := hs
    obtain ⟨g, hg, k, hk, hs'⟩ := hs'
    have := (mem_corners_of_rimSegment hg).2.2.1
    have := fst_of_mem_blockTriangles ht
    have := List.idxOf_lt_length_iff.2 hB
    rcases hs with rfl | rfl <;> rcases hs' with e | e <;> simp [levelVertex] at e <;> omega

end NormalSurfaces.RunTubeList
