/-
The links of the vertices of an oriented complex glued from its tetrahedra.
-/
import Canon.Lemmas.TuraevViro.Simplicial.Cells

/-!
# The links of the vertices of an oriented complex glued from its tetrahedra

The Euler characteristic of the link of a vertex of the glued tetrahedra counts sides, edges and
corners there. If the complex has connected links, then they correspond to the triangles, edges and
tetrahedra at the vertex.

## Main results

* `PreAbstractSimplicialComplex.twiceLinkEulerChar_eq`: the Euler characteristic of a link.
* `PreAbstractSimplicialComplex.isBoundaryVertex_iff`: the vertices on the boundary.
-/

namespace PreAbstractSimplicialComplex

open TuraevViro

variable {V : Type} [LT V] [DecidableEq V] {K : PreAbstractSimplicialComplex V} [K.IsOrdered]
  {P : Set (Fin 4 → V)} (hP : K.IsOrientation P)
include hP

omit hP in
/-- Every triangle at a vertex has a side that starts there. -/
theorem exists_side_triangle {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : K.HasConnectedLink {a, b, c}) : ∃ x : K.Side, sideVertices P x 1 = a ∧
      ({sideVertices P x 2, sideVertices P x 3} : Finset V) = {b, c} := by
  obtain ⟨σ, hσ⟩ := h.1
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hσ
  obtain ⟨ha, hb, hc⟩ := hσ
  obtain ⟨u, hu, hu'⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a, b, c}) (t := σ.verts)
    (Finset.card_le_three.trans_lt (by rw [σ.card_verts]; decide))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu'
  obtain ⟨x, rfl, hx0, hx⟩ := exists_side (P := P) ha hb hu hab (Ne.symm hu'.1) (Ne.symm hu'.2.1)
  rw [← image_sideVertices P x] at hc
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hc
  obtain rfl : i = 3 := by
    fin_cases i
    · exact absurd (hx0.symm.trans hi) hu'.2.2
    · exact hx.elim (fun h => absurd (h.1.symm.trans hi) hac)
        fun h => absurd (h.1.symm.trans hi) hbc
    · exact hx.elim (fun h => absurd (h.2.symm.trans hi) hbc)
        fun h => absurd (h.2.symm.trans hi) hac
    · rfl
  obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := hx
  · exact ⟨x, h1, by rw [h2, hi]⟩
  · have hn := sideVertices_nextSide P x
    refine ⟨nextSide P x, (congrFun hn 1).trans h2, ?_⟩
    exact (congrArg₂ (fun p q : V => ({p, q} : Finset V)) ((congrFun hn 2).trans hi)
      ((congrFun hn 3).trans h1)).trans (Finset.pair_comm _ _)

/-- Two sides of one triangle that start at one vertex are equal or opposite. -/
theorem side_eq_or_eq {x z : K.Side} (h1 : sideVertices P x 1 = sideVertices P z 1)
    (h23 : ({sideVertices P x 2, sideVertices P x 3} : Finset V) =
      {sideVertices P z 2, sideVertices P z 3}) :
    z = x ∨ ∃ y, AreGlued P x y ∧ z = nextSide P y := by
  obtain ⟨h2, h3⟩ | ⟨h2, h3⟩ := Set.pair_eq_pair_iff.1
    (by simpa using congrArg (fun s : Finset V => (s : Set V)) h23)
  · refine .inl (side_eq_of_forall_ne hP fun i hi => ?_)
    fin_cases i
    exacts [absurd rfl hi, h1.symm, h2.symm, h3.symm]
  · obtain ⟨y, rfl⟩ := surjective_nextSide P z
    have hn := sideVertices_nextSide P y
    refine .inr ⟨y, fun i hi => ?_, rfl⟩
    fin_cases i
    exacts [absurd rfl hi, ((congrFun hn 3).symm.trans h2.symm),
      (congrFun hn 1).symm.trans h1.symm, (congrFun hn 2).symm.trans h3.symm]

open Classical in
/-- The sides that start at a vertex, counted twice on the boundary, are twice the triangles
there. -/
theorem sum_sides_eq [Fintype K.Side] (h : ∀ s ∈ K.faces, K.HasConnectedLink s) (a : V)
    {T : Finset (Finset V)} (hT : ∀ t, t ∈ T ↔ t.card = 2 ∧ t ∈ (K.link {a}).faces) :
    ∑ x : K.Side with sideVertices P x 1 = a, (if ∃ y, AreGlued P x y then 1 else 2) =
      2 * T.card := by
  rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  rw [← Finset.sum_fiberwise_of_maps_to (t := T)
    (g := fun x : K.Side => {sideVertices P x 2, sideVertices P x 3})]
  · refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨hc, -, hd, hf⟩ := (hT t).1 ht
    obtain ⟨b, c, hbc, rfl⟩ := Finset.card_eq_two.1 hc
    simp only [Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton,
      not_or] at hd
    rw [Finset.union_comm, ← Finset.insert_eq] at hf
    obtain ⟨x, rfl, hx⟩ := exists_side_triangle (P := P) hd.1 hd.2 hbc (h _ hf)
    by_cases hg : ∃ y, AreGlued P x y
    · obtain ⟨y, hy⟩ := hg
      have hn := sideVertices_nextSide P y
      have hfib : {z ∈ ({z | sideVertices P z 1 = sideVertices P x 1} : Finset K.Side) |
          ({sideVertices P z 2, sideVertices P z 3} : Finset V) = {b, c}} = {x, nextSide P y} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h23⟩
          refine (side_eq_or_eq hP h1.symm (hx.trans h23.symm)).imp_right fun ⟨y', hy', hz⟩ => ?_
          rw [hz, hy'.unique hP hy]
        · rintro (rfl | rfl)
          · exact ⟨rfl, hx⟩
          · refine ⟨(congrFun hn 1).trans (hy 2 (by decide)), Eq.trans ?_ hx⟩
            exact (congrArg₂ (fun p q : V => ({p, q} : Finset V))
              ((congrFun hn 2).trans (hy 3 (by decide)))
              ((congrFun hn 3).trans (hy 1 (by decide)))).trans (Finset.pair_comm _ _)
      rw [hfib, Finset.sum_pair, if_pos ⟨y, hy⟩, if_pos]
      · obtain ⟨x, rfl⟩ := surjective_nextSide P x
        exact ⟨x, areGlued_nextSide_iff.2 hy.symm⟩
      · exact fun h => hy.ne hP ((congrFun hn 0).symm.trans (congrArg (sideVertices P · 0) h.symm))
    · have hfib : {z ∈ ({z | sideVertices P z 1 = sideVertices P x 1} : Finset K.Side) |
          ({sideVertices P z 2, sideVertices P z 3} : Finset V) = {b, c}} = {x} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h23⟩
          exact (side_eq_or_eq hP h1.symm (hx.trans h23.symm)).resolve_right
            fun ⟨y', hy', _⟩ => hg ⟨y', hy'⟩
        · rintro rfl
          exact ⟨rfl, hx⟩
      rw [hfib, Finset.sum_singleton, if_neg hg]
  · intro x hx
    obtain rfl := (Finset.mem_filter.1 hx).2
    have hinj := injective_sideVertices hP x
    refine (hT _).2 ⟨Finset.card_pair (hinj.ne (by decide)), Finset.insert_nonempty _ _, ?_, ?_⟩
    · simp [hinj.eq_iff]
    · rw [Finset.union_comm, ← Finset.insert_eq]
      exact mem_faces_of_subset x.1.verts_mem
        (insert_sideTriangle (P := P) x ▸ Finset.subset_insert _ _) (Finset.insert_nonempty _ _)

/-- The sides that start at a vertex of the glued tetrahedra. -/
theorem vertexOf_eq_iff (h : ∀ s ∈ K.faces, K.HasConnectedLink s) {v : (cellGluing hP).MVertex}
    (x : K.Side) : (cellGluing hP).vertexOf x = v ↔ sideVertices P x 1 = cellVertex hP v := by
  rw [← cellVertex_vertexOf hP]
  exact ((bijOn_cellVertex hP fun a ha => h _ ha).injOn.eq_iff trivial trivial).symm

/-- The oriented edges at a vertex of the glued tetrahedra are the edges there. -/
theorem ncard_orientedEdge (h : ∀ s ∈ K.faces, K.HasConnectedLink s) (v : (cellGluing hP).MVertex)
    {T : Finset (Finset V)} (hT : ∀ t, t ∈ T ↔ t.card = 1 ∧ t ∈ (K.link {cellVertex hP v}).faces) :
    (Quot.mk (cellGluing hP).SameDirection '' {d | (cellGluing hP).vertexOf d = v}).ncard =
      T.card := by
  let f : (cellGluing hP).OrientedEdge → Finset V := Quot.lift (fun x : K.Side =>
    {sideVertices P x 2}) fun x y h => congrArg _ (sideVertices_eq_of_sameDirection hP h).2
  have hinj : Set.InjOn f
      (Quot.mk (cellGluing hP).SameDirection '' {d | (cellGluing hP).vertexOf d = v}) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    have h1 := ((vertexOf_eq_iff hP h x).1 hx).trans ((vertexOf_eq_iff hP h y).1 hy).symm
    have h2 : sideVertices P x 2 = sideVertices P y 2 := Finset.singleton_injective hxy
    exact mk_sameDirection_eq hP h1 h2 ((h _ (ends_mem_faces x)).2 _ _ (ends_subset_verts x)
      (h1 ▸ h2 ▸ ends_subset_verts y))
  have himg : f '' (Quot.mk (cellGluing hP).SameDirection '' {d | (cellGluing hP).vertexOf d = v}) =
      T := by
    ext t
    rw [Finset.mem_coe, hT]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [← (vertexOf_eq_iff hP h x).1 hx]
      refine ⟨Finset.card_singleton _, Finset.singleton_nonempty _, Finset.disjoint_singleton.2
        fun h => absurd (injective_sideVertices hP x h) (by decide), ?_⟩
      rw [Finset.union_comm]
      exact ends_mem_faces x
    · rintro ⟨hc, -, hd, hf⟩
      obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 hc
      rw [Finset.disjoint_singleton] at hd
      rw [← Finset.insert_eq] at hf
      obtain ⟨σ, hσ⟩ := (h _ hf).1
      obtain ⟨x, -, h1, rfl⟩ := exists_side_of_mem (P := P)
        (hσ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        (hσ (Finset.mem_insert_self b _)) hd.symm
      exact ⟨_, ⟨x, (vertexOf_eq_iff hP h x).2 h1, rfl⟩, rfl⟩
  exact hinj.ncard_image.symm.trans ((congrArg Set.ncard himg).trans (Set.ncard_coe_finset T))

/-- The corners of 3-cells at a vertex of the glued tetrahedra are the tetrahedra there. -/
theorem ncard_corner (h : ∀ s ∈ K.faces, K.HasConnectedLink s) (v : (cellGluing hP).MVertex)
    {T : Finset (Finset V)} (hT : ∀ t, t ∈ T ↔ t.card = 3 ∧ t ∈ (K.link {cellVertex hP v}).faces) :
    {w : Σ p, (cellGluing hP).Vertex p | Quot.mk (cellGluing hP).SameVertex w = v}.ncard =
      T.card := by
  have hv : ∀ w : Σ _ : K.OrdTetrahedron, Fin 4, Quot.mk (cellGluing hP).SameVertex w = v ↔
      w.1.toFun w.2 = cellVertex hP v := fun w =>
    ((bijOn_cellVertex hP fun a ha => h _ ha).injOn.eq_iff trivial trivial).symm
  have hmem : ∀ w : Σ _ : K.OrdTetrahedron, Fin 4, w.1.toFun w.2 ∈ w.1.verts := fun w =>
    w.1.image_toFun ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let f : (Σ _ : K.OrdTetrahedron, Fin 4) → Finset V := fun w => w.1.verts.erase (cellVertex hP v)
  have hinj : Set.InjOn f {w | Quot.mk (cellGluing hP).SameVertex w = v} := by
    intro w hw w' hw' hww
    have h1 := (hv w).1 hw
    have h2 := (hv w').1 hw'
    obtain ⟨σ, i⟩ := w
    obtain ⟨τ, j⟩ := w'
    have ha : cellVertex hP v ∈ σ.verts := h1 ▸ hmem ⟨σ, i⟩
    have hb : cellVertex hP v ∈ τ.verts := h2 ▸ hmem ⟨τ, j⟩
    obtain rfl : σ = τ := OrdTetrahedron.verts_injective ((Finset.insert_erase ha).symm.trans
      ((congrArg (insert _) hww).trans (Finset.insert_erase hb)))
    exact congrArg _ (σ.toFun_injective (h1.trans h2.symm))
  have himg : f '' {w | Quot.mk (cellGluing hP).SameVertex w = v} = T := by
    ext t
    rw [Finset.mem_coe, hT]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have ha := (hv w).1 hw ▸ hmem w
      have hc := (Finset.card_erase_of_mem ha).trans (congrArg (· - 1) w.1.card_verts)
      refine ⟨hc, Finset.card_pos.1 (by rw [hc]; decide), ?_, ?_⟩
      · exact Finset.disjoint_singleton_right.2 (Finset.notMem_erase _ _)
      · rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase ha]
        exact w.1.verts_mem
    · rintro ⟨hc, -, hd, hf⟩
      rw [Finset.disjoint_singleton_right] at hd
      rw [Finset.union_comm, ← Finset.insert_eq] at hf
      obtain ⟨σ, hσ⟩ := OrdTetrahedron.exists_verts_eq hf
        (by rw [Finset.card_insert_of_notMem hd, hc])
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (σ.image_toFun.trans hσ ▸ Finset.mem_insert_self _ t)
      exact ⟨⟨σ, i⟩, (hv ⟨σ, i⟩).2 hi,
        (congrArg (Finset.erase · _) hσ).trans (Finset.erase_insert hd)⟩
  exact hinj.ncard_image.symm.trans ((congrArg Set.ncard himg).trans (Set.ncard_coe_finset T))

open Classical in
/-- **The Euler characteristic of the link of a vertex** of the glued tetrahedra is that of the link
in the complex. -/
theorem twiceLinkEulerChar_eq (h : ∀ s ∈ K.faces, K.HasConnectedLink s)
    (v : (cellGluing hP).MVertex) {L : Finset (Finset V)}
    (hL : ∀ t, t ∈ L ↔ t ∈ (K.link {cellVertex hP v}).faces) :
    (cellGluing hP).twiceLinkEulerChar v = 2 * ∑ t ∈ L, (-1 : ℤ) ^ (t.card - 1) := by
  have := finite_ordTetrahedron hP.2.2.2.1
  have := Fintype.ofFinite K.OrdTetrahedron
  have hT : ∀ n t, t ∈ ({t ∈ L | t.card = n} : Finset (Finset V)) ↔
      t.card = n ∧ t ∈ (K.link {cellVertex hP v}).faces := fun n t => by
    rw [Finset.mem_filter, hL, and_comm]
  have h2 := sum_sides_eq hP h (cellVertex hP v) (hT 2)
  rw [CellGluing.twiceLinkEulerChar, ncard_orientedEdge hP h v (hT 1), ncard_corner hP h v (hT 3)]
  have hi : {d | (cellGluing hP).vertexOf d = v ∧ (cellGluing hP).IsInterior d}.ncard =
      Finset.card {x : K.Side | sideVertices P x 1 = cellVertex hP v ∧ ∃ y, AreGlued P x y} :=
    (congrArg Set.ncard (Set.ext fun x : K.Side => Iff.trans (and_congr (vertexOf_eq_iff hP h x)
      (isInterior_iff hP)) (by simp))).trans (Set.ncard_coe_finset _)
  have hf : {d | (cellGluing hP).vertexOf d = v ∧ ¬ (cellGluing hP).IsInterior d}.ncard =
      Finset.card {x : K.Side | sideVertices P x 1 = cellVertex hP v ∧ ¬ ∃ y, AreGlued P x y} :=
    (congrArg Set.ncard (Set.ext fun x : K.Side => Iff.trans (and_congr (vertexOf_eq_iff hP h x)
      (not_congr (isInterior_iff hP))) (by simp))).trans (Set.ncard_coe_finset _)
  have hs : ∀ t ∈ L, (-1 : ℤ) ^ (t.card - 1) = (if t.card = 1 then 1 else 0) -
      (if t.card = 2 then 1 else 0) + if t.card = 3 then 1 else 0 := fun t ht => by
    obtain ⟨hne, hd, hf⟩ := (hL t).1 ht
    have h0 := hne.card_pos
    have h4 := hP.2.2.2.2 _ hf
    rw [Finset.card_union_of_disjoint hd, Finset.card_singleton] at h4
    have h3 : t.card ≤ 3 := by omega
    interval_cases t.card <;> rfl
  rw [Finset.sum_ite, Finset.filter_filter, Finset.filter_filter, Finset.sum_const,
    Finset.sum_const, smul_eq_mul, smul_eq_mul] at h2
  rw [hi, hf, Finset.sum_congr rfl hs, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_boole]
  omega

/-- The sides of a triangle are glued if it lies in another tetrahedron. -/
theorem exists_areGlued_iff_exists_ne {x : K.Side} : (∃ y, AreGlued P x y) ↔
    ∃ σ : K.OrdTetrahedron, sideTriangle P x ⊆ σ.verts ∧ σ ≠ x.1 := by
  constructor
  · rintro ⟨y, hy⟩
    have h := ((exists_areGlued_iff hP).1 ⟨y, hy, rfl⟩).1
    refine ⟨y.1, ?_, fun hxy => h (hxy ▸ sideVertices_mem_verts y 0)⟩
    rw [← insert_sideTriangle (P := P), hy.sideTriangle_eq]
    exact Finset.subset_insert _ _
  · rintro ⟨σ, hσ, hne⟩
    obtain ⟨w, hw, hσ⟩ := Finset.exists_eq_insert_iff.2
      ⟨hσ, by rw [card_sideTriangle hP, σ.card_verts]⟩
    have hx : w ∉ x.1.verts := fun hx => hne <| OrdTetrahedron.verts_injective <|
      Finset.eq_of_subset_of_card_le (hσ ▸ Finset.insert_subset hx (insert_sideTriangle (P := P) x ▸
        Finset.subset_insert _ _)) (x.1.card_verts.trans σ.card_verts.symm).le
    obtain ⟨y, hy, -⟩ := (exists_areGlued_iff hP).2 ⟨hx, hσ ▸ σ.verts_mem⟩
    exact ⟨y, hy⟩

/-- A vertex of the glued tetrahedra is on the boundary if and only if a triangle at it lies in
exactly one tetrahedron. -/
theorem isBoundaryVertex_iff (h : ∀ s ∈ K.faces, K.HasConnectedLink s)
    (v : (cellGluing hP).MVertex) : (cellGluing hP).IsBoundaryVertex v ↔
      ∃ t ∈ K.faces, cellVertex hP v ∈ t ∧ t.card = 3 ∧ ∃! σ : K.OrdTetrahedron, t ⊆ σ.verts := by
  have hsub : ∀ x : K.Side, sideTriangle P x ⊆ x.1.verts := fun x =>
    insert_sideTriangle (P := P) x ▸ Finset.subset_insert _ _
  constructor
  · rintro ⟨(x : K.Side), hx, hxv⟩
    rw [isInterior_iff, exists_areGlued_iff_exists_ne hP] at hx
    refine ⟨sideTriangle P x,
      mem_faces_of_subset x.1.verts_mem (hsub x) (Finset.insert_nonempty _ _),
      (vertexOf_eq_iff hP h x).1 hxv ▸ Finset.mem_insert_self _ _, card_sideTriangle hP x, x.1,
      hsub x, fun σ hσ => by_contra fun hne => hx ⟨σ, hσ, hne⟩⟩
  · rintro ⟨t, ht, hv, hc, hu⟩
    obtain ⟨b, c, hbc, he⟩ := Finset.card_eq_two.1
      ((Finset.card_erase_of_mem hv).trans (congrArg (· - 1) hc))
    have hb : b ∈ t.erase (cellVertex hP v) := he ▸ Finset.mem_insert_self _ _
    have hc : c ∈ t.erase (cellVertex hP v) :=
      he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have ht' : {cellVertex hP v, b, c} = t :=
      (congrArg (insert _) he.symm).trans (Finset.insert_erase hv)
    obtain ⟨x, hxv, hx⟩ := exists_side_triangle (P := P) (Finset.ne_of_mem_erase hb).symm
      (Finset.ne_of_mem_erase hc).symm hbc (h _ (ht' ▸ ht))
    refine ⟨x, ?_, (vertexOf_eq_iff hP h x).2 hxv⟩
    rw [isInterior_iff, exists_areGlued_iff_exists_ne hP]
    have hxt : sideTriangle P x = t := by
      rw [sideTriangle, hx, hxv, ht']
    exact fun ⟨σ, hσ, hne⟩ => hne (hu.unique (hxt ▸ hσ) (hxt ▸ hsub x))

end PreAbstractSimplicialComplex
