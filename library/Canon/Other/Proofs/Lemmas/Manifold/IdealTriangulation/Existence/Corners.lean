import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.Exceptional
import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.BoundaryHug

/-!
# The corners at a vertex that no loop passes through

At a marked point that is not both ends of an edge, the corners lie in different faces and follow
one another in one run: a cycle at an interior point, a fan between two boundary edges at a point
of the boundary.

## Main definitions

* `Canon.IdealTriangulation.IsRunAt`: a run through all corners at a point.
* `Canon.IdealTriangulation.edgesAt`: the edges with an end at a point.

## Main results

* `Canon.IdealTriangulation.exists_run_of_mem_interior`,
  `Canon.IdealTriangulation.exists_run_of_mem_boundary`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- The marked point at which a corner is. -/
def cornerPoint (c : Fin T.numFaces × Fin 3) : S.carrier :=
  T.face c.1 (stdTriangleVertex (c.2 + 1))

/-- The edges with an end at a point. -/
def edgesAt (v : S.carrier) : Set (Fin T.numEdges) := {i | T.edge i 0 = v ∨ T.edge i 1 = v}

/-- The ends of an edge are those of a side on it. -/
lemma edge_ends_eq (f : Fin T.numFaces) (n : Fin 3) :
    (T.edge (T.side f n) 0 = T.face f (stdTriangleVertex n) ∧
        T.edge (T.side f n) 1 = T.face f (stdTriangleVertex (n + 1))) ∨
      (T.edge (T.side f n) 1 = T.face f (stdTriangleVertex n) ∧
        T.edge (T.side f n) 0 = T.face f (stdTriangleVertex (n + 1))) := by
  have h0 := T.edge_sideParam f n (left_mem_Icc.2 zero_le_one)
  have h1 := T.edge_sideParam f n (right_mem_Icc.2 zero_le_one)
  simp only [sidePath, sub_zero, sub_self, one_smul, zero_smul, add_zero, zero_add] at h0 h1
  rcases (T.sideParam_bijOn_and_ends f n).2 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a] at h0 <;>
    rw [b] at h1
  exacts [.inl ⟨h0, h1⟩, .inr ⟨h0, h1⟩]

/-- The edges on the two sides at a corner end at its point. -/
lemma side_mem_edgesAt (c : Fin T.numFaces × Fin 3) :
    T.side c.1 c.2 ∈ T.edgesAt (T.cornerPoint c) ∧
      T.side c.1 (c.2 + 1) ∈ T.edgesAt (T.cornerPoint c) := by
  constructor
  · rcases T.edge_ends_eq c.1 c.2 with ⟨-, h⟩ | ⟨-, h⟩
    exacts [.inr h, .inl h]
  · rcases T.edge_ends_eq c.1 (c.2 + 1) with ⟨h, -⟩ | ⟨h, -⟩
    exacts [.inl h, .inr h]

/-- An edge with an end at a point is on a side at a corner there. -/
lemma exists_corner_of_mem_edgesAt {v : S.carrier} {i : Fin T.numEdges} (hi : i ∈ T.edgesAt v) :
    ∃ c, T.cornerPoint c = v ∧ (T.side c.1 c.2 = i ∨ T.side c.1 (c.2 + 1) = i) := by
  obtain ⟨⟨f, n⟩, rfl⟩ := T.exists_side_eq i
  have key : v = T.face f (stdTriangleVertex (n + 1)) ∨ v = T.face f (stdTriangleVertex n) := by
    rcases T.edge_ends_eq f n with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hi with h | h <;>
      first
        | exact .inl (h.symm.trans b)
        | exact .inr (h.symm.trans a)
  rcases key with rfl | rfl
  · exact ⟨(f, n), rfl, .inl rfl⟩
  · exact ⟨(f, n - 1), by simp [cornerPoint], .inr (by simp)⟩

variable {T}

/-- Both sides at a corner join its point to other points when no edge is a loop there. -/
lemma vertex_ne_of_not_loop {v : S.carrier} (hloop : ∀ i, T.edge i 0 = v → T.edge i 1 ≠ v)
    {c : Fin T.numFaces × Fin 3} (hc : T.cornerPoint c = v) :
    T.face c.1 (stdTriangleVertex c.2) ≠ v ∧ T.face c.1 (stdTriangleVertex (c.2 + 2)) ≠ v := by
  constructor <;> intro h
  · rcases T.edge_ends_eq c.1 c.2 with ⟨a, b⟩ | ⟨a, b⟩
    exacts [hloop _ (a.trans h) (b.trans hc), hloop _ (b.trans hc) (a.trans h)]
  · have e : c.2 + 1 + 1 = c.2 + 2 := by rw [add_assoc]; rfl
    rcases T.edge_ends_eq c.1 (c.2 + 1) with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [e] at b
    exacts [hloop _ (a.trans hc) (b.trans h), hloop _ (b.trans h) (a.trans hc)]

/-- The corners at a point that no loop passes through lie in different faces. -/
lemma eq_of_fst_eq_of_not_loop {v : S.carrier} (hloop : ∀ i, T.edge i 0 = v → T.edge i 1 ≠ v)
    {c d : Fin T.numFaces × Fin 3} (hc : T.cornerPoint c = v) (hd : T.cornerPoint d = v)
    (h : c.1 = d.1) : c = d := by
  obtain ⟨h0, h2⟩ := vertex_ne_of_not_loop hloop hc
  have key : ∀ a b : Fin 3, b = a ∨ b + 1 = a ∨ b + 1 = a + 2 := by decide
  rw [cornerPoint, ← h] at hd
  rcases key c.2 d.2 with e | e | e
  · exact Prod.ext h e.symm
  · exact absurd (e ▸ hd) h0
  · exact absurd (e ▸ hd) h2

variable (T)

/-- A run of `k` consecutive corners through all corners at `v`, in different faces. -/
structure IsRunAt (v : S.carrier) (k : ℕ) (c : ℕ → Fin T.numFaces × Fin 3) : Prop where
  pos : 0 < k
  point : ∀ j < k, T.cornerPoint (c j) = v
  next : ∀ j, j + 1 < k → T.gluing.NextCorner (c j) (c (j + 1))
  inj : ∀ i < k, ∀ j < k, (c i).1 = (c j).1 → i = j
  all : ∀ d, T.cornerPoint d = v → ∃ j < k, c j = d

variable {T}

/-- Following the next corner from one that reaches all corners at its point gives a run. -/
lemma exists_run {v : S.carrier} (hloop : ∀ i, T.edge i 0 = v → T.edge i 1 ≠ v)
    {c₀ : Fin T.numFaces × Fin 3} (hc₀ : T.cornerPoint c₀ = v)
    (hall : ∀ d, T.cornerPoint d = v → Relation.ReflTransGen T.gluing.NextCorner c₀ d) :
    ∃ k c, T.IsRunAt v k c ∧ c 0 = c₀ ∧
      ∀ d, T.gluing.NextCorner (c (k - 1)) d → d = c₀ := by
  classical
  let nx : Fin T.numFaces × Fin 3 → Fin T.numFaces × Fin 3 := fun x =>
    if h : ∃ y, T.gluing.NextCorner x y then h.choose else x
  have hnx : ∀ x y, T.gluing.NextCorner x y → nx x = y := fun x y h => by
    simp only [nx, dif_pos (⟨y, h⟩ : ∃ y, T.gluing.NextCorner x y)]
    exact T.gluing.nextCorner_rightUnique (Exists.choose_spec (⟨y, h⟩ : ∃ y, _)) h
  have horbit : ∀ d, T.cornerPoint d = v → ∃ j, nx^[j] c₀ = d := fun d hd => by
    have h := hall d hd
    induction h with
    | refl => exact ⟨0, rfl⟩
    | @tail b c hb hbc ih =>
      obtain ⟨j, hj⟩ := ih ((T.face_vertex_eq_of_nextCorner hbc).trans hd)
      exact ⟨j + 1, by rw [Function.iterate_succ_apply', hj, hnx b c hbc]⟩
  have hpt : ∀ j, T.cornerPoint (nx^[j] c₀) = v := fun j => by
    induction j with
    | zero => exact hc₀
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      by_cases h : ∃ y, T.gluing.NextCorner (nx^[j] c₀) y
      · simp only [nx, dif_pos h]
        exact (T.face_vertex_eq_of_nextCorner h.choose_spec).symm.trans ih
      · simp only [nx, dif_neg h]
        exact ih
  -- the first time at which the sequence repeats itself or cannot go on
  have hrep : ∃ m, nx^[m + 1] c₀ ∈ (Finset.range (m + 1)).image fun i => nx^[i] c₀ := by
    obtain ⟨i, j, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite fun j => nx^[j] c₀
    wlog hij : i < j generalizing i j
    · exact this j i hne.symm he.symm (lt_of_le_of_ne (not_lt.1 hij) hne.symm)
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    exact ⟨m, Finset.mem_image.2 ⟨i, Finset.mem_range.2 hij, he⟩⟩
  set k := Nat.find hrep + 1 with hk
  have hinj : ∀ i < k, ∀ j < k, nx^[i] c₀ = nx^[j] c₀ → i = j := by
    have key : ∀ i j, i < j → j < k → nx^[i] c₀ ≠ nx^[j] c₀ := fun i j hij hj h => by
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      exact Nat.find_min hrep (by omega : m < Nat.find hrep)
        (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hij, h⟩)
    intro i hi j hj h
    rcases lt_trichotomy i j with e | e | e
    exacts [absurd h (key i j e hj), e, absurd h.symm (key j i e hi)]
  have hback : ∀ j, ∃ i < k, nx^[j] c₀ = nx^[i] c₀ := fun j => by
    induction j with
    | zero => exact ⟨0, Nat.succ_pos _, rfl⟩
    | succ j ih =>
      obtain ⟨i, hi, e⟩ := ih
      rcases (Nat.succ_le_of_lt hi).eq_or_lt with h | h
      · obtain ⟨l, hl, hle⟩ := Finset.mem_image.1 (Nat.find_spec hrep)
        refine ⟨l, Finset.mem_range.1 hl, ?_⟩
        rw [hle, Function.iterate_succ_apply', e, ← Function.iterate_succ_apply' nx i c₀]
        exact congrArg (fun m => nx^[m] c₀) h
      · exact ⟨i + 1, h, by rw [Function.iterate_succ_apply', e, Function.iterate_succ_apply']⟩
  have hnext : ∀ j, j + 1 < k → T.gluing.NextCorner (nx^[j] c₀) (nx^[j + 1] c₀) := fun j hj => by
    by_cases h : ∃ y, T.gluing.NextCorner (nx^[j] c₀) y
    · rw [Function.iterate_succ_apply', hnx _ _ h.choose_spec]
      exact h.choose_spec
    · refine absurd (hinj j (by omega) (j + 1) hj ?_) (by omega)
      rw [Function.iterate_succ_apply']
      simp only [nx, dif_neg h]
  refine ⟨k, fun j => nx^[j] c₀, ⟨Nat.succ_pos _, fun j _ => hpt j, hnext, fun i hi j hj h =>
    hinj i hi j hj (eq_of_fst_eq_of_not_loop hloop (hpt i) (hpt j) h), fun d hd => ?_⟩, rfl,
    fun d hd => ?_⟩
  · obtain ⟨j, rfl⟩ := horbit d hd
    obtain ⟨i, hi, e⟩ := hback j
    exact ⟨i, hi, e.symm⟩
  · obtain ⟨j, rfl⟩ := horbit d ((T.face_vertex_eq_of_nextCorner hd).symm.trans (hpt _))
    obtain ⟨i, hi, e⟩ := hback j
    rw [e] at hd ⊢
    rcases i with - | i
    · rfl
    · exact absurd (hinj i (by omega) (k - 1) (by omega)
        (T.gluing.nextCorner_leftUnique (hnext i hi) hd)) (by omega)

/-- A corner that follows none has a boundary edge before it. -/
lemma isBoundaryEdge_before_first {d : Fin T.numFaces × Fin 3}
    (h : ∀ e, ¬T.gluing.NextCorner e d) : T.gluing.IsBoundaryEdge (T.side d.1 (d.2 + 1)) := by
  refine (T.gluing.ncard_incidences _).resolve_right fun h2 => ?_
  obtain ⟨x, hx, hne⟩ := exists_ne_of_one_lt_ncard
    (s := T.gluing.incidences (T.side d.1 (d.2 + 1))) (lt_of_lt_of_eq one_lt_two h2.symm)
    (d.1, d.2 + 1)
  exact h x ⟨(hx : T.side x.1 x.2 = _).symm, hne.symm⟩

/-- A corner that has no next one has a boundary edge after it. -/
lemma isBoundaryEdge_after_last {d : Fin T.numFaces × Fin 3}
    (h : ∀ e, ¬T.gluing.NextCorner d e) : T.gluing.IsBoundaryEdge (T.side d.1 d.2) := by
  by_contra hn
  obtain ⟨e, he⟩ := T.gluing.exists_nextCorner (k := d) hn
  exact h e he

/-- The boundary edges at a corner have their ends on the boundary. -/
lemma mem_boundary_of_isBoundaryEdge {f : Fin T.numFaces} {n : Fin 3}
    (h : T.gluing.IsBoundaryEdge (T.side f n)) :
    T.face f (stdTriangleVertex n) ∈ S.boundary ∧
      T.face f (stdTriangleVertex (n + 1)) ∈ S.boundary := by
  have hb := (T.gluing_isBoundaryEdge_iff _).1 h
  set a := T.edge (T.side f n)
  have hcl : ∀ t ∈ Icc (0 : ℝ) 1, a t ∈ S.boundary := fun t ht => by
    refine ((ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := S.carrier) (n := ∞)
      (by simp)).closure_subset_iff.2 hb) ?_
    exact ((a.continuousOn t ht).mono Ioo_subset_Icc_self).mem_closure_image
      (by rwa [closure_Ioo zero_ne_one])
  have h0 := hcl 0 (left_mem_Icc.2 zero_le_one)
  have h1 := hcl 1 (right_mem_Icc.2 zero_le_one)
  rcases T.edge_ends_eq f n with ⟨p, q⟩ | ⟨p, q⟩
  exacts [⟨p ▸ h0, q ▸ h1⟩, ⟨p ▸ h1, q ▸ h0⟩]

/-- At an interior point every corner has a next one and the run closes up. -/
theorem exists_run_of_mem_interior {v : S.carrier} (hv : v ∈ S.marked) (hi : v ∈ S.interior)
    (hloop : ∀ i, T.edge i 0 = v → T.edge i 1 ≠ v) :
    ∃ k c, T.IsRunAt v k c ∧ T.gluing.NextCorner (c (k - 1)) (c 0) := by
  have hsucc : ∀ d, T.cornerPoint d = v → ∃ e, T.gluing.NextCorner d e := fun d hd =>
    T.gluing.exists_nextCorner fun h => disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary hi
      (hd ▸ (mem_boundary_of_isBoundaryEdge (f := d.1) (n := d.2) h).2)
  choose! g hg using hsucc
  have hgv : ∀ x, T.cornerPoint x = v → ∀ j, T.cornerPoint (g^[j] x) = v := fun x hx j => by
    induction j with
    | zero => exact hx
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (T.face_vertex_eq_of_nextCorner (hg _ ih)).symm.trans ih
  -- turning on from a corner comes back to it
  have hback : ∀ x, T.cornerPoint x = v → ∀ y, T.gluing.NextCorner x y →
      Relation.ReflTransGen T.gluing.NextCorner y x := fun x hx y hxy => by
    have hcancel : ∀ i m, g^[i] x = g^[i + m] x → x = g^[m] x := fun i m => by
      induction i with
      | zero => simp
      | succ i ih =>
        intro e
        rw [Nat.succ_add, Function.iterate_succ_apply', Function.iterate_succ_apply'] at e
        exact ih (T.gluing.nextCorner_leftUnique (hg _ (hgv x hx i)) (e ▸ hg _ (hgv x hx (i + m))))
    obtain ⟨i, j, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite fun j => g^[j] x
    wlog hij : i < j generalizing i j
    · exact this j i hne.symm he.symm (lt_of_le_of_ne (not_lt.1 hij) hne.symm)
    obtain ⟨m, rfl⟩ : ∃ m, j = i + (m + 1) := ⟨j - i - 1, by omega⟩
    have hm := hcancel i (m + 1) he
    have hrel : ∀ l, Relation.ReflTransGen T.gluing.NextCorner (g x) (g^[l + 1] x) := fun l => by
      induction l with
      | zero => exact .refl
      | succ l ih =>
        refine ih.tail ?_
        rw [Function.iterate_succ_apply' g (l + 1)]
        exact hg _ (hgv x hx _)
    rw [T.gluing.nextCorner_rightUnique hxy (hg x hx)]
    have := hrel m
    rwa [← hm] at this
  obtain ⟨c₀, hc₀⟩ := T.exists_corner_of_mem_marked hv
  have hall : ∀ d, T.cornerPoint d = v → Relation.ReflTransGen T.gluing.NextCorner c₀ d := by
    have key : ∀ a b, Relation.EqvGen T.gluing.NextCorner a b → T.cornerPoint a = v →
        T.cornerPoint b = v ∧ Relation.ReflTransGen T.gluing.NextCorner a b ∧
          Relation.ReflTransGen T.gluing.NextCorner b a := fun a b hab => by
      suffices h : (T.cornerPoint a = v ∨ T.cornerPoint b = v) →
          (T.cornerPoint a = v ∧ T.cornerPoint b = v) ∧
          Relation.ReflTransGen T.gluing.NextCorner a b ∧
            Relation.ReflTransGen T.gluing.NextCorner b a from
        fun ha => ⟨(h (.inl ha)).1.2, (h (.inl ha)).2⟩
      induction hab with
      | rel x y hxy =>
        intro h
        have e : T.cornerPoint x = T.cornerPoint y := T.face_vertex_eq_of_nextCorner hxy
        have hx : T.cornerPoint x = v := h.elim id e.trans
        refine ⟨⟨hx, e ▸ hx⟩, .single hxy, ?_⟩
        exact hback x hx y hxy
      | refl x => exact fun h => ⟨⟨h.elim id id, h.elim id id⟩, .refl, .refl⟩
      | symm x y _ ih => exact fun h => ⟨(ih h.symm).1.symm, (ih h.symm).2.symm⟩
      | trans x y z _ _ i₁ i₂ =>
        intro h
        rcases h with h | h
        · obtain ⟨⟨-, hy⟩, a, b⟩ := i₁ (.inl h)
          obtain ⟨⟨-, hz⟩, a', b'⟩ := i₂ (.inl hy)
          exact ⟨⟨h, hz⟩, a.trans a', b'.trans b⟩
        · obtain ⟨⟨hy, -⟩, a', b'⟩ := i₂ (.inr h)
          obtain ⟨⟨hx, -⟩, a, b⟩ := i₁ (.inr hy)
          exact ⟨⟨hx, h⟩, a.trans a', b'.trans b⟩
    exact fun d hd =>
      (key c₀ d (T.eqvGen_nextCorner_of_vertex_eq (hc₀.trans hd.symm)) hc₀).2.1
  obtain ⟨k, c, hrun, h0, hlast⟩ := exists_run hloop hc₀ hall
  have he := hg _ (hrun.point (k - 1) (by have := hrun.pos; omega))
  exact ⟨k, c, hrun, by rwa [h0, ← hlast _ he]⟩

/-- At a point of the boundary the run is a fan. -/
theorem exists_run_of_mem_boundary {v : S.carrier} (hv : v ∈ S.marked) (hb : v ∈ S.boundary)
    (hloop : ∀ i, T.edge i 0 = v → T.edge i 1 ≠ v) :
    ∃ k c, T.IsRunAt v k c ∧ (∀ d, ¬T.gluing.NextCorner d (c 0)) ∧
      ∀ d, ¬T.gluing.NextCorner (c (k - 1)) d := by
  classical
  obtain ⟨d₀, hd₀⟩ := T.exists_corner_of_mem_marked hv
  -- a corner that follows none
  obtain ⟨c₀, hc₀, hfirst⟩ : ∃ c₀, T.cornerPoint c₀ = v ∧ ∀ d, ¬T.gluing.NextCorner d c₀ := by
    by_contra h
    push Not at h
    choose! g hg using h
    have hgv : ∀ x, T.cornerPoint x = v → T.cornerPoint (g x) = v := fun x hx =>
      (T.face_vertex_eq_of_nextCorner (hg x hx)).trans hx
    have hit : ∀ j, T.cornerPoint (g^[j] d₀) = v := fun j => by
      induction j with
      | zero => exact hd₀
      | succ j ih => rw [Function.iterate_succ_apply']; exact hgv _ ih
    have hrel : ∀ i j, i ≤ j →
        Relation.ReflTransGen T.gluing.NextCorner (g^[j] d₀) (g^[i] d₀) := fun i j hij => by
      induction hij with
      | refl => exact .refl
      | @step m _ ih =>
        refine Relation.ReflTransGen.head ?_ ih
        rw [Function.iterate_succ_apply']
        exact hg _ (hit m)
    obtain ⟨i, j, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite fun j => g^[j] d₀
    wlog hij : i < j generalizing i j
    · exact this j i hne.symm he.symm (lt_of_le_of_ne (not_lt.1 hij) hne.symm)
    refine T.not_transGen_nextCorner_of_mem_boundary (c := g^[i] d₀) ?_
      (Relation.TransGen.tail' (b := g^[i + 1] d₀) ?_ ?_)
    · show T.cornerPoint (g^[i] d₀) ∈ S.boundary
      rwa [hit i]
    · have := hrel (i + 1) j hij
      rwa [← show g^[i] d₀ = g^[j] d₀ from he] at this
    · rw [Function.iterate_succ_apply']
      exact hg _ (hit i)
  obtain ⟨k, c, hrun, h0, hlast⟩ := exists_run hloop hc₀ fun d hd =>
    T.reflTransGen_first hfirst (hd.trans hc₀.symm)
  exact ⟨k, c, hrun, h0 ▸ hfirst, fun d hd => hfirst _ (hlast d hd ▸ hd)⟩

namespace IsRunAt

variable {v : S.carrier} {k : ℕ} {c : ℕ → Fin T.numFaces × Fin 3}

/-- Different corners of a run have different sides after them. -/
lemma side_injOn (h : T.IsRunAt v k c) (hloop : ∀ i, T.edge i 0 = v → T.edge i 1 ≠ v)
    {i j : ℕ} (hi : i < k) (hj : j < k) (he : T.side (c i).1 (c i).2 = T.side (c j).1 (c j).2) :
    i = j := by
  by_contra hne
  have hne' : c i ≠ c j := fun e => hne (h.inj i hi j hj (congrArg Prod.fst e))
  have e := T.face_vertex_eq_of_side_eq hne' he
  exact (vertex_ne_of_not_loop hloop (h.point i hi)).1 (e.trans (h.point j hj))

/-- The side before a corner of a run other than the first is the one after the corner before. -/
lemma side_succ (h : T.IsRunAt v k c) {j : ℕ} (hj : j + 1 < k) :
    T.side (c (j + 1)).1 ((c (j + 1)).2 + 1) = T.side (c j).1 (c j).2 := (h.next j hj).1

/-- An edge at the point of a run is a side after a corner or the side before the first. -/
lemma edgesAt_eq (h : T.IsRunAt v k c) :
    T.edgesAt v =
      insert (T.side (c 0).1 ((c 0).2 + 1)) ((fun j => T.side (c j).1 (c j).2) '' Iio k) := by
  refine subset_antisymm (fun i hi => ?_) (insert_subset ?_ ?_)
  · obtain ⟨d, hd, hs⟩ := T.exists_corner_of_mem_edgesAt hi
    obtain ⟨j, hj, rfl⟩ := h.all d hd
    rcases hs with rfl | rfl
    · exact .inr ⟨j, hj, rfl⟩
    · rcases j with - | j
      exacts [.inl rfl, .inr ⟨j, (Nat.lt_succ_self j).trans hj, (h.side_succ hj).symm⟩]
  · exact h.point 0 h.pos ▸ (T.side_mem_edgesAt _).2
  · rintro _ ⟨j, hj, rfl⟩
    exact h.point j hj ▸ (T.side_mem_edgesAt _).1

/-- A closed run has as many edges at its point as corners. -/
theorem ncard_edgesAt_of_cycle (h : T.IsRunAt v k c)
    (hloop : ∀ i, T.edge i 0 = v → T.edge i 1 ≠ v)
    (hcyc : T.gluing.NextCorner (c (k - 1)) (c 0)) : (T.edgesAt v).ncard = k := by
  have hk := h.pos
  have hinj : InjOn (fun j => T.side (c j).1 (c j).2) (Iio k) := fun i hi j hj =>
    h.side_injOn hloop hi hj
  have hmem : T.side (c 0).1 ((c 0).2 + 1) ∈ (fun j => T.side (c j).1 (c j).2) '' Iio k :=
    ⟨k - 1, by simp; omega, hcyc.1.symm⟩
  rw [h.edgesAt_eq, insert_eq_of_mem hmem, hinj.ncard_image]
  simp [Set.ncard_eq_toFinset_card']

/-- A fan has one edge more at its point than corners. -/
theorem ncard_edgesAt_of_fan (h : T.IsRunAt v k c)
    (hloop : ∀ i, T.edge i 0 = v → T.edge i 1 ≠ v)
    (hfirst : ∀ d, ¬T.gluing.NextCorner d (c 0)) : (T.edgesAt v).ncard = k + 1 := by
  have hinj : InjOn (fun j => T.side (c j).1 (c j).2) (Iio k) := fun i hi j hj =>
    h.side_injOn hloop hi hj
  rw [h.edgesAt_eq, ncard_insert_of_notMem ?_ ((finite_Iio k).image _), hinj.ncard_image]
  · simp [Set.ncard_eq_toFinset_card']
  rintro ⟨j, hj, e⟩
  refine hfirst (c j) ⟨e.symm, fun e' => ?_⟩
  have := h.inj 0 h.pos j hj (congrArg Prod.fst e' :)
  subst this
  exact (show ∀ n : Fin 3, n + 1 ≠ n by decide) _ (congrArg Prod.snd e')

end IsRunAt

end Canon.IdealTriangulation

end
