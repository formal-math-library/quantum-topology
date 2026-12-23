/-
Triangulated spheres as incidence data, and their cuts.
-/
import Canon.Lemmas.SpineCalculus.Sweep.Growth
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Triangulated spheres and their cuts

A triangulated sphere, possibly with parallel edges, is recorded by the three sides of each
triangle and the two ends of each edge. Its cuts are the even sets of edges, and the triangles
left when one of them is deleted are still connected.

## Main results

* `SpineCalculus.LinkSphere.exists_cut_eq`: an even set of edges is a cut.
* `SpineCalculus.LinkSphere.isLinkedSet_erase`: deleting a triangle keeps the others connected.
-/

open Finset Matrix

namespace SpineCalculus

/-- A triangulated sphere by its incidences: triangles `F`, edges `E` and vertices `V`. The
triangles have three distinct vertices, are two at each edge and are connected round each vertex,
and the count is that of a sphere. Parallel edges are allowed. -/
structure LinkSphere (F E V : Type*) [Fintype F] [Fintype E] [Fintype V] [DecidableEq F]
    [DecidableEq E] [DecidableEq V] where
  /-- The three sides of a triangle. -/
  sides : F → Finset E
  /-- The two ends of an edge. -/
  ends : E → Finset V
  /-- Every edge has two ends. -/
  card_ends : ∀ e, (ends e).card = 2
  /-- Every triangle has three sides. -/
  card_sides : ∀ t, (sides t).card = 3
  /-- A vertex is on none or two of the sides of a triangle. -/
  sides_at : ∀ t v, ((sides t).filter (v ∈ ends ·)).card = 0 ∨
    ((sides t).filter (v ∈ ends ·)).card = 2
  /-- Every edge is a side of two triangles. -/
  two_triangles : ∀ e, (univ.filter (e ∈ sides ·)).card = 2
  /-- The triangles are connected through their sides. -/
  linked : IsLinkedSet (fun t t' => ∃ e, e ∈ sides t ∧ e ∈ sides t') univ
  /-- The triangles at a vertex are connected through the edges there. -/
  ring : ∀ v, IsLinkedSet (fun t t' => ∃ e, e ∈ sides t ∧ e ∈ sides t' ∧ v ∈ ends e)
    (univ.filter fun t => ∃ e ∈ sides t, v ∈ ends e)
  /-- Every vertex is the end of an edge. -/
  exists_edge : ∀ v, ∃ e, v ∈ ends e
  /-- The Euler characteristic is two. -/
  euler : Fintype.card V + Fintype.card F = Fintype.card E + 2

namespace LinkSphere

variable {F E V : Type*} [Fintype F] [Fintype E] [Fintype V] [DecidableEq F] [DecidableEq E]
  [DecidableEq V] (S : LinkSphere F E V)

/-- Two triangles with a side in common. -/
def Adj (t t' : F) : Prop := ∃ e, e ∈ S.sides t ∧ e ∈ S.sides t'

instance : Std.Symm S.Adj := ⟨fun _ _ ⟨e, h, h'⟩ => ⟨e, h', h⟩⟩

/-- The edges on exactly one triangle of the set `X`. -/
def cut (X : Finset F) : Finset E :=
  univ.filter fun e => (X.filter (e ∈ S.sides ·)).card = 1

/-- The number of edges of `D` at the vertex `v`. -/
def degree (D : Finset E) (v : V) : ℕ := (D.filter (v ∈ S.ends ·)).card

/-- A set of edges with an even number of edges at every vertex. -/
def IsEven (D : Finset E) : Prop := ∀ v, Even (S.degree D v)

/-- Membership in a cut. -/
theorem mem_cut {X : Finset F} {e : E} : e ∈ S.cut X ↔ (X.filter (e ∈ S.sides ·)).card = 1 := by
  simp [cut]

/-- At most two triangles of a set contain a given edge. -/
theorem card_filter_le_two (X : Finset F) (e : E) : (X.filter (e ∈ S.sides ·)).card ≤ 2 :=
  (card_le_card (filter_subset_filter _ (subset_univ X))).trans_eq (S.two_triangles e)

/-- The incidence of vertices and edges modulo two. -/
def vertexMatrix : Matrix V E (ZMod 2) := Matrix.of fun v e => if v ∈ S.ends e then 1 else 0

/-- The incidence of edges and triangles modulo two. -/
def edgeMatrix : Matrix E F (ZMod 2) := Matrix.of fun e t => if e ∈ S.sides t then 1 else 0

/-- Two different sides of a triangle have different pairs of ends. -/
theorem ends_ne {t : F} {e e' : E} (he : e ∈ S.sides t) (he' : e' ∈ S.sides t) (hne : e ≠ e') :
    S.ends e ≠ S.ends e' := by
  intro heq
  obtain ⟨f, hf, hfn⟩ := exists_mem_notMem_of_card_lt_card (s := {e, e'}) (t := S.sides t)
    (by rw [card_pair hne, S.card_sides]; decide)
  rw [mem_insert, mem_singleton, not_or] at hfn
  have hs : ({e, e', f} : Finset E) = S.sides t := eq_of_subset_of_card_le
    (by simp [insert_subset_iff, he, he', hf]) (by
      rw [S.card_sides, card_insert_of_notMem (by simp [hne, Ne.symm hfn.1]),
        card_pair (Ne.symm hfn.2)])
  obtain ⟨v, hv⟩ := card_pos.1 (by rw [S.card_ends f]; decide : 0 < (S.ends f).card)
  have h2 := S.sides_at t v
  rw [← hs, filter_insert, filter_insert, filter_singleton] at h2
  by_cases hve : v ∈ S.ends e
  · simp [hve, ← heq, hv, hne, Ne.symm hfn.1, Ne.symm hfn.2] at h2
  · simp [hve, ← heq, hv] at h2

/-- Two sides of a triangle have an end in common. -/
theorem exists_common_end {t : F} {e e' : E} (he : e ∈ S.sides t) (he' : e' ∈ S.sides t) :
    ∃ v, v ∈ S.ends e ∧ v ∈ S.ends e' := by
  by_cases hee : e = e'
  · subst hee
    obtain ⟨v, hv⟩ := card_pos.1 (by rw [S.card_ends e]; decide : 0 < (S.ends e).card)
    exact ⟨v, hv, hv⟩
  by_contra hcon
  rw [not_exists] at hcon
  obtain ⟨f, hf, hfn⟩ := exists_mem_notMem_of_card_lt_card (s := {e, e'}) (t := S.sides t)
    (by rw [card_pair hee, S.card_sides]; decide)
  rw [mem_insert, mem_singleton, not_or] at hfn
  have hs : ({e, e', f} : Finset E) = S.sides t := eq_of_subset_of_card_le
    (by simp [insert_subset_iff, he, he', hf]) (by
      rw [S.card_sides, card_insert_of_notMem (by simp [hee, Ne.symm hfn.1]),
        card_pair (Ne.symm hfn.2)])
  -- Every end of the two sides is an end of the third one, which has only two.
  have key : ∀ v, (v ∈ S.ends e ∨ v ∈ S.ends e') → v ∈ S.ends f := fun v hv => by
    by_contra hvf
    have h2 := S.sides_at t v
    rw [← hs, filter_insert, filter_insert, filter_singleton] at h2
    rcases hv with hv | hv
    · have : v ∉ S.ends e' := fun h => hcon v ⟨hv, h⟩
      simp [hv, this, hvf] at h2
    · have : v ∉ S.ends e := fun h => hcon v ⟨h, hv⟩
      simp [hv, this, hvf] at h2
  have h4 : (S.ends e ∪ S.ends e').card ≤ (S.ends f).card :=
    card_le_card fun v hv => key v (mem_union.1 hv)
  rw [card_union_of_disjoint (disjoint_left.2 fun v h h' => hcon v ⟨h, h'⟩), S.card_ends,
    S.card_ends, S.card_ends] at h4
  omega

/-- An edge is in a cut exactly where the boundary modulo two of the set is not zero. -/
theorem edgeMatrix_mulVec_indicator (X : Finset F) (e : E) :
    (S.edgeMatrix *ᵥ fun t => if t ∈ X then 1 else 0) e = if e ∈ S.cut X then 1 else 0 := by
  have h : (S.edgeMatrix *ᵥ fun t => if t ∈ X then 1 else 0) e =
      ((X.filter (e ∈ S.sides ·)).card : ZMod 2) := by
    simp only [Matrix.mulVec, dotProduct, edgeMatrix, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_ite_mem, univ_inter]
    simp
  rw [h]
  have h2 := S.card_filter_le_two X e
  simp only [S.mem_cut]
  generalize (X.filter (e ∈ S.sides ·)).card = n at h2 ⊢
  interval_cases n <;> decide

/-- The edges of a set at a vertex, counted modulo two. -/
theorem vertexMatrix_mulVec_indicator (D : Finset E) (v : V) :
    (S.vertexMatrix *ᵥ fun e => if e ∈ D then 1 else 0) v = (S.degree D v : ZMod 2) := by
  simp only [Matrix.mulVec, dotProduct, vertexMatrix, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [degree, Finset.card_filter, Nat.cast_sum, Finset.sum_ite_mem, univ_inter]
  simp

/-- The boundary of a boundary vanishes. -/
theorem vertexMatrix_mul_edgeMatrix : S.vertexMatrix * S.edgeMatrix = 0 := by
  ext v t
  have h : (S.vertexMatrix * S.edgeMatrix) v t =
      (((S.sides t).filter (v ∈ S.ends ·)).card : ZMod 2) := by
    simp only [Matrix.mul_apply, vertexMatrix, edgeMatrix, Matrix.of_apply, mul_ite, mul_one,
      mul_zero]
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_ite_mem, univ_inter]
    simp
  rcases S.sides_at t v with h' | h' <;> rw [h, h'] <;> rfl

/-- Cuts are even. -/
theorem isEven_cut (X : Finset F) : S.IsEven (S.cut X) := fun v => by
  classical
  rw [← ZMod.natCast_eq_zero_iff_even, ← S.vertexMatrix_mulVec_indicator,
    ← funext (S.edgeMatrix_mulVec_indicator X), Matrix.mulVec_mulVec,
    S.vertexMatrix_mul_edgeMatrix, Matrix.zero_mulVec]
  rfl

include S in
/-- There is a triangle. -/
theorem nonempty_triangle : Nonempty F := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hE : IsEmpty E := ⟨fun e => by simpa [univ_eq_empty] using S.two_triangles e⟩
  have hV : IsEmpty V := ⟨fun v => isEmptyElim (S.exists_edge v).choose⟩
  have := S.euler
  simp at this

open Classical in
/-- A set with empty cut is empty or everything. -/
theorem eq_empty_or_univ_of_cut_eq_empty {X : Finset F} (h : S.cut X = ∅) : X = ∅ ∨ X = univ := by
  by_contra hX
  obtain ⟨hne, hu⟩ := not_or.1 hX
  obtain ⟨a, ha, b, hb, e, hea, heb⟩ := S.linked X (subset_univ X) (nonempty_iff_ne_empty.2 hne)
    (sdiff_nonempty.2 fun h => hu (univ_subset_iff.1 h))
  have hb := (mem_sdiff.1 hb).2
  have hab : X.filter (e ∈ S.sides ·) = {a} := by
    refine eq_of_subset_of_card_le (fun t ht => ?_) ?_
    · obtain ⟨htX, hte⟩ := mem_filter.1 ht
      have hsub : ({a, b} : Finset F) ⊆ univ.filter (e ∈ S.sides ·) := by
        simp [insert_subset_iff, hea, heb]
      have := eq_of_subset_of_card_le hsub
        (by rw [S.two_triangles, card_pair fun h : a = b => hb (h ▸ ha)])
      have ht : t ∈ ({a, b} : Finset F) := by rw [this]; simp [hte]
      rcases mem_insert.1 ht with rfl | ht
      · exact mem_singleton_self _
      · exact absurd htX (mem_singleton.1 ht ▸ hb)
    · rw [card_singleton]
      exact card_pos.2 ⟨a, mem_filter.2 ⟨ha, hea⟩⟩
  exact notMem_empty e (h ▸ S.mem_cut.2 (by rw [hab, card_singleton]))

/-- The kernel of the boundary of triangles is spanned by the sum of all triangles. -/
theorem finrank_range_edgeMatrix :
    Module.finrank (ZMod 2) (LinearMap.range S.edgeMatrix.mulVecLin) + 1 = Fintype.card F := by
  classical
  have hker : LinearMap.ker S.edgeMatrix.mulVecLin = Submodule.span (ZMod 2) {1} := by
    ext x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    set X := univ.filter fun t => x t = 1 with hX
    have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have hx : x = fun t => if t ∈ X then 1 else 0 := funext fun t => by
      rcases h01 (x t) with h | h <;> simp [hX, h]
    constructor
    · intro h
      rw [hx] at h
      have hc : S.cut X = ∅ := eq_empty_of_forall_notMem fun e he => by
        have := congrFun h e
        rw [S.edgeMatrix_mulVec_indicator, if_pos he] at this
        exact one_ne_zero this
      rcases S.eq_empty_or_univ_of_cut_eq_empty hc with h' | h'
      · exact ⟨0, by rw [hx, h']; ext; simp⟩
      · exact ⟨1, by rw [hx, h']; ext; simp⟩
    · rintro ⟨c, rfl⟩
      rw [Matrix.mulVec_smul]
      have : S.edgeMatrix *ᵥ 1 = 0 := funext fun e => by
        have := S.edgeMatrix_mulVec_indicator univ e
        simpa [mem_cut, S.two_triangles, Pi.one_def] using this
      rw [this, smul_zero]
  have := S.edgeMatrix.mulVecLin.finrank_range_add_finrank_ker
  have h1 : (1 : F → ZMod 2) ≠ 0 := fun h =>
    S.nonempty_triangle.elim fun t => one_ne_zero (congrFun h t)
  rwa [hker, finrank_span_singleton h1, Module.finrank_pi] at this

/-- The ends of all edges are connected, so the incidence of vertices and edges has corank one. -/
theorem finrank_range_vertexMatrix :
    Module.finrank (ZMod 2) (LinearMap.range S.vertexMatrix.mulVecLin) + 1 = Fintype.card V := by
  classical
  have hker : LinearMap.ker S.vertexMatrixᵀ.mulVecLin = Submodule.span (ZMod 2) {1} := by
    ext y
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    have hval : ∀ e, (S.vertexMatrixᵀ *ᵥ y) e = ∑ v ∈ S.ends e, y v := fun e => by
      simp [Matrix.mulVec, dotProduct, vertexMatrix, ite_mul, Finset.sum_ite_mem]
    constructor
    · intro h
      have heq : ∀ e, ∀ u ∈ S.ends e, ∀ w ∈ S.ends e, y u = y w := fun e u hu w hw => by
        by_cases huw : u = w
        · rw [huw]
        have hu2 : S.ends e = {u, w} := (eq_of_subset_of_card_le
          (by simp [insert_subset_iff, hu, hw]) (by rw [S.card_ends, card_pair huw])).symm
        have := congrFun h e
        rw [hval, hu2, sum_pair huw] at this
        exact CharTwo.add_eq_zero.1 this
      have hside : ∀ t : F, ∀ e ∈ S.sides t, ∀ e' ∈ S.sides t, ∀ u ∈ S.ends e, ∀ w ∈ S.ends e',
          y u = y w := fun t e he e' he' u hu w hw =>
        have ⟨z, hz, hz'⟩ := S.exists_common_end he he'
        (heq e u hu z hz).trans (heq e' z hz' w hw)
      obtain ⟨t₀⟩ := S.nonempty_triangle
      obtain ⟨e₀, he₀⟩ := card_pos.1 (by rw [S.card_sides t₀]; decide : 0 < (S.sides t₀).card)
      obtain ⟨v₀, hv₀⟩ := card_pos.1 (by rw [S.card_ends e₀]; decide : 0 < (S.ends e₀).card)
      set C := univ.filter fun t => ∀ e ∈ S.sides t, ∀ u ∈ S.ends e, y u = y v₀ with hC
      have hall : C = univ := by
        by_contra hC'
        obtain ⟨a, ha, b, hb, e, hea, heb⟩ := S.linked C (subset_univ C)
          ⟨t₀, mem_filter.2 ⟨mem_univ _, fun e he u hu => hside t₀ e he e₀ he₀ u hu v₀ hv₀⟩⟩
          (sdiff_nonempty.2 fun h => hC' (univ_subset_iff.1 h))
        obtain ⟨z, hz⟩ := card_pos.1 (by rw [S.card_ends e]; decide : 0 < (S.ends e).card)
        refine (mem_sdiff.1 hb).2 (mem_filter.2 ⟨mem_univ _, fun g hg u hu => ?_⟩)
        exact (hside b g hg e heb u hu z hz).trans ((mem_filter.1 ha).2 e hea z hz)
      refine ⟨y v₀, funext fun v => ?_⟩
      obtain ⟨e, he⟩ := S.exists_edge v
      obtain ⟨t, ht⟩ := card_pos.1 (by rw [S.two_triangles e]; decide :
        0 < (univ.filter (e ∈ S.sides ·)).card)
      have : t ∈ C := hall ▸ mem_univ t
      simpa using ((mem_filter.1 this).2 e (mem_filter.1 ht).2 v he).symm
    · rintro ⟨c, rfl⟩
      funext e
      rw [hval]
      simp [S.card_ends, show (2 : ZMod 2) = 0 from rfl]
  have h1 : (1 : V → ZMod 2) ≠ 0 := fun h => by
    obtain ⟨t₀⟩ := S.nonempty_triangle
    obtain ⟨e₀, he₀⟩ := card_pos.1 (by rw [S.card_sides t₀]; decide : 0 < (S.sides t₀).card)
    obtain ⟨v, hv⟩ := card_pos.1 (by rw [S.card_ends e₀]; decide : 0 < (S.ends e₀).card)
    exact one_ne_zero (congrFun h v)
  have := S.vertexMatrixᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [hker, finrank_span_singleton h1, Module.finrank_pi] at this
  have hr := Matrix.rank_transpose S.vertexMatrix
  rw [Matrix.rank, Matrix.rank] at hr
  rwa [hr] at this

/-- In a sphere every even set of edges is a cut. -/
theorem exists_cut_eq {D : Finset E} (hD : S.IsEven D) : ∃ X, S.cut X = D := by
  classical
  have hle : LinearMap.range S.edgeMatrix.mulVecLin ≤ LinearMap.ker S.vertexMatrix.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    simp [Matrix.mulVec_mulVec, S.vertexMatrix_mul_edgeMatrix]
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by
    have h1 := S.finrank_range_edgeMatrix
    have h2 := S.finrank_range_vertexMatrix
    have h3 := S.vertexMatrix.mulVecLin.finrank_range_add_finrank_ker
    have h4 := S.euler
    rw [Module.finrank_pi] at h3
    omega)
  have hmem : (fun e => if e ∈ D then (1 : ZMod 2) else 0) ∈
      LinearMap.ker S.vertexMatrix.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext v
    rw [S.vertexMatrix_mulVec_indicator]
    exact ZMod.natCast_eq_zero_iff_even.2 (hD v)
  obtain ⟨x, hx⟩ := heq.symm ▸ hmem
  refine ⟨univ.filter fun t => x t = 1, ?_⟩
  have h01 : ∀ t, x t = if t ∈ univ.filter (fun t => x t = 1) then 1 else 0 := fun t => by
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (x t) with h | h <;> simp [h]
  generalize univ.filter (fun t => x t = 1) = X at h01 ⊢
  obtain rfl := funext h01
  ext e
  have h := (S.edgeMatrix_mulVec_indicator X e).symm.trans (congrFun hx e)
  split_ifs at h with h1 h2 h2
  · exact iff_of_true h1 h2
  · exact absurd h one_ne_zero
  · exact absurd h zero_ne_one
  · exact iff_of_false h1 h2

/-- The sides of a triangle are an even set, and have no other non-empty even part. -/
theorem eq_sides_of_isEven {D : Finset E} {t : F} (hD : S.IsEven D) (hsub : D ⊆ S.sides t)
    (hne : D.Nonempty) : D = S.sides t := by
  by_contra hne'
  have hlt := card_lt_card (hsub.ssubset_of_ne hne')
  rw [S.card_sides] at hlt
  obtain ⟨e, he⟩ := hne
  obtain ⟨g, hg, hg'⟩ : ∃ v ∈ S.ends e, ∀ e' ∈ D, e' ≠ e → v ∉ S.ends e' := by
    rcases (D.erase e).eq_empty_or_nonempty with h | ⟨e', he'⟩
    · obtain ⟨v, hv⟩ := card_pos.1 (by rw [S.card_ends e]; decide : 0 < (S.ends e).card)
      exact ⟨v, hv, fun e' h1 h2 => absurd (mem_erase.2 ⟨h2, h1⟩) (by simp [h])⟩
    · obtain ⟨he'ne, he'D⟩ := mem_erase.1 he'
      have hD2 : D = {e, e'} := (eq_of_subset_of_card_le (by simp [insert_subset_iff, he, he'D])
        (by rw [card_pair he'ne.symm]; omega)).symm
      by_contra hcon
      have hends : S.ends e ⊆ S.ends e' := fun v hv => by
        by_contra hv'
        exact hcon ⟨v, hv, fun e'' h1 h2 => by
          rw [hD2] at h1
          simp only [mem_insert, mem_singleton, h2, false_or] at h1
          exact h1 ▸ hv'⟩
      exact S.ends_ne (hsub he) (hsub he'D) he'ne.symm
        (eq_of_subset_of_card_le hends (by rw [S.card_ends, S.card_ends]))
  have h2 := hD g
  have : D.filter (g ∈ S.ends ·) = {e} :=
    eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨he, hg⟩, fun e' he' => by
      obtain ⟨h1, h2⟩ := mem_filter.1 he'
      exact by_contra fun h => hg' e' h1 h h2⟩
  simp [degree, this] at h2

/-- Deleting one triangle leaves the others connected. -/
theorem isLinkedSet_erase (x : F) : IsLinkedSet S.Adj (univ.erase x) := by
  intro C hC hne hne'
  by_contra hcon
  have hsub : S.cut C ⊆ S.sides x := fun e he => by
    by_contra hex
    rw [mem_cut] at he
    obtain ⟨a, ha⟩ := card_eq_one.1 he
    have ha' : a ∈ C.filter (e ∈ S.sides ·) := ha ▸ mem_singleton_self a
    obtain ⟨b, hb, hba⟩ := exists_mem_ne (by rw [S.two_triangles e]; decide :
      1 < (univ.filter (e ∈ S.sides ·)).card) a
    rw [mem_filter] at hb ha'
    refine hcon ⟨a, ha'.1, b,
      mem_sdiff.2 ⟨mem_erase.2 ⟨fun h => hex (h ▸ hb.2), hb.1⟩, fun h => ?_⟩,
      e, ha'.2, hb.2⟩
    exact hba (mem_singleton.1 (ha ▸ mem_filter.2 ⟨h, hb.2⟩))
  rcases (S.cut C).eq_empty_or_nonempty with h | h
  · rcases S.eq_empty_or_univ_of_cut_eq_empty h with rfl | rfl
    · exact not_nonempty_empty hne
    · exact notMem_erase x univ (hC (mem_univ x))
  have heq := S.eq_sides_of_isEven (S.isEven_cut C) hsub h
  have hxC : x ∉ C := fun hx => notMem_erase x univ (hC hx)
  have hcut : S.cut (insert x C) = ∅ := eq_empty_of_forall_notMem fun e he => by
    rw [mem_cut, filter_insert] at he
    by_cases hex : e ∈ S.sides x
    · rw [if_pos hex, card_insert_of_notMem (fun h => hxC (mem_filter.1 h).1),
        S.mem_cut.1 (heq ▸ hex)] at he
      exact absurd he (by decide)
    · rw [if_neg hex, ← mem_cut] at he
      exact hex (heq ▸ he)
  rcases S.eq_empty_or_univ_of_cut_eq_empty hcut with h' | h'
  · exact insert_ne_empty x C h'
  · obtain ⟨y, hy⟩ := hne'
    rw [mem_sdiff, mem_erase] at hy
    exact (mem_insert.1 (h' ▸ mem_univ y : y ∈ insert x C)).elim hy.1.1 hy.2

end LinkSphere

end SpineCalculus
